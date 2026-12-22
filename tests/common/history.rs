//! Versioned JSON operation histories, deterministic SplitMix64 RNG,
//! dependency-order delta shrinker, and non-zero coverage counters.

#![allow(dead_code)]

use std::collections::BTreeMap;

use serde::{Deserialize, Serialize};

/// Deterministic SplitMix64 PRNG so every run is 100% reproducible across platforms.
#[derive(Debug, Clone)]
pub struct Rng(u64);

impl Rng {
    pub fn new(seed: u64) -> Self {
        Self(if seed == 0 { 0x9E37_79B9_7F4A_7C15 } else { seed })
    }

    pub fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    pub fn gen_range(&mut self, upper: usize) -> usize {
        assert!(upper > 0, "gen_range upper must be > 0");
        (self.next_u64() as usize) % upper
    }

    pub fn gen_bool(&mut self, numerator: u64, denominator: u64) -> bool {
        (self.next_u64() % denominator) < numerator
    }

    pub fn choose<'a, T>(&mut self, items: &'a [T]) -> &'a T {
        &items[self.gen_range(items.len())]
    }
}

/// Versioned, self-contained replayable operation history (decoupled from generator internals).
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct History<Op> {
    pub version: u32,
    pub name: String,
    pub seed: u64,
    pub ops: Vec<Op>,
}

impl<Op> History<Op> {
    pub fn new(name: impl Into<String>, seed: u64, ops: Vec<Op>) -> Self {
        Self {
            version: 1,
            name: name.into(),
            seed,
            ops,
        }
    }
}

/// Dependency-order delta shrinker:
/// 1. Binary chunk deletion (`len/2, len/4, ..., 1`).
/// 2. Single-operation deletion pass until fixed point.
/// 3. Per-operation simplification pass (`simplify_op`) until fixed point.
///
/// Only accepts a candidate if `classify(candidate) == Some(target_class)`, guaranteeing
/// a soundness bug can never be shrunk into an unrelated parse/setup error.
pub fn shrink_ops<Op, Class, F, S>(
    ops: &[Op],
    target_class: &Class,
    mut classify: F,
    mut simplify_op: S,
) -> Vec<Op>
where
    Op: Clone,
    Class: PartialEq,
    F: FnMut(&[Op]) -> Option<Class>,
    S: FnMut(&Op) -> Vec<Op>,
{
    let mut cur = ops.to_vec();
    if cur.len() <= 1 {
        return cur;
    }

    // Phase 1: Binary chunk deletion (ddmin style).
    let mut chunk = cur.len() / 2;
    while chunk >= 1 && cur.len() > 1 {
        let mut idx = 0usize;
        let mut progressed = false;
        while idx < cur.len() {
            let end = (idx + chunk).min(cur.len());
            if end - idx == cur.len() {
                break;
            }
            let mut cand = Vec::with_capacity(cur.len() - (end - idx));
            cand.extend_from_slice(&cur[..idx]);
            cand.extend_from_slice(&cur[end..]);
            if classify(&cand).as_ref() == Some(target_class) {
                cur = cand;
                progressed = true;
            } else {
                idx += chunk;
            }
        }
        if !progressed {
            chunk /= 2;
        } else {
            chunk = chunk.min(cur.len() / 2);
        }
    }

    // Phase 2: Single-op deletion pass to fixed point.
    loop {
        let mut changed = false;
        let mut i = 0usize;
        while i < cur.len() && cur.len() > 1 {
            let mut cand = cur.clone();
            cand.remove(i);
            if classify(&cand).as_ref() == Some(target_class) {
                cur = cand;
                changed = true;
            } else {
                i += 1;
            }
        }
        if !changed {
            break;
        }
    }

    // Phase 3: Per-op payload simplification to fixed point.
    loop {
        let mut changed = false;
        for i in 0..cur.len() {
            let simpler_variants = simplify_op(&cur[i]);
            for variant in simpler_variants {
                let mut cand = cur.clone();
                cand[i] = variant;
                if classify(&cand).as_ref() == Some(target_class) {
                    cur = cand;
                    changed = true;
                    break;
                }
            }
        }
        if !changed {
            break;
        }
    }

    cur
}

/// Formats a compact, actionable Nemesis failure card with minimized JSON replay history.
pub fn format_failure_card<Op: Serialize + Clone>(
    name: &str,
    seed: u64,
    failure_class: &str,
    orig_len: usize,
    shrunk: &[Op],
    detail: &str,
) -> String {
    let hist = History::new(name, seed, shrunk.to_vec());
    let json = serde_json::to_string_pretty(&hist).unwrap_or_else(|_| "<serialize err>".into());
    format!(
        "=== NEMESIS FAILURE CARD ===\n\
         case: {name} (seed=0x{seed:016x})\n\
         class: {failure_class}\n\
         shrunk: {orig_len} -> {} ops\n\
         detail: {detail}\n\
         replay_history:\n{json}\n\
         ============================",
        shrunk.len()
    )
}

/// Non-zero coverage telemetry so random generators cannot silently stop hitting key code paths.
#[derive(Debug, Default)]
pub struct CoverageCounters {
    counts: BTreeMap<&'static str, usize>,
}

impl CoverageCounters {
    pub fn record(&mut self, key: &'static str) {
        *self.counts.entry(key).or_insert(0) += 1;
    }

    pub fn add(&mut self, key: &'static str, n: usize) {
        *self.counts.entry(key).or_insert(0) += n;
    }

    pub fn get(&self, key: &'static str) -> usize {
        self.counts.get(key).copied().unwrap_or(0)
    }

    pub fn assert_all_nonzero(&self, required: &[&'static str]) {
        for &key in required {
            let v = self.get(key);
            assert!(
                v > 0,
                "Nemesis coverage gate failed: counter `{key}` was 0 (all counters: {:?})",
                self.counts
            );
        }
    }
}
