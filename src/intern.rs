//! Fast single-arena string interner for compact representation of millions of Bazel labels,
//! rule classes, and tags with zero duplicate `String` heap allocations.

use std::hash::{Hash, Hasher};

use rustc_hash::{FxHashMap, FxHasher};

/// Compact 32-bit interned string handle.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Sym(pub u32);

/// Append-only string interner backed by a single contiguous `String` arena.
/// Eliminates N per-string heap allocations and duplicate key clones.
#[derive(Debug, Default)]
pub struct StringInterner {
    arena: String,
    spans: Vec<(u32, u32)>,
    /// Maps 64-bit FxHash of string bytes -> first matching `Sym` (overflows to `collisions`).
    index: FxHashMap<u64, Sym>,
    collisions: FxHashMap<u64, Vec<Sym>>,
}

#[inline]
fn hash_str(s: &str) -> u64 {
    let mut h = FxHasher::default();
    s.hash(&mut h);
    h.finish()
}

impl StringInterner {
    pub fn with_capacity(cap: usize) -> Self {
        Self {
            arena: String::with_capacity(cap.saturating_mul(32)),
            spans: Vec::with_capacity(cap),
            index: FxHashMap::with_capacity_and_hasher(cap, Default::default()),
            collisions: FxHashMap::default(),
        }
    }

    #[inline]
    pub fn intern(&mut self, s: &str) -> Sym {
        let h = hash_str(s);
        if let Some(&sym) = self.index.get(&h) {
            if self.resolve(sym) == s {
                return sym;
            }
            if let Some(bucket) = self.collisions.get(&h) {
                for &cand in bucket {
                    if self.resolve(cand) == s {
                        return cand;
                    }
                }
            }
            let id = self.push_arena(s);
            self.collisions.entry(h).or_default().push(id);
            return id;
        }
        let id = self.push_arena(s);
        self.index.insert(h, id);
        id
    }

    #[inline]
    fn push_arena(&mut self, s: &str) -> Sym {
        let start = u32::try_from(self.arena.len()).expect("StringInterner arena exceeded 4 GiB");
        self.arena.push_str(s);
        let end = u32::try_from(self.arena.len()).expect("StringInterner arena exceeded 4 GiB");
        let id = Sym(u32::try_from(self.spans.len()).expect("StringInterner exceeded u32::MAX entries"));
        self.spans.push((start, end));
        id
    }

    #[inline]
    pub fn get(&self, s: &str) -> Option<Sym> {
        let h = hash_str(s);
        let &sym = self.index.get(&h)?;
        if self.resolve(sym) == s {
            return Some(sym);
        }
        if let Some(bucket) = self.collisions.get(&h) {
            for &cand in bucket {
                if self.resolve(cand) == s {
                    return Some(cand);
                }
            }
        }
        None
    }

    #[inline]
    pub fn resolve(&self, sym: Sym) -> &str {
        let (start, end) = self.spans[sym.0 as usize];
        &self.arena[start as usize..end as usize]
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.spans.len()
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.spans.is_empty()
    }
}
