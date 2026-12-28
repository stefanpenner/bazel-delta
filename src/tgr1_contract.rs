//! Offline contraction from action-level `Skr1Index` into collapsed `Tgr1Index`.

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use rustc_hash::{FxHashMap, FxHashSet};

use crate::skr1::{
    FEAT_DECLARED_OVERLAY, FEAT_FILE_DEPS, FEAT_INCLUDE_ROOTS, FEAT_LISTING_DEPS,
    FEAT_TARGET_META, FEAT_WORKSPACE_COMPLETE, Skr1Index, TARGET_IS_MANUAL,
    TARGET_IS_MQ_ALWAYS_VERIFY, TARGET_IS_MQ_BARRIER, TARGET_IS_MQ_IGNORE_AFFECTED, TARGET_IS_TEST,
    TARGET_IS_TEST_SUITE,
};
use crate::tgr1::{
    TGR1_FEAT_DECLARED_EXTRA, TGR1_FEAT_FILE_DEPS, TGR1_FEAT_INCLUDE_ROOTS, TGR1_FEAT_LISTING_DEPS,
    TGR1_FEAT_TARGET_META, TGR1_FEAT_WORKSPACE_COMPLETE, TGR1_TARGET_DISCOVERS_INPUTS,
    TGR1_TARGET_IS_MANUAL, TGR1_TARGET_IS_MQ_ALWAYS_VERIFY, TGR1_TARGET_IS_MQ_BARRIER,
    TGR1_TARGET_IS_MQ_IGNORE_AFFECTED, TGR1_TARGET_IS_TEST, TGR1_TARGET_IS_TEST_SUITE, Tgr1Index,
    Tgr1IndexRaw, Tgr1Target,
};
use crate::wire::Csr;

/// Result of one `O(V + E)` witness-cut `DepSetOfFiles` -> target propagation pass.
///
/// Cutting `parent -> child` for active propagation whenever some target `t` produces a direct
/// artifact of `parent` AND reaches `child` via an uncut (pure-wrapper) path preserves the exact
/// transitive active reachability relation while preventing `O(D * T)` depset flattening and
/// `O(T^2)` transitive-closure cliques in `target_rdeps`.
pub(crate) struct DepsetConsumers {
    pub ds_active_tids: Vec<Vec<u32>>,
    pub ds_pruned_tids: Vec<Vec<u32>>,
    pub old_active_rdeps: Vec<Vec<u32>>,
    pub old_pruned_rdeps: Vec<Vec<u32>>,
}

/// Computes sparse, exact `DepSetOfFiles` -> target consumers and target-level reverse edges
/// in `O(V + E)` time without flattening transitive depset chains into `O(T^2)` cliques.
pub(crate) fn compute_depset_consumers(skr1: &Skr1Index) -> DepsetConsumers {
    let num_old = skr1.targets.len();
    let num_ds = skr1.dep_set_count as usize;

    // 1. Artifact producers (`art_id -> sorted target_ids` outputting `art_id`).
    let mut art_producers: Vec<Vec<u32>> = vec![Vec::new(); skr1.artifacts.len()];
    for (aid, act) in skr1.actions.iter().enumerate() {
        for &out_art in skr1.action_outputs.neighbors(aid) {
            if (out_art as usize) < art_producers.len() {
                art_producers[out_art as usize].push(act.target_id);
            }
        }
    }
    for row in &mut art_producers {
        row.sort_unstable();
        row.dedup();
    }

    // 2. Output-bearing depsets: `ds_producers[ds]` = targets producing a DIRECT artifact of `ds`.
    let mut ds_producers: Vec<Vec<u32>> = vec![Vec::new(); num_ds];
    for (art_id, prods) in art_producers.iter().enumerate() {
        if prods.is_empty() {
            continue;
        }
        for &ds in skr1.art_to_depsets.neighbors(art_id) {
            if (ds as usize) < num_ds {
                ds_producers[ds as usize].extend_from_slice(prods);
            }
        }
    }
    for row in &mut ds_producers {
        row.sort_unstable();
        row.dedup();
    }

    // 3. Build full top-down `ds_children` and direct action owners per depset.
    let mut ds_children: Vec<Vec<u32>> = vec![Vec::new(); num_ds];
    let mut full_in_deg = vec![0u32; num_ds];
    let mut ds_active_tids: Vec<Vec<u32>> = vec![Vec::new(); num_ds];
    let mut ds_pruned_tids: Vec<Vec<u32>> = vec![Vec::new(); num_ds];
    let mut has_any_pruned = false;

    for child in 0..num_ds {
        for &parent in skr1.depset_to_parents.neighbors(child) {
            if (parent as usize) < num_ds {
                ds_children[parent as usize].push(child as u32);
                full_in_deg[child] += 1;
            }
        }
        for &aid in skr1.depset_to_actions.neighbors(child) {
            if let Some(act) = skr1.actions.get(aid as usize) {
                ds_active_tids[child].push(act.target_id);
            }
        }
        for &aid in skr1.declared_depset_to_actions.neighbors(child) {
            if let Some(act) = skr1.actions.get(aid as usize) {
                ds_pruned_tids[child].push(act.target_id);
                has_any_pruned = true;
            }
        }
        ds_active_tids[child].sort_unstable();
        ds_active_tids[child].dedup();
        ds_pruned_tids[child].sort_unstable();
        ds_pruned_tids[child].dedup();
    }

    // 4. Identify pure-wrapper depsets private to a single target (`private_owner[ds] == Some(t)`)
    //    and collect guaranteed-uncut `witness[child]` targets (strictly O(V + E), acyclic).
    //    Any edge traversed for `witness` starts at a pure-wrapper (`ds_producers[u].is_empty()`),
    //    whereas we ONLY cut edges starting at an output-bearing node (`!ds_producers[p].is_empty()`).
    let mut target_produces_parent_ds = vec![false; num_old];
    for ds in 0..num_ds {
        if !ds_children[ds].is_empty() {
            for &t in &ds_producers[ds] {
                if (t as usize) < num_old {
                    target_produces_parent_ds[t as usize] = true;
                }
            }
        }
    }

    // Owner state for single-target private pure-wrapper chains: 0 = unvisited, Some(t), or Conflict.
    #[derive(Clone, Copy, PartialEq, Eq)]
    enum Owner {
        None,
        Single(u32),
        Multi,
    }
    let mut wrapper_owner = vec![Owner::None; num_ds];
    let mut owner_in_deg = full_in_deg.clone();
    let mut oq = VecDeque::new();
    for ds in 0..num_ds {
        if owner_in_deg[ds] == 0 {
            oq.push_back(ds);
        }
    }
    while let Some(ds) = oq.pop_front() {
        let mut own = wrapper_owner[ds];
        for &t in &ds_active_tids[ds] {
            own = match own {
                Owner::None => Owner::Single(t),
                Owner::Single(prev) if prev == t => Owner::Single(t),
                _ => Owner::Multi,
            };
        }
        wrapper_owner[ds] = own;
        // Propagate private ownership ONLY out of pure-wrapper nodes (`ds_producers[ds].is_empty()`).
        let prop = if ds_producers[ds].is_empty() {
            own
        } else {
            Owner::Multi
        };
        for &c_u32 in &ds_children[ds] {
            let c = c_u32 as usize;
            wrapper_owner[c] = match (wrapper_owner[c], prop) {
                (Owner::None, p) => p,
                (Owner::Single(a), Owner::Single(b)) if a == b => Owner::Single(a),
                (x, Owner::None) => x,
                _ => Owner::Multi,
            };
            owner_in_deg[c] -= 1;
            if owner_in_deg[c] == 0 {
                oq.push_back(c);
            }
        }
    }

    let mut witness: Vec<FxHashSet<u32>> = vec![FxHashSet::default(); num_ds];
    for ds in 0..num_ds {
        for &t in &ds_active_tids[ds] {
            if (t as usize) < num_old && target_produces_parent_ds[t as usize] {
                witness[ds].insert(t);
            }
        }
        if ds_producers[ds].is_empty()
            && let Owner::Single(t) = wrapper_owner[ds]
            && (t as usize) < num_old
            && target_produces_parent_ds[t as usize]
        {
            for &c_u32 in &ds_children[ds] {
                witness[c_u32 as usize].insert(t);
            }
        }
    }

    // 4b. Identify pure-wrapper transitive depsets with a unique direct private-root owner `t`
    //     (e.g., `cc_library` `CcCompilationContext.headers` chains `hdr_ds_k = depset([k.h],
    //     transitive=[hdr_ds_{k-1}])` consumed directly by `lib_k`'s private `in_ds_k` AND
    //     referenced by downstream `hdr_ds_{k+1}`): cutting non-private parent edges `p -> ds`
    //     and wiring proxy edges `t -> ds_active_tids[p]` prevents `O(N^2)` `file_targets`
    //     while preserving 100% soundness and C++ header-pruning precision.
    let mut is_priv_root_owner: Vec<Option<u32>> = vec![None; num_ds];
    for ds in 0..num_ds {
        if full_in_deg[ds] == 0
            && ds_producers[ds].is_empty()
            && let Owner::Single(t) = wrapper_owner[ds]
        {
            is_priv_root_owner[ds] = Some(t);
        }
    }
    let mut ds_proxy: Vec<Option<u32>> = vec![None; num_ds];
    for ds in 0..num_ds {
        if !ds_producers[ds].is_empty() {
            continue;
        }
        let mut uniq_owner = Owner::None;
        for &t in &ds_active_tids[ds] {
            uniq_owner = match uniq_owner {
                Owner::None => Owner::Single(t),
                Owner::Single(prev) if prev == t => Owner::Single(t),
                _ => Owner::Multi,
            };
        }
        let mut has_non_priv_parent = false;
        for &parent in skr1.depset_to_parents.neighbors(ds) {
            if (parent as usize) >= num_ds {
                continue;
            }
            if let Some(t) = is_priv_root_owner[parent as usize] {
                uniq_owner = match uniq_owner {
                    Owner::None => Owner::Single(t),
                    Owner::Single(prev) if prev == t => Owner::Single(t),
                    _ => Owner::Multi,
                };
            } else {
                has_non_priv_parent = true;
            }
        }
        if has_non_priv_parent && let Owner::Single(t) = uniq_owner {
            ds_proxy[ds] = Some(t);
        }
    }

    // 5. Build active-propagation DAG with exact witness-cut and proxy-cut edges pruned.
    let mut act_children: Vec<Vec<u32>> = vec![Vec::new(); num_ds];
    let mut act_in_deg = vec![0u32; num_ds];
    let mut proxy_cut_edges: Vec<(usize, u32)> = Vec::new();
    for parent in 0..num_ds {
        let prods = &ds_producers[parent];
        let p_priv_root = is_priv_root_owner[parent];
        for &c_u32 in &ds_children[parent] {
            let child = c_u32 as usize;
            let witness_cut = !prods.is_empty()
                && !witness[child].is_empty()
                && prods.iter().any(|t| witness[child].contains(t));
            if witness_cut {
                continue;
            }
            if let Some(proxy_t) = ds_proxy[child]
                && p_priv_root != Some(proxy_t)
            {
                proxy_cut_edges.push((parent, proxy_t));
                continue;
            }
            act_children[parent].push(c_u32);
            act_in_deg[child] += 1;
        }
    }

    // 6. Top-down propagation of active targets along `act_children` (plus cyclic fallback).
    propagate_depset_tids(&act_children, &mut act_in_deg, &mut ds_active_tids);

    // 7. Top-down propagation of pruned/declared targets along UNCUT `ds_children` (no-op if empty).
    if has_any_pruned {
        let mut pru_in_deg = full_in_deg;
        propagate_depset_tids(&ds_children, &mut pru_in_deg, &mut ds_pruned_tids);
    }

    // 8. Build sparse old-target-level active & pruned reverse-dep adjacency lists.
    let mut old_active_rdeps: Vec<Vec<u32>> = vec![Vec::new(); num_old];
    let mut old_pruned_rdeps: Vec<Vec<u32>> = vec![Vec::new(); num_old];
    for (parent, proxy_t) in proxy_cut_edges {
        let p_idx = proxy_t as usize;
        if p_idx < num_old {
            for &cons in &ds_active_tids[parent] {
                if cons != proxy_t {
                    old_active_rdeps[p_idx].push(cons);
                }
            }
        }
    }
    for (art_id, prods) in art_producers.iter().enumerate() {
        if prods.is_empty() {
            continue;
        }
        let dss = skr1.art_to_depsets.neighbors(art_id);
        if dss.is_empty() {
            continue;
        }
        let mut act_consumers: Vec<u32> = Vec::new();
        let mut pru_consumers: Vec<u32> = Vec::new();
        for &ds in dss {
            if (ds as usize) < num_ds {
                act_consumers.extend_from_slice(&ds_active_tids[ds as usize]);
                if has_any_pruned {
                    pru_consumers.extend_from_slice(&ds_pruned_tids[ds as usize]);
                }
            }
        }
        act_consumers.sort_unstable();
        act_consumers.dedup();
        if has_any_pruned {
            pru_consumers.sort_unstable();
            pru_consumers.dedup();
        }
        for &prod in prods {
            let p_idx = prod as usize;
            for &cons in &act_consumers {
                if cons != prod {
                    old_active_rdeps[p_idx].push(cons);
                }
            }
            if has_any_pruned {
                for &cons in &pru_consumers {
                    if cons != prod && act_consumers.binary_search(&cons).is_err() {
                        old_pruned_rdeps[p_idx].push(cons);
                    }
                }
            }
        }
    }
    for row in &mut old_active_rdeps {
        row.sort_unstable();
        row.dedup();
    }
    for row in &mut old_pruned_rdeps {
        row.sort_unstable();
        row.dedup();
    }

    DepsetConsumers {
        ds_active_tids,
        ds_pruned_tids,
        old_active_rdeps,
        old_pruned_rdeps,
    }
}

fn propagate_depset_tids(
    children: &[Vec<u32>],
    in_deg: &mut [u32],
    ds_tids: &mut [Vec<u32>],
) {
    let mut q = VecDeque::new();
    for (ds, &deg) in in_deg.iter().enumerate() {
        if deg == 0 {
            q.push_back(ds);
        }
    }
    while let Some(parent) = q.pop_front() {
        if !children[parent].is_empty() && !ds_tids[parent].is_empty() {
            let p_tids = ds_tids[parent].clone();
            for &child_u32 in &children[parent] {
                let child = child_u32 as usize;
                ds_tids[child].extend_from_slice(&p_tids);
                in_deg[child] -= 1;
                if in_deg[child] == 0 {
                    ds_tids[child].sort_unstable();
                    ds_tids[child].dedup();
                    q.push_back(child);
                }
            }
        } else {
            for &child_u32 in &children[parent] {
                let child = child_u32 as usize;
                in_deg[child] -= 1;
                if in_deg[child] == 0 {
                    ds_tids[child].sort_unstable();
                    ds_tids[child].dedup();
                    q.push_back(child);
                }
            }
        }
    }
    // Fallback least-fixed-point propagation when `depset_to_parents` contains a cycle.
    let cyclic_nodes: Vec<usize> = in_deg
        .iter()
        .enumerate()
        .filter_map(|(ds, &deg)| (deg > 0).then_some(ds))
        .collect();
    if !cyclic_nodes.is_empty() {
        for &ds in &cyclic_nodes {
            ds_tids[ds].sort_unstable();
            ds_tids[ds].dedup();
        }
        let mut changed = true;
        while changed {
            changed = false;
            for &parent in &cyclic_nodes {
                if ds_tids[parent].is_empty() {
                    continue;
                }
                let p_tids = ds_tids[parent].clone();
                for &child_u32 in &children[parent] {
                    let child = child_u32 as usize;
                    let old_len = ds_tids[child].len();
                    ds_tids[child].extend_from_slice(&p_tids);
                    ds_tids[child].sort_unstable();
                    ds_tids[child].dedup();
                    if ds_tids[child].len() != old_len {
                        changed = true;
                    }
                }
            }
        }
    }
}

impl Tgr1Index {
    /// Losslessly compiles an `SKR1` index into a collapsed `TGR1` target reverse graph,
    /// contracting all eliminated non-main-repo targets across every seed & edge (P0-3) and
    /// preserving pruned generated-artifact edges in `pruned_rdeps` (P0-1).
    pub fn from_skr1(skr1: &Skr1Index) -> Self {
        let num_old = skr1.targets.len();

        // 1. Identify retained main-repo targets and UTF-8-sorted packages.
        let mut pkg_set: BTreeSet<String> = skr1.packages.iter().cloned().collect();
        if pkg_set.is_empty() && !skr1.targets.is_empty() {
            pkg_set.insert(String::new());
        }
        let packages: Vec<String> = pkg_set.into_iter().collect();
        let pkg_to_new: FxHashMap<&str, u32> = packages
            .iter()
            .enumerate()
            .map(|(i, p)| (p.as_str(), i as u32))
            .collect();
        let old_pkg_to_new: Vec<u32> = skr1
            .packages
            .iter()
            .map(|p| *pkg_to_new.get(p.as_str()).unwrap_or(&0))
            .collect();

        let mut old_to_new: Vec<Option<u32>> = vec![None; num_old];
        let mut targets: Vec<Tgr1Target> = Vec::new();
        let mut lbl_to_new: FxHashMap<&str, u32> = FxHashMap::default();
        for (old_id, t) in skr1.targets.iter().enumerate() {
            if !t.label.starts_with("//") {
                continue;
            }
            let new_id = targets.len() as u32;
            old_to_new[old_id] = Some(new_id);
            lbl_to_new.insert(t.label.as_str(), new_id);
            let mut flags = 0u32;
            if (t.flags & TARGET_IS_TEST) != 0 {
                flags |= TGR1_TARGET_IS_TEST;
            }
            if (t.flags & TARGET_IS_MANUAL) != 0 {
                flags |= TGR1_TARGET_IS_MANUAL;
            }
            if (t.flags & TARGET_IS_MQ_BARRIER) != 0 {
                flags |= TGR1_TARGET_IS_MQ_BARRIER;
            }
            if (t.flags & TARGET_IS_MQ_ALWAYS_VERIFY) != 0 {
                flags |= TGR1_TARGET_IS_MQ_ALWAYS_VERIFY;
            }
            if (t.flags & TARGET_IS_MQ_IGNORE_AFFECTED) != 0 {
                flags |= TGR1_TARGET_IS_MQ_IGNORE_AFFECTED;
            }
            if (t.flags & TARGET_IS_TEST_SUITE) != 0 || t.rule_class == "test_suite" {
                flags |= TGR1_TARGET_IS_TEST_SUITE;
            }
            let clean_tags: Vec<String> = t
                .tags
                .iter()
                .filter(|tag| !tag.starts_with("skr1:suite="))
                .cloned()
                .collect();
            let new_pkg = old_pkg_to_new.get(t.pkg_id as usize).copied().unwrap_or(0);
            targets.push(Tgr1Target {
                label: t.label.clone(),
                pkg_id: new_pkg,
                rule_class: t.rule_class.clone(),
                flags,
                tags: clean_tags,
            });
        }
        let num_new = targets.len();

        // Mark `TGR1_TARGET_DISCOVERS_INPUTS` from actions (also track eliminated discovering
        // targets so step 5 propagates the flag to their contracted retained main targets).
        let mut all_discovers_covered = true;
        let mut old_discovers_tids: Vec<u32> = Vec::new();
        for (aid, act) in skr1.actions.iter().enumerate() {
            if act.discovers_inputs {
                if let Some(new_id) = old_to_new.get(act.target_id as usize).copied().flatten() {
                    targets[new_id as usize].flags |= TGR1_TARGET_DISCOVERS_INPUTS;
                } else if (act.target_id as usize) < num_old {
                    old_discovers_tids.push(act.target_id);
                }
                if (skr1.feature_flags & FEAT_DECLARED_OVERLAY) == 0
                    || (!skr1.declared_depset_to_actions.edges.is_empty()
                        && !skr1.declared_covered_actions.contains(&(aid as u32)))
                {
                    all_discovers_covered = false;
                }
            }
        }
        old_discovers_tids.sort_unstable();
        old_discovers_tids.dedup();

        // 2. Build direct suite_members CSR from `skr1:suite=<suite>` annotations (S4).
        let mut suite_adj: Vec<Vec<u32>> = vec![Vec::new(); num_new];
        for (old_id, t) in skr1.targets.iter().enumerate() {
            let Some(member_new) = old_to_new[old_id] else {
                continue;
            };
            for tag in &t.tags {
                if let Some(suite_lbl) = tag.strip_prefix("skr1:suite=")
                    && let Some(&suite_new) = lbl_to_new.get(suite_lbl)
                {
                    suite_adj[suite_new as usize].push(member_new);
                }
            }
        }
        for row in &mut suite_adj {
            row.sort_unstable();
            row.dedup();
        }

        // 3 & 4. Sparse witness-cut `DepSetOfFiles` -> target propagation and file seed maps.
        let num_ds = skr1.dep_set_count as usize;
        let DepsetConsumers {
            ds_active_tids,
            ds_pruned_tids,
            old_active_rdeps,
            old_pruned_rdeps,
        } = compute_depset_consumers(skr1);

        let mut raw_file_active: BTreeMap<String, BTreeSet<u32>> = BTreeMap::new();
        let mut raw_file_pruned: BTreeMap<String, BTreeSet<u32>> = BTreeMap::new();
        let mut raw_tree_active: BTreeMap<String, BTreeSet<u32>> = BTreeMap::new();

        for (art_id, art) in skr1.artifacts.iter().enumerate() {
            if art.path.is_empty() {
                continue;
            }
            let mut act_consumers = BTreeSet::new();
            let mut pru_consumers = BTreeSet::new();
            for &ds in skr1.art_to_depsets.neighbors(art_id) {
                if (ds as usize) < num_ds {
                    act_consumers.extend(&ds_active_tids[ds as usize]);
                    pru_consumers.extend(&ds_pruned_tids[ds as usize]);
                }
            }
            if art.is_tree {
                let norm = art.path.trim_end_matches('/').to_string();
                // P0.7: Fold both active and pruned tree consumers so contraction is a
                // sound superset of SKR1 under stale drift without extra CSR bloat.
                if !act_consumers.is_empty() || !pru_consumers.is_empty() {
                    let e = raw_tree_active.entry(norm).or_default();
                    e.extend(&act_consumers);
                    e.extend(&pru_consumers);
                }
            } else {
                if !act_consumers.is_empty() {
                    raw_file_active
                        .entry(art.path.clone())
                        .or_default()
                        .extend(&act_consumers);
                }
                if !pru_consumers.is_empty() {
                    raw_file_pruned
                        .entry(art.path.clone())
                        .or_default()
                        .extend(pru_consumers.difference(&act_consumers).copied());
                }
            }
        }

        // 5. P0-3: Memoized contraction of eliminated non-main targets to their first retained
        //    main-repo successors (`O(V_ext + E_ext)` total via reverse-topological DP + cyclic
        //    fallback, avoiding `O(V_ext^2)` on deep external chains `@@ext_0 -> ... -> @@ext_k`).
        let contract_active = contract_eliminated_dag(&old_active_rdeps, &old_to_new);
        let contract_all = if old_pruned_rdeps.iter().all(Vec::is_empty) {
            None
        } else {
            let mut merged: Vec<Vec<u32>> = vec![Vec::new(); num_old];
            for u in 0..num_old {
                if old_to_new[u].is_none() {
                    let row = &mut merged[u];
                    row.extend_from_slice(&old_active_rdeps[u]);
                    row.extend_from_slice(&old_pruned_rdeps[u]);
                    row.sort_unstable();
                    row.dedup();
                }
            }
            Some(contract_eliminated_dag(&merged, &old_to_new))
        };
        let contract_old_to_new = |old_tid: u32| -> (Vec<u32>, Vec<u32>) {
            let idx = old_tid as usize;
            if let Some(nid) = old_to_new[idx] {
                return (vec![nid], Vec::new());
            }
            let ra = contract_active[idx].clone();
            let rp = if let Some(ref all_map) = contract_all {
                all_map[idx]
                    .iter()
                    .copied()
                    .filter(|nid| ra.binary_search(nid).is_err())
                    .collect()
            } else {
                Vec::new()
            };
            (ra, rp)
        };

        // Propagate `TGR1_TARGET_DISCOVERS_INPUTS` across eliminated external/non-main targets
        // so stale-drift uncovered-overlay guards and `!has_include_roots` seeding stay sound.
        for old_tid in old_discovers_tids {
            let (ra, rp) = contract_old_to_new(old_tid);
            for nid in ra.into_iter().chain(rp) {
                targets[nid as usize].flags |= TGR1_TARGET_DISCOVERS_INPUTS;
            }
        }

        let mut target_rdeps_adj: Vec<Vec<u32>> = vec![Vec::new(); num_new];
        let mut pruned_rdeps_adj: Vec<Vec<u32>> = vec![Vec::new(); num_new];
        for old_u in 0..num_old {
            let Some(new_u) = old_to_new[old_u] else {
                continue;
            };
            for &old_v in &old_active_rdeps[old_u] {
                let (ra, rp) = contract_old_to_new(old_v);
                for r in ra {
                    if r != new_u {
                        target_rdeps_adj[new_u as usize].push(r);
                    }
                }
                for r in rp {
                    if r != new_u {
                        pruned_rdeps_adj[new_u as usize].push(r);
                    }
                }
            }
            for &old_v in &old_pruned_rdeps[old_u] {
                let (ra, rp) = contract_old_to_new(old_v);
                for r in ra.into_iter().chain(rp) {
                    if r != new_u {
                        pruned_rdeps_adj[new_u as usize].push(r);
                    }
                }
            }
        }
        for (u, row) in target_rdeps_adj.iter_mut().enumerate() {
            row.sort_unstable();
            row.dedup();
            let active_set: FxHashSet<u32> = row.iter().copied().collect();
            let p_row = &mut pruned_rdeps_adj[u];
            p_row.retain(|x| !active_set.contains(x));
            p_row.sort_unstable();
            p_row.dedup();
        }

        // 6. Contract all leaf seed maps into UTF-8 strictly sorted tables.
        let mut files_map: BTreeMap<String, BTreeSet<u32>> = BTreeMap::new();
        let mut pruned_files_map: BTreeMap<String, BTreeSet<u32>> = BTreeMap::new();
        for (path, old_set) in raw_file_active {
            for old_t in old_set {
                let (ra, rp) = contract_old_to_new(old_t);
                if !ra.is_empty() {
                    files_map.entry(path.clone()).or_default().extend(ra);
                }
                if !rp.is_empty() {
                    pruned_files_map.entry(path.clone()).or_default().extend(rp);
                }
            }
        }
        for (path, old_set) in raw_file_pruned {
            for old_t in old_set {
                let (ra, rp) = contract_old_to_new(old_t);
                let all: Vec<u32> = ra.into_iter().chain(rp).collect();
                if !all.is_empty() {
                    pruned_files_map
                        .entry(path.clone())
                        .or_default()
                        .extend(all);
                }
            }
        }
        pruned_files_map.retain(|p, set| {
            if let Some(active) = files_map.get(p) {
                set.retain(|t| !active.contains(t));
            }
            !set.is_empty()
        });

        let mut file_deps_map: BTreeMap<String, (BTreeSet<u32>, BTreeSet<u32>)> = BTreeMap::new();
        for (i, path) in skr1.file_dep_paths.iter().enumerate() {
            let entry = file_deps_map.entry(path.clone()).or_default();
            for &op in skr1.file_dep_pkgs.neighbors(i) {
                if let Some(&np) = old_pkg_to_new.get(op as usize) {
                    entry.0.insert(np);
                }
            }
            for &ot in skr1.file_dep_targets.neighbors(i) {
                let (ra, rp) = contract_old_to_new(ot);
                for r in ra.into_iter().chain(rp) {
                    // Lossless dedup: `eval_raw` already seeds every target in `entry.0` via `pkg_targets`.
                    if !entry.0.contains(&targets[r as usize].pkg_id) {
                        entry.1.insert(r);
                    }
                }
            }
        }

        let mut dirs_map: BTreeMap<
            String,
            (BTreeSet<u32>, BTreeSet<u32>, BTreeSet<u32>, BTreeSet<u32>),
        > = BTreeMap::new();
        for (i, dir) in skr1.listing_dir_paths.iter().enumerate() {
            let norm = dir.trim_end_matches('/').to_string();
            let e = dirs_map.entry(norm).or_default();
            for &op in skr1.listing_dir_pkgs.neighbors(i) {
                if let Some(&np) = old_pkg_to_new.get(op as usize) {
                    e.0.insert(np);
                }
            }
            for &ot in skr1.listing_dir_targets.neighbors(i) {
                let (ra, rp) = contract_old_to_new(ot);
                for r in ra.into_iter().chain(rp) {
                    if !e.0.contains(&targets[r as usize].pkg_id) {
                        e.1.insert(r);
                    }
                }
            }
        }
        for (i, dir) in skr1.include_root_dirs.iter().enumerate() {
            let norm = dir.trim_end_matches('/').to_string();
            let e = dirs_map.entry(norm).or_default();
            for &ot in skr1.include_root_targets.neighbors(i) {
                let (ra, rp) = contract_old_to_new(ot);
                e.2.extend(ra.into_iter().chain(rp));
            }
        }
        for (dir, old_set) in raw_tree_active {
            let e = dirs_map.entry(dir).or_default();
            for ot in old_set {
                let (ra, rp) = contract_old_to_new(ot);
                e.3.extend(ra.into_iter().chain(rp));
            }
        }

        let mut ext_map: BTreeMap<String, BTreeSet<u32>> = BTreeMap::new();
        for (i, repo) in skr1.ext_repo_names.iter().enumerate() {
            let e = ext_map.entry(repo.clone()).or_default();
            for &ot in skr1.ext_repo_targets.neighbors(i) {
                let (ra, rp) = contract_old_to_new(ot);
                e.extend(ra.into_iter().chain(rp));
            }
        }

        // Convert BTreeMaps into parallel sorted Vecs + CSRs.
        let (file_paths, file_targets) = map_to_csr(files_map);
        let (pruned_file_paths, pruned_file_targets) = map_to_csr(pruned_files_map);

        let mut file_dep_paths = Vec::with_capacity(file_deps_map.len());
        let mut fd_pkgs_adj = Vec::with_capacity(file_deps_map.len());
        let mut fd_tgts_adj = Vec::with_capacity(file_deps_map.len());
        for (p, (ps, ts)) in file_deps_map {
            file_dep_paths.push(p);
            fd_pkgs_adj.push(ps.into_iter().collect());
            fd_tgts_adj.push(ts.into_iter().collect());
        }

        let mut dir_paths = Vec::with_capacity(dirs_map.len());
        let mut d_lp = Vec::with_capacity(dirs_map.len());
        let mut d_lt = Vec::with_capacity(dirs_map.len());
        let mut d_it = Vec::with_capacity(dirs_map.len());
        let mut d_tt = Vec::with_capacity(dirs_map.len());
        for (d, (lp, lt, it, tt)) in dirs_map {
            dir_paths.push(d);
            d_lp.push(lp.into_iter().collect());
            d_lt.push(lt.into_iter().collect());
            d_it.push(it.into_iter().collect());
            d_tt.push(tt.into_iter().collect());
        }

        let (ext_repo_names, ext_repo_targets) = map_to_csr(ext_map);

        let mut feature_flags = 0u32;
        if (skr1.feature_flags & FEAT_FILE_DEPS) != 0 {
            feature_flags |= TGR1_FEAT_FILE_DEPS;
        }
        if (skr1.feature_flags & FEAT_LISTING_DEPS) != 0 {
            feature_flags |= TGR1_FEAT_LISTING_DEPS;
        }
        if (skr1.feature_flags & FEAT_DECLARED_OVERLAY) != 0 && all_discovers_covered {
            feature_flags |= TGR1_FEAT_DECLARED_EXTRA;
        }
        if (skr1.feature_flags & FEAT_INCLUDE_ROOTS) != 0 {
            feature_flags |= TGR1_FEAT_INCLUDE_ROOTS;
        }
        if (skr1.feature_flags & FEAT_TARGET_META) != 0 {
            feature_flags |= TGR1_FEAT_TARGET_META;
        }
        if (skr1.feature_flags & FEAT_WORKSPACE_COMPLETE) != 0 {
            feature_flags |= TGR1_FEAT_WORKSPACE_COMPLETE;
        }

        Tgr1Index::admit(Tgr1IndexRaw {
            feature_flags,
            created_at_secs: skr1.created_at_secs,
            baseline_sha: skr1.baseline_sha.clone(),
            flags_hash: skr1.flags_hash.clone(),
            packages,
            targets,
            suite_members: Csr::from_adj(&suite_adj),
            target_rdeps: Csr::from_adj(&target_rdeps_adj),
            pruned_rdeps: Csr::from_adj(&pruned_rdeps_adj),
            file_paths,
            file_targets,
            pruned_file_paths,
            pruned_file_targets,
            file_dep_paths,
            file_dep_pkgs: Csr::from_adj(&fd_pkgs_adj),
            file_dep_targets: Csr::from_adj(&fd_tgts_adj),
            dir_paths,
            dir_listing_pkgs: Csr::from_adj(&d_lp),
            dir_listing_targets: Csr::from_adj(&d_lt),
            dir_include_targets: Csr::from_adj(&d_it),
            dir_tree_targets: Csr::from_adj(&d_tt),
            ext_repo_names,
            ext_repo_targets,
        })
        .expect("contracted TGR1 must satisfy all admission invariants")
    }
}

fn map_to_csr(map: BTreeMap<String, BTreeSet<u32>>) -> (Vec<String>, Csr) {
    let mut keys = Vec::with_capacity(map.len());
    let mut adj = Vec::with_capacity(map.len());
    for (k, v) in map {
        keys.push(k);
        adj.push(v.into_iter().collect());
    }
    (keys, Csr::from_adj(&adj))
}

/// Computes, for every eliminated node `u` (`old_to_new[u].is_none()`), the sorted set of first
/// retained (`old_to_new[v].is_some()`) successors reachable from `u` along `edges` in
/// `O(V_ext + E_ext)` time via reverse-topological DP with a least-fixed-point cycle fallback.
fn contract_eliminated_dag(edges: &[Vec<u32>], old_to_new: &[Option<u32>]) -> Vec<Vec<u32>> {
    let n = edges.len();
    let mut reached: Vec<Vec<u32>> = vec![Vec::new(); n];
    let mut rev_elim: Vec<Vec<u32>> = vec![Vec::new(); n];
    let mut out_deg = vec![0u32; n];

    for u in 0..n {
        if old_to_new[u].is_some() {
            continue;
        }
        for &v in &edges[u] {
            let vi = v as usize;
            if vi >= n {
                continue;
            }
            if let Some(nid) = old_to_new[vi] {
                reached[u].push(nid);
            } else if vi != u {
                rev_elim[vi].push(u as u32);
                out_deg[u] += 1;
            }
        }
        reached[u].sort_unstable();
        reached[u].dedup();
    }

    let mut q = VecDeque::new();
    for u in 0..n {
        if old_to_new[u].is_none() && out_deg[u] == 0 {
            q.push_back(u);
        }
    }
    while let Some(v) = q.pop_front() {
        let v_reach = if !rev_elim[v].is_empty() && !reached[v].is_empty() {
            Some(reached[v].clone())
        } else {
            None
        };
        for &u_u32 in &rev_elim[v] {
            let u = u_u32 as usize;
            if let Some(ref vr) = v_reach {
                reached[u].extend_from_slice(vr);
            }
            out_deg[u] -= 1;
            if out_deg[u] == 0 {
                reached[u].sort_unstable();
                reached[u].dedup();
                q.push_back(u);
            }
        }
    }

    // Cycle fallback for any eliminated SCC with remaining `out_deg > 0`.
    let cyclic: Vec<usize> = (0..n)
        .filter(|&u| old_to_new[u].is_none() && out_deg[u] > 0)
        .collect();
    if !cyclic.is_empty() {
        for &u in &cyclic {
            reached[u].sort_unstable();
            reached[u].dedup();
        }
        let mut changed = true;
        while changed {
            changed = false;
            for &u in &cyclic {
                let old_len = reached[u].len();
                let mut add = Vec::new();
                for &v in &edges[u] {
                    let vi = v as usize;
                    if vi < n && old_to_new[vi].is_none() && !reached[vi].is_empty() {
                        add.extend_from_slice(&reached[vi]);
                    }
                }
                if !add.is_empty() {
                    reached[u].extend_from_slice(&add);
                    reached[u].sort_unstable();
                    reached[u].dedup();
                    if reached[u].len() != old_len {
                        changed = true;
                    }
                }
            }
        }
    }
    reached
}
