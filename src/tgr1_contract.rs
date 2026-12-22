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
    Tgr1Target,
};
use crate::wire::Csr;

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

        // 3. Propagate DepSetOfFiles -> old target IDs (active and pruned separately) in O(V + E).
        let num_ds = skr1.dep_set_count as usize;
        let mut ds_active_tids: Vec<Vec<u32>> = vec![Vec::new(); num_ds];
        let mut ds_pruned_tids: Vec<Vec<u32>> = vec![Vec::new(); num_ds];
        let mut ds_in_deg = vec![0u32; num_ds];
        let mut ds_children: Vec<Vec<u32>> = vec![Vec::new(); num_ds];
        for child in 0..num_ds {
            for &parent in skr1.depset_to_parents.neighbors(child) {
                if (parent as usize) < num_ds {
                    ds_children[parent as usize].push(child as u32);
                    ds_in_deg[child] += 1;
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
                }
            }
            ds_active_tids[child].sort_unstable();
            ds_active_tids[child].dedup();
            ds_pruned_tids[child].sort_unstable();
            ds_pruned_tids[child].dedup();
        }
        // Top-down propagation along `parent -> child` so each depset inherits all parent action owners.
        let mut q = VecDeque::new();
        for (ds, &deg) in ds_in_deg.iter().enumerate() {
            if deg == 0 {
                q.push_back(ds);
            }
        }
        while let Some(parent) = q.pop_front() {
            let p_act = ds_active_tids[parent].clone();
            let p_pru = ds_pruned_tids[parent].clone();
            for &child_u32 in &ds_children[parent] {
                let child = child_u32 as usize;
                if !p_act.is_empty() {
                    ds_active_tids[child].extend_from_slice(&p_act);
                }
                if !p_pru.is_empty() {
                    ds_pruned_tids[child].extend_from_slice(&p_pru);
                }
                ds_in_deg[child] -= 1;
                if ds_in_deg[child] == 0 {
                    ds_active_tids[child].sort_unstable();
                    ds_active_tids[child].dedup();
                    ds_pruned_tids[child].sort_unstable();
                    ds_pruned_tids[child].dedup();
                    q.push_back(child);
                }
            }
        }
        // Fallback least-fixed-point propagation when `depset_to_parents` contains a cycle
        // (Kahn leaves cyclic/downstream depsets with `ds_in_deg > 0`; without this, their
        // parent action owners would be silently dropped and violate `SKR1 ⊆ TGR1`).
        let cyclic_nodes: Vec<usize> = ds_in_deg
            .iter()
            .enumerate()
            .filter_map(|(ds, &deg)| (deg > 0).then_some(ds))
            .collect();
        if !cyclic_nodes.is_empty() {
            for &ds in &cyclic_nodes {
                ds_active_tids[ds].sort_unstable();
                ds_active_tids[ds].dedup();
                ds_pruned_tids[ds].sort_unstable();
                ds_pruned_tids[ds].dedup();
            }
            let mut changed = true;
            while changed {
                changed = false;
                for &parent in &cyclic_nodes {
                    if ds_active_tids[parent].is_empty() && ds_pruned_tids[parent].is_empty() {
                        continue;
                    }
                    let p_act = ds_active_tids[parent].clone();
                    let p_pru = ds_pruned_tids[parent].clone();
                    for &child_u32 in &ds_children[parent] {
                        let child = child_u32 as usize;
                        let old_a = ds_active_tids[child].len();
                        let old_p = ds_pruned_tids[child].len();
                        if !p_act.is_empty() {
                            ds_active_tids[child].extend_from_slice(&p_act);
                            ds_active_tids[child].sort_unstable();
                            ds_active_tids[child].dedup();
                        }
                        if !p_pru.is_empty() {
                            ds_pruned_tids[child].extend_from_slice(&p_pru);
                            ds_pruned_tids[child].sort_unstable();
                            ds_pruned_tids[child].dedup();
                        }
                        if ds_active_tids[child].len() != old_a
                            || ds_pruned_tids[child].len() != old_p
                        {
                            changed = true;
                        }
                    }
                }
            }
        }

        // 4. Build old-target-level active & pruned edges + artifact producer map.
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

        let mut old_active_rdeps: Vec<Vec<u32>> = vec![Vec::new(); num_old];
        let mut old_pruned_rdeps: Vec<Vec<u32>> = vec![Vec::new(); num_old];
        let mut raw_file_active: BTreeMap<String, BTreeSet<u32>> = BTreeMap::new();
        let mut raw_file_pruned: BTreeMap<String, BTreeSet<u32>> = BTreeMap::new();
        let mut raw_tree_active: BTreeMap<String, BTreeSet<u32>> = BTreeMap::new();

        for (art_id, art) in skr1.artifacts.iter().enumerate() {
            let mut act_consumers = BTreeSet::new();
            let mut pru_consumers = BTreeSet::new();
            for &ds in skr1.art_to_depsets.neighbors(art_id) {
                if (ds as usize) < num_ds {
                    act_consumers.extend(&ds_active_tids[ds as usize]);
                    pru_consumers.extend(&ds_pruned_tids[ds as usize]);
                }
            }
            if !art_producers[art_id].is_empty() {
                for &prod in &art_producers[art_id] {
                    for &cons in &act_consumers {
                        if cons != prod {
                            old_active_rdeps[prod as usize].push(cons);
                        }
                    }
                    for &cons in &pru_consumers {
                        if cons != prod && !act_consumers.contains(&cons) {
                            old_pruned_rdeps[prod as usize].push(cons);
                        }
                    }
                }
            }
            if !art.path.is_empty() {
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
        }
        for row in &mut old_active_rdeps {
            row.sort_unstable();
            row.dedup();
        }
        for row in &mut old_pruned_rdeps {
            row.sort_unstable();
            row.dedup();
        }

        // 5. P0-3: Contract eliminated non-main targets to their first retained main-repo successors.
        let contract_old_to_new = |old_tid: u32, allow_pruned: bool| -> (Vec<u32>, Vec<u32>) {
            if let Some(nid) = old_to_new[old_tid as usize] {
                return (vec![nid], Vec::new());
            }
            let mut ret_active = BTreeSet::new();
            let mut ret_pruned = BTreeSet::new();
            let mut seen_a = FxHashSet::default();
            let mut q_a = VecDeque::new();
            seen_a.insert(old_tid);
            q_a.push_back(old_tid);
            while let Some(u) = q_a.pop_front() {
                for &v in &old_active_rdeps[u as usize] {
                    if let Some(nid) = old_to_new[v as usize] {
                        ret_active.insert(nid);
                    } else if seen_a.insert(v) {
                        q_a.push_back(v);
                    }
                }
            }
            if allow_pruned {
                let mut seen_p = FxHashSet::default();
                let mut q_p = VecDeque::new();
                seen_p.insert(old_tid);
                q_p.push_back(old_tid);
                while let Some(u) = q_p.pop_front() {
                    for &v in old_active_rdeps[u as usize]
                        .iter()
                        .chain(old_pruned_rdeps[u as usize].iter())
                    {
                        if let Some(nid) = old_to_new[v as usize] {
                            if !ret_active.contains(&nid) {
                                ret_pruned.insert(nid);
                            }
                        } else if seen_p.insert(v) {
                            q_p.push_back(v);
                        }
                    }
                }
            }
            (
                ret_active.into_iter().collect(),
                ret_pruned.into_iter().collect(),
            )
        };

        // Propagate `TGR1_TARGET_DISCOVERS_INPUTS` across eliminated external/non-main targets
        // so stale-drift uncovered-overlay guards and `!has_include_roots` seeding stay sound.
        for old_tid in old_discovers_tids {
            let (ra, rp) = contract_old_to_new(old_tid, true);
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
                let (ra, rp) = contract_old_to_new(old_v, true);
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
                let (ra, rp) = contract_old_to_new(old_v, true);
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
                let (ra, rp) = contract_old_to_new(old_t, true);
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
                let (ra, rp) = contract_old_to_new(old_t, true);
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
                let (ra, rp) = contract_old_to_new(ot, true);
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
                let (ra, rp) = contract_old_to_new(ot, true);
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
                let (ra, rp) = contract_old_to_new(ot, true);
                e.2.extend(ra.into_iter().chain(rp));
            }
        }
        for (dir, old_set) in raw_tree_active {
            let e = dirs_map.entry(dir).or_default();
            for ot in old_set {
                let (ra, rp) = contract_old_to_new(ot, true);
                e.3.extend(ra.into_iter().chain(rp));
            }
        }

        let mut ext_map: BTreeMap<String, BTreeSet<u32>> = BTreeMap::new();
        for (i, repo) in skr1.ext_repo_names.iter().enumerate() {
            let e = ext_map.entry(repo.clone()).or_default();
            for &ot in skr1.ext_repo_targets.neighbors(i) {
                let (ra, rp) = contract_old_to_new(ot, true);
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

        let mut out = Self {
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
            pkg_targets: Csr::default(),
            member_to_suites: Csr::default(),
            label_to_target: FxHashMap::default(),
        };
        out.rebuild_derived();
        out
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
