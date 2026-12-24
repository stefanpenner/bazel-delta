//! Offline action-graph enrichment: Bazel `aquery` + optional `query` metadata -> `Skr1Index`.

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::path::Path;
use std::time::{SystemTime, UNIX_EPOCH};

use rustc_hash::{FxHashMap, FxHashSet};

use crate::aquery::InvertedActionIndex;
use crate::graph::{BuildGraph, TargetKind};
use crate::label::package_of;
use crate::skr1::{
    FEAT_DECLARED_OVERLAY, FEAT_FILE_DEPS, FEAT_INCLUDE_ROOTS, FEAT_TARGET_META, Skr1Action, Skr1Artifact, Skr1Index, Skr1Target, TARGET_IS_MANUAL,
    TARGET_IS_MQ_ALWAYS_VERIFY, TARGET_IS_MQ_BARRIER, TARGET_IS_MQ_IGNORE_AFFECTED, TARGET_IS_TEST,
    TARGET_IS_TEST_SUITE,
};
use crate::wire::Csr;


impl Skr1Index {
    /// Builds a complete `Skr1Index` from an `InvertedActionIndex` (from `aquery`) plus an
    /// optional `BuildGraph` (from `bazel query --output=streamed_proto`) that enriches target
    /// tags (`manual`, `mq-barrier`, `mq-always-verify`, `mq-ignore-affected`, `test_suite`),
    /// `BUILD` package FileDeps, and `.bzl` `subinclude` FileDeps.
    pub fn from_action_index(
        aquery: &InvertedActionIndex,
        query_graph: Option<&BuildGraph>,
    ) -> Self {
        let mut feature_flags = FEAT_INCLUDE_ROOTS;
        // A27: Only set `FEAT_DECLARED_OVERLAY` when ALL discovering actions are covered
        // (either single-pass `--include_pruned_inputs` OR every discovering action has overlay edges).
        let all_discovering_covered = aquery.includes_declared_inputs
            || (!aquery.declared_depset_to_actions.is_empty()
                && aquery
                    .actions
                    .iter()
                    .filter(|a| a.discovers_inputs && !a.target_label.is_empty())
                    .all(|a| !a.declared_extra_dep_set_ids.is_empty()));
        if all_discovering_covered {
            feature_flags |= FEAT_DECLARED_OVERLAY;
        }

        // 1. Collect packages and targets.
        let mut pkg_set: BTreeSet<String> = aquery.known_packages.clone();
        let mut target_meta_map: BTreeMap<String, (String, u32, Vec<String>)> = BTreeMap::new();

        for act in &aquery.actions {
            if act.target_label.is_empty() {
                continue;
            }
            let norm_lbl = crate::label::normalize_label(&act.target_label).into_owned();
            if let Some(pkg) = package_of(&norm_lbl) {
                pkg_set.insert(pkg.to_string());
            }
            let entry = target_meta_map
                .entry(norm_lbl)
                .or_insert_with(|| (String::new(), 0, Vec::new()));
            if act.mnemonic == "TestRunner" {
                entry.1 |= TARGET_IS_TEST;
            }
        }

        // Enrich with `BuildGraph` (tags, rule classes, suites, manual, .bzl subincludes).
        let mut file_dep_pkgs_map: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
        let mut file_dep_targets_map: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();

        if let Some(g) = query_graph {
            feature_flags |= FEAT_TARGET_META | FEAT_FILE_DEPS;
            let mut source_node_rel_path: FxHashMap<u32, String> =
                FxHashMap::with_capacity_and_hasher(g.path_to_source_node.len(), Default::default());
            for (rel_path, &nid) in &g.path_to_source_node {
                source_node_rel_path.insert(nid.0, rel_path.clone());
            }
            for node in &g.nodes {
                if node.kind != TargetKind::Rule {
                    continue;
                }
                let lbl = g.interner.resolve(node.label).to_string();
                let rc = node
                    .rule_class
                    .map(|s| g.interner.resolve(s).to_string())
                    .unwrap_or_default();
                let tags: Vec<String> = node
                    .tags
                    .iter()
                    .map(|&s| g.interner.resolve(s).to_string())
                    .collect();
                let mut tflags = 0u32;
                if rc.ends_with("_test") || rc == "test_suite" {
                    tflags |= TARGET_IS_TEST;
                }
                if rc == "test_suite" {
                    tflags |= TARGET_IS_TEST_SUITE;
                }
                for tag in &tags {
                    match tag.as_str() {
                        "manual" => tflags |= TARGET_IS_MANUAL,
                        "mq-barrier" => tflags |= TARGET_IS_MQ_BARRIER,
                        "mq-always-verify" => tflags |= TARGET_IS_MQ_ALWAYS_VERIFY,
                        "mq-ignore-affected" => tflags |= TARGET_IS_MQ_IGNORE_AFFECTED,
                        _ => {}
                    }
                }
                if let Some(pkg) = package_of(&lbl) {
                    pkg_set.insert(pkg.to_string());
                    // Register BUILD & BUILD.bazel FileDeps for this package.
                    let b1 = if pkg.is_empty() {
                        "BUILD".to_string()
                    } else {
                        format!("{pkg}/BUILD")
                    };
                    let b2 = if pkg.is_empty() {
                        "BUILD.bazel".to_string()
                    } else {
                        format!("{pkg}/BUILD.bazel")
                    };
                    file_dep_pkgs_map.entry(b1.clone()).or_default().insert(pkg.to_string());
                    file_dep_pkgs_map.entry(b2.clone()).or_default().insert(pkg.to_string());
                    file_dep_targets_map.entry(b1).or_default().insert(lbl.clone());
                    file_dep_targets_map.entry(b2).or_default().insert(lbl.clone());
                }

                let entry = target_meta_map
                    .entry(lbl.clone())
                    .or_insert_with(|| (rc.clone(), 0, Vec::new()));
                if entry.0.is_empty() {
                    entry.0 = rc;
                }
                entry.1 |= tflags;
                entry.2 = tags;

                // Record `.bzl` subinclude FileDeps using workspace-relative paths.
                for &dep_id in &node.deps {
                    if let Some(rel) = source_node_rel_path.get(&dep_id.0)
                        && rel.ends_with(".bzl")
                    {
                        if let Some(pkg) = package_of(&lbl) {
                            file_dep_pkgs_map
                                .entry(rel.clone())
                                .or_default()
                                .insert(pkg.to_string());
                        }
                        file_dep_targets_map
                            .entry(rel.clone())
                            .or_default()
                            .insert(lbl.clone());
                    }
                }
            }

            // Tag transitive members of every `test_suite` with `skr1:suite=<suite>` so
            // `--include-suite` and `mq-impact --universe <suite>` bypass `manual` without
            // needing Bazel or changing the SKR1 v1 binary wire format.
            for (i, node) in g.nodes.iter().enumerate() {
                if node.kind == TargetKind::Rule
                    && node.rule_class.map(|s| g.interner.resolve(s)) == Some("test_suite")
                {
                    let suite_lbl = g.label_of(crate::graph::NodeId(i as u32)).to_string();
                    let suite_tag = format!("skr1:suite={suite_lbl}");
                    for mid in g.expand_suites(std::slice::from_ref(&suite_lbl)) {
                        let mlbl = g.label_of(mid);
                        if let Some((_, _, mtags)) = target_meta_map.get_mut(mlbl)
                            && !mtags.contains(&suite_tag)
                        {
                            mtags.push(suite_tag.clone());
                        }
                    }
                }
            }
        } else {
            // Even without query_graph, register `pkg/BUILD` and `pkg/BUILD.bazel` for known packages.
            for (lbl, _) in &target_meta_map {
                if let Some(pkg) = package_of(lbl) {
                    for base in ["BUILD", "BUILD.bazel"] {
                        let p = if pkg.is_empty() {
                            base.to_string()
                        } else {
                            format!("{pkg}/{base}")
                        };
                        file_dep_pkgs_map
                            .entry(p.clone())
                            .or_default()
                            .insert(pkg.to_string());
                        file_dep_targets_map
                            .entry(p)
                            .or_default()
                            .insert(lbl.clone());
                    }
                }
            }
        }

        let packages: Vec<String> = pkg_set.into_iter().collect();
        let pkg_to_id: FxHashMap<String, u32> = packages
            .iter()
            .enumerate()
            .map(|(i, p)| (p.clone(), i as u32))
            .collect();

        let mut targets = Vec::with_capacity(target_meta_map.len());
        let mut label_to_target: FxHashMap<String, u32> =
            FxHashMap::with_capacity_and_hasher(target_meta_map.len(), Default::default());
        for (lbl, (rc, tflags, tags)) in target_meta_map {
            let pkg_id = package_of(&lbl)
                .and_then(|p| pkg_to_id.get(p).copied())
                .unwrap_or(0);
            let tid = targets.len() as u32;
            label_to_target.insert(lbl.clone(), tid);
            targets.push(Skr1Target {
                label: lbl,
                pkg_id,
                rule_class: rc,
                flags: tflags,
                tags,
            });
        }

        // 2. Compact Artifact IDs -> dense `0..N_art`.
        let tree_id_set: FxHashSet<u32> = aquery
            .tree_artifact_prefixes
            .iter()
            .map(|(_, id)| *id)
            .collect();
        let mut sorted_raw_arts: Vec<(u32, &String)> = aquery
            .artifact_paths
            .iter()
            .map(|(&id, p)| (id, p))
            .collect();
        sorted_raw_arts.sort_unstable_by(|a, b| a.1.cmp(b.1).then_with(|| a.0.cmp(&b.0)));

        let mut old_art_to_new: FxHashMap<u32, u32> =
            FxHashMap::with_capacity_and_hasher(sorted_raw_arts.len(), Default::default());
        let mut artifacts = Vec::with_capacity(sorted_raw_arts.len());
        for (old_id, path) in sorted_raw_arts {
            let new_id = artifacts.len() as u32;
            old_art_to_new.insert(old_id, new_id);
            artifacts.push(Skr1Artifact {
                path: path.clone(),
                is_tree: tree_id_set.contains(&old_id),
            });
        }

        // 3. Compact DepSet IDs -> dense `0..N_ds`.
        let mut ds_id_set: FxHashSet<u32> = FxHashSet::default();
        for dss in aquery.artifact_to_depsets.values() {
            ds_id_set.extend(dss.iter().copied());
        }
        for (&c, ps) in &aquery.depset_to_parents {
            ds_id_set.insert(c);
            ds_id_set.extend(ps.iter().copied());
        }
        ds_id_set.extend(aquery.depset_to_actions.keys().copied());
        ds_id_set.extend(aquery.declared_depset_to_actions.keys().copied());
        let mut sorted_ds: Vec<u32> = ds_id_set.into_iter().collect();
        sorted_ds.sort_unstable();
        let old_ds_to_new: FxHashMap<u32, u32> = sorted_ds
            .iter()
            .enumerate()
            .map(|(i, &old)| (old, i as u32))
            .collect();
        let n_ds = sorted_ds.len();

        // 4. Compact live Actions -> dense `0..N_act`.
        let mut old_act_to_new: FxHashMap<usize, u32> = FxHashMap::default();
        let mut actions = Vec::with_capacity(aquery.actions.len());
        let mut action_out_adj: Vec<Vec<u32>> = Vec::with_capacity(aquery.actions.len());
        for (old_idx, act) in aquery.actions.iter().enumerate() {
            if act.target_label.is_empty() {
                continue;
            }
            let norm_lbl = crate::label::normalize_label(&act.target_label);
            let Some(&tid) = label_to_target.get(norm_lbl.as_ref()) else {
                continue;
            };
            let new_idx = actions.len() as u32;
            old_act_to_new.insert(old_idx, new_idx);
            let mut outs: Vec<u32> = act
                .output_artifact_ids
                .iter()
                .filter_map(|id| old_art_to_new.get(id).copied())
                .collect();
            outs.sort_unstable();
            outs.dedup();
            action_out_adj.push(outs);
            actions.push(Skr1Action {
                target_id: tid,
                mnemonic: act.mnemonic.clone(),
                discovers_inputs: act.discovers_inputs,
                is_no_cache: act.is_no_cache,
            });
        }

        // 5. Build dense CSR arrays for the DepSet DAG.
        let mut art_ds_adj = vec![Vec::new(); artifacts.len()];
        for (&old_art, dss) in &aquery.artifact_to_depsets {
            if let Some(&na) = old_art_to_new.get(&old_art) {
                let row = &mut art_ds_adj[na as usize];
                for &old_ds in dss {
                    if let Some(&nd) = old_ds_to_new.get(&old_ds) {
                        row.push(nd);
                    }
                }
                row.sort_unstable();
                row.dedup();
            }
        }
        let mut ds_parent_adj = vec![Vec::new(); n_ds];
        for (&old_c, ps) in &aquery.depset_to_parents {
            if let Some(&nc) = old_ds_to_new.get(&old_c) {
                let row = &mut ds_parent_adj[nc as usize];
                for &old_p in ps {
                    if let Some(&np) = old_ds_to_new.get(&old_p) {
                        row.push(np);
                    }
                }
                row.sort_unstable();
                row.dedup();
            }
        }
        let mut ds_act_adj = vec![Vec::new(); n_ds];
        for (&old_ds, acts) in &aquery.depset_to_actions {
            if let Some(&nd) = old_ds_to_new.get(&old_ds) {
                let row = &mut ds_act_adj[nd as usize];
                for &old_act in acts {
                    if let Some(&na) = old_act_to_new.get(&old_act) {
                        row.push(na);
                    }
                }
                row.sort_unstable();
                row.dedup();
            }
        }
        let mut decl_ds_act_adj = vec![Vec::new(); n_ds];
        for (&old_ds, acts) in &aquery.declared_depset_to_actions {
            if let Some(&nd) = old_ds_to_new.get(&old_ds) {
                let row = &mut decl_ds_act_adj[nd as usize];
                for &old_act in acts {
                    if let Some(&na) = old_act_to_new.get(&old_act) {
                        row.push(na);
                    }
                }
                row.sort_unstable();
                row.dedup();
            }
        }

        // 5b. Synthesize actions for `build_test` rules (e.g. `linux_lockstep_build_test`,
        // `windows_rbe_build_test`) AND zero-action rules (`filegroup`, `alias`, `wasm32_library`,
        // header-only `cc_library`, `mq-barrier` targets) by walking `query_graph` TRANSITIVELY
        // through forwarding rules so wrapper/alias chains and policy-bearing `filegroup`s
        // (e.g. `//:mq_barrier_inputs`, `lockstep_build_starlift_facts_wasm32`,
        // `win_build_win32_host_gui`) are ALWAYS reachable!
        let mut target_outputs: FxHashMap<u32, Vec<u32>> = FxHashMap::default();
        let mut target_has_action: FxHashSet<u32> = FxHashSet::default();
        for (act_idx, act) in actions.iter().enumerate() {
            target_has_action.insert(act.target_id);
            if let Some(outs) = action_out_adj.get(act_idx)
                && !outs.is_empty()
            {
                target_outputs
                    .entry(act.target_id)
                    .or_default()
                    .extend_from_slice(outs);
            }
        }
        if let Some(g) = query_graph {
            let mut art_path_to_id: FxHashMap<String, u32> =
                FxHashMap::with_capacity_and_hasher(artifacts.len(), Default::default());
            for (aid, a) in artifacts.iter().enumerate() {
                art_path_to_id.entry(a.path.clone()).or_insert(aid as u32);
            }
            let mut source_node_path: FxHashMap<u32, String> =
                FxHashMap::with_capacity_and_hasher(g.path_to_source_node.len(), Default::default());
            for (rel_path, &nid) in &g.path_to_source_node {
                source_node_path.insert(nid.0, rel_path.clone());
            }

            for (node_idx, node) in g.nodes.iter().enumerate() {
                if node.kind != TargetKind::Rule {
                    continue;
                }
                let rc = node
                    .rule_class
                    .map(|s| g.interner.resolve(s))
                    .unwrap_or("");
                if rc == "test_suite" {
                    continue;
                }
                let lbl = g.interner.resolve(node.label);
                let Some(&tid) = label_to_target.get(lbl) else {
                    continue;
                };
                let is_build_test = rc.contains("build_test");
                let is_zero_action = !target_has_action.contains(&tid);
                if !is_build_test && !is_zero_action {
                    continue;
                }

                // Walk `node.deps` transitively through zero-action forwarding rules (`alias`,
                // `filegroup`, `wasm32_library`, header-only `cc_library`, etc.). Stop descending
                // once a rule owns real action outputs (BFS handles upstream action propagation).
                let mut dep_arts: Vec<u32> = Vec::new();
                let mut seen_nodes: FxHashSet<u32> = FxHashSet::default();
                let mut q: VecDeque<u32> = VecDeque::new();
                seen_nodes.insert(node_idx as u32);
                for &dep_id in &node.deps {
                    if seen_nodes.insert(dep_id.0) {
                        q.push_back(dep_id.0);
                    }
                }
                while let Some(nid) = q.pop_front() {
                    let dep_node = &g.nodes[nid as usize];
                    match dep_node.kind {
                        TargetKind::SourceFile => {
                            if let Some(rel) = source_node_path.get(&nid) {
                                // Skip `.bzl` subincludes when wiring filegroup/build_test inputs
                                // (already handled by Layer 2 FileDeps).
                                if !rel.ends_with(".bzl") {
                                    let aid = if let Some(&existing) = art_path_to_id.get(rel) {
                                        existing
                                    } else {
                                        let new_aid = artifacts.len() as u32;
                                        artifacts.push(Skr1Artifact {
                                            path: rel.clone(),
                                            is_tree: false,
                                        });
                                        art_ds_adj.push(Vec::new());
                                        art_path_to_id.insert(rel.clone(), new_aid);
                                        new_aid
                                    };
                                    dep_arts.push(aid);
                                }
                            }
                        }
                        TargetKind::Rule => {
                            let dep_lbl = g.interner.resolve(dep_node.label);
                            if let Some(&dep_tid) = label_to_target.get(dep_lbl)
                                && let Some(outs) = target_outputs.get(&dep_tid)
                            {
                                dep_arts.extend_from_slice(outs);
                            } else {
                                // Forwarding / zero-action rule (`alias`, `filegroup`,
                                // `wasm32_library`, header-only `cc_library`) -> traverse through!
                                for &sub_dep in &dep_node.deps {
                                    if seen_nodes.insert(sub_dep.0) {
                                        q.push_back(sub_dep.0);
                                    }
                                }
                            }
                        }
                        TargetKind::GeneratedFile => {
                            for &sub_dep in &dep_node.deps {
                                if seen_nodes.insert(sub_dep.0) {
                                    q.push_back(sub_dep.0);
                                }
                            }
                        }
                        TargetKind::PackageGroup
                        | TargetKind::EnvironmentGroup
                        | TargetKind::ExternalStub => {}
                    }
                }

                if dep_arts.is_empty() {
                    continue;
                }
                dep_arts.sort_unstable();
                dep_arts.dedup();
                let ds_id = ds_parent_adj.len() as u32;
                ds_parent_adj.push(Vec::new());
                ds_act_adj.push(Vec::new());
                decl_ds_act_adj.push(Vec::new());
                let act_id = actions.len() as u32;
                actions.push(Skr1Action {
                    target_id: tid,
                    mnemonic: if is_build_test {
                        "BuildTestDep".to_string()
                    } else {
                        "FilesToBuild".to_string()
                    },
                    discovers_inputs: false,
                    is_no_cache: false,
                });
                action_out_adj.push(Vec::new());
                for aid in dep_arts {
                    art_ds_adj[aid as usize].push(ds_id);
                }
                ds_act_adj[ds_id as usize].push(act_id);
            }
        }
        let n_ds = ds_parent_adj.len();

        // 5c. P0.1: Propagate cross-package rule consumers of zero-action / empty-output rules
        // (`filegroup`, `alias`, header-only `cc_library`) into `file_dep_targets_map["pkg/BUILD*"]`
        // so `glob()` additions, `BUILD` edits, and `.bzl` edits never drop downstream consumers
        // while keeping `Modified` C++ header pruning 100% intact.
        if let Some(g) = query_graph {
            let mut rev_rule_edges: Vec<Vec<u32>> = vec![Vec::new(); g.nodes.len()];
            for (ni, node) in g.nodes.iter().enumerate() {
                if node.kind != TargetKind::Rule && node.kind != TargetKind::GeneratedFile {
                    continue;
                }
                for &dep in &node.deps {
                    rev_rule_edges[dep.0 as usize].push(ni as u32);
                }
            }
            for (ni, node) in g.nodes.iter().enumerate() {
                if node.kind != TargetKind::Rule {
                    continue;
                }
                let lbl = g.interner.resolve(node.label);
                let Some(pkg) = package_of(lbl) else {
                    continue;
                };
                let has_real_outputs = label_to_target
                    .get(lbl)
                    .and_then(|tid| target_outputs.get(tid))
                    .is_some_and(|outs| !outs.is_empty());
                if has_real_outputs {
                    continue;
                }
                let b1 = if pkg.is_empty() {
                    "BUILD".to_string()
                } else {
                    format!("{pkg}/BUILD")
                };
                let b2 = if pkg.is_empty() {
                    "BUILD.bazel".to_string()
                } else {
                    format!("{pkg}/BUILD.bazel")
                };
                let mut seen: FxHashSet<u32> = FxHashSet::default();
                let mut q: VecDeque<u32> = VecDeque::new();
                seen.insert(ni as u32);
                q.push_back(ni as u32);
                while let Some(u) = q.pop_front() {
                    for &v in &rev_rule_edges[u as usize] {
                        if !seen.insert(v) {
                            continue;
                        }
                        let vn = &g.nodes[v as usize];
                        if vn.kind != TargetKind::Rule {
                            q.push_back(v);
                            continue;
                        }
                        let v_lbl = g.interner.resolve(vn.label);
                        if !v_lbl.starts_with("//") {
                            q.push_back(v);
                            continue;
                        }
                        if package_of(v_lbl) != Some(pkg) {
                            file_dep_targets_map
                                .entry(b1.clone())
                                .or_default()
                                .insert(v_lbl.to_string());
                            file_dep_targets_map
                                .entry(b2.clone())
                                .or_default()
                                .insert(v_lbl.to_string());
                        }
                        // Stop descending once `v` owns real action outputs (BFS handles everything
                        // downstream of `v`); keep walking through chained aliases/filegroups!
                        let v_has_outputs = label_to_target
                            .get(v_lbl)
                            .and_then(|tid| target_outputs.get(tid))
                            .is_some_and(|outs| !outs.is_empty());
                        if !v_has_outputs {
                            q.push_back(v);
                        }
                    }
                }
            }
        }

        // 6. Build Layer 2 FileDeps CSRs (and propagate transitive action consumers for BUILD/.bzl!).
        let mut file_dep_paths = Vec::with_capacity(file_dep_pkgs_map.len());
        let mut fd_pkg_adj = Vec::with_capacity(file_dep_pkgs_map.len());
        let mut fd_tgt_adj = Vec::with_capacity(file_dep_pkgs_map.len());
        for (path, pkgs) in file_dep_pkgs_map {
            let p_ids: Vec<u32> = pkgs
                .iter()
                .filter_map(|p| pkg_to_id.get(p).copied())
                .collect();
            let t_ids: Vec<u32> = file_dep_targets_map
                .get(&path)
                .into_iter()
                .flatten()
                .filter_map(|t| label_to_target.get(t).copied())
                .collect();
            file_dep_paths.push(path);
            fd_pkg_adj.push(p_ids);
            fd_tgt_adj.push(t_ids);
        }

        // 7. Build Layer 4 ExtRepo CSR + C++ IncludeRoot CSR from artifacts!
        let mut idx = Self {
            feature_flags,
            created_at_secs: SystemTime::now()
                .duration_since(UNIX_EPOCH)
                .map(|d| d.as_secs())
                .unwrap_or(0),
            baseline_sha: aquery.index_sha.clone(),
            flags_hash: aquery.flags_fingerprint.clone(),
            packages,
            pkg_to_id,
            targets,
            label_to_target,
            artifacts,
            path_to_artifacts: FxHashMap::default(),
            tree_prefixes: Vec::new(),
            dep_set_count: n_ds as u32,
            art_to_depsets: Csr::from_adj(&art_ds_adj),
            depset_to_parents: Csr::from_adj(&ds_parent_adj),
            depset_to_actions: Csr::from_adj(&ds_act_adj),
            declared_depset_to_actions: Csr::from_adj(&decl_ds_act_adj),
            actions,
            action_outputs: Csr::from_adj(&action_out_adj),
            file_dep_paths,
            file_dep_lookup: FxHashMap::default(),
            file_dep_pkgs: Csr::from_adj(&fd_pkg_adj),
            file_dep_targets: Csr::from_adj(&fd_tgt_adj),
            listing_dir_paths: Vec::new(),
            listing_dir_lookup: FxHashMap::default(),
            listing_dir_pkgs: Csr::empty(0),
            listing_dir_targets: Csr::empty(0),
            ext_repo_names: Vec::new(),
            ext_repo_lookup: FxHashMap::default(),
            ext_repo_targets: Csr::empty(0),
            include_root_dirs: Vec::new(),
            include_root_targets: Csr::empty(0),
            declared_covered_actions: FxHashSet::default(),
        };
        idx.rebuild_lookups();

        // Populate ExtRepo CSR by grouping BOTH `external/<repo>/...` AND
        // `bazel-out/.../bin/external/<repo>/...` artifacts, walking active + declared edges,
        // AND merging external Starlark/dep references from `query_graph` (so Starlark-only
        // repos like `bazel_skylib` and `platforms` are also indexed!).
        let mut ext_repo_art_seeds: BTreeMap<String, Vec<u32>> = BTreeMap::new();
        let mut inc_root_art_seeds: BTreeMap<String, Vec<u32>> = BTreeMap::new();
        for (art_id, art) in idx.artifacts.iter().enumerate() {
            if let Some(repo) = external_repo_from_execpath(&art.path) {
                ext_repo_art_seeds
                    .entry(repo.to_string())
                    .or_default()
                    .push(art_id as u32);
            } else if is_header_path(&art.path) && !art.path.starts_with("bazel-out/") {
                // Record all ancestor directories up to workspace root `""` (Bazel's `-iquote .`).
                let mut cur = Path::new(&art.path).parent();
                while let Some(dir) = cur {
                    let d = crate::label::posix_path(&dir.to_string_lossy()).into_owned();
                    inc_root_art_seeds
                        .entry(d)
                        .or_default()
                        .push(art_id as u32);
                    cur = dir.parent();
                }
            }
        }

        let empty_wide = FxHashSet::default();
        // Walk BOTH active AND declared depsets when computing `ext_repo_targets` so external
        // headers pruned at M0 are still invalidated if their external repo bumps.
        let all_actions_wide: FxHashSet<u32> = (0..idx.actions.len() as u32).collect();
        let mut ext_repo_tids_map: BTreeMap<String, BTreeSet<u32>> = BTreeMap::new();
        for (repo, art_ids) in ext_repo_art_seeds {
            let (_, tids) = idx.bfs_from_artifact_ids(&art_ids, &all_actions_wide);
            if !tids.is_empty() {
                ext_repo_tids_map.entry(repo).or_default().extend(tids);
            }
        }
        // Also merge Starlark-only / query-visible external repo deps (e.g. `bazel_skylib`, `platforms`).
        if let Some(g) = query_graph {
            let mut ext_node_seeds: BTreeMap<String, Vec<crate::graph::NodeId>> = BTreeMap::new();
            for (i, node) in g.nodes.iter().enumerate() {
                let lbl = g.interner.resolve(node.label);
                if let Some(repo) = external_repo_from_label(lbl) {
                    ext_node_seeds
                        .entry(repo.to_string())
                        .or_default()
                        .push(crate::graph::NodeId(i as u32));
                }
            }
            for (repo, seeds) in ext_node_seeds {
                let rdeps = g.reverse_deps(&seeds);
                let entry = ext_repo_tids_map.entry(repo).or_default();
                for nid in rdeps {
                    let rlbl = g.label_of(nid);
                    if let Some(&tid) = idx.label_to_target.get(rlbl) {
                        entry.insert(tid);
                    }
                }
                if entry.is_empty() {
                    // Remove empty sentinel entries so unmatched repos still fail closed.
                }
            }
            ext_repo_tids_map.retain(|_, v| !v.is_empty());
        }
        let mut ext_names = Vec::with_capacity(ext_repo_tids_map.len());
        let mut ext_adj = Vec::with_capacity(ext_repo_tids_map.len());
        for (repo, tids) in ext_repo_tids_map {
            ext_names.push(repo);
            ext_adj.push(tids.into_iter().collect());
        }
        idx.ext_repo_names = ext_names;
        idx.ext_repo_targets = Csr::from_adj(&ext_adj);

        let mut inc_dirs = Vec::with_capacity(inc_root_art_seeds.len());
        let mut inc_adj = Vec::with_capacity(inc_root_art_seeds.len());
        for (dir, art_ids) in inc_root_art_seeds {
            let (hit_acts, _) = idx.bfs_from_artifact_ids(&art_ids, &all_actions_wide);
            // Only keep include roots actually consumed by `discovers_inputs` actions!
            let mut tids = BTreeSet::new();
            for act_id in hit_acts {
                if idx.actions[act_id as usize].discovers_inputs {
                    tids.insert(idx.actions[act_id as usize].target_id);
                }
            }
            if !tids.is_empty() {
                inc_dirs.push(dir);
                inc_adj.push(tids.into_iter().collect());
            }
        }
        idx.include_root_dirs = inc_dirs;
        idx.include_root_targets = Csr::from_adj(&inc_adj);

        // Enrich FileDeps targets with BOTH downstream action consumers (O(1) via `target_outputs`)
        // AND transitive `query_graph` reverse deps (so zero-action rules like header-only
        // `cc_library`, `filegroup`, and `alias` propagate `BUILD`/`.bzl` edits to all consumers!).
        let label_to_gnode: FxHashMap<&str, crate::graph::NodeId> = query_graph
            .map(|g| {
                g.nodes
                    .iter()
                    .enumerate()
                    .map(|(i, n)| (g.interner.resolve(n.label), crate::graph::NodeId(i as u32)))
                    .collect()
            })
            .unwrap_or_default();
        let mut enriched_fd_tgts: Vec<Vec<u32>> = Vec::with_capacity(idx.file_dep_paths.len());
        for i in 0..idx.file_dep_paths.len() {
            let direct = idx.file_dep_targets.neighbors(i);
            let mut all_tids: BTreeSet<u32> = direct.iter().copied().collect();
            if let Some(g) = query_graph {
                let g_seeds: Vec<crate::graph::NodeId> = direct
                    .iter()
                    .filter_map(|&tid| {
                        label_to_gnode
                            .get(idx.targets[tid as usize].label.as_str())
                            .copied()
                    })
                    .collect();
                if !g_seeds.is_empty() {
                    for nid in g.reverse_deps(&g_seeds) {
                        if let Some(&tid) = idx.label_to_target.get(g.label_of(nid)) {
                            all_tids.insert(tid);
                        }
                    }
                }
            }
            let mut out_seeds = Vec::new();
            for &tid in &all_tids {
                if let Some(outs) = target_outputs.get(&tid) {
                    out_seeds.extend_from_slice(outs);
                }
            }
            if !out_seeds.is_empty() {
                let (_, trans) = idx.bfs_from_artifact_ids(&out_seeds, &empty_wide);
                all_tids.extend(trans);
            }
            enriched_fd_tgts.push(all_tids.into_iter().collect());
        }
        idx.file_dep_targets = Csr::from_adj(&enriched_fd_tgts);
        idx.compact_external_leaves_and_derived_paths();
        idx.rebuild_lookups();

        // R2-#9 & R3-2: Wire workspace symlink referents from `query_graph` as additional artifact
        // aliases AND `file_dep_paths` aliases (for symlinked `.bzl`/`BUILD` files!) so modifying
        // `data/value.txt` or `shared/defs.bzl` directly reaches consumers of the symlink!
        if let Some(g) = query_graph
            && !g.symlink_referent_to_nodes.is_empty()
        {
            let mut art_adj: Vec<Vec<u32>> = (0..idx.artifacts.len())
                .map(|i| idx.art_to_depsets.neighbors(i).to_vec())
                .collect();
            let mut fd_pkg_adj: Vec<Vec<u32>> = (0..idx.file_dep_paths.len())
                .map(|i| idx.file_dep_pkgs.neighbors(i).to_vec())
                .collect();
            let mut fd_tgt_adj: Vec<Vec<u32>> = (0..idx.file_dep_paths.len())
                .map(|i| idx.file_dep_targets.neighbors(i).to_vec())
                .collect();
            let mut added_any = false;
            let mut fd_changed = false;
            for (ref_path, sym_nodes) in &g.symlink_referent_to_nodes {
                let mut ref_depsets: BTreeSet<u32> = BTreeSet::new();
                let mut ref_fd_pkgs: BTreeSet<u32> = BTreeSet::new();
                let mut ref_fd_tgts: BTreeSet<u32> = BTreeSet::new();
                let mut is_dir = false;
                for &nid in sym_nodes {
                    if let Some(sp) = g.nodes[nid.0 as usize].source_path.as_deref()
                        && std::fs::metadata(sp).is_ok_and(|m| m.is_dir())
                    {
                        is_dir = true;
                    }
                    if let Some(parsed) = crate::label::parse_label(g.label_of(nid))
                        && let Some(rel) = parsed.to_workspace_rel_path()
                    {
                        let sym_rel = crate::label::posix_path(&rel.to_string_lossy()).into_owned();
                        if let Some(aids) = idx.path_to_artifacts.get(&sym_rel) {
                            for &aid in aids {
                                ref_depsets.extend(idx.art_to_depsets.neighbors(aid as usize));
                            }
                        }
                        if let Some(&fi) = idx.file_dep_lookup.get(&sym_rel) {
                            ref_fd_pkgs.extend(idx.file_dep_pkgs.neighbors(fi as usize));
                            ref_fd_tgts.extend(idx.file_dep_targets.neighbors(fi as usize));
                        }
                    }
                }
                if !ref_depsets.is_empty() {
                    idx.artifacts.push(Skr1Artifact {
                        path: ref_path.clone(),
                        is_tree: is_dir,
                    });
                    art_adj.push(ref_depsets.into_iter().collect());
                    added_any = true;
                }
                if !ref_fd_pkgs.is_empty() || !ref_fd_tgts.is_empty() {
                    if let Some(&existing_fi) = idx.file_dep_lookup.get(ref_path) {
                        let p_row = &mut fd_pkg_adj[existing_fi as usize];
                        p_row.extend(ref_fd_pkgs);
                        p_row.sort_unstable();
                        p_row.dedup();
                        let t_row = &mut fd_tgt_adj[existing_fi as usize];
                        t_row.extend(ref_fd_tgts);
                        t_row.sort_unstable();
                        t_row.dedup();
                    } else {
                        let new_fi = idx.file_dep_paths.len();
                        idx.file_dep_paths.push(ref_path.clone());
                        idx.file_dep_lookup.insert(ref_path.clone(), new_fi);
                        fd_pkg_adj.push(ref_fd_pkgs.into_iter().collect());
                        fd_tgt_adj.push(ref_fd_tgts.into_iter().collect());
                    }
                    fd_changed = true;
                }
            }
            if added_any {
                idx.art_to_depsets = Csr::from_adj(&art_adj);
            }
            if fd_changed {
                idx.file_dep_pkgs = Csr::from_adj(&fd_pkg_adj);
                idx.file_dep_targets = Csr::from_adj(&fd_tgt_adj);
            }
            if added_any || fd_changed {
                idx.rebuild_lookups();
            }
        }
        idx
    }

    /// Losslessly compacts the serialized artifact table AFTER `ext_repo_targets` and
    /// `include_root_targets` have been computed:
    /// 1. Drops non-output `external/` / `../` leaf artifacts (in-degree 0 in the reverse graph;
    ///    never seeded by a main-repo Git diff and already captured in Layer 4 `ext_repo_targets`
    ///    over `depset_to_actions ∪ declared_depset_to_actions`).
    /// 2. Preserves EVERY artifact referenced by `action_outputs` (maintaining all `main -> ext ->
    ///    main` and intermediate derived chains).
    /// 3. Clears `bazel-out/` path strings to `""` (interned to one 0-byte string while keeping
    ///    opaque dense artifact IDs intact).
    ///
    /// Cuts `sc-rs` raw `SKR1` size by ~90% (`20.4 MB -> ~1.6 MB`) and CLI load time to ~10 ms
    /// with zero wire-format change and 100% bisimilarity for all main-repo queries.
    fn compact_external_leaves_and_derived_paths(&mut self) {
        let n_art = self.artifacts.len();
        if n_art == 0 {
            return;
        }
        let mut is_output = vec![false; n_art];
        for &aid in &self.action_outputs.edges {
            if let Some(slot) = is_output.get_mut(aid as usize) {
                *slot = true;
            }
        }

        let mut old_to_new: Vec<Option<u32>> = vec![None; n_art];
        let mut new_artifacts = Vec::with_capacity(n_art);
        let mut new_art_ds_adj: Vec<Vec<u32>> = Vec::with_capacity(n_art);

        for (old_id, mut art) in std::mem::take(&mut self.artifacts).into_iter().enumerate() {
            let is_ext_leaf = !is_output[old_id]
                && (art.path.starts_with("external/") || art.path.starts_with("../"));
            if is_ext_leaf {
                continue;
            }
            if art.path.starts_with("bazel-out/") {
                art.path.clear();
            }
            let new_id = new_artifacts.len() as u32;
            old_to_new[old_id] = Some(new_id);
            new_artifacts.push(art);
            new_art_ds_adj.push(self.art_to_depsets.neighbors(old_id).to_vec());
        }

        // Remap `action_outputs` edges to the compacted artifact IDs.
        let mut new_action_out_adj: Vec<Vec<u32>> = Vec::with_capacity(self.actions.len());
        for act_id in 0..self.actions.len() {
            let remapped: Vec<u32> = self
                .action_outputs
                .neighbors(act_id)
                .iter()
                .filter_map(|&old_aid| old_to_new.get(old_aid as usize).copied().flatten())
                .collect();
            new_action_out_adj.push(remapped);
        }

        self.artifacts = new_artifacts;
        self.art_to_depsets = Csr::from_adj(&new_art_ds_adj);
        self.action_outputs = Csr::from_adj(&new_action_out_adj);
    }

}


fn is_header_path(path: &str) -> bool {
    matches!(
        Path::new(path).extension().and_then(|e| e.to_str()),
        Some("h" | "hh" | "hpp" | "hxx" | "H" | "hp" | "inc" | "inl" | "ipp" | "tpp" | "txx" | "def")
    )
}

fn external_repo_from_execpath(path: &str) -> Option<&str> {
    if let Some(rest) = path
        .strip_prefix("external/")
        .or_else(|| path.strip_prefix("../"))
    {
        return rest.split('/').next().filter(|s| !s.is_empty());
    }
    // Also recognize generated outputs of external repos under `bazel-out/<cfg>/bin/external/<repo>/...`
    if path.starts_with("bazel-out/")
        && let Some(idx) = path.find("/external/")
    {
        let rest = &path[idx + "/external/".len()..];
        return rest.split('/').next().filter(|s| !s.is_empty());
    }
    None
}

fn external_repo_from_label(label: &str) -> Option<&str> {
    let rest = label
        .strip_prefix("@@")
        .or_else(|| label.strip_prefix('@'))?;
    let (repo, _) = rest.split_once("//")?;
    if repo.is_empty() { None } else { Some(repo) }
}
