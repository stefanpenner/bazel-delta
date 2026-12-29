//! Direct `bazel cquery` -> `TGR1` collapsed target reverse-index builder.
//!
//! Builds a declared-complete `Tgr1Index` directly from a single `bazel cquery --output=streamed_proto
//! 'deps(//...)'` graph (plus optional lightweight `bazel query 'buildfiles(...)'` for `.bzl`
//! `FileDeps`), bypassing `aquery` action/depset streaming and `SKR1` contraction.
//!
//! Soundness invariants:
//! - Every main-repo `Rule` target is a `TGR1` vertex with exact `rule_class`, `tags`, and flags.
//! - Eliminated intermediaries (`GeneratedFile`, external-repo nodes `main -> @ext -> main`, and
//!   `SourceFile` chains) are contracted over the eliminated-only subgraph via Tarjan SCC +
//!   reverse-topological DP (`O(V_elim + E_elim)`), stopping at every main-repo `Rule` boundary so
//!   `target_rdeps`, `file_targets`, and `ext_repo_targets` stay `O(V + E)` sparse.
//! - Because `cquery` never prunes declared C++ headers, `TGR1_FEAT_DECLARED_EXTRA` holds by
//!   construction with empty `pruned_*` tables.

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::path::Path;
use std::time::{SystemTime, UNIX_EPOCH};

use rustc_hash::FxHashMap;

use crate::graph::{BuildGraph, NodeId, TargetKind};
use crate::label::{package_of, parse_label};
use crate::tgr1::{
    TGR1_FEAT_DECLARED_EXTRA, TGR1_FEAT_FILE_DEPS, TGR1_FEAT_INCLUDE_ROOTS, TGR1_FEAT_TARGET_META,
    TGR1_FEAT_WORKSPACE_COMPLETE, Tgr1Index, Tgr1IndexRaw, Tgr1Target, TGR1_TARGET_IS_MANUAL,
    TGR1_TARGET_IS_MQ_ALWAYS_VERIFY, TGR1_TARGET_IS_MQ_BARRIER, TGR1_TARGET_IS_MQ_IGNORE_AFFECTED,
    TGR1_TARGET_IS_TEST, TGR1_TARGET_IS_TEST_SUITE,
};
use crate::wire::Csr;

impl Tgr1Index {
    /// Builds a declared-complete `Tgr1Index` directly from a `cquery` `BuildGraph` (and optional
    /// `buildfiles(...)` `BuildGraph` for `.bzl` `FileDeps`).
    pub fn from_cquery_graph(
        cquery: &BuildGraph,
        buildfiles: Option<&BuildGraph>,
        workspace_root: Option<&Path>,
        baseline_sha: String,
        flags_hash: String,
        is_workspace_complete: bool,
    ) -> Self {
        let mut feature_flags =
            TGR1_FEAT_TARGET_META | TGR1_FEAT_DECLARED_EXTRA | TGR1_FEAT_INCLUDE_ROOTS;
        if buildfiles.is_some() {
            feature_flags |= TGR1_FEAT_FILE_DEPS;
        }
        if is_workspace_complete {
            feature_flags |= TGR1_FEAT_WORKSPACE_COMPLETE;
        }

        // 1. Collect main-repo packages and sorted main-repo Rule targets.
        let mut pkg_set: BTreeSet<String> = BTreeSet::new();
        let mut main_rule_nodes: Vec<(String, usize)> = Vec::new();
        for (ni, node) in cquery.nodes.iter().enumerate() {
            let lbl = cquery.interner.resolve(node.label);
            if !lbl.starts_with("//") {
                continue;
            }
            if let Some(pkg) = package_of(lbl) {
                pkg_set.insert(pkg.to_owned());
            }
            if node.kind == TargetKind::Rule {
                main_rule_nodes.push((lbl.to_owned(), ni));
            }
        }
        if let Some(bf) = buildfiles {
            for node in &bf.nodes {
                if node.kind != TargetKind::SourceFile {
                    continue;
                }
                let lbl = bf.interner.resolve(node.label);
                if let Some(parsed) = parse_label(lbl)
                    && parsed.is_main_repo()
                    && matches!(parsed.name, "BUILD" | "BUILD.bazel")
                {
                    pkg_set.insert(parsed.package.to_owned());
                }
            }
        }
        main_rule_nodes.sort_unstable_by(|a, b| a.0.cmp(&b.0));

        let packages: Vec<String> = pkg_set.into_iter().collect();
        let pkg_to_id: FxHashMap<&str, u32> = packages
            .iter()
            .enumerate()
            .map(|(i, p)| (p.as_str(), i as u32))
            .collect();

        let num_targets = main_rule_nodes.len();
        let mut node_to_tid: Vec<Option<u32>> = vec![None; cquery.nodes.len()];
        let mut label_to_tid: FxHashMap<&str, u32> =
            FxHashMap::with_capacity_and_hasher(num_targets, Default::default());
        let mut targets: Vec<Tgr1Target> = Vec::with_capacity(num_targets);

        for (tid_usize, (lbl, ni)) in main_rule_nodes.iter().enumerate() {
            let tid = tid_usize as u32;
            node_to_tid[*ni] = Some(tid);
            label_to_tid.insert(cquery.interner.resolve(cquery.nodes[*ni].label), tid);

            let node = &cquery.nodes[*ni];
            let rc = node
                .rule_class
                .map(|s| cquery.interner.resolve(s).to_owned())
                .unwrap_or_default();
            let tags: Vec<String> = node
                .tags
                .iter()
                .map(|&s| cquery.interner.resolve(s).to_owned())
                .collect();
            let mut tflags = 0u32;
            if rc.ends_with("_test") || rc == "test_suite" {
                tflags |= TGR1_TARGET_IS_TEST;
            }
            if rc == "test_suite" {
                tflags |= TGR1_TARGET_IS_TEST_SUITE;
            }
            for tag in &tags {
                match tag.as_str() {
                    "manual" => tflags |= TGR1_TARGET_IS_MANUAL,
                    "mq-barrier" => tflags |= TGR1_TARGET_IS_MQ_BARRIER,
                    "mq-always-verify" => tflags |= TGR1_TARGET_IS_MQ_ALWAYS_VERIFY,
                    "mq-ignore-affected" => tflags |= TGR1_TARGET_IS_MQ_IGNORE_AFFECTED,
                    _ => {}
                }
            }
            let pkg_id = package_of(lbl)
                .and_then(|p| pkg_to_id.get(p).copied())
                .unwrap_or(0);
            targets.push(Tgr1Target {
                label: lbl.clone(),
                pkg_id,
                rule_class: rc,
                flags: tflags,
                tags,
            });
        }

        // 2. Expand `test_suite` transitive members directly from the cquery graph.
        let mut suite_members_adj: Vec<Vec<u32>> = vec![Vec::new(); num_targets];
        for (tid, t) in targets.iter().enumerate() {
            if (t.flags & TGR1_TARGET_IS_TEST_SUITE) == 0 {
                continue;
            }
            let mut members = Vec::new();
            for mid in cquery.expand_suites(std::slice::from_ref(&t.label)) {
                let mlbl = cquery.label_of(mid);
                if let Some(&mtid) = label_to_tid.get(mlbl) {
                    members.push(mtid);
                }
            }
            members.sort_unstable();
            members.dedup();
            suite_members_adj[tid] = members;
        }

        // 3. Collect direct `main_rule -> main_rule` edges and discover the active eliminated
        //    subgraph (all non-main-rule nodes reachable backward from at least one main rule
        //    through eliminated-only paths).
        let mut target_rdeps_adj: Vec<Vec<u32>> = vec![Vec::new(); num_targets];
        let mut elim_id_of_node: Vec<u32> = vec![u32::MAX; cquery.nodes.len()];
        let mut elim_nodes: Vec<usize> = Vec::new();
        let mut elim_direct_main: Vec<Vec<u32>> = Vec::new();
        let mut elim_q: VecDeque<usize> = VecDeque::new();

        for (tid_usize, &(_, ni)) in main_rule_nodes.iter().enumerate() {
            let tid = tid_usize as u32;
            for &dep_nid in &cquery.nodes[ni].deps {
                let d = dep_nid.0 as usize;
                if let Some(d_tid) = node_to_tid[d] {
                    if d_tid != tid {
                        target_rdeps_adj[d_tid as usize].push(tid);
                    }
                } else {
                    let eid = if elim_id_of_node[d] == u32::MAX {
                        let id = elim_nodes.len() as u32;
                        elim_id_of_node[d] = id;
                        elim_nodes.push(d);
                        elim_direct_main.push(Vec::new());
                        elim_q.push_back(d);
                        id
                    } else {
                        elim_id_of_node[d]
                    };
                    elim_direct_main[eid as usize].push(tid);
                }
            }
        }

        while let Some(u_node) = elim_q.pop_front() {
            for &dep_nid in &cquery.nodes[u_node].deps {
                let d = dep_nid.0 as usize;
                if node_to_tid[d].is_none() && elim_id_of_node[d] == u32::MAX {
                    let id = elim_nodes.len() as u32;
                    elim_id_of_node[d] = id;
                    elim_nodes.push(d);
                    elim_direct_main.push(Vec::new());
                    elim_q.push_back(d);
                }
            }
        }

        // Build reverse adjacency over active eliminated nodes (`dep_eid -> consumer_eid`).
        let num_elim = elim_nodes.len();
        let mut elim_rdeps: Vec<Vec<u32>> = vec![Vec::new(); num_elim];
        for (eid_usize, &u_node) in elim_nodes.iter().enumerate() {
            let u_eid = eid_usize as u32;
            for &dep_nid in &cquery.nodes[u_node].deps {
                let d = dep_nid.0 as usize;
                let d_eid = elim_id_of_node[d];
                if d_eid != u32::MAX && d_eid != u_eid {
                    elim_rdeps[d_eid as usize].push(u_eid);
                }
            }
        }
        for adj in &mut elim_rdeps {
            adj.sort_unstable();
            adj.dedup();
        }
        for dm in &mut elim_direct_main {
            dm.sort_unstable();
            dm.dedup();
        }

        // 4. Contract eliminated nodes via iterative Tarjan SCC + reverse-topological DP so
        //    every eliminated node `e` knows the exact sorted set of first-reached main-repo
        //    `Rule` consumers (`e -> elim* -> main_rule`).
        let (scc_of, sccs) = tarjan_scc(num_elim, &elim_rdeps);
        let num_sccs = sccs.len();
        let mut scc_consumers: Vec<Vec<u32>> = vec![Vec::new(); num_sccs];
        for c in 0..num_sccs {
            let members = &sccs[c];
            let mut down_sccs: Vec<u32> = Vec::new();
            for &u in members {
                for &v in &elim_rdeps[u as usize] {
                    let vc = scc_of[v as usize];
                    if vc as usize != c {
                        down_sccs.push(vc);
                    }
                }
            }
            down_sccs.sort_unstable();
            down_sccs.dedup();

            if members.len() == 1 && down_sccs.is_empty() {
                scc_consumers[c] = std::mem::take(&mut elim_direct_main[members[0] as usize]);
                continue;
            }
            let mut acc = Vec::new();
            for &u in members {
                acc.extend_from_slice(&elim_direct_main[u as usize]);
            }
            for &vc in &down_sccs {
                acc.extend_from_slice(&scc_consumers[vc as usize]);
            }
            acc.sort_unstable();
            acc.dedup();
            scc_consumers[c] = acc;
        }

        // 5. Stitch eliminated-intermediary edges back to main-repo Rules (`main -> GenFile -> main`
        //    and `AX-AQUERY-05` `main -> @ext -> main`).
        for (eid_usize, &u_node) in elim_nodes.iter().enumerate() {
            let consumers = &scc_consumers[scc_of[eid_usize] as usize];
            if consumers.is_empty() {
                continue;
            }
            for &dep_nid in &cquery.nodes[u_node].deps {
                if let Some(d_tid) = node_to_tid[dep_nid.0 as usize] {
                    let dst = &mut target_rdeps_adj[d_tid as usize];
                    for &c_tid in consumers {
                        if c_tid != d_tid {
                            dst.push(c_tid);
                        }
                    }
                }
            }
        }
        for adj in &mut target_rdeps_adj {
            adj.sort_unstable();
            adj.dedup();
        }

        // 6. Populate `file_targets`, `dir_tree_targets`, and `dir_include_targets` from BOTH
        //    `cquery.path_to_source_node` AND `cquery.symlink_referent_to_nodes` (covering logical
        //    paths, directory-component symlinks, and multi-hop symlink referents per `AX-FS-03`).
        let mut file_targets_map: BTreeMap<String, Vec<u32>> = BTreeMap::new();
        let mut dir_tree_map: BTreeMap<String, Vec<u32>> = BTreeMap::new();
        let mut dir_include_map: BTreeMap<String, BTreeSet<u32>> = BTreeMap::new();

        let mut register_source_path = |rel_path: &str, nid: NodeId| {
            let eid = elim_id_of_node[nid.0 as usize];
            if eid == u32::MAX {
                return;
            }
            let consumers = &scc_consumers[scc_of[eid as usize] as usize];
            if consumers.is_empty() {
                return;
            }
            file_targets_map
                .entry(rel_path.to_owned())
                .or_default()
                .extend_from_slice(consumers);
            if workspace_root.is_some_and(|root| root.join(rel_path).is_dir()) {
                dir_tree_map
                    .entry(rel_path.to_owned())
                    .or_default()
                    .extend_from_slice(consumers);
            }
            if is_header_like_path(rel_path) {
                let parent = rel_path.rsplit_once('/').map_or("", |(p, _)| p);
                dir_include_map
                    .entry(parent.to_owned())
                    .or_default()
                    .extend(consumers.iter().copied());
            }
        };

        for (rel_path, &nid) in &cquery.path_to_source_node {
            register_source_path(rel_path, nid);
        }
        for (alias_path, nids) in &cquery.symlink_referent_to_nodes {
            for &nid in nids {
                register_source_path(alias_path, nid);
            }
        }

        // Propagate `dir_include_targets` bottom-up ONE level at a time (`O(dirs)`).
        let mut all_inc_dirs: BTreeSet<String> = BTreeSet::new();
        for d in dir_include_map.keys() {
            let mut cur = d.as_str();
            loop {
                if !all_inc_dirs.insert(cur.to_owned()) || cur.is_empty() {
                    break;
                }
                cur = cur.rsplit_once('/').map_or("", |(p, _)| p);
            }
        }
        let mut inc_dirs_by_depth: Vec<String> = all_inc_dirs.into_iter().collect();
        inc_dirs_by_depth.sort_unstable_by(|a, b| b.len().cmp(&a.len()));
        for d in inc_dirs_by_depth {
            if d.is_empty() {
                continue;
            }
            let Some(tids) = dir_include_map
                .get(&d)
                .map(|s| s.iter().copied().collect::<Vec<_>>())
            else {
                continue;
            };
            if tids.is_empty() {
                continue;
            }
            let parent = d.rsplit_once('/').map_or("", |(p, _)| p);
            dir_include_map
                .entry(parent.to_owned())
                .or_default()
                .extend(tids);
        }

        // 7. Populate `ext_repo_targets` from all active external-repo eliminated nodes.
        let mut ext_repo_map: BTreeMap<String, Vec<u32>> = BTreeMap::new();
        for (eid_usize, &u_node) in elim_nodes.iter().enumerate() {
            let consumers = &scc_consumers[scc_of[eid_usize] as usize];
            if consumers.is_empty() {
                continue;
            }
            let lbl = cquery.interner.resolve(cquery.nodes[u_node].label);
            if let Some(parsed) = parse_label(lbl)
                && !parsed.is_main_repo()
            {
                ext_repo_map
                    .entry(parsed.repo.to_owned())
                    .or_default()
                    .extend_from_slice(consumers);
            }
        }

        // 8. Populate `file_dep_paths` / `file_dep_pkgs` (`BUILD`, `BUILD.bazel`, and `.bzl`
        //    `subinclude`s + symlinked `.bzl` referents from `buildfiles`).
        let mut file_dep_pkgs_map: BTreeMap<String, BTreeSet<u32>> = BTreeMap::new();
        for (pid_usize, pkg) in packages.iter().enumerate() {
            let pid = pid_usize as u32;
            for base in ["BUILD", "BUILD.bazel"] {
                let p = if pkg.is_empty() {
                    base.to_owned()
                } else {
                    format!("{pkg}/{base}")
                };
                file_dep_pkgs_map.entry(p).or_default().insert(pid);
            }
        }
        if let Some(bf) = buildfiles {
            let mut bf_node_paths: FxHashMap<u32, Vec<String>> = FxHashMap::default();
            for (rel_path, &nid) in &bf.path_to_source_node {
                bf_node_paths
                    .entry(nid.0)
                    .or_default()
                    .push(rel_path.clone());
            }
            for (alias_path, nids) in &bf.symlink_referent_to_nodes {
                for &nid in nids {
                    bf_node_paths
                        .entry(nid.0)
                        .or_default()
                        .push(alias_path.clone());
                }
            }
            for node in &bf.nodes {
                if node.kind != TargetKind::SourceFile {
                    continue;
                }
                let lbl = bf.interner.resolve(node.label);
                let Some(parsed) = parse_label(lbl) else {
                    continue;
                };
                if !parsed.is_main_repo() || !matches!(parsed.name, "BUILD" | "BUILD.bazel") {
                    continue;
                }
                let Some(&pid) = pkg_to_id.get(parsed.package) else {
                    continue;
                };
                // Also record any symlink referent of `BUILD` / `BUILD.bazel` itself.
                if let Some(paths) = bf_node_paths.get(&node.id.0) {
                    for p in paths {
                        file_dep_pkgs_map.entry(p.clone()).or_default().insert(pid);
                    }
                }
                for &sub_nid in &node.deps {
                    if let Some(paths) = bf_node_paths.get(&sub_nid.0) {
                        for p in paths {
                            file_dep_pkgs_map.entry(p.clone()).or_default().insert(pid);
                        }
                    } else {
                        let sub_lbl = bf.interner.resolve(bf.nodes[sub_nid.0 as usize].label);
                        if let Some(sub_parsed) = parse_label(sub_lbl)
                            && let Some(rel) = sub_parsed.to_workspace_rel_path()
                        {
                            let posix =
                                crate::label::posix_path(&rel.to_string_lossy()).into_owned();
                            file_dep_pkgs_map.entry(posix).or_default().insert(pid);
                        }
                    }
                }
            }
        }

        // 9. Assemble sorted dense CSR tables and admit through `Tgr1Index::admit`.
        let mut file_paths = Vec::with_capacity(file_targets_map.len());
        let mut file_targets_adj = Vec::with_capacity(file_targets_map.len());
        for (p, mut tids) in file_targets_map {
            tids.sort_unstable();
            tids.dedup();
            if !tids.is_empty() {
                file_paths.push(p);
                file_targets_adj.push(tids);
            }
        }

        let mut dir_set: BTreeSet<String> = BTreeSet::new();
        dir_set.extend(dir_include_map.keys().cloned());
        dir_set.extend(dir_tree_map.keys().cloned());
        let dir_paths: Vec<String> = dir_set.into_iter().collect();
        let mut dir_inc_adj = Vec::with_capacity(dir_paths.len());
        let mut dir_tree_adj = Vec::with_capacity(dir_paths.len());
        for d in &dir_paths {
            dir_inc_adj.push(
                dir_include_map
                    .get(d)
                    .map(|s| s.iter().copied().collect())
                    .unwrap_or_default(),
            );
            let mut tt = dir_tree_map.remove(d).unwrap_or_default();
            tt.sort_unstable();
            tt.dedup();
            dir_tree_adj.push(tt);
        }

        let mut ext_repo_names = Vec::with_capacity(ext_repo_map.len());
        let mut ext_repo_adj = Vec::with_capacity(ext_repo_map.len());
        for (name, mut tids) in ext_repo_map {
            tids.sort_unstable();
            tids.dedup();
            if !tids.is_empty() {
                ext_repo_names.push(name);
                ext_repo_adj.push(tids);
            }
        }

        let mut file_dep_paths = Vec::with_capacity(file_dep_pkgs_map.len());
        let mut file_dep_pkgs_adj = Vec::with_capacity(file_dep_pkgs_map.len());
        for (p, pids) in file_dep_pkgs_map {
            file_dep_paths.push(p);
            file_dep_pkgs_adj.push(pids.into_iter().collect());
        }

        let created_at_secs = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map(|d| d.as_secs())
            .unwrap_or(0);

        Tgr1Index::admit(Tgr1IndexRaw {
            feature_flags,
            created_at_secs,
            baseline_sha,
            flags_hash,
            packages,
            targets,
            suite_members: Csr::from_adj(&suite_members_adj),
            target_rdeps: Csr::from_adj(&target_rdeps_adj),
            pruned_rdeps: Csr::empty(num_targets),
            file_paths,
            file_targets: Csr::from_adj(&file_targets_adj),
            pruned_file_paths: Vec::new(),
            pruned_file_targets: Csr::empty(0),
            file_dep_paths: file_dep_paths.clone(),
            file_dep_pkgs: Csr::from_adj(&file_dep_pkgs_adj),
            file_dep_targets: Csr::empty(file_dep_paths.len()),
            dir_paths: dir_paths.clone(),
            dir_listing_pkgs: Csr::empty(dir_paths.len()),
            dir_listing_targets: Csr::empty(dir_paths.len()),
            dir_include_targets: Csr::from_adj(&dir_inc_adj),
            dir_tree_targets: Csr::from_adj(&dir_tree_adj),
            ext_repo_names,
            ext_repo_targets: Csr::from_adj(&ext_repo_adj),
        })
        .expect("cquery TGR1 must satisfy all admission invariants")
    }
}

fn is_header_like_path(path: &str) -> bool {
    let Some((_, ext)) = path.rsplit_once('.') else {
        return false;
    };
    matches!(
        ext.to_ascii_lowercase().as_str(),
        "h" | "hh" | "hpp" | "hxx" | "inl" | "inc" | "def" | "tpp" | "ipp"
    )
}

/// Iterative Tarjan SCC algorithm returning `(scc_of, sccs)` where `sccs` is in reverse
/// topological order (downstream sinks first, upstream sources last).
fn tarjan_scc(n: usize, adj: &[Vec<u32>]) -> (Vec<u32>, Vec<Vec<u32>>) {
    let mut index = vec![0u32; n];
    let mut lowlink = vec![0u32; n];
    let mut on_stack = vec![false; n];
    let mut tarjan_stack: Vec<u32> = Vec::new();
    let mut scc_of = vec![0u32; n];
    let mut sccs: Vec<Vec<u32>> = Vec::new();
    let mut next_index = 1u32;
    let mut call_stack: Vec<(u32, usize)> = Vec::new();

    for start in 0..n {
        if index[start] != 0 {
            continue;
        }
        let s = start as u32;
        index[start] = next_index;
        lowlink[start] = next_index;
        next_index += 1;
        tarjan_stack.push(s);
        on_stack[start] = true;
        call_stack.push((s, 0));

        while let Some((u, edge_idx)) = call_stack.last_mut() {
            let u_val = *u;
            let u_idx = u_val as usize;
            if *edge_idx < adj[u_idx].len() {
                let v = adj[u_idx][*edge_idx];
                *edge_idx += 1;
                let v_idx = v as usize;
                if index[v_idx] == 0 {
                    index[v_idx] = next_index;
                    lowlink[v_idx] = next_index;
                    next_index += 1;
                    tarjan_stack.push(v);
                    on_stack[v_idx] = true;
                    call_stack.push((v, 0));
                } else if on_stack[v_idx] && index[v_idx] < lowlink[u_idx] {
                    lowlink[u_idx] = index[v_idx];
                }
            } else {
                call_stack.pop();
                if let Some(&(parent, _)) = call_stack.last()
                    && lowlink[u_idx] < lowlink[parent as usize]
                {
                    lowlink[parent as usize] = lowlink[u_idx];
                }
                if lowlink[u_idx] == index[u_idx] {
                    let scc_id = sccs.len() as u32;
                    let mut members = Vec::new();
                    while let Some(w) = tarjan_stack.pop() {
                        on_stack[w as usize] = false;
                        scc_of[w as usize] = scc_id;
                        members.push(w);
                        if w == u_val {
                            break;
                        }
                    }
                    sccs.push(members);
                }
            }
        }
    }
    (scc_of, sccs)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::proto::{
        Attribute, ConfiguredRuleInput, GeneratedFile, Rule, SourceFile, Target, target_type,
    };
    use crate::tcb::{CanonicalChange, CanonicalPath, ChangeKind, DriftInput, LockChange, Skr1RawOutcome};
    use crate::tgr1::Tgr1EvalRequest;

    fn make_rule(name: &str, rule_class: &str, deps: &[&str], tags: &[&str]) -> Target {
        let mut attrs = Vec::new();
        if !tags.is_empty() {
            attrs.push(Attribute {
                name: Some("tags".into()),
                r#type: Some(9), // STRING_LIST
                string_list_value: tags.iter().map(|s| (*s).to_owned()).collect(),
                ..Default::default()
            });
        }
        Target {
            r#type: Some(target_type::RULE),
            rule: Some(Rule {
                name: Some(name.into()),
                rule_class: Some(rule_class.into()),
                configured_rule_input: deps
                    .iter()
                    .map(|d| ConfiguredRuleInput {
                        label: Some((*d).to_owned()),
                        ..Default::default()
                    })
                    .collect(),
                attribute: attrs,
                ..Default::default()
            }),
            ..Default::default()
        }
    }

    fn make_source(name: &str, subincludes: &[&str]) -> Target {
        Target {
            r#type: Some(target_type::SOURCE_FILE),
            source_file: Some(SourceFile {
                name: Some(name.into()),
                subinclude: subincludes.iter().map(|s| (*s).to_owned()).collect(),
                ..Default::default()
            }),
            ..Default::default()
        }
    }

    fn make_genfile(name: &str, generating_rule: &str) -> Target {
        Target {
            r#type: Some(target_type::GENERATED_FILE),
            generated_file: Some(GeneratedFile {
                name: Some(name.into()),
                generating_rule: Some(generating_rule.into()),
                ..Default::default()
            }),
            ..Default::default()
        }
    }

    #[test]
    fn from_cquery_graph_contracts_genfiles_external_cycles_suites_and_bzl() {
        let mut cq = BuildGraph::with_capacity(32);
        // main source -> //core:gen -> //core:gen.h -> @ext_a//:wrap <-> @ext_b//:cycle -> //app:bin -> //app:suite
        cq.ingest_configured_target(make_source("//core:in.h", &[]), None, None, None);
        cq.ingest_configured_target(
            make_rule("//core:gen", "genrule", &["//core:in.h"], &[]),
            None,
            None,
            None,
        );
        cq.ingest_configured_target(
            make_genfile("//core:gen.h", "//core:gen"),
            None,
            None,
            None,
        );
        cq.ingest_configured_target(
            make_rule(
                "@@ext_a+//:wrap",
                "cc_library",
                &["//core:gen.h", "@@ext_b+//:cycle"],
                &[],
            ),
            None,
            None,
            None,
        );
        cq.ingest_configured_target(
            make_rule(
                "@@ext_b+//:cycle",
                "cc_library",
                &["@@ext_a+//:wrap"],
                &[],
            ),
            None,
            None,
            None,
        );
        cq.ingest_configured_target(
            make_rule("//app:bin", "cc_test", &["@@ext_a+//:wrap"], &["manual"]),
            None,
            None,
            None,
        );
        cq.ingest_configured_target(
            make_rule("//app:suite", "test_suite", &["//app:bin"], &[]),
            None,
            None,
            None,
        );
        cq.build_reverse_edges();

        let mut bf = BuildGraph::with_capacity(8);
        bf.ingest_target(make_source("//app:BUILD.bazel", &["//defs:rules.bzl"]), None);
        bf.ingest_target(make_source("//defs:rules.bzl", &[]), None);
        bf.build_reverse_edges();

        let sha = "a".repeat(40);
        let tgr1 = Tgr1Index::from_cquery_graph(
            &cq,
            Some(&bf),
            None,
            sha.clone(),
            "default".into(),
            true,
        );

        assert!((tgr1.feature_flags() & TGR1_FEAT_DECLARED_EXTRA) != 0);
        assert!((tgr1.feature_flags() & TGR1_FEAT_FILE_DEPS) != 0);
        assert!(tgr1.pruned_file_paths().is_empty());
        assert!(tgr1.pruned_rdeps().edges.is_empty());
        assert!(tgr1.has_suite("//app:suite"));

        // 1. Source edit reaches //app:bin through genfile + cyclic external repo intermediary!
        let pr_src = [CanonicalChange {
            kind: ChangeKind::Modified,
            path: CanonicalPath::parse("core/in.h").unwrap(),
        }];
        let out_src = tgr1.eval_raw(&Tgr1EvalRequest {
            base_sha: &sha,
            pr_flags_hash: "default",
            require_flags_match: true,
            allow_stale_drift_widening: true,
            drift: DriftInput::Available(&[]),
            pr_changes: &pr_src,
            lock: &LockChange::Unchanged,
            extra_full_globs: &[],
            include_suites: &["//app:suite".into()],
            needs_exact_patterns: false,
            base_sha_mq_mode: false,
        });
        let Skr1RawOutcome::Resolved { raw_target_ids, .. } = out_src else {
            panic!("expected Resolved, got {out_src:?}");
        };
        let labels: BTreeSet<&str> = raw_target_ids
            .iter()
            .map(|&id| tgr1.targets()[id as usize].label.as_str())
            .collect();
        assert!(labels.contains("//core:gen"), "{labels:?}");
        assert!(labels.contains("//app:bin"), "{labels:?}");

        // 2. External repo lockfile change on `ext_b` reaches //app:bin!
        let out_ext = tgr1.eval_raw(&Tgr1EvalRequest {
            base_sha: &sha,
            pr_flags_hash: "default",
            require_flags_match: true,
            allow_stale_drift_widening: true,
            drift: DriftInput::Available(&[]),
            pr_changes: &[],
            lock: &LockChange::ChangedExact(vec!["ext_b".into()]),
            extra_full_globs: &[],
            include_suites: &[],
            needs_exact_patterns: false,
            base_sha_mq_mode: false,
        });
        let Skr1RawOutcome::Resolved { raw_target_ids, .. } = out_ext else {
            panic!("expected Resolved for ext_b, got {out_ext:?}");
        };
        let ext_labels: BTreeSet<&str> = raw_target_ids
            .iter()
            .map(|&id| tgr1.targets()[id as usize].label.as_str())
            .collect();
        assert!(ext_labels.contains("//app:bin"), "{ext_labels:?}");

        // 3. `.bzl` FileDep reaches //app:bin!
        let pr_bzl = [CanonicalChange {
            kind: ChangeKind::Modified,
            path: CanonicalPath::parse("defs/rules.bzl").unwrap(),
        }];
        let out_bzl = tgr1.eval_raw(&Tgr1EvalRequest {
            base_sha: &sha,
            pr_flags_hash: "default",
            require_flags_match: true,
            allow_stale_drift_widening: true,
            drift: DriftInput::Available(&[]),
            pr_changes: &pr_bzl,
            lock: &LockChange::Unchanged,
            extra_full_globs: &[],
            include_suites: &[],
            needs_exact_patterns: false,
            base_sha_mq_mode: false,
        });
        let Skr1RawOutcome::Resolved { raw_target_ids, .. } = out_bzl else {
            panic!("expected Resolved for .bzl, got {out_bzl:?}");
        };
        let bzl_labels: BTreeSet<&str> = raw_target_ids
            .iter()
            .map(|&id| tgr1.targets()[id as usize].label.as_str())
            .collect();
        assert!(bzl_labels.contains("//app:bin"), "{bzl_labels:?}");
    }

    #[test]
    fn from_cquery_graph_stays_linear_on_deep_chain() {
        const N: usize = 600;
        let mut cq = BuildGraph::with_capacity(N * 2 + 4);
        for i in 0..N {
            let src = format!("//p{i}:s.rs");
            cq.ingest_configured_target(make_source(&src, &[]), None, None, None);
            let prev = if i == 0 {
                None
            } else {
                Some(format!("//p{}:lib", i - 1))
            };
            let mut deps: Vec<&str> = vec![src.as_str()];
            if let Some(ref p) = prev {
                deps.push(p.as_str());
            }
            cq.ingest_configured_target(
                make_rule(&format!("//p{i}:lib"), "rust_library", &deps, &[]),
                None,
                None,
                None,
            );
        }
        cq.build_reverse_edges();

        let tgr1 = Tgr1Index::from_cquery_graph(
            &cq,
            None,
            None,
            "b".repeat(40),
            "default".into(),
            true,
        );
        assert_eq!(tgr1.targets().len(), N);
        assert_eq!(tgr1.target_rdeps().edges.len(), N - 1);
        assert_eq!(tgr1.file_targets().edges.len(), N);
    }
}
