//! Fast single-query `git-mq` batch impact analyzer (`ImpactRequest` / `ImpactResponse` v1).
//!
//! Replaces 15-65 sequential `bazel query` CLI invocations per merge-queue batch with ONE
//! streaming `bazel query --output=streamed_proto` + in-memory CSR `rdeps` BFS across all
//! candidate changes in `< 2 ms`.

use std::collections::{BTreeMap, BTreeSet, HashSet};
use std::fs;
use std::path::Path;

use anyhow::{Result, bail};
use rustc_hash::{FxHashMap, FxHashSet};
use serde::{Deserialize, Serialize};

use crate::bazel::{BazelQueryOptions, discover_default_seeds, query_build_graph};
use crate::graph::{BuildGraph, NodeId, TargetKind};
use crate::label::parse_label;
use crate::tcb::{
    self, MqTargetMeta, classify_mq_item, precheck_mq_path, validate_mq_item_paths,
};

/// Scope classification for a single commit/item (matches `git-mq` JSON v1).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize, Default)]
#[serde(rename_all = "snake_case")]
pub enum ImpactMode {
    Scoped,
    #[default]
    Barrier,
}

/// Low-cardinality cause classification whenever an item falls back to `ImpactMode::Barrier`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize, Default)]
#[serde(rename_all = "snake_case")]
pub enum BarrierClass {
    #[default]
    None,
    Structural,
    MqBarrierTag,
    ModuleRef,
    Untracked,
    ErrorOrTimeout,
}

/// Full impact result for one candidate change (matches `git-mq` JSON v1).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize, Default)]
pub struct ItemImpact {
    pub mode: ImpactMode,
    #[serde(default)]
    pub barrier_class: BarrierClass,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub reason: Option<String>,
    #[serde(default)]
    pub affected: Vec<String>,
    #[serde(default)]
    pub verify: Vec<String>,
}

impl ItemImpact {
    pub fn barrier_with(class: BarrierClass, reason: impl Into<String>) -> Self {
        Self {
            mode: ImpactMode::Barrier,
            barrier_class: class,
            reason: Some(reason.into()),
            affected: Vec::new(),
            verify: Vec::new(),
        }
    }
}

/// Optional explicit per-file Git status (`A`/`M`/`D`/`R`/`T`) for a candidate change.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ImpactFileChange {
    pub status: String,
    pub path: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ImpactChange {
    pub id: String,
    pub paths: Vec<String>,
    #[serde(default)]
    pub file_changes: Vec<ImpactFileChange>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ImpactRequest {
    pub schema_version: u32,
    #[serde(default)]
    pub base_sha: String,
    #[serde(default)]
    pub changes: Vec<ImpactChange>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ImpactResponse {
    pub schema_version: u32,
    pub results: BTreeMap<String, ItemImpact>,
}

#[derive(Debug, Clone, Default)]
pub struct MqImpactConfig {
    pub universe: Vec<String>,
    pub always_verify: Vec<String>,
    pub exclude_affected: Vec<String>,
    pub barrier_paths: Vec<String>,
    /// Bazel query expression used to ingest the workspace graph (defaults to `"//...:*"`).
    pub query_expression: String,
}

/// Extract repo-relative paths referenced via `//pkg:file` or `//:file` literals in `MODULE.bazel`.
pub fn extract_module_bazel_paths(workspace: &Path) -> HashSet<String> {
    let path = workspace.join("MODULE.bazel");
    let Ok(raw) = fs::read_to_string(path) else {
        return HashSet::new();
    };
    let mut out = HashSet::new();
    let bytes = raw.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        let quote = bytes[i];
        if quote == b'"' || quote == b'\'' {
            let start = i + 1;
            if let Some(rel_end) = raw[start..].find(quote as char) {
                let lit = &raw[start..start + rel_end];
                if let Some(rest) = lit.strip_prefix("//") {
                    if let Some((pkg, target)) = rest.split_once(':') {
                        if !target.is_empty() && !pkg.contains('*') && !target.contains('*') {
                            let file_path = if pkg.is_empty() {
                                target.to_string()
                            } else {
                                format!("{pkg}/{target}")
                            };
                            out.insert(file_path);
                        }
                    }
                }
                i = start + rel_end + 1;
                continue;
            }
        }
        i += 1;
    }
    out
}

/// If `rel_path` is a `BUILD` or `BUILD.bazel` file, returns its Bazel package path
/// (`""` for the root package, `"a/b"` for `"a/b/BUILD.bazel"`).
pub fn build_file_package(rel_path: &str) -> Option<&str> {
    tcb::build_file_package(rel_path)
}

fn workspace_extra_globals(workspace: &Path) -> Vec<String> {
    discover_default_seeds(workspace)
        .into_iter()
        .map(|p| p.to_string_lossy().replace('\\', "/"))
        .collect()
}

/// Runs `mq-impact` end-to-end: fast-paths pure barrier batches without spawning Bazel,
/// otherwise executes ONE `bazel query --output=streamed_proto` and analyzes all items in memory.
pub fn run_mq_impact(
    bazel_bin: &str,
    workspace: &Path,
    cfg: &MqImpactConfig,
    req: &ImpactRequest,
) -> Result<ImpactResponse> {
    if req.schema_version != 1 {
        bail!("unsupported impact schema_version {}", req.schema_version);
    }
    if req.changes.is_empty() {
        return Ok(ImpactResponse {
            schema_version: 1,
            results: BTreeMap::new(),
        });
    }

    // Reject duplicate item IDs so a later Scoped record can never overwrite an earlier Barrier.
    let mut seen_ids = HashSet::with_capacity(req.changes.len());
    for change in &req.changes {
        if !seen_ids.insert(change.id.as_str()) {
            bail!("duplicate item id `{}` in ImpactRequest", change.id);
        }
    }

    let module_files = extract_module_bazel_paths(workspace);
    let extra_globals = workspace_extra_globals(workspace);
    let mut results: BTreeMap<String, ItemImpact> = BTreeMap::new();
    let mut needs_graph: Vec<&ImpactChange> = Vec::new();

    // Fast path: classify obvious root-structural / MODULE.bazel-ref / invalid-input barriers
    // before spawning Bazel.
    for change in &req.changes {
        if let Some(barrier) = precheck_change_fast(change, &extra_globals, &cfg.barrier_paths, &module_files) {
            results.insert(change.id.clone(), barrier);
        } else {
            needs_graph.push(change);
        }
    }

    if needs_graph.is_empty() {
        return Ok(ImpactResponse {
            schema_version: 1,
            results,
        });
    }

    let query_expr = if cfg.query_expression.trim().is_empty() {
        "//...:*".to_string()
    } else {
        cfg.query_expression.clone()
    };
    let opts = BazelQueryOptions {
        bazel_bin: bazel_bin.to_string(),
        workspace_path: workspace.to_path_buf(),
        query_expression: query_expr,
        ..Default::default()
    };
    let graph = query_build_graph(&opts)?;
    let graph_results = analyze_changes_against_graph(&graph, workspace, cfg, &needs_graph);
    results.extend(graph_results);

    Ok(ImpactResponse {
        schema_version: 1,
        results,
    })
}

/// Pure in-memory analysis of a batch of changes against a pre-built `BuildGraph`.
pub fn analyze_changes_against_graph(
    graph: &BuildGraph,
    workspace: &Path,
    cfg: &MqImpactConfig,
    changes: &[&ImpactChange],
) -> BTreeMap<String, ItemImpact> {
    let module_files = extract_module_bazel_paths(workspace);
    let extra_globals = workspace_extra_globals(workspace);
    let idx = GraphImpactIndex::build(graph, cfg);

    let mut out = BTreeMap::new();
    for change in changes {
        let imp = analyze_single_change(
            graph,
            workspace,
            cfg,
            &extra_globals,
            &module_files,
            &idx,
            change,
        );
        out.insert(change.id.clone(), imp);
    }
    out
}

struct GraphImpactIndex {
    barrier_targets: FxHashSet<NodeId>,
    always_verify: BTreeSet<String>,
    ignore_affected: HashSet<String>,
    explicit_suite_tests: FxHashSet<NodeId>,
    pkg_rules: FxHashMap<String, Vec<NodeId>>,
}

impl GraphImpactIndex {
    fn build(graph: &BuildGraph, cfg: &MqImpactConfig) -> Self {
        let mut barrier_targets: FxHashSet<NodeId> = FxHashSet::default();
        let mut always_verify: BTreeSet<String> = BTreeSet::new();
        let mut ignore_affected: HashSet<String> = HashSet::new();
        let mut pkg_rules: FxHashMap<String, Vec<NodeId>> = FxHashMap::default();

        for (i, node) in graph.nodes.iter().enumerate() {
            if node.kind != TargetKind::Rule {
                continue;
            }
            let id = NodeId(i as u32);
            let label = graph.label_of(id);
            if graph.has_tag(id, "mq-barrier") {
                barrier_targets.insert(id);
            }
            if graph.has_tag(id, "mq-always-verify") {
                always_verify.insert(label.to_owned());
            }
            if graph.has_tag(id, "mq-ignore-affected") {
                ignore_affected.insert(label.to_owned());
            }
            if let Some(parsed) = parse_label(label) {
                if parsed.is_main_repo() {
                    pkg_rules
                        .entry(parsed.package.to_owned())
                        .or_default()
                        .push(id);
                }
            }
        }

        for t in &cfg.always_verify {
            let trimmed = t.trim();
            if !trimmed.is_empty() {
                always_verify.insert(trimmed.to_string());
            }
        }
        ignore_affected.extend(always_verify.iter().cloned());
        for t in &cfg.exclude_affected {
            let trimmed = t.trim();
            if !trimmed.is_empty() {
                ignore_affected.insert(trimmed.to_string());
            }
        }

        // Collect explicit non-wildcard universe terms (e.g. `//rbe:verify_matrix`) and
        // expand them through nested `test_suite` rules so their affected `manual` tests
        // are included without pulling in unrelated `manual` targets.
        let explicit_suites: Vec<String> = cfg
            .universe
            .iter()
            .map(|t| t.trim())
            .filter(|t| {
                !t.is_empty()
                    && !t.ends_with("/...")
                    && !t.ends_with(":all")
                    && !t.ends_with(":*")
            })
            .map(ToOwned::to_owned)
            .collect();
        let explicit_suite_tests = graph.expand_suites(&explicit_suites);

        Self {
            barrier_targets,
            always_verify,
            ignore_affected,
            explicit_suite_tests,
            pkg_rules,
        }
    }
}

fn precheck_change_fast(
    change: &ImpactChange,
    extra_globals: &[String],
    extra_barrier_paths: &[String],
    module_files: &HashSet<String>,
) -> Option<ItemImpact> {
    let raw_fcs: Vec<(String, String)> = change
        .file_changes
        .iter()
        .map(|fc| (fc.status.clone(), fc.path.clone()))
        .collect();
    let (paths, changes) = match validate_mq_item_paths(&change.paths, &raw_fcs) {
        Ok(v) => v,
        Err(e) => return Some(ItemImpact::barrier_with(BarrierClass::ErrorOrTimeout, e.to_string())),
    };
    let path_iter = paths
        .iter()
        .map(|p| p.as_str())
        .chain(changes.iter().map(|c| c.path.as_str()));
    for p in path_iter {
        if let Some((class, reason)) =
            precheck_mq_path(p, extra_globals, extra_barrier_paths, module_files, |_| true)
        {
            return Some(ItemImpact::barrier_with(class, reason));
        }
    }
    None
}

fn analyze_single_change(
    graph: &BuildGraph,
    workspace: &Path,
    cfg: &MqImpactConfig,
    extra_globals: &[String],
    module_files: &HashSet<String>,
    idx: &GraphImpactIndex,
    change: &ImpactChange,
) -> ItemImpact {
    let raw_fcs: Vec<(String, String)> = change
        .file_changes
        .iter()
        .map(|fc| (fc.status.clone(), fc.path.clone()))
        .collect();
    let (canon_paths, canon_fcs) = match validate_mq_item_paths(&change.paths, &raw_fcs) {
        Ok(v) => v,
        Err(e) => return ItemImpact::barrier_with(BarrierClass::ErrorOrTimeout, e.to_string()),
    };
    let effective_paths: Vec<&str> = if !canon_paths.is_empty() {
        canon_paths.iter().map(|p| p.as_str()).collect()
    } else {
        canon_fcs.iter().map(|c| c.path.as_str()).collect()
    };

    if effective_paths.is_empty() {
        return classify_mq_item(
            None,
            false,
            std::iter::empty(),
            &BTreeSet::new(),
            &idx.always_verify,
            &idx.ignore_affected,
        );
    }

    let known_pkg = |pkg: &str| idx.pkg_rules.get(pkg).is_some_and(|r| !r.is_empty());
    for &rel in &effective_paths {
        if let Some(hit) =
            precheck_mq_path(rel, extra_globals, &cfg.barrier_paths, module_files, known_pkg)
        {
            return ItemImpact::barrier_with(hit.0, hit.1);
        }
    }

    let mut seeds: Vec<NodeId> = Vec::new();
    let mut wildcards: BTreeSet<String> = BTreeSet::new();

    for &rel in &effective_paths {
        // Always seed exact source file AND any symlink nodes referencing `rel` (R2-#9).
        let src_nodes = graph.source_nodes_for_path(rel);
        let has_src_match = !src_nodes.is_empty();
        seeds.extend(src_nodes);

        // Case 1: Existing subpackage BUILD / BUILD.bazel edit.
        if let Some(pkg) = build_file_package(rel) {
            if let Some(rules) = idx.pkg_rules.get(pkg) {
                seeds.extend(rules.iter().copied());
                wildcards.insert(format!("//{pkg}:all"));
                continue;
            }
            return ItemImpact::barrier_with(
                BarrierClass::Structural,
                format!("new Bazel package added: {rel}"),
            );
        }

        // Case 2: Exact source file or symlink referent (including `.bzl` wired via `link_build_subincludes`).
        if has_src_match {
            continue;
        }

        // Case 3: `.bzl` file not present in `path_to_source_node`:
        // If it already exists on disk at `base_sha`, it may be loaded by `MODULE.bazel` or
        // outside `//...:*`, so fail closed to Structural.
        if rel.ends_with(".bzl") && workspace.join(rel).exists() {
            return ItemImpact::barrier_with(
                BarrierClass::Structural,
                format!("untracked Starlark extension changed: {rel}"),
            );
        }

        // Case 4: Newly added or unreferenced file inside an existing non-root package.
        if let Some(pkg) = nearest_nonroot_pkg(workspace, rel, &idx.pkg_rules) {
            if let Some(rules) = idx.pkg_rules.get(&pkg) {
                seeds.extend(rules.iter().copied());
                continue;
            }
        }

        return ItemImpact::barrier_with(
            BarrierClass::Untracked,
            format!("path outside Bazel targets: {rel}"),
        );
    }

    if seeds.is_empty() && wildcards.is_empty() {
        return classify_mq_item(
            None,
            false,
            std::iter::empty(),
            &wildcards,
            &idx.always_verify,
            &idx.ignore_affected,
        );
    }

    seeds.sort_unstable();
    seeds.dedup();
    let rdeps = graph.reverse_deps(&seeds);

    let reached = rdeps.into_iter().filter_map(|id| {
        let node = &graph.nodes[id.0 as usize];
        if node.kind != TargetKind::Rule {
            return None;
        }
        let label = graph.label_of(id);
        let rc = graph.rule_class_of(id).unwrap_or("");
        Some(MqTargetMeta {
            label,
            rule_class: rc,
            is_test: tcb::is_test_rule_class(rc),
            is_manual: graph.has_tag(id, "manual"),
            is_suite: rc == "test_suite",
            is_mq_barrier: idx.barrier_targets.contains(&id),
            is_mq_always_verify: graph.has_tag(id, "mq-always-verify"),
            is_mq_ignore_affected: graph.has_tag(id, "mq-ignore-affected"),
            in_explicit_suite: idx.explicit_suite_tests.contains(&id),
        })
    });

    classify_mq_item(
        None,
        false,
        reached,
        &wildcards,
        &idx.always_verify,
        &idx.ignore_affected,
    )
}

fn nearest_nonroot_pkg(
    workspace: &Path,
    rel: &str,
    pkg_rules: &FxHashMap<String, Vec<NodeId>>,
) -> Option<String> {
    let mut cur = Path::new(rel).parent()?;
    while let Some(dir) = cur.to_str() {
        if dir.is_empty() || dir == "." {
            break;
        }
        let norm = dir.replace('\\', "/");
        if pkg_rules.contains_key(&norm) {
            return Some(norm);
        }
        let abs = workspace.join(dir);
        if abs.join("BUILD.bazel").is_file() || abs.join("BUILD").is_file() {
            return Some(norm);
        }
        cur = match cur.parent() {
            Some(p) => p,
            None => break,
        };
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::proto::{Attribute, Rule, SourceFile, Target, target_type};
    use tempfile::TempDir;

    fn make_synthetic_graph(ws: &Path) -> BuildGraph {
        fs::create_dir_all(ws.join("crates/vfs/src")).unwrap();
        fs::create_dir_all(ws.join("examples")).unwrap();
        fs::create_dir_all(ws.join("rbe/verify")).unwrap();
        fs::create_dir_all(ws.join("site")).unwrap();
        fs::write(ws.join("crates/vfs/BUILD.bazel"), "").unwrap();
        fs::write(ws.join("crates/vfs/Cargo.toml"), "").unwrap();
        fs::write(ws.join("crates/vfs/src/lib.rs"), "").unwrap();
        fs::write(ws.join("examples/BUILD.bazel"), "").unwrap();
        fs::write(ws.join("rbe/macros.bzl"), "").unwrap();
        fs::write(ws.join("MODULE.bazel"), r#"manifests = ["//:Cargo.toml"]"#).unwrap();

        let mut g = BuildGraph::with_capacity(32);

        // Source files
        for (name, subincludes) in [
            ("//crates/vfs:Cargo.toml", vec![]),
            ("//crates/vfs:src/lib.rs", vec![]),
            ("//crates/vfs:BUILD.bazel", vec![]),
            ("//examples:BUILD.bazel", vec!["//rbe:macros.bzl"]),
            ("//examples:demo.c", vec![]),
            ("//rbe:macros.bzl", vec![]),
            ("//site:index.html", vec![]),
        ] {
            g.ingest_target(
                Target {
                    r#type: Some(target_type::SOURCE_FILE),
                    source_file: Some(SourceFile {
                        name: Some(name.into()),
                        subinclude: subincludes.into_iter().map(str::to_string).collect(),
                        ..Default::default()
                    }),
                    ..Default::default()
                },
                Some(ws),
            );
        }

        // Rules
        for (name, rc, deps, tags) in [
            (
                "//:mq_barrier_inputs",
                "filegroup",
                vec!["//crates/vfs:Cargo.toml"],
                vec!["mq-barrier"],
            ),
            (
                "//crates/audit:legal_test",
                "sh_test",
                vec!["//crates/vfs:src/lib.rs"],
                vec!["mq-always-verify"],
            ),
            (
                "//crates/vfs:vfs",
                "rust_library",
                vec!["//crates/vfs:src/lib.rs"],
                vec![],
            ),
            (
                "//crates/vfs:vfs_test",
                "rust_test",
                vec!["//crates/vfs:vfs"],
                vec![],
            ),
            (
                "//examples:demo_test",
                "sh_test",
                vec!["//examples:demo.c"],
                vec![],
            ),
            (
                "//rbe:rbe_doctor_test",
                "sh_test",
                vec!["//examples:BUILD.bazel"],
                vec![],
            ),
            (
                "//rbe/verify:win_vfs_test",
                "windows_rbe_test",
                vec!["//crates/vfs:vfs_test"],
                vec!["manual", "windows"],
            ),
            (
                "//rbe/verify:win_other_test",
                "windows_rbe_test",
                vec!["//examples:demo_test"],
                vec!["manual", "windows"],
            ),
            (
                "//rbe/verify:all_matrix",
                "test_suite",
                vec!["//rbe/verify:win_vfs_test", "//rbe/verify:win_other_test"],
                vec!["manual"],
            ),
            (
                "//rbe:verify_matrix",
                "test_suite",
                vec!["//rbe/verify:all_matrix"],
                vec!["manual"],
            ),
            (
                "//site:smoke_test",
                "sh_test",
                vec!["//site:index.html"],
                vec![],
            ),
            (
                "//site:catalog_live_test",
                "sh_test",
                vec!["//site:index.html"],
                vec!["manual"],
            ),
        ] {
            g.ingest_target(
                Target {
                    r#type: Some(target_type::RULE),
                    rule: Some(Rule {
                        name: Some(name.into()),
                        rule_class: Some(rc.into()),
                        rule_input: deps.into_iter().map(str::to_string).collect(),
                        attribute: vec![Attribute {
                            name: Some("tags".into()),
                            string_list_value: tags.into_iter().map(str::to_string).collect(),
                            ..Default::default()
                        }],
                        ..Default::default()
                    }),
                    ..Default::default()
                },
                Some(ws),
            );
        }

        g.link_build_subincludes(Some(ws));
        g.build_reverse_edges();
        g
    }

    #[test]
    fn new_file_in_crate_does_not_trigger_cargo_toml_mq_barrier() {
        let tmp = TempDir::new().unwrap();
        let g = make_synthetic_graph(tmp.path());
        let cfg = MqImpactConfig {
            universe: vec!["//...".into(), "//rbe:verify_matrix".into()],
            ..Default::default()
        };

        let c_new_rs = ImpactChange {
            id: "new_rs".into(),
            paths: vec![
                "crates/vfs/src/lib.rs".into(),
                "crates/vfs/src/new_tests.rs".into(),
            ],
            file_changes: Vec::new(),
        };
        let c_cargo = ImpactChange {
            id: "cargo_toml".into(),
            paths: vec!["crates/vfs/Cargo.toml".into()],
            file_changes: Vec::new(),
        };
        let c_build = ImpactChange {
            id: "sub_build".into(),
            paths: vec!["examples/BUILD.bazel".into()],
            file_changes: Vec::new(),
        };
        let c_new_pkg = ImpactChange {
            id: "new_pkg".into(),
            paths: vec!["crates/darwin/BUILD.bazel".into()],
            file_changes: Vec::new(),
        };
        let c_bzl = ImpactChange {
            id: "bzl_edit".into(),
            paths: vec!["rbe/macros.bzl".into()],
            file_changes: Vec::new(),
        };
        let c_site = ImpactChange {
            id: "site_edit".into(),
            paths: vec!["site/index.html".into()],
            file_changes: Vec::new(),
        };

        let res = analyze_changes_against_graph(
            &g,
            tmp.path(),
            &cfg,
            &[&c_new_rs, &c_cargo, &c_build, &c_new_pkg, &c_bzl, &c_site],
        );

        // 1. New `.rs` file in crate MUST stay Scoped (no false mq_barrier_tag via Cargo.toml!),
        //    and MUST include ONLY the affected suite member `//rbe/verify:win_vfs_test`.
        let r_new = &res["new_rs"];
        assert_eq!(r_new.mode, ImpactMode::Scoped);
        assert_eq!(r_new.barrier_class, BarrierClass::None);
        assert!(r_new.verify.contains(&"//crates/vfs:vfs_test".to_string()));
        assert!(r_new.verify.contains(&"//rbe/verify:win_vfs_test".to_string()));
        assert!(!r_new.verify.contains(&"//rbe/verify:win_other_test".to_string()));
        assert!(!r_new.verify.contains(&"//rbe:verify_matrix".to_string()));

        // 2. Real edit to `crates/vfs/Cargo.toml` MUST still trigger `mq_barrier_tag`.
        assert_eq!(res["cargo_toml"].mode, ImpactMode::Barrier);
        assert_eq!(res["cargo_toml"].barrier_class, BarrierClass::MqBarrierTag);

        // 3. Existing subpackage `examples/BUILD.bazel` stays Scoped with `//examples:all` + `rbe_doctor_test`.
        let r_build = &res["sub_build"];
        assert_eq!(r_build.mode, ImpactMode::Scoped);
        assert!(r_build.verify.contains(&"//examples:all".to_string()));
        assert!(r_build.verify.contains(&"//rbe:rbe_doctor_test".to_string()));
        assert!(r_build.verify.contains(&"//rbe/verify:win_other_test".to_string()));
        assert!(!r_build.verify.contains(&"//rbe/verify:win_vfs_test".to_string()));

        // 4. Brand-new package `crates/darwin/BUILD.bazel` triggers Structural barrier.
        assert_eq!(res["new_pkg"].mode, ImpactMode::Barrier);
        assert_eq!(res["new_pkg"].barrier_class, BarrierClass::Structural);

        // 5. `.bzl` edit scopes ONLY to packages loading `//rbe:macros.bzl` (`//examples` + its suite test).
        let r_bzl = &res["bzl_edit"];
        assert_eq!(r_bzl.mode, ImpactMode::Scoped);
        assert!(r_bzl.verify.contains(&"//examples:demo_test".to_string()));
        assert!(r_bzl.verify.contains(&"//rbe/verify:win_other_test".to_string()));
        assert!(!r_bzl.verify.contains(&"//crates/vfs:vfs_test".to_string()));

        // 6. Site edit excludes unrelated manual test `//site:catalog_live_test`.
        let r_site = &res["site_edit"];
        assert_eq!(r_site.mode, ImpactMode::Scoped);
        assert!(r_site.verify.contains(&"//site:smoke_test".to_string()));
        assert!(!r_site.verify.contains(&"//site:catalog_live_test".to_string()));
    }
}
