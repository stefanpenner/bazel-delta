//! Real-Bazel Kitchen-Sink Differential Oracle (`tests/nemesis_real_bazel.rs`).
//!
//! Runs ONE shared temporary real-Bazel Bzlmod workspace (reusing a single warm Bazel server
//! guarded by `common::BazelShutdownGuard`) and compares EVERY `bazel-delta` engine against an
//! independent ground-truth oracle built directly from Bazel's own `aquery` action graph +
//! on-disk file content digests (ZERO shared production logic with `bazel_delta::*`).
//!
//! Kitchen-sink coverage:
//! - Custom Starlark rule with `attr.int_list`, `attr.string_list_dict`, `attr.label_dict_unary`,
//!   `attr.label_list_dict`, `attr.label_keyed_string_dict`.
//! - `genrule` with scalar `select()` on `cmd` + `config_setting` / `platform`.
//! - Cross-package `glob(["*.txt"])` -> zero-action `filegroup` -> cross-package `alias`
//!   -> `genrule` -> custom `test = True` rule.
//! - Pure Starlark `_impl`-only `.bzl` change AND symlinked Starlark with non-`.bzl` target
//!   (`p/defs.bzl -> ../shared/rules.star`).
//! - Directory-component symlink (`p/vendor/input.txt` where `p/vendor -> ../shared`) and
//!   2-hop symlink chain (`p/link -> ../mid/cur -> ../data/val.txt`).
//! - `MODULE.bazel` `include("//config:deps.MODULE.bazel")` backed by a local zero-network
//!   module extension (`@ext_cfg//:val.txt`) + `.bazelrc` `try-import %workspace%/tools/opt.rc # comment`.
//! - `test_suite` containing a `manual` test (alongside an orphan `manual` test) + `mq-barrier` tag.
//! - Stale-drift widening (`baseline_sha != base_sha`) against real Bazel commits.

mod common;

use std::collections::BTreeSet;
use std::fs;
use std::process::Command;
use std::time::Instant;

use serde_json::Value;
use tempfile::TempDir;

use common::BazelShutdownGuard;
use common::workspace::TestWorkspace;

/// Independent Bazel ground-truth oracle.
///
/// INVARIANT: This module MUST NOT import anything from `bazel_delta::*`.
/// Truth is derived strictly from Bazel's own `bazel aquery --output=jsonproto` action graph,
/// `bazel query` metadata for `manual` / `test_suite` classification, and raw on-disk bytes.
mod real_bazel_oracle {
    use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
    use std::fs;
    use std::path::{Path, PathBuf};
    use std::process::Command;

    use serde_json::Value;

    #[derive(Debug, Clone)]
    pub struct OracleSnapshot {
        /// Main-repo target label -> transitive BLAKE3 fingerprint of all owned Bazel actions
        /// (mnemonic, actionKey, arguments, environmentVariables, and transitive input digests).
        pub action_fingerprints: BTreeMap<String, [u8; 32]>,
        /// Main-repo targets carrying the `manual` tag according to `bazel query`.
        pub manual_targets: BTreeSet<String>,
        /// `test_suite` label -> expanded member test labels according to `bazel query tests(...)`.
        pub suite_members: BTreeMap<String, BTreeSet<String>>,
    }

    #[derive(Debug, Clone)]
    pub struct OracleDiff {
        /// All main-repo action-owning targets whose Bazel action graph/inputs changed (or were added).
        pub all_changed: BTreeSet<String>,
        /// Subset of `all_changed` excluding targets tagged `manual` in `head`.
        pub non_manual_changed: BTreeSet<String>,
    }

    impl OracleDiff {
        pub fn suite_changed(&self, suite: &str, head: &OracleSnapshot) -> BTreeSet<String> {
            let Some(members) = head.suite_members.get(suite) else {
                return BTreeSet::new();
            };
            self.all_changed
                .iter()
                .filter(|t| members.contains(*t))
                .cloned()
                .collect()
        }
    }

    fn run_bazel(ws: &Path, args: &[&str]) -> Vec<u8> {
        let out = Command::new("bazel")
            .current_dir(ws)
            .args(args)
            .output()
            .expect("spawn bazel for oracle");
        assert!(
            out.status.success(),
            "oracle bazel {args:?} failed (status={}):\nstdout={}\nstderr={}",
            out.status,
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        out.stdout
    }

    pub fn bazel_output_base(ws: &Path) -> PathBuf {
        let out = run_bazel(ws, &["info", "output_base"]);
        PathBuf::from(String::from_utf8(out).expect("utf8").trim())
    }

    fn normalize_main_label(raw: &str) -> Option<String> {
        if let Some(rest) = raw.strip_prefix("@@//") {
            Some(format!("//{rest}"))
        } else if let Some(rest) = raw.strip_prefix("@//") {
            Some(format!("//{rest}"))
        } else if raw.starts_with("//") {
            Some(raw.to_string())
        } else {
            None
        }
    }

    fn hash_path_on_disk(ws: &Path, output_base: &Path, rel: &str) -> [u8; 32] {
        let candidate = if rel.starts_with("external/") {
            output_base.join(rel)
        } else {
            ws.join(rel)
        };
        let mut h = blake3::Hasher::new();
        h.update(b"ORACLE_INPUT\0");
        h.update(rel.as_bytes());
        h.update(b"\0");
        if let Ok(meta) = fs::metadata(&candidate) {
            if meta.is_file() {
                let bytes = fs::read(&candidate).unwrap_or_default();
                h.update(b"FILE\0");
                h.update(&(bytes.len() as u64).to_le_bytes());
                h.update(&bytes);
            } else if meta.is_dir() {
                h.update(b"DIR\0");
                hash_dir_recursive(&candidate, &mut h);
            } else {
                h.update(b"OTHER\0");
            }
        } else {
            h.update(b"MISSING\0");
        }
        *h.finalize().as_bytes()
    }

    fn hash_dir_recursive(dir: &Path, h: &mut blake3::Hasher) {
        let Ok(rd) = fs::read_dir(dir) else {
            return;
        };
        let mut entries: Vec<(String, PathBuf)> = rd
            .filter_map(|e| e.ok())
            .map(|e| (e.file_name().to_string_lossy().into_owned(), e.path()))
            .collect();
        entries.sort_by(|a, b| a.0.cmp(&b.0));
        for (name, path) in entries {
            h.update(name.as_bytes());
            h.update(b"\0");
            if let Ok(meta) = fs::metadata(&path) {
                if meta.is_file() {
                    let bytes = fs::read(&path).unwrap_or_default();
                    h.update(&(bytes.len() as u64).to_le_bytes());
                    h.update(&bytes);
                } else if meta.is_dir() {
                    hash_dir_recursive(&path, h);
                }
            }
        }
    }

    struct RawAction {
        target_id: u64,
        mnemonic: String,
        action_key: String,
        arguments: Vec<String>,
        env: Vec<(String, String)>,
        input_depset_ids: Vec<u64>,
        output_ids: Vec<u64>,
    }

    /// Snapshot Bazel's own action graph (`aquery --output=jsonproto`) and query metadata at HEAD.
    pub fn snapshot(ws: &Path, output_base: &Path, suites: &[&str]) -> OracleSnapshot {
        // Query Bazel directly for `manual` tags and explicit `test_suite` membership FIRST,
        // so `aquery` can explicitly include `manual` targets (Bazel `aquery //...:*` skips
        // unreferenced `manual` targets unless named explicitly).
        let manual_out = run_bazel(
            ws,
            &[
                "query",
                "--noshow_progress",
                r#"attr(tags, "\bmanual\b", //...:*)"#,
            ],
        );
        let manual_targets: BTreeSet<String> = String::from_utf8_lossy(&manual_out)
            .lines()
            .filter_map(|l| normalize_main_label(l.trim()))
            .collect();

        let mut suite_members = BTreeMap::new();
        for &suite in suites {
            let expr = format!("tests({suite})");
            let out = run_bazel(ws, &["query", "--noshow_progress", &expr]);
            let members: BTreeSet<String> = String::from_utf8_lossy(&out)
                .lines()
                .filter_map(|l| normalize_main_label(l.trim()))
                .collect();
            suite_members.insert(suite.to_string(), members);
        }

        let action_fingerprints =
            snapshot_action_fingerprints(ws, output_base, &manual_targets);

        OracleSnapshot {
            action_fingerprints,
            manual_targets,
            suite_members,
        }
    }

    /// Fast per-mutation snapshot reusing static `manual_targets` & `suite_members` from `base`,
    /// running ONLY ONE `bazel aquery --output=jsonproto` per mutation.
    pub fn snapshot_reusing_meta(
        ws: &Path,
        output_base: &Path,
        base: &OracleSnapshot,
    ) -> OracleSnapshot {
        OracleSnapshot {
            action_fingerprints: snapshot_action_fingerprints(
                ws,
                output_base,
                &base.manual_targets,
            ),
            manual_targets: base.manual_targets.clone(),
            suite_members: base.suite_members.clone(),
        }
    }

    fn snapshot_action_fingerprints(
        ws: &Path,
        output_base: &Path,
        extra_targets: &BTreeSet<String>,
    ) -> BTreeMap<String, [u8; 32]> {
        let mut expr = String::from("//...:*");
        for t in extra_targets {
            expr.push_str(" + ");
            expr.push_str(t);
        }
        let aquery_bytes = run_bazel(
            ws,
            &[
                "aquery",
                "--noshow_progress",
                "--output=jsonproto",
                "--include_commandline",
                "--include_artifacts",
                &expr,
            ],
        );
        let root: Value =
            serde_json::from_slice(&aquery_bytes).expect("parse bazel aquery jsonproto");

        // 1. Reconstruct path fragments (`id -> relative path`).
        let mut frag_raw: HashMap<u64, (String, Option<u64>)> = HashMap::new();
        if let Some(frags) = root.get("pathFragments").and_then(Value::as_array) {
            for f in frags {
                let id = f.get("id").and_then(Value::as_u64).unwrap_or(0);
                let label = f
                    .get("label")
                    .and_then(Value::as_str)
                    .unwrap_or("")
                    .to_string();
                let parent = f.get("parentId").and_then(Value::as_u64).filter(|&p| p != 0);
                frag_raw.insert(id, (label, parent));
            }
        }
        let mut frag_cache: HashMap<u64, String> = HashMap::new();
        fn resolve_frag(
            id: u64,
            raw: &HashMap<u64, (String, Option<u64>)>,
            cache: &mut HashMap<u64, String>,
        ) -> String {
            if let Some(s) = cache.get(&id) {
                return s.clone();
            }
            let Some((lbl, parent)) = raw.get(&id) else {
                return String::new();
            };
            let full = match parent {
                Some(pid) => {
                    let p = resolve_frag(*pid, raw, cache);
                    if p.is_empty() {
                        lbl.clone()
                    } else {
                        format!("{p}/{lbl}")
                    }
                }
                None => lbl.clone(),
            };
            cache.insert(id, full.clone());
            full
        }

        // 2. Artifacts (`id -> execroot-relative path`).
        let mut artifact_paths: HashMap<u64, String> = HashMap::new();
        if let Some(arts) = root.get("artifacts").and_then(Value::as_array) {
            for a in arts {
                let id = a.get("id").and_then(Value::as_u64).unwrap_or(0);
                let fid = a.get("pathFragmentId").and_then(Value::as_u64).unwrap_or(0);
                let path = resolve_frag(fid, &frag_raw, &mut frag_cache);
                artifact_paths.insert(id, path);
            }
        }

        // 3. DepSetOfFiles (`id -> (direct_artifacts, transitive_depsets)`).
        let mut depsets: HashMap<u64, (Vec<u64>, Vec<u64>)> = HashMap::new();
        if let Some(ds_arr) = root.get("depSetOfFiles").and_then(Value::as_array) {
            for ds in ds_arr {
                let id = ds.get("id").and_then(Value::as_u64).unwrap_or(0);
                let direct: Vec<u64> = ds
                    .get("directArtifactIds")
                    .and_then(Value::as_array)
                    .map(|a| a.iter().filter_map(Value::as_u64).collect())
                    .unwrap_or_default();
                let trans: Vec<u64> = ds
                    .get("transitiveDepSetIds")
                    .and_then(Value::as_array)
                    .map(|a| a.iter().filter_map(Value::as_u64).collect())
                    .unwrap_or_default();
                depsets.insert(id, (direct, trans));
            }
        }

        // 4. Targets (`id -> normalized label`).
        let mut target_labels: HashMap<u64, String> = HashMap::new();
        if let Some(tgts) = root.get("targets").and_then(Value::as_array) {
            for t in tgts {
                let id = t.get("id").and_then(Value::as_u64).unwrap_or(0);
                if let Some(lbl) = t.get("label").and_then(Value::as_str) {
                    target_labels.insert(id, lbl.to_string());
                }
            }
        }

        // 5. Actions & output producer map (`output_artifact_id -> action_idx`).
        let mut actions: Vec<RawAction> = Vec::new();
        let mut producer_of: HashMap<u64, usize> = HashMap::new();
        if let Some(acts) = root.get("actions").and_then(Value::as_array) {
            for a in acts {
                let target_id = a.get("targetId").and_then(Value::as_u64).unwrap_or(0);
                let mnemonic = a
                    .get("mnemonic")
                    .and_then(Value::as_str)
                    .unwrap_or("")
                    .to_string();
                let action_key = a
                    .get("actionKey")
                    .and_then(Value::as_str)
                    .unwrap_or("")
                    .to_string();
                let arguments: Vec<String> = a
                    .get("arguments")
                    .and_then(Value::as_array)
                    .map(|arr| {
                        arr.iter()
                            .filter_map(Value::as_str)
                            .map(ToOwned::to_owned)
                            .collect()
                    })
                    .unwrap_or_default();
                let mut env: Vec<(String, String)> = a
                    .get("environmentVariables")
                    .and_then(Value::as_array)
                    .map(|arr| {
                        arr.iter()
                            .map(|kv| {
                                (
                                    kv.get("key")
                                        .and_then(Value::as_str)
                                        .unwrap_or("")
                                        .to_string(),
                                    kv.get("value")
                                        .and_then(Value::as_str)
                                        .unwrap_or("")
                                        .to_string(),
                                )
                            })
                            .collect()
                    })
                    .unwrap_or_default();
                env.sort();
                let input_depset_ids: Vec<u64> = a
                    .get("inputDepSetIds")
                    .and_then(Value::as_array)
                    .map(|arr| arr.iter().filter_map(Value::as_u64).collect())
                    .unwrap_or_default();
                let output_ids: Vec<u64> = a
                    .get("outputIds")
                    .and_then(Value::as_array)
                    .map(|arr| arr.iter().filter_map(Value::as_u64).collect())
                    .unwrap_or_default();
                let idx = actions.len();
                for &oid in &output_ids {
                    producer_of.insert(oid, idx);
                }
                actions.push(RawAction {
                    target_id,
                    mnemonic,
                    action_key,
                    arguments,
                    env,
                    input_depset_ids,
                    output_ids,
                });
            }
        }

        // 6. Compute transitive action fingerprints (memoized over the action DAG).
        let mut action_memo: HashMap<usize, [u8; 32]> = HashMap::new();
        let mut disk_cache: HashMap<String, [u8; 32]> = HashMap::new();
        let mut visiting: HashSet<usize> = HashSet::new();

        #[allow(clippy::too_many_arguments)]
        fn eval_action(
            idx: usize,
            actions: &[RawAction],
            depsets: &HashMap<u64, (Vec<u64>, Vec<u64>)>,
            artifact_paths: &HashMap<u64, String>,
            producer_of: &HashMap<u64, usize>,
            ws: &Path,
            output_base: &Path,
            action_memo: &mut HashMap<usize, [u8; 32]>,
            disk_cache: &mut HashMap<String, [u8; 32]>,
            visiting: &mut HashSet<usize>,
        ) -> [u8; 32] {
            if let Some(&d) = action_memo.get(&idx) {
                return d;
            }
            if !visiting.insert(idx) {
                return [0u8; 32];
            }
            let act = &actions[idx];
            // Expand all transitive input artifacts for this action.
            let mut seen_ds = HashSet::new();
            let mut stack = act.input_depset_ids.clone();
            let mut input_arts: Vec<u64> = Vec::new();
            while let Some(ds_id) = stack.pop() {
                if !seen_ds.insert(ds_id) {
                    continue;
                }
                if let Some((direct, trans)) = depsets.get(&ds_id) {
                    input_arts.extend_from_slice(direct);
                    stack.extend_from_slice(trans);
                }
            }
            let mut input_entries: Vec<(String, [u8; 32])> = Vec::with_capacity(input_arts.len());
            for aid in input_arts {
                let path = artifact_paths.get(&aid).cloned().unwrap_or_default();
                let digest = if let Some(&prod_idx) = producer_of.get(&aid) {
                    eval_action(
                        prod_idx,
                        actions,
                        depsets,
                        artifact_paths,
                        producer_of,
                        ws,
                        output_base,
                        action_memo,
                        disk_cache,
                        visiting,
                    )
                } else {
                    *disk_cache
                        .entry(path.clone())
                        .or_insert_with(|| hash_path_on_disk(ws, output_base, &path))
                };
                input_entries.push((path, digest));
            }
            input_entries.sort_unstable();
            input_entries.dedup();

            let mut output_paths: Vec<String> = act
                .output_ids
                .iter()
                .filter_map(|oid| artifact_paths.get(oid).cloned())
                .collect();
            output_paths.sort();

            let mut h = blake3::Hasher::new();
            h.update(b"ORACLE_ACTION_V1\0");
            h.update(act.mnemonic.as_bytes());
            h.update(b"\0");
            h.update(act.action_key.as_bytes());
            h.update(b"\0");
            for arg in &act.arguments {
                h.update(&(arg.len() as u64).to_le_bytes());
                h.update(arg.as_bytes());
            }
            h.update(b"\0ENV\0");
            for (k, v) in &act.env {
                h.update(k.as_bytes());
                h.update(b"=");
                h.update(v.as_bytes());
                h.update(b"\0");
            }
            h.update(b"\0OUTS\0");
            for o in &output_paths {
                h.update(o.as_bytes());
                h.update(b"\0");
            }
            h.update(b"\0INS\0");
            for (p, d) in &input_entries {
                h.update(p.as_bytes());
                h.update(b"\0");
                h.update(d);
            }
            let res = *h.finalize().as_bytes();
            visiting.remove(&idx);
            action_memo.insert(idx, res);
            res
        }

        let mut per_target: BTreeMap<String, Vec<[u8; 32]>> = BTreeMap::new();
        for idx in 0..actions.len() {
            let tid = actions[idx].target_id;
            let Some(raw_lbl) = target_labels.get(&tid) else {
                continue;
            };
            let Some(norm_lbl) = normalize_main_label(raw_lbl) else {
                continue;
            };
            let d = eval_action(
                idx,
                &actions,
                &depsets,
                &artifact_paths,
                &producer_of,
                ws,
                output_base,
                &mut action_memo,
                &mut disk_cache,
                &mut visiting,
            );
            per_target.entry(norm_lbl).or_default().push(d);
        }

        let mut action_fingerprints = BTreeMap::new();
        for (lbl, mut digests) in per_target {
            digests.sort_unstable();
            let mut h = blake3::Hasher::new();
            h.update(b"ORACLE_TARGET_V1\0");
            h.update(lbl.as_bytes());
            h.update(b"\0");
            for d in &digests {
                h.update(d);
            }
            action_fingerprints.insert(lbl, *h.finalize().as_bytes());
        }

        action_fingerprints
    }

    pub fn diff(base: &OracleSnapshot, head: &OracleSnapshot) -> OracleDiff {
        let mut all_changed = BTreeSet::new();
        for (lbl, head_fp) in &head.action_fingerprints {
            if base.action_fingerprints.get(lbl) != Some(head_fp) {
                all_changed.insert(lbl.clone());
            }
        }
        let non_manual_changed = all_changed
            .iter()
            .filter(|lbl| !head.manual_targets.contains(*lbl))
            .cloned()
            .collect();
        OracleDiff {
            all_changed,
            non_manual_changed,
        }
    }

    /// Returns true if `patterns` (concrete labels or Bazel wildcards `//...`, `//pkg/...`,
    /// `//pkg:all`, `//pkg:*`) covers `target`.
    pub fn patterns_cover_target(patterns: &BTreeSet<String>, target: &str) -> bool {
        if patterns.contains(target)
            || patterns.contains("//...")
            || patterns.contains("//...:*")
            || patterns.contains("//...:all")
        {
            return true;
        }
        for pat in patterns {
            if let Some(prefix) = pat
                .strip_suffix("/...")
                .or_else(|| pat.strip_suffix("/...:*"))
                .or_else(|| pat.strip_suffix("/...:all"))
            {
                if target.starts_with(&format!("{prefix}:"))
                    || target.starts_with(&format!("{prefix}/"))
                {
                    return true;
                }
            } else if let Some(pkg) = pat
                .strip_suffix(":all")
                .or_else(|| pat.strip_suffix(":*"))
            {
                if target.starts_with(&format!("{pkg}:")) {
                    return true;
                }
            }
        }
        false
    }

    pub fn missing_from_engine(
        gt: &BTreeSet<String>,
        engine_patterns: &BTreeSet<String>,
    ) -> Vec<String> {
        gt.iter()
            .filter(|t| !patterns_cover_target(engine_patterns, t))
            .cloned()
            .collect()
    }
}

fn require_or_skip_bazel() -> bool {
    let available = Command::new("bazel")
        .arg("--version")
        .output()
        .is_ok_and(|o| o.status.success());
    if available {
        return true;
    }
    if std::env::var("BAZEL_DELTA_REQUIRE_BAZEL").as_deref() == Ok("1") {
        panic!("BAZEL_DELTA_REQUIRE_BAZEL=1 is set, but `bazel` is not available on PATH");
    }
    eprintln!("skipping nemesis_real_bazel: `bazel` binary not found on PATH");
    false
}

/// Build the baseline kitchen-sink Bzlmod workspace at commit `c0`.
fn populate_kitchen_sink_workspace(ws: &TestWorkspace) {
    // 1. MODULE.bazel + include("//config:deps.MODULE.bazel") backed by a local zero-network extension.
    ws.write(
        "MODULE.bazel",
        r#"module(name = "nemesis_kitchen_sink", version = "0.1.0")
include("//config:deps.MODULE.bazel")
"#,
    );
    ws.write(
        ".bazelrc",
        r#"startup --max_idle_secs=15
startup --shutdown_on_low_sys_mem
common --lockfile_mode=off
common --experimental_convenience_symlinks=ignore
try-import %workspace%/tools/opt.rc # comment
"#,
    );
    ws.write(
        "config/BUILD.bazel",
        r#"exports_files(["deps.MODULE.bazel", "ext.bzl"])
"#,
    );
    ws.write(
        "config/ext.bzl",
        r#"def _ext_cfg_repo_impl(rctx):
    rctx.file("BUILD.bazel", 'exports_files(["val.txt"])\n')
    rctx.file("val.txt", rctx.attr.value + "\n")

_ext_cfg_repo = repository_rule(
    implementation = _ext_cfg_repo_impl,
    attrs = {"value": attr.string(mandatory = True)},
)

_param = tag_class(attrs = {"value": attr.string(mandatory = True)})

def _cfg_ext_impl(mctx):
    val = "default"
    for mod in mctx.modules:
        for p in mod.tags.param:
            val = p.value
    _ext_cfg_repo(name = "ext_cfg", value = val)

cfg_ext = module_extension(
    implementation = _cfg_ext_impl,
    tag_classes = {"param": _param},
)
"#,
    );
    ws.write(
        "config/deps.MODULE.bazel",
        r#"cfg = use_extension("//config:ext.bzl", "cfg_ext")
cfg.param(value = "v1")
use_repo(cfg, "ext_cfg")
"#,
    );
    ws.write(
        "extuser/BUILD.bazel",
        r#"genrule(
    name = "uses_ext_cfg",
    srcs = ["@ext_cfg//:val.txt"],
    outs = ["ext_cfg.out"],
    cmd = "cp $< $@",
)
"#,
    );

    // 2. Custom Starlark rule exercising all 5 exotic attribute types + `_impl`-only change.
    //    (`attr.string_keyed_label_dict` emits proto `LABEL_DICT_UNARY`.)
    ws.write(
        "star/rules.bzl",
        r#"_IMPL_TAG = "impl_v1"

def _kitchen_sink_impl(ctx):
    out = ctx.actions.declare_file(ctx.label.name + ".out")
    inputs = []
    for t in ctx.attr.unary_map.values():
        inputs.extend(t.files.to_list())
    for tlist in ctx.attr.list_map.values():
        for t in tlist:
            inputs.extend(t.files.to_list())
    for t in ctx.attr.keyed_map.keys():
        inputs.extend(t.files.to_list())
    keyed_summary = ",".join(sorted(["%s=%s" % (str(t.label), v) for t, v in ctx.attr.keyed_map.items()]))
    nums_summary = ",".join([str(n) for n in ctx.attr.nums])
    smap_summary = ",".join(sorted(["%s:%s" % (k, "/".join(v)) for k, v in ctx.attr.str_list_map.items()]))
    cmd = "echo '%s|%s|%s|%s' > %s && cat %s >> %s" % (
        _IMPL_TAG,
        nums_summary,
        smap_summary,
        keyed_summary,
        out.path,
        " ".join([f.path for f in inputs]),
        out.path,
    )
    ctx.actions.run_shell(
        inputs = inputs,
        outputs = [out],
        command = cmd,
        use_default_shell_env = True,
    )
    return [DefaultInfo(files = depset([out]))]

kitchen_sink_rule = rule(
    implementation = _kitchen_sink_impl,
    attrs = {
        "nums": attr.int_list(),
        "str_list_map": attr.string_list_dict(),
        "unary_map": attr.string_keyed_label_dict(allow_files = True),
        "list_map": attr.label_list_dict(allow_files = True),
        "keyed_map": attr.label_keyed_string_dict(allow_files = True),
    },
)
"#,
    );
    ws.write("star/unary.txt", "unary_v1\n");
    ws.write("star/list_a.txt", "list_a_v1\n");
    ws.write("star/keyed.txt", "keyed_v1\n");
    ws.write(
        "star/BUILD.bazel",
        r#"load(":rules.bzl", "kitchen_sink_rule")

# Give each exotic Starlark attribute its own target so mutations have zero cross-masking.
kitchen_sink_rule(
    name = "ks_int_list",
    nums = [1, 2, 3],
)

kitchen_sink_rule(
    name = "ks_str_list_dict",
    str_list_map = {"k": ["a", "b"]},
)

kitchen_sink_rule(
    name = "ks_unary",
    unary_map = {"u": "unary.txt"},
)

kitchen_sink_rule(
    name = "ks_list_dict",
    list_map = {"l": ["list_a.txt"]},
)

kitchen_sink_rule(
    name = "ks_keyed",
    keyed_map = {"keyed.txt": "val1"},
)

genrule(
    name = "ks_consumer",
    srcs = [":ks_keyed"],
    outs = ["ks_consumer.out"],
    cmd = "cp $< $@",
)
"#,
    );

    // 3. `genrule` with scalar `select()` on `cmd` + `config_setting`.
    ws.write("sel/seed.txt", "seed_v1\n");
    ws.write(
        "sel/BUILD.bazel",
        r#"constraint_setting(name = "mode")
constraint_value(name = "fast", constraint_setting = ":mode")
constraint_value(name = "slow", constraint_setting = ":mode")

platform(name = "plat_fast", constraint_values = [":fast"])
platform(name = "plat_slow", constraint_values = [":slow"])

config_setting(name = "is_fast", constraint_values = [":fast"])
config_setting(name = "is_slow", constraint_values = [":slow"])

genrule(
    name = "select_cmd_gen",
    srcs = ["seed.txt"],
    outs = ["sel.out"],
    cmd = select({
        ":is_fast": "cat $< > $@ && echo fast_v1 >> $@",
        ":is_slow": "cat $< > $@ && echo slow_v1 >> $@",
        "//conditions:default": "cat $< > $@ && echo def_v1 >> $@",
    }),
)
"#,
    );

    // 4. Cross-package `glob(["*.txt"])` -> zero-action `filegroup` -> cross-package `alias`
    //    -> `genrule` -> custom `test = True` rule.
    ws.write("core/a.txt", "a_v1\n");
    ws.write(
        "core/BUILD.bazel",
        r#"filegroup(
    name = "txts",
    srcs = glob(["*.txt"]),
    visibility = ["//visibility:public"],
)
"#,
    );
    ws.write(
        "bridge/BUILD.bazel",
        r#"alias(
    name = "txts_alias",
    actual = "//core:txts",
    visibility = ["//visibility:public"],
)
"#,
    );
    ws.write(
        "app/defs.bzl",
        r#"def _my_test_impl(ctx):
    exe = ctx.actions.declare_file(ctx.label.name + ".sh")
    dep_paths = " ".join([f.path for f in ctx.files.deps])
    ctx.actions.run_shell(
        inputs = ctx.files.deps,
        outputs = [exe],
        command = "printf '#!/bin/sh\\nexit 0\\n' > %s && chmod +x %s # %s" % (exe.path, exe.path, dep_paths),
    )
    return [DefaultInfo(
        executable = exe,
        runfiles = ctx.runfiles(files = ctx.files.deps),
    )]

my_test = rule(
    implementation = _my_test_impl,
    attrs = {
        "deps": attr.label_list(allow_files = True),
    },
    test = True,
)
"#,
    );
    ws.write(
        "app/BUILD.bazel",
        r#"load(":defs.bzl", "my_test")

exports_files(["defs.bzl"])

genrule(
    name = "bundle",
    srcs = ["//bridge:txts_alias"],
    outs = ["bundle.out"],
    cmd = "cat $(SRCS) > $@",
    visibility = ["//visibility:public"],
)

my_test(
    name = "chain_test",
    deps = [":bundle"],
)
"#,
    );

    // 5. Symlinked Starlark with non-`.bzl` target, directory-component symlink, and 2-hop symlink chain.
    ws.write(
        "shared/rules.star",
        r#"_STAR_TAG = "star_v1"

def _star_gen_impl(ctx):
    out = ctx.actions.declare_file(ctx.label.name + ".out")
    ctx.actions.run_shell(
        inputs = [ctx.file.src],
        outputs = [out],
        command = "echo '%s' > %s && cat %s >> %s" % (_STAR_TAG, out.path, ctx.file.src.path, out.path),
    )
    return [DefaultInfo(files = depset([out]))]

star_gen = rule(
    implementation = _star_gen_impl,
    attrs = {
        "src": attr.label(allow_single_file = True, mandatory = True),
    },
)
"#,
    );
    ws.write("shared/input.txt", "shared_input_v1\n");
    ws.write("data/val.txt", "val_one\n");
    ws.write("data/val2.txt", "val_two\n");
    ws.write("p/src.txt", "p_src_v1\n");
    ws.symlink("../data/val.txt", "mid/cur");
    ws.symlink("../shared/rules.star", "p/defs.bzl");
    ws.symlink("../shared", "p/vendor");
    ws.symlink("../mid/cur", "q/link");
    ws.write(
        "p/BUILD.bazel",
        r#"load(":defs.bzl", "star_gen")

star_gen(
    name = "from_star_link",
    src = "src.txt",
)

genrule(
    name = "uses_dir_symlink",
    srcs = ["vendor/input.txt"],
    outs = ["dir_sym.out"],
    cmd = "cp $< $@",
)
"#,
    );
    ws.write(
        "q/BUILD.bazel",
        r#"genrule(
    name = "uses_chain_symlink",
    srcs = ["link"],
    outs = ["chain_sym.out"],
    cmd = "cp $< $@",
)
"#,
    );

    // 6. `test_suite` containing a `manual` test + orphan `manual` test + `mq-barrier`-tagged target.
    ws.write("suite/suite_in.txt", "suite_in_v1\n");
    ws.write("suite/barrier_in.txt", "barrier_in_v1\n");
    ws.write(
        "suite/BUILD.bazel",
        r#"load("//app:defs.bzl", "my_test")

genrule(
    name = "suite_lib",
    srcs = ["suite_in.txt"],
    outs = ["suite_lib.out"],
    cmd = "cp $< $@",
)

my_test(
    name = "manual_suite_member",
    deps = [":suite_lib"],
    tags = ["manual"],
)

my_test(
    name = "orphan_manual_test",
    deps = [":suite_lib"],
    tags = ["manual"],
)

test_suite(
    name = "verify_suite",
    tests = [":manual_suite_member"],
)

genrule(
    name = "barrier_target",
    srcs = ["barrier_in.txt"],
    outs = ["barrier.out"],
    cmd = "cp $< $@",
    tags = ["mq-barrier"],
)
"#,
    );

    // 7. Unrelated control package.
    ws.write("unrelated/stay.txt", "unchanged\n");
    ws.write(
        "unrelated/BUILD.bazel",
        r#"genrule(
    name = "untouched",
    srcs = ["stay.txt"],
    outs = ["stay.out"],
    cmd = "cp $< $@",
)
"#,
    );
}

fn parse_diff_json_targets(stdout: &[u8], context: &str) -> (BTreeSet<String>, Value) {
    let val: Value = serde_json::from_slice(stdout).unwrap_or_else(|e| {
        panic!(
            "{context}: invalid JSON ({e}):\n{}",
            String::from_utf8_lossy(stdout)
        )
    });
    let targets: BTreeSet<String> = val
        .get("impacted_targets")
        .and_then(Value::as_array)
        .unwrap_or_else(|| panic!("{context}: missing impacted_targets in {val}"))
        .iter()
        .filter_map(Value::as_str)
        .map(ToOwned::to_owned)
        .collect();
    (targets, val)
}

fn run_delta_ok(ws: &TestWorkspace, args: &[&str], context: &str) -> Vec<u8> {
    let out = ws.run_delta(args);
    assert!(
        out.status.success(),
        "{context} failed (status={}):\nargs={args:?}\nstdout={}\nstderr={}",
        out.status,
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
    out.stdout
}

fn run_delta_stdin_ok(ws: &TestWorkspace, args: &[&str], stdin: &[u8], context: &str) -> Vec<u8> {
    let out = ws.run_delta_with_stdin(args, stdin);
    assert!(
        out.status.success(),
        "{context} failed (status={}):\nargs={args:?}\nstdout={}\nstderr={}",
        out.status,
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
    out.stdout
}

fn parse_lines_set(stdout: &[u8]) -> BTreeSet<String> {
    String::from_utf8_lossy(stdout)
        .lines()
        .map(str::trim)
        .filter(|l| !l.is_empty())
        .map(ToOwned::to_owned)
        .collect()
}

/// Build a single `ImpactChange` JSON object directly from `git diff --name-status -z <base> <head>`.
fn build_mq_change_from_git(ws: &TestWorkspace, base: &str, head: &str, id: &str) -> Value {
    let out = Command::new("git")
        .current_dir(ws.path())
        .args(["diff", "--name-status", "-z", base, head])
        .output()
        .expect("git diff --name-status -z");
    assert!(out.status.success(), "git diff failed");
    let parts: Vec<&[u8]> = out.stdout.split(|&b| b == 0).filter(|s| !s.is_empty()).collect();
    let mut paths: Vec<String> = Vec::new();
    let mut file_changes: Vec<Value> = Vec::new();
    let mut i = 0usize;
    while i < parts.len() {
        let status_raw = String::from_utf8_lossy(parts[i]).into_owned();
        let status_code = status_raw.chars().next().unwrap_or('M');
        if (status_code == 'R' || status_code == 'C') && i + 2 < parts.len() {
            let old_p = String::from_utf8_lossy(parts[i + 1]).into_owned();
            let new_p = String::from_utf8_lossy(parts[i + 2]).into_owned();
            paths.push(old_p.clone());
            paths.push(new_p.clone());
            file_changes.push(serde_json::json!({ "status": "D", "path": old_p }));
            file_changes.push(serde_json::json!({ "status": "A", "path": new_p }));
            i += 3;
        } else if i + 1 < parts.len() {
            let p = String::from_utf8_lossy(parts[i + 1]).into_owned();
            paths.push(p.clone());
            file_changes.push(serde_json::json!({ "status": status_code.to_string(), "path": p }));
            i += 2;
        } else {
            break;
        }
    }
    serde_json::json!({
        "id": id,
        "paths": paths,
        "file_changes": file_changes,
    })
}

/// Build an `ImpactRequest` JSON v1 payload for one or more candidate changes.
fn build_mq_batch_request(base: &str, changes: &[Value]) -> Vec<u8> {
    serde_json::to_vec(&serde_json::json!({
        "schema_version": 1,
        "base_sha": base,
        "changes": changes,
    }))
    .unwrap()
}

fn build_mq_request_from_git(ws: &TestWorkspace, base: &str, head: &str, id: &str) -> Vec<u8> {
    let change = build_mq_change_from_git(ws, base, head, id);
    build_mq_batch_request(base, &[change])
}

fn assert_superset(
    mutation: &str,
    engine: &str,
    gt: &BTreeSet<String>,
    engine_out: &BTreeSet<String>,
) {
    let missing = real_bazel_oracle::missing_from_engine(gt, engine_out);
    assert!(
        missing.is_empty(),
        "SOUNDNESS VIOLATION in mutation `{mutation}` engine `{engine}`!\n  missing from engine: {missing:?}\n  ground truth:        {gt:?}\n  engine output:       {engine_out:?}"
    );
}

fn assert_mq_sound(
    mutation: &str,
    engine: &str,
    gt: &BTreeSet<String>,
    stdout: &[u8],
    item_id: &str,
    expect_barrier_class: Option<&str>,
) -> Value {
    let resp: Value = serde_json::from_slice(stdout).unwrap_or_else(|e| {
        panic!(
            "{mutation} [{engine}]: invalid mq-impact JSON ({e}):\n{}",
            String::from_utf8_lossy(stdout)
        )
    });
    let item = resp
        .get("results")
        .and_then(|r| r.get(item_id))
        .unwrap_or_else(|| panic!("{mutation} [{engine}]: missing result for `{item_id}` in {resp}"));
    let mode = item.get("mode").and_then(Value::as_str).unwrap_or("");
    let barrier_class = item
        .get("barrier_class")
        .and_then(Value::as_str)
        .unwrap_or("");

    if let Some(expected_cls) = expect_barrier_class {
        assert_eq!(
            mode, "barrier",
            "{mutation} [{engine}]: expected barrier mode (class={expected_cls}), got {item}"
        );
        assert_eq!(
            barrier_class, expected_cls,
            "{mutation} [{engine}]: expected barrier_class `{expected_cls}`, got `{barrier_class}` in {item}"
        );
    }

    if mode == "barrier" {
        // Barrier covers the full workspace (sound superset of any ground truth).
        return item.clone();
    }

    let affected: BTreeSet<String> = item
        .get("affected")
        .and_then(Value::as_array)
        .map(|arr| {
            arr.iter()
                .filter_map(Value::as_str)
                .map(ToOwned::to_owned)
                .collect()
        })
        .unwrap_or_default();
    assert_superset(mutation, engine, gt, &affected);
    item.clone()
}

struct MutationCase<'a> {
    name: &'a str,
    must_be_in_gt: &'a [&'a str],
    must_not_be_in_gt: &'a [&'a str],
    expect_tgr1_fast_path: bool,
    check_json_snapshot: bool,
    expect_mq_barrier_class: Option<&'a str>,
    apply: Box<dyn Fn(&TestWorkspace) + 'a>,
}

#[cfg(unix)]
#[test]
fn real_bazel_kitchen_sink_differential_oracle() {
    if !require_or_skip_bazel() {
        return;
    }

    let t_total = Instant::now();
    let ws = TestWorkspace::new();
    // Separate directory outside the Git workspace for baseline snapshots & TGR1 index
    // so `git checkout` / `git clean` never touches them and `mq-impact` without `--skr1`
    // truly exercises live Bazel fallback.
    let artifacts = TempDir::new().expect("artifacts tempdir");

    populate_kitchen_sink_workspace(&ws);
    // Declared AFTER `ws` so `bazel shutdown` runs before `TestWorkspace`'s `TempDir` drops.
    let _bazel_guard = BazelShutdownGuard::new(ws.path());

    let c0 = ws.commit_all("c0: kitchen-sink baseline");
    let ws_str = ws.path().to_str().unwrap().to_string();
    let output_base = real_bazel_oracle::bazel_output_base(ws.path());

    // Baseline artifacts computed ONCE at c0.
    let suites = ["//suite:verify_suite"];
    let oracle_c0 = real_bazel_oracle::snapshot(ws.path(), &output_base, &suites);
    assert!(
        oracle_c0.action_fingerprints.contains_key("//star:ks_int_list")
            && oracle_c0.action_fingerprints.contains_key("//star:ks_str_list_dict")
            && oracle_c0.action_fingerprints.contains_key("//star:ks_unary")
            && oracle_c0.action_fingerprints.contains_key("//star:ks_list_dict")
            && oracle_c0.action_fingerprints.contains_key("//star:ks_keyed")
            && oracle_c0.action_fingerprints.contains_key("//sel:select_cmd_gen")
            && oracle_c0.action_fingerprints.contains_key("//app:chain_test")
            && oracle_c0.action_fingerprints.contains_key("//p:from_star_link")
            && oracle_c0.action_fingerprints.contains_key("//p:uses_dir_symlink")
            && oracle_c0.action_fingerprints.contains_key("//q:uses_chain_symlink")
            && oracle_c0.action_fingerprints.contains_key("//extuser:uses_ext_cfg")
            && oracle_c0.action_fingerprints.contains_key("//suite:barrier_target")
            && oracle_c0.action_fingerprints.contains_key("//suite:orphan_manual_test")
            && oracle_c0.action_fingerprints.contains_key("//unrelated:untouched"),
        "baseline oracle missing expected kitchen-sink targets: {:?}",
        oracle_c0.action_fingerprints.keys().collect::<Vec<_>>()
    );
    assert!(
        oracle_c0.manual_targets.contains("//suite:manual_suite_member")
            && oracle_c0.manual_targets.contains("//suite:orphan_manual_test"),
        "baseline oracle did not detect manual targets: {:?}",
        oracle_c0.manual_targets
    );
    assert!(
        oracle_c0
            .suite_members
            .get("//suite:verify_suite")
            .is_some_and(|m| m.contains("//suite:manual_suite_member")
                && !m.contains("//suite:orphan_manual_test")),
        "baseline oracle suite membership unexpected: {:?}",
        oracle_c0.suite_members
    );

    let snap_bin_c0 = artifacts.path().join("c0.bdlt");
    let snap_json_c0 = artifacts.path().join("c0.json");
    let tgr1_c0 = artifacts.path().join("c0.tgr1");

    run_delta_ok(
        &ws,
        &[
            "generate-hashes",
            snap_bin_c0.to_str().unwrap(),
            "-w",
            &ws_str,
            "--format",
            "binary",
        ],
        "c0 generate-hashes binary",
    );
    run_delta_ok(
        &ws,
        &[
            "generate-hashes",
            snap_json_c0.to_str().unwrap(),
            "-w",
            &ws_str,
            "--format",
            "json",
        ],
        "c0 generate-hashes json",
    );
    run_delta_ok(
        &ws,
        &[
            "index-skr1",
            "-w",
            &ws_str,
            "-o",
            tgr1_c0.to_str().unwrap(),
            "--format",
            "tgr1",
        ],
        "c0 index-skr1 tgr1",
    );

    // Scoped mutations run first (keeping Bazel's Skyframe analysis cache hot);
    // global-invalidation mutations (`MODULE.bazel` include & `.bazelrc` try-import) run last.
    // Every combined mutation touches strictly disjoint packages/targets so there is zero masking.
    let scoped_mutations: Vec<MutationCase<'_>> = vec![
        MutationCase {
            name: "edit_exotic_attrs_and_scalar_select",
            must_be_in_gt: &[
                "//star:ks_int_list",
                "//star:ks_str_list_dict",
                "//star:ks_keyed",
                "//star:ks_consumer",
                "//sel:select_cmd_gen",
            ],
            must_not_be_in_gt: &["//star:ks_unary", "//star:ks_list_dict", "//unrelated:untouched"],
            expect_tgr1_fast_path: false,
            check_json_snapshot: true,
            expect_mq_barrier_class: None,
            apply: Box::new(|ws| {
                let p = ws.path().join("star/BUILD.bazel");
                let s = fs::read_to_string(&p)
                    .unwrap()
                    .replace("nums = [1, 2, 3]", "nums = [1, 2, 4]")
                    .replace(r#"{"k": ["a", "b"]}"#, r#"{"k": ["a", "c"]}"#)
                    .replace(r#"{"keyed.txt": "val1"}"#, r#"{"keyed.txt": "val2"}"#);
                fs::write(&p, s).unwrap();
                let sp = ws.path().join("sel/BUILD.bazel");
                let ss = fs::read_to_string(&sp).unwrap();
                fs::write(&sp, ss.replace("echo def_v1", "echo def_v2")).unwrap();
            }),
        },
        MutationCase {
            name: "edit_exotic_label_dict_files",
            must_be_in_gt: &[
                "//star:ks_unary",
                "//star:ks_list_dict",
                "//star:ks_keyed",
                "//star:ks_consumer",
            ],
            must_not_be_in_gt: &[
                "//star:ks_int_list",
                "//star:ks_str_list_dict",
                "//unrelated:untouched",
            ],
            expect_tgr1_fast_path: true,
            check_json_snapshot: false,
            expect_mq_barrier_class: None,
            apply: Box::new(|ws| {
                ws.write("star/unary.txt", "unary_v2\n");
                ws.write("star/list_a.txt", "list_a_v2\n");
                ws.write("star/keyed.txt", "keyed_v2\n");
            }),
        },
        MutationCase {
            name: "add_globbed_file_and_edit_bzl_impl_only",
            must_be_in_gt: &[
                "//app:bundle",
                "//app:chain_test",
                "//star:ks_int_list",
                "//star:ks_str_list_dict",
                "//star:ks_unary",
                "//star:ks_list_dict",
                "//star:ks_keyed",
                "//star:ks_consumer",
            ],
            must_not_be_in_gt: &["//unrelated:untouched"],
            expect_tgr1_fast_path: true,
            check_json_snapshot: true,
            expect_mq_barrier_class: None,
            apply: Box::new(|ws| {
                ws.write("core/b.txt", "b_added_v1\n");
                let p = ws.path().join("star/rules.bzl");
                let s = fs::read_to_string(&p).unwrap();
                fs::write(&p, s.replace("impl_v1", "impl_v2")).unwrap();
            }),
        },
        MutationCase {
            name: "edit_symlinked_non_bzl_starlark",
            must_be_in_gt: &["//p:from_star_link"],
            must_not_be_in_gt: &["//unrelated:untouched"],
            expect_tgr1_fast_path: false,
            check_json_snapshot: true,
            expect_mq_barrier_class: None,
            apply: Box::new(|ws| {
                let p = ws.path().join("shared/rules.star");
                let s = fs::read_to_string(&p).unwrap();
                fs::write(&p, s.replace("star_v1", "star_v2")).unwrap();
            }),
        },
        MutationCase {
            name: "edit_dir_and_two_hop_symlinks",
            must_be_in_gt: &["//p:uses_dir_symlink", "//q:uses_chain_symlink"],
            must_not_be_in_gt: &["//p:from_star_link", "//unrelated:untouched"],
            expect_tgr1_fast_path: false,
            check_json_snapshot: false,
            expect_mq_barrier_class: None,
            apply: Box::new(|ws| {
                ws.write("shared/input.txt", "shared_input_v2\n");
                ws.symlink("../data/val2.txt", "mid/cur");
            }),
        },
    ];

    let global_mutations: Vec<MutationCase<'_>> = vec![
        MutationCase {
            name: "edit_included_module_bazel",
            must_be_in_gt: &["//extuser:uses_ext_cfg"],
            must_not_be_in_gt: &[],
            expect_tgr1_fast_path: true,
            check_json_snapshot: true,
            expect_mq_barrier_class: Some("structural"),
            apply: Box::new(|ws| {
                let p = ws.path().join("config/deps.MODULE.bazel");
                let s = fs::read_to_string(&p).unwrap();
                fs::write(&p, s.replace(r#"value = "v1""#, r#"value = "v2""#)).unwrap();
            }),
        },
        MutationCase {
            name: "add_bazelrc_try_import_with_comment",
            must_be_in_gt: &["//star:ks_keyed", "//unrelated:untouched", "//app:chain_test"],
            must_not_be_in_gt: &[],
            expect_tgr1_fast_path: true,
            check_json_snapshot: false,
            expect_mq_barrier_class: Some("structural"),
            apply: Box::new(|ws| {
                ws.write("tools/opt.rc", "build --action_env=OPT_RC_FLAG=enabled\n");
            }),
        },
    ];

    let snap_bin_head = artifacts.path().join("head.bdlt");
    let snap_json_head = artifacts.path().join("head.json");
    let mut mq_batch_changes: Vec<Value> = Vec::new();
    let mut mq_batch_expectations: Vec<(&'static str, BTreeSet<String>, Option<&'static str>)> =
        Vec::new();
    let t_baseline = t_total.elapsed();
    let mut dur_oracle = std::time::Duration::ZERO;
    let mut dur_skr1 = std::time::Duration::ZERO;
    let mut dur_diff = std::time::Duration::ZERO;
    let mut dur_cquery = std::time::Duration::ZERO;
    let mut dur_bin = std::time::Duration::ZERO;
    let mut dur_json = std::time::Duration::ZERO;

    let mut run_mutation_group = |cases: &[MutationCase<'static>]| {
        for case in cases {
            ws.git(&["checkout", "-f", &c0]);
            ws.git(&["clean", "-fd"]);

            (case.apply)(&ws);
            let head_sha = ws.commit_all(case.name);

            // 0. Independent Bazel ground-truth oracle (single `aquery` reusing c0 static metadata).
            let t0 = Instant::now();
            let oracle_head =
                real_bazel_oracle::snapshot_reusing_meta(ws.path(), &output_base, &oracle_c0);
            dur_oracle += t0.elapsed();
            let gt = real_bazel_oracle::diff(&oracle_c0, &oracle_head);
            for &req in case.must_be_in_gt {
                assert!(
                    gt.non_manual_changed.contains(req),
                    "oracle sanity check failed for `{}`: expected `{req}` in ground truth {:?}!",
                    case.name,
                    gt.non_manual_changed
                );
            }
            for &forbidden in case.must_not_be_in_gt {
                assert!(
                    !gt.non_manual_changed.contains(forbidden),
                    "oracle precision check failed for `{}`: unexpected `{forbidden}` in ground truth {:?}!",
                    case.name,
                    gt.non_manual_changed
                );
            }

            // Record candidate change for authentic single-query `git-mq` batch verification at c0.
            mq_batch_changes.push(build_mq_change_from_git(&ws, &c0, &head_sha, case.name));
            mq_batch_expectations.push((
                case.name,
                gt.non_manual_changed.clone(),
                case.expect_mq_barrier_class,
            ));

            // Engine 1: `diff --skr1` (TGR1 zero-Bazel fast path).
            let t0 = Instant::now();
            let diff_skr1_out = run_delta_ok(
                &ws,
                &[
                    "diff",
                    "-w",
                    &ws_str,
                    "--base",
                    &c0,
                    "--head",
                    &head_sha,
                    "--skr1",
                    tgr1_c0.to_str().unwrap(),
                    "--json",
                ],
                &format!("{} [diff --skr1]", case.name),
            );
            dur_skr1 += t0.elapsed();
            let (tgr1_targets, tgr1_json) =
                parse_diff_json_targets(&diff_skr1_out, &format!("{} [diff --skr1]", case.name));
            assert_superset(
                case.name,
                "diff --skr1 (TGR1)",
                &gt.non_manual_changed,
                &tgr1_targets,
            );
            if case.expect_tgr1_fast_path {
                assert_eq!(
                    tgr1_json.get("skr1_fast_path").and_then(Value::as_bool),
                    Some(true),
                    "{}: expected TGR1 zero-Bazel fast path to resolve, got {tgr1_json}",
                    case.name
                );
            }

            // Engine 2 + Engine 4 (binary snapshot): live `diff --write-head-snapshot` emits BOTH
            // the live `query` diff AND the HEAD BDLT binary snapshot from ONE `bazel query`, which
            // we then diff against `snap_bin_c0` via `get-impacted-targets`.
            let t0 = Instant::now();
            let diff_live_out = run_delta_ok(
                &ws,
                &[
                    "diff",
                    "-w",
                    &ws_str,
                    "--base",
                    &c0,
                    "--head",
                    &head_sha,
                    "--write-head-snapshot",
                    snap_bin_head.to_str().unwrap(),
                    "--json",
                ],
                &format!("{} [diff live + head binary snapshot]", case.name),
            );
            dur_diff += t0.elapsed();
            let (live_targets, _) =
                parse_diff_json_targets(&diff_live_out, &format!("{} [diff live]", case.name));
            assert_superset(
                case.name,
                "diff (live query)",
                &gt.non_manual_changed,
                &live_targets,
            );

            let t0 = Instant::now();
            let impacted_bin_out = run_delta_ok(
                &ws,
                &[
                    "get-impacted-targets",
                    "-s",
                    snap_bin_c0.to_str().unwrap(),
                    "-f",
                    snap_bin_head.to_str().unwrap(),
                ],
                &format!("{} [get-impacted-targets binary]", case.name),
            );
            dur_bin += t0.elapsed();
            let bin_targets = parse_lines_set(&impacted_bin_out);
            assert_superset(
                case.name,
                "generate-hashes + get-impacted-targets (binary)",
                &gt.non_manual_changed,
                &bin_targets,
            );

            // Engine 3: live `diff --cquery`.
            let t0 = Instant::now();
            let diff_cquery_out = run_delta_ok(
                &ws,
                &[
                    "diff",
                    "-w",
                    &ws_str,
                    "--base",
                    &c0,
                    "--head",
                    &head_sha,
                    "--cquery",
                    "--json",
                ],
                &format!("{} [diff --cquery]", case.name),
            );
            dur_cquery += t0.elapsed();
            let (cquery_targets, _) =
                parse_diff_json_targets(&diff_cquery_out, &format!("{} [diff --cquery]", case.name));
            assert_superset(
                case.name,
                "diff --cquery",
                &gt.non_manual_changed,
                &cquery_targets,
            );

            // Engine 5: `generate-hashes --format json` + `get-impacted-targets` across all
            // representative change families (binary snapshot already runs on every single case).
            if case.check_json_snapshot {
                let t0 = Instant::now();
                run_delta_ok(
                    &ws,
                    &[
                        "generate-hashes",
                        snap_json_head.to_str().unwrap(),
                        "-w",
                        &ws_str,
                        "--format",
                        "json",
                    ],
                    &format!("{} [generate-hashes json]", case.name),
                );
                let impacted_json_out = run_delta_ok(
                    &ws,
                    &[
                        "get-impacted-targets",
                        "-s",
                        snap_json_c0.to_str().unwrap(),
                        "-f",
                        snap_json_head.to_str().unwrap(),
                    ],
                    &format!("{} [get-impacted-targets json]", case.name),
                );
                dur_json += t0.elapsed();
                let json_targets = parse_lines_set(&impacted_json_out);
                assert_superset(
                    case.name,
                    "generate-hashes + get-impacted-targets (json)",
                    &gt.non_manual_changed,
                    &json_targets,
                );
            }
        }
    };

    run_mutation_group(&scoped_mutations);

    // -------------------------------------------------------------------------
    // Dedicated check: `test_suite` containing a `manual` test vs orphan `manual` test
    // (runs while Skyframe analysis cache is still hot, before global-invalidation mutations).
    // -------------------------------------------------------------------------
    {
        let name = "edit_test_suite_manual_member";
        ws.git(&["checkout", "-f", &c0]);
        ws.git(&["clean", "-fd"]);
        ws.write("suite/suite_in.txt", "suite_in_v2\n");
        let head_sha = ws.commit_all(name);

        let oracle_head =
            real_bazel_oracle::snapshot_reusing_meta(ws.path(), &output_base, &oracle_c0);
        let gt = real_bazel_oracle::diff(&oracle_c0, &oracle_head);
        let gt_suite = gt.suite_changed("//suite:verify_suite", &oracle_head);
        assert!(gt.non_manual_changed.contains("//suite:suite_lib"));
        assert!(gt.all_changed.contains("//suite:manual_suite_member"));
        assert!(gt.all_changed.contains("//suite:orphan_manual_test"));
        assert_eq!(
            gt_suite,
            BTreeSet::from(["//suite:manual_suite_member".to_string()])
        );

        // `diff --include-suite //suite:verify_suite` (both TGR1 and live) MUST include
        // `//suite:manual_suite_member` and exclude `//suite:orphan_manual_test`.
        for (label, extra_args) in [
            (
                "diff --skr1 --include-suite",
                vec!["--skr1", tgr1_c0.to_str().unwrap()],
            ),
            (
                "diff live --include-suite",
                vec!["--write-head-snapshot", snap_bin_head.to_str().unwrap()],
            ),
        ] {
            let mut args = vec![
                "diff",
                "-w",
                &ws_str,
                "--base",
                &c0,
                "--head",
                &head_sha,
                "--include-suite",
                "//suite:verify_suite",
                "--json",
            ];
            args.extend(extra_args);
            let out = run_delta_ok(&ws, &args, label);
            let (targets, _) = parse_diff_json_targets(&out, label);
            assert_superset(name, label, &gt.non_manual_changed, &targets);
            assert_superset(name, label, &gt_suite, &targets);
            assert!(
                !targets.contains("//suite:orphan_manual_test"),
                "{label}: orphan manual test should remain excluded, got {targets:?}"
            );
        }

        // `get-impacted-targets` default MUST exclude manual tests; `--include-manual` MUST include both.
        let default_bin = parse_lines_set(&run_delta_ok(
            &ws,
            &[
                "get-impacted-targets",
                "-s",
                snap_bin_c0.to_str().unwrap(),
                "-f",
                snap_bin_head.to_str().unwrap(),
            ],
            "suite get-impacted-targets default",
        ));
        assert_superset(name, "snapshot default", &gt.non_manual_changed, &default_bin);
        assert!(!default_bin.contains("//suite:manual_suite_member"));
        assert!(!default_bin.contains("//suite:orphan_manual_test"));

        let manual_bin = parse_lines_set(&run_delta_ok(
            &ws,
            &[
                "get-impacted-targets",
                "-s",
                snap_bin_c0.to_str().unwrap(),
                "-f",
                snap_bin_head.to_str().unwrap(),
                "--include-manual",
            ],
            "suite get-impacted-targets --include-manual",
        ));
        assert_superset(name, "snapshot --include-manual", &gt.all_changed, &manual_bin);

        // `mq-impact --universe //suite:verify_suite` (TGR1 and live) MUST include the suite's
        // manual member in `verify` and exclude the orphan manual test from `verify`.
        let mq_req = build_mq_request_from_git(&ws, &c0, &head_sha, name);
        for (label, extra_args) in [
            (
                "mq-impact TGR1 --universe suite",
                vec!["--skr1", tgr1_c0.to_str().unwrap()],
            ),
            ("mq-impact live --universe suite", vec![]),
        ] {
            let mut args = vec![
                "mq-impact",
                "-w",
                &ws_str,
                "--universe",
                "//suite:verify_suite",
            ];
            args.extend(extra_args);
            let out = run_delta_stdin_ok(&ws, &args, &mq_req, label);
            let item = assert_mq_sound(name, label, &gt_suite, &out, name, None);
            if item.get("mode").and_then(Value::as_str) == Some("scoped") {
                let verify: BTreeSet<String> = item["verify"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .filter_map(Value::as_str)
                    .map(ToOwned::to_owned)
                    .collect();
                assert!(
                    verify.contains("//suite:manual_suite_member"),
                    "{label}: suite manual member missing from verify: {verify:?}"
                );
                assert!(
                    !verify.contains("//suite:orphan_manual_test"),
                    "{label}: orphan manual test leaked into suite verify: {verify:?}"
                );
            }
        }
    }

    // -------------------------------------------------------------------------
    // Dedicated check: stale-drift widening (`baseline_sha = c0`, `base = c_drift`, `head = c_head`).
    // -------------------------------------------------------------------------
    {
        let name = "stale_drift_two_commit_chain";
        ws.git(&["checkout", "-f", &c0]);
        ws.git(&["clean", "-fd"]);
        ws.write("unrelated/stay.txt", "drifted_v1\n");
        let c_drift = ws.commit_all("drift commit");
        let oracle_drift =
            real_bazel_oracle::snapshot_reusing_meta(ws.path(), &output_base, &oracle_c0);

        ws.write("star/keyed.txt", "keyed_after_drift\n");
        let c_head = ws.commit_all("head commit after drift");
        let oracle_head =
            real_bazel_oracle::snapshot_reusing_meta(ws.path(), &output_base, &oracle_c0);
        let gt = real_bazel_oracle::diff(&oracle_drift, &oracle_head);
        assert!(gt.non_manual_changed.contains("//star:ks_keyed"));
        assert!(gt.non_manual_changed.contains("//star:ks_consumer"));

        let diff_skr1_out = run_delta_ok(
            &ws,
            &[
                "diff",
                "-w",
                &ws_str,
                "--base",
                &c_drift,
                "--head",
                &c_head,
                "--skr1",
                tgr1_c0.to_str().unwrap(),
                "--json",
            ],
            "stale drift [diff --skr1]",
        );
        let (tgr1_targets, _) = parse_diff_json_targets(&diff_skr1_out, "stale drift [diff --skr1]");
        assert_superset(
            name,
            "diff --skr1 (stale drift)",
            &gt.non_manual_changed,
            &tgr1_targets,
        );

        let mq_req = build_mq_request_from_git(&ws, &c_drift, &c_head, name);
        // AX-GIT-07: `mq-impact` evaluates at `base_sha` (`c_drift`), so checkout `c_drift`.
        ws.git(&["checkout", "-f", &c_drift]);
        ws.git(&["clean", "-fd"]);
        let mq_out = run_delta_stdin_ok(
            &ws,
            &[
                "mq-impact",
                "-w",
                &ws_str,
                "--skr1",
                tgr1_c0.to_str().unwrap(),
            ],
            &mq_req,
            "stale drift [mq-impact TGR1]",
        );
        assert_mq_sound(
            name,
            "mq-impact (TGR1 stale drift)",
            &gt.non_manual_changed,
            &mq_out,
            name,
            None,
        );
    }

    // Run global-invalidation mutations (`MODULE.bazel` include & `.bazelrc` try-import) last
    // so Skyframe analysis invalidation does not slow down earlier scoped checks.
    run_mutation_group(&global_mutations);

    // Engine 6 & 7: `mq-impact` (TGR1 fast path AND live Bazel fallback) evaluated as an
    // authentic merge-queue batch at `base_sha = c0` across all candidate mutations +
    // isolated `mq-barrier` tag check in ONE single query.
    {
        ws.git(&["checkout", "-f", &c0]);
        ws.git(&["clean", "-fd"]);
        mq_batch_changes.push(serde_json::json!({
            "id": "edit_mq_barrier_target_input",
            "paths": ["suite/barrier_in.txt"],
            "file_changes": [{ "status": "M", "path": "suite/barrier_in.txt" }],
        }));
        mq_batch_expectations.push((
            "edit_mq_barrier_target_input",
            BTreeSet::from(["//suite:barrier_target".to_string()]),
            Some("mq_barrier_tag"),
        ));
        let mq_req = build_mq_batch_request(&c0, &mq_batch_changes);

        let mq_tgr1_out = run_delta_stdin_ok(
            &ws,
            &[
                "mq-impact",
                "-w",
                &ws_str,
                "--skr1",
                tgr1_c0.to_str().unwrap(),
            ],
            &mq_req,
            "batch [mq-impact TGR1]",
        );
        let mq_live_out = run_delta_stdin_ok(
            &ws,
            &["mq-impact", "-w", &ws_str],
            &mq_req,
            "batch [mq-impact live]",
        );
        for (name, gt_set, expected_barrier) in &mq_batch_expectations {
            assert_mq_sound(
                name,
                "mq-impact (TGR1)",
                gt_set,
                &mq_tgr1_out,
                name,
                *expected_barrier,
            );
            assert_mq_sound(
                name,
                "mq-impact (live)",
                gt_set,
                &mq_live_out,
                name,
                *expected_barrier,
            );
        }
    }

    eprintln!(
        "timing: baseline={:.2}s oracle={:.2}s skr1={:.2}s diff={:.2}s cquery={:.2}s bin={:.2}s json={:.2}s total={:.2}s",
        t_baseline.as_secs_f64(),
        dur_oracle.as_secs_f64(),
        dur_skr1.as_secs_f64(),
        dur_diff.as_secs_f64(),
        dur_cquery.as_secs_f64(),
        dur_bin.as_secs_f64(),
        dur_json.as_secs_f64(),
        t_total.elapsed().as_secs_f64(),
    );
}

#[test]
fn oracle_pattern_matcher_unit_check() {
    let all = BTreeSet::from(["//...".to_string()]);
    assert!(real_bazel_oracle::patterns_cover_target(&all, "//app:chain_test"));

    let pkg_tree = BTreeSet::from(["//core/...".to_string()]);
    assert!(real_bazel_oracle::patterns_cover_target(&pkg_tree, "//core:txts"));
    assert!(real_bazel_oracle::patterns_cover_target(&pkg_tree, "//core/sub:x"));
    assert!(!real_bazel_oracle::patterns_cover_target(&pkg_tree, "//core2:x"));

    let pkg_all = BTreeSet::from(["//star:all".to_string()]);
    assert!(real_bazel_oracle::patterns_cover_target(&pkg_all, "//star:ks"));
    assert!(!real_bazel_oracle::patterns_cover_target(&pkg_all, "//star/sub:ks"));

    let exact = BTreeSet::from(["//app:bundle".to_string()]);
    assert!(real_bazel_oracle::missing_from_engine(
        &BTreeSet::from(["//app:bundle".to_string(), "//app:chain_test".to_string()]),
        &exact,
    ) == vec!["//app:chain_test".to_string()]);
}
