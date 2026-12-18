//! Real end-to-end integration tests against the installed Bazel 8/9 binary,
//! plus large-scale synthetic graph & cycle-safety tests.

mod common;

use std::fs;
use std::path::Path;
use std::process::Command;

use tempfile::TempDir;

use bazel_delta::bazel::{BazelQueryOptions, QueryMode, discover_default_seeds, query_build_graph};
use bazel_delta::graph::BuildGraph;
use bazel_delta::hasher::{HashConfig, compute_graph_hashes};
use bazel_delta::proto::{Rule, Target, target_type};
use bazel_delta::snapshot::{DiffFilter, Snapshot, SnapshotFormat, diff_snapshots};

fn write_file(dir: &Path, rel: &str, contents: &str) {
    let p = dir.join(rel);
    if let Some(parent) = p.parent() {
        fs::create_dir_all(parent).unwrap();
    }
    fs::write(p, contents).unwrap();
}

/// Verifies cycle-safety (Tarjan SCC) and determinism on a graph with mutual dependencies.
#[test]
fn handles_cycles_deterministically() {
    let mut g = BuildGraph::with_capacity(4);
    for (name, dep) in [("//a:x", "//a:y"), ("//a:y", "//a:x")] {
        g.ingest_target(
            Target {
                r#type: Some(target_type::RULE),
                rule: Some(Rule {
                    name: Some(name.into()),
                    rule_class: Some("filegroup".into()),
                    rule_input: vec![dep.into()],
                    ..Default::default()
                }),
                ..Default::default()
            },
            None,
        );
    }
    g.build_reverse_edges();
    let h1 = compute_graph_hashes(&g, &HashConfig::default()).unwrap();
    let h2 = compute_graph_hashes(&g, &HashConfig::default()).unwrap();
    assert_eq!(h1.node_hashes, h2.node_hashes);
}

/// Real Bazel 8/9 Bzlmod end-to-end test:
/// 1. Creates a real Bzlmod workspace with `MODULE.bazel`, two packages (`//lib`, `//app`, `//unrelated`).
/// 2. Runs `bazel query --output=streamed_proto` via `bazel-delta`.
/// 3. Modifies a source file in `//lib` and verifies ONLY `//lib:*` and `//app:*` are impacted (NOT `//unrelated:*`).
/// 4. Modifies `MODULE.bazel` (default seed) and verifies ALL targets are invalidated.
#[test]
fn real_bazel_bzlmod_e2e_diff() {
    // Skip gracefully only if bazel is not on PATH.
    if Command::new("bazel").arg("--version").output().is_err() {
        eprintln!("skipping real_bazel_bzlmod_e2e_diff: bazel not found");
        return;
    }

    let tmp = TempDir::new().unwrap();
    let ws = tmp.path();
    let _bazel_guard = common::BazelShutdownGuard::new(ws);

    write_file(ws, "MODULE.bazel", "module(name = \"delta_e2e\", version = \"0.1.0\")\n");
    write_file(ws, "lib/data.txt", "v1\n");
    write_file(
        ws,
        "lib/BUILD.bazel",
        r#"
genrule(
    name = "lib_gen",
    srcs = ["data.txt"],
    outs = ["lib.out"],
    cmd = "cp $< $@",
    visibility = ["//visibility:public"],
)
"#,
    );
    write_file(
        ws,
        "app/BUILD.bazel",
        r#"
genrule(
    name = "app_gen",
    srcs = ["//lib:lib_gen"],
    outs = ["app.out"],
    cmd = "cp $< $@",
    tags = ["deployable"],
)
"#,
    );
    write_file(ws, "unrelated/other.txt", "unchanged\n");
    write_file(
        ws,
        "unrelated/BUILD.bazel",
        r#"
genrule(
    name = "unrelated_gen",
    srcs = ["other.txt"],
    outs = ["unrelated.out"],
    cmd = "cp $< $@",
)
"#,
    );

    let run_snapshot = |ws: &Path| -> Snapshot {
        let opts = BazelQueryOptions {
            bazel_bin: "bazel".to_string(),
            workspace_path: ws.to_path_buf(),
            query_expression: "//...:*".to_string(),
            ..Default::default()
        };
        let graph = query_build_graph(&opts).expect("bazel query failed");
        let seeds = discover_default_seeds(ws);
        let hashes = compute_graph_hashes(
            &graph,
            &HashConfig {
                seed_filepaths: seeds,
                workspace_root: Some(ws.to_path_buf()),
                bzlmod_digests: None,
                cache_path: None,
            },
        )
        .unwrap();
        Snapshot::from_graph(&graph, &hashes, true)
    };

    // Baseline snapshot
    let snap1 = run_snapshot(ws);
    let snap1_path = ws.join("s1.bdlt");
    snap1
        .write_to_path(&snap1_path, SnapshotFormat::Binary)
        .unwrap();
    let snap1_reloaded = Snapshot::read_from_path(&snap1_path).unwrap();
    assert_eq!(snap1.entries, snap1_reloaded.entries);

    // Modify `lib/data.txt` -> should impact `//lib:lib_gen` and `//app:app_gen`, NOT `//unrelated:unrelated_gen`.
    write_file(ws, "lib/data.txt", "v2\n");
    let snap2 = run_snapshot(ws);
    let diff = diff_snapshots(&snap1, &snap2, &DiffFilter::default());
    let impacted = diff.impacted();
    assert_eq!(impacted, vec!["//app:app_gen", "//lib:lib_gen"]);

    // Tag filter: only `deployable` -> should return only `//app:app_gen`.
    let tag_filter = DiffFilter {
        include_tags: vec!["deployable".to_string()],
        ..Default::default()
    };
    let tag_diff = diff_snapshots(&snap1, &snap2, &tag_filter);
    assert_eq!(tag_diff.impacted(), vec!["//app:app_gen"]);

    // Modify `MODULE.bazel` (seed file) -> should invalidate ALL 3 targets.
    write_file(ws, "MODULE.bazel", "module(name = \"delta_e2e\", version = \"0.2.0\")\n");
    let snap3 = run_snapshot(ws);
    let seed_diff = diff_snapshots(&snap2, &snap3, &DiffFilter::default());
    assert_eq!(
        seed_diff.impacted(),
        vec!["//app:app_gen", "//lib:lib_gen", "//unrelated:unrelated_gen"]
    );

    // Clean up bazel server for temp workspace so temp dir can be removed cleanly.
    let _ = Command::new("bazel").current_dir(ws).arg("shutdown").output();
}

/// Real Bazel 9 `cquery` platform & `select()` resolution E2E test:
/// Verifies that modifying an inactive platform's `select()` branch does NOT
/// invalidate the target, while modifying the active platform's branch DOES.
#[test]
fn real_bazel_cquery_select_platform_resolution() {
    if Command::new("bazel").arg("--version").output().is_err() {
        eprintln!("skipping real_bazel_cquery_select_platform_resolution: bazel not found");
        return;
    }

    let tmp = TempDir::new().unwrap();
    let ws = tmp.path();
    let _bazel_guard = common::BazelShutdownGuard::new(ws);

    write_file(ws, "MODULE.bazel", "module(name = \"cquery_e2e\", version = \"0.1.0\")\n");
    write_file(ws, "pkg/linux.txt", "linux_v1\n");
    write_file(ws, "pkg/win.txt", "win_v1\n");
    write_file(
        ws,
        "pkg/BUILD.bazel",
        r#"
constraint_setting(name = "os_mode")
constraint_value(name = "linux_mode", constraint_setting = ":os_mode")
constraint_value(name = "win_mode", constraint_setting = ":os_mode")

platform(name = "plat_linux", constraint_values = [":linux_mode"])
platform(name = "plat_win", constraint_values = [":win_mode"])

config_setting(name = "is_linux", constraint_values = [":linux_mode"])
config_setting(name = "is_win", constraint_values = [":win_mode"])

genrule(
    name = "multi_plat",
    srcs = select({
        ":is_linux": ["linux.txt"],
        ":is_win": ["win.txt"],
    }),
    outs = ["out.txt"],
    cmd = "cp $< $@",
)
"#,
    );

    let run_cquery_snap = |ws: &Path, plat: &str| -> Snapshot {
        let opts = BazelQueryOptions {
            bazel_bin: "bazel".to_string(),
            workspace_path: ws.to_path_buf(),
            query_expression: "//pkg:multi_plat".to_string(),
            mode: QueryMode::Cquery,
            platforms: Some(plat.to_string()),
            ..Default::default()
        };
        let graph = query_build_graph(&opts).expect("bazel cquery failed");
        let hashes = compute_graph_hashes(
            &graph,
            &HashConfig {
                seed_filepaths: Vec::new(),
                workspace_root: Some(ws.to_path_buf()),
                bzlmod_digests: None,
                cache_path: None,
            },
        )
        .unwrap();
        Snapshot::from_graph(&graph, &hashes, true)
    };

    let linux_s1 = run_cquery_snap(ws, "//pkg:plat_linux");

    // 1. Modify inactive `win.txt` -> `//pkg:multi_plat` MUST NOT change for `plat_linux`!
    write_file(ws, "pkg/win.txt", "win_v2\n");
    let linux_s2 = run_cquery_snap(ws, "//pkg:plat_linux");
    let diff_inactive = diff_snapshots(&linux_s1, &linux_s2, &DiffFilter::default());
    assert!(
        diff_inactive.impacted().is_empty(),
        "inactive platform branch should not invalidate target, got {:?}\ns1={:?}\ns2={:?}",
        diff_inactive.impacted(),
        linux_s1.entries,
        linux_s2.entries
    );

    // 2. Modify active `linux.txt` -> `//pkg:multi_plat` MUST change for `plat_linux`!
    write_file(ws, "pkg/linux.txt", "linux_v2\n");
    let linux_s3 = run_cquery_snap(ws, "//pkg:plat_linux");
    let diff_active = diff_snapshots(&linux_s2, &linux_s3, &DiffFilter::default());
    assert_eq!(diff_active.impacted(), vec!["//pkg:multi_plat"]);

    // 3. Different platform (`plat_win`) has a distinct configuration hash!
    let win_s1 = run_cquery_snap(ws, "//pkg:plat_win");
    let diff_plat = diff_snapshots(&linux_s3, &win_s1, &DiffFilter::default());
    assert_eq!(diff_plat.impacted(), vec!["//pkg:multi_plat"]);

    let _ = Command::new("bazel").current_dir(ws).arg("shutdown").output();
}

/// Verifies granular per-repo external dependency eviction via `MODULE.bazel.lock`:
/// Bumping `crates__serde-1.0.219` in the lockfile MUST invalidate `//svc_a:uses_serde`
/// while leaving `//svc_b:uses_tokio` completely untouched.
#[test]
fn granular_bzlmod_lockfile_eviction() {
    use bazel_delta::bzlmod::BzlmodDigests;

    let mut g = BuildGraph::with_capacity(8);
    g.ingest_target(
        Target {
            r#type: Some(target_type::RULE),
            rule: Some(Rule {
                name: Some("//svc_a:uses_serde".into()),
                rule_class: Some("rust_library".into()),
                rule_input: vec!["@@rules_rust++crate+crates__serde-1.0.219//:serde".into()],
                ..Default::default()
            }),
            ..Default::default()
        },
        None,
    );
    g.ingest_target(
        Target {
            r#type: Some(target_type::RULE),
            rule: Some(Rule {
                name: Some("//svc_b:uses_tokio".into()),
                rule_class: Some("rust_library".into()),
                rule_input: vec!["@@rules_rust++crate+crates__tokio-1.40.0//:tokio".into()],
                ..Default::default()
            }),
            ..Default::default()
        },
        None,
    );
    g.build_reverse_edges();

    let lock_v1 = r#"{
        "lockFileVersion": 16,
        "moduleExtensions": {
            "@@rules_rust+//crate_universe:extension.bzl%crate": {
                "general": {
                    "generatedRepoSpecs": {
                        "crates__serde-1.0.219": { "attributes": { "sha256": "aaa111" } },
                        "crates__tokio-1.40.0": { "attributes": { "sha256": "bbb222" } }
                    }
                }
            }
        }
    }"#;
    let lock_v2 = lock_v1.replace("aaa111", "ccc333");

    let h1 = compute_graph_hashes(
        &g,
        &HashConfig {
            bzlmod_digests: Some(BzlmodDigests::from_lockfile_bytes(lock_v1.as_bytes())),
            ..Default::default()
        },
    )
    .unwrap();
    let h2 = compute_graph_hashes(
        &g,
        &HashConfig {
            bzlmod_digests: Some(BzlmodDigests::from_lockfile_bytes(lock_v2.as_bytes())),
            ..Default::default()
        },
    )
    .unwrap();

    let s1 = Snapshot::from_graph(&g, &h1, true);
    let s2 = Snapshot::from_graph(&g, &h2, true);
    let diff = diff_snapshots(&s1, &s2, &DiffFilter::default());
    assert_eq!(diff.impacted(), vec!["//svc_a:uses_serde"]);
}

/// TDD 1: Changing `generator_location` line numbers must NOT invalidate a rule target.
#[test]
fn ignores_generator_location_noise() {
    use bazel_delta::proto::Attribute;

    let make_graph = |loc: &str| {
        let mut g = BuildGraph::with_capacity(2);
        g.ingest_target(
            Target {
                r#type: Some(target_type::RULE),
                rule: Some(Rule {
                    name: Some("//pkg:macro_target".into()),
                    rule_class: Some("rust_library".into()),
                    attribute: vec![Attribute {
                        name: Some("generator_location".into()),
                        string_value: Some(loc.into()),
                        ..Default::default()
                    }],
                    ..Default::default()
                }),
                ..Default::default()
            },
            None,
        );
        g.build_reverse_edges();
        g
    };

    let g1 = make_graph("pkg/BUILD.bazel:10:5");
    let g2 = make_graph("pkg/BUILD.bazel:42:5");
    let h1 = compute_graph_hashes(&g1, &HashConfig::default()).unwrap();
    let h2 = compute_graph_hashes(&g2, &HashConfig::default()).unwrap();
    assert_eq!(h1.node_hashes, h2.node_hashes);
}

/// TDD 2: Directory `SourceFile` targets must be hashed recursively so edits inside them invalidate.
#[test]
fn hashes_directory_source_files_recursively() {
    use bazel_delta::hasher::hash_file;

    let tmp = TempDir::new().unwrap();
    let data_dir = tmp.path().join("testdata");
    write_file(&data_dir, "a.txt", "v1");
    write_file(&data_dir, "sub/b.txt", "v1");

    let h1 = hash_file(&data_dir).expect("hashing directory should succeed");
    write_file(&data_dir, "sub/b.txt", "v2");
    let h2 = hash_file(&data_dir).expect("hashing directory should succeed");
    assert_ne!(h1, h2);
}

/// TDD 3: Toggling the user-executable bit (`chmod +x`) must change the file hash.
#[cfg(unix)]
#[test]
fn hashes_executable_permission_bit() {
    use std::os::unix::fs::PermissionsExt;
    use bazel_delta::hasher::hash_file;

    let tmp = TempDir::new().unwrap();
    let script = tmp.path().join("run.sh");
    fs::write(&script, "#!/bin/sh\necho hi\n").unwrap();
    fs::set_permissions(&script, fs::Permissions::from_mode(0o644)).unwrap();
    let h1 = hash_file(&script).unwrap();

    fs::set_permissions(&script, fs::Permissions::from_mode(0o755)).unwrap();
    let h2 = hash_file(&script).unwrap();
    assert_ne!(h1, h2);
}

/// TDD 4: Changing a symlink's target path must change its hash (even for dangling symlinks).
#[cfg(unix)]
#[test]
fn hashes_symlink_targets() {
    use std::os::unix::fs::symlink;
    use bazel_delta::hasher::hash_file;

    let tmp = TempDir::new().unwrap();
    let link = tmp.path().join("ptr");
    symlink("target_a", &link).unwrap();
    let h1 = hash_file(&link).unwrap();

    fs::remove_file(&link).unwrap();
    symlink("target_b", &link).unwrap();
    let h2 = hash_file(&link).unwrap();
    assert_ne!(h1, h2);
}

/// Git-aware integration test: initializes a real git repo with a base commit and a PR commit
/// that modifies 1 source file + 1 external repo in `MODULE.bazel.lock`, and verifies
/// `git::changed_files` and `git::diff_bzlmod_lockfile` return exact deltas.
#[test]
fn git_aware_diff_detects_file_and_lockfile_changes() {
    use bazel_delta::git;

    let tmp = TempDir::new().unwrap();
    let ws = tmp.path();

    let run_git = |args: &[&str]| {
        let out = Command::new("git")
            .current_dir(ws)
            .args(["-c", "commit.gpgsign=false"])
            .args(args)
            .output()
            .expect("git failed");
        assert!(
            out.status.success(),
            "git {:?} failed: {}",
            args,
            String::from_utf8_lossy(&out.stderr)
        );
    };

    run_git(&["init"]);
    run_git(&["config", "user.email", "test@example.com"]);
    run_git(&["config", "user.name", "Test"]);

    let lock_v1 = r#"{
        "moduleExtensions": {
            "@@gazelle+//:extensions.bzl%go_deps": {
                "general": {
                    "generatedRepoSpecs": {
                        "com_github_stretchr_testify": { "attributes": { "sha256": "aaa" } },
                        "org_golang_x_sys": { "attributes": { "sha256": "bbb" } }
                    }
                }
            }
        }
    }"#;
    write_file(ws, "MODULE.bazel.lock", lock_v1);
    write_file(ws, "pkg/foo.go", "package pkg\n");
    run_git(&["add", "."]);
    run_git(&["commit", "-m", "base"]);

    // PR commit: edit pkg/foo.go and bump testify in MODULE.bazel.lock
    write_file(ws, "MODULE.bazel.lock", &lock_v1.replace("aaa", "ccc"));
    write_file(ws, "pkg/foo.go", "package pkg\n// changed\n");
    run_git(&["add", "."]);
    run_git(&["commit", "-m", "pr"]);

    let files = git::changed_files(ws, "HEAD~1", Some("HEAD")).unwrap();
    assert_eq!(files, vec!["MODULE.bazel.lock", "pkg/foo.go"]);

    let repos = git::diff_bzlmod_lockfile(ws, "HEAD~1", Some("HEAD")).unwrap();
    assert_eq!(repos, vec!["com_github_stretchr_testify"]);
}

/// End-to-end CLI test for merge-queue flags on `bazel-delta diff`:
/// - `--write-head-snapshot <path>` (zero-extra-query snapshot chaining across commits)
/// - `--target-pattern-file <path>` (sorted, deduplicated labels one per line)
/// - `--full-if <glob>` (repeatable glob triggering `//...` + `full_rebuild: true`)
#[test]
fn cli_diff_merge_queue_flags_e2e() {
    if Command::new("bazel").arg("--version").output().is_err() {
        eprintln!("skipping cli_diff_merge_queue_flags_e2e: bazel not found");
        return;
    }

    let bin = env!("CARGO_BIN_EXE_bazel-delta");
    let tmp = TempDir::new().unwrap();
    let ws = tmp.path().join("ws");
    let out_dir = tmp.path().join("out");
    fs::create_dir_all(&ws).unwrap();
    let _bazel_guard = common::BazelShutdownGuard::new(&ws);
    fs::create_dir_all(&out_dir).unwrap();

    let run_git = |args: &[&str]| {
        let out = Command::new("git")
            .current_dir(&ws)
            .args(["-c", "commit.gpgsign=false"])
            .args(args)
            .output()
            .expect("git failed");
        assert!(
            out.status.success(),
            "git {:?} failed: {}",
            args,
            String::from_utf8_lossy(&out.stderr)
        );
    };

    run_git(&["init"]);
    run_git(&["config", "user.email", "test@example.com"]);
    run_git(&["config", "user.name", "Test"]);

    write_file(
        &ws,
        "MODULE.bazel",
        "module(name = \"mq_e2e\", version = \"0.1.0\")\n",
    );
    write_file(&ws, "lib/data.txt", "v1\n");
    write_file(
        &ws,
        "lib/BUILD.bazel",
        r#"
genrule(
    name = "lib_gen",
    srcs = ["data.txt"],
    outs = ["lib.out"],
    cmd = "cp $< $@",
    visibility = ["//visibility:public"],
)
"#,
    );
    write_file(
        &ws,
        "app/BUILD.bazel",
        r#"
genrule(
    name = "app_gen",
    srcs = ["//lib:lib_gen"],
    outs = ["app.out"],
    cmd = "cp $< $@",
)
"#,
    );
    write_file(&ws, "unrelated/other.txt", "unchanged\n");
    write_file(
        &ws,
        "unrelated/BUILD.bazel",
        r#"
genrule(
    name = "unrelated_gen",
    srcs = ["other.txt"],
    outs = ["unrelated.out"],
    cmd = "cp $< $@",
)
"#,
    );
    write_file(&ws, "rbe/config.txt", "rbe v1\n");
    run_git(&["add", "."]);
    run_git(&["commit", "-m", "initial"]);

    // Commit 1: edit lib/data.txt -> should impact //app:app_gen and //lib:lib_gen only,
    // write head snapshot atomically, and write target-pattern-file.
    write_file(&ws, "lib/data.txt", "v2\n");
    run_git(&["add", "."]);
    run_git(&["commit", "-m", "edit lib"]);

    let snap1 = out_dir.join("snaps/c1.bdlt");
    let pat1 = out_dir.join("pats/c1.targets");
    let out1 = Command::new(bin)
        .args([
            "diff",
            "--workspacePath",
            ws.to_str().unwrap(),
            "--base",
            "HEAD~1",
            "--head",
            "HEAD",
            "--write-head-snapshot",
            snap1.to_str().unwrap(),
            "--target-pattern-file",
            pat1.to_str().unwrap(),
            "--full-if",
            "MODULE.bazel",
            "--full-if",
            "rbe/**",
            "--json",
        ])
        .output()
        .expect("bazel-delta diff failed");
    assert!(
        out1.status.success(),
        "diff 1 failed: {}",
        String::from_utf8_lossy(&out1.stderr)
    );
    let json1: serde_json::Value = serde_json::from_slice(&out1.stdout).unwrap();
    assert_eq!(json1["full_rebuild"], serde_json::json!(false));
    assert_eq!(
        json1["impacted_targets"],
        serde_json::json!(["//app:app_gen", "//lib:lib_gen"])
    );
    assert_eq!(
        fs::read_to_string(&pat1).unwrap(),
        "//app:app_gen\n//lib:lib_gen\n"
    );
    let loaded_snap1 = Snapshot::read_from_path(&snap1).unwrap();
    assert_eq!(loaded_snap1.entries.len(), 3);

    // Commit 2: chain from snap1 -> snap2 while editing unrelated/other.txt.
    write_file(&ws, "unrelated/other.txt", "v2\n");
    run_git(&["add", "unrelated/other.txt"]);
    run_git(&["commit", "-m", "edit unrelated"]);

    let snap2 = out_dir.join("snaps/c2.bdlt");
    let pat2 = out_dir.join("pats/c2.targets");
    let out2 = Command::new(bin)
        .args([
            "diff",
            "--workspacePath",
            ws.to_str().unwrap(),
            "--base",
            "HEAD~1",
            "--head",
            "HEAD",
            "--base-snapshot",
            snap1.to_str().unwrap(),
            "--write-head-snapshot",
            snap2.to_str().unwrap(),
            "--target-pattern-file",
            pat2.to_str().unwrap(),
            "--full-if",
            "MODULE.bazel",
            "--full-if",
            "rbe/**",
            "--json",
        ])
        .output()
        .expect("bazel-delta diff 2 failed");
    assert!(
        out2.status.success(),
        "diff 2 failed: {}",
        String::from_utf8_lossy(&out2.stderr)
    );
    let json2: serde_json::Value = serde_json::from_slice(&out2.stdout).unwrap();
    assert_eq!(json2["full_rebuild"], serde_json::json!(false));
    assert_eq!(
        json2["impacted_targets"],
        serde_json::json!(["//unrelated:unrelated_gen"])
    );
    assert_eq!(
        fs::read_to_string(&pat2).unwrap(),
        "//unrelated:unrelated_gen\n"
    );
    assert_eq!(Snapshot::read_from_path(&snap2).unwrap().entries.len(), 3);

    // Commit 3: edit rbe/config.txt -> matches `--full-if rbe/**`, emits `//...`,
    // sets `full_rebuild: true`, writes `//...` to target-pattern-file, and still writes snap3.
    write_file(&ws, "rbe/config.txt", "rbe v2\n");
    run_git(&["add", "."]);
    run_git(&["commit", "-m", "edit rbe"]);

    let snap3 = out_dir.join("snaps/c3.bdlt");
    let pat3 = out_dir.join("pats/c3.targets");
    let out3 = Command::new(bin)
        .args([
            "diff",
            "--workspacePath",
            ws.to_str().unwrap(),
            "--base",
            "HEAD~1",
            "--head",
            "HEAD",
            "--base-snapshot",
            snap2.to_str().unwrap(),
            "--write-head-snapshot",
            snap3.to_str().unwrap(),
            "--target-pattern-file",
            pat3.to_str().unwrap(),
            "--full-if",
            "MODULE.bazel",
            "--full-if",
            "rbe/**",
            "--json",
        ])
        .output()
        .expect("bazel-delta diff 3 failed");
    assert!(
        out3.status.success(),
        "diff 3 failed: {}",
        String::from_utf8_lossy(&out3.stderr)
    );
    let json3: serde_json::Value = serde_json::from_slice(&out3.stdout).unwrap();
    assert_eq!(json3["full_rebuild"], serde_json::json!(true));
    assert_eq!(json3["impacted_targets"], serde_json::json!(["//..."]));
    assert_eq!(fs::read_to_string(&pat3).unwrap(), "//...\n");
    assert_eq!(Snapshot::read_from_path(&snap3).unwrap().entries.len(), 3);
}

#[test]
fn e2e_diff_git_mq_env_chaining() {
    if Command::new("bazel").arg("--version").output().is_err() {
        eprintln!("skipping e2e_diff_git_mq_env_chaining: bazel not found on PATH");
        return;
    }

    let tmp = TempDir::new().unwrap();
    let ws = tmp.path().join("ws");
    let local_blob_dir = tmp.path().join("local-blob");
    fs::create_dir_all(&ws).unwrap();
    let _bazel_guard = common::BazelShutdownGuard::new(&ws);
    let bin = env!("CARGO_BIN_EXE_bazel-delta");

    let run_git = |args: &[&str]| -> String {
        let out = Command::new("git")
            .args(["-c", "commit.gpgsign=false"])
            .args(args)
            .current_dir(&ws)
            .output()
            .expect("git failed");
        assert!(
            out.status.success(),
            "git {:?} failed: {}",
            args,
            String::from_utf8_lossy(&out.stderr)
        );
        String::from_utf8_lossy(&out.stdout).trim().to_string()
    };

    run_git(&["init"]);
    run_git(&["config", "user.email", "test@example.com"]);
    run_git(&["config", "user.name", "Test"]);

    write_file(
        &ws,
        "MODULE.bazel",
        "module(name = \"git_mq_e2e\", version = \"0.1.0\")\n",
    );
    write_file(&ws, "lib/data.txt", "v1\n");
    write_file(
        &ws,
        "lib/BUILD.bazel",
        r#"
genrule(
    name = "lib_gen",
    srcs = ["data.txt"],
    outs = ["lib.out"],
    cmd = "cp $< $@",
    visibility = ["//visibility:public"],
)
"#,
    );
    write_file(
        &ws,
        "app/BUILD.bazel",
        r#"
genrule(
    name = "app_gen",
    srcs = ["//lib:lib_gen"],
    outs = ["app.out"],
    cmd = "cp $< $@",
)
"#,
    );
    write_file(&ws, "unrelated/other.txt", "v1\n");
    write_file(
        &ws,
        "unrelated/BUILD.bazel",
        r#"
genrule(
    name = "unrelated_gen",
    srcs = ["other.txt"],
    outs = ["unrelated.out"],
    cmd = "cp $< $@",
)
"#,
    );
    run_git(&["add", "."]);
    run_git(&["commit", "-m", "initial"]);
    let sha0 = run_git(&["rev-parse", "HEAD"]);

    // Commit 1: use MQ_LOCAL_BLOB_DIR (missing base snapshot falls back cleanly; head snapshot is written).
    write_file(&ws, "lib/data.txt", "v2\n");
    run_git(&["add", "."]);
    run_git(&["commit", "-m", "edit lib"]);
    let sha1 = run_git(&["rev-parse", "HEAD"]);

    let out1 = Command::new(bin)
        .args(["diff", "--git-mq", "--workspacePath", ws.to_str().unwrap(), "--json"])
        .env("MQ_BASE_SHA", &sha0)
        .env("MQ_HEAD_SHA", &sha1)
        .env("MQ_LOCAL_BLOB_DIR", &local_blob_dir)
        .env_remove("MQ_BASE_LOCAL_BLOB_DIR")
        .env_remove("MQ_HEAD_LOCAL_BLOB_DIR")
        .env_remove("MQ_SNAPSHOT_DIR")
        .output()
        .expect("bazel-delta diff --git-mq (1) failed");
    assert!(
        out1.status.success(),
        "diff --git-mq 1 failed: {}",
        String::from_utf8_lossy(&out1.stderr)
    );
    let json1: serde_json::Value = serde_json::from_slice(&out1.stdout).unwrap();
    assert_eq!(
        json1["impacted_targets"],
        serde_json::json!(["//app:app_gen", "//lib:lib_gen"])
    );
    let snap1 = local_blob_dir.join(&sha1).join("bazel-delta.bdlt");
    assert_eq!(Snapshot::read_from_path(&snap1).unwrap().entries.len(), 3);

    // Commit 2: chain via MQ_BASE_LOCAL_BLOB_DIR / MQ_HEAD_LOCAL_BLOB_DIR.
    write_file(&ws, "unrelated/other.txt", "v2\n");
    run_git(&["add", "unrelated/other.txt"]);
    run_git(&["commit", "-m", "edit unrelated"]);
    let sha2 = run_git(&["rev-parse", "HEAD"]);

    let base_blob_dir = local_blob_dir.join(&sha1);
    let head_blob_dir = local_blob_dir.join(&sha2);
    let out2 = Command::new(bin)
        .args(["diff", "--git-mq", "--workspacePath", ws.to_str().unwrap(), "--json"])
        .env("MQ_BASE_SHA", &sha1)
        .env("MQ_HEAD_SHA", &sha2)
        .env("MQ_BASE_LOCAL_BLOB_DIR", &base_blob_dir)
        .env("MQ_HEAD_LOCAL_BLOB_DIR", &head_blob_dir)
        .env_remove("MQ_LOCAL_BLOB_DIR")
        .env_remove("MQ_SNAPSHOT_DIR")
        .output()
        .expect("bazel-delta diff --git-mq (2) failed");
    assert!(
        out2.status.success(),
        "diff --git-mq 2 failed: {}",
        String::from_utf8_lossy(&out2.stderr)
    );
    let json2: serde_json::Value = serde_json::from_slice(&out2.stdout).unwrap();
    assert_eq!(
        json2["impacted_targets"],
        serde_json::json!(["//unrelated:unrelated_gen"])
    );
    let snap2 = head_blob_dir.join("bazel-delta.bdlt");
    assert_eq!(Snapshot::read_from_path(&snap2).unwrap().entries.len(), 3);
}

/// Real Bazel E2E test covering:
/// 1. `--include-suite`: expands nested `test_suite` containing `manual` targets so ONLY
///    affected suite members are returned (unrelated `manual` tests stay excluded).
/// 2. Snapshot-narrowed `BUILD.bazel` edits: adding 1 target to a multi-target `BUILD.bazel`
///    when `base_snapshot` is present invalidates ONLY that added target (not untouched siblings).
/// 3. `.bzl` `subinclude` invalidation: changing a Starlark macro/rule implementation invalidates
///    ONLY packages that `load()` that `.bzl` file (and their transitive suite members).
/// 4. `mq-impact` single-query batch plugin: new file in crate does NOT falsely hit `Cargo.toml`
///    `mq-barrier`, real `Cargo.toml` edit DOES hit `mq-barrier`, subpackage `BUILD.bazel` stays
///    scoped, and suite expansion works identically in one query.
#[test]
fn real_bazel_include_suite_bzl_subinclude_snapshot_build_and_mq_impact() {
    if Command::new("bazel").arg("--version").output().is_err()
        || Command::new("git").arg("--version").output().is_err()
    {
        eprintln!("skipping real_bazel_include_suite_bzl_subinclude_snapshot_build_and_mq_impact");
        return;
    }

    let tmp = TempDir::new().unwrap();
    let ws = tmp.path().join("ws");
    let blob_dir = tmp.path().join("blobs");
    fs::create_dir_all(&ws).unwrap();
    let _bazel_guard = common::BazelShutdownGuard::new(&ws);
    let bin = env!("CARGO_BIN_EXE_bazel-delta");

    let run_git = |args: &[&str]| -> String {
        let out = Command::new("git")
            .current_dir(&ws)
            .args(args)
            .output()
            .expect("git failed");
        assert!(
            out.status.success(),
            "git {:?} failed: {}",
            args,
            String::from_utf8_lossy(&out.stderr)
        );
        String::from_utf8_lossy(&out.stdout).trim().to_string()
    };

    run_git(&["init", "-q"]);
    run_git(&["config", "user.email", "test@example.com"]);
    run_git(&["config", "user.name", "Test"]);
    run_git(&["config", "commit.gpgsign", "false"]);

    write_file(
        &ws,
        "MODULE.bazel",
        "module(name = \"suite_e2e\", version = \"0.1.0\")\n",
    );
    write_file(
        &ws,
        "BUILD.bazel",
        r#"
filegroup(
    name = "mq_barrier_inputs",
    srcs = ["//pkg_a:Cargo.toml"],
    tags = ["mq-barrier"],
)
"#,
    );
    write_file(
        &ws,
        "macros/BUILD.bazel",
        "exports_files([\"wrap.bzl\"])\n",
    );
    write_file(
        &ws,
        "macros/wrap.bzl",
        r##"
def _wrap_test_impl(ctx):
    out = ctx.actions.declare_file(ctx.label.name + ".sh")
    ctx.actions.write(output = out, content = "#!/usr/bin/env sh\nexit 0\n", is_executable = True)
    return [DefaultInfo(executable = out, runfiles = ctx.runfiles(files = [out] + ctx.files.deps))]

wrap_test = rule(
    implementation = _wrap_test_impl,
    test = True,
    attrs = {"deps": attr.label_list(allow_files = True)},
)
"##,
    );
    write_file(&ws, "pkg_a/Cargo.toml", "[package]\nname = \"a\"\n");
    write_file(&ws, "pkg_a/a.txt", "a1\n");
    write_file(&ws, "pkg_a/sibling.txt", "s1\n");
    write_file(
        &ws,
        "pkg_a/BUILD.bazel",
        r#"
load("//macros:wrap.bzl", "wrap_test")
exports_files(["Cargo.toml"])

wrap_test(
    name = "a_test",
    deps = ["a.txt"],
    visibility = ["//visibility:public"],
)

wrap_test(
    name = "sibling_test",
    deps = ["sibling.txt"],
    visibility = ["//visibility:public"],
)

wrap_test(
    name = "unrelated_manual_test",
    deps = ["a.txt"],
    tags = ["manual"],
)
"#,
    );
    write_file(&ws, "pkg_b/b.txt", "b1\n");
    write_file(
        &ws,
        "pkg_b/BUILD.bazel",
        r#"
genrule(
    name = "b_gen",
    srcs = ["b.txt"],
    outs = ["b.out"],
    cmd = "cp $< $@",
    visibility = ["//visibility:public"],
)
"#,
    );
    write_file(
        &ws,
        "matrix/BUILD.bazel",
        r#"
load("//macros:wrap.bzl", "wrap_test")

wrap_test(
    name = "win_a_test",
    deps = ["//pkg_a:a_test"],
    tags = ["manual", "windows"],
)

wrap_test(
    name = "win_sibling_test",
    deps = ["//pkg_a:sibling_test"],
    tags = ["manual", "windows"],
)

test_suite(
    name = "windows",
    tags = ["manual"],
    tests = [":win_a_test", ":win_sibling_test"],
)

test_suite(
    name = "verify_matrix",
    tags = ["manual"],
    tests = [":windows"],
)
"#,
    );

    run_git(&["add", "."]);
    run_git(&["commit", "-m", "initial"]);
    let sha0 = run_git(&["rev-parse", "HEAD"]);

    // Seed baseline snapshot at sha0.
    let snap0 = blob_dir.join(&sha0).join("bazel-delta.bdlt");
    fs::create_dir_all(snap0.parent().unwrap()).unwrap();
    let gen0 = Command::new(bin)
        .args([
            "generate-hashes",
            snap0.to_str().unwrap(),
            "--workspacePath",
            ws.to_str().unwrap(),
        ])
        .output()
        .expect("generate-hashes failed");
    assert!(
        gen0.status.success(),
        "generate-hashes failed: {}",
        String::from_utf8_lossy(&gen0.stderr)
    );

    // 1. Test `mq-impact` at sha0: new file in pkg_a stays Scoped & picks ONLY win_a_test/win_sibling_test
    //    (NOT Cargo.toml mq-barrier!), while editing pkg_a/Cargo.toml triggers mq_barrier_tag.
    let mq_req = serde_json::json!({
        "schema_version": 1,
        "base_sha": sha0,
        "changes": [
            {"id": "new_file", "paths": ["pkg_a/new_module.rs"]},
            {"id": "edit_a", "paths": ["pkg_a/a.txt"]},
            {"id": "edit_cargo", "paths": ["pkg_a/Cargo.toml"]},
            {"id": "edit_build", "paths": ["pkg_a/BUILD.bazel"]},
            {"id": "edit_bzl", "paths": ["macros/wrap.bzl"]},
        ]
    });
    let mut mq_child = Command::new(bin)
        .args([
            "mq-impact",
            "--workspacePath",
            ws.to_str().unwrap(),
            "--universe",
            "//...",
            "--universe",
            "//matrix:verify_matrix",
        ])
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped())
        .spawn()
        .expect("spawn mq-impact");
    use std::io::Write;
    mq_child
        .stdin
        .take()
        .unwrap()
        .write_all(mq_req.to_string().as_bytes())
        .unwrap();
    let mq_out = mq_child.wait_with_output().unwrap();
    assert!(
        mq_out.status.success(),
        "mq-impact failed: {}",
        String::from_utf8_lossy(&mq_out.stderr)
    );
    let mq_json: serde_json::Value = serde_json::from_slice(&mq_out.stdout).unwrap();
    assert_eq!(mq_json["results"]["new_file"]["mode"], "scoped");
    assert_eq!(mq_json["results"]["new_file"]["barrier_class"], "none");
    assert_eq!(mq_json["results"]["edit_cargo"]["mode"], "barrier");
    assert_eq!(mq_json["results"]["edit_cargo"]["barrier_class"], "mq_barrier_tag");
    assert_eq!(mq_json["results"]["edit_build"]["mode"], "scoped");
    assert!(
        mq_json["results"]["edit_build"]["verify"]
            .as_array()
            .unwrap()
            .iter()
            .any(|v| v == "//pkg_a:all")
    );
    let edit_a_verify: Vec<&str> = mq_json["results"]["edit_a"]["verify"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(|v| v.as_str())
        .collect();
    assert!(edit_a_verify.contains(&"//pkg_a:a_test"));
    assert!(edit_a_verify.contains(&"//matrix:win_a_test"));
    assert!(!edit_a_verify.contains(&"//matrix:win_sibling_test"));
    assert!(!edit_a_verify.contains(&"//pkg_a:unrelated_manual_test"));

    // `.bzl` edit impacts pkg_a + matrix (which load wrap.bzl), NOT pkg_b!
    let edit_bzl_verify: Vec<&str> = mq_json["results"]["edit_bzl"]["verify"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(|v| v.as_str())
        .collect();
    assert!(edit_bzl_verify.contains(&"//pkg_a:a_test"));
    assert!(edit_bzl_verify.contains(&"//matrix:win_a_test"));
    assert!(!edit_bzl_verify.contains(&"//pkg_b:b_gen"));

    // 2. Commit 1: edit `pkg_a/a.txt` and run `diff --include-suite //matrix:verify_matrix --rule-class *_test`.
    write_file(&ws, "pkg_a/a.txt", "a2\n");
    run_git(&["add", "pkg_a/a.txt"]);
    run_git(&["commit", "-m", "edit a"]);
    let sha1 = run_git(&["rev-parse", "HEAD"]);

    let d1 = Command::new(bin)
        .args([
            "diff",
            "--git-mq",
            "--workspacePath",
            ws.to_str().unwrap(),
            "--rule-class",
            "*_test",
            "--include-suite",
            "//matrix:verify_matrix",
            "--json",
        ])
        .env("MQ_BASE_SHA", &sha0)
        .env("MQ_HEAD_SHA", &sha1)
        .env("MQ_LOCAL_BLOB_DIR", &blob_dir)
        .output()
        .expect("diff 1 failed");
    assert!(
        d1.status.success(),
        "diff 1 failed: {}",
        String::from_utf8_lossy(&d1.stderr)
    );
    let j1: serde_json::Value = serde_json::from_slice(&d1.stdout).unwrap();
    assert_eq!(j1["base_snapshot_hit"], true);
    assert_eq!(
        j1["impacted_targets"],
        serde_json::json!(["//matrix:win_a_test", "//pkg_a:a_test"])
    );

    // 3. Commit 2: add a new target in `pkg_a/BUILD.bazel` while base_snapshot is a HIT.
    //    MUST impact ONLY `//pkg_a:added_test` — NOT untouched `//pkg_a:a_test` or `//pkg_a:sibling_test`!
    write_file(&ws, "pkg_a/added.txt", "added\n");
    let mut build_a = fs::read_to_string(ws.join("pkg_a/BUILD.bazel")).unwrap();
    build_a.push_str(
        r#"
wrap_test(
    name = "added_test",
    deps = ["added.txt"],
)
"#,
    );
    write_file(&ws, "pkg_a/BUILD.bazel", &build_a);
    run_git(&["add", "pkg_a/added.txt", "pkg_a/BUILD.bazel"]);
    run_git(&["commit", "-m", "add target in pkg_a/BUILD.bazel"]);
    let sha2 = run_git(&["rev-parse", "HEAD"]);

    let d2 = Command::new(bin)
        .args([
            "diff",
            "--git-mq",
            "--workspacePath",
            ws.to_str().unwrap(),
            "--rule-class",
            "*_test",
            "--include-suite",
            "//matrix:verify_matrix",
            "--json",
        ])
        .env("MQ_BASE_SHA", &sha1)
        .env("MQ_HEAD_SHA", &sha2)
        .env("MQ_LOCAL_BLOB_DIR", &blob_dir)
        .output()
        .expect("diff 2 failed");
    assert!(
        d2.status.success(),
        "diff 2 failed: {}",
        String::from_utf8_lossy(&d2.stderr)
    );
    let j2: serde_json::Value = serde_json::from_slice(&d2.stdout).unwrap();
    assert_eq!(j2["base_snapshot_hit"], true);
    assert_eq!(
        j2["impacted_targets"],
        serde_json::json!(["//pkg_a:added_test"])
    );

    // 4. Commit 3: edit only `_wrap_test_impl` body in `macros/wrap.bzl` (no attribute changes).
    //    MUST invalidate rules in `pkg_a` and `matrix`, NOT `pkg_b:b_gen`!
    write_file(
        &ws,
        "macros/wrap.bzl",
        r##"
def _wrap_test_impl(ctx):
    out = ctx.actions.declare_file(ctx.label.name + ".sh")
    ctx.actions.write(output = out, content = "#!/usr/bin/env sh\necho v2\nexit 0\n", is_executable = True)
    return [DefaultInfo(executable = out, runfiles = ctx.runfiles(files = [out] + ctx.files.deps))]

wrap_test = rule(
    implementation = _wrap_test_impl,
    test = True,
    attrs = {"deps": attr.label_list(allow_files = True)},
)
"##,
    );
    run_git(&["add", "macros/wrap.bzl"]);
    run_git(&["commit", "-m", "edit wrap.bzl impl"]);
    let sha3 = run_git(&["rev-parse", "HEAD"]);

    let d3 = Command::new(bin)
        .args([
            "diff",
            "--git-mq",
            "--workspacePath",
            ws.to_str().unwrap(),
            "--include-suite",
            "//matrix:verify_matrix",
            "--json",
        ])
        .env("MQ_BASE_SHA", &sha2)
        .env("MQ_HEAD_SHA", &sha3)
        .env("MQ_LOCAL_BLOB_DIR", &blob_dir)
        .output()
        .expect("diff 3 failed");
    assert!(
        d3.status.success(),
        "diff 3 failed: {}",
        String::from_utf8_lossy(&d3.stderr)
    );
    let j3: serde_json::Value = serde_json::from_slice(&d3.stdout).unwrap();
    let targets3: Vec<&str> = j3["impacted_targets"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(|v| v.as_str())
        .collect();
    assert!(targets3.contains(&"//pkg_a:a_test"));
    assert!(targets3.contains(&"//matrix:win_a_test"));
    assert!(!targets3.contains(&"//pkg_b:b_gen"));
    assert!(!targets3.contains(&"//pkg_a:unrelated_manual_test"));

    let _ = Command::new("bazel").current_dir(&ws).arg("shutdown").output();
}
