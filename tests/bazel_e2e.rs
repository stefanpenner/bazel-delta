//! Real end-to-end integration tests against the installed Bazel 8/9 binary,
//! plus large-scale synthetic graph & cycle-safety tests.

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
