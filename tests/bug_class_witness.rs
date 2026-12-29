//! Real Git/Bazel/filesystem witnesses for boundary bug classes:
//! - localized Git diagnostics must not change how a failure is classified
//! - two different symlink targets must not share one digest
//! - a legal POSIX `\` in a filename must survive symlink alias tracking
//! - Bazel's own error must survive a failed proto decode
//! - a snapshot that cannot be read back must not be written
#![cfg(unix)]

mod common;

use std::ffi::OsStr;
use std::fs;
use std::os::unix::ffi::OsStrExt;
use std::os::unix::fs::{PermissionsExt, symlink};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{Duration, Instant};

use bazel_delta::aquery::{StreamedAqueryReader, query_action_index};
use bazel_delta::bazel::{BazelQueryOptions, query_build_graph};
use bazel_delta::cache::{FileHashCache, FileStatKey};
use bazel_delta::fs_atomic::write_payload_atomic;
use bazel_delta::git::{WorktreeProbe, probe_git_worktree, read_file_at_ref};
use bazel_delta::graph::TargetKind;
use bazel_delta::hasher::{compute_seed_digest, hash_file};
use bazel_delta::policy::discover_global_seeds;
use bazel_delta::snapshot::{Snapshot, SnapshotEntry, SnapshotFormat};
use bazel_delta::tgr1::Tgr1Index;
use common::workspace::{FakeBazelResponse, ScriptedBazel, TestWorkspace};
use tempfile::TempDir;

const LOCALE_CHILD: &str = "BAZEL_DELTA_LOCALE_CHILD";

/// Runs itself in a child per locale: changing this process's environment would race other tests.
#[test]
fn git_failure_classification_ignores_user_locale() {
    if std::env::var_os(LOCALE_CHILD).is_some() {
        let ws = TestWorkspace::new();
        ws.write("a.txt", "a\n");
        ws.commit_all("base");
        assert_eq!(
            read_file_at_ref(ws.path(), "HEAD", "absent.txt").expect("absent path is not an error"),
            None
        );
        let plain = TempDir::new().unwrap();
        assert_eq!(probe_git_worktree(plain.path()), WorktreeProbe::NotGit);
        return;
    }
    for locale in ["de_DE.UTF-8", "fr_FR.UTF-8", "C"] {
        let out = Command::new(std::env::current_exe().unwrap())
            .args(["--exact", "git_failure_classification_ignores_user_locale", "--nocapture"])
            .env(LOCALE_CHILD, "1")
            .env("LC_ALL", locale)
            .env("LANGUAGE", locale)
            .output()
            .unwrap();
        assert!(
            out.status.success(),
            "{locale}: {}{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
    }
}

#[test]
fn symlink_and_seed_digests_separate_non_utf8_paths() {
    let tmp = TempDir::new().unwrap();
    let digest_of = |target: &[u8]| {
        let link = tmp.path().join("link");
        let _ = fs::remove_file(&link);
        symlink(OsStr::from_bytes(target), &link).unwrap();
        hash_file(&link).unwrap()
    };
    assert_ne!(digest_of(b"x\xfe"), digest_of(b"x\xff"));

    let seed = |name: &[u8]| {
        compute_seed_digest(&[Path::new(OsStr::from_bytes(name)).to_path_buf()], None)
    };
    // macOS refuses to look up a non-UTF-8 name, which is also a safe outcome.
    if let (Ok(a), Ok(b)) = (seed(b"absent\xfe"), seed(b"absent\xff")) {
        assert_ne!(a, b);
    }
}

#[test]
fn real_bazel_symlink_to_backslash_filename_keeps_impact_edge() {
    if Command::new("bazel").arg("--version").output().is_err() {
        return;
    }
    let ws = TestWorkspace::new();
    let _guard = common::BazelShutdownGuard::new(ws.path());
    ws.write("MODULE.bazel", "module(name = \"backslash\")\n");
    ws.write("shared/we\\ird.txt", "v1\n");
    ws.write(
        "p/BUILD.bazel",
        "genrule(name = \"g\", srcs = [\"in.txt\"], outs = [\"o\"], cmd = \"cp $< $@\")\n",
    );
    ws.symlink("../shared/we\\ird.txt", "p/in.txt");
    let base = ws.commit_all("base");
    ws.write("shared/we\\ird.txt", "v2\n");
    let head = ws.commit_all("edit referent");

    let changed = bazel_delta::git::changed_files(ws.path(), &base, Some(&head)).unwrap();
    let graph = query_build_graph(&BazelQueryOptions {
        workspace_path: ws.path().to_path_buf(),
        ..Default::default()
    })
    .unwrap();
    let seeds: Vec<_> = changed.iter().flat_map(|c| graph.source_nodes_for_path(c)).collect();
    let target = graph.node_by_label("//p:g").unwrap();
    assert!(
        graph.reverse_deps(&seeds).contains(&target),
        "edit of {changed:?} lost its consumer //p:g"
    );
}

#[test]
fn bazel_crash_mid_stream_is_retried_and_reported() {
    // A 100-byte frame header followed by one byte: the JVM died while it wrote.
    let crash = FakeBazelResponse {
        exit_code: 37,
        stdout_bytes: vec![100, 0x08],
        stderr_bytes: b"Server terminated abruptly (error code: 14)\n".to_vec(),
    };
    let ok = FakeBazelResponse { exit_code: 0, stdout_bytes: vec![], stderr_bytes: vec![] };

    let tmp = TempDir::new().unwrap();
    let run = |dir: &Path, responses: &[FakeBazelResponse]| {
        fs::create_dir_all(dir).unwrap();
        let fake = ScriptedBazel::create(dir, responses);
        let res = query_build_graph(&BazelQueryOptions {
            bazel_bin: fake.bin_path.display().to_string(),
            workspace_path: dir.to_path_buf(),
            ..Default::default()
        });
        (res, fake.invocation_count())
    };

    let (res, calls) = run(&tmp.path().join("retry"), &[crash.clone(), ok]);
    assert!(res.is_ok(), "{:#}", res.err().unwrap());
    assert_eq!(calls, 2);

    let garbage = FakeBazelResponse {
        exit_code: 1,
        stdout_bytes: vec![100, 0x08],
        stderr_bytes: b"ERROR: the real cause\n".to_vec(),
    };
    let (res, calls) = run(&tmp.path().join("report"), &[garbage]);
    let msg = format!("{:#}", res.err().expect("truncated stream must fail"));
    assert!(msg.contains("the real cause"), "Bazel stderr was dropped: {msg}");
    assert_eq!(calls, 1);

    let dir = tmp.path().join("aquery");
    fs::create_dir_all(&dir).unwrap();
    let fake = ScriptedBazel::create(&dir, &[crash]);
    let bin = fake.bin_path.display().to_string();
    let err = query_action_index(&bin, &dir, "//...", true, &[], "", "").err().expect("must fail");
    let msg = format!("{err:#}");
    assert!(msg.contains("37") && msg.contains("Server terminated abruptly"), "{msg}");
}

/// A child that hangs after bad output must not hang the caller.
#[test]
fn hung_bazel_is_killed_after_a_decode_error() {
    let tmp = TempDir::new().unwrap();
    let bin = tmp.path().join("bazel");
    fs::write(&bin, "#!/bin/sh\nprintf '\\377\\377\\377\\377\\377\\377\\377\\377\\377\\377\\377'\nexec sleep 60\n").unwrap();
    fs::set_permissions(&bin, fs::Permissions::from_mode(0o755)).unwrap();
    let start = Instant::now();
    let res = query_build_graph(&BazelQueryOptions {
        bazel_bin: bin.display().to_string(),
        workspace_path: tmp.path().to_path_buf(),
        ..Default::default()
    });
    assert!(res.is_err());
    assert!(start.elapsed() < Duration::from_secs(30));
}

#[test]
fn snapshot_writer_refuses_what_its_reader_refuses() {
    let tmp = TempDir::new().unwrap();
    let path = tmp.path().join("s.bdlt");
    let snap = Snapshot {
        entries: vec![SnapshotEntry {
            label: format!("//p:{}", "x".repeat(16 * 1024 * 1024)),
            hash: [7; 32],
            kind: TargetKind::Rule,
            rule_class: String::new(),
            tags: vec![],
        }],
        ..Default::default()
    };
    assert!(snap.write_to_path(&path, SnapshotFormat::Binary).is_err());
    assert!(!path.exists());

    // 17 legal 16 MiB tags pass every per-field limit but not the 256 MiB total.
    let mut snap = snap;
    snap.entries[0].label = "//p:x".into();
    snap.entries[0].tags = vec!["x".repeat(16 * 1024 * 1024); 17];
    assert!(snap.write_to_path(&path, SnapshotFormat::Binary).is_err());
    assert!(!path.exists());

    snap.entries[0].tags.truncate(1);
    snap.write_to_path(&path, SnapshotFormat::Binary).unwrap();
    assert_eq!(Snapshot::read_from_path(&path).unwrap().entries, snap.entries);

    // The reader rejects duplicate labels.
    snap.entries.push(snap.entries[0].clone());
    assert!(snap.write_to_path(&path, SnapshotFormat::Binary).is_err());
}

#[test]
fn index_writer_enforces_the_reader_limit_exactly() {
    let tmp = TempDir::new().unwrap();
    for (name, compress) in [("i.skr1", false), ("i.skr1.zst", false), ("c.skr1", true)] {
        let path = tmp.path().join(name);
        assert!(write_payload_atomic(&path, &[1; 9], compress, 8).is_err());
        assert!(!path.exists());
        write_payload_atomic(&path, &[1; 8], compress, 8).unwrap();
        let raw = fs::read(&path).unwrap();
        assert_eq!(raw == [1; 8], name == "i.skr1", "{name} has the wrong encoding");
    }
}

/// A cache of legal size used to be written, then dropped as invalid on every later run.
#[test]
fn stat_cache_larger_than_64_mib_survives_a_round_trip() {
    let tmp = TempDir::new().unwrap();
    let path = tmp.path().join("c.bdlc");
    let key = FileStatKey { mtime_ns: 1, ctime_ns: 2, size: 3, ino: 4, dev: 5, exec: false };
    let mut cache = FileHashCache::default();
    for i in 0..70 {
        cache.insert(Path::new(&format!("{i}{}", "x".repeat(1024 * 1024 - 8))), key, [7; 32]);
    }
    cache.save(&path).unwrap();
    assert_eq!(FileHashCache::load(&path).len(), 70);
}

/// A seed directory is a local external repo. Its files count, and its build outputs do not.
#[test]
fn seed_directory_digest_tracks_sources_only() {
    let ws = TestWorkspace::new();
    ws.write("repo/a.txt", "1");
    ws.write("repo/bazel-src/b.txt", "1");
    ws.write("repo/.git/index", "1");
    ws.write("out/c.txt", "1");
    ws.symlink("../out/c.txt", "repo/file_link");
    ws.symlink("../out", "repo/dir_link");
    ws.symlink("../out", "repo/bazel-bin");
    let digest = || compute_seed_digest(&["repo".into()], Some(ws.path())).unwrap();
    let mut last = digest();
    let mut changed = || {
        let before = std::mem::replace(&mut last, digest());
        before != last
    };
    ws.write("repo/a.txt", "2");
    assert!(changed(), "source file");
    ws.write("repo/bazel-src/b.txt", "2");
    assert!(changed(), "real directory with a bazel- name");
    ws.write("out/c.txt", "2");
    assert!(changed(), "contents behind a file link");
    fs::remove_file(ws.path().join("repo/dir_link")).unwrap();
    ws.symlink("../x", "repo/dir_link");
    assert!(changed(), "target of a link");
    ws.write("repo/.git/index", "2");
    assert!(!changed(), ".git");
    fs::remove_file(ws.path().join("repo/bazel-bin")).unwrap();
    assert!(!changed(), "convenience link");
}

/// Bazel is the oracle: when it applies an rc file, an edit to that file must be global.
#[test]
fn every_rc_file_that_bazel_reads_is_a_global_seed() {
    let ws = TestWorkspace::new();
    ws.write("MODULE.bazel", "module(name = \"m\")\n");
    ws.write("rc/a.flags", "build --define=witness=1\n");
    ws.symlink("a.flags", "rc/link.flags");
    ws.symlink("rc", "rcdir");
    let abs = ws.path().canonicalize().unwrap().join("rc/a.flags");
    let abs = format!("import {}\n", abs.display());
    let forms: &[(&[u8], bool)] = &[
        (b"import %workspace%/rc/a.flags\n", true),
        (b"# caf\xe9\nimport %workspace%/rc/a.flags\n", true),
        (b"import \\\n%workspace%/rc/a.flags\n", true),
        (b"import \\\r\n%workspace%/rc/a.flags\r\n", true),
        (b"im\\\nport rc/a.flags\n", true),
        (b"\"import\" 'rc/a.flags'\n", true),
        (b"import %workspace%/\"rc/a\".flags\n", true),
        (b"import %workspace%/rc/\\a.flags\n", true),
        (b"import %workspace%//rc/a.flags\n", true),
        (b"import %workspace%/x/../rc/a.flags\n", true),
        (b"import rc/a.flags#note\n", true),
        (b"import \"x#y/../rc/a.flags\"\n", true),
        (b"try-import-if-bazel-version >=7.0.0 %workspace%/rc/a.flags\n", true),
        (b"import %workspace%/rc/link.flags\n", true),
        (b"import %workspace%/rcdir/a.flags\n", true),
        (abs.as_bytes(), true),
        (b"# note \\\nimport rc/a.flags\n", false),
    ];
    ws.write("x/keep", "");
    ws.write("x#y/keep", "");
    let mut missed = Vec::new();
    for (rc, applied) in forms {
        ws.write_bytes(".bazelrc", rc);
        let out = Command::new("bazel")
            .args(["--nosystem_rc", "--nohome_rc", "info", "--announce_rc", "workspace"])
            .current_dir(ws.path())
            .output()
            .unwrap();
        let shown = String::from_utf8_lossy(rc).into_owned();
        let log = String::from_utf8_lossy(&out.stderr).into_owned();
        assert!(out.status.success(), "{shown:?}: {log}");
        assert_eq!(log.contains("--define=witness=1"), *applied, "oracle for {shown:?}: {log}");
        let seeds = discover_global_seeds(ws.path()).posix_paths;
        if seeds.iter().any(|s| s == "rc/a.flags") != *applied {
            missed.push((shown, seeds));
        }
    }
    assert!(missed.is_empty(), "seeds disagree with Bazel: {missed:#?}");
}

#[test]
fn symlinked_and_non_utf8_root_files_keep_their_referents_as_seeds() {
    let ws = TestWorkspace::new();
    ws.write("shared/rc", "build --define=a=1\n");
    ws.symlink("shared/rc", ".bazelrc");
    ws.write_bytes("MODULE.bazel", b"# caf\xe9\nmodule(name = \"m\")\ninclude(\"//deps:x.MODULE.bazel\")\n");
    ws.write("deps/BUILD.bazel", "");
    ws.write("deps/x.MODULE.bazel", "");
    ws.write("p/BUILD.bazel", "genrule(name = \"g\", outs = [\"o\"], cmd = \"echo > $@\")\n");
    ws.write(".gitignore", "MODULE.bazel.lock\nbazel-*\n");
    ws.commit_all("base");
    for (file, text) in [("shared/rc", "build --define=a=2\n"), ("deps/x.MODULE.bazel", "# x\n")] {
        ws.write(file, text);
        ws.commit_all(file);
        let out = ws.run_delta(&["diff", "-w", ws.path().to_str().unwrap(), "--base", "HEAD~1", "--head", "HEAD"]);
        let stdout = String::from_utf8_lossy(&out.stdout).into_owned();
        assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
        assert!(stdout.contains("//p:g"), "edit of {file} was missed: {stdout:?}");
    }
}

/// Real Bazel decides which label forms of `MODULE.bazel` name a main-repo file.
#[test]
fn every_module_label_that_bazel_resolves_is_a_global_seed() {
    let ws = TestWorkspace::new();
    let _guard = common::BazelShutdownGuard::new(ws.path());
    let forms = [
        ("//:a.txt", "a.txt"),
        ("@//:b.txt", "b.txt"),
        ("@@//:c.txt", "c.txt"),
        ("@me//:d.txt", "d.txt"),
        (":e.txt", "e.txt"),
        ("f.txt", "f.txt"),
        ("//sub", "sub/sub"),
        ("@//sub:g.txt", "sub/g.txt"),
        ("@platforms//:BUILD", "BUILD"),
    ];
    for (_, file) in forms {
        ws.write(file, "");
    }
    ws.write("sub/BUILD.bazel", "");
    ws.write(
        "e.bzl",
        r#"def _repo(rctx):
    rctx.file("BUILD.bazel")
_r = repository_rule(implementation = _repo)
def _ext(mctx):
    for f in mctx.modules[0].tags.t[0].fs:
        print("READ<" + str(f) + ">")
    _r(name = "gen")
ext = module_extension(implementation = _ext, tag_classes = {"t": tag_class(attrs = {"fs": attr.label_list()})})
"#,
    );
    let labels: Vec<String> = forms.iter().map(|(l, _)| format!("{l:?}")).collect();
    ws.write(
        "MODULE.bazel",
        &format!(
            "module(name = \"m\", repo_name = \"me\")\nbazel_dep(name = \"platforms\", version = \"1.0.0\")\n\
             ext = use_extension(\"//:e.bzl\", \"ext\")\next.t(fs = [{}])\nuse_repo(ext, \"gen\")\n",
            labels.join(", ")
        ),
    );
    let out = Command::new("bazel").current_dir(ws.path()).args(["query", "@gen//..."]).output().unwrap();
    let log = String::from_utf8_lossy(&out.stderr).into_owned();
    let seeds = discover_global_seeds(ws.path());
    for (label, file) in forms {
        let (pkg, name) = file.rsplit_once('/').unwrap_or(("", file));
        let in_main = log.contains(&format!("READ<@@//{pkg}:{name}>"));
        assert_eq!(in_main, !label.starts_with("@platforms"), "{label}: {log}");
        assert_eq!(seeds.module_ref_paths.contains(file), in_main, "{label}");
    }
}

/// An external repo that lives in the workspace: Bazel rebuilds its users after each edit.
#[test]
fn edits_inside_a_local_external_repo_reach_the_main_repo() {
    let ws = TestWorkspace::new();
    let _guard = common::BazelShutdownGuard::new(ws.path());
    let local = "use_repo_rule(\"@bazel_tools//tools/build_defs/repo:local.bzl\",";
    ws.write(
        "MODULE.bazel",
        &format!(
            "bazel_dep(name = \"x\")\nlocal_path_override(module_name = \"x\", path = \"third_party/x\")\n\
             y = {local} \"new_local_repository\")\n\
             y(name = \"y\", path = \"./vendor/y\", build_file_content = \"exports_files(['a.txt'])\")\n\
             DIR = \"linked/z\"\nz = {local} \"local_repository\")\nz(name = \"z\", path = DIR)\n"
        ),
    );
    ws.write("third_party/x/MODULE.bazel", "module(name = \"x\")\n");
    ws.write("third_party/x/BUILD.bazel", "exports_files([\"a.txt\"])\n");
    ws.write("third_party/x/a.txt", "1\n");
    ws.write("vendor/y/a.txt", "1\n");
    ws.write("real/z/REPO.bazel", "");
    ws.write("real/z/BUILD.bazel", "exports_files([\"a.txt\"])\n");
    ws.write("real/z/a.txt", "1\n");
    ws.symlink("real", "linked");
    // A standalone build leaves this link in the repo. It must not enter the digest.
    ws.symlink("..", "third_party/x/bazel-out");
    ws.write(".bazelignore", "third_party\nvendor\nreal\nlinked\n");
    ws.write(".gitignore", "MODULE.bazel.lock\nbazel-*\n");
    ws.write("unrelated/a.txt", "1\n");
    let rule = |r: &str| {
        format!("genrule(name = \"{r}\", srcs = [\"@{r}//:a.txt\"], outs = [\"{r}.o\"], cmd = \"cp $< $@\")\n")
    };
    ws.write("p/BUILD.bazel", &format!("{}{}{}", rule("x"), rule("y"), rule("z")));
    ws.commit_all("base");
    let root = ws.path().to_str().unwrap().to_owned();
    let output = |r: &str| fs::read(ws.path().join(format!("bazel-bin/p/{r}.o"))).unwrap();
    let hash = || compute_seed_digest(&discover_global_seeds(ws.path()).paths, Some(ws.path())).unwrap();
    for (file, user) in [
        ("third_party/x/a.txt", Some("x")),
        ("vendor/y/a.txt", Some("y")),
        ("real/z/a.txt", Some("z")),
        ("unrelated/a.txt", None),
    ] {
        let before = hash();
        ws.write(file, "2\n");
        ws.commit_all(file);
        if let Some(user) = user {
            let built = Command::new("bazel").current_dir(ws.path()).args(["build", "//p:all"]).output().unwrap();
            assert!(built.status.success(), "{}", String::from_utf8_lossy(&built.stderr));
            assert_eq!(output(user), b"2\n", "Bazel does not read {file}");
        }
        assert_eq!(hash() != before, user.is_some(), "seed digest after an edit of {file}");
        let out = ws.run_delta(&["diff", "-w", &root, "--base", "HEAD~1", "--head", "HEAD"]);
        assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
        let stdout = String::from_utf8_lossy(&out.stdout).into_owned();
        assert_eq!(user.is_some_and(|u| stdout.contains(&format!("//p:{u}"))), user.is_some(), "{file}: {stdout:?}");
        assert_eq!(stdout.is_empty(), user.is_none(), "{file}: {stdout:?}");
    }
}

/// A module extension can read any main-repo file through a label in its own `.bzl` files.
#[test]
fn files_that_a_module_extension_reads_reach_the_main_repo() {
    let ws = TestWorkspace::new();
    let _guard = common::BazelShutdownGuard::new(ws.path());
    ws.write(
        "MODULE.bazel",
        "ext = use_extension(\"//ext:sub/e.bzl\", \"ext\")\nuse_repo(ext, \"gen\")\n",
    );
    ws.write("ext/BUILD.bazel", "");
    ws.write(
        "ext/sub/e.bzl",
        r#"load(":sub/helper.bzl", "MORE")
# Text for a generated BUILD file: the extension does not load this file.
TEXT = "//data:rule.bzl"
# Here this is text too, but the helper loads it.
LATER = "//data:later.bzl"
def _repo(rctx):
    rctx.file("BUILD.bazel", "exports_files(['o.txt'])")
    rctx.file("o.txt", rctx.attr.text)
_r = repository_rule(implementation = _repo, attrs = {"text": attr.string()})
def _ext(mctx):
    files = [Label("//data:direct.txt"), Label(":near.txt"), Label("sub/bare.txt")] + MORE
    _r(name = "gen", text = "".join([mctx.read(f) for f in files]))
ext = module_extension(implementation = _ext)
"#,
    );
    ws.write(
        "ext/sub/helper.bzl",
        "load(\"//data:later.bzl\", \"LATER\")\nMORE = [Label(\"@//data:via_helper.txt\")] + LATER\n",
    );
    ws.write("data/later.bzl", "LATER = [Label(\"//data:via_later.txt\")]\n");
    ws.write("data/BUILD.bazel", "");
    ws.write("data/rule.bzl", "SRC = \"//data:unread.txt\"\n");
    ws.write("p/BUILD.bazel", "genrule(name = \"g\", srcs = [\"@gen//:o.txt\"], outs = [\"g.o\"], cmd = \"cp $< $@\")\n");
    ws.write(".gitignore", "MODULE.bazel.lock\nbazel-*\n");
    let read = [
        "data/direct.txt",
        "ext/near.txt",
        "ext/sub/bare.txt",
        "data/via_helper.txt",
        "data/via_later.txt",
    ];
    let unread = ["data/unread.txt", "near.txt", "ext/sub/near.txt"];
    for file in read.iter().chain(&unread) {
        ws.write(file, "1\n");
    }
    ws.commit_all("base");
    let root = ws.path().to_str().unwrap().to_owned();
    let build = || {
        let built = Command::new("bazel").current_dir(ws.path()).args(["build", "//p:g"]).output().unwrap();
        assert!(built.status.success(), "{}", String::from_utf8_lossy(&built.stderr));
        fs::read(ws.path().join("bazel-bin/p/g.o")).unwrap()
    };
    let mut before = build();
    for file in read.iter().chain(&unread) {
        ws.write(file, "2\n");
        ws.commit_all(file);
        let after = build();
        assert_eq!(after != before, read.contains(file), "what Bazel does after an edit of {file}");
        let out = ws.run_delta(&["diff", "-w", &root, "--base", "HEAD~1", "--head", "HEAD"]);
        assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
        let stdout = String::from_utf8_lossy(&out.stdout);
        assert_eq!(stdout.contains("//p:g"), after != before, "{file}: {stdout:?}");
        before = after;
    }
}

/// `rdeps` must fall back to every target for a global file, and for a head that is not checked out.
#[test]
fn rdeps_lists_every_target_when_a_change_has_no_known_bound() {
    let ws = TestWorkspace::new();
    let _guard = common::BazelShutdownGuard::new(ws.path());
    ws.write("MODULE.bazel", "module(name = \"m\")\n");
    ws.write(".gitignore", "MODULE.bazel.lock\nbazel-*\n");
    for pkg in ["a", "b"] {
        let build = "genrule(name = \"g\", srcs = [\"i\"], outs = [\"o\"], cmd = \"cp $< $@\")\n";
        ws.write(&format!("{pkg}/BUILD.bazel"), build);
        ws.write(&format!("{pkg}/i"), "0");
    }
    ws.commit_all("base");
    for text in ["1", "2"] {
        ws.write("a/i", text);
        ws.commit_all(text);
    }
    let rdeps = |args: &[&str]| {
        let out = ws.run_delta(&[&["rdeps", "-w", ws.path().to_str().unwrap()], args].concat());
        assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
        String::from_utf8(out.stdout).unwrap()
    };
    assert_eq!(rdeps(&["--changed-files", "a/i"]), "//a:g\n");
    assert_eq!(rdeps(&["--git-base", "HEAD~1", "--git-head", "HEAD"]), "//a:g\n");
    assert_eq!(rdeps(&["--changed-files", "MODULE.bazel"]), "//a:g\n//b:g\n");
    assert_eq!(rdeps(&["--git-base", "HEAD~2", "--git-head", "HEAD~1"]), "//a:g\n//b:g\n");
}

/// Large repos produce frames and indexes of several MiB, so a size limit must not reject them.
#[test]
fn readers_accept_payloads_of_several_mib() {
    // A frame header of 2 MiB with no body: the reader must ask for the body.
    let mut aquery = StreamedAqueryReader::new(&[0x80, 0x80, 0x80, 0x01][..]);
    assert_eq!(aquery.next_container().unwrap_err().kind(), std::io::ErrorKind::UnexpectedEof);
    let err = Tgr1Index::from_bytes(&vec![0; 2 << 20]).err().unwrap();
    assert!(format!("{err}").contains("bad magic"), "{err}");
}

/// Real-Bazel witness for default `index-skr1` allowlist reuse:
/// - Leaf source `Modified` skips Bazel completely (verified via a failing `--bazelPath`) and
///   keeps `baseline_sha` unmutated while `diff --skr1` stays exact.
/// - A dynamically computed path (`"crates/" + "manifest.toml"`) read by a real Bzlmod extension
///   is invisible to static literal scanning, yet recorded by Bazel in `MODULE.bazel.lock`
///   `recordedInputs` -> editing it MUST reject reuse and trigger a real rebuild.
#[test]
fn allowlist_reuse_skips_bazel_for_leaf_edits_and_rebuilds_for_dynamic_lockfile_inputs() {
    if Command::new("bazel").arg("--version").output().is_err() {
        return;
    }
    let ws = TestWorkspace::new();
    let _guard = common::BazelShutdownGuard::new(ws.path());
    ws.write("MODULE.bazel", "module(name = \"dyn_reuse\")\next = use_extension(\"//:e.bzl\", \"ext\")\nuse_repo(ext, \"gen\")\n");
    ws.write(
        "e.bzl",
        r#"def _repo(rctx):
    rctx.file("BUILD.bazel", "exports_files(['o.txt'])")
    rctx.file("o.txt", rctx.attr.text)
_r = repository_rule(implementation = _repo, attrs = {"text": attr.string()})
def _ext(mctx):
    # Dynamic path construction: static literal scanning cannot see `crates/manifest.toml`.
    lbl = Label("//" + "crates" + ":" + "manifest.toml")
    _r(name = "gen", text = mctx.read(lbl))
ext = module_extension(implementation = _ext)
"#,
    );
    ws.write("BUILD.bazel", "");
    ws.write("crates/BUILD.bazel", "exports_files([\"manifest.toml\"])\n");
    ws.write("crates/manifest.toml", "v1\n");
    ws.write("p/BUILD.bazel", "genrule(name = \"g\", srcs = [\"leaf.txt\", \"@gen//:o.txt\"], outs = [\"g.o\"], cmd = \"cat $(SRCS) > $@\")\n");
    ws.write("p/leaf.txt", "leaf1\n");
    ws.write(".gitignore", "bazel-*\n");

    // Let real Bazel generate `MODULE.bazel.lock` with `recordedInputs` (`FILE:@@//crates/manifest.toml ...`).
    let gen_lock = Command::new("bazel")
        .current_dir(ws.path())
        .args(["query", "@gen//..."])
        .output()
        .unwrap();
    assert!(gen_lock.status.success(), "{}", String::from_utf8_lossy(&gen_lock.stderr));
    assert!(ws.path().join("MODULE.bazel.lock").is_file(), "Bazel must generate MODULE.bazel.lock");
    let c0 = ws.commit_all("c0");

    let cache_dir = TempDir::new().unwrap();
    let forbid_dir = TempDir::new().unwrap();
    let forbid_bazel = forbid_dir.path().join("no_bazel");
    fs::write(&forbid_bazel, "#!/bin/sh\necho 'bazel must not run' >&2\nexit 99\n").unwrap();
    fs::set_permissions(&forbid_bazel, fs::Permissions::from_mode(0o755)).unwrap();

    // 1. Build initial TGR1 at C0 with real Bazel.
    let idx0 = ws.run_delta(&[
        "index-skr1",
        "-w",
        ws.path().to_str().unwrap(),
        "--cache-dir",
        cache_dir.path().to_str().unwrap(),
        "--branch",
        "main",
    ]);
    assert!(idx0.status.success(), "{}", String::from_utf8_lossy(&idx0.stderr));

    // 2. Leaf source edit at C1 -> default `index-skr1` reuses baseline with failing bazel binary (0 Bazel calls!).
    ws.write("p/leaf.txt", "leaf2\n");
    let c1 = ws.commit_all("c1 leaf");
    let reused = ws.run_delta(&[
        "index-skr1",
        "-w",
        ws.path().to_str().unwrap(),
        "--bazelPath",
        forbid_bazel.to_str().unwrap(),
        "--cache-dir",
        cache_dir.path().to_str().unwrap(),
        "--branch",
        "main",
    ]);
    assert!(
        reused.status.success(),
        "leaf edit must reuse baseline with 0 Bazel calls: {}",
        String::from_utf8_lossy(&reused.stderr)
    );
    let kept_path = PathBuf::from(String::from_utf8_lossy(&reused.stdout).trim());
    let kept = bazel_delta::baseline::ReverseIndex::read_from_path(&kept_path).unwrap().index;
    assert_eq!(kept.baseline_sha(), c0, "reused index must keep baseline_sha=C0");

    // 3. Downstream diff --skr1 from C1 with another leaf edit resolves //p:g with 0 Bazel calls.
    ws.write("p/leaf.txt", "leaf3\n");
    let diff = ws.run_delta(&[
        "diff",
        "-w",
        ws.path().to_str().unwrap(),
        "--bazelPath",
        forbid_bazel.to_str().unwrap(),
        "--base",
        &c1,
        "--skr1",
        cache_dir.path().to_str().unwrap(),
    ]);
    assert!(diff.status.success(), "{}", String::from_utf8_lossy(&diff.stderr));
    assert_eq!(String::from_utf8_lossy(&diff.stdout).trim(), "//p:g");
    ws.write("p/leaf.txt", "leaf2\n");

    // 4. Edit dynamically read `crates/manifest.toml` WITHOUT updating `MODULE.bazel.lock`:
    //    default `index-skr1` MUST reject reuse (fails with forbid_bazel) and rebuild with real bazel!
    ws.write("crates/manifest.toml", "v2\n");
    let c2 = ws.commit_all("c2 dynamic manifest");
    let rejected = ws.run_delta(&[
        "index-skr1",
        "-w",
        ws.path().to_str().unwrap(),
        "--bazelPath",
        forbid_bazel.to_str().unwrap(),
        "--cache-dir",
        cache_dir.path().to_str().unwrap(),
        "--branch",
        "main",
    ]);
    assert!(
        !rejected.status.success(),
        "dynamic MODULE.bazel.lock recordedInput edit MUST reject reuse"
    );
    // Rebuild with real Bazel (`--lockfile_mode=off` avoids Bazel mutating `MODULE.bazel.lock`
    // in the working tree mid-index, which would otherwise trigger dirty-workspace refusal).
    let rebuilt = ws.run_delta(&[
        "index-skr1",
        "-w",
        ws.path().to_str().unwrap(),
        "--cache-dir",
        cache_dir.path().to_str().unwrap(),
        "--branch",
        "main",
        "--bazel-arg=--lockfile_mode=off",
    ]);
    assert!(rebuilt.status.success(), "{}", String::from_utf8_lossy(&rebuilt.stderr));
    let fresh_path = PathBuf::from(String::from_utf8_lossy(&rebuilt.stdout).trim());
    let fresh = bazel_delta::baseline::ReverseIndex::read_from_path(&fresh_path).unwrap().index;
    assert_eq!(fresh.baseline_sha(), c2, "rebuilt index must advance baseline_sha to C2");
}

/// Real-Bazel regression witness: multi-platform repos contain unreferenced `manual` targets
/// with impossible/foreign `exec_compatible_with` alongside explicitly queried `manual` suites
/// (`//... + //:matrix`). Default `index-skr1` must skip the unreferenced `manual` target and
/// still index the explicit `manual` suite's members.
#[test]
fn index_skr1_skips_incompatible_unreferenced_manual_targets_while_keeping_explicit_manual_suite() {
    if Command::new("bazel").arg("--version").output().is_err() {
        return;
    }
    let ws = TestWorkspace::new();
    let _guard = common::BazelShutdownGuard::new(ws.path());
    ws.write(
        "MODULE.bazel",
        "module(name = \"manual_compat\")\nbazel_dep(name = \"platforms\", version = \"1.0.0\")\n",
    );
    ws.write(
        "t.bzl",
        r##"def _t_impl(ctx):
    out = ctx.actions.declare_file(ctx.label.name + ".sh")
    ctx.actions.write(out, "#!/bin/sh\nexit 0\n", is_executable = True)
    return [DefaultInfo(executable = out)]
my_test = rule(implementation = _t_impl, test = True)
"##,
    );
    ws.write(
        "BUILD.bazel",
        r#"load(":t.bzl", "my_test")
genrule(name = "ok", outs = ["ok.txt"], cmd = "echo hi > $@")
genrule(
    name = "bad_manual",
    outs = ["bad.txt"],
    cmd = "echo bad > $@",
    exec_compatible_with = ["@platforms//os:windows", "@platforms//os:macos"],
    tags = ["manual"],
)
my_test(name = "manual_suite_member", tags = ["manual"])
test_suite(name = "matrix", tests = [":manual_suite_member"], tags = ["manual"])
"#,
    );
    ws.write(".gitignore", "bazel-*\nMODULE.bazel.lock\n");
    ws.commit_all("c0");

    let out_dir = TempDir::new().unwrap();
    let out_idx = out_dir.path().join("idx.tgr1");
    let out = ws.run_delta(&[
        "index-skr1",
        "-w",
        ws.path().to_str().unwrap(),
        "--query",
        "//... + //:matrix",
        "--bazel-arg=--lockfile_mode=off",
        "--output",
        out_idx.to_str().unwrap(),
    ]);
    assert!(
        out.status.success(),
        "default index-skr1 must succeed with incompatible manual targets:\n{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let rev = bazel_delta::baseline::ReverseIndex::read_from_path(&out_idx).unwrap();
    assert!(rev.index.target_id("//:ok").is_some());
    assert!(rev.index.target_id("//:manual_suite_member").is_some());
    assert!(rev.index.has_suite("//:matrix"));
}
