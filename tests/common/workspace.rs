//! Real Git workspace driver & scripted fake-Bazel fault-injection harness.

#![allow(dead_code)]

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

use tempfile::TempDir;

/// Managed temporary Git workspace for system/lifecycle Nemesis tests.
pub struct TestWorkspace {
    pub dir: TempDir,
}

impl TestWorkspace {
    pub fn new() -> Self {
        let dir = TempDir::new().expect("tempdir");
        let ws = Self { dir };
        ws.git(&["init", "-b", "main"]);
        ws.git(&["config", "user.email", "nemesis@bazel-delta.local"]);
        ws.git(&["config", "user.name", "Nemesis"]);
        ws
    }

    pub fn path(&self) -> &Path {
        self.dir.path()
    }

    pub fn write(&self, rel: &str, content: &str) {
        let p = self.path().join(rel);
        if let Some(parent) = p.parent() {
            fs::create_dir_all(parent).unwrap();
        }
        fs::write(p, content).unwrap();
    }

    pub fn write_bytes(&self, rel: &str, content: &[u8]) {
        let p = self.path().join(rel);
        if let Some(parent) = p.parent() {
            fs::create_dir_all(parent).unwrap();
        }
        fs::write(p, content).unwrap();
    }

    pub fn remove(&self, rel: &str) {
        let p = self.path().join(rel);
        if p.is_dir() && !p.is_symlink() {
            fs::remove_dir_all(p).unwrap();
        } else if p.exists() || p.is_symlink() {
            fs::remove_file(p).unwrap();
        }
    }

    #[cfg(unix)]
    pub fn symlink(&self, target: &str, link_rel: &str) {
        let p = self.path().join(link_rel);
        if let Some(parent) = p.parent() {
            fs::create_dir_all(parent).unwrap();
        }
        if p.exists() || p.is_symlink() {
            fs::remove_file(&p).unwrap();
        }
        std::os::unix::fs::symlink(target, p).unwrap();
    }

    pub fn git(&self, args: &[&str]) -> String {
        let out = Command::new("git")
            .current_dir(self.path())
            .args(["-c", "commit.gpgsign=false"])
            .args(args)
            .output()
            .expect("git spawn");
        assert!(
            out.status.success(),
            "git {args:?} failed:\nstdout={}\nstderr={}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        String::from_utf8_lossy(&out.stdout).trim().to_string()
    }

    pub fn commit_all(&self, msg: &str) -> String {
        self.git(&["add", "-A"]);
        self.git(&["commit", "-q", "--allow-empty", "-m", msg]);
        self.git(&["rev-parse", "HEAD"])
    }

    pub fn delta_bin() -> String {
        option_env!("CARGO_BIN_EXE_bazel-delta")
            .map(str::to_string)
            .or_else(|| std::env::var("CARGO_BIN_EXE_bazel-delta").ok())
            .expect("CARGO_BIN_EXE_bazel-delta must be set")
    }

    pub fn run_delta(&self, args: &[&str]) -> Output {
        Command::new(Self::delta_bin())
            .args(args)
            .output()
            .expect("spawn bazel-delta")
    }

    pub fn run_delta_with_stdin(&self, args: &[&str], stdin_bytes: &[u8]) -> Output {
        use std::io::Write;
        let mut child = Command::new(Self::delta_bin())
            .args(args)
            .stdin(std::process::Stdio::piped())
            .stdout(std::process::Stdio::piped())
            .stderr(std::process::Stdio::piped())
            .spawn()
            .expect("spawn bazel-delta");
        child
            .stdin
            .as_mut()
            .unwrap()
            .write_all(stdin_bytes)
            .unwrap();
        child.wait_with_output().unwrap()
    }
}

/// One scripted response for the fake Bazel binary invoked via `--bazelPath`.
#[derive(Debug, Clone)]
pub struct FakeBazelResponse {
    pub exit_code: i32,
    pub stdout_bytes: Vec<u8>,
    pub stderr_bytes: Vec<u8>,
}

/// Writes an executable fake-Bazel script that serves sequential `FakeBazelResponse` items,
/// recording invocation count and exact argv in `state_dir`.
#[cfg(unix)]
pub struct ScriptedBazel {
    pub bin_path: PathBuf,
    pub state_dir: PathBuf,
}

#[cfg(unix)]
impl ScriptedBazel {
    pub fn create(parent: &Path, responses: &[FakeBazelResponse]) -> Self {
        use std::os::unix::fs::PermissionsExt;

        let state_dir = parent.join("fake_bazel_state");
        fs::create_dir_all(&state_dir).unwrap();
        fs::write(state_dir.join("counter"), "0").unwrap();
        for (i, r) in responses.iter().enumerate() {
            fs::write(state_dir.join(format!("out_{i}.bin")), &r.stdout_bytes).unwrap();
            fs::write(state_dir.join(format!("err_{i}.bin")), &r.stderr_bytes).unwrap();
            fs::write(
                state_dir.join(format!("code_{i}.txt")),
                r.exit_code.to_string(),
            )
            .unwrap();
        }

        let bin_path = parent.join("fake-bazel.sh");
        let script = format!(
            r#"#!/bin/sh
STATE="{state}"
IDX=$(cat "$STATE/counter")
NEXT=$((IDX + 1))
echo "$NEXT" > "$STATE/counter"
printf '%s\n' "$*" >> "$STATE/invocations.log"
if [ ! -f "$STATE/code_$IDX.txt" ]; then
  echo "fake-bazel: unexpected invocation #$IDX ($*)" >&2
  exit 99
fi
cat "$STATE/err_$IDX.bin" >&2
cat "$STATE/out_$IDX.bin"
CODE=$(cat "$STATE/code_$IDX.txt")
exit "$CODE"
"#,
            state = state_dir.display()
        );
        fs::write(&bin_path, script).unwrap();
        fs::set_permissions(&bin_path, fs::Permissions::from_mode(0o755)).unwrap();
        Self {
            bin_path,
            state_dir,
        }
    }

    pub fn invocation_count(&self) -> usize {
        fs::read_to_string(self.state_dir.join("counter"))
            .ok()
            .and_then(|s| s.trim().parse().ok())
            .unwrap_or(0)
    }
}
