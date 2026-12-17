//! Shared RAII cleanup helper for temporary Bazel workspaces in integration tests.
//!
//! Guarantees every Bazel JVM server spawned against a `TempDir` workspace is cleanly
//! shut down before `TempDir` removes the workspace (even on test panic), and bounds
//! idle lifetime via `.bazelrc` (`--max_idle_secs=15 --shutdown_on_low_sys_mem`) so
//! even a hard `SIGKILL` never leaves 3-hour zombie Bazel JVMs behind.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

pub struct BazelShutdownGuard {
    ws: PathBuf,
}

impl BazelShutdownGuard {
    /// Arm shutdown-on-drop for `ws` (must be declared AFTER the owning `TempDir` so
    /// Rust drops this guard and runs `bazel shutdown` before `TempDir` deletes `ws`).
    /// Also writes a minimal `.bazelrc` if none exists so even `SIGKILL`ed runs exit in 15s.
    pub fn new(ws: impl AsRef<Path>) -> Self {
        let ws = ws.as_ref().to_path_buf();
        let rc = ws.join(".bazelrc");
        if !rc.exists() {
            let _ = fs::create_dir_all(&ws);
            let _ = fs::write(
                &rc,
                "startup --max_idle_secs=15\nstartup --shutdown_on_low_sys_mem\n",
            );
        }
        Self { ws }
    }
}

impl Drop for BazelShutdownGuard {
    fn drop(&mut self) {
        if self.ws.exists() {
            let _ = Command::new("bazel")
                .current_dir(&self.ws)
                .arg("shutdown")
                .output();
        }
    }
}
