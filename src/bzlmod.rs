//! Granular per-repository external dependency digesting from Bazel 8 & 9 `MODULE.bazel.lock`.
//!
//! Instead of invalidating the entire workspace whenever `MODULE.bazel.lock` changes,
//! this module computes a deterministic BLAKE3 digest for each external repository
//! (both BCR modules and module-extension generated repos) so only targets that
//! transitively depend on a changed external repo are invalidated.

use std::fs;
use std::path::Path;

use rustc_hash::FxHashMap;
use serde_json::Value;

/// Per-repository BLAKE3 digests extracted from `MODULE.bazel.lock`.
#[derive(Debug, Clone, Default)]
pub struct BzlmodDigests {
    /// Maps canonical repo name or module name -> BLAKE3 digest of its lockfile spec.
    pub repo_digests: FxHashMap<String, [u8; 32]>,
}

impl BzlmodDigests {
    /// Parses `MODULE.bazel.lock` if present in `workspace_root`.
    /// Returns an empty map only if the lockfile does not exist; logs a warning on corrupt JSON.
    pub fn from_workspace(workspace_root: &Path) -> Self {
        let lock_path = workspace_root.join("MODULE.bazel.lock");
        match fs::read(&lock_path) {
            Ok(bytes) => Self::from_lockfile_bytes(&bytes),
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => Self::default(),
            Err(e) => {
                tracing::warn!(path = %lock_path.display(), error = %e, "failed to read MODULE.bazel.lock");
                Self::default()
            }
        }
    }

    /// Parses raw `MODULE.bazel.lock` JSON bytes into per-repo digests.
    pub fn from_lockfile_bytes(bytes: &[u8]) -> Self {
        let root = match serde_json::from_slice::<Value>(bytes) {
            Ok(v) => v,
            Err(e) => {
                tracing::warn!(error = %e, "failed to parse MODULE.bazel.lock JSON");
                return Self::default();
            }
        };
        let mut repo_digests = FxHashMap::default();

        // 1. Registry file hashes: URLs contain `/modules/<name>/<version>/...`.
        if let Some(reg) = root.get("registryFileHashes").and_then(Value::as_object) {
            let mut per_module: FxHashMap<String, Vec<(&str, &str)>> = FxHashMap::default();
            for (url, hash_val) in reg {
                if let Some(module_name) = extract_module_name_from_url(url) {
                    let h = hash_val.as_str().unwrap_or("");
                    per_module
                        .entry(module_name.to_owned())
                        .or_default()
                        .push((url.as_str(), h));
                }
            }
            for (module_name, mut entries) in per_module {
                entries.sort_unstable();
                let mut hasher = blake3::Hasher::new();
                hasher.update(b"BCR_MODULE\0");
                hasher.update(module_name.as_bytes());
                for (u, h) in entries {
                    hasher.update(b"\0");
                    hasher.update(u.as_bytes());
                    hasher.update(b"=");
                    hasher.update(h.as_bytes());
                }
                repo_digests.insert(module_name, *hasher.finalize().as_bytes());
            }
        }

        // 2. Module extensions: `moduleExtensions[ext_id][factors].generatedRepoSpecs[repo_name]`.
        if let Some(exts) = root.get("moduleExtensions").and_then(Value::as_object) {
            for (ext_id, factors_map) in exts {
                let Some(factors_obj) = factors_map.as_object() else {
                    continue;
                };
                for (factors_key, eval_val) in factors_obj {
                    let Some(specs) = eval_val
                        .get("generatedRepoSpecs")
                        .and_then(Value::as_object)
                    else {
                        continue;
                    };
                    for (repo_name, spec_val) in specs {
                        let canonical_json = serde_json::to_vec(spec_val).unwrap_or_default();
                        let mut hasher = blake3::Hasher::new();
                        hasher.update(b"EXT_REPO\0");
                        hasher.update(ext_id.as_bytes());
                        hasher.update(b"\0");
                        hasher.update(factors_key.as_bytes());
                        hasher.update(b"\0");
                        hasher.update(&canonical_json);
                        let digest = *hasher.finalize().as_bytes();
                        repo_digests.insert(repo_name.clone(), digest);
                    }
                }
            }
        }

        Self { repo_digests }
    }

    /// Looks up the digest for a canonical or apparent repository name
    /// (e.g. `rules_rust+`, `rules_rust+0.75.0`, `+crate+crates__serde-1.0.219`, `zig_sdk`).
    pub fn digest_for_repo(&self, repo: &str) -> Option<[u8; 32]> {
        if let Some(&d) = self.repo_digests.get(repo) {
            return Some(d);
        }
        // Canonical Bzlmod extension repo: `<mod>+<ext>+<repo_name>` -> try last `+` segment.
        if let Some((_, last)) = repo.rsplit_once('+') {
            if !last.is_empty() {
                if let Some(&d) = self.repo_digests.get(last) {
                    return Some(d);
                }
            }
        }
        // Canonical BCR module repo: `<module_name>+` or `<module_name>~<ver>` -> strip suffix.
        let base = repo.split(['+', '~']).next().unwrap_or(repo);
        if !base.is_empty() {
            if let Some(&d) = self.repo_digests.get(base) {
                return Some(d);
            }
        }
        None
    }

    /// Returns the sorted list of external repository names added, removed, or modified
    /// between `self` (base lockfile) and `other` (head lockfile).
    pub fn diff_changed_repos(&self, other: &BzlmodDigests) -> Vec<String> {
        let mut changed = Vec::new();
        for (repo, digest) in &self.repo_digests {
            if other.repo_digests.get(repo) != Some(digest) {
                changed.push(repo.clone());
            }
        }
        for repo in other.repo_digests.keys() {
            if !self.repo_digests.contains_key(repo) {
                changed.push(repo.clone());
            }
        }
        changed.sort_unstable();
        changed
    }
}

/// Above this threshold, Java's regex engine (`filter("a|b|...")`) and OS argv limits
/// degrade faster than streaming `deps(//...)` directly.
pub const MAX_PUSHDOWN_REPOS: usize = 200;

/// Builds a Bazel `rdeps(..., filter(..., deps(//...)))` pushdown expression for the exact
/// changed external repos so Bazel never serializes untouched external repositories.
/// Falls back to `deps(//...)` when `changed_repos.len() > MAX_PUSHDOWN_REPOS`.
pub fn build_external_pushdown_query(changed_repos: &[String], universe: &str) -> String {
    if changed_repos.len() > MAX_PUSHDOWN_REPOS {
        return "deps(//...)".to_string();
    }
    let escaped: Vec<String> = changed_repos
        .iter()
        .map(|r| escape_bazel_regex(r))
        .collect();
    let alternation = escaped.join("|");
    format!(
        "{universe} + rdeps(//..., filter(\"^@@([^/]*\\+)?({alternation})(~[^/]*)?//\", deps(//...)))"
    )
}

fn escape_bazel_regex(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 4);
    for ch in s.chars() {
        match ch {
            '.' | '+' | '*' | '?' | '(' | ')' | '[' | ']' | '{' | '}' | '^' | '$' | '|' | '\\' => {
                out.push('\\');
                out.push(ch);
            }
            _ => out.push(ch),
        }
    }
    out
}

fn extract_module_name_from_url(url: &str) -> Option<&str> {
    let idx = url.find("/modules/")?;
    let rest = &url[idx + "/modules/".len()..];
    let name = rest.split('/').next()?;
    if name.is_empty() { None } else { Some(name) }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parses_bcr_and_extension_repo_digests() {
        let lock = r#"{
            "lockFileVersion": 16,
            "registryFileHashes": {
                "https://bcr.bazel.build/modules/rules_rust/0.75.0/MODULE.bazel": "aaa111",
                "https://bcr.bazel.build/modules/rules_cc/0.2.29/MODULE.bazel": "bbb222"
            },
            "moduleExtensions": {
                "@@rules_rust+//crate_universe:extension.bzl%crate": {
                    "general": {
                        "generatedRepoSpecs": {
                            "crates__serde-1.0.219": { "bzlFile": "@@bazel_tools//tools/build_defs/repo:http.bzl", "attributes": { "sha256": "deadbeef" } },
                            "crates__tokio-1.40.0": { "bzlFile": "@@bazel_tools//tools/build_defs/repo:http.bzl", "attributes": { "sha256": "cafebabe" } }
                        }
                    }
                }
            }
        }"#;
        let d1 = BzlmodDigests::from_lockfile_bytes(lock.as_bytes());
        assert!(d1.digest_for_repo("rules_rust+").is_some());
        assert!(d1.digest_for_repo("rules_cc+").is_some());
        assert!(d1.digest_for_repo("+crate+crates__serde-1.0.219").is_some());

        // Bump only serde -> serde digest changes, tokio & rules_cc stay identical!
        let lock2 = lock.replace("deadbeef", "11112222");
        let d2 = BzlmodDigests::from_lockfile_bytes(lock2.as_bytes());
        assert_ne!(
            d1.digest_for_repo("+crate+crates__serde-1.0.219"),
            d2.digest_for_repo("+crate+crates__serde-1.0.219")
        );
        assert_eq!(
            d1.digest_for_repo("+crate+crates__tokio-1.40.0"),
            d2.digest_for_repo("+crate+crates__tokio-1.40.0")
        );
        assert_eq!(d1.digest_for_repo("rules_cc+"), d2.digest_for_repo("rules_cc+"));
    }
}
