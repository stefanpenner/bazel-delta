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
    /// Digest of all top-level lockfile fields outside `registryFileHashes` and
    /// `moduleExtensions` (e.g. `lockFileVersion`, `selectedYankedVersions`, `facts`,
    /// `recordedFileInputs`, `envVariables`). Any change forces a fail-closed fallback.
    pub global_digest: [u8; 32],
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
                let mut h = blake3::Hasher::new();
                h.update(b"BZLMOD_READ_ERR\0");
                h.update(e.to_string().as_bytes());
                Self {
                    repo_digests: FxHashMap::default(),
                    global_digest: *h.finalize().as_bytes(),
                }
            }
        }
    }

    /// Parses raw `MODULE.bazel.lock` JSON bytes into per-repo digests (fail-closed variant).
    pub fn try_from_lockfile_bytes(bytes: &[u8]) -> anyhow::Result<Self> {
        let root = serde_json::from_slice::<Value>(bytes)
            .map_err(|e| anyhow::anyhow!("failed to parse MODULE.bazel.lock JSON: {e}"))?;
        let Some(root_obj) = root.as_object() else {
            anyhow::bail!("MODULE.bazel.lock root is not a JSON object");
        };

        // Hash all top-level keys outside `registryFileHashes` and `moduleExtensions`
        // so changes to `lockFileVersion`, `selectedYankedVersions`, `facts`, etc. never fail open.
        let mut global_hasher = blake3::Hasher::new();
        global_hasher.update(b"BZLMOD_GLOBAL\0");
        let mut other_keys: Vec<&String> = root_obj
            .keys()
            .filter(|k| k.as_str() != "registryFileHashes" && k.as_str() != "moduleExtensions")
            .collect();
        other_keys.sort_unstable();
        for k in other_keys {
            global_hasher.update(k.as_bytes());
            global_hasher.update(b"=");
            let canonical = serde_json::to_vec(&root_obj[k]).unwrap_or_default();
            global_hasher.update(&canonical);
            global_hasher.update(b"\0");
        }
        let global_digest = *global_hasher.finalize().as_bytes();

        // Collect all chunks per repo name so multiple OS/arch factors or extensions sharing
        // the same apparent `repo_name` NEVER overwrite each other.
        let mut per_repo_chunks: FxHashMap<String, Vec<Vec<u8>>> = FxHashMap::default();

        // 1. Registry file hashes: URLs contain `/modules/<name>/<version>/...`.
        if let Some(reg_val) = root_obj.get("registryFileHashes") {
            let Some(reg) = reg_val.as_object() else {
                anyhow::bail!("MODULE.bazel.lock `registryFileHashes` is not a JSON object");
            };
            let mut per_module: FxHashMap<String, Vec<(&str, &str)>> = FxHashMap::default();
            for (url, hash_val) in reg {
                let h = match hash_val {
                    Value::String(s) => s.as_str(),
                    Value::Null => "<null>",
                    _ => anyhow::bail!(
                        "MODULE.bazel.lock `registryFileHashes[{url}]` has unsupported non-string type"
                    ),
                };
                if let Some(module_name) = extract_module_name_from_url(url) {
                    per_module
                        .entry(module_name.to_owned())
                        .or_default()
                        .push((url.as_str(), h));
                } else {
                    // Unrecognized URL format -> fold into global digest so it fails closed!
                    global_hasher.update(b"UNMAPPED_REG_URL\0");
                    global_hasher.update(url.as_bytes());
                    global_hasher.update(b"=");
                    global_hasher.update(h.as_bytes());
                    global_hasher.update(b"\0");
                }
            }
            for (module_name, mut entries) in per_module {
                entries.sort_unstable();
                let mut buf = Vec::new();
                buf.extend_from_slice(b"BCR_MODULE\0");
                buf.extend_from_slice(module_name.as_bytes());
                for (u, h) in entries {
                    buf.push(0);
                    buf.extend_from_slice(u.as_bytes());
                    buf.push(b'=');
                    buf.extend_from_slice(h.as_bytes());
                }
                per_repo_chunks.entry(module_name).or_default().push(buf);
            }
        }

        // 2. Module extensions: `moduleExtensions[ext_id][factors].generatedRepoSpecs[repo_name]`.
        if let Some(exts_val) = root_obj.get("moduleExtensions") {
            let Some(exts) = exts_val.as_object() else {
                anyhow::bail!("MODULE.bazel.lock `moduleExtensions` is not a JSON object");
            };
            for (ext_id, factors_map) in exts {
                let Some(factors_obj) = factors_map.as_object() else {
                    anyhow::bail!(
                        "MODULE.bazel.lock `moduleExtensions[{ext_id}]` is not a JSON object"
                    );
                };
                for (factors_key, eval_val) in factors_obj {
                    let Some(eval_obj) = eval_val.as_object() else {
                        anyhow::bail!(
                            "MODULE.bazel.lock `moduleExtensions[{ext_id}][{factors_key}]` is not a JSON object"
                        );
                    };
                    // Also fold non-`generatedRepoSpecs` extension fields (e.g. `recordedFileInputs`,
                    // `envVariables`, `moduleExtensionMetadata`) into global digest so they never fail open.
                    let mut extra_eval_keys: Vec<&String> = eval_obj
                        .keys()
                        .filter(|k| k.as_str() != "generatedRepoSpecs")
                        .collect();
                    extra_eval_keys.sort_unstable();
                    for ek in extra_eval_keys {
                        global_hasher.update(b"EXT_META\0");
                        global_hasher.update(ext_id.as_bytes());
                        global_hasher.update(b"\0");
                        global_hasher.update(factors_key.as_bytes());
                        global_hasher.update(b"\0");
                        global_hasher.update(ek.as_bytes());
                        global_hasher.update(b"=");
                        global_hasher.update(
                            &serde_json::to_vec(&eval_obj[ek]).unwrap_or_default(),
                        );
                        global_hasher.update(b"\0");
                    }
                    let Some(specs_val) = eval_obj.get("generatedRepoSpecs") else {
                        continue;
                    };
                    let Some(specs) = specs_val.as_object() else {
                        anyhow::bail!(
                            "MODULE.bazel.lock `generatedRepoSpecs` under `{ext_id}` is not a JSON object"
                        );
                    };
                    for (repo_name, spec_val) in specs {
                        let canonical_json = serde_json::to_vec(spec_val).unwrap_or_default();
                        let mut buf = Vec::with_capacity(
                            16 + ext_id.len() + factors_key.len() + canonical_json.len(),
                        );
                        buf.extend_from_slice(b"EXT_REPO\0");
                        buf.extend_from_slice(ext_id.as_bytes());
                        buf.push(0);
                        buf.extend_from_slice(factors_key.as_bytes());
                        buf.push(0);
                        buf.extend_from_slice(&canonical_json);
                        per_repo_chunks
                            .entry(repo_name.clone())
                            .or_default()
                            .push(buf);
                    }
                }
            }
        }

        let final_global_digest = *global_hasher.finalize().as_bytes();
        let _ = global_digest;

        let mut repo_digests = FxHashMap::default();
        for (repo_name, mut chunks) in per_repo_chunks {
            chunks.sort_unstable();
            let mut hasher = blake3::Hasher::new();
            for chunk in chunks {
                hasher.update(&(chunk.len() as u64).to_le_bytes());
                hasher.update(&chunk);
            }
            repo_digests.insert(repo_name, *hasher.finalize().as_bytes());
        }

        Ok(Self {
            repo_digests,
            global_digest: final_global_digest,
        })
    }

    /// Parses raw `MODULE.bazel.lock` JSON bytes into per-repo digests.
    /// On malformed JSON, folds the raw bytes into `global_digest` so distinct corrupt
    /// lockfiles never alias as unchanged `[0; 32]`.
    pub fn from_lockfile_bytes(bytes: &[u8]) -> Self {
        match Self::try_from_lockfile_bytes(bytes) {
            Ok(d) => d,
            Err(e) => {
                tracing::warn!(error = %e, "failed to parse MODULE.bazel.lock JSON");
                let mut h = blake3::Hasher::new();
                h.update(b"BZLMOD_CORRUPT\0");
                h.update(bytes);
                Self {
                    repo_digests: FxHashMap::default(),
                    global_digest: *h.finalize().as_bytes(),
                }
            }
        }
    }

    /// Strict diff: returns `None` if global/unparsed lockfile metadata changed (requiring
    /// a fail-closed fallback), or `Some(sorted_changed_repos)` if only per-repo specs changed.
    pub fn diff_changed_repos_strict(&self, other: &BzlmodDigests) -> Option<Vec<String>> {
        if self.global_digest != other.global_digest {
            return None;
        }
        Some(self.diff_changed_repos(other))
    }

    /// Looks up the combined digest for all applicable repository identities matching `repo`
    /// (e.g. `rules_rust+`, `m++ext+foo` folds both `m` and `foo` when present).
    pub fn digest_for_repo(&self, repo: &str) -> Option<[u8; 32]> {
        let mut matched: Vec<(&str, [u8; 32])> = Vec::new();
        if let Some(&d) = self.repo_digests.get(repo) {
            matched.push((repo, d));
        }
        if let Some(base) = repo.split(['+', '~']).next()
            && !base.is_empty()
            && base != repo
            && let Some(&d) = self.repo_digests.get(base)
        {
            matched.push((base, d));
        }
        if let Some((_, last)) = repo.rsplit_once(['+', '~'])
            && !last.is_empty()
            && last != repo
            && !matched.iter().any(|(k, _)| *k == last)
            && let Some(&d) = self.repo_digests.get(last)
        {
            matched.push((last, d));
        }
        // Catch any other suffix-boundary key (e.g. `+ext+foo`) via canonical TCB matcher.
        for (k, &d) in &self.repo_digests {
            if !matched.iter().any(|(mk, _)| *mk == k.as_str())
                && crate::tcb::ext_repo_matches(repo, k)
            {
                matched.push((k.as_str(), d));
            }
        }
        match matched.len() {
            0 => None,
            1 => Some(matched[0].1),
            _ => {
                matched.sort_unstable_by(|a, b| a.0.cmp(b.0));
                let mut h = blake3::Hasher::new();
                h.update(b"REPO_MULTI\0");
                for (k, d) in matched {
                    h.update(&(k.len() as u64).to_le_bytes());
                    h.update(k.as_bytes());
                    h.update(&d);
                }
                Some(*h.finalize().as_bytes())
            }
        }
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
    let regex = crate::tcb::build_external_pushdown_regex(changed_repos);
    format!("{universe} + rdeps(//..., filter(\"{regex}\", deps(//...)))")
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

    #[test]
    fn preserves_multiple_extension_factors_and_detects_global_lockfile_changes() {
        let lock_a = r#"{
            "lockFileVersion": 16,
            "moduleExtensions": {
                "@@ext//:ext.bzl%tool": {
                    "os:linux": {
                        "generatedRepoSpecs": {
                            "my_sdk": { "attributes": { "sha256": "linux_v1" } }
                        }
                    },
                    "os:macos": {
                        "generatedRepoSpecs": {
                            "my_sdk": { "attributes": { "sha256": "macos_v1" } }
                        }
                    }
                }
            }
        }"#;
        // Change ONLY the FIRST factor (`os:linux`) while `os:macos` stays identical!
        let lock_b = lock_a.replace("linux_v1", "linux_v2");
        let da = BzlmodDigests::try_from_lockfile_bytes(lock_a.as_bytes()).unwrap();
        let db = BzlmodDigests::try_from_lockfile_bytes(lock_b.as_bytes()).unwrap();
        assert_eq!(
            da.diff_changed_repos_strict(&db),
            Some(vec!["my_sdk".to_string()]),
            "changing earlier OS factor must not be overwritten by later factor"
        );

        // Change top-level `lockFileVersion` -> strict diff MUST return `None` (fail closed!).
        let lock_c = lock_a.replace("16", "17");
        let dc = BzlmodDigests::try_from_lockfile_bytes(lock_c.as_bytes()).unwrap();
        assert_eq!(da.diff_changed_repos_strict(&dc), None);
    }
}
