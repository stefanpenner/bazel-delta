#![forbid(unsafe_code)]
//! Bazel 8 & 9 label parsing and normalization.
//!
//! Handles:
//! - Main-repo labels: `//pkg:target`, `@//pkg:target`, `@@//pkg:target`
//! - Shorthand labels: `//pkg` -> `//pkg:pkg`
//! - Bzlmod canonical external repo labels: `@@rules_rust+//rust:defs.bzl`, `@@+ext+repo//pkg:target`
//! - Legacy/apparent external repo labels: `@repo//pkg:target`, `@repo~1.0//pkg:target`
//! - Converting main-repo source file labels to workspace-relative paths.

use std::borrow::Cow;
use std::path::{Path, PathBuf};

/// Spells a workspace path with `/` separators. Stored indexes and changed-file lookups must both
/// use this one spelling. A POSIX name that contains `\` can then match extra files, never fewer.
pub fn posix_path(p: &str) -> Cow<'_, str> {
    if p.contains('\\') { Cow::Owned(p.replace('\\', "/")) } else { Cow::Borrowed(p) }
}

/// Normalized components of a Bazel label.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct ParsedLabel<'a> {
    /// Repository name without leading `@` or `@@`. Empty string for the main repository.
    pub repo: &'a str,
    /// Package path without leading `//`. May be empty for the root package (`//:foo`).
    pub package: &'a str,
    /// Target name after `:`.
    pub name: &'a str,
}

impl<'a> ParsedLabel<'a> {
    /// Returns true if this label belongs to the main repository.
    #[inline]
    pub fn is_main_repo(&self) -> bool {
        self.repo.is_empty()
    }

    /// Converts a main-repo source file label into a workspace-relative path.
    /// Returns `None` for external repository labels.
    pub fn to_workspace_rel_path(&self) -> Option<PathBuf> {
        if !self.is_main_repo() {
            return None;
        }
        if self.package.is_empty() {
            Some(PathBuf::from(self.name))
        } else {
            let mut p = PathBuf::with_capacity(self.package.len() + 1 + self.name.len());
            p.push(self.package);
            p.push(self.name);
            Some(p)
        }
    }
}

/// Normalizes a Bazel label into canonical form:
/// - Strips `@//` and `@@//` prefixes for the main repo -> `//...`
/// - Expands `//a/b` shorthand to `//a/b:b`
pub fn normalize_label(raw: &str) -> Cow<'_, str> {
    let stripped = if let Some(rest) = raw.strip_prefix("@@//") {
        // Main repo canonical prefix in Bazel 8/9
        return normalize_main_repo(rest);
    } else if let Some(rest) = raw.strip_prefix("@//") {
        return normalize_main_repo(rest);
    } else {
        raw
    };

    if let Some(rest) = stripped.strip_prefix("//") {
        if rest.contains(':') {
            Cow::Borrowed(stripped)
        } else {
            normalize_main_repo(rest)
        }
    } else if let Some(idx) = stripped.find("//") {
        let pkg_and_target = &stripped[idx + 2..];
        if pkg_and_target.contains(':') {
            Cow::Borrowed(stripped)
        } else {
            let target = pkg_and_target.rsplit('/').next().unwrap_or(pkg_and_target);
            Cow::Owned(format!("{stripped}:{target}"))
        }
    } else {
        Cow::Borrowed(stripped)
    }
}

fn normalize_main_repo(rest: &str) -> Cow<'_, str> {
    if rest.contains(':') {
        Cow::Owned(format!("//{rest}"))
    } else {
        let target = rest.rsplit('/').next().unwrap_or(rest);
        Cow::Owned(format!("//{rest}:{target}"))
    }
}

/// Parses a Bazel label into `(repo, package, name)`.
pub fn parse_label(label: &str) -> Option<ParsedLabel<'_>> {
    let (repo, rest) = if let Some(after_at) = label.strip_prefix("@@") {
        let idx = after_at.find("//")?;
        (&after_at[..idx], &after_at[idx + 2..])
    } else if let Some(after_at) = label.strip_prefix('@') {
        let idx = after_at.find("//")?;
        (&after_at[..idx], &after_at[idx + 2..])
    } else if let Some(after_slashes) = label.strip_prefix("//") {
        ("", after_slashes)
    } else {
        return None;
    };

    let (package, name) = match rest.split_once(':') {
        Some((p, n)) => (p, n),
        None => {
            let n = rest.rsplit('/').next().unwrap_or(rest);
            (rest, n)
        }
    };

    Some(ParsedLabel {
        repo,
        package,
        name,
    })
}

/// Extracts the package path for a main-repo label (`//pkg:target` -> `Some("pkg")`).
pub fn package_of(label: &str) -> Option<&str> {
    let rest = label.strip_prefix("//")?;
    Some(rest.split_once(':').map_or(rest, |(pkg, _)| pkg))
}

/// Extracts the filesystem path from a Bazel `location` string (`/abs/BUILD.bazel:12:5`).
pub fn path_from_location(location: &str) -> Option<&Path> {
    // Bazel locations end with `:line:col`
    let without_col = location.rsplit_once(':')?.0;
    let without_line = without_col.rsplit_once(':')?.0;
    if without_line.is_empty() {
        None
    } else {
        Some(Path::new(without_line))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn normalizes_bazel_8_9_labels() {
        assert_eq!(normalize_label("@@//pkg:lib"), "//pkg:lib");
        assert_eq!(normalize_label("@//pkg:lib"), "//pkg:lib");
        assert_eq!(normalize_label("//pkg/sub"), "//pkg/sub:sub");
        assert_eq!(normalize_label("//:BUILD.bazel"), "//:BUILD.bazel");
        assert_eq!(
            normalize_label("@@rules_cc+//cc:defs.bzl"),
            "@@rules_cc+//cc:defs.bzl"
        );
        assert_eq!(
            normalize_label("@@+ext+my_repo//foo/bar"),
            "@@+ext+my_repo//foo/bar:bar"
        );
    }

    #[test]
    fn parses_labels_and_paths() {
        let p = parse_label("//a/b:c.rs").unwrap();
        assert!(p.is_main_repo());
        assert_eq!(p.package, "a/b");
        assert_eq!(p.name, "c.rs");
        assert_eq!(p.to_workspace_rel_path().unwrap(), PathBuf::from("a/b/c.rs"));

        let ext = parse_label("@@rules_rust+//rust:defs.bzl").unwrap();
        assert!(!ext.is_main_repo());
        assert_eq!(ext.repo, "rules_rust+");
        assert_eq!(ext.package, "rust");
        assert_eq!(ext.name, "defs.bzl");
        assert!(ext.to_workspace_rel_path().is_none());
    }

    #[test]
    fn parses_location_paths() {
        assert_eq!(
            path_from_location("/workspace/foo/BUILD.bazel:14:5"),
            Some(Path::new("/workspace/foo/BUILD.bazel"))
        );
    }
}
