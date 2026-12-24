#![forbid(unsafe_code)]
//! Lightweight, dependency-free path glob matcher supporting `*`, `?`, and `**`.

/// Returns `true` if workspace-relative `path` matches `pattern`.
///
/// Supported wildcards:
/// - `*` matches zero or more characters within a single path segment (never `/`).
/// - `?` matches any single character within a single path segment (never `/`).
/// - `**` matches zero or more path segments (including crossing `/`).
pub fn matches_glob(pattern: &str, path: &str) -> bool {
    let pat = crate::label::posix_path(pattern);
    let p = crate::label::posix_path(path);
    let pat_segs: Vec<&str> = pat.split('/').collect();
    let path_segs: Vec<&str> = p.split('/').collect();
    match_segments(&pat_segs, &path_segs)
}

fn match_segments(pat: &[&str], path: &[&str]) -> bool {
    let (mut pi, mut si) = (0usize, 0usize);
    let mut star_pi: Option<usize> = None;
    let mut star_si: usize = 0;

    while si < path.len() {
        if pi < pat.len() && pat[pi] == "**" {
            star_pi = Some(pi);
            star_si = si;
            pi += 1;
        } else if pi < pat.len() && match_segment(pat[pi], path[si]) {
            pi += 1;
            si += 1;
        } else if let Some(sp) = star_pi {
            pi = sp + 1;
            star_si += 1;
            si = star_si;
        } else {
            return false;
        }
    }
    while pi < pat.len() && pat[pi] == "**" {
        pi += 1;
    }
    pi == pat.len()
}

fn match_segment(pat: &str, seg: &str) -> bool {
    let p: Vec<char> = pat.chars().collect();
    let s: Vec<char> = seg.chars().collect();
    let (mut pi, mut si) = (0usize, 0usize);
    let mut star_pi: Option<usize> = None;
    let mut star_si: usize = 0;

    while si < s.len() {
        if pi < p.len() && (p[pi] == '?' || p[pi] == s[si]) {
            pi += 1;
            si += 1;
        } else if pi < p.len() && p[pi] == '*' {
            star_pi = Some(pi);
            star_si = si;
            pi += 1;
        } else if let Some(sp) = star_pi {
            pi = sp + 1;
            star_si += 1;
            si = star_si;
        } else {
            return false;
        }
    }
    while pi < p.len() && p[pi] == '*' {
        pi += 1;
    }
    pi == p.len()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn exact_and_single_segment_wildcards() {
        assert!(matches_glob("MODULE.bazel", "MODULE.bazel"));
        assert!(!matches_glob("MODULE.bazel", "sub/MODULE.bazel"));
        assert!(matches_glob(".bazelrc", ".bazelrc"));
        assert!(matches_glob("*.bzl", "defs.bzl"));
        assert!(!matches_glob("*.bzl", "dir/defs.bzl"));
        assert!(matches_glob("a/?/c.rs", "a/b/c.rs"));
        assert!(!matches_glob("a/?/c.rs", "a/bc/c.rs"));
    }

    #[test]
    fn globstar_patterns() {
        assert!(matches_glob("rbe/**", "rbe/verify.sh"));
        assert!(matches_glob("rbe/**", "rbe/a/b/c.bzl"));
        assert!(!matches_glob("rbe/**", "other/verify.sh"));
        assert!(matches_glob("**/BUILD.bazel", "BUILD.bazel"));
        assert!(matches_glob("**/BUILD.bazel", "a/BUILD.bazel"));
        assert!(matches_glob("**/BUILD.bazel", "a/b/BUILD.bazel"));
        assert!(matches_glob("rbe/**/*.bzl", "rbe/defs.bzl"));
        assert!(matches_glob("rbe/**/*.bzl", "rbe/sub/defs.bzl"));
        assert!(!matches_glob("rbe/**/*.bzl", "rbe/sub/defs.rs"));
        // Trailing `**` / `*` matching zero remaining segments/chars + multi-star backtracking.
        assert!(matches_glob("rbe/**", "rbe"));
        assert!(matches_glob("rbe/**/**", "rbe"));
        assert!(matches_glob("a/**/b/**/c", "a/x/b/y/b/z/c"));
        assert!(!matches_glob("a/**/b/**/c", "a/x/b/y/b/z/d"));
        assert!(matches_glob("foo*", "foo"));
        assert!(matches_glob("foo**", "foo"));
        assert!(matches_glob("a*b*c", "axbxbxc"));
        assert!(!matches_glob("a*b*c", "axbxbxd"));
        // Backtracking when `star_pi` is at index > 1 (distinguishes `sp + 1` from `sp * 1`).
        assert!(!matches_glob("x/y/**/z", "x/y/a/b"));
        assert!(!matches_glob("ab*c", "abxy"));
    }
}
