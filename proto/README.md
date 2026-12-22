# Vendored Upstream Bazel Protobuf Schemas

These `.proto` files are verbatim, unmodified copies of Bazel's official query and analysis protobuf schemas.

## Upstream Provenance

- **Repository:** `https://github.com/bazelbuild/bazel`
- **Release Tag:** `9.3.3` (matches `.bazelversion`)
- **Commit SHA:** `b592da4fc035ac04d163aa8700b594793edadba5`
- **License:** Apache License, Version 2.0 (Copyright The Bazel Authors — see header in each `.proto` file)

| Vendored Path | Upstream Path | SHA-256 |
| --- | --- | --- |
| `proto/build.proto` | `src/main/protobuf/build.proto` | `5041f18adb0507f0d85ddb2c8ecf62d0cf148c8506dd4cdaff051a40cc4ecd96` |
| `proto/analysis_v2.proto` | `src/main/protobuf/analysis_v2.proto` | `2dc3deb978de08a4cd6b95b824b4c2d1801dbf945ab332877c419495b59e908c` |

## Hermetic Schema-Lock Enforcement

Both Cargo (`cargo test`) and Bazel (`bazel test //...`) builds remain 100% hermetic without requiring a host `protoc` binary at build time.

Instead, `tests/proto_schema_lock.rs` parses `proto/build.proto` and `proto/analysis_v2.proto` directly and mechanically verifies that:

1. Every `#[derive(..., Message)]` struct in `src/proto.rs` and `src/aquery.rs` maps to a real upstream message in `proto/build.proto` or `proto/analysis_v2.proto`.
2. Every field's name, tag number, wire type, repeated/singular cardinality, nested message target type, and proto2 unpacked repeated-numeric modifier (`packed = "false"`) matches the vendored `.proto` schema, and no reserved tag is used.
3. Every variant and integer value of `Target.Discriminator`, `Attribute.Discriminator`, `Attribute.Tristate`, and `FilesetEntry.SymlinkBehavior` in `src/proto.rs` matches `proto/build.proto` 1-to-1.
4. `src/graph.rs` uses typed `attribute::Discriminator` enum matching rather than raw magic discriminator integers.

## Updating

To refresh from a newer Bazel release:

```sh
BAZEL_COMMIT="<commit-sha>"
curl -fsSL "https://raw.githubusercontent.com/bazelbuild/bazel/${BAZEL_COMMIT}/src/main/protobuf/build.proto" -o proto/build.proto
curl -fsSL "https://raw.githubusercontent.com/bazelbuild/bazel/${BAZEL_COMMIT}/src/main/protobuf/analysis_v2.proto" -o proto/analysis_v2.proto
shasum -a 256 proto/build.proto proto/analysis_v2.proto
RUSTFLAGS="-D warnings" cargo test --test proto_schema_lock
```
