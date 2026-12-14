#!/usr/bin/env bash
set -euo pipefail

# Example: platform-aware cquery target determination for Linux, macOS, and Windows.
# Only targets whose active `select()` branch changed for a given platform are invalidated.

PLATFORMS=(
  "//:linux_x86_64"
  "//:macos_arm64"
  "//:windows_x86_64"
)

for plat in "${PLATFORMS[@]}"; do
  slug=$(echo "$plat" | tr '/:' '__')
  echo "=== Hashing configured graph for $plat ==="
  bazel-delta generate-hashes "snap_${slug}.bdlt" \
    --cquery \
    --platforms="$plat" \
    --universe-scope="//..." \
    --cache=".bazel-delta-cache" \
    -q "//..."
done
