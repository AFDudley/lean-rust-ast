#!/usr/bin/env bash
set -euo pipefail

repo_root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
tmp_dir="$(mktemp -d)"
trap 'rm -rf "$tmp_dir"' EXIT

(cd "$repo_root" && lake exe hello_module) > "$tmp_dir/hello_module.rs"
rustc --crate-type lib --edition 2021 -D warnings \
  -o "$tmp_dir/libhello_module.rlib" "$tmp_dir/hello_module.rs"
echo "PASS [rustc compile]: hello_module compiled cleanly with rustc -D warnings"
