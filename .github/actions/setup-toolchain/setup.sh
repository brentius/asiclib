#!/usr/bin/env bash
# Runs every install in the background with its own log, then fails if any of them failed.
# A missing tool makes tests skip instead of fail, so the end of this script checks for each one.
set -euo pipefail

suite_dir="$RUNNER_TEMP/oss-cad-suite"
log_dir="$(mktemp -d)"

fetch() { curl -sSfL --retry 3 --retry-connrefused "$1"; }

install_suite() {
  local tag="$SUITE"
  if [ -z "$tag" ]; then
    tag="$(gh release view --repo YosysHQ/oss-cad-suite-build --json tagName --jq .tagName)"
  fi
  echo "OSS CAD Suite $tag"
  mkdir -p "$suite_dir"
  # Skips over 1 GB that ASIClib never runs: FPGA place-and-route, GUIs, GHDL and bundled Pythons.
  fetch "https://github.com/YosysHQ/oss-cad-suite-build/releases/download/$tag/oss-cad-suite-linux-x64-${tag//-/}.tgz" \
    | tar xz --strip-components=1 -C "$suite_dir" \
        --exclude='oss-cad-suite/share/nextpnr' \
        --exclude='oss-cad-suite/share/icebox' \
        --exclude='oss-cad-suite/share/trellis' \
        --exclude='oss-cad-suite/libexec/nextpnr-*' \
        --exclude='oss-cad-suite/libexec/prjoxide' \
        --exclude='oss-cad-suite/libexec/surfer' \
        --exclude='oss-cad-suite/lib/python*' \
        --exclude='oss-cad-suite/lib/libLLVM*' \
        --exclude='oss-cad-suite/lib/libgallium*' \
        --exclude='oss-cad-suite/lib/ghdl' \
        --exclude='oss-cad-suite/lib/libghdl*' \
        --exclude='oss-cad-suite/examples'
}

install_elan() {
  fetch https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh \
    | sh -s -- -y --default-toolchain none
}

# The archive elan would download, unpacked into the directory elan would unpack it to.
install_lean() {
  local toolchain version dir
  toolchain="$(tr -d '[:space:]' < lean-toolchain)"
  if [[ ! "$toolchain" =~ ^leanprover/lean4:v[0-9]+\.[0-9]+\.[0-9]+(-rc[0-9]+)?$ ]]; then
    echo "not a Lean release, leaving it to elan: $toolchain"
    return
  fi
  version="${toolchain#leanprover/lean4:v}"
  dir="$HOME/.elan/toolchains/leanprover--lean4---v$version"
  mkdir -p "$dir"
  fetch "https://github.com/leanprover/lean4/releases/download/v$version/lean-$version-linux.tar.zst" \
    | tar x --zstd --strip-components=1 -C "$dir"
}

install_asiclib() { python -m pip install -e ".[$EXTRAS]"; }

names=() pids=()
start() {
  names+=("$1")
  ( SECONDS=0; trap 'echo "took ${SECONDS}s"' EXIT; "$1" ) > "$log_dir/$1" 2>&1 &
  pids+=("$!")
}

start install_suite
start install_elan
start install_lean
if [ -n "$EXTRAS" ]; then start install_asiclib; fi

failed=0
for i in "${!pids[@]}"; do
  status=0
  wait "${pids[$i]}" || status=$?
  echo "::group::${names[$i]} (exit $status, $(tail -n 1 "$log_dir/${names[$i]}"))"
  cat "$log_dir/${names[$i]}"
  echo "::endgroup::"
  if [ "$status" -ne 0 ]; then
    echo "::error::${names[$i]} failed with exit code $status"
    failed=1
  fi
done
[ "$failed" -eq 0 ] || exit 1

export PATH="$HOME/.elan/bin:$suite_dir/bin:$PATH"
printf '%s\n' "$suite_dir/bin" "$HOME/.elan/bin" >> "$GITHUB_PATH"
for tool in yosys iverilog vvp pono btormc yosys-abc bitwuzla z3 yices-smt2 lake; do
  if ! command -v "$tool"; then
    echo "::error::$tool is missing after the install"
    exit 1
  fi
done
yosys -V
lean --version
