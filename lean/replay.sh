#!/usr/bin/env bash
# Replay a dependency-closed export. Mathlib, Lake and local oleans are not used.
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd -P)
cd "$src"
export ELAN_TOOLCHAIN=$(cat lean-toolchain)
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-2}
unset LEAN_PATH LEAN_SRC_PATH
bin="$(lean --print-prefix)/bin"
version=$("$bin/lean" --version)
printf '%s\n' "$version"
case "$version" in *4.37.0-rc2*) ;; *) echo 'Unexpected Lean version' >&2; exit 2 ;; esac
case "${1:-}" in
  '') kernels=(leanchecker) ;;
  --all) kernels=(leanchecker leanchecker-paranoid nanoda_bin con-ron con-leche lean4lean) ;;
  *) kernels=("$@") ;;
esac
work=$(mktemp -d "${TMPDIR:-/tmp}/reinhardt16-replay.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
cd "$work"
proof=reinhardt16.ndjson
gzip -dc "$src/$proof.gz" > "$proof"
python3 -I -S "$src/inspect_export.py" "$proof"
for name in "${kernels[@]}"; do
  echo "Running $name"
  case "$name" in
    leanchecker|leanchecker-paranoid) "$bin/$name" --from-export "$proof" ;;
    nanoda_bin) "$bin/$name" "$src/nanoda.json" < "$proof" ;;
    lean4lean) "$bin/$name" --import "$proof" ;;
    con-ron|con-leche) "$bin/$name" "$proof" ;;
    *) printf 'Unknown checker %s\n' "$name" >&2; exit 2 ;;
  esac
  echo "PASS $name"
done
