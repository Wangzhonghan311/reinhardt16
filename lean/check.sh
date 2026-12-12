#!/usr/bin/env bash
# Rebuild from source against a read-only, already built Mathlib package tree.
# Usage: bash lean/check.sh /path/to/.lake/packages [new-export.ndjson]
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd -P)
packages=${1:-${MATHLIB_PACKAGES:-"$src/.lake/packages"}}
output=${2:-}
if [[ ! -d "$packages/mathlib/.lake/build/lib/lean" ]]; then
  printf 'Expected a prebuilt .lake/packages tree. See lean/README.md.\n' >&2
  exit 2
fi
packages=$(cd "$packages" && pwd -P)
if [[ -n "$output" ]]; then
  if [[ -e "$output" || -L "$output" ]]; then
    printf 'Choose a new file for the optional export.\n' >&2
    exit 2
  fi
  case "$output" in /*) ;; *) output="$PWD/$output" ;; esac
fi
work=$(mktemp -d "${TMPDIR:-/tmp}/reinhardt16-build.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
work=$(cd "$work" && pwd -P)
cd "$src"
export ELAN_TOOLCHAIN=$(cat lean-toolchain)
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-2}
export LEAN_PATH="$work"
unset LEAN_SRC_PATH
bin="$(lean --print-prefix)/bin"
version=$("$bin/lean" --version)
printf '%s\n' "$version"
case "$version" in *4.37.0-rc2*) ;; *) echo 'Unexpected Lean version' >&2; exit 2 ;; esac

while read -r name expected; do
  d="$packages/$name"
  if [[ ! -d "$d/.lake/build/lib/lean" ]]; then
    printf 'No built modules for %s. Omitting this search path.\n' "$name"
    continue
  fi
  if [[ -e "$d/.git" ]] && command -v git >/dev/null; then
    actual=$(GIT_OPTIONAL_LOCKS=0 git -C "$d" rev-parse HEAD)
    if [[ "$actual" != "$expected" ]]; then
      printf 'Unexpected revision of %s at %s\n' "$name" "$actual" >&2
      exit 2
    fi
    printf 'Dependency %s %s\n' "$name" "$actual"
  else
    printf 'No Git metadata for %s. Revision unchecked.\n' "$name"
  fi
  export LEAN_PATH="$LEAN_PATH:$d/.lake/build/lib/lean"
done < dependencies.txt

modules=(WordCheck Grid Radial Closure Signs Polar Root Reference Frame Strip ToPolar
  Polygon Angles Congruence Upper ReferenceEdges Feasibility BinganeAudet Global
  Support Strict Vertices Statement)
for name in "${modules[@]}"; do
  printf 'Checking %s\n' "$name"
  "$bin/lean" -DwarningAsError=true -o "$work/$name.olean" "$name.lean"
done

printf 'import Statement\n' > "$work/Inspect.lean"
targets=()
while read -r thm; do
  targets+=("$thm")
  printf '#check %s\n#print axioms %s\n' "$thm" "$thm" >> "$work/Inspect.lean"
done < targets.txt
"$bin/lean" -DwarningAsError=true "$work/Inspect.lean" | tee "$work/inspection.txt"
for name in "${targets[@]}"; do
  grep -Fqx "'$name' depends on axioms: [propext, Classical.choice, Quot.sound]" \
    "$work/inspection.txt" || { printf 'Check axiom inventory for %s\n' "$name" >&2; exit 1; }
done
printf 'PASS. All %s modules rebuilt from source. Axiom lists checked.\n' "${#modules[@]}"
if [[ -n "$output" ]]; then
  "$bin/leanexport" Statement -- "${targets[@]}" > "$work/rebuilt.ndjson"
  (set -C; cat "$work/rebuilt.ndjson" > "$output")
  echo 'Export completed.'
fi
