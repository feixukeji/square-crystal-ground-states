#!/bin/bash
# Compile modules with plain `lean` against a prebuilt Mathlib (the dependencies are never rebuilt).
# usage: ./build.sh [Module ...]     (default: all modules of modules.txt, in this order)
#   MATHLIB_PACKAGES   directory with the built packages   (default: ./.lake/packages)
#   SQ_OUT             output directory for .olean files   (default: ./.lake/build/lib/lean)
# `lean` must be the toolchain named in the file lean-toolchain (elan selects it automatically).
set -e
cd "$(dirname "$0")"
PK=${MATHLIB_PACKAGES:-$PWD/.lake/packages}
OUT=${SQ_OUT:-$PWD/.lake/build/lib/lean}
LP=$OUT
for d in "$PK"/*/.lake/build/lib/lean; do LP=$LP:$d; done
mods=("$@")
if [ ${#mods[@]} -eq 0 ]; then mapfile -t mods < modules.txt; fi
for m in "${mods[@]}"; do
  f=${m//.//}
  mkdir -p "$(dirname "$OUT/$f")"
  echo "== $m"
  LEAN_PATH=$LP lean -DautoImplicit=false -R . -o "$OUT/$f.olean" "$f.lean"
done
