#!/bin/bash
# Compile the checker modules SQ/Check to native code: .olean files, C files and a shared library.
# usage: scripts/nb.sh
set -e
cd "$(dirname "$0")/.."
TC=$(lean --print-prefix)/bin
OUT=$PWD/.lake/build/lib/lean
NAT=$PWD/.lake/build/native
mkdir -p "$OUT/SQ/Check" "$NAT"
mods="Fix Model Data ProbA Expint ProbB"
cfiles=()
for m in $mods; do
  LEAN_PATH=$OUT "$TC/lean" -DautoImplicit=false -R . -o "$OUT/SQ/Check/$m.olean" -c "$NAT/$m.c" SQ/Check/$m.lean
  cfiles+=("$NAT/$m.c")
done
"$TC/leanc" -shared -o "$NAT/libSQCheck.so" "${cfiles[@]}" -O3 -DNDEBUG -DLEAN_EXPORTING
echo "built $NAT/libSQCheck.so"
