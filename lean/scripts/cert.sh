#!/bin/bash
# Run numerical checks: compile modules SQ.Cert.* against the native checker library.
# usage: scripts/cert.sh Name [Name ...]     e.g. scripts/cert.sh AHalfBlock AHalfRes
# Requires scripts/nb.sh and the data modules (see scripts/prep.sh).
cd "$(dirname "$0")/.."
TC=$(lean --print-prefix)/bin
OUT=$PWD/.lake/build/lib/lean
LIB=$PWD/.lake/build/native/libSQCheck.so
mkdir -p "$OUT/SQ/Cert"
status=0
for m in "$@"; do
  start=$(date +%s)
  if LEAN_PATH=$OUT "$TC/lean" --load-dynlib="$LIB" -R . -o "$OUT/SQ/Cert/$m.olean" "SQ/Cert/$m.lean"; then
    echo "$m ok $(( $(date +%s) - start ))s"
  else
    echo "$m FAILED $(( $(date +%s) - start ))s"; status=1
  fi
done
exit $status
