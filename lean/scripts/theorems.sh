#!/bin/bash
# The theorems without premises and the axiom audit; needs prep.sh, sound.sh and all checks.
set -e
cd "$(dirname "$0")/.."
./build.sh SQ.A.AHalf SQ.A.AFifth SQ.A.ALo SQ.A.AHi SQ.A.Unconditional
for n in $(awk '!/^#/ && NF {print $1}' scripts/intervals.txt); do ./build.sh "SQ.B.Cert$n"; done
./build.sh SQ.B.Unconditional
./build.sh Audit
