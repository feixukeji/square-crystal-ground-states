#!/bin/bash
# Remove the build outputs of this project, then build the native checker library and the data
# modules, which is everything the numerical checks need.
set -e
cd "$(dirname "$0")/.."
rm -rf .lake/build/lib/lean/SQ .lake/build/lib/lean/SQ.olean .lake/build/lib/lean/Audit.olean \
  .lake/build/native
scripts/nb.sh
scripts/cert.sh Pi
scripts/cert.sh AData ADataLo ADataHi
for n in $(awk '!/^#/ && NF {print $1}' scripts/intervals.txt); do scripts/cert.sh "${n}Data"; done
