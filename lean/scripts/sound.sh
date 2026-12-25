#!/bin/bash
# Build the statements and the soundness proofs.
set -e
cd "$(dirname "$0")/.."
mapfile -t base < modules.txt
./build.sh "${base[@]}"
./build.sh SQ.A.Final SQ.A.Attain SQ.Num.Expint SQ.Num.IInt SQ.B.Jets SQ.B.Target SQ.B.TargetOk \
  SQ.B.Tail SQ.Num.Reference SQ.B.Assemble SQ.B.Final
