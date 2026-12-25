#!/bin/bash
# Build everything from the sources: native checker library, soundness proofs, numerical checks
# and the final theorems.  JOBS numerical checks are run in parallel (default 1).
# The dependencies (Mathlib) must have been built or fetched before:  lake exe cache get
set -e
cd "$(dirname "$0")/.."
JOBS=${JOBS:-1}
start=$(date +%s)
step() { echo "== $1 $(( $(date +%s) - start ))s"; }
step prep
scripts/prep.sh
step soundness
scripts/sound.sh
step checks
scripts/checks.sh | xargs -P "$JOBS" -n 1 scripts/cert.sh
step theorems
scripts/theorems.sh
step done
