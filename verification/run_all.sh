#!/bin/bash
# Run every certification and every rigorous constant, one log per task.
#
# usage: ./run_all.sh [output directory]        (default: ./output)
#        JOBS=4 ./run_all.sh                    run four tasks in parallel
#        PYTHON=/path/to/python ./run_all.sh    choose the interpreter (needs python-flint)
#
# A certification task succeeds only if its log ends with "ALL CHECKS PASSED"; a task computing
# constants succeeds if it exits normally.  The script prints a summary and exits with status 1 if
# any task failed.  Wall time and peak memory of each task are collected in <output>/times.txt.
set -u
cd "$(dirname "$0")"
OUT=${1:-output}
JOBS=${JOBS:-1}
mkdir -p "$OUT"
export OUT PY=${PYTHON:-python}
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1

tasks() {
  # task name, script, arguments   (longest first)
  cat <<'EOF'
bilayer_d_0370_0485 verify_bilayer.py certificates/bilayer_d_0370_0485.json
screened_box10 verify_screened.py certificates/screened_box10.json
screened_box09 verify_screened.py certificates/screened_box09.json
screened_box01 verify_screened.py certificates/screened_box01.json
screened_box08 verify_screened.py certificates/screened_box08.json
screened_box02 verify_screened.py certificates/screened_box02.json
screened_box07 verify_screened.py certificates/screened_box07.json
screened_box03 verify_screened.py certificates/screened_box03.json
screened_box04 verify_screened.py certificates/screened_box04.json
screened_box05 verify_screened.py certificates/screened_box05.json
screened_box06 verify_screened.py certificates/screened_box06.json
bilayer_d_0495_0500 verify_bilayer.py certificates/bilayer_d_0495_0500.json
bilayer_d_0366_0370 verify_bilayer.py certificates/bilayer_d_0366_0370.json
bilayer_d_0485_0495 verify_bilayer.py certificates/bilayer_d_0485_0495.json
coupling_alpha_0500_0800 verify_coupling.py certificates/coupling_alpha_0500_0800.json 1
coupling_alpha_0497_0845 verify_coupling.py certificates/coupling_alpha_0497_0845.json 3/10
lll_alpha_0497_0845 verify_lll.py certificates/lll_alpha_0497_0845.json
lll_alpha_0500_0800 verify_lll.py certificates/lll_alpha_0500_0800.json
lll_alpha_0495 verify_lll.py certificates/lll_alpha_0495.json
lll_alpha_0846 verify_lll.py certificates/lll_alpha_0846.json
constants_lll constants_lll.py certificates/lll_alpha_0495.json certificates/lll_alpha_0846.json certificates/lll_alpha_0500_0800.json certificates/lll_alpha_0497_0845.json
EOF
  for k in 0 1; do
    echo "constants_bilayer_d_0366_0370_$k constants_bilayer.py certificates/bilayer_d_0366_0370.json $k"
    echo "constants_bilayer_d_0485_0495_$k constants_bilayer.py certificates/bilayer_d_0485_0495.json $k"
    echo "constants_bilayer_d_0495_0500_$k constants_bilayer.py certificates/bilayer_d_0495_0500.json $k"
  done
  for k in 0 1 2 3 4 5; do
    echo "constants_bilayer_d_0370_0485_$k constants_bilayer.py certificates/bilayer_d_0370_0485.json $k"
  done
  for k in 01 02 03 04 05 06 07 08 09 10; do
    echo "constants_screened_box$k constants_screened.py certificates/screened_box$k.json"
  done
}

run_task() {
  local name=$1; shift
  local status=0
  if [ -x /usr/bin/time ]; then
    /usr/bin/time -f "$name %e s %M kB" -o "$OUT/$name.time" "$PY" "$@" > "$OUT/$name.log" 2>&1 || status=1
  else
    "$PY" "$@" > "$OUT/$name.log" 2>&1 || status=1
  fi
  case $1 in
    verify_*) grep -q "^ALL CHECKS PASSED" "$OUT/$name.log" || status=1 ;;
  esac
  if [ $status = 0 ]; then echo "ok      $name"; else echo "FAILED  $name"; fi
}
export -f run_task

tasks | xargs -P "$JOBS" -I{} bash -c 'run_task {}' | tee "$OUT/summary.txt"
cat "$OUT"/*.time > "$OUT/times.txt" 2>/dev/null && rm -f "$OUT"/*.time
total=$(tasks | wc -l)
passed=$(grep -c "^ok " "$OUT/summary.txt")
echo "$passed of $total tasks succeeded"
[ "$passed" = "$total" ]
