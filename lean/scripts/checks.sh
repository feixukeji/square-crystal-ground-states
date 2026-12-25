#!/bin/bash
# Print the names of the 136 numerical check modules: 28 for Theorem A (7 per coupling) and
# 108 for Theorem B (9 per interval).
cd "$(dirname "$0")/.."
for n in AHalf AFifth ALo AHi; do
  for m in Setup Block Res CellsE CellsO CellsH Tail; do echo "$n$m"; done
done
for n in $(awk '!/^#/ && NF {print $1}' scripts/intervals.txt); do
  for m in Setup Block Res Cells0 Cells1 Cells2 Cells3 Near Tail; do echo "$n$m"; done
done
