#!/usr/bin/env bash
set -eu
export PYTHONPATH=/content/tri18-max20/checkpoints/compromise_generic_20261201
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
cd /content
for window in free both; do
 (rc=0
  python3 -u tag_window.py "$window" "/content/window-$window.dual.json" >"window-$window.log" 2>&1 || rc=$?
  echo "$rc" >"window-$window.rc") &
done
wait
