#!/usr/bin/env bash
set -eu
cd /content
tar xzf tri17-paired-tools.tgz
cd checkpoints/compromise_generic_20261201
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
job() {
  local t=$1 k=$2 secs=$3 label=$4 rc=0
  shift 4
  local p=/content/tri17-pair-$t-$label
  python3 -u paired_zero_roots.py 51 17 18 "$t" --labels "$k" --seconds "$secs" --out "$p.json" "$@" >"$p.log" 2>&1 || rc=$?
  echo "$rc" >"$p.rc"
}
run_t() {
  local t=$1
  job "$t" 3 60 three
  if [[ -s /content/tri17-pair-$t-three.json ]]; then return; fi
  job "$t" 4 150 four
  if [[ -s /content/tri17-pair-$t-four.json ]]; then return; fi
  job "$t" 4 360 cone --squares
}
export -f job run_t
printf '%s\n' 7 10 13 16 8 9 11 12 14 15 | xargs -P 4 -n1 bash -c 'run_t "$1"' _