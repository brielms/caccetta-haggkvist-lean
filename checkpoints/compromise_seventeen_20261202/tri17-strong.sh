#!/usr/bin/env bash
set -eu
cd /content/tri13-pivots/checkpoints/compromise_generic_20261201
cp /content/tri17-strong-root.py root_budget_flags.py
cp /content/tri17-strong-probe.py row_neutral_flags.py
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
run() {
  local case=$1 cap=$2 stem=/content/tri17-strong-$1-$2
  python3 -u row_neutral_flags.py 51 17 18 1 4 "$cap" --strong --case "$case" --cone --seconds 190 --out "$stem.json" >"$stem.log" 2>&1
}
export -f run
for m in -1 8 16 5; do
  for b in all exception; do
    [[ -s /content/tri17-strong-$b--1.json ]] || echo "$b $m"
  done | xargs -r -n2 -P2 bash -c 'run "$@"' _
done
