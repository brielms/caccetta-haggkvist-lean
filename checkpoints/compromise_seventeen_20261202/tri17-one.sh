#!/usr/bin/env bash
set -eu
cd /content/checkpoints/compromise_generic_20261201
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
job() {
  t=$1; k=$2; high=$3; seconds=$4
  args=()
  if [[ $high == high ]]; then args+=(--rich); fi
  p=/content/tri17-one-$t-$k-$high
  python3 -u paired_one_return.py 51 17 18 "$t" "$k" --seconds "$seconds" --out "$p.json" "${args[@]}" >"$p.log" 2>&1
}
export -f job
for k in 3 4; do
  for t in 1 5 9 13 17 2 3 4 6 7 8 10 11 12 14 15 16; do
    for kind in high low; do
      [[ -s /content/tri17-one-$t-3-$kind.json ]] || echo "$t $k $kind 140"
    done
  done | xargs -r -n4 -P4 bash -c 'job "$@"' _
done
