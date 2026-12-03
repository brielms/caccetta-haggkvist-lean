#!/usr/bin/env bash
set -eu
cd /content
mkdir -p tri17-fixed
cd tri17-fixed
tar xzf /content/tri17-fixed-model.tgz
cd checkpoints/compromise_generic_20261201
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
run() {
  local t=$1 layer=$2
  local stem=/content/tri17-fixed-$t-$layer
  python3 -u fixed_return_flags.py 51 17 18 "$t" "$layer" --seconds 110 --out "$stem.json" >"$stem.log" 2>&1
}
one() {
  for l in plain witness second; do
    run "$1" "$l"
    [[ ! -s /content/tri17-fixed-$1-$l.json ]] || return 0
  done
}
export -f run one
printf '%s\n' 1 8 16 4 12 2 3 5 6 7 9 10 11 13 14 15 | xargs -n1 -P2 bash -c 'one "$@"' _
