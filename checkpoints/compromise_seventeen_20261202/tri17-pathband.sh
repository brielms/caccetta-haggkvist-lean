#!/usr/bin/env bash
set -eu
cd /content/tri17-bands/checkpoints/compromise_generic_20261201
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
one(){
 local l=$1 h=$2 stem=/content/tri17-pathband-$1-$2
 python3 -u fixed_return_flags.py 51 17 18 1 plain --port in 0 "$l" "$h" --seconds 100 --out "$stem.json" >"$stem.log" 2>&1
}
export -f one
for p in '1 5' '4 6' '5 6' '6 7' '9 10' '10 11' '7 9' '8 10' '11 12'; do echo "$p"; done |
 xargs -P2 -n2 bash -c 'one "$@"' _
