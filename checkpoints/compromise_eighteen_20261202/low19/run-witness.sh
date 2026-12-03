#!/usr/bin/env bash
set -eu
cd /content/low19/checkpoints/compromise_generic_20261201
export PYTHONPATH="$PWD" OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
one() {
    type=$1 value=$2 k=$3
    if [[ $type == pair ]]; then cells=(0 2); else cells=(0 2); fi
    stem=/content/low19-witness-$type-$value-$k
    rc=0
    python3 -u /content/witness_cells.py "$type" "$value" "$k" "${cells[@]}" --out "$stem.json" >"$stem.log" 2>&1 || rc=$?
    echo "$rc" >"$stem.rc"
    tail -n 1 "$stem.log"
}
export -f one
for t in 7 8 9 10 11; do echo "pair $t 3"; done | xargs -n3 -P2 bash -c 'one "$@"' _
for r in 0 1 2; do echo "single $r 3"; done | xargs -n3 -P2 bash -c 'one "$@"' _
for t in 7 9 11 8 10; do
    [[ -s /content/low19-witness-pair-$t-3.json || -s /content/low19-pair-$t-4.json ]] || echo "pair $t 4"
done | xargs -r -n3 -P2 bash -c 'one "$@"' _
