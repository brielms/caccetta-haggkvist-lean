#!/usr/bin/env bash
set -eu
cd /content/tri13-pivots/checkpoints/compromise_generic_20261201
cp /content/tri17-deficit-root.py root_budget_flags.py
cp /content/tri17-deficit.py deficit_flags.py
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
run() {
 m=$1; r=$2; k=$3; mode=$4
 out=/content/tri17-deficit-$m-$r-$k-$mode
 opt=()
 [[ "$mode" != cone ]] || opt+=(--cone)
 python3 -u deficit_flags.py 51 17 18 "$r" "$k" "$m" --seconds 120 --out "$out.json" "${opt[@]}" >"$out.log" 2>&1
}
export -f run
for m in 5 8 12 20 32 50; do echo "$m 1 3 affine"; done | xargs -n4 -P2 bash -c 'run "$@"' _
for m in 5 8 12 20 32 50; do
 [[ -s /content/tri17-deficit-$m-1-3-affine.json ]] || echo "$m 1 4 affine"
done | xargs -r -n4 -P2 bash -c 'run "$@"' _
for m in 5 8 12 20 32 50; do
 [[ -s /content/tri17-deficit-$m-1-3-affine.json || -s /content/tri17-deficit-$m-1-4-affine.json ]] || echo "$m 1 4 cone"
done | xargs -r -n4 -P2 bash -c 'run "$@"' _
