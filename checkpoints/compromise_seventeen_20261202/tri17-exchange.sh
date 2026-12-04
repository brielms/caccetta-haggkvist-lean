#!/usr/bin/env bash
set -eu
cd /content/checkpoints/compromise_generic_20261201
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
one() {
 t=$1;kind=$2;i=$3;k=$4; opts=(--exchange)
 [[ "$kind" != high ]] || opts+=(--rich)
 [[ "$i" == any ]] || opts+=(--exact-in "$i")
 p="/content/tri17-ex-$t-$kind-$i-$k"
 python3 -u paired_one_exchange.py 51 17 18 "$t" "$k" "${opts[@]}" --out "$p.json" --seconds 120 >"$p.log" 2>&1
}
export -f one
for t in $(seq 1 17);do for k in high low; do echo "$t $k any 3"; done; done | xargs -n4 -P2 bash -c 'one "$@"' _
for t in 1 8 14 3 5 11 16; do for i in 17 13 9; do
 [[ -s /content/tri17-ex-$t-low-any-3.json ]] || echo "$t low $i 3"
done; done | xargs -r -n4 -P2 bash -c 'one "$@"' _
