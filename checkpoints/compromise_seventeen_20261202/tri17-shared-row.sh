#!/usr/bin/env bash
set -u
cd /content/tri13-pivots/checkpoints/compromise_generic_20261201
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
for kind in basic returns; do
  opts=(--pivot shared-row)
  if [[ $kind == returns ]]; then opts+=(--witness --second-group --max-reach --max-returns 1); fi
  p="/content/tri17-shared-row-$kind"
  python3 -u sdp_factors.py 51 17 18 1 --direct --seconds 750 "${opts[@]}" --out "$p.json" >"$p.log" 2>&1
  echo $? >"$p.rc"
  if [[ -s "$p.dual.json" ]]; then break; fi
done