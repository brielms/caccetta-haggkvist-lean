#!/usr/bin/env bash
set -u
cd /content/tri13-pivots/checkpoints/compromise_generic_20261201
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
test_case() {
  local r=$1 p
  until [[ -f /content/tri17-pos-$r.rc ]]; do sleep 15; done
  if [[ -s /content/tri17-pos-$r.dual.json ]]; then return; fi
  for mode in witnessed second; do
    p=/content/tri17-$mode-$r
    args=(--witness)
    if [[ $mode == second ]]; then args+=(--second-group); fi
    python3 -u sdp_factors.py 51 17 18 "$r" --direct --seconds 420 "${args[@]}" --out "$p.json" >"$p.log" 2>&1
    echo $? >"$p.rc"
    if [[ -s "$p.dual.json" ]]; then return; fi
  done
}
export -f test_case
printf '%s\n' 3 2 1 4 | xargs -n1 -P2 bash -c 'test_case "$1"' _