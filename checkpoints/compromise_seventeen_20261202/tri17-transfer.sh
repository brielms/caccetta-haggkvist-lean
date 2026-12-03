#!/usr/bin/env bash
set -eu
cd /content/tri13-pivots/checkpoints/compromise_generic_20261201
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
job() {
  local old=$1 target=$2 input=/content/tri16-split-$1.dual.json out=/content/tri17-transfer-$1-$2
  case "$old" in
    1) input=/content/tri16-direct-1.dual.json ;;
    2|4) input=/content/tri16-cone-$old.dual.json ;;
  esac
  python3 -u transfer_case.py "$input" 51 17 18 "$target" --out "$out.dual.json" >"$out.log"
}
export -f job
for r in $(seq 1 14); do
  echo "$r $r"
  echo "$r $((r+1))"
done | xargs -P 2 -n2 bash -c 'job "$1" "$2"' _
