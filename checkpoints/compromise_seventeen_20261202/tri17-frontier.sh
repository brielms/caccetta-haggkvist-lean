#!/usr/bin/env bash
set -u
cd /content/tri13-pivots/checkpoints/compromise_generic_20261201
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
tag() {
  local name=$1
  shift
  local rc=0
  python3 -u rich_profiles.py 51 17 18 --colored --no-reach --seconds 240 "$@" --cert "/content/tri17-$name.json" >"/content/tri17-$name.log" 2>&1 || rc=$?
  echo "$rc" >"/content/tri17-$name.rc"
}
tag witnessed --plain-tags &
p1=$!
tag ranks --plain-tags --static --rank-bounds &
p2=$!
for k in 2 3 4 5; do
  input="/content/tri16-split-$((16-k)).dual.json"
  for d in 18 24 48; do
    python3 -u transfer_case.py "$input" $((3*d)) "$d" $((d+1)) $((d-k))
  done
done >/content/tri17-split-ray.log 2>&1 &
p3=$!
wait "$p1" "$p2" "$p3"