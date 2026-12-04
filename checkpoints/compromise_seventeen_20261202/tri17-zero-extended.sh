#!/usr/bin/env bash
set -u
cd /content/tri13-pivots/checkpoints/compromise_generic_20261201
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
tag() {
  local name=$1
  shift
  local rc=0
  python3 -u rich_profiles.py 51 17 18 --colored --seconds 750 "$@" --cert "/content/tri17-$name.json" >"/content/tri17-$name.log" 2>&1 || rc=$?
  echo "$rc" >"/content/tri17-$name.rc"
}
tag charge --charge --no-reach &
pa=$!
tag completion --reverse &
pb=$!
wait "$pa" "$pb"