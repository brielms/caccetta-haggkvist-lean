#!/usr/bin/env bash
set -u
cd /content/tri13-pivots/checkpoints/compromise_generic_20261201
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
search() {
  local lo=$1 hi=$2 p=/content/tri17-rich-heads-$1-$2
  python3 -u rich_profiles.py 51 17 18 --colored --head-range "$lo" "$hi" --no-reach --rank-bounds --seconds 540 --cert "$p.json" >"$p.log" 2>&1
  echo $? >"$p.rc"
}
search 0 0 &
p=$!
search 1 3
search 4 10
wait "$p"