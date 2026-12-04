#!/usr/bin/env bash
set -eu
cd /content
mkdir -p tri18-max20
cd tri18-max20
tar xzf /content/tri18-kit.tgz
cd checkpoints/compromise_generic_20261201
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
run() {
  local label=$1
  shift
  local stem=/content/tri18-max20/$label
  python3 -u sdp_factors.py 54 18 20 0 --seconds 210 --direct --out "$stem.json" "$@" >"$stem.log" 2>&1
  echo "$?" >"$stem.rc"
}
run two --witness --second-group &
a=$!
run saturated --witness --second-group --max-returns 0 --max-reach --common-heads --saturated-zero --completion --deletion &
b=$!
wait "$a"
wait "$b"
