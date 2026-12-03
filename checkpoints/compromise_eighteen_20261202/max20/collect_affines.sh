#!/usr/bin/env bash
set -eu
cd /content/max20-replay
logs=/content/positive-affine
dirs=()
for n in $(seq "${1:?first count}" "${2:?last count}"); do
  dirs+=("checkpoints/compromise_eighteen_20261202/affine/h20r$n")
  for kind in table checks; do
    stem="$logs/n54_d18_h20_r${n}_$kind"
    until [[ -s "$stem.rc" ]]; do sleep 4; done
    test "$(cat "$stem.rc")" -eq 0
    test ! -s "$stem.log"
  done
done
tar czf "/content/tri18-h20-affine-$1-$2.tgz" "${dirs[@]}"
