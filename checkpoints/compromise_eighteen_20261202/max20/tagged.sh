#!/usr/bin/env bash
set -eu
cd /content/tri18-max20/checkpoints/compromise_generic_20261201
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
for choice in standard strong; do
 (rc=0
  opts=()
  if [[ $choice == standard ]]; then opts+=(--plain-tags); fi
  python3 -u rich_profiles.py 54 18 20 --seconds 230 --colored --no-reach "${opts[@]}" --cert "/content/tag-$choice.dual.json" >"/content/tag-$choice.log" 2>&1 || rc=$?
  echo "$rc" >"/content/tag-$choice.rc") &
done
wait
