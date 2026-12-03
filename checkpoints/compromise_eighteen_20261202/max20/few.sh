#!/usr/bin/env bash
set -eu
cd /content/tri18-max20
export PYTHONPATH="$PWD/checkpoints/compromise_generic_20261201"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
run() {
  local second=$1 tier=$2
  local stem="few-$second-$tier"
  (rc=0
   python3 -u /content/few_max.py "$second" "$PWD/$stem.dual.json" --tier "$tier" >"$stem.log" 2>&1 || rc=$?
   echo "$rc" >"$stem.rc"
   exit "$rc") &
}
case ${1:-count} in
  count) run 1 full; run 1 caps; run 0 caps ;;
  incident) run 0 plain; run 0 witness; run 0 two ;;
  local) run 0 localplain; run 0 localwitness; run 0 localtwo ;;
  *) exit 2 ;;
esac
wait
