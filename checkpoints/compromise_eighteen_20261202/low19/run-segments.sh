#!/usr/bin/env bash
set -eu
cd /content/low19/checkpoints/compromise_generic_20261201
export PYTHONPATH="$PWD" OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
run() {
    local r=$1 k=$2 opts=()
    shift 2
    if [[ $k == 4 ]]; then opts+=(--cone); fi
    local stem=/content/low19-segment-$r-$k-$(IFS=-; echo "$*") rc=0
    python3 -u /content/positive_segments.py "$r" "$k" "$@" "${opts[@]}" --out "$stem.json" >"$stem.log" 2>&1 || rc=$?
    echo "$rc" >"$stem.rc"; tail -n1 "$stem.log"
}
export -f run
printf '%s\n' '2 3 3 4 4 3' '1 3 3 4 4 4' '2 3 1 1 2 3 3 4' '1 3 1 1 2 3 4 4' |
  xargs -d '\n' -P2 -I{} bash -c 'run $1' _ '{}'
run 2 4 1 13 &
job=$!
run 1 4 1 14
wait "$job"
