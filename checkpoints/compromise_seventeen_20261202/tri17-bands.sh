#!/usr/bin/env bash
set -eu
cd /content
mkdir -p tri17-bands
cd tri17-bands
tar xzf /content/tri17-bands-model.tgz
cd checkpoints/compromise_generic_20261201
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
run() {
 local t=$1 typ=$2 group=$3 lo=$4 hi=$5
 local stem=/content/tri17-bands-$t-$typ-$group-$lo-$hi
 local op=()
 if [[ $typ == indeg ]]; then op+=(--indegree "$lo" "$hi"); else op+=(--port "$typ" "$group" "$lo" "$hi"); fi
 python3 -u fixed_return_flags.py 51 17 18 "$t" plain "${op[@]}" --seconds 95 --out "$stem.json" >"$stem.log" 2>&1
}
export -f run
printf '%s\n' '-1 out 0 3 16' '-1 out 0 4 16' '-1 out 0 2 8' '-1 out 0 3 8' '-1 out 0 9 16' '-1 out 0 2 4' '-1 out 0 3 4' '1 indeg 0 0 12' '1 indeg 0 13 15' '1 indeg 0 16 17' '1 indeg 0 18 18' '1 out 3 2 5' '1 out 3 6 10' '1 out 3 11 16' '1 in 0 1 4' '1 in 0 5 9' '1 in 0 10 16' | xargs -n5 -P2 bash -c 'run "$@"' _
