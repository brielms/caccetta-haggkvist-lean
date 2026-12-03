#!/usr/bin/env bash
set -eu
cd /content
mkdir -p tri17-pivot-small
cd tri17-pivot-small
tar xzf /content/tri17-pivot-small.tgz
cd checkpoints/compromise_generic_20261201
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
run() {
 local t=$1 pivot=$2 layer=$3 low=$4 high=$5
 local stem=/content/tri17-pivot-small-$t-$pivot-$layer-$low-$high
 local opt=(--pivot "$pivot")
 [[ $low == any ]] || opt+=(--indegree "$low" "$high")
 python3 -u fixed_return_flags.py 51 17 18 "$t" "$layer" "${opt[@]}" --seconds 110 --out "$stem.json" >"$stem.log" 2>&1
}
export -f run
for p in '1 only-shared-row' '2 shared-row' '1 incoming-row' '2 incoming-row'; do
 for layer in plain witness second; do echo "$p $layer any any"; done
done | xargs -n5 -P2 bash -c 'run "$@"' _
for p in '1 only-shared-row' '2 shared-row'; do for cut in '0 12' '13 15' '16 18'; do
 echo "$p plain $cut"; done; done | xargs -n5 -P2 bash -c 'run "$@"' _
