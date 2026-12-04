#!/usr/bin/env bash
set -eu
cd /content
mkdir -p tri17-smallcap
cd tri17-smallcap
tar xzf /content/tri17-smallcap.tgz
cd checkpoints/compromise_generic_20261201
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
run() {
 local t=$1 f=$2 pivot=$3 layer=$4
 local op=()
 [[ $f != reach && $f != both ]] || op+=(--reach)
 [[ $f != limit && $f != both ]] || op+=(--limit)
 [[ $pivot == none ]] || op+=(--pivot "$pivot")
 local stem=/content/tri17-smallcap-$t-$f-$pivot-$layer
 python3 -u fixed_return_flags.py 51 17 18 "$t" "$layer" "${op[@]}" --out "$stem.json" --seconds 110 >"$stem.log" 2>&1
}
export -f run
for layer in plain witness second; do
 for f in limit reach both; do for t in 1 2; do
  for p in none shared-row; do
    if [[ $t == 1 && $p == shared-row ]]; then p=only-shared-row; fi
    echo "$t $f $p $layer"
  done
 done; done | xargs -n4 -P3 bash -c 'run "$@"' _
done
