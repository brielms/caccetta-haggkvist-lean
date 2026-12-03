#!/usr/bin/env bash
set -eu
cd /content
mkdir -p tri17-manyheads
cd tri17-manyheads
tar xzf /content/tri17-manyheads.tgz
cd checkpoints/compromise_generic_20261201
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
run(){
 local l=$1 h=$2 model=$3 pivot=$4
 local opts=(--port in 0 "$l" "$h" --head-floor "$l")
 case "$model" in second) layer=second;; basic) layer=plain;; bounds) layer=plain; opts+=(--uniform 1 --aggregate);; esac
 [[ $pivot == ordinary ]] || opts+=(--pivot only-shared-row)
 local stem=/content/tri17-manyheads-$l-$h-$model-$pivot
 python3 -u fixed_return_flags.py 51 17 18 1 "$layer" "${opts[@]}" --out "$stem.json" --seconds 110 >"$stem.log" 2>&1
}
export -f run
{
 for p in ordinary pivot; do for m in basic second bounds; do
  for r in '12 13' '12 12' '13 13' '10 13'; do echo "$r $m $p"; done
 done; done
} | xargs -P2 -n4 bash -c 'run "$@"' _
