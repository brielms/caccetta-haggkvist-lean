#!/usr/bin/env bash
set -eu
cd /content
mkdir -p tri17-parentcap
cd tri17-parentcap
tar xzf /content/tri17-parentcap.tgz
cd checkpoints/compromise_generic_20261201
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
run() {
 local t=$1 mode=$2 pivot=$3
 local opts=(--parents)
 case "$mode" in reach) opts+=(--root-reach);; returns) opts+=(--returns);; both) opts+=(--returns --root-reach);; pair) opts+=(--reach --limit);; full) opts+=(--reach --limit --returns --root-reach);; esac
 [[ $pivot == none ]] || opts+=(--pivot "$pivot")
 local stem=/content/tri17-parentcap-$t-$mode-$pivot
 python3 -u fixed_return_flags.py 51 17 18 "$t" plain "${opts[@]}" --seconds 100 --out "$stem.json" >"$stem.log" 2>&1
}
export -f run
{
 for p in none shared-row; do
  for m in plain reach returns both pair full; do for t in 1 2; do
   pp=$p
   [[ $p != shared-row || $t != 1 ]] || pp=only-shared-row
   echo "$t $m $pp"
  done; done
 done
} | xargs -n3 -P3 bash -c 'run "$@"' _
