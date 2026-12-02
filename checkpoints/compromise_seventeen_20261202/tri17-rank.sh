#!/usr/bin/env bash
set -eu
cd /content
mkdir -p tri17-rank
cd tri17-rank
tar xzf /content/tri17-rank.tgz
cd checkpoints/compromise_generic_20261201
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
run(){
 local l=$1 h=$2 r=$3 model=$4
 local opts=(--indegree "$l" "$h")
 [[ $r == any ]] || opts+=(--rank "$r")
 case "$model" in bounds) opts+=(--uniform 1 --aggregate);; full) opts+=(--uniform 1 --aggregate --limit --reach --returns --root-reach);; esac
 local stem=/content/tri17-rank-$l-$h-$r-$model
 python3 -u fixed_return_flags.py 51 17 18 1 plain "${opts[@]}" --out "$stem.json" --seconds 110 >"$stem.log" 2>&1
}
export -f run
{
 echo '16 18 any bare'; echo '0 11 any bare'
 for m in bare bounds full; do for j in 15 14 13 12; do echo "$j $j $j $m"; done; done
 for m in bare bounds full; do echo "12 15 15 $m"; done
} | xargs -P2 -n4 bash -c 'run "$@"' _
