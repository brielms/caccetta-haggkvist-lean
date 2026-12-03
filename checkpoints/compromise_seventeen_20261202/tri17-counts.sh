#!/usr/bin/env bash
set -eu
cd /content
mkdir -p tri17-counts
cd tri17-counts
tar xzf /content/tri17-counts.tgz
cd checkpoints/compromise_generic_20261201
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
run(){
 local low=$1 hi=$2 model=$3 group=$4
 local opts=(--uniform 1 --aggregate)
 [[ $low == any ]] || opts+=(--indegree "$low" "$hi")
 case "$model" in reach) opts+=(--root-reach --returns);; pair) opts+=(--limit --reach);; esac
 [[ $group == none ]] || opts+=(--pivot only-shared-row)
 local stem=/content/tri17-counts-$low-$hi-$model-$group
 python3 -u fixed_return_flags.py 51 17 18 1 plain "${opts[@]}" --seconds 100 --out "$stem.json" >"$stem.log" 2>&1
}
export -f run
{
 for m in bare reach pair; do echo "any any $m none"; done
 for b in '0 13' '14 18' '11 13' '14 15' '12 12' '13 13'; do echo "$b bare none"; done
 for m in bare reach pair; do echo "any any $m pivot"; done
 for b in '11 13' '14 15'; do for m in reach pair; do echo "$b $m none"; done; done
} | xargs -P2 -n4 bash -c 'run "$@"' _
