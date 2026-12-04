#!/usr/bin/env bash
set -eu
cd /content
mkdir -p tri17-holes
cd tri17-holes
tar xzf /content/tri17-holes.tgz
cd checkpoints/compromise_generic_20261201
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
run(){
 local k=$1 b=$2 p=$3 l=$4 h=$5
 local opts=()
 [[ $l == any ]] || opts+=(--indegree "$l" "$h")
 [[ $p == none ]] || opts+=(--pivot only-shared-row)
 local stem=/content/tri17-holes-$k-$b-$p-$l-$h
 python3 -u carrier_partner.py 51 17 18 "$k" "$b" "${opts[@]}" --seconds 110 --out "$stem.json" >"$stem.log" 2>&1
}
export -f run
{
 for p in none pivot; do for a in '13 0' '12 1' '12 0'; do echo "$a $p any any"; done; done
 for p in none pivot; do for a in '13 0' '12 1' '12 0'; do
  for i in '12 13' '14 15'; do echo "$a $p $i"; done
 done; done
} | xargs -P2 -n5 bash -c 'run "$@"' _
