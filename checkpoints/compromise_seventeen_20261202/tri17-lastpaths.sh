#!/usr/bin/env bash
set -eu
cd /content/tri17-smallcap/checkpoints/compromise_generic_20261201
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
run(){
 local k=$1 z=$2 ilo=$3 ihi=$4 o=$5 h=$6
 local opts=(--port in 0 "$k" "$k" --port in 2 "$z" "$z")
 [[ $ilo == any ]] || opts+=(--indegree "$ilo" "$ihi")
 [[ $o == any ]] || opts+=(--port out 3 "$o" "$h")
 local stem=/content/tri17-lastpaths-$k-$z-$ilo-$ihi-$o-$h
 python3 -u fixed_return_flags.py 51 17 18 1 plain "${opts[@]}" --seconds 110 --out "$stem.json" >"$stem.log" 2>&1
}
export -f run
{
 for k in 12 13; do for z in 0 1; do
  [[ $((k+z)) -le 13 ]] || continue
  echo "$k $z any any any any"
  for i in '0 14' '15 18' '12 13' '14 15'; do echo "$k $z $i any any"; done
 done; done
 for k in 12 13; do for z in 0 1; do
  [[ $((k+z)) -le 13 ]] || continue
  for i in 12 13 14 15; do [[ $i -lt $((k+z)) ]] || echo "$k $z $i $i any any"; done
  for p in '2 6' '7 10' '11 13' '14 16'; do echo "$k $z any any $p"; done
 done; done
} | xargs -n6 -P3 bash -c 'run "$@"' _
