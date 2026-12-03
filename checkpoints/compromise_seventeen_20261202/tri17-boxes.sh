#!/usr/bin/env bash
set -eu
cd /content/tri17-bands/checkpoints/compromise_generic_20261201
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
run() {
 local t=$1 l=$2 h=$3 from=$4 to=$5 j=$6 k=$7
 local stem=/content/tri17-box-$t-$l-$h-$from-$to-$j-$k
 local opt=()
 [[ $l == any ]] || opt+=(--indegree "$l" "$h")
 [[ $from == any ]] || opt+=(--port in 0 "$from" "$to")
 [[ $j == any ]] || opt+=(--port out 3 "$j" "$k")
 if [[ $t == -1 ]]; then opt=(--port out 0 "$l" "$h"); fi
 python3 -u fixed_return_flags.py 51 17 18 "$t" plain "${opt[@]}" --seconds 90 --out "$stem.json" >"$stem.log" 2>&1
}
export -f run
{
 for p in '5 8' '5 7' '6 8' '7 8' '5 6'; do echo "-1 $p any any any any"; done
 for t in 1 2; do
  for p in '1 4' '5 8' '9 13'; do echo "$t any any $p any any"; done
  for p in '1 12' '13 15' '16 17' '18 18'; do echo "$t $p any any any any"; done
  for p in '1 10' '11 13' '14 15' '16 17' '18 18'; do
   for q in '1 4' '5 8' '9 13'; do echo "$t $p $q any any"; done
  done
 done
} | xargs -n7 -P3 bash -c 'run "$@"' _
