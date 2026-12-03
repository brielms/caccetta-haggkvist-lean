#!/usr/bin/env bash
set -eu
cd /content/tri17-bands/checkpoints/compromise_generic_20261201
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
run(){
 local t=$1 l=$2 h=$3 a=$4 b=$5 c=$6 f=$7
 local opts=()
 [[ $l == any ]] || opts+=(--indegree "$l" "$h")
 [[ $a == any ]] || opts+=(--port in 0 "$a" "$b")
 [[ $c == any ]] || opts+=(--port out 3 "$c" "$f")
 local stem=/content/tri17-refine-$t-$l-$h-$a-$b-$c-$f
 python3 -u fixed_return_flags.py 51 17 18 "$t" plain "${opts[@]}" --out "$stem.json" --seconds 110 >"$stem.log" 2>&1
}
export -f run
{
 for bound in '0 13' '14 18' '0 12' '13 18'; do echo "2 $bound any any any any"; done
 for row in '1 7' '8 13'; do echo "2 any any $row any any"; done
 for i in 10 11 12 13 14 15; do echo "1 $i $i any any any any"; done
 for r in 5 6 7 8 9 10 11 12 13; do echo "1 any any $r $r any any"; done
 for band in '11 13' '14 15'; do
  for row in '5 6' '7 8' '9 10' '11 13'; do
   for out in '1 5' '6 9' '10 13' '14 16' '17 17'; do echo "1 $band $row $out"; done
  done
 done
} | xargs -n7 -P3 bash -c 'run "$@"' _
