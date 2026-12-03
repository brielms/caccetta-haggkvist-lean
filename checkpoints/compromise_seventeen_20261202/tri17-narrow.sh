#!/usr/bin/env bash
set -eu
cd /content/tri17-bands/checkpoints/compromise_generic_20261201
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
run(){
 local lo=$1 hi=$2 a=$3 b=$4 c=$5 f=$6
 local opts=(--port in 0 "$a" "$b")
 [[ $lo == any ]] || opts+=(--indegree "$lo" "$hi")
 [[ $c == any ]] || opts+=(--port in 3 "$c" "$f")
 local stem=/content/tri17-narrow-$lo-$hi-$a-$b-$c-$f
 python3 -u fixed_return_flags.py 51 17 18 1 plain "${opts[@]}" --out "$stem.json" --seconds 100 >"$stem.log" 2>&1
}
export -f run
{
 for r in '1 6' '5 7' '7 8' '8 9' '9 11' '10 13' '12 13'; do echo "any any $r any any"; done
 for i in 12 13 14 15; do for a in 8 9 10 11 12 13; do
  [[ $a -gt $i ]] || echo "$i $i $a $a any any"
 done; done
 for i in '12 13' '14 15'; do for a in '8 9' '10 11' '12 13'; do
  for c in '0 1' '2 3' '4 5' '6 7'; do echo "$i $a $c"; done
 done; done
} | xargs -P3 -n6 bash -c 'run "$@"' _
