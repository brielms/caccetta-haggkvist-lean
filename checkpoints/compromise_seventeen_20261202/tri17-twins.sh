#!/usr/bin/env bash
set -eu
cd /content/checkpoints/compromise_generic_20261201
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
solve() {
 local t=$1 p=$2 b=$3 c=$4 k=$5
 local opts=(--rich --exchange --parent-count "$p")
 [[ "$b" == any ]] || opts+=(--left-par "$b")
 [[ "$c" == any ]] || opts+=(--right-par "$c")
 name=/content/tri17-twins-$t-$p-$b-$c-$k
 python3 -u paired_one_split.py 51 17 18 "$t" "$k" "${opts[@]}" --seconds 90 --out "$name.json" >"$name.log" 2>&1
}
one() {
 local t=$1 p=$2
 solve "$t" "$p" any any 3
 [[ ! -s /content/tri17-twins-$t-$p-any-any-3.json ]] || return 0
 local hi=$((17-t))
 (( hi<=18-p )) || hi=$((18-p))
 for ((b=1;b<=hi;b++)); do
  solve "$t" "$p" "$b" any 3
  [[ ! -s /content/tri17-twins-$t-$p-$b-any-3.json ]] || continue
  for ((c=b;c<=hi;c++)); do
   (( 14-(17-t-c)-(18-p-b)>=0 )) || continue
   solve "$t" "$p" "$b" "$c" 3
   [[ -s /content/tri17-twins-$t-$p-$b-$c-3.json ]] || solve "$t" "$p" "$b" "$c" 4
  done
 done
}
export -f one solve
for t in 12 13 14 15 16; do
 for ((p=3+(2*t+6)/3;p<=17;p++)); do echo "$t $p"; done
done | xargs -n2 -P3 bash -c 'one "$@"' _
