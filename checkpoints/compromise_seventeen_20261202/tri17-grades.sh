#!/usr/bin/env bash
set -eu
cd /content/tri13-pivots/checkpoints/compromise_generic_20261201
cp /content/tri17-grades.py single_return_grades.py
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
job() {
 x=$1;lo=$2;hi=$3;k=$4
 op=(--deficit); [[ "$x" != high ]] || op+=(--rich-x)
 p=/content/tri17-grades-$x-$lo-$hi-$k
 python3 -u single_return_grades.py 51 17 18 "$k" "$lo" "$hi" "${op[@]}" --out "$p.json" --seconds 150 >"$p.log" 2>&1
}
export -f job
for k in 3 4;do
 for x in high low;do for pair in '5 48' '5 10' '11 20' '21 32' '33 48'; do
  read -r lo hi <<< "$pair"
  [[ -s /content/tri17-grades-$x-$lo-$hi-3.json ]] || echo "$x $lo $hi $k"
 done; done | xargs -r -n4 -P2 bash -c 'job "$@"' _
done