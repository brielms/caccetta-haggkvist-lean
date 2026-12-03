#!/usr/bin/env bash
set -eu
cd /content/tri13-pivots/checkpoints/compromise_generic_20261201
cp /content/tri17-grade-sparse.py single_return_grades.py
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
run() {
  local x=$1 lo=$2 hi=$3 k=$4
  local op=(--sparse --deficit --cone)
  [[ $x != high ]] || op+=(--rich-x)
  local stem=/content/tri17-grade-sparse-$x-$lo-$hi-$k
  python3 -u single_return_grades.py 51 17 18 "$k" "$lo" "$hi" "${op[@]}" --out "$stem.json" --seconds 135 >"$stem.log" 2>&1
}
export -f run
for k in 3; do
  for x in low high; do for p in '3 48' '3 8' '9 16' '17 24' '25 32' '33 48'; do
    echo "$x $p $k"
  done; done | xargs -n4 -P2 bash -c 'run "$@"' _
done
