#!/usr/bin/env bash
set -eu
cd /content/tri13-pivots/checkpoints/compromise_generic_20261201
cp /content/tri17-sparse.py paired_sparse_roots.py
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
job() {
 t=$1;y=$2;a=$3;same=$4;k=$5
 opt=(); [[ "$same" != 1 ]] || opt+=(--same)
 stem="/content/tri17-sparse-$t-y$y-a$a-s$same-k$k"
 python3 -u paired_sparse_roots.py 51 17 18 "$t" "$y" "$a" "$k" --seconds 120 --out "$stem.json" "${opt[@]}" >"$stem.log" 2>&1
}
export -f job
for k in 3 4; do
 for y in -1 0 2 3; do for a in -1 0 2 3; do
  [[ "$y" != -1 || "$a" != -1 ]] || continue
  candidates=()
  for ((t=7-3*(a==0)+3*(y==3);t<=10-3*(a==0)+2*(y==0);t++)); do candidates+=("$t"); done
  if [[ "$y" == 0 ]]; then candidates+=(16); fi
  for t in "${candidates[@]}"; do
   for same in 0 1; do
    [[ "$same" != 1 || ( "$y" == 2 && "$a" == 2 ) ]] || continue
    [[ ! -s /content/tri17-sparse-$t-y$y-a$a-s$same-k3.json ]] || continue
    echo "$t $y $a $same $k"
   done
  done
 done; done | xargs -r -n5 -P2 bash -c 'job "$@"' _
done