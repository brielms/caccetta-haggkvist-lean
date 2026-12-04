#!/usr/bin/env bash
set -eu
cd /content
mkdir -p tri17-switch-model
cd tri17-switch-model
tar xzf /content/tri17-switch-model.tgz
cd checkpoints/compromise_generic_20261201
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
run() {
  local branch=$1 t=$2 low=$3 high=$4 mode=$5
  local opts=(--strong --extremal --case "$branch")
  [[ $t == any ]] || opts+=(--shared "$t")
  [[ $low == any ]] || opts+=(--partner "$low" "$high")
  [[ $mode != cone ]] || opts+=(--cone)
  local stem="/content/tri17-switch-$branch-$t-$low-$high-$mode"
  python3 -u row_neutral_flags.py 51 17 18 1 4 -1 "${opts[@]}" --out "$stem.json" --seconds 150 >"$stem.log" 2>&1
}
one() {
  local branch=$1 t=$2 low=$3 high=$4
  [[ ! -s /content/tri17-switch-$branch-any-any-any-cone.json ]] || return 0
  [[ ! -s /content/tri17-switch-$branch-$t-any-any-cone.json ]] || return 0
  run "$branch" "$t" "$low" "$high" lp
  [[ ! -s /content/tri17-switch-$branch-$t-$low-$high-lp.json ]] || return 0
  run "$branch" "$t" "$low" "$high" cone
}
export -f run one
for t in any 1 8 16 4 12 2 3 5 6 7 9 10 11 13 14 15; do
  for b in all exception;do echo "$b $t any any";done
done | xargs -n4 -P2 bash -c 'one "$@"' _
