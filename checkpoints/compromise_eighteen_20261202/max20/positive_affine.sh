#!/usr/bin/env bash
set -eu
cd /content/max20-replay
export PATH="$HOME/.elan/bin:$PATH" LEAN_PATH="$PWD"
export logs=/content/positive-affine
mkdir -p "$logs"
dir=checkpoints/compromise_eighteen_20261202/affine
tar xzf /content/return20-generated.tgz --wildcards "$dir/h20r*/*.lean"
one() {
  local stem=$1 name=${1##*/} rc=0
  if [[ -s "$stem.olean" && -s "$logs/$name.rc" && $(cat "$logs/$name.rc") == 0 && ! -s "$logs/$name.log" ]]; then return; fi
  lean -j1 -M 4200 -o "$stem.olean" "$stem.lean" >"$logs/$name.log" 2>&1 || rc=$?
  if [[ -s "$logs/$name.log" ]]; then rc=1; fi
  echo "$rc" >"$logs/$name.rc"
  return "$rc"
}
pair() {
  local n=$1 stem="checkpoints/compromise_eighteen_20261202/affine/h20r$1/n54_d18_h20_r$1"
  one "${stem}_table"
  one "${stem}_checks"
}
export -f one pair
seq 6 15 | xargs -P10 -n1 bash -ec 'pair "$1"' _
{ lean --version
  for n in $(seq 6 15); do
    for step in table checks; do
      name=n54_d18_h20_r${n}_$step
      test "$(cat "$logs/$name.rc")" -eq 0
      test ! -s "$logs/$name.log"
      echo "$name exit=0 diagnostics=0"
    done
  done
} >/content/tri18-h20-affine-receipt.log
tar czf /content/tri18-h20-affine-checked.tgz "$dir"/h20r* -C /content tri18-h20-affine-receipt.log
