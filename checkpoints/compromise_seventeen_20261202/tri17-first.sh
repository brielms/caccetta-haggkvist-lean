#!/usr/bin/env bash
set -eu
cd /content/tri13-pivots/checkpoints/compromise_generic_20261201
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
pooled() {
  local h=$1 f="/content/tri17-high-$1" rc=0
  python3 -u pair_moments.py 51 17 "$h" pooled --plain --rounds 4 --seconds 80 --out "$f.json" >"$f.log" 2>&1 || rc=$?
  if [[ ! -s "$f.dual.json" ]]; then
    python3 -u sdp_factors.py 51 17 "$h" pooled --seconds 180 --direct --out "$f.json" >>"$f.log" 2>&1 || rc=$?
  fi
  echo "$rc" >"$f.rc"
}
split_case() {
  local r=$1 f="/content/tri17-pos-$1" rc=0
  local transferred
  for transferred in /content/tri17-transfer-*-"$r".dual.json; do
    if [[ -s "$transferred" ]]; then
      cp "$transferred" "$f.dual.json"
      echo "Retained exact prior-degree coefficients from $transferred" >"$f.log"
      echo 0 >"$f.rc"
      return
    fi
  done
  python3 -u pair_moments.py 51 17 18 "$r" --plain --rounds 3 --seconds 90 --out "$f.json" >"$f.log" 2>&1 || rc=$?
  if [[ ! -s "$f.dual.json" ]]; then
    python3 -u sdp_factors.py 51 17 18 "$r" --seconds 200 --direct --out "$f.json" >>"$f.log" 2>&1 || rc=$?
  fi
  echo "$rc" >"$f.rc"
}
export -f split_case pooled
printf '%s\n' 19 20 21 | xargs -P 2 -n1 bash -c 'pooled "$1"' _ &
p1=$!
(bash /content/tri17-transfer.sh > /content/tri17-transfer.log 2>&1 || echo "Transfer probe exit $?" >>/content/tri17-transfer.log
printf '%s\n' 15 14 13 12 11 10 9 8 7 6 5 4 3 2 1 | xargs -P 3 -n1 bash -c 'split_case "$1"' _) &
p2=$!
(python3 -u rich_profiles.py 51 17 18 --colored --no-reach --static --plain-tags --seconds 260 --cert /content/tri17-zero.json >/content/tri17-zero.log 2>&1; echo $? >/content/tri17-zero.rc) &
p3=$!
wait "$p1"
wait "$p2"
wait "$p3"
