#!/usr/bin/env bash
set -eu
cd /content
mkdir -p tri18-discovery
cd tri18-discovery
tar xzf /content/tri18-kit.tgz
cd checkpoints/compromise_generic_20261201
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
prior=../compromise_seventeen_20261202
pooled() {
  local h=$1 old=$(($1-1)) f=/content/tri18-high-$1
  python3 -u transfer_case.py "$prior/tri17-high-$old.dual.json" 54 18 "$h" pooled --out "$f.dual.json" >"$f.log" 2>&1
  if [[ ! -s "$f.dual.json" ]]; then
    python3 -u pair_moments.py 54 18 "$h" pooled --plain --rounds 2 --seconds 80 --out "$f.json" >>"$f.log" 2>&1
  fi
  if [[ ! -s "$f.dual.json" ]]; then
    python3 -u sdp_factors.py 54 18 "$h" pooled --seconds 200 --direct --out "$f.json" >>"$f.log" 2>&1
  fi
  echo 0 >"$f.rc"
}
split() {
  local r=$1 f=/content/tri18-rho-$1
  for old in "$r" "$((r-1))"; do
    if [[ -f "$prior/tri17-pos-$old.dual.json" ]]; then
      python3 -u transfer_case.py "$prior/tri17-pos-$old.dual.json" 54 18 19 "$r" --out "$f.dual.json" >>"$f.log" 2>&1
      if [[ -s "$f.dual.json" ]]; then break; fi
    fi
  done
  if [[ ! -s "$f.dual.json" ]]; then
    python3 -u pair_moments.py 54 18 19 "$r" --plain --rounds 2 --seconds 70 --out "$f.json" >>"$f.log" 2>&1
  fi
  if [[ ! -s "$f.dual.json" ]]; then
    python3 -u sdp_factors.py 54 18 19 "$r" --seconds 180 --direct --out "$f.json" >>"$f.log" 2>&1
  fi
  if [[ ! -s "$f.dual.json" && "$r" -le 5 ]]; then
    python3 -u sdp_factors.py 54 18 19 "$r" --witness --seconds 150 --direct --out "$f-witness.json" >>"$f.log" 2>&1
  fi
  echo 0 >"$f.rc"
}
paired() {
  local t=$1 f=/content/tri18-zero-pair-$1
  python3 -u paired_zero_roots.py 54 18 19 "$t" --labels 4 --seconds 100 --out "$f.json" >"$f.log" 2>&1
  if [[ ! -s "$f.json" ]]; then
    python3 -u paired_zero_roots.py 54 18 19 "$t" --labels 4 --seconds 170 --squares --out "$f.json" >>"$f.log" 2>&1
  fi
  echo 0 >"$f.rc"
}
export prior
export -f pooled split paired
case "${1:?use high, split or pair}" in
  high) printf '%s\n' 20 21 22 | xargs -n1 -P3 bash -ec 'pooled "$1"' _ ;;
  split) printf '%s\n' 16 15 14 13 12 11 10 9 8 7 6 5 4 3 2 1 | xargs -n1 -P3 bash -ec 'split "$1"' _ ;;
  pair) printf '%s\n' 7 11 9 8 10 | xargs -n1 -P2 bash -ec 'paired "$1"' _ ;;
  *) exit 2 ;;
esac
