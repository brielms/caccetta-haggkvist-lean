#!/usr/bin/env bash
set -eu
mkdir -p /content/one-return
cd /content/one-return
tar xzf /content/tri18-kit.tgz
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
cd checkpoints/compromise_generic_20261201
probe() {
  local low=$1 high=$2 name="band-$1-$2" rc=0
  local file="/content/one-return/$name"
  python3 -u fixed_return_flags.py 54 18 19 -1 plain --port out 0 "$low" "$high" --seconds 150 --out "$file.dual.json" >"$file.log" 2>&1 || rc=$?
  echo "$rc" >"$file.rc"
  return "$rc"
}
export -f probe
printf '%s\n' '12 17' '7 11' '3 6' '2 2' '1 1' | xargs -n2 -P5 bash -ec 'probe "$1" "$2"' _
