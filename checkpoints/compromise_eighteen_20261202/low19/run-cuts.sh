#!/usr/bin/env bash
set -eu
cd /content
mkdir -p low19
cd low19
tar -xzf /content/low19-kit.tgz
cd checkpoints/compromise_generic_20261201
export PYTHONPATH="$PWD" OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
one() {
    read -r mode value k <<<"$1"
    stem=/content/low19-$mode-$value-$k
    rc=0
    python3 -u /content/confined_cuts.py "$mode" "$value" "$k" --out "$stem.json" >"$stem.log" 2>&1 || rc=$?
    echo "$rc" >"$stem.rc"
    tail -n 1 "$stem.log"
}
export -f one
for k in 3 4; do
    for t in 7 8 9 10 11; do echo "pair $t $k"; done
    for r in 0 1 2; do echo "single $r $k"; done
done | xargs -d '\n' -P4 -I{} bash -c 'one "$1"' _ '{}'
