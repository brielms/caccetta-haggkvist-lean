#!/usr/bin/env bash
set -eu
cd /content
mkdir -p tri17-sole
cd tri17-sole
tar xzf /content/tri17-sole-model.tgz
cd checkpoints/compromise_generic_20261201
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
run() {
 local split=$1 lo=$2 hi=$3
 local op=(--strong --extremal --shared 1 --case all)
 [[ $split != sole ]] || op+=(--only-shared)
 [[ $lo == any ]] || op+=(--partner "$lo" "$hi")
 stem=/content/tri17-sole-$split-$lo-$hi
 python3 -u row_neutral_flags.py 51 17 18 1 4 -1 "${op[@]}" --cone --seconds 150 --out "$stem.json" >"$stem.log" 2>&1
}
export -f run
run sole any any
if [[ ! -s /content/tri17-sole-sole-any-any.json ]]; then
 for b in sole ordinary; do for p in '0 12' '13 15' '16 17' '18 18'; do echo "$b $p"; done; done | xargs -n3 -P2 bash -c 'run "$@"' _
fi
