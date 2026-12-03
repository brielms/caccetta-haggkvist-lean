#!/usr/bin/env bash
set -eu
cd /content
mkdir -p tri17-floors
cd tri17-floors
tar xzf /content/tri17-floors.tgz
cd checkpoints/compromise_generic_20261201
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
run(){
 local f=$1 x=$2 k=$3 i=$4
 local opts=(--floors "$f" "$x" "$f" "$f")
 [[ $k == any ]] || opts+=(--port in 0 "$k" "$k")
 [[ $i == any ]] || opts+=(--indegree "$i" "$i")
 local stem=/content/tri17-floors-$f-$x-$k-$i
 python3 -u fixed_return_flags.py 51 17 18 1 plain "${opts[@]}" --seconds 100 --out "$stem.json" >"$stem.log" 2>&1
}
export -f run
{
 for h in '13 13' '14 14' '15 14' '15 15'; do echo "$h 13 any"; done
 echo '15 15 13 15'; echo '16 14 13 14'; echo '17 14 13 14'
 for h in '13 13' '14 14' '15 14' '15 15'; do echo "$h any any"; done
} | xargs -P3 -n4 bash -c 'run "$@"' _
