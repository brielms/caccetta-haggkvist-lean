#!/usr/bin/env bash
set -eu
cd /content
mkdir -p tri17-uniform
cd tri17-uniform
tar xzf /content/tri17-uniform.tgz
cd checkpoints/compromise_generic_20261201
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
run(){
 local cap=$1 mode=$2 i=$3 j=$4 p=$5
 local opts=(--uniform "$cap")
 [[ $i == any ]] || opts+=(--indegree "$i" "$j")
 case "$mode" in p) opts+=(--parents);; b) opts+=(--parents --root-reach --returns);; x) opts+=(--parents --reach --limit);; esac
 [[ $p == none ]] || opts+=(--pivot only-shared-row)
 local stem=/content/tri17-uniform-$cap-$mode-$i-$j-$p
 python3 -u fixed_return_flags.py 51 17 18 1 plain "${opts[@]}" --seconds 100 --out "$stem.json" >"$stem.log" 2>&1
}
export -f run
{
 for m in bare p b x; do echo "1 $m any any none"; done
 for b in '0 13' '14 18' '11 13' '14 15'; do echo "1 bare $b none"; done
 for m in bare p b x; do echo "1 $m any any pivot"; done
 for b in '11 13' '14 15'; do for m in p b x; do echo "1 $m $b none"; done; done
} | xargs -n5 -P2 bash -c 'run "$@"' _
