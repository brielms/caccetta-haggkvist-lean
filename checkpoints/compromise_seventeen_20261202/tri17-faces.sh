#!/usr/bin/env bash
set -eu
cd /content
mkdir -p tri17-faces
cd tri17-faces
tar xzf /content/tri17-faces.tgz
cd checkpoints/compromise_generic_20261201
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
run(){
 local l=$1 h=$2 z=$3 i=$4 j=$5
 local opts=()
 [[ $l == any ]] || opts+=(--port in 0 "$l" "$h")
 [[ $z == any ]] || opts+=(--port in 2 "$z" "$z")
 [[ $i == any ]] || opts+=(--indegree "$i" "$j")
 local stem=/content/tri17-faces-$l-$h-$z-$i-$j
 python3 -u facial_partner.py 51 17 18 1 "${opts[@]}" --seconds 110 --out "$stem.json" >"$stem.log" 2>&1
}
export -f run
{
 echo 'any any any any any'; echo '12 13 any any any'; echo '13 13 0 any any'
 echo '12 12 0 any any'; echo '12 12 1 any any'
 for k in 12 13; do for z in 0 1; do [[ $((k+z)) -le 13 ]] || continue
  for deg in '0 14' '15 18' '13 13' '14 14' '15 15'; do echo "$k $k $z $deg"; done
 done; done
 for p in '1 6' '5 7' '9 11' '10 13'; do echo "$p any any any"; done
} | xargs -P3 -n5 bash -c 'run "$@"' _
