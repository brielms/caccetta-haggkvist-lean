#!/usr/bin/env bash
set -eu
cd /content
mkdir -p tri17-pair-wedge
cd tri17-pair-wedge
tar xzf /content/tri17-pair-wedge.tgz
cd checkpoints/compromise_generic_20261201
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
run() {
  local name=$1 labels=$2; shift 2
  python3 -u paired_overlap_ray.py 14 7 --labels "$labels" "$@" --seconds 240 --out "/content/tri17-pair-wedge-$name.json" >"/content/tri17-pair-wedge-$name.log" 2>&1
}
run three 3 --step 1 0 --step 1 1 &
pid=$!
run four 4 --step 1 0 --step 1 1
wait "$pid"
