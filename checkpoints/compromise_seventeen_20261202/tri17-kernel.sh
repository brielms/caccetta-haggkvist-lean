#!/usr/bin/env bash
set -eu
cd /content/tri13-work
export PATH="$HOME/.elan/bin:$PATH" LEAN_PATH="$PWD"
generic=checkpoints/compromise_generic_20261201
lane=checkpoints/compromise_seventeen_20261202
logs=/content/tri17-kernel
mkdir -p "$logs" "$lane/cases" "$lane/split"
job() {
    local id=$1 cert=$2 h=$3 rho=$4 sub=$5 rc=0
    local name=n51_d17_h${h}_r${rho}
    local f="$lane/$sub/$name"
    echo "$cert" >"$logs/$id.source"
    if python3 -c 'import json,sys;sys.exit(not bool(json.load(open(sys.argv[1]))["squares"]))' "$cert"; then
        python3 "$generic/emit_moment_case.py" "$lane/$sub" "checkpoints.compromise_seventeen_20261202.$sub" --cache "$cert"
    else
        python3 "$generic/emit_budget_case.py" "$lane/$sub" "checkpoints.compromise_seventeen_20261202.$sub" "$cert"
    fi
    (lean -j1 -M 5200 -o "${f}_table.olean" "${f}_table.lean" &&
     lean -j1 -M 5200 -o "${f}_checks.olean" "${f}_checks.lean") >"$logs/$id.log" 2>&1 || rc=$?
    echo "$rc" >"$logs/$id.rc"
}
scan() {
    local id=$1 h=$2 rho=$3 sub=$4 prefix=/content/tri17-$1
    if [[ -f "$prefix.rc" && -s "$prefix.dual.json" && ! -f "$logs/$id.source" ]]; then
        job "$id" "$prefix.dual.json" "$h" "$rho" "$sub" &
        echo "$!" >"$logs/$id.pid"
        while (( $(jobs -pr | wc -l)>=3 )); do sleep 5; done
    fi
}
while true; do
    for h in 21 20 19; do scan high-$h "$h" pooled cases; done
    for r in $(seq 15 -1 1); do scan pos-$r 18 "$r" split; done
    [[ ! -f /content/tri17-first.rc ]] || break
    sleep 8
done
wait
