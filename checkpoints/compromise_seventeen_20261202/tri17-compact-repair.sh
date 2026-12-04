#!/usr/bin/env bash
set -eu
cd /content/tri17-pair-work
export PATH="$HOME/.elan/bin:$PATH" LEAN_PATH="$PWD"
g=checkpoints/compromise_generic_20261201
cp /content/tri17-repair-compact.py "$g/emit_compact_case.py"
repair() {
 local label=$1 rho=${1#r}
 local f=checkpoints/compromise_seventeen_20261202/compact/$label
 local log=/content/tri17-compact-$label
 local cert=/content/tri17-pos-$rho.dual.json
 python3 "$g/emit_compact_case.py" "$cert" "$f" "checkpoints.compromise_seventeen_20261202.compact.$label"
 for n in factors checks; do
   rc=0
   lean -j1 -M 4000 -o "$f/$n.olean" "$f/$n.lean" >"$log/$n.log" 2>&1 || rc=$?
   test ! -s "$log/$n.log" || rc=1
   echo "$rc" >"$log/$n.rc"; test "$rc" -eq 0
 done
 { lean --version; for p in "$log"/*.rc; do test "$(cat "$p")" -eq 0 && test ! -s "${p%.rc}.log" || exit 1; echo "$(basename "$p" .rc) exit=0 diagnostics=0"; done; } >"/content/tri17-compact-$label-receipt.log"
 tar czf "/content/tri17-compact-$label.tgz" "$f" -C /content "tri17-compact-$label-receipt.log" "$(basename "$cert")"
 echo 0 >"/content/tri17-compact-$label.rc"
}
repair r3 &
proc=$!
repair r4
wait "$proc"
