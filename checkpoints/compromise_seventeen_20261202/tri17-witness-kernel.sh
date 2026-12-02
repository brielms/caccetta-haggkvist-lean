#!/usr/bin/env bash
set -eu
cd /content/tri13-work
export PATH="$HOME/.elan/bin:$PATH" LEAN_PATH="$PWD"
g=checkpoints/compromise_generic_20261201
f=checkpoints/compromise_seventeen_20261202/split
mod=checkpoints.compromise_seventeen_20261202.split
logs=/content/tri17-kernel
tar xzf /content/tri17-witness-tools.tgz
for k in cg_AffineScore cg_TwoGroupTable cg_WitnessScore; do
  lean -j1 -M 3600 -o "$g/$k.olean" "$g/$k.lean" >"$logs/$k.log" 2>&1
  test ! -s "$logs/$k.log"
done
cert=/content/tri17-witnessed-2.dual.json
echo "$cert" >"$logs/pos-2.source"
python3 "$g/emit_moment_case.py" "$f" "$mod" --cache "$cert"
casepath="$f/n51_d17_h18_r2"
rc=0
(lean -j1 -M 6800 -o "${casepath}_table.olean" "${casepath}_table.lean" &&
 lean -j1 -M 6800 -o "${casepath}_checks.olean" "${casepath}_checks.lean") >"$logs/pos-2.log" 2>&1 || rc=$?
echo "$rc" >"$logs/pos-2.rc"
exit "$rc"