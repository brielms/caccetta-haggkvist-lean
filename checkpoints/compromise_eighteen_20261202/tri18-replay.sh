#!/usr/bin/env bash
# Replay one numerical certificate. The individual Lean logs allow restarts halfway through.
set -eu
cd /content
if [[ -d tri17-pair-work ]]; then cd tri17-pair-work; else cd tri13-work; fi
export PATH="$HOME/.elan/bin:$PATH" LEAN_PATH="$PWD"
g=/content/tri18-discovery/checkpoints/compromise_generic_20261201
lane=checkpoints/compromise_eighteen_20261202
mod=checkpoints.compromise_eighteen_20261202
label=${1:?case label}; cert=${2:?path to certificate}; kind=${3:-ordinary}
logs=/content/tri18-proof-$label
export logs
mkdir -p "$logs"
one() {
  local file=$1 n rc=0
  n=$(basename "$file" .lean)
  if [[ -s "${file%.lean}.olean" && -s "$logs/$n.rc" && $(cat "$logs/$n.rc") == 0 && ! -s "$logs/$n.log" ]]; then return; fi
  lean -j1 -M 4500 -o "${file%.lean}.olean" "$file" >"$logs/$n.log" 2>&1 || rc=$?
  if [[ -s "$logs/$n.log" ]]; then rc=1; fi
  echo "$rc" >"$logs/$n.rc"
  return "$rc"
}
export -f one
squares=$(python3 -c 'import json,sys;print(len(json.load(open(sys.argv[1])).get("squares",[])))' "$cert")
if [[ $kind == paired ]]; then
  f="$lane/paired/$label"; mkdir -p "$f"
  python3 "$g/emit_paired_case.py" "$cert" "$f" "$mod.paired.$label"
  one "$f/data.lean"
  printf '%s\n' "$f"/p[0-9]*.lean | xargs -n1 -P4 bash -ec 'one "$1"' _
  one "$f/checks.lean"
elif (( squares != 0 )); then
  f="$lane/compact/$label"; mkdir -p "$f"
  python3 "$g/emit_compact_case.py" "$cert" "$f" "$mod.compact.$label"
  printf '%s\n' "$f"/g[0-9]*.lean "$f/weights.lean" | xargs -n1 -P2 bash -ec 'one "$1"' _
  one "$f/data.lean"
  (printf '%s\n' "$f"/proof[0-9]*.lean | xargs -n1 -P2 bash -ec 'one "$1"' _ && one "$f/factors.lean") &
  factors=$!
  printf '%s\n' "$f"/p[0-9]*.lean | xargs -n1 -P2 bash -ec 'one "$1"' _
  wait "$factors"
  one "$f/checks.lean"
else
  f="$lane/affine/$label"; mkdir -p "$f"
  python3 "$g/emit_budget_case.py" "$f" "$mod.affine.$label" "$cert"
  one "$(ls "$f"/*_table.lean)"
  one "$(ls "$f"/*_checks.lean)"
fi
{ lean --version
  for code in "$logs"/*.rc; do
    test "$(cat "$code")" -eq 0 && test ! -s "${code%.rc}.log" || exit 1
    echo "$(basename "$code" .rc) exit=0 diagnostics=0"
  done
} >"/content/tri18-proof-$label-receipt.log"
tar czf "/content/tri18-proof-$label.tgz" "$f" -C /content "tri18-proof-$label-receipt.log" "$(basename "$cert")"
