#!/usr/bin/env bash
set -eu
cd /content

if [[ -d /content/tri17-pair-work ]]; then cd /content/tri17-pair-work; else cd /content/tri13-work; fi
export PATH="$HOME/.elan/bin:$PATH" LEAN_PATH="$PWD"
g=checkpoints/compromise_generic_20261201
lane=checkpoints/compromise_seventeen_20261202
tar xzf /content/tri17-ports-kernel.tgz
for mod in cg_AffineScore cg_FixedPartnerScore cg_PortScore; do
  lean -j1 -o "$g/$mod.olean" "$g/$mod.lean" >"/content/tri17-fixed-$mod.log" 2>&1
  test ! -s "/content/tri17-fixed-$mod.log"
done
lean -j1 -o "$g/cg_FactorPullback.olean" "$g/cg_FactorPullback.lean" >/content/tri17-factor-pull.log 2>&1
test ! -s /content/tri17-factor-pull.log
one() {
  local file=$1 n rc=0
  n=$(basename "$file" .lean)
  if [[ -f "${file%.lean}.olean" && -f "$logs/$n.rc" && $(cat "$logs/$n.rc") == 0 ]]; then return; fi
  lean -j1 -M 4000 -o "${file%.lean}.olean" "$file" >"$logs/$n.log" 2>&1 || rc=$?
  echo "$rc" >"$logs/$n.rc"
  test "$rc" -eq 0 && test ! -s "$logs/$n.log"
}
export -f one
build_case() (
  label=$1
  cert=$2
  logs=/content/tri17-compact-$label
  export logs
  f="$lane/compact/$label"
  mod="checkpoints.compromise_seventeen_20261202.compact.$label"
  mkdir -p "$logs" "$f"
  python3 "$g/emit_compact_case.py" "$cert" "$f" "$mod"
  printf '%s\n' "$f"/g[0-9]*.lean "$f"/weights.lean | xargs -n1 -P2 bash -c 'one "$1"' _
  one "$f/data.lean"
  (printf '%s\n' "$f"/proof[0-9]*.lean | xargs -n1 -P2 bash -c 'one "$1"' _ && one "$f/factors.lean") &
  pairjob=$!
  printf '%s\n' "$f"/p[0-9]*.lean | xargs -n1 -P2 bash -c 'one "$1"' _
  wait "$pairjob"
  one "$f/checks.lean"
  { lean --version; for fcode in "$logs"/*.rc; do
      test "$(cat "$fcode")" -eq 0; test ! -s "${fcode%.rc}.log"; echo "$(basename "$fcode" .rc) exit=0 diagnostics=0"
    done; } >"/content/tri17-compact-$label-receipt.log"
  tar czf "/content/tri17-compact-$label.tgz" "$f" -C /content "tri17-compact-$label-receipt.log" "$(basename "$cert")"
)
while [[ $# -ge 2 ]]; do
  label=$1; name=$2; shift 2
  if [[ $name == /content/*.json ]]; then cert=$name; else cert="/content/tri17-bands-$name.json"; fi
  build_case "$label" "$cert"
  echo 0 >"/content/tri17-compact-$label.rc"
done
