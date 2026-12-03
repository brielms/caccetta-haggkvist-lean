#!/usr/bin/env bash
set -eu
mkdir -p /content/max20-replay /content/max20-receipts
cd /content/max20-replay
tar xzf /content/tri13-kernel.tgz
tar xzf /content/tri17-pair-lean.tgz
export PATH="$HOME/.elan/bin:$PATH" LEAN_PATH="$PWD"
if [[ ! -x "$HOME/.elan/bin/elan" ]]; then
  curl --retry 3 -fsSL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -o /content/max20-elan.sh
  sh /content/max20-elan.sh -y --default-toolchain none
fi
elan toolchain install "$(tr -d '\r\n ' < lean-toolchain)"
lean --version
g=checkpoints/compromise_generic_20261201
lane=checkpoints/compromise_eighteen_20261202/max20
mod=checkpoints.compromise_eighteen_20261202.max20.packed
mkdir -p "$lane/packed"
cp /content/cg_TagChecks.lean "$g/"
cp /content/Palette.lean "$lane/"
export PYTHONPATH="$PWD/$g"
python3 -u /content/emit_window.py /content/window-free.dual.json "$lane/packed" "$mod"
tar czf /content/tri18-zero-packed-sources.tgz "$lane/packed"
logs=/content/max20-receipts
export logs
one() {
  local src=$1 name rc=0
  name=$(basename "$src" .lean)
  if [[ -s "${src%.lean}.olean" && -s "$logs/$name.rc" && $(cat "$logs/$name.rc") == 0 && ! -s "$logs/$name.log" ]]; then return; fi
  lean -j1 -M 4200 -o "${src%.lean}.olean" "$src" >"$logs/$name.log" 2>&1 || rc=$?
  if [[ -s "$logs/$name.log" ]]; then rc=1; fi
  echo "$rc" >"$logs/$name.rc"
  return "$rc"
}
export -f one
for stem in cg_FourChecks cg_BudgetTable cg_FullFour cg_MomentScore cg_TagScore cg_TagChecks; do one "$g/$stem.lean"; done
one "$lane/Palette.lean"
f=$lane/packed
printf '%s\n' "$f"/g[0-9]*.lean "$f"/weights.lean | xargs -n1 -P4 bash -ec 'one "$1"' _
one "$f/data.lean"
(printf '%s\n' "$f"/proof[0-9]*.lean | xargs -n1 -P3 bash -ec 'one "$1"' _ && one "$f/factors.lean") &
factors=$!
printf '%s\n' "$f"/p[0-9]*.lean | xargs -n1 -P4 bash -ec 'one "$1"' _
one "$f/checks.lean"
wait "$factors"
{ lean --version
  for record in "$logs"/*.rc; do
    test "$(cat "$record")" -eq 0 && test ! -s "${record%.rc}.log" || exit 1
    echo "$(basename "$record" .rc) exit=0 diagnostics=0"
  done
} >/content/tri18-zero-packed-receipt.log
tar czf /content/tri18-zero-packed-checked.tgz "$f" -C /content tri18-zero-packed-receipt.log window-free.dual.json
