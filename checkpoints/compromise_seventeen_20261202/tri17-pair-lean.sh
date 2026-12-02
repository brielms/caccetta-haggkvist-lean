#!/usr/bin/env bash
set -eu
cd /content
mkdir -p tri17-pair-work
cd tri17-pair-work
tar xzf /content/tri13-kernel.tgz
tar xzf /content/tri17-pair-lean.tgz
export PATH="$HOME/.elan/bin:$PATH" LEAN_PATH="$PWD"
if [[ ! -x "$HOME/.elan/bin/elan" ]]; then
 curl --retry 3 -fsSL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -o /content/tri17-pair-elan.sh
 sh /content/tri17-pair-elan.sh -y --default-toolchain none
fi
elan toolchain install "$(tr -d '\r\n ' < lean-toolchain)"
lean --version
g=checkpoints/compromise_generic_20261201
lane=checkpoints/compromise_seventeen_20261202
for m in cg_FourChecks cg_BudgetTable cg_FullFour cg_MomentScore cg_TagScore cg_PairedScore cg_PairedChecks; do
 lean -j1 -o "$g/$m.olean" "$g/$m.lean" >"/content/tri17-pair-$m-lean.log" 2>&1
 test ! -s "/content/tri17-pair-$m-lean.log"
done
one() {
 path=$1;stem=${path%.lean};log="/content/tri17-pair-lean-$(basename "$(dirname "$path")")/$(basename "$stem")"
 if [[ -s "$stem.olean" && -s "$log.rc" && $(cat "$log.rc") == 0 ]]; then return; fi
 rc=0
 lean -j1 -M 4000 -o "$stem.olean" "$path" >"$log.log" 2>&1 || rc=$?
 test "$rc" -eq 0 && test ! -s "$log.log" || rc=1
 echo "$rc" >"$log.rc"; return "$rc"
}
export -f one
for t in 7 8 9 10; do
 f="$lane/paired/t$t"; mod=checkpoints.compromise_seventeen_20261202.paired.t$t
 mkdir -p "/content/tri17-pair-lean-t$t"
 python3 "$g/emit_paired_case.py" "/content/tri17-pair-$t-four.json" "$f" "$mod"
 one "$f/data.lean"
done
for t in 7 8 9 10; do
 f="$lane/paired/t$t"
 printf '%s\n' "$f"/p[0-9]*.lean | xargs -n1 -P6 bash -c 'one "$1"' _
 one "$f/checks.lean"
 logs="/content/tri17-pair-lean-t$t"
 { lean --version; for p in "$logs"/*.rc; do test "$(cat "$p")" -eq 0 && test ! -s "${p%.rc}.log" || exit 1; echo "$(basename "$p" .rc) exit=0 diagnostics=0"; done; } >"/content/tri17-t$t-receipt.log"
 tar czf "/content/tri17-t$t-checked.tgz" "$f" -C /content "tri17-t$t-receipt.log"
done
