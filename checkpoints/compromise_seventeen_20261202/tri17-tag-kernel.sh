#!/usr/bin/env bash
set -eu
cd /content/tri13-work
export PATH="$HOME/.elan/bin:$PATH" LEAN_PATH="$PWD"
g=checkpoints/compromise_generic_20261201
f=checkpoints/compromise_seventeen_20261202/tagminimal
mod=checkpoints.compromise_seventeen_20261202.tagminimal
logs=/content/tri17-tag-kernel
mkdir -p "$logs"
job() {
 local s=$1 name rc=0
 name=$(basename "$s" .lean)
 if [[ -f "$s" && -f "${s%.lean}.olean" && -f "$logs/$name.rc" && $(cat "$logs/$name.rc") == 0 ]]; then return 0; fi
 lean -j1 -M 4800 -o "${s%.lean}.olean" "$s" >"$logs/$name.log" 2>&1 || rc=$?
 echo "$rc" >"$logs/$name.rc"
 return "$rc"
}
export -f job
export logs
job "$g/cg_TagScore.lean"
job "$g/cg_TagChecks.lean"
while [[ ! -f "$logs/chosen" ]]; do
  for kind in zero witnessed structural; do
    if [[ -s /content/tri17-$kind.json && -f /content/tri17-$kind.rc ]]; then
      echo "/content/tri17-$kind.json" >"$logs/chosen"
      break
    fi
  done
  if [[ ! -f "$logs/chosen" ]]; then sleep 12; fi
done
python3 "$g/emit_tag_case.py" "$(cat "$logs/chosen")" "$f" "$mod"
printf '%s\n' "$f"/g[0-9]*.lean "$f"/weights.lean | xargs -P 4 -n1 bash -c 'job "$1"' _
job "$f/data.lean"
(printf '%s\n' "$f"/proof*.lean | xargs -P 2 -n1 bash -c 'job "$1"' _ && job "$f/factors.lean") &
gram_pid=$!
(printf '%s\n' "$f"/p[0-9]*.lean | xargs -P 4 -n1 bash -c 'job "$1"' _ && job "$f/checks.lean") &
score_pid=$!
wait "$gram_pid"
wait "$score_pid"
{ lean --version; for f in "$logs"/*.rc; do
    test "$(cat "$f")" -eq 0; test ! -s "${f%.rc}.log"
    echo "$(basename "$f" .rc) exit=0 diagnostics=0"
  done; } >/content/tri17-tag-receipt.log
tar czf /content/tri17-tag-checked.tgz checkpoints/compromise_seventeen_20261202/tagminimal -C /content tri17-tag-receipt.log "$(basename "$(cat "$logs/chosen")")"
