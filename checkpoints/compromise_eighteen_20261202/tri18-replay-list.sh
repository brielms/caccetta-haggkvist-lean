#!/usr/bin/env bash
set -eu
cd /content
run() {
  local label=$1 cert metadata kind=ordinary marker
  case "$label" in
    h*) marker=tri18-high-${label#h}; cert="$marker.dual.json" ;;
    r*) marker=tri18-rho-${label#r}; cert="$marker.dual.json" ;;
    t*) marker=tri18-zero-pair-${label#t}; cert="$marker.json"; kind=paired ;;
  esac
  until [[ -f "$marker.rc" ]]; do sleep 8; done
  if [[ ! -s "$cert" && -s "$marker-witness.dual.json" ]]; then cert="$marker-witness.dual.json"; fi
  if [[ ! -s "$cert" ]]; then echo "No certificate for $label"; return 0; fi
  if [[ $kind == paired ]] && python3 -c 'import json,sys;sys.exit(not bool(json.load(open(sys.argv[1])).get("squares")))' "$cert"; then
    echo "Paired square replay still required for $label"; return 0
  fi
  local rc=0
  bash /content/tri18-replay.sh "$label" "/content/$cert" "$kind" >"/content/tri18-proof-$label.log" 2>&1 || rc=$?
  echo "$rc" >"/content/tri18-proof-$label.rc"
  return "$rc"
}
export -f run
printf '%s\n' "$@" | xargs -n1 -P2 bash -ec 'run "$1"' _
