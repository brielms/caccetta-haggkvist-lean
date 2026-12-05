#!/usr/bin/env bash
# Run from the lean-ch repository root.
set -euo pipefail
export PATH="$HOME/.elan/bin:$PATH"

replay_capstone() {
  local base="${CH_FRONTIER_DIR:-.lake/ch-frontier}"
  mkdir -p "$base"
  local receipt
  receipt=$(mktemp -d "$base/replay.XXXXXXXX")
  local log="$receipt/Capstone.log"
  local status=0
  CH_CATALOG_TRACE_FILE="${CH_CATALOG_TRACE_FILE:-$receipt/catalog.trace}" \
    lake env lean checkpoints/shen_extension/Capstone.lean 2>&1 | tee "$log" || status=$?
  if ((status != 0)); then
    if python checkpoints/shen_extension/report_family_frontier.py "$log" > "$receipt/frontier.tmp"; then
      mv "$receipt/frontier.tmp" "$receipt/frontier.json"
      echo "Exact open contexts indexed in $receipt/frontier.json"
    else
      rm -f -- "$receipt/frontier.tmp"
      echo "Check the Lean diagnostics in $log" >&2
    fi
  fi
  echo "Lean replay log in $log"
  return "$status"
}

if [[ ${1:-} == --replay ]]; then
  replay_capstone
  exit
fi

# Compile one checkpoint file (marker read by checkpoints/shen_extension/replay_inputs.py).
# Delegate dependency discovery, content-key skipping, and parallel DAG compilation
# to tools/build_capstone.py so CI never maintains a manual 1,500-file list.
py="${PYTHON:-python3}"
command -v "$py" >/dev/null 2>&1 || py=python

build_args=(--jobs "${CH_BUILD_JOBS:-3}")
if [[ -n ${CH_STRICT_LINT:-} ]]; then
  build_args+=(--strict)
fi
if [[ -n ${CH_WARNING_AS_ERROR:-} ]]; then
  build_args+=(--warning-as-error)
fi

"$py" tools/build_capstone.py "${build_args[@]}"

if [[ ${1:-} == --build-only ]]; then
  exit 0
fi

replay_capstone
