#!/usr/bin/env bash
set -euo pipefail
cd /mnt/c/Users/briel/OneDrive/Documents/lean-ch
DIR=research/dag_ch/astra_stage533b_pure_datg_lean
exec /home/brielms/.local/bin/codex exec \
  --dangerously-bypass-approvals-and-sandbox \
  -m gpt-6.3-astra \
  -c model_reasoning_effort='"ultra"' \
  --skip-git-repo-check \
  -o "$DIR/final_msg.md" \
  - < "$DIR/prompt.txt" > "$DIR/raw.log" 2>&1
