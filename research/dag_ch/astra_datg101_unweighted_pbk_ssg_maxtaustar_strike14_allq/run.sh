#!/usr/bin/env bash
set -euo pipefail
cd /mnt/c/Users/briel/OneDrive/Documents/lean-ch
DIR=research/dag_ch/astra_datg101_unweighted_pbk_ssg_maxtaustar_strike14_allq
exec /home/brielms/.local/bin/codex exec \
  -m gpt-6.3-astra \
  -c model_reasoning_effort='"ultra"' \
  --skip-git-repo-check \
  -o "$DIR/final_msg.md" \
  - < "$DIR/prompt.txt" > "$DIR/raw.log" 2>&1
