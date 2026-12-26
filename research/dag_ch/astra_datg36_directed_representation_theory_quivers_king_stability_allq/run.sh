#!/usr/bin/env bash
set -euo pipefail
cd /mnt/c/Users/briel/OneDrive/Documents/lean-ch
DIR=research/dag_ch/astra_datg36_directed_representation_theory_quivers_king_stability_allq
exec /home/brielms/.local/bin/codex exec \
  -m gpt-6.3-astra \
  -c model_reasoning_effort='"ultra"' \
  --skip-git-repo-check \
  -o "$DIR/final_msg.md" \
  - < "$DIR/prompt.txt" > "$DIR/raw.log" 2>&1
