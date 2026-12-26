#!/usr/bin/env bash
set -euo pipefail
mkdir -p /mnt/c/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/astra_u1_pure_linear_masterq_closure
cd /mnt/c/Users/briel/OneDrive/Documents/lean-ch
exec /home/brielms/.local/bin/codex exec \
  -m gpt-6.3-astra \
  -c model_reasoning_effort='"ultra"' \
  --skip-git-repo-check \
  -o research/dag_ch/astra_u1_pure_linear_masterq_closure/final_msg.md \
  - < research/dag_ch/astra_u1_pure_linear_masterq_closure/prompt.txt > research/dag_ch/astra_u1_pure_linear_masterq_closure/raw.log 2>&1
