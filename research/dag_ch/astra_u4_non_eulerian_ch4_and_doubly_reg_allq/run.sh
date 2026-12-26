#!/usr/bin/env bash
set -euo pipefail
mkdir -p /mnt/c/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/astra_u4_non_eulerian_ch4_and_doubly_reg_allq
cd /mnt/c/Users/briel/OneDrive/Documents/lean-ch
exec /home/brielms/.local/bin/codex exec \
  -m gpt-6.3-astra \
  -c model_reasoning_effort='"ultra"' \
  --skip-git-repo-check \
  -o research/dag_ch/astra_u4_non_eulerian_ch4_and_doubly_reg_allq/final_msg.md \
  - < research/dag_ch/astra_u4_non_eulerian_ch4_and_doubly_reg_allq/prompt.txt > research/dag_ch/astra_u4_non_eulerian_ch4_and_doubly_reg_allq/raw.log 2>&1
