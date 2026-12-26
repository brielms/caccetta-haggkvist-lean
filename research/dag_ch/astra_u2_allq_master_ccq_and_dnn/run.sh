#!/usr/bin/env bash
set -euo pipefail
mkdir -p /mnt/c/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/astra_u2_allq_master_ccq_and_dnn
cd /mnt/c/Users/briel/OneDrive/Documents/lean-ch
exec /home/brielms/.local/bin/codex exec \
  -m gpt-6.3-astra \
  -c model_reasoning_effort='"ultra"' \
  --skip-git-repo-check \
  -o research/dag_ch/astra_u2_allq_master_ccq_and_dnn/final_msg.md \
  - < research/dag_ch/astra_u2_allq_master_ccq_and_dnn/prompt.txt > research/dag_ch/astra_u2_allq_master_ccq_and_dnn/raw.log 2>&1
