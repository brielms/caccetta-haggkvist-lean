#!/usr/bin/env bash
set -euo pipefail
mkdir -p /mnt/c/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/astra_wave10_v11_strategy
cd /mnt/c/Users/briel/OneDrive/Documents/lean-ch
exec /home/brielms/.local/bin/codex exec \
  -m gpt-6.3-astra \
  -c model_reasoning_effort='"ultra"' \
  --skip-git-repo-check \
  -o research/dag_ch/astra_wave10_v11_strategy/astra_v11_final_msg.md \
  - < research/dag_ch/astra_wave10_v11_strategy/astra_v11_prompt.txt > research/dag_ch/astra_wave10_v11_strategy/astra_v11_raw.log 2>&1
