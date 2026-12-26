#!/usr/bin/env bash
set -euo pipefail
mkdir -p /mnt/c/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/astra_u6_sovereign_datg_field_and_full_ch_synthesis
cd /mnt/c/Users/briel/OneDrive/Documents/lean-ch
exec /home/brielms/.local/bin/codex exec \
  -m gpt-6.3-astra \
  -c model_reasoning_effort='"ultra"' \
  --skip-git-repo-check \
  -o research/dag_ch/astra_u6_sovereign_datg_field_and_full_ch_synthesis/final_msg.md \
  - < research/dag_ch/astra_u6_sovereign_datg_field_and_full_ch_synthesis/prompt.txt > research/dag_ch/astra_u6_sovereign_datg_field_and_full_ch_synthesis/raw.log 2>&1
