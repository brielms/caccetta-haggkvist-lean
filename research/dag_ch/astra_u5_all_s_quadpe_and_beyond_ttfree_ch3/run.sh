#!/usr/bin/env bash
set -euo pipefail
mkdir -p /mnt/c/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/astra_u5_all_s_quadpe_and_beyond_ttfree_ch3
cd /mnt/c/Users/briel/OneDrive/Documents/lean-ch
exec /home/brielms/.local/bin/codex exec \
  -m gpt-6.3-astra \
  -c model_reasoning_effort='"ultra"' \
  --skip-git-repo-check \
  -o research/dag_ch/astra_u5_all_s_quadpe_and_beyond_ttfree_ch3/final_msg.md \
  - < research/dag_ch/astra_u5_all_s_quadpe_and_beyond_ttfree_ch3/prompt.txt > research/dag_ch/astra_u5_all_s_quadpe_and_beyond_ttfree_ch3/raw.log 2>&1
