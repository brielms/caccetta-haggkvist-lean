#!/usr/bin/env bash
set -euo pipefail
mkdir -p /mnt/c/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/astra_u3_frontier3_lpcob_weighted_eulerian_ch4
cd /mnt/c/Users/briel/OneDrive/Documents/lean-ch
exec /home/brielms/.local/bin/codex exec \
  -m gpt-6.3-astra \
  -c model_reasoning_effort='"ultra"' \
  --skip-git-repo-check \
  -o research/dag_ch/astra_u3_frontier3_lpcob_weighted_eulerian_ch4/final_msg.md \
  - < research/dag_ch/astra_u3_frontier3_lpcob_weighted_eulerian_ch4/prompt.txt > research/dag_ch/astra_u3_frontier3_lpcob_weighted_eulerian_ch4/raw.log 2>&1
