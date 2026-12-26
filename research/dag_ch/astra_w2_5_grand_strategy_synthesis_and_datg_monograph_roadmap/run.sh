#!/usr/bin/env bash
set -euo pipefail
cd /mnt/c/Users/briel/OneDrive/Documents/lean-ch
D=research/dag_ch/astra_w2_5_grand_strategy_synthesis_and_datg_monograph_roadmap
exec /home/brielms/.local/bin/codex exec \
  -m gpt-6.3-astra \
  -c model_reasoning_effort='"ultra"' \
  --skip-git-repo-check \
  -o "$D/final_msg.md" \
  - < "$D/prompt.txt" > "$D/raw.log" 2>&1
