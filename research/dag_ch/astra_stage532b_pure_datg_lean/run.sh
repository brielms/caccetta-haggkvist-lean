#!/usr/bin/env bash
set -euo pipefail
export OMP_NUM_THREADS=1
export OPENBLAS_NUM_THREADS=1
export MALLOC_ARENA_MAX=2
cd /mnt/c/Users/briel/OneDrive/Documents/lean-ch
D=research/dag_ch/astra_stage532b_pure_datg_lean
exec /home/brielms/.local/bin/codex exec \
  --dangerously-bypass-approvals-and-sandbox \
  -m gpt-6.3-astra \
  -c model_reasoning_effort='"ultra"' \
  --skip-git-repo-check \
  -o "$D/final_msg.md" \
  - < "$D/prompt.txt" > "$D/raw.log" 2>&1
