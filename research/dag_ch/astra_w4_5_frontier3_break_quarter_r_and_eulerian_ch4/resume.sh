#!/usr/bin/env bash
set -euo pipefail
export OMP_NUM_THREADS=1
export OPENBLAS_NUM_THREADS=1
export MALLOC_ARENA_MAX=2
cd /mnt/c/Users/briel/OneDrive/Documents/lean-ch
D=research/dag_ch/astra_w4_5_frontier3_break_quarter_r_and_eulerian_ch4
exec /home/brielms/.local/bin/codex exec resume \
  -c model_reasoning_effort='"ultra"' \
  --skip-git-repo-check \
  -o "$D/final_msg.md" \
  01a2b068-ba13-7df3-b268-146764e23dfd \
  "Continue from your exact previous state without repeating completed work. Keep peak Python RSS under 600 MB. Finish writing report.md and verify_astra_w4_5.py, run exact verification (EXIT=0, 0 warnings, no __pycache__), and conclude with your concise final summary." >> "$D/raw.log" 2>&1
