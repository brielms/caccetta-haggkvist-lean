#!/usr/bin/env bash
set -euo pipefail
export OMP_NUM_THREADS=1
export OPENBLAS_NUM_THREADS=1
export MALLOC_ARENA_MAX=2
cd /mnt/c/Users/briel/OneDrive/Documents/lean-ch
D=research/dag_ch/astra_w4_4_odd_return_kappa_d2_and_c4_opposite_ch
exec /home/brielms/.local/bin/codex exec resume \
  -c model_reasoning_effort='"ultra"' \
  --skip-git-repo-check \
  -o "$D/final_msg.md" \
  01a2b065-002a-70c0-b223-85c65d902168 \
  "Continue from your exact previous state without repeating completed work. Keep peak Python RSS under 600 MB. Finish writing report.md and verify_astra_w4_4.py, run exact verification (EXIT=0, 0 warnings, no __pycache__), and conclude with your concise final summary." >> "$D/raw.log" 2>&1
