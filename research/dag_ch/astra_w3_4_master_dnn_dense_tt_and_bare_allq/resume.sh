#!/usr/bin/env bash
set -euo pipefail
export OMP_NUM_THREADS=1
export OPENBLAS_NUM_THREADS=1
export MALLOC_ARENA_MAX=2
cd /mnt/c/Users/briel/OneDrive/Documents/lean-ch
D=research/dag_ch/astra_w3_4_master_dnn_dense_tt_and_bare_allq
exec /home/brielms/.local/bin/codex exec resume \
  -c model_reasoning_effort='"ultra"' \
  --skip-git-repo-check \
  -o "$D/final_msg.md" \
  01a2b058-7e76-76a1-9585-6b7ef1df9025 \
  "Continue from your exact previous state without repeating completed work. Keep peak Python RSS under 600 MB. Finish writing report.md and verify_astra_w3_4.py, run exact verification (EXIT=0, 0 warnings, no __pycache__), and conclude with your concise final summary." >> "$D/raw.log" 2>&1
