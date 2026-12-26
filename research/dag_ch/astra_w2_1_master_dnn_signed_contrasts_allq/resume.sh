#!/usr/bin/env bash
set -euo pipefail
export OMP_NUM_THREADS=1
export OPENBLAS_NUM_THREADS=1
export MALLOC_ARENA_MAX=2
cd /mnt/c/Users/briel/OneDrive/Documents/lean-ch
D=research/dag_ch/astra_w2_1_master_dnn_signed_contrasts_allq
exec /home/brielms/.local/bin/codex exec resume \
  -c model_reasoning_effort='"ultra"' \
  --skip-git-repo-check \
  -o "$D/final_msg.md" \
  01a2b000-76ac-7ae1-a26b-a6f6fb1615a7 \
  "Your previous turn was interrupted by a temporary WSL container restart. Continue seamlessly right where you left off to finish both deliverables (report.md and verify_astra_w2_1.py, audited with /home/brielms/.venvs/dag_ch/bin/python -u -B -W error, exit 0, 0 warnings, exact arithmetic). Keep Python memory usage under 800 MB." >> "$D/raw.log" 2>&1
