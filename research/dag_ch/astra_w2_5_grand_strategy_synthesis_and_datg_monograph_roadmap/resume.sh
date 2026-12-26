#!/usr/bin/env bash
set -euo pipefail
export OMP_NUM_THREADS=1
export OPENBLAS_NUM_THREADS=1
export MALLOC_ARENA_MAX=2
cd /mnt/c/Users/briel/OneDrive/Documents/lean-ch
D=research/dag_ch/astra_w2_5_grand_strategy_synthesis_and_datg_monograph_roadmap
exec /home/brielms/.local/bin/codex exec resume \
  -c model_reasoning_effort='"ultra"' \
  --skip-git-repo-check \
  -o "$D/final_msg.md" \
  01a2b009-eb72-7543-a69e-0d0a46511451 \
  "Your previous turn was interrupted by a temporary WSL container restart. Continue seamlessly right where you left off to finish both deliverables (report.md and verify_astra_w2_5.py, audited with /home/brielms/.venvs/dag_ch/bin/python -u -B -W error, exit 0, 0 warnings, exact arithmetic). Keep Python memory usage under 800 MB." >> "$D/raw.log" 2>&1
