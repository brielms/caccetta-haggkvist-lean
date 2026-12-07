#!/usr/bin/env bash
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$SCRIPT_DIR"

if [ -x "$HOME/.local/bin/tectonic" ]; then
  "$HOME/.local/bin/tectonic" --keep-logs main.tex
elif command -v tectonic >/dev/null 2>&1; then
  tectonic --keep-logs main.tex
elif command -v pdflatex >/dev/null 2>&1; then
  pdflatex -interaction=nonstopmode main.tex
  pdflatex -interaction=nonstopmode main.tex
else
  echo "ERROR: Neither tectonic nor pdflatex found." >&2
  exit 1
fi
