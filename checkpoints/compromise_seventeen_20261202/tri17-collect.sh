#!/usr/bin/env bash
set -eu
cd /content/tri13-work
export PATH="$HOME/.elan/bin:$PATH"
lane=checkpoints/compromise_seventeen_20261202
logs=/content/tri17-kernel
cd /content
for h in 19 20 21; do
  until [[ -f "$logs/high-$h.rc" ]]; do sleep 8; done
  test "$(cat "$logs/high-$h.rc")" -eq 0
  test ! -s "$logs/high-$h.log"
done
cd /content/tri13-work
{ lean --version; for h in 19 20 21; do echo "maximum=$h exit=0 diagnostics=0"; done; } > /content/tri17-high-receipt.log
tar czf /content/tri17-high-checked.tgz "$lane/cases" -C /content tri17-high-receipt.log tri17-high-{19,20,21}.{log,dual.json}
for i in $(seq 1 15); do
  until [[ -f "$logs/pos-$i.rc" ]]; do sleep 8; done
  test "$(cat "$logs/pos-$i.rc")" -eq 0
  test ! -s "$logs/pos-$i.log"
done
{ lean --version; for i in $(seq 1 15); do echo "returns=$i exit=0 diagnostics=0"; done; } > /content/tri17-positive-receipt.log
tar czf /content/tri17-positive-checked.tgz "$lane/split" -C /content tri17-positive-receipt.log tri17-pos-*.{log,dual.json} tri17-transfer-*-*.log tri17-split-ray.log