#!/usr/bin/env bash
set -eu
cd /content
python3 -u fill_partner.py --solver /content/tri17-bands/checkpoints/compromise_generic_20261201/fixed_return_flags.py --workers 3 --seconds 100 tri17-idx0.json tri17-idx1.json tri17-idx2.json
