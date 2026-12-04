#!/usr/bin/env bash
set -eu
cd /content
mkdir -p tri17-weight-transport
cd tri17-weight-transport
tar xzf /content/tri17-weight-transport.tgz
cd checkpoints/compromise_generic_20261201
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
python3 - <<'PY'
import json
from pathlib import Path
from transfer_case import transfer
for filename in ("tri17-pathband-5-6.json","tri17-lastpaths-12-1-any-any-any-any.json","tri17-refine-2-0-13-any-any-any-any.json"):
    cert=json.loads((Path("/content")/filename).read_text())
    minimum,samples=transfer(cert,51,17,18,1)
    assert minimum==cert["minimum"],(minimum,cert["minimum"])
    print(filename,samples,"exact minimum",minimum,flush=True)
PY
