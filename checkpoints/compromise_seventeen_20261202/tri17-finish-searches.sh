#!/usr/bin/env bash
set -eu
# End remaining speculative degree-17 searches after the unconditional graph theorem passed.
python3 - <<'PY'
import os, signal
from pathlib import Path

jobs = {"tri17-smallcap.sh","tri17-pivot-small.sh","tri17-floors.sh","tri17-rank.sh","tri17-holes.sh",
        "tri17-uniform.sh","tri17-parentcap.sh","tri17-counts.sh","tri17-manyheads.sh","tri17-faces.sh",
        "tri17-refine.sh","tri17-narrow.sh","tri17-lastpaths.sh","tri17-pathband.sh","tri17-boxes.sh"}
parents = {}
selected = set()
for entry in Path("/proc").glob("[0-9]*"):
    try:
        fields = (entry/"stat").read_text().rsplit(")",1)[1].split()
        pid = int(entry.name)
        parents[pid] = int(fields[1])
        argv = (entry/"cmdline").read_bytes().split(b"\0")
        if len(argv)>=2 and Path(os.fsdecode(argv[0])).name == "bash" and Path(os.fsdecode(argv[1])).name in jobs:
            selected.add(pid)
    except (OSError,IndexError,ValueError):
        continue
while True:
    more={pid for pid,ppid in parents.items() if ppid in selected}-selected
    if not more:break
    selected.update(more)
for pid in selected:
    try: os.kill(pid,signal.SIGTERM)
    except ProcessLookupError:pass
print("Stopped",len(selected),"processes in this checkpoint's solver jobs")
PY
