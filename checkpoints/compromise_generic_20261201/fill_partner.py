"""Subdivide the last high-path profiles and retain exact ordinary interval certificates."""
import argparse
import json
import os
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from itertools import groupby
from pathlib import Path

from partner_cover import matches, profiles


def solve_cell(item, script, directory, seconds):
    (k,b,j),pending = item
    todo = [list(pending)]
    while todo:
        values = todo.pop()
        l,h = values[0],values[-1]
        stem = directory/f"tri17-fill-{k}-{b}-{j}-{l}-{h}"
        output = stem.with_suffix(".json")
        if output.is_file():
            continue
        command = [sys.executable,"-u",str(script),"51","17","18","1","plain",
                   "--indegree",str(j),str(j),"--port","in","0",str(k),str(k),
                   "--port","in","2",str(b),str(b),"--port","out","3",str(l),str(h),
                   "--seconds",str(seconds),"--out",str(output)]
        log = stem.with_suffix(".log")
        if not log.exists():
            print("testing",k,b,j,l,h,flush=True)
            with log.open("w") as handle:
                result = subprocess.run(command,stdout=handle,stderr=subprocess.STDOUT)
            if result.returncode and "No positive exact margin" not in log.read_text():
                raise RuntimeError(f"Solver failed. See {log}")
        if output.is_file():
            print("certificate",k,b,j,l,h,flush=True)
        elif len(values)>1:
            split = len(values)//2
            todo.extend([values[split:],values[:split]])
        else:
            print("open point",k,b,j,l,flush=True)


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--solver",type=Path,required=True)
    p.add_argument("--outdir",type=Path,default=Path("/content"))
    p.add_argument("--seconds",type=int,default=90)
    p.add_argument("--workers",type=int,default=3)
    p.add_argument("indices",type=Path,nargs="+")
    a=p.parse_args()
    existing=[v for f in a.indices for v in json.loads(f.read_text())]
    missing=sorted(p for p in profiles() if p[0]>=12 and not any(matches(p,c) for c in existing))
    items=[(key,[p[3] for p in grp]) for key,grp in groupby(missing,key=lambda p:p[:3])]
    os.environ.update(OPENBLAS_NUM_THREADS="1",OMP_NUM_THREADS="1")
    print("uncovered profiles",len(missing),"anchor types",len(items),flush=True)
    with ThreadPoolExecutor(max_workers=a.workers) as pool:
        for _ in pool.map(lambda item:solve_cell(item,a.solver,a.outdir,a.seconds),items):
            pass
