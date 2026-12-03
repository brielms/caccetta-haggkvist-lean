"""Look for a payoff-maximizing symmetric equilibrium with a violated Seymour column."""
import gzip
import json
from ast import literal_eval
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

import numpy as np
import z3
from skew_followup import adj


def test(rows):
    a = adj(rows)
    cost = np.eye(len(a), dtype=int) + a + 2 * a.T
    p = [z3.Real(f"p{i}") for i in range(len(a))]
    value = z3.Real("v")
    solver = z3.SolverFor("QF_LRA")
    solver.set(timeout=5000)
    solver.add(z3.Sum(p) == 1, *[x >= 0 for x in p], value > 1)
    for pi, row in zip(p, cost):
        entry = z3.Sum([int(k)*x for k, x in zip(row, p) if k])
        solver.add(entry <= value, z3.Or(pi == 0, entry == value))
    status = solver.check()
    report = {"status": str(status)}
    if status == z3.sat:
        model = solver.model()
        report.update(p=[str(model.eval(x)) for x in p], v=str(model.eval(value)))
    return rows, report


if __name__ == "__main__":
    data = json.loads(Path("skew_summary.json").read_text())
    archive = {tuple(case["rows"]) for case in data["saturated_archive"]}
    extra = {tuple(literal_eval(k)) for k in data["saturated_extra"]}
    with ProcessPoolExecutor(max_workers=5) as pool:
        results = dict(pool.map(test, sorted(archive | extra), chunksize=3))
    with gzip.GzipFile("nash_bad.jsonl.gz", "wb", mtime=0) as out:
        for k, v in results.items():
            out.write((json.dumps([k,v])+"\n").encode())
    print({k: dict(Counter(results[r]["status"] for r in group))
           for k, group in [("archive", archive), ("extra", extra)]}, flush=True)
