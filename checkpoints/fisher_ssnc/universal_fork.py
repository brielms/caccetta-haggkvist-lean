"""Test every losing Fisher density on each archived locally out-tournament."""
import gzip
import json
from collections import Counter
from fractions import Fraction
from pathlib import Path

import numpy as np
from scipy.optimize import linprog
from discover import game, matrices, vector


def analyze(rows, archive):
    n = len(rows)
    a = np.array([[(row >> j) & 1 for j in range(n)] for row in rows], dtype=int)
    seymour, _, _, missing, _ = matrices(a)
    k = a - a.T
    allowed = np.ones(n, dtype=bool)
    for p in archive.values():
        slack = k @ p
        if min(slack) >= 0:
            # For any second losing density r, skew symmetry forces r @ Kp = 0.
            allowed &= slack == 0
    if not np.any(missing[np.ix_(allowed, allowed)]):
        return "clique", None
    support = np.flatnonzero(allowed)
    sk = k[:, support]
    prices = {}
    for z in range(n):
        col = seymour[support, z]
        if min(col) >= 0:
            continue
        opt = linprog(col, A_ub=-sk, b_ub=np.zeros(n), A_eq=[np.ones(len(support))],
                      b_eq=[1], bounds=(0, None), method="highs-ds")
        assert opt.success
        if opt.fun < -1e-8:
            p = np.zeros(n, dtype=int)
            p[support] = vector(opt.x)
            assert min(p) >= 0 and sum(p) > 0 and min(k @ p) >= 0
            assert p @ seymour[:, z] < 0
            return "fails", {"z": z, "p": p.tolist()}
        dual = [Fraction(-float(x)).limit_denominator(10000) for x in opt.ineqlin.marginals]
        assert min(dual) >= 0
        assert all(sum(int(t) * d for t, d in zip(coeffs, dual)) <= int(c)
                   for coeffs, c in zip(sk.T, col))
        prices[z] = {i: str(d) for i, d in enumerate(dual) if d}
    return "columns", prices


def run():
    sizes = {}
    first = {}
    with gzip.open("fork_census.jsonl.gz", "rt") as data, gzip.GzipFile(
            "universal_fork_cases.jsonl.gz", "wb", mtime=0) as output:
        for i, line in enumerate(data, 1):
            rows, archive = json.loads(line)
            method, bad = analyze(rows, archive)
            sizes.setdefault(len(rows), Counter())[method] += 1
            if method == "fails" and str(len(rows)) not in first:
                first[str(len(rows))] = [rows, bad]
            output.write((json.dumps([rows, method, bad], separators=(",", ":")) + "\n").encode())
            if i % 5000 == 0:
                print(i, flush=True)
    Path("universal_fork_summary.json").write_text(json.dumps(
        {"sizes": sizes, "first": first}, indent=2) + "\n")


if __name__ == "__main__":
    run()
