"""Find a proper deletion that lifts *every* child Fisher--Seymour certificate."""
import gzip
import json
from collections import Counter
from fractions import Fraction
from pathlib import Path

import numpy as np
from scipy.optimize import linprog
from discover import matrices, vector


def column_certificate(gains, cost):
    # Columns of gains are nonnegative against the allowed child strategies.
    if np.all(cost >= 0):
        return {}
    direct = np.flatnonzero(np.all(gains <= cost[:, None], axis=0))
    if len(direct):
        return {int(direct[0]): "1"}
    n = len(cost)
    ans = linprog(cost, A_ub=-gains.T, b_ub=np.zeros(gains.shape[1]),
                  A_eq=[np.ones(n)], b_eq=[1], bounds=(0, None), method="highs-ds")
    assert ans.success
    if ans.fun < -1e-8:
        p = vector(ans.x)
        assert min(p) >= 0 and min(p @ gains) >= 0 and p @ cost < 0
        return None
    y = [Fraction(-float(v)).limit_denominator(10000) for v in ans.ineqlin.marginals]
    assert min(y) >= 0
    assert all(sum(int(x) * t for x, t in zip(row, y)) <= int(c) for row, c in zip(gains, cost))
    return {i: str(v) for i, v in enumerate(y) if v}


def base(rows, a, seymour):
    n = len(rows)
    if not all(rows):
        return "sink"
    if np.all(a + a.T + np.eye(n, dtype=int) == 1):
        return "tournament"
    if np.all((seymour + a) >= a.T):
        return "triangle_covered"
    # A cycle of locally dominated successors suffices even if some rows have no sink.
    heads = {}
    for i, mask in enumerate(rows):
        for j in range(n):
            if mask & (1 << j) and not (mask & rows[j]):
                heads[i] = j
                break
    for v in heads:
        seen = set()
        while v in heads:
            if v in seen:
                return "dominated_cycle"
            seen.add(v)
            v = heads[v]
    return None


def analyze(rows):
    n = len(rows)
    a = np.array([[(row >> j) & 1 for j in range(n)] for row in rows], dtype=int)
    sey = matrices(a)[0]
    initial = base(rows, a, sey)
    if initial:
        return initial, None
    k = a.T - a
    for z in range(n):
        kept = [i for i in range(n) if i != z]
        b = a[np.ix_(kept, kept)]
        gains = np.column_stack((b.T - b, matrices(b)[0]))
        certs = []
        for g in (k, sey):
            d = column_certificate(gains, g[kept, z])
            if d is None:
                break
            certs.append(d)
        if len(certs) == 2:
            return "universal_deletion", {"z": z, "multipliers": certs}
    return "irreducible", None


if __name__ == "__main__":
    stats = Counter()
    residual = []
    with gzip.open("fork_census.jsonl.gz", "rt") as f, gzip.GzipFile(
            "fork_induction_cases.jsonl.gz", "wb", mtime=0) as save:
        for i, line in enumerate(f, 1):
            rows, _ = json.loads(line)
            method, z = analyze(rows)
            stats[method] += 1
            save.write((json.dumps([rows, method, z], separators=(",", ":")) + "\n").encode())
            if method == "irreducible":
                residual.append(rows)
            if i % 5000 == 0:
                print(i, stats, flush=True)
    Path("fork_deletion_summary.json").write_text(json.dumps(
        {"counts": stats, "irreducible": residual}, indent=2) + "\n")
