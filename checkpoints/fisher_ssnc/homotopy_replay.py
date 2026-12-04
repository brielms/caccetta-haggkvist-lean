"""Independently replay downloaded homotopy, Fisher-face and deletion certificates.
Run in this directory with Python and NumPy. No LP or SMT solver is used.
"""
import gzip
import itertools
import json
from collections import Counter
from fractions import Fraction
from pathlib import Path

import numpy as np

GRID = tuple(map(Fraction, ("0", "1/4", "1/2", "3/4", "9/10", "1")))


def lines(name):
    with gzip.open(name + ".jsonl.gz", "rt") as data:
        yield from map(json.loads, data)


def adjacency(rows):
    n = len(rows)
    return np.array([[(r >> j) & 1 for j in range(n)] for r in rows], dtype=int)


def second(rows):
    n = len(rows)
    masks = []
    for i, targets in enumerate(rows):
        reached = 0
        for u in range(n):
            if (targets >> u) & 1:
                reached |= rows[u]
        masks.append(reached & ~(targets | (1 << i)))
    return adjacency(masks)


def simplex(values):
    p = np.array(values, dtype=object)
    assert min(p) >= 0 and sum(p) > 0
    return p


def saddle(cert, matrix):
    p, w = (simplex(cert[k]) for k in ("p", "w"))
    t = Fraction(cert["t"])
    assert min(p @ matrix) * t.denominator == sum(p) * t.numerator
    assert max(matrix @ w) * t.denominator == sum(w) * t.numerator
    return t


def costs(a, t):
    b, h = t.denominator, t.numerator
    return b * (1 - np.eye(len(a), dtype=int)) - (2*b+h)*a - (b-h)*a.T


def check_homotopy():
    covers = {tuple(e["rows"]): e["cover"] for e in json.loads(
        Path("mixed_law_covers.json").read_text())["covers"]}
    counts = Counter()
    for (rows, _, case), (host, faces) in zip(lines("homotopy_cases"), lines("homotopy_faces"), strict=True):
        assert rows == host
        a, b = adjacency(rows), second(rows)
        assert not np.any(a * a.T) and not np.any(b * a.T)
        k = a.T - a
        law = b - a
        start, end = costs(a, Fraction(0)), costs(a, Fraction(1))
        assert saddle(case["common_cost"], np.column_stack((start, end))) >= 0
        for j, t in enumerate(GRID):
            assert saddle(case["cost"][j], costs(a, t)) >= 0
            assert saddle(case["law"][j], t.denominator*law+t.numerator*k) >= 0
        opt = Fraction(case["cost"][0]["t"])
        targets = {"losing_cost": (start, k), "common_exact_law": (law, law+k),
                   "optimal_start_to_end": (opt.denominator*start-opt.numerator, end)}
        for tag, pair in targets.items():
            margin = saddle(faces[tag], np.column_stack(pair))
            counts[tag + "_fail"] += int(margin < 0)
        if Fraction(faces["common_exact_law"]["t"]) < 0:
            pieces = covers.pop(tuple(rows))
            cursor = Fraction(0)
            for part in pieces:
                lo, hi = Fraction(part["left"]), Fraction(part["right"])
                assert cursor == lo < hi <= 1
                cursor = hi
                points = [simplex(p) for p in part["controls"]]
                d = len(points)-1
                assert 0 <= d <= 2
                for index in range(d+2):
                    coeff = np.zeros(len(a), dtype=object)
                    for j, endpoint, factor in ((index, lo, d+1-index), (index-1, hi, index)):
                        if factor:
                            p = points[j]
                            coeff += (p @ (law * endpoint.denominator + k * endpoint.numerator)
                                      * Fraction(factor, int(sum(p))*endpoint.denominator))
                    assert min(coeff) >= 0
                counts["bernstein_intervals"] += 1
            assert cursor == 1
        counts["hosts"] += 1
    assert not covers
    return counts


def dominates(cost, generators, prices):
    total = np.zeros_like(cost, dtype=object)
    for key, value in prices.items():
        d = Fraction(value)
        assert d >= 0
        total += generators[:, int(key)] * d
    assert min(cost - total) >= 0


def circular_substitution(a):
    n = len(a)
    for triple in itertools.combinations(range(n), 3):
        t = list(triple)
        inner = a[np.ix_(t, t)]
        if not np.all(inner.sum(1) == 1):
            continue
        rest = [v for v in range(n) if v not in t]
        if not all(len({(a[u, v], a[v, u]) for u in t}) == 1 for v in rest):
            continue
        reps = [t[0], *rest]
        q = a[np.ix_(reps, reps)]
        if np.all(q.sum(1) == 1) and np.all(q.sum(0) == 1):
            visited = set()
            i = 0
            while i not in visited:
                visited.add(i)
                i = int(np.flatnonzero(q[i])[0])
            if len(visited) == len(q):
                return len(q)
    raise AssertionError("expected a directed cycle with a triangle block")


def check_fork():
    counts = Counter()
    for ((rows, archive), (other, universal, cert), (third, base, deletion), (fourth, common)) in zip(
            lines("fork_census"), lines("universal_fork_cases"), lines("fork_induction_cases"),
            lines("critical_fork"), strict=True):
        assert rows == other == third == fourth
        n = len(rows)
        a = adjacency(rows)
        assert not np.any(a * a.T)
        assert all(a[i,j] or a[j,i] for u in range(n)
                   for i,j in itertools.combinations(np.flatnonzero(a[u]), 2))
        m = second(rows) - a
        sk = a.T - a
        candidates = list(archive.values()) + ([common["game"]["p"]] if "game" in common else [])
        assert any(min(simplex(p) @ sk) >= 0 and min(simplex(p) @ m) >= 0 for p in candidates)
        if universal == "fails":
            p = simplex(cert["p"])
            assert min(p @ sk) >= 0 and (p @ m)[cert["z"]] < 0
            counts["bad_density"] += 1
        else:
            allowed = np.ones(n, dtype=bool)
            for p in archive.values():
                slack = simplex(p) @ sk
                if min(slack) >= 0:
                    allowed &= slack == 0
            if universal == "clique":
                assert all(a[i,j] or a[j,i] for i,j in itertools.combinations(np.flatnonzero(allowed), 2))
            else:
                assert universal == "columns"
                for z in range(n):
                    dominates(m[allowed,z], sk[allowed,:], cert.get(str(z), {}))
        if base == "universal_deletion":
            z = deletion["z"]
            keep = [i for i in range(n) if i != z]
            b = a[np.ix_(keep,keep)]
            masks = [sum(int(v) << j for j,v in enumerate(row)) for row in b]
            gains = np.column_stack((b.T-b, second(masks)-b))
            for target, proof in zip((sk[keep,z], m[keep,z]), deletion["multipliers"], strict=True):
                dominates(target, gains, proof)
        elif base == "irreducible":
            counts["C" + str(circular_substitution(a)) + "_triangle_block"] += 1
        elif base == "tournament":
            assert np.all(a + a.T + np.eye(n, dtype=int) == 1)
        elif base == "sink":
            assert 0 in rows
        elif base == "triangle_covered":
            assert np.all(m+a >= a.T)
        else:
            assert base == "dominated_cycle"
            # Nonempty recurrent part of the relation of locally dominated successors.
            h = [[j for j in range(n) if a[i,j] and all(a[z,j] for z in np.flatnonzero(a[i]) if z!=j)]
                 for i in range(n)]
            live = set(range(n))
            while True:
                surviving = {i for i in live if any(j in live for j in h[i])}
                if surviving == live:
                    break
                live = surviving
            assert live
        counts[base] += 1
        counts["hosts"] += 1
    return counts


if __name__ == "__main__":
    print(json.dumps({"homotopy": check_homotopy(), "fork": check_fork()}, indent=2))
