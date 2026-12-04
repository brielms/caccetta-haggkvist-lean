"""Direct common Fisher certificate on a locally out-tournament missing star."""
import gzip
import json
import math
from collections import Counter
from fractions import Fraction
from pathlib import Path

import numpy as np
from discover import game, matrices


def solve(rows, archive):
    a = np.array([[(mask >> j) & 1 for j in range(len(rows))] for mask in rows], dtype=int)
    n = len(rows)
    m, _, _, missing, _ = matrices(a)
    x, y = np.nonzero(np.triu(missing, 1))
    if not len(x):
        return None
    centers = set((x[0], y[0]))
    for u, v in zip(x, y):
        centers &= {u, v}
    if not centers:
        return None
    c = min(centers)
    leaves = np.flatnonzero(missing[c])
    k = a - a.T

    def tournament(ids):
        found = np.zeros(n, dtype=object)
        b = a[np.ix_(ids, ids)]
        assert np.all(b + b.T + np.eye(len(ids), dtype=int) == 1)
        # Try an existing supported tournament density before solving the skew game.
        for v in archive.values():
            if sum(v[i] for i in ids) == sum(v) and min((k @ v)[ids]) >= 0:
                return np.array(v, dtype=object)
        found[ids] = game(b.T-b)[0]
        return found

    p = tournament([i for i in range(n) if i != c])
    method = "omit_center"
    if (k @ p)[c] < 0:
        assert not any(p[leaves])
        d = tournament([i for i in range(n) if i not in leaves])
        if min(k @ d) >= 0:
            p = d
            method = "omit_leaves"
        else:
            assert d[c] == 0 and (k @ d)[c] >= 0
            sp = sum(p)
            sd = sum(d)
            v, w = Fraction((k @ p)[c], sp), Fraction((k @ d)[c], sd)
            t = -v / (w-v)
            mix = [(1-t)*Fraction(a0,sp) + t*Fraction(b0,sd) for a0,b0 in zip(p,d)]
            den = math.lcm(*(u.denominator for u in mix))
            p = np.array([int(den*u) for u in mix], dtype=object)
            method = "core_mixture"
    assert min(p) >= 0 and sum(p) > 0 and min(k @ p) >= 0 and min(p @ m) >= 0
    ids = np.flatnonzero(p)
    assert not np.any(missing[np.ix_(ids, ids)])
    return len(leaves), method


if __name__ == "__main__":
    sizes = {}
    with gzip.open("fork_census.jsonl.gz", "rt") as f:
        for line in f:
            result = solve(*json.loads(line))
            if result:
                leaves, method = result
                sizes.setdefault(leaves, Counter())[method] += 1
    Path("fork_star_summary.json").write_text(json.dumps(sizes, indent=2) + "\n")
