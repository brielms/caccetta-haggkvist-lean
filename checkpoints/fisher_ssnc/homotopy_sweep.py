"""Exact homotopy margins on the archived triangle-free sample. Run beside discover.py."""
import gzip
import json
from collections import Counter, defaultdict
from fractions import Fraction
from pathlib import Path

import numpy as np
from scipy.sparse.csgraph import connected_components
from discover import cycle, game, matrices, packed, record

GRID = tuple(map(Fraction, ("0", "1/4", "1/2", "3/4", "9/10", "1")))


def hosts():
    with gzip.open("nash_pivot_cases.jsonl.gz", "rt") as data:
        for line in data:
            host = json.loads(line)
            if host["q"] == 3:
                yield host["rows"], host["groups"][0]
    # Unequal independent blow-ups and a return arc from a circulant core.
    # All constructions are checked for triangles before use.
    for degree in (2, 3, 4, 5, 6):
        base = cycle(3 * degree + 1, degree)
        indices = np.repeat(np.arange(len(base)), [degree + 1] + [1] * (len(base) - 1))
        a = base[np.ix_(indices, indices)]
        yield packed(a), "constructed"
        a = np.pad(base, ((0, 1), (0, 1)))
        a[-1, 1:degree + 1] = 1
        yield packed(a), "constructed"
        a[0, -1] = 1
        yield packed(a), "constructed"


def run():
    counts = defaultdict(Counter)
    values = defaultdict(list)
    worst = {}
    first_split = {}
    with gzip.GzipFile("homotopy_cases.jsonl.gz", "wb", mtime=0) as output:
        for index, (rows, group) in enumerate(hosts(), 1):
            n = len(rows)
            a = np.array([[(r >> j) & 1 for j in range(n)] for r in rows], dtype=int)
            seymour, _, _, missing, paths = matrices(a)
            assert not np.any(paths * a.T)
            dplus, dminus = int(min(a.sum(1))), int(min(a.sum(0)))
            strong = connected_components(a, directed=True, connection="strong")[0] == 1
            groups = [group, "all"]
            if dminus < dplus:
                groups.append("imbalanced")
                if strong:
                    groups.append("strong_imbalanced")
            diff = a.T - a
            endpoints = [missing - a, missing - a + diff]
            # Gain matrix is J-C_lambda.T. Positive slack means cost strictly below 1.
            common = game(np.column_stack(endpoints))
            results = {"common_cost": record(common)}
            for family, original in (("cost", endpoints[0]), ("law", seymour)):
                entries = []
                for lam in GRID:
                    m = lam.denominator * original + lam.numerator * diff
                    sol = game(m)
                    margin = sol[2] / lam.denominator
                    entries.append(record(sol))
                    for g in groups:
                        values[g, family, str(lam)].append(margin)
                        key = (g, family, str(lam))
                        if key not in worst or margin < worst[key][0]:
                            worst[key] = (margin, rows, dplus, dminus)
                results[family] = entries
            for g in groups:
                c = counts[g]
                c["graphs"] += 1
                c["common_cost_negative"] += int(common[2] < 0)
                if common[2] < 0 and g not in first_split:
                    first_split[g] = {"rows": rows, "common": record(common)}
            output.write((json.dumps([rows, group, results], separators=(",", ":")) + "\n").encode())
            if index % 1000 == 0:
                print(index, flush=True)
    stats = {}
    for (g, f, lam), margins in values.items():
        margins.sort()
        m, rows, dp, dm = worst[g, f, lam]
        positive = next((x for x in margins if x > 0), None)
        stats.setdefault(g, {}).setdefault(f, {})[lam] = dict(
            min=str(m), tight=margins.count(0), negative=sum(x < 0 for x in margins),
            least_positive=str(positive), median=str(margins[len(margins)//2]),
            witness=rows, dplus=dp, dminus=dm)
    Path("homotopy_summary.json").write_text(json.dumps(dict(
        grid=list(map(str, GRID)), counts=counts, stats=stats, first_split=first_split),
        indent=2) + "\n")


if __name__ == "__main__":
    run()
