"""Check the colored extension, OAI localizers and circular controls with rational arithmetic."""

import json
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import permutations, product
from math import factorial, lcm
from pathlib import Path

from weighted_flag_tables import Tables, pairs, patterns

X, OAI, Y = range(3)


def one_measure(n, rho, scores):
    t = Tables(n)
    assert len(scores) == t.width and min(scores) >= 0
    assert sum(int(v) * p for v, p in zip(t.total, scores)) == 1
    left, right = t.equalities()
    assert all(
        sum((int(a) - rho * int(b)) * p for a, b, p in zip(l, r, scores)) == 0
        for l, r in zip(left, right)
    )
    return {(k, w): t.density(scores, w, k) for k in range(n + 1) for w in patterns(k)}


def three_vertex():
    def value(word):
        if not any(word):
            return Fraction(1, 25)
        if sum(bool(v) for v in word) == 3:
            return Fraction(2, 25)
        edge = {
            (i, j) if code == 1 else (j, i)
            for (i, j), code in zip(pairs(3), word)
            if code
        }
        if len(edge) == 2 and any((b, c) in edge for a, b in edge for c in range(3)):
            return Fraction(2, 25)
        return Fraction(0)

    return [value(w) for w in Tables(3).words]


def symmetric_psd(matrix):
    """Fraction-free symmetric elimination, retaining zero-pivot rows as checks."""
    a = [list(row) for row in matrix]
    n = len(a)
    assert all(a[i][j] == a[j][i] for i in range(n) for j in range(i))
    previous = 1
    rank = 0
    for i in range(n):
        pivot = a[i][i]
        assert pivot >= 0
        if not pivot:
            assert all(a[k][i] == 0 for k in range(i + 1, n))
            continue
        rank += 1
        for j in range(i + 1, n):
            for k in range(j, n):
                v, rem = divmod(pivot * a[j][k] - a[j][i] * a[i][k], previous)
                assert rem == 0
                a[j][k] = a[k][j] = v
        previous = pivot
    return rank


def audit_colors(n, rho, scores):
    base = one_measure(n, rho, scores)
    den = lcm(*(v.denominator for v in base.values()))
    ints = {k: int(v * den) for k, v in base.items()}
    rn, rd = rho.numerator, rho.denominator
    # Scale all orders by the same denominator. Internal X/Y restrictions each
    # contribute one factor of den; each cross-pair contributes a factor of rd.
    max_pairs = len(pairs(n))
    unit = den**2 * rd**max_pairs

    @lru_cache(None)
    def number(colors, word):
        parts = [[], [], []]
        hits = misses = 0
        for (i, j), e in zip(pairs(len(colors)), word):
            a, b = colors[i], colors[j]
            if a == b:
                if a == OAI and e:
                    return 0
                parts[a].append((-e) % 3 if a == X else e)
            else:
                if e == 0:
                    misses += 1
                elif e == (1 if a < b else 2):
                    hits += 1
                else:
                    return 0
        x = ints.get((colors.count(X), tuple(parts[X])), 0)
        y = ints.get((colors.count(Y), tuple(parts[Y])), 0)
        return (
            x * y * rn**hits * (rd - rn) ** misses * rd ** (max_pairs - hits - misses)
        )

    extensions = equalizers = oai = psds = 0
    for k in range(1, n):
        prev = pairs(k)
        nex = pairs(k + 1)
        for w in patterns(k):
            fixed = dict(zip(prev, w))
            ext = []
            for rel in product(range(3), repeat=k):
                full = tuple(fixed[i, j] if j < k else rel[i] for i, j in nex)
                ext.append((rel, full))
            for colors in product(range(3), repeat=k):
                old = number(colors, w)
                for col in (X, OAI, Y):
                    extra = colors + (col,)
                    bins = [[0] * 3 for _ in range(k)]
                    for rel, full in ext:
                        mass = number(extra, full)
                        for i, a in enumerate(rel):
                            bins[i][a] += mass
                    assert all(sum(row) == old for row in bins)
                    extensions += 1
                    for v, (missing, out, inc) in enumerate(bins):
                        if col in (X, Y):
                            assert rd * (inc if col == X else out) == rn * old
                            equalizers += 1
                        else:
                            # Both OAI residuals act as constants conditional on
                            # the root sort, including when multiplied by flags.
                            debit = (2, 0, 1)[colors[v]]
                            credit = (1, 0, 2)[colors[v]]
                            assert rd * (missing - out) == (rd - debit * rn) * old
                            assert rd * (missing - inc) == (rd - credit * rn) * old
                            oai += 2

    for k in range(1, n - 1):
        for colors in product(range(3), repeat=k):
            for root in patterns(k):
                ext = [
                    (col, r) for col in range(3) for r in product(range(3), repeat=k)
                ]
                fixed = dict(zip(pairs(k), root))
                mat = []
                for a, u in ext:
                    row = []
                    for b, v in ext:
                        edges = (
                            fixed
                            | {(i, k): u[i] for i in range(k)}
                            | {(i, k + 1): v[i] for i in range(k)}
                        )
                        row.append(
                            sum(
                                number(
                                    colors + (a, b),
                                    tuple(
                                        (edges | {(k, k + 1): e})[pair]
                                        for pair in pairs(k + 2)
                                    ),
                                )
                                for e in range(3)
                            )
                        )
                    mat.append(row)
                symmetric_psd(mat)
                psds += 1
    disjoint = 0
    if n == 4:
        for colors in product(range(3), repeat=4):
            grouped = Counter()
            for w in patterns(4):
                grouped[w[0], w[5]] += number(colors, w)
            for a, b in product(range(3), repeat=2):
                assert grouped[a, b] * unit == number(colors[:2], (a,)) * number(
                    colors[2:], (b,)
                )
                disjoint += 1
    return {
        "order": n,
        "rho": str(rho),
        "projectivity": extensions,
        "equalizer_tests": equalizers,
        "oai_tests": oai,
        "rooted_psd": psds,
        "disjoint_pair_products": disjoint,
        "x_to_y": str(rho),
        "y_to_x": "0",
    }


def circle_law(n):
    # A point on the circle is (bucket + offset)/3. The offset order is uniform.
    ctr = Counter()
    for bins in product(range(3), repeat=n):
        for perm in permutations(range(n)):
            positions = [bucket * n + offset for bucket, offset in zip(bins, perm)]
            gaps = [(positions[j] - positions[i]) % (3 * n) for i, j in pairs(n)]
            w = tuple(1 if 0 < gap < n else 2 if gap > 2 * n else 0 for gap in gaps)
            assert w in patterns(n)
            ctr[w] += 1
    total = 3**n * factorial(n)
    return {w: Fraction(count, total) for w, count in ctr.items()}


def circular_controls(n):
    laws = {k: circle_law(k) for k in range(n + 1)}
    row = Tables(n)
    one_measure(n, Fraction(1, 3), [laws[n].get(w, 0) for w in row.words])
    # For C7[1,2], whenever several sampled labels coincide, fill that fiber with
    # an independent copy of the circle. Independent fibers multiply.
    for size, steps in [(4, 1), (7, 2)]:
        counts = Counter()
        for sites in product(range(size), repeat=n):
            grouped = {v: [i for i in range(n) if sites[i] == v] for v in set(sites)}
            internal = [
                [
                    (dict(zip([(inds[i], inds[j]) for i, j in pairs(len(inds))], w)), p)
                    for w, p in laws[len(inds)].items()
                ]
                for inds in grouped.values()
            ]
            cross = {
                (i, j): 1
                if 0 < (sites[j] - sites[i]) % size <= steps
                else 2
                if 0 < (sites[i] - sites[j]) % size <= steps
                else 0
                for i, j in pairs(n)
                if sites[i] != sites[j]
            }
            for choice in product(*internal):
                edges = cross.copy()
                p = Fraction(1, size**n)
                for graph, frac in choice:
                    edges.update(graph)
                    p *= frac
                w = tuple(edges[e] for e in pairs(n))
                assert w in patterns(n)
                counts[w] += p
        assert sum(counts.values()) == 1
        one_measure(n, Fraction(1, 3), [counts[w] for w in row.words])
    return ["circle", "C4 with circle fibers", "C7[1,2] with circle fibers"]


if __name__ == "__main__":
    n3 = audit_colors(3, Fraction(2, 5), three_vertex())
    source = Path("flag_rational_data.json")
    if not source.exists():
        source = Path(__file__).with_name(source.name)
    pr = json.loads(source.read_text())["primal"]
    n4 = audit_colors(4, Fraction(pr["rho"]), list(map(Fraction, pr["p"])))
    print(json.dumps({"N3": n3, "N4": n4, "controls": circular_controls(4)}, indent=2))
