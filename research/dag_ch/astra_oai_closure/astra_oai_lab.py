#!/usr/bin/env python3
"""Exact certificates and an exploratory LP screen for astra_oai_report.md.

Run with OPENBLAS_NUM_THREADS=1 python3 -B astra_oai_lab.py
SciPy proposes strategies. Every bound uses integer or rational arithmetic.
"""
import os
os.environ["OPENBLAS_NUM_THREADS"] = "1"

from fractions import Fraction as F
from itertools import combinations
from math import lcm
from random import Random

import numpy as np
from scipy.optimize import linprog


def subsets(n, first=1):
    for k in range(first, n + 1):
        yield from combinations(range(n), k)


def cayley(n, steps):
    return np.array([[int((j-i) % n in steps) for j in range(n)] for i in range(n)])


def principal(a, s):
    return a[np.ix_(s, s)]


def equalizer(m):
    """Positive solution of Mz = 1. Return None for singular or nonpositive."""
    a = [row + [1] for row in m.tolist()]
    n, prev = len(a), 1
    for j in range(n):
        p = next((p for p in range(j, n) if a[p][j]), None)
        if p is None:
            return None
        a[p], a[j] = a[j], a[p]
        d = a[j][j]
        for i in range(j + 1, n):
            b = a[i][j]
            for k in range(j + 1, n + 1):
                a[i][k], rem = divmod(d * a[i][k] - b * a[j][k], prev)
                assert rem == 0
        prev = d
    den, z = abs(prev), [0] * n
    for j in reversed(range(n)):
        w = den * a[j][-1] - sum(a[j][k] * z[k] for k in range(j + 1, n))
        z[j], rem = divmod(w, a[j][j])
        assert rem == 0
        if z[j] <= 0:
            return None
    assert all(sum(u*v for u, v in zip(row, z)) == den for row in m.tolist())
    return [F(b, den) for b in z]


def envelope(m):
    """Max principal value, proper maximum, and positive candidate counts."""
    n = len(m)
    maxima, counts = [F(0)] * n, [0] * n
    for s in subsets(n):
        z = equalizer(principal(m, s))
        if z is not None:
            counts[len(s)-1] += 1
            maxima[len(s)-1] = max(maxima[len(s)-1], 1 / sum(z))
    return max(maxima), max(maxima[:-1], default=F(0)), counts


def is_prime(a):
    for s in subsets(len(a), 2):
        if len(s) < len(a) and all(
            len({(a[i, j], a[j, i]) for j in s}) == 1
            for i in range(len(a)) if i not in s
        ):
            return False
    return True


def examples():
    a4 = np.array([[0, 9, 8, 6], [15, 0, 6, 4], [2, 6, 0, 15], [6, 10, 9, 0]])
    t = np.array([16, 16, 15, 15, 15, 15, 16])[:, None]
    a7 = t*cayley(7, {1}) + (37-t)*cayley(7, {2})
    a12 = cayley(12, {1, 2, 4, 5, 9})
    a12[0, 4] = a12[2, 6] = 0
    return a4, a7, a12


def verify_examples():
    a4, a7, a12 = examples()
    assert (a7.sum(axis=1) == 37).all()
    for a in (a7, a12):
        assert not (a*a.T).any()
        assert is_prime((a > 0).astype(int))
    assert not ((a7 @ a7)*a7.T).any()
    assert int(np.trace(a12 @ a12 @ a12)) == 3*38
    support = (a7 > 0).astype(int)
    gaps = 1 - np.eye(7, dtype=int) - support - support.T
    assert (support @ support >= gaps).all()
    for a, va, vb in [
        (a4, F(10079, 1680), F(863, 48)),
        (a7, F(37, 7), F(11655946117, 735081771)),
        (a12, F(29, 72), F(843, 698)),
    ]:
        assert (a >= 0).all() and not np.diag(a).any()
        assert vb < 3*va
        for name, m, target in [('A', a, va), ('B', 2*a+a.T, vb)]:
            v, proper, counts = envelope(m)
            assert v == target and proper < v
            assert 1/sum(equalizer(m)) == 1/sum(equalizer(m.T)) == target
            print(f'n={len(a):2} {name}  full={v}  best proper={proper}  counts={counts}')
        print('  exact gap 3v(A) - max v(B[U]) =', 3*va - vb)
    for base in (a4, a7, a12):
        for n in range(len(base), 21):
            c = np.arange(n) % len(base)
            a = base[c[:, None], c[None, :]]
            agg = np.eye(len(base), dtype=int)[c]
            assert np.array_equal(a, agg @ base @ agg.T)
            assert np.array_equal(2*a+a.T, agg @ (2*base+base.T) @ agg.T)
    assert envelope(support)[0] == F(2, 7)
    assert envelope(2*support + support.T)[0] == F(6, 7)
    print('Independent clones through n=20 and binary C7^2 control verified.')
    a17 = cayley(17, {1, 2, 3, 5, 6, 7, 13})
    a17[2, 5] = a17[15, 1] = 0
    assert not (a17 * a17.T).any() and np.trace(a17 @ a17 @ a17) == 288
    assert 1/sum(equalizer(a17)) == 1/sum(equalizer(a17.T)) == F(67925, 168248)
    v, proper, _ = envelope(2*a17+a17.T)
    assert proper == F(54762, 45343) < v == F(29985897, 24782768) < 3*F(67925, 168248)
    print(f'n=17 B  full={v}  best proper={proper}  all 131071 supports checked.')


def verify_thickening(a, sizes):
    """Boolean matrix multiplication is relational composition."""
    a = a.astype(bool)
    e = np.eye(len(a), dtype=bool)
    assert not (a & (a.T | e)).any()
    assert not (a.T & (a @ a)).any()
    assert (a | a.T | e | (a @ a)).all()
    assert not (a.T & ~(a @ a @ a)).any()
    clones = np.repeat(np.arange(len(a)), sizes)
    w = np.triu(clones[:, None] == clones[None, :], 1)
    g = a[clones[:, None], clones[None, :]] | w
    d = np.eye(len(g), dtype=bool)
    thin = g & ~(g @ g)
    p0, q0 = d | g.T, d
    p, q = p0 | thin, q0 | w
    left, right = g.T @ p, q @ g
    assert not (left & right).any() and np.array_equal(right, g)
    assert np.array_equal((g.T @ p0) | (q0 @ g), ~d)
    missing = ~(left | right)
    t = int((~(a & ~(a @ a)).any(axis=0)).sum())
    assert int(missing.sum()) == t
    r, c = ~(right @ g), ~(g.T @ left)
    assert np.array_equal(r, p)
    extra = (thin & (~thin.any(axis=0))[:, None]).T
    assert np.array_equal(c, q | extra)
    gain = int(r.sum()+c.sum()-p.sum()-q.sum()-2*missing.sum())
    assert gain == -t
    z = (g.T @ r) & (c @ g)
    h = (r @ g.T) & (g @ c)
    assert not (h & ~missing).any()
    assert int(h.sum()) == int(z.sum()) == t
    return t


def verify_substitution():
    for n in range(2, 9):
        t = np.triu(np.ones((n, n), dtype=int), 1)
        z = [2**i for i in reversed(range(n))]
        assert ((2*t + t.T) @ z == 2**n - 2).all()
        assert ((2*t.T + t) @ z[::-1] == 2**n - 2).all()
    for k in [1, 2, 3]:
        r = cayley(3*k + 1, set(range(1, k+1)))
        assert envelope(r)[0] == F(k, 3*k+1)
    for outer, inner in [(cayley(4, {1}), cayley(3, {1})),
                         (cayley(3, {1}), cayley(4, {1}))]:
        graph = np.kron(outer, np.ones_like(inner)) + np.kron(np.eye(len(outer), dtype=int), inner)
        for p, q, r in [(outer, inner, graph),
                        (2*outer+outer.T, 2*inner+inner.T, 2*graph+graph.T)]:
            b = envelope(q)[0]
            lhs = envelope(r)[0]
            rhs = envelope(p*b.denominator + np.eye(len(p), dtype=int)*b.numerator)[0]/b.denominator
            assert lhs == rhs
    print('Circular, transitive and substitution identities verified.')


def hall(a, w):
    """Forward weighted Hall deficit. Integer vertex masses w."""
    gaps = 1 - np.eye(len(a), dtype=int) - a - a.T
    score = 0
    for i in range(len(a)):
        heads = [int(j) for j in np.flatnonzero(a[i])]
        best = 0
        for indices in subsets(len(heads)):
            s = [heads[j] for j in indices]
            dest = np.flatnonzero(gaps[i] * a[s].any(axis=0))
            best = max(best, sum(w[j] for j in s) - sum(w[j] for j in dest))
        score += w[i]*best
    return score


def paired(a, w):
    """Certify the optimum M of the paired gap LP by integer primal and dual tests."""
    gaps = 1 - np.eye(len(a), dtype=int) - a - a.T
    arcs, holes = [list(zip(*np.nonzero(m))) for m in (a, gaps)]
    ids = {p: j for j, p in enumerate(arcs + holes)}
    coeff = [w[i]*w[j]*(1 if a[i, j] else -1) for i, j in ids]
    conditions = []
    for i, j in arcs:
        for k in np.flatnonzero(a[j]*gaps[i]):
            conditions.append((ids[i, j], ids[i, k], -1, 0))
    for i, k in holes:
        if i < k:
            conditions.append((ids[i, k], ids[k, i], 1, 1))
    # All arc variables have an explicit upper bound, including arcs on no square.
    conditions.extend((ids[e], ids[e], 0, 1) for e in arcs)
    mat = np.zeros((len(conditions), len(ids)), dtype=int)
    for row, (u, v, sign, _) in enumerate(conditions):
        mat[row, u] = 1
        mat[row, v] += sign
    rhs = [c[-1] for c in conditions]
    res = linprog([-b for b in coeff], A_ub=mat, b_ub=rhs, method='highs')
    assert res.success
    primal = [round(2*float(v)) for v in res.x]
    dual = [round(-2*float(v)) for v in res.ineqlin.marginals]
    assert min(primal) >= 0 and min(dual) >= 0
    costs = [0]*len(ids)
    for (u, v, sign, b), y in zip(conditions, dual):
        assert primal[u] + sign*primal[v] <= 2*b
        costs[u] += y
        costs[v] += sign*y
    assert all(c >= 2*b for c, b in zip(costs, coeff))
    score = sum(b*v for b, v in zip(coeff, primal))
    assert score == sum(b*y for b, y in zip(rhs, dual))
    return score


def check_hall(a, w):
    n = len(a)
    assert not np.diag(a).any() and not (a*a.T).any() and not ((a @ a)*a.T).any()
    excess = sum(w[i]*(w[i] + 3*sum(w[j] for j in range(n) if a[i, j]) - sum(w))
                 for i in range(n))
    alpha, beta, m = hall(a, w), hall(a.T, w), paired(a, w)
    assert excess + beta <= m <= 2*alpha
    return excess, alpha, beta, m


def verify_hall_and_slope():
    c4 = cayley(4, {1})
    labels = np.repeat(range(4), [8, 1, 1, 1])
    a = c4[labels[:, None], labels[None, :]]
    a[:8, :8] = cayley(8, {1, 3})
    w, p = [20]*8+[167, 158, 161], [20]*8+[161, 158, 167]
    assert (w + 3*(a @ w) == 641).all() and (p + 3*(a.T @ p) == 641).all()
    assert sum(w) == sum(p) == 646
    assert check_hall(a, w) == check_hall(a.T, p) == (-3230, 1598, 1586, 2880)
    assert p @ (a-a.T) @ w == 24
    assert verify_thickening(a, [2+i%3 for i in range(len(a))]) == 1
    print('11-site substitution: exact excess, alpha, beta, M =', check_hall(a, w))
    # Row masks from ../dag_controls.py, copied for a self-contained replay.
    for rows in [(288, 773, 33, 7, 650, 16, 44, 333, 96, 453),
                 (192, 900, 904, 1808, 3104, 2113, 142, 280, 560, 49, 2083, 71),
                 (1638, 7612, 4440, 12320, 8320, 6480, 4752, 10504, 13312,
                  6554, 6232, 12292, 8208, 1)]:
        n = len(rows)
        g = np.array([[(r >> i) & 1 for i in range(n)] for r in rows])
        for b in (g, g.T):
            z = equalizer(np.eye(n, dtype=int)+3*b)
            den = lcm(*(v.denominator for v in z))
            check_hall(b, [int(v*den) for v in z])
    for g in [a, *examples()[1:]]:
        n = len(g)
        ident = np.eye(n, dtype=int)
        diag = int(n == 11)
        for t in (0, 1):
            b = diag*ident + (2+t)*g + (1-t)*g.T
            x, y = equalizer(b), equalizer(b.T)
            if x is None or y is None:
                continue
            x = np.array(x, dtype=object)/sum(x)
            y = np.array(y, dtype=object)/sum(y)
            d = y-x
            slope = y @ (g-g.T) @ x
            assert d @ b @ d == (1+2*t)*slope
            if n == 12:
                assert slope == [F(2565, 487204), -F(5, 5184)][t]
            if diag:
                gaps = 1-ident-g-g.T
                assert d @ (ident+3*gaps) @ d == -2*(1+2*t)*slope
    print('Hall comparisons and skew derivative identities verified.')


def strategy(a, dual):
    """Use an LP proposal, then certify a one-sided bound with Python integers."""
    n = len(a)
    m = a.T if dual else -a
    result = linprog([0]*n+[1], A_ub=np.column_stack((m, -np.ones(n))),
                     b_ub=np.zeros(n), A_eq=[[1]*n+[0]], b_eq=[1],
                     bounds=[(0, None)]*n+[(None, None)], method='highs')
    assert result.success
    u = [F(max(float(t), 0)).limit_denominator(10**7) for t in result.x[:-1]]
    den = lcm(*(t.denominator for t in u))
    z = [int(t * den) for t in u]
    assert sum(z) > 0
    values = [sum(x*y for x,y in zip(row,z)) for row in m.tolist()]
    bound = F(max(values), sum(z))
    return (bound if dual else -bound), tuple(i for i, v in enumerate(z) if v)


def screen(a):
    """Search for a winning principal restriction. A miss is inconclusive."""
    n, b = len(a), 2*a + a.T
    upper, sy = strategy(a, True)
    trial = [tuple(range(n)), sy, tuple(range(0, n, 2)), tuple(range(1, n, 2))]
    for i in range(n):
        trial.append(tuple(sorted({i} | set(map(int, np.flatnonzero(a[i]))))))
    seen = set()
    for s in trial:
        if not s or s in seen:
            continue
        seen.add(s)
        lower, sub = strategy(principal(b, s), False)
        if lower >= 3 * upper:
            return True
        if len(sub) < len(s):
            trial.append(tuple(s[i] for i in sub))
    return False


def search():
    rng = Random(6120326)
    counts = {}
    for n in range(4, 21):
        base = cayley(n, set(range(1, (n-1)//3+1)))
        for rep in range(3):
            hard = base.copy()
            step = rng.randint(1, (n-1)//3)
            for i in rng.sample(range(n), rep):
                hard[i, (i+step) % n] = 0
            assert not ((hard @ hard) * hard.T).any()
            dense = cayley(n, set(range(1, (n-1)//2+1)))
            for i in rng.sample(range(n), rep+1):
                dense[i, (i+step) % n] = 0
            soft = np.zeros_like(base)
            for i in range(n):
                for j in range(1, (n-1)//3+1):
                    soft[i, (i+j) % n] = rng.randint(1, 9)
            gen = np.array([[rng.randint(1, 9) if i != j else 0
                             for j in range(n)] for i in range(n)])
            for name, a in [('binary TF', hard), ('binary oriented', dense),
                            ('soft TF', soft), ('general', gen)]:
                wins, total = counts.get(name, (0, 0))
                counts[name] = wins + int(screen(a)), total + 1
    print('Additional screen, certified successes / tested (others inconclusive):', counts)


def main():
    if not __debug__:
        raise RuntimeError('Assertions must be enabled.')
    verify_examples()
    bases = [cayley(4, {1}), cayley(7, {1, 2}), cayley(10, {1, 2, 3})]
    c4 = bases[0]
    bases.append(np.kron(c4, np.ones_like(c4)) + np.kron(np.eye(4, dtype=int), c4))
    ts = [verify_thickening(a, [2+i%3 for i in range(len(a))]) for a in bases]
    print('Seeded transitive blow-up gains:', [-t for t in ts])
    verify_substitution()
    verify_hall_and_slope()
    search()
    print('PASS')


if __name__ == '__main__':
    main()
