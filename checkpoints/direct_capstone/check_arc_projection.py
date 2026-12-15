'''Exact arc and walk checks. Run on Colab with assertions enabled.'''
from fractions import Fraction as Q
from math import lcm

import numpy as np
from check_open_links import SMALL, certify_unit_columns


SLACK = [
    3986, 3972, 4056, 4017, 65312, 65282, 65289, 65296, 1044992, 1045504,
    1046528, 1044736, 16719872, 16728064, 16744448, 16715776, 267517952,
    267649024, 267911168, 267452416, 253755407, 255852559, 260046863,
    252706831, 33554687, 67108927, 134217983, 16777471,
]


def table(rows):
    n = len(rows)
    A = np.array([[(a >> j) & 1 for j in range(n)] for a in rows], dtype=np.int64)
    assert not A.diagonal().any() and not (A * A.T).any()
    assert not ((A @ A) * A.T).any()
    u, v = np.where(A)
    C = 2*A[u]*A[v] - A.T[v]*(1 - A[u] - np.eye(n, dtype=np.int64)[u])
    return C, u, v


def slack_example():
    C, u, v = table(SLACK)
    assert (C.max(axis=1) == 2).all()
    certify_unit_columns(C)
    row = dict(zip(zip(u, v), C))
    law = [(0, 8, 1), (0, 9, 1), (0, 10, 1), (0, 11, 1),
           (6, 12, 1), (6, 13, 1), (6, 14, 1), (6, 15, 1),
           (16, 17, 2), (24, 2, 1), (24, 4, 1), (25, 1, 2),
           (26, 4, 2), (27, 2, 1), (27, 4, 1)]
    assert sum(a for _, _, a in law) == 18
    assert not sum(a*row[i, j] for i, j, a in law).any()
    paths = [(0, 9, 18, 27, 4), (0, 10, 17, 24, 7),
             (1, 8, 19, 26, 4), (16, 25, 1, 11, 16)]
    total = sum(row[e] for p in paths for e in zip(p, p[1:]))
    assert max(total) <= 0 and min(total) < 0
    # A signed separator rules out exact cancellation by four-step walks.
    w = [-16, 0, 18, 48, 35, 0, -72, 7, 6, 6, 6, 6, 8, 8, 8, 8,
         -3, -3, -3, -3, 9, 9, 9, 9, 2, 1, 4, 1]
    assert set(u) == set(range(len(w)))
    b = np.zeros(len(w), dtype=np.int64)
    for _ in range(4):
        z = np.full_like(b, 100000)
        np.minimum.at(z, u, C @ w + b[v])
        b = z
    assert min(b) == 1
    print('Order 28, all unit columns. Four walks pay', total.tolist())
    print('Signed four-step minima', b.tolist())


def dot(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True))


def oracle(rows, k, slack=True):
    # price is an integer vector. Walks use forward time in this file.
    # One-vertex labels encode unit rows. There is no stationarity constraint.
    assert k >= 1
    n = len(rows)
    C, u, v = table(rows)
    edges = [(int(i), int(j), tuple(map(int, r))) for i, j, r in zip(u, v, C)]
    arc = {(i, j): r for i, j, r in edges}

    def choose(price):
        cost = [(i, j, dot(r, price)) for i, j, r in edges]
        best = {i: (0, (i,)) for i in range(n)}
        for _ in range(k):
            nxt = {}
            for i, j, value in cost:
                if j in best:
                    b, path = best[j]
                    choice = (value+b, (i,) + path)
                    if i not in nxt or choice < nxt[i]:
                        nxt[i] = choice
            best = nxt
        choices = list(best.values())
        if slack:
            choices.extend((p, (i,)) for i, p in enumerate(price))
        score, label = min(choices)
        if len(label) == 1:
            row = tuple(int(i == label[0]) for i in range(n))
        else:
            steps = [arc[e] for e in zip(label, label[1:])]
            row = tuple(map(sum, zip(*steps)))
        assert dot(row, price) == score
        return label, row

    return choose


def affine(rows):
    # Closest point of an affine span. The entering row has strictly lower
    # score than the span, preserving affine independence on every iteration.
    from sympy.polys.matrices import DomainMatrix
    m = len(rows)
    G = [[dot(a, b) for b in rows] + [1] for a in rows] + [[1]*m + [0]]
    block = DomainMatrix.from_list_sympy(m+1, m+1, G)
    rhs = DomainMatrix.from_list_sympy(m+1, 1, [[0]]*m + [[1]])
    sol, den = block.solve_den(rhs)
    return [Q(int(x), int(den)) for x in sol.to_Matrix()[:-1]]


def project(rows, k, slack=True):
    # Wolfe's minimum norm method. Each major step strictly decreases
    # energy. The minor steps remove at least one index each.
    n = len(rows)
    choose = oracle(rows, k, slack)
    start, a = choose([0]*n)
    active, coeff = {start: a}, [Q(1)]
    last = None
    steps = 0
    while True:
        steps += 1
        assert sum(coeff) == 1 and min(coeff) > 0
        den = lcm(*(p.denominator for p in coeff))
        mult = [int(p*den) for p in coeff]
        z = [dot(mult, col) for col in zip(*active.values())]
        E = dot(z, z)
        assert all(den*dot(a, z) == E for a in active.values())
        assert last is None or Q(E, den**2) < last
        last = Q(E, den**2)
        label, a = choose(z)
        if den*dot(a, z) >= E:
            assert len(active) <= n + (E == 0)
            law = dict(zip(active, mult))
            if E == 0:
                assert any(len(p) > 1 for p in law)
                print(n, k, slack, 'paid, walks and strict columns',
                      sum(len(p) > 1 for p in law), sum(len(p) == 1 for p in law),
                      'steps', steps)
                return law, None
            if slack:
                assert min(z)*den >= E
            print(n, k, slack, 'separated, active rows', len(active), 'steps', steps)
            return law, [Q(x*den, E) for x in z]
        assert label not in active
        active[label] = a
        coeff.append(Q(0))
        while True:
            sol = affine(list(active.values()))
            if min(sol) > 0:
                coeff = sol
                break
            t = min(p/(p-q) for p, q in zip(coeff, sol) if q <= 0 and p > q)
            assert 0 < t <= 1
            coeff = [(1-t)*p + t*q for p, q in zip(coeff, sol)]
            assert min(coeff) == 0
            active = {p: active[p] for p, q in zip(active, coeff) if q > 0}
            coeff = [p for p in coeff if p > 0]


def projections():
    assert project(SMALL, 4)[1] is not None
    assert project(SMALL, 1)[1] is None
    assert project(SLACK, 1, slack=False)[1] is None
    assert project(SLACK, 4, slack=False)[1] is not None
    assert project(SLACK, 4)[1] is None


if __name__ == '__main__':
    slack_example()
    projections()
