"""Exact column cuts. Run on Colab with assertions enabled and SymPy installed."""
from itertools import combinations
from math import lcm

import sympy as sp
from check_transport_flow import subst
from check_transport_reversal import CASES, NO_MOVE, graph

OTHER = [
    [2627594, 6164, 58816, 6162, 1220, 4130827, 58272, 4186913, 4162089, 4128811, 58304, 5140, 1108, 4129577, 4137513, 4145705, 530443, 71691, 727050, 1054730, 2234378, 268298],
    [1542, 524, 56, 112, 224, 448, 523649, 523523, 523779, 28, 461318, 94726, 8711, 16903, 33287, 266759, 193030, 324102, 14854],
    [992, 2141, 2289, 2261, 417, 9984, 2976, 8992, 26112, 29696, 20490, 432, 2078, 21506, 4110],
    [2054, 84, 32, 1029, 136, 1360, 520, 2373, 10, 277, 2691, 326],
]


def subsets(S):
    for size in range(1, len(S)+1):
        yield from combinations(sorted(S), size)


def candidates(S, step, allowed):
    # With positive weights, a maximum includes a whole class of
    # sources with identical targets whenever it includes any of them.
    groups = {}
    for i in S:
        groups.setdefault(frozenset(step[i] & allowed), []).append(i)
    blocks = list(groups.values())
    for J in subsets(range(len(blocks))):
        yield tuple(i for j in J for i in blocks[j])


def rows(A):
    return [{j for j in range(A.cols) if A[i, j]} for i in range(A.rows)]


def cuts(A, q, w, t):
    n = len(w)
    arcs, incoming = rows(A), rows(A.T)
    walk = rows(A**t)
    back = rows((A.T)**t)
    other = rows((A.T)**(q-1-t))
    band = rows((A**(t+1)).multiply_elementwise((A.T)**(q-t)))
    rev = [{j for j in range(n) if i in band[j]} for i in range(n)]

    def mass(S):
        return sum(w[i] for i in S)

    def reach(S, step, allowed):
        return mass(allowed.intersection(set().union(*(step[i] for i in S))))

    # Maximize the surplus. Enumeration in increasing size breaks ties.
    X = [() for _ in w]
    gain, deficit = [0]*n, [0]*n
    for i in range(n):
        for T in candidates(arcs[i], walk, band[i]):
            v = mass(T) - reach(T, walk, band[i])
            if v > gain[i]:
                X[i], gain[i] = T, v
        for T in candidates(incoming[i], back, rev[i]):
            deficit[i] = max(deficit[i], mass(T) - reach(T, back, rev[i]))
    limits = []
    for j in range(n):
        for T in candidates({i for i in incoming[j] if j in X[i]}, other, band[j]):
            limits.append((T, reach(T, other, band[j])))
    a = [0]*n
    for i in sorted(range(n), key=lambda i: -gain[i]):
        if gain[i]:
            a[i] = min(cap-sum(a[k] for k in T) for T, cap in limits if i in T)
    assert min(a) >= 0
    assert all(sum(a[k] for k in T) <= cap for T, cap in limits)
    charge = sum(x*y for x, y in zip(w, deficit))
    credit = sum(x*y for x, y in zip(a, gain))
    margin = credit-charge
    assert margin + sum(w[i]*mass(arcs[i]) for i in range(n)) <= sum(
        w[i]*mass(band[i]) for i in range(n))
    return margin, {(i, j) for i in range(n) for j in X[i]}


def check(A, q):
    n = A.rows
    assert all(sp.trace(A**i) == 0 for i in range(1, q+1))
    assert min((sp.eye(n)+A)**(q-1)+A.T) > 0
    v = (sp.eye(n)+q*A).inv()*sp.ones(n, 1)
    assert min(v) > 0 and sum(v) > 1
    scale = lcm(*(int(x.q) for x in v))
    w = [int(x*scale) for x in v]
    forward, reverse = [[cuts(D, q, w, t) for t in range(1, q-1)] for D in (A, A.T)]
    score = max(sum(value for value, _ in side) for side in (forward, reverse))
    assert score >= 0
    overlap = sum(len(X & {(j, i) for i, j in Y})
                  for (_, X), (_, Y) in zip(forward, reversed(reverse)))
    return score, sum(w)**2, overlap


def run():
    for g in [*NO_MOVE, *(x[0] for x in CASES), *OTHER]:
        A = graph(g)
        print(len(g), *(check(D, 3) for D in (A, A.T)))
    for q in range(3, 8):
        n = 3*q-1
        F = sp.Matrix(n, n, lambda i, j: int((int(j)-int(i)) % n in (1, 3)))
        C = sp.Matrix(q+1, q+1, lambda i, j: int((int(j)-int(i)) % (q+1) == 1))
        if q in (4, 5, 6):
            A = subst(C, 0, F)
            print(q, *(check(D, q) for D in (A, A.T)))
        B = sp.Matrix(2*q+1, 2*q+1, lambda i, j: int((int(j)-int(i)) % (2*q+1) in (1, 2)))
        for M in [F, subst(F, 0, C), subst(F, 0, B), subst(F, 1, F),
                  subst(B, 1, F), subst(subst(F, 0, C), 3, C)]:
            print("family", q, M.rows, check(M, q))


if __name__ == "__main__":
    run()
