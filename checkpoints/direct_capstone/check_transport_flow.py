"""Exact flow and cut checks for the matched and unused parts of a first-band request.

Run on Colab with assertions enabled, SciPy, NetworkX and SymPy.
SciPy proposes the primal and dual certificates. All comparisons are exact.
"""
from collections import defaultdict
from itertools import combinations

import sympy as sp
from check_transport_reversal import CASES, NO_MOVE, graph


def interval(k):
    n = 3*k + 1
    return sp.Matrix(n, n, lambda i, j: int(1 <= (int(j)-int(i)) % n <= k))


def subst(B, index, F):
    labels = list(range(B.rows)) + [index] * (F.rows - 1)
    A = B.extract(labels, labels)
    ids = [i for i, k in enumerate(labels) if k == index]
    for i, u in enumerate(ids):
        for j, v in enumerate(ids):
            A[u, v] = F[i, j]
    return A


def data(A, q=3):
    n = A.rows
    assert all(sp.trace(A**i) == 0 for i in range(1, q+1))
    assert min((sp.eye(n) + A)**(q-1) + A.T) >= 1
    w = (sp.eye(n) + q*A).inv()*sp.ones(n, 1)
    assert min(w) > 0 and sum(w) > 1
    w /= sum(w)
    out = A*w
    s = (q-1)*out-A.T*w
    assert min(s) > 0
    check_floor(A, w, out, q)
    return w, out, s


def check_floor(A, w, out, q):
    """Check the proportional first-band floor independently of minimality."""
    import networkx as nx
    from math import lcm

    n = A.rows
    scale = lcm(*(int(t.q) for t in w))
    mass = [int(t*scale) for t in w]
    for k in range(n):
        row = [j for j in range(n) if A[k, j]]
        m = int(out[k]*scale)
        assert m > 0
        cap = ((q-1)*m+mass[k])*m
        G = nx.DiGraph()
        for j in row:
            G.add_edge('source', ('L', j), capacity=((q-1)*m+mass[k])*mass[j])
            for i in range(n):
                if A[j, i] and not A[k, i]:
                    assert not A[i, k] and i != k
                    G.add_edge(('L', j), ('R', i), capacity=cap+1)
                    G.add_edge(('R', i), 'sink', capacity=q*m*mass[i])
        assert nx.maximum_flow_value(G, 'source', 'sink') == cap


def covers(A, w, j, k):
    # All inclusion-minimal covers of the links l -> i with k -> l, i -> j
    # occur here. Identical rows can be taken together at no extra cost.
    groups = defaultdict(lambda: sp.S.Zero)
    for i in range(A.rows):
        if A[i, j]:
            N = frozenset(l for l in range(A.rows) if A[k, l] and A[l, i])
            if N:
                groups[N] += w[i]
    for r in range(len(groups) + 1):
        for uncovered in combinations(groups, r):
            B = sum((w[l] for l in frozenset().union(*uncovered)), sp.S.Zero)
            C = sum((groups[N] for N in groups if N not in uncovered), sp.S.Zero)
            yield B, C


def local(A, values, j, k, floor):
    # Relative multipliers a_k = t and b_j = 1-t. Every cover must pay.
    w, out, s = values
    assert A[j, k]
    L = (2+w[k]/out[k])/3 if floor else sp.S.Zero
    lo, hi = sp.S.Zero, sp.S.One
    for B, C in covers(A, w, j, k):
        x = (2-L)*B + L*out[k]-s[k]
        y = (2-L)*C - s[j]
        if x == y:
            if x < 0:
                return None
        elif x > y:
            lo = max(lo, y/(y-x))
        else:
            hi = min(hi, y/(y-x))
        if lo > hi:
            return None
    for scale in (10, 100, 1000, 10000):
        x = sp.Rational(sp.ceiling(lo*scale), scale)
        if lo < x < hi:
            return x
    return (lo+hi)/2


def find(A, values, floor):
    for j in range(A.rows):
        for k in range(A.rows):
            if A[j, k]:
                t = local(A, values, j, k, floor)
                if t is not None:
                    return j, k, t
    return None


def hybrid():
    A = interval(2)
    for j, B in [(0, graph(CASES[3][0])), (1, interval(1)), (3, graph(CASES[1][0])),
                 (4, interval(1)), (5, interval(1))]:
        A = subst(A, j, B)
    return A


def pooled(A, values, q=3, scales=(sp.S.One,), dual=False):
    """Solve a finite LP, then verify either a payment or a strict dual bound."""
    import numpy as np
    from scipy.optimize import linprog
    from scipy.sparse import lil_matrix

    w, out, s = values
    n = A.rows
    arcs = [(i, j) for i in range(n) for j in range(n) if A[i, j]]
    m = len(arcs)
    links = []
    for t in range(1, q-1):
        B, C = A**t, A**(q-1-t)
        for e, (i, j) in enumerate(arcs):
            for z, (k, l) in enumerate(arcs):
                if B[j, k] and C[l, i]:
                    links.extend((t, e, z, g) for g in scales)
    L = [(q-1+w[i]/out[i])/q for i in range(n)]
    size = 2*n + len(links)
    mat = lil_matrix((2*m*(q-2), size))
    obj = np.zeros(size)
    for i in range(n):
        obj[i] = float(s[i]-L[i]*out[i])
        obj[n+i] = float(s[i])
    for t in range(1, q-1):
        off = 2*m*(t-1)
        for e, (i, j) in enumerate(arcs):
            mat[off+e, i] = -float(w[j])
            mat[off+m+e, n+j] = -float(w[i])
    for d, (t, e, z, g) in enumerate(links, 2*n):
        off = 2*m*(t-1)
        mat[off+e, d] = float(g)
        mat[off+m+z, d] = float(1/g)
        obj[d] = float(g*L[arcs[e][0]]-2) if t == 1 else -2.
    norm = np.zeros((1, size))
    norm[0, :2*n] = 1.
    res = linprog(obj, A_ub=mat.tocsr(), b_ub=np.zeros(mat.shape[0]),
                  A_eq=norm, b_eq=[1.], method='highs')
    assert res.success
    if dual:
        assert scales == (sp.S.One,)
        def price(d):
            b = -res.ineqlin.marginals[d]
            return sp.Rational(max(0, round(b*10**10)+2), 10**10)
        h, k = {}, {}
        left, right = [sp.S.Zero]*n, [sp.S.Zero]*n
        for t in range(1, q-1):
            off = 2*m*(t-1)
            for e, (i, j) in enumerate(arcs):
                h[t, e] = price(off+e) + (L[i] if t == 1 else 0)
                k[t, e] = price(off+m+e)
                left[i] += w[j]*h[t, e]
                right[j] += w[i]*k[t, e]
        assert all(h[t, e]+k[t, z] >= 2 for t, e, z, _ in links)
        gap = min(s[i]-max(left[i], right[i]) for i in range(n))
        assert gap > 0
        return gap

    # Round only the link amounts. Reconstruct all capacities exactly.
    cells = defaultdict(lambda: [sp.S.Zero]*3)
    for d, (t, e, z, g) in enumerate(links, 2*n):
        score = sp.Rational(max(0, round(res.x[d]*10**14)), 10**14)
        if score:
            v = cells[t, e, z]
            v[0] += g*score
            v[1] += score/g
            v[2] += score
    row, col = defaultdict(int), defaultdict(int)
    payment = 0
    for (t, e, z), (x, y, score) in cells.items():
        assert x > 0 and y > 0 and 0 < score**2 <= x*y
        row[t, e] += x
        col[t, z] += y
        payment += 2*score
    a, b = [sp.S.Zero]*n, [sp.S.Zero]*n
    for t in range(1, q-1):
        for e, (i, j) in enumerate(arcs):
            a[i] = max(a[i], sp.S(row[t, e])/w[j])
            b[j] = max(b[j], sp.S(col[t, e])/w[i])
    assert sum(a)+sum(b) > 0
    for t in range(1, q-1):
        for e, (i, j) in enumerate(arcs):
            unused = a[i]*w[j]-row[t, e]
            assert unused >= 0 and col[t, e] <= w[i]*b[j]
            if t == 1:
                payment += L[i]*unused
    goal = sum((a[i]+b[i])*s[i] for i in range(n))
    assert payment > goal
    return (payment-goal)/(sum(a)+sum(b))


def higher(q):
    n = 3*q-1
    F = sp.Matrix(n, n, lambda i, j: int((int(j)-int(i)) % n in (1, 3)))
    C = sp.Matrix(q+1, q+1, lambda i, j: int((int(j)-int(i)) % (q+1) == 1))
    A = subst(C, 0, F)
    for M in (A, A.T):
        v = data(M, q)
        loss = pooled(M, v, q, dual=True)
        gain = pooled(M, v, q, (sp.S.One, sp.Rational(97, 100), sp.Rational(100, 97)))
        print('Cutoff', q, 'unit-rate shortfall', float(loss), 'three-rate gain', float(gain))


def main():
    for q in (4, 5, 6):
        higher(q)
    for rows in [*NO_MOVE, *(entry[0] for entry in CASES)]:
        A = graph(rows)
        for B in (A, A.T):
            v = data(B)
            assert find(B, v, False) is not None
            assert find(B, v, True) is not None
        print('Local pass in both directions', A.rows)
    A = hybrid()
    w, out, s = v = data(A)
    assert A.rows == 36
    assert find(A, v, False) is None
    t = local(A, v, 2, 30, True)
    assert t == sp.Rational(101, 200)
    print('Order 36, floor needed for the local test, arc 2 -> 30', t)
    B = graph(CASES[3][0])
    A = sp.kronecker_product(sp.eye(4), B) + sp.kronecker_product(interval(1), sp.ones(11))
    for M in [A, A.T]:
        v = data(M)
        assert find(M, v, False) is None
        assert find(M, v, True) is None
        gain = pooled(M, v)
        assert gain > sp.Rational(78, 10000)
        print('Certified pooled surplus', float(gain))
    print('Order 44, neither local version works')


if __name__ == '__main__':
    main()
