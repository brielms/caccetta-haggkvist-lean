"""Certified alternating price updates. Run in Colab with assertions on."""

from fractions import Fraction as Q
from math import isqrt, lcm

import networkx as nx
import sympy as sp

from check_transport_flow import CASES, NO_MOVE, data, graph, interval, subst

P = 10**48


def lower(x):
    return Q((x.numerator*P)//x.denominator, P)


def upper(x):
    return -lower(-x)


def quote(left, right, links):
    """Return exact squared prices. Every leaf has proportional margins."""
    unit = lcm(*(v.denominator for v in [*left.values(), *right.values()]))
    a = {e: int(v*unit) for e, v in left.items()}
    b = {e: int(v*unit) for e, v in right.items()}
    h, g = {}, {}

    def split(X, Y):
        assert X and Y
        m, n = sum(a[e] for e in X), sum(b[z] for z in Y)
        net = nx.DiGraph()
        # Coalesce left arcs with identical neighborhoods inside this cut.
        groups = {}
        for e in X:
            groups.setdefault(frozenset(links[e] & Y), set()).add(e)
        for N, block in groups.items():
            net.add_edge('s', (0, N), capacity=n*sum(a[e] for e in block))
            for z in N:
                net.add_edge((0, N), (1, z), capacity=m*n+1)
        for z in Y:
            net.add_edge((1, z), 't', capacity=m*b[z])
        size, (near, _) = nx.minimum_cut(net, 's', 't')
        if size == m*n:
            h.update(dict.fromkeys(X, Q(n, m)))
            g.update(dict.fromkeys(Y, Q(m, n)))
            return
        U = {e for N, block in groups.items() if (0, N) in near for e in block}
        W = {z for z in Y if (1, z) in near}
        assert U and W != Y and all(links[e] & Y <= W for e in U)
        split(U, W)
        split(X-U, Y-W)

    split(set(a), set(b))
    # Together with the leaf flows, feasibility across the split certifies
    # global optimality. For the reversed orientation, swap left and right.
    assert all(h[e]*g[z] >= 1 for e in left for z in links[e])
    return h, g


def root_bound(sq, up):
    k = isqrt((sq.numerator*P**2)//sq.denominator)
    return Q(k+int(up), P)


def run(A, q=3, limit=10, radius=0):
    w, _, s = data(A, q)
    w, s = list(map(Q, w)), list(map(Q, s))
    n = len(w)
    assert not radius or q == 3
    s = [x+radius for x in s]
    arcs = {(i, j) for i in range(n) for j in range(n) if A[i, j]}
    links = []
    for t in range(1, q-1):
        B, C = A**t, A**(q-1-t)
        links.append({(i, j): {(k, l) for k, l in arcs if B[j, k] and C[l, i]}
                      for i, j in arcs})
    a, b = (w, w), (w, w)

    def charge(x):
        return sum(c*y for c, y in zip(s, x))

    for step in range(limit):
        side = step % 2
        bounds = []
        for up in (0, 1):
            # h decreases with left costs and increases with right costs.
            # The same statement for g has the two roles exchanged.
            idx = up ^ side
            left = {(i, j): a[1-idx][i]*w[j] for i, j in arcs}
            right = {(i, j): w[i]*b[idx][j] for i, j in arcs}
            p = [Q(0)]*n
            if radius:
                am, bm = sum(a[1-idx]), sum(b[idx])
                outside = root_bound(am/bm if side else bm/am, up)
                p = [radius*outside]*n
            for R in links:
                sq = quote(left, right, R)[side]
                for e in arcs:
                    p[e[side]] += w[e[1-side]]*root_bound(sq[e], up)
            old = (a, b)[side]
            rnd = upper if up else lower
            bounds.append([rnd(old[up][i]*(p[i]/s[i])**2) for i in range(n)])
        assert all(0 < l <= u for l, u in zip(*bounds))
        other = (b, a)[side]
        lo = charge(bounds[0])-charge(other[1])
        hi = charge(bounds[1])-charge(other[0])
        if lo > 0:
            assert lower(lo) > Q(1, P)
            print('Order', (3*radius+1)*n, 'cutoff', q, 'first gain at update', step+1,
                  'positive lower bound (rounded for display)', float(lo))
            return step+1
        assert hi < 0, 'increase precision for an undecided interval'
        if side:
            b = bounds
        else:
            a = bounds
    raise AssertionError('no gain within test horizon')


def main():
    for rows in [*NO_MOVE, *(c[0] for c in CASES)]:
        A = graph(rows)
        for B in (A, A.T):
            assert run(B) <= 2
    F = graph(CASES[3][0])
    # A singleton cut forces a strict initial loss inside the repeated block.
    w, _, _ = data(F)
    partners = {(k, l) for k in range(F.rows) for l in range(F.rows)
                if F[10, k] and F[k, l] and F[l, 6]}
    assert F[6, 10] and partners == {(5, 7), (2, 8)}
    assert w[6]*w[10] > sum(w[k]*w[l] for k, l in partners)
    B = sp.kronecker_product(sp.eye(4), F)+sp.kronecker_product(interval(1), sp.ones(11))
    for A in (B, B.T):
        assert run(A) == 4
    # The next cases use identical blocks on a tight interval circulant.
    # Budget differences are now per block, with one unit of mass per block.
    for r, first in [(1, 4), (2, 6), (4, 11), (8, 20), (16, 38)]:
        assert run(F, radius=r, limit=75) == first
    for q in (4, 5, 6):
        n = 3*q-1
        F = sp.Matrix(n, n, lambda i, j: int((int(j)-int(i)) % n in (1, 3)))
        C = sp.Matrix(q+1, q+1, lambda i, j: int((int(j)-int(i)) % (q+1) == 1))
        A = subst(C, 0, F)
        for M in (A, A.T):
            assert run(M, q) == 1


if __name__ == '__main__':
    main()
