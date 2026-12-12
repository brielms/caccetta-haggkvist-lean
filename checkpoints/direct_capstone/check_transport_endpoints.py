"""Exact endpoint transport checks. Run in Colab with NetworkX and SymPy."""

from math import isqrt, lcm

import networkx as nx
import sympy as sp

from check_transport_reversal import CASES, NO_MOVE, check_graph, graph


def lower(left, right, links):
    """Split unmatched cuts, certifying proportional allocations on the leaves."""
    scale = lcm(*(int(t.q) for t in [*left.values(), *right.values()]))
    a = {e: int(c * scale) for e, c in left.items()}
    b = {e: int(c * scale) for e, c in right.items()}
    precision = 10**18

    def solve(X, Y):
        if not X or not Y:
            return 0
        m = sum(a[e] for e in X)
        n = sum(b[e] for e in Y)
        net = nx.DiGraph()
        for e in X:
            net.add_edge("s", (0, e), capacity=n * a[e])
            for z in links[e] & Y:
                net.add_edge((0, e), (1, z), capacity=m*n + 1)
        for z in Y:
            net.add_edge((1, z), "t", capacity=m * b[z])
        size, (near, _) = nx.minimum_cut(net, "s", "t")
        if size == m*n:
            return 2 * isqrt(m*n*precision**2)
        U = {e for e in X if (0, e) in near}
        W = {z for z in Y if (1, z) in near}
        assert U and W != Y and all(links[e] & Y <= W for e in U)
        return solve(U, W) + solve(X - U, Y - W)

    return sp.Rational(solve(set(a), set(b)), precision * scale)


def check(A, q):
    """Use just the positive forward equalizer."""
    n = A.rows
    w = (sp.eye(n) + q*A).inv() * sp.ones(n, 1)
    assert min(w) > 0
    w = w / sum(w)
    outload, inload = A*w, A.T*w
    s = (q - 1)*outload - inload
    assert min(s) > 0
    a = [w[i]*((q-2)*outload[i]/s[i])**2 for i in range(n)]
    b = [w[i]*((q-2)*inload[i]/s[i])**2 for i in range(n)]
    arcs = {(i, j) for i in range(n) for j in range(n) if A[i, j]}
    left = {(i, j): a[i]*w[j] for i, j in arcs}
    right = {(i, j): w[i]*b[j] for i, j in arcs}
    gap = -sum((a[i]+b[i])*s[i] for i in range(n))
    for t in range(1, q-1):
        B, C = A**t, A**(q-1-t)
        links = {(i, j): {(k, l) for k, l in arcs if B[j, k] and C[l, i]}
                 for i, j in arcs}
        gap += lower(left, right, links)
    return gap


def separated(A):
    """Close every pair under external rows that distinguish two members."""
    for i in range(A.rows):
        for j in range(i):
            block = {i, j}
            todo = [j]
            while todo:
                u = todo.pop()
                for v in set(range(A.rows)) - block:
                    if A[v, i] != A[v, u]:
                        block.add(v)
                        todo.append(v)
            if len(block) < A.rows:
                return False
    return True


def block_obstruction():
    """On the four-cycle of identical blocks, reciprocal prices certify L > V."""
    B = graph([10, 1540, 264, 640, 41, 133, 1041, 322, 593, 1120, 52])
    check_graph(B)
    A = sp.kronecker_product(sp.eye(4), B) + sp.kronecker_product(
        graph([2, 4, 8, 1]), sp.ones(11))
    assert all(sp.trace(A**i) == 0 for i in (1, 2, 3))
    assert min(sp.eye(44) + A + A.T + A**2) >= 1
    assert min((sp.eye(44) + A)**43) > 0
    assert all(A[i, j] == A[i, 0] for i in range(11, 44) for j in range(11))
    assert not separated(A) and not separated(A.T)
    forward = [(0, 3), (1, 9), (1, 10), (2, 3), (3, 7), (4, 3),
               (4, 5), (5, 2), (6, 10), (10, 2), (10, 4), (10, 5)]
    reverse = [(1, 7), (2, 5), (2, 10), (4, 10), (6, 7), (6, 9),
               (7, 3), (8, 7), (9, 1), (10, 1), (10, 6), (10, 9)]
    for M, marked in [(A, forward), (A.T, reverse)]:
        n = M.rows
        w = (sp.eye(n) + 3*M).inv() * sp.ones(n, 1)
        assert min(w) > 0 and sum(w) > 1
        w = w / sum(w)
        o, r = M*w, M.T*w
        s = 2*o-r
        assert min(s) > 0
        a = [w[i]*(o[i]/s[i])**2 for i in range(n)]
        b = [w[i]*(r[i]/s[i])**2 for i in range(n)]
        arcs = {(i, j) for i in range(n) for j in range(n) if M[i, j]}
        S = {(i+h, j+h) for i, j in marked for h in range(0, n, 11)}
        N = {(k, l) for k, l in arcs if any(M[j, k] and M[l, i] for i, j in S)}
        assert S <= arcs and not S & N
        h = {e: sp.Rational(5, 6) if e in S else sp.Rational(6, 5) if e in N else 1
             for e in arcs}
        assert all(h[i, j]*h[k, l] >= 1 for i, j in arcs for k, l in arcs
                   if M[j, k] and M[l, i])
        cap = sum((a[i]*w[j]+w[i]*b[j])*h[i, j] for i, j in arcs)
        target = sum((a[i]+b[i])*s[i] for i in range(n))
        assert target - cap > sp.Rational(1, 2100)
        print("order 44, certified shortfall", float(target - cap))


def main():
    block_obstruction()
    for rows in [case[0] for case in CASES] + NO_MOVE:
        A = graph(rows)
        check_graph(A)
        assert separated(A) and separated(A.T)
        margins = [check(A, 3), check(A.T, 3)]
        assert min(margins) > 0
        print("order", A.rows, "lower bounds", *map(float, margins))


if __name__ == "__main__":
    main()
