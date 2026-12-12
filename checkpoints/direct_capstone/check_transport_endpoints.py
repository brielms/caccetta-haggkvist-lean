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


def main():
    for rows in [case[0] for case in CASES] + NO_MOVE:
        A = graph(rows)
        check_graph(A)
        margins = [check(A, 3), check(A.T, 3)]
        assert min(margins) > 0
        print("order", A.rows, "lower bounds", *map(float, margins))


if __name__ == "__main__":
    main()
