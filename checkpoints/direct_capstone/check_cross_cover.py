"""Exact checks for complementary pricing at three. Run on Colab."""
from fractions import Fraction
from math import lcm

import sympy as sp
from check_cross_cuts import CASES, NO_MOVE, OTHER, graph, rows, subsets, cuts

BLOCK = [10336, 16321, 16259, 6, 12, 24, 48, 4193, 8416, 353, 736, 1376, 2656, 5216]


def solve(A, obstruction=False):
    n = A.rows
    assert all(sp.trace(A**i) == 0 for i in (1, 2, 3))
    assert min(sp.eye(n)+A+A.T+A**2) >= 1
    v = (sp.eye(n)+3*A).inv()*sp.ones(n, 1)
    assert min(v) > 0 and sum(v) > 1
    scale = lcm(*(int(t.q) for t in v))
    w = [int(x*scale) for x in v]
    out, inc = rows(A), rows(A.T)
    E = [set(range(n)) - out[i] - inc[i] - {i} for i in range(n)]

    def mass(S):
        return sum(w[i] for i in S)

    def loss(i, T, R):
        return mass(T)-mass(E[i].intersection(set().union(*(R[k] for k in T))))

    def best(R):
        ans = []
        for i in range(n):
            d, X = 0, set()
            for T in subsets(R[i]):
                e = loss(i, T, R)
                if e > d:
                    d, X = e, set(T)
            ans.append((d, X))
        return list(zip(*ans))

    u, X = best(out)
    v, Y = best(inc)
    F, G = (sum(w[i]*r[i] for i in range(n)) for r in (u, v))

    def price(R, L, B, bill, forward):
        # R and B have the same orientation. L has the opposite orientation.
        C = [B[i].intersection(j for j in R[i] if i in L[j]) for i in range(n)]
        tax = [Fraction(0)]*n
        for i in range(n):
            D = max([0]+[loss(i, T, R) for T in subsets(C[i])])
            if not C[i]:
                continue
            if forward:
                for T in subsets(C[i]):
                    assert 3*loss(i, T, R) <= mass(T)-w[i]
                rate = Fraction(D, 3*D+w[i])
            else:
                rate = min(1, Fraction(D, min(w[j] for j in C[i])))
            for j in C[i]:
                tax[j] = max(tax[j], rate)
        a = [w[j]*(1-tax[j]) for j in range(n)]
        for i in range(n):
            for T in subsets({j for j in R[i] if i in L[j]}):
                assert sum(a[j] for j in T) <= mass(T)-loss(i, T, R)
        return sum((w[j]-a[j])*bill[j] for j in range(n))

    left = G-F-price(out, Y, X, v, True)
    right = F-G-price(inc, X, Y, u, False)
    if obstruction:
        module = {0, 7, 8, 9, 10, 11, 12, 13}
        assert all(len({(A[i,j], A[j,i]) for j in module}) == 1
                   for i in set(range(n))-module)
        assert (F, G) == (578619, 577371)
        # Under a <= w each overloaded cut below costs at least
        # min(w[i], min(b[j] for j in T))*loss, even allowing a row slack.
        def obstruction_cost(R, L, bill, i, T):
            assert all(j in R[i] and i in L[j] for j in T)
            return min(w[i], min(bill[j] for j in T))*loss(i, T, R)
        assert obstruction_cost(out, Y, v, 0, {6}) == 3366 > G-F
        assert obstruction_cost(inc, X, u, 6, module) == 4590 > F-G
        assert left < 0 and right < 0
        # Raising the prices on a proper subset succeeds.
        for R, L, bill, target, a in [
            (out, Y, v, F, [2512, 2404, 0, 2419, 2374, 2476, 2305]+[0]*7),
            (inc, X, u, G, [2374, 0, 2305, 0, 2404, 0, 2419]+[0]*7)
        ]:
            assert min(a) >= 0 and any(a[i] > w[i] for i in range(n))
            for i in range(n):
                for T in subsets({j for j in R[i] if i in L[j]}):
                    assert sum(a[j] for j in T) <= mass(T)-loss(i, T, R)
            assert sum(x*y for x, y in zip(a, bill)) == target+1806
        assert cuts(A, 3, w, 1)[0] == cuts(A.T, 3, w, 1)[0] == 1806
        print("14 vertices: reductions alone fail, unrestricted gains 1806 in both directions")
    return left, right, 2*G >= 3*F


if __name__ == '__main__':
    total = dominant = forward = 0
    for g in [*NO_MOVE, *(x[0] for x in CASES), *OTHER]:
        M = graph(g)
        for A in (M, M.T):
            left, right, easy = solve(A)
            assert max(left, right) >= 0
            dominant += int(easy)
            forward += int(left >= 0)
            total += 1
    print('dominant', dominant, 'first discount', forward, 'either direction', total)
    solve(graph(BLOCK), obstruction=True)
