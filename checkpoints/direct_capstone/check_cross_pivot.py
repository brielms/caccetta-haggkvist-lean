"""Exact controls for q=3. Run in Colab with assertions enabled."""
from math import lcm

import sympy as sp
from check_cross_cuts import graph, rows, subsets, cuts
from check_transport_reversal import CASES, check_graph


PRIME = [2062, 7184, 20498, 41476, 20672, 4099, 905, 41,
         163, 59648, 8392, 58368, 3648, 33076, 1440, 16692]


def equalizer(A):
    v = (sp.eye(A.rows)+3*A).inv()*sp.ones(A.rows, 1)
    scale = lcm(*(int(i.q) for i in v))
    w = [int(x*scale) for x in v]
    assert all(w[i]+3*sum(w[j] for j in T) == scale for i, T in enumerate(rows(A)))
    return w


def terminal(A, w):
    # Every nonempty terminal set contains the entire reachable set
    # of each of its vertices. Conversely, each reachable set is terminal.
    out, inc = rows(A), rows(A.T)
    mass = lambda S: sum(w[j] for j in S)
    margins = []
    for i, S in enumerate(out):
        for j in S:
            U, todo = {j}, [j]
            while todo:
                k = todo.pop()
                new = (out[k] & S) - U
                U.update(new)
                todo.extend(new)
            margins.append(mass(U)-w[i]-3*(mass(inc[i])-mass(S)))
    return min(margins)


def check_prime(A, reverse):
    n = A.rows
    check_graph(A)
    w = equalizer(A)
    assert min(w) > 0
    out, inc = rows(A), rows(A.T)
    E = [set(range(n))-out[i]-inc[i]-{i} for i in range(n)]
    mass = lambda S: sum(w[j] for j in S)
    s = [2*mass(out[i])-mass(inc[i]) for i in range(n)]
    assert min(s) > 0

    def fee(i, T, R):
        return mass(E[i].intersection(set().union(*(R[j] for j in T))))

    def maxima(R):
        ans = []
        for i in range(n):
            scores = [(mass(T)-fee(i, T, R), T) for T in subsets(R[i])]
            if R is out:
                for d, T in scores:
                    assert 3*d <= mass(T)-w[i]
                    if len(T) > 1:
                        assert 3*d < mass(T)-w[i]
            top = max(0, max(d for d, _ in scores))
            ans.extend((i, T, d) for d, T in scores if d == top)
        return ans

    X, Y = maxima(out), maxima(inc)
    if not reverse:
        # There are no nonempty tied maximizers in zero-deficit rows.
        assert X == [(1, (12,), 71590)] and Y == [(12, (1,), 37936)]
        assert w[1]*71590 == 18193309880 and w[12]*37936 == 19027521584
        assert sum(w) == 3820949
        assert terminal(A, w) < 0
        for R, i, j, d, other, expected in [
            (inc, 1, 12, 71590, 19027521584, -3550049944),
            (out, 12, 1, 37936, 18193309880, -1881626536),
        ]:
            # A single fractional cut of mass d covers all demand.
            # The column supply w[j] bounds d, so paying for an
            # overload cannot increase this upper bound.
            assert d <= w[j]
            assert d*fee(j, {i}, R)-other == expected < 0
            assert cuts(A if R is inc else A.T, 3, w, 1)[0] == expected
    else:
        assert cuts(A.T, 3, w, 1)[0] == 89980152554726554

    # One pair of endpoints suffices here even without the price floor.
    if not reverse:
        i, l = 13, 10
        flow = [(2, 12, 191389), (2, 14, 2101), (4, 12, 10889),
                (5, 1, 187092), (5, 12, 299291), (8, 1, 67040), (15, 14, 219854)]
    else:
        i, l = 1, 10
        flow = [(0, 6, 93097623), (0, 7, 123513803), (8, 6, 251438180),
                (2, 3, 239547701), (2, 13, 108264168), (5, 13, 307199099), (5, 7, 9615495)]
    for j, k, t in flow:
        assert t > 0 and A[i, j] and A[j, k] and A[k, l] and A[l, i]
    for v in range(n):
        assert sum(t for j, k, t in flow if j == v) <= w[v]
        assert sum(t for j, k, t in flow if k == v) <= w[v]
    payout = 2*sum(t for _, _, t in flow)
    assert payout > s[i]+s[l]
    print("Reverse" if reverse else "Forward", "link payment", payout, "cost", s[i]+s[l])


def wave_control():
    F = graph(CASES[3][0])
    k = F.rows
    assert k == 11
    A = sp.Matrix(4*k, 4*k, lambda i, j:
                  F[i % k, j % k] if i//k == j//k else int((j//k-i//k) % 4 == 1))
    for u, v, b in [(0, 2*k+5, k), (2*k+8, 9, 3*k)]:
        A[v, u] = 1
        A[u, b] = 0
        for t in range(1, k):
            A[b+t, v] = 0
    check_graph(A)
    w, p = equalizer(A), equalizer(A.T)
    assert min(w) > 0 and min(p) < 0
    assert terminal(A, w) > 0
    print("Wave control, minimum terminal difference", terminal(A, w), "mass", sum(w))


if __name__ == "__main__":
    A = graph(PRIME)
    check_prime(A, False)
    check_prime(A.T, True)
    wave_control()
