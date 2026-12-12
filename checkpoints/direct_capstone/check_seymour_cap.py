"""Integer certificates for the two FDN obstructions. Run with Python and NumPy.
The graph routines come from check_frac_dom_nonedge.py (which imports SciPy).
No floating-point solver is used here.
"""
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path

import numpy as np

from check_frac_dom_nonedge import (
    circulant, is_q_free, lex_prod, masks_to_adj, nonedge_matrix,
)
from check_neighborhood_weights import substitute
from check_sparse_squares import ROWS


C4 = circulant(4, [1])
CUBE = lex_prod(C4, lex_prod(C4, C4))
B = masks_to_adj([520, 481, 2, 516, 13, 80, 144, 272, 48, 484])
SINGLE = np.zeros((1, 1), dtype=int)


def structural(a, prime=False):
    n = len(a)
    e = nonedge_matrix(a)
    assert is_q_free(a, 3)
    assert np.all(a @ a >= e)  # Both missing orientations have a two-step return.
    rows = [set(np.flatnonzero(r)) for r in a]
    cols = [set(np.flatnonzero(r)) for r in a.T]
    for i in range(n):
        seen = {i}
        while len(seen) < n:
            bigger = seen.union(*(rows[j] for j in seen))
            assert seen < bigger
            seen = bigger
    if prime:
        for i, j in combinations(range(n), 2):
            # Any module containing this pair must contain every distinguisher.
            forced = {i, j}
            todo = [j]
            while todo:
                k = todo.pop()
                add = ((rows[i] ^ rows[k]) | (cols[i] ^ cols[k])) - forced
                todo.extend(add)
                forced.update(add)
            assert len(forced) == n


def kkt(a, x, mu, unit):
    """Prices x/unit, mu/unit. Keep the nonnegativity multipliers at zeros."""
    x, mu = np.array(x), np.array(mu)
    e = nonedge_matrix(a)
    assert is_q_free(a, 3)
    assert min(x) >= 0 and min(mu) >= 0 and unit > 0
    load = a.T @ x
    residual = e @ x - a @ mu
    assert min(load) >= unit and np.all(mu * (load - unit) == 0)
    assert min(residual) >= 0 and np.all(x * residual == 0)
    assert int(x @ e @ x) == unit * int(sum(mu))
    return F(int(sum(mu)), unit)


def averaged(name, a, x, mu, unit, s):
    value = kkt(a, x, mu, unit)
    x, mu, s = map(np.array, (x, mu, s))
    e = nonedge_matrix(a)
    assert min(s) >= 0 and sum(s) > 0
    assert np.all(((e - a) @ s)[x > 0] >= 0)
    assert s @ (e @ x - a @ mu) == 0
    assert 3 * int(s @ a @ mu) <= int(sum(mu)) * int(sum(s))
    print(name, "weighted cap passes, energy", value)


def controls():
    averaged("dan27_rev", masks_to_adj(ROWS).T,
             [0,2,2,2,2,2,0,2,2,2,2,2,1,1,2,2,2,2,2,22,22,32,22,32,22,0,0],
             [0,2,2,2,2,2,0,2,2,2,2,2,0,2,2,2,2,2,2,22,32,22,22,32,22,0,0], 54,
             [0,1,1,1,1,1,0,1,1,1,1,1,0,1,1,1,1,1,1,16,16,16,16,16,16,0,0])
    averaged("dan10", masks_to_adj([254,508,8,16,32,68,140,284,572,125]),
             [2,1,0,0,0,0,0,1,2,2], [2,2,0,0,0,0,0,0,2,2], 2,
             [1,1,0,0,0,0,0,0,1,1])
    averaged("mixed13", masks_to_adj([7056,8,7088,1125,2818,7057,4916,2,2690,2178,4436,130,18]),
             [0,4,3,4,1,1,0,0,1,1,0,1,0], [0,4,0,4,0,0,0,0,0,0,4,0,4], 4,
             [0,1,1,1,1,0,0,0,0,0,0,0,0])
    c10 = circulant(10, [1, 2, 3])
    t6 = np.triu(np.ones((6, 6), dtype=int), 1)
    averaged("C4[C10,C10,T6,T6]", substitute(C4, [c10, c10, t6, t6]),
             [70]*10 + [100]*10 + [650] + [70]*6 + [440] + [70]*4,
             [100]*10 + [91]*10 + [817] + [0]*5 + [700] + [0]*5, 1000,
             [1]*20 + [10] + [0]*5 + [10] + [0]*5)
    averaged("C4[C4[C4]]", CUBE, [1]*64, [1]*64, 21, [1]*64)

    # Exact limit in block masses. A transitive block puts mu and s at its source.
    # The two circulant blocks have internal in-, out- and nonedge loads of 1/3.
    a = C4.astype(object) + np.diag([F(1,3), F(1,3), 0, 0])
    e = nonedge_matrix(C4).astype(object) + np.diag([F(1,3), F(1,3), 0, 0])
    x = np.array([F(2,3), 1, 1, F(7,9)])
    mu = np.array([1, F(8,9), F(22,27), F(2,3)])
    s = np.array([F(1,4)]*4)
    assert np.all(a.T @ x == 1) and np.all(e @ x == a @ mu)
    assert np.all(e @ s == a @ s) and 3 * (s @ a @ mu) <= sum(mu)
    assert x @ e @ x == sum(mu) == F(91,27)
    print("C4[Cinf,Cinf,Tinf,Tinf] limiting block test passes, energy", sum(mu))


def base_obstruction():
    for split in (False, True):
        a = substitute(B, [SINGLE]*9 + [np.array([[0, 1], [0, 0]])]) if split else B
        structural(a)
        x = [21,21,36,15,15,9,9,9,9] + ([3,3] if split else [6])
        mu = [4,57,4,19,73,8,8,8,8,53] + [0]*split
        p = np.array([0,4,0,0,8,0,0,0,0,6] + [0]*split)
        r = np.array([12,0,10,2,0,4,4,4,4,0] + [0]*split)
        s = np.array([3,3,3,0,4,1,1,1,1,3] + [0]*split)
        assert kkt(a, x, mu, 36) == F(121,18)
        averaged(f"B{len(a)}", a, x, mu, 36, s)
        e = nonedge_matrix(a)
        assert min(x) > 0 and all((m > 0) == (z == 36) for m, z in zip(mu, a.T @ x))
        assert min(p) >= 0 and min(r) >= 0 and sum(r) == 40
        assert all(m > 0 or b == 0 for m, b in zip(mu, r))
        assert min(a @ r + (a.T - e) @ p) == 14
        assert sum(s) == 20 and min((e - a) @ s) >= 0
        assert max((a.T @ s)[np.array(mu) > 0]) == 7
        # This lower-cost feasible vector separates stationarity from global minimality.
        y = np.array([0,0,4,4,4,1,1,1,1,3] + [0]*split)
        assert min(a.T @ y) >= 4 and F(int(y @ e @ y), 16) == F(23,4) < F(121,18)
        print(len(a), "vertices, exact Seymour cap 7/20 > 1/3")


def near_three(k):
    """Check the expanded family, including every vertex in the two 37-blocks."""
    assert k >= 3
    n, d = 3*k + 1, 950*k + 1788
    h = circulant(37, range(1, 13))
    a = substitute(circulant(n, range(1, k+1)), [B] + [
        h if i in (k, 2*k+1) else SINGLE for i in range(1, n)])
    e = nonedge_matrix(a)
    x = [259,259,444,185,185,111,111,111,111,74]
    u = [7800*k + 1229776, 13204650*k + 28497828, 7800*k + 1229776,
         4401550*k + 9499276, 18473250*k + 37806340] + [1761400*k + 3922688]*4 + [
         13196850*k + 27268052]
    p = [t*n for t in [0,4,0,0,8,0,0,0,0,6]]
    r = [t*n for t in [12,0,10,2,0,4,4,4,4,0]]
    s = [3,3,3,0,4,1,1,1,1,3]
    for i in range(1, n):
        x.append({k:2738, 2*k:2282, 2*k+1:1406, 3*k:1838}.get(i, 950))
        u.append({1:23452900*k + 59231000, k:48999100*k + 103764872,
                  k+1:30791300*k + 76687928, 2*k:43652500*k + 89958200,
                  2*k+1:36137900*k + 90494600}.get(i, 22562500*k + 50264600))
        p.append(32*n-2 if i == k else 4*n + 6*((i-1) % k + 1) - 2*((i-1)//k))
        r.append(0)
        s.append(20)

    def expand(v):
        return np.array([y for i, z in enumerate(v) for y in (
            [z]*37 if i-9 in (k, 2*k+1) else [37*z])], dtype=object)

    x, u, p, r, s = map(expand, (x, u, p, r, s))
    assert is_q_free(a, 3)
    assert min(x) > 0 and min(u) > 0
    assert np.all(a.T @ x == 37*d) and np.all(25*d*(e @ x) == a @ u)
    val = F(sum(u), 37*25*d*d)
    assert val == 3 + F(902500*k + 2010584, d*d)
    assert min(p) >= 0 and min(r) >= 0 and min(s) >= 0
    assert sum(r) == 37*40*n and sum(s) == 37*20*n
    assert np.all(a @ r + (a.T - e) @ p == 37*(40*k + 14))
    assert min((e-a) @ s) >= 0 and max(a.T @ s) == 37*(20*k + 7)
    assert 3 * (s @ a @ u) <= sum(u) * sum(s)
    # The proof by polynomial interpolation in SeymourCap.md uses equalities
    # for the full row vectors, not just the minimum or maximum in a sample.
    assert sum(x) == 37*(3*d + 950)
    assert np.all((e-a) @ s == np.array(
        [37*t for t in [4,0,4,1,0,2,2,2,2,0]] + [0]*(len(a)-10)))
    want = [37*(20*k + t) for t in [7,3,7,7,4,7,7,7,7,3]]
    for i in range(1, n):
        want.extend([37*20*k + 240]*37 if i in (k, 2*k+1) else [37*20*k])
    assert np.all(a.T @ s == want)
    assert x @ ((e-a) @ s) == 37**2 * 3885
    print("k =", k, "energy", val, "cap", F(20*k+7, 20*n))



def dan27_stationary():
    """Strict local minimum of the clipped program, using exact integer arithmetic."""
    a = masks_to_adj(ROWS).T
    structural(a, prime=True)
    e = nonedge_matrix(a)
    t = 6908239
    x = np.array([0,114667,212002,250936,231469,153601,17304,69244,186046,
                  244447,244447,186046,69244,17304,153601,231469,250936,
                  212002,114667,2961446,2961046,2959772,2962013,2959054,2962193,0,0])
    d = np.maximum(t - a.T @ x, 0)
    g = e @ x - 3 * a @ d
    assert not np.any(a.T @ x == t)
    assert np.all(x >= 0) and np.all(g[x > 0] == 0) and np.all(g[x == 0] > 0)
    assert list(np.flatnonzero(x == 0)) == [0,25,26]
    assert list(np.flatnonzero(d == 0)) == [6,25,26]
    h = e + 3 * a[:,d > 0] @ a[:,d > 0].T
    assert positive_determinant(h[np.ix_(x > 0, x > 0)]) == 393769623
    value = F(int(x @ e @ x + 3 * (d @ d)), t*t)
    assert value == F(3 * int(sum(d)), t) == F(20725026,6908239)
    print("dan27_rev strict local deficit minimum", value)


def positive_determinant(mat):
    """Certify positive definiteness by checking every leading principal minor."""
    assert np.array_equal(mat, mat.T)
    b = mat.astype(object)
    prev = 1
    while len(b):
        pivot = b[0,0]
        assert pivot > 0
        rem = pivot*b[1:,1:] - np.outer(b[1:,0], b[0,1:])
        assert np.all(rem % prev == 0)
        b, prev = rem // prev, pivot
    return prev


def dan27_dnn():
    """DNN separation even with relaxed complementarity and arc-wise upper bounds."""
    a = masks_to_adj(ROWS).T
    n = len(a)
    rows = Path(__file__).with_name("dan27_rev_dnn.txt").read_text(encoding="ascii").splitlines()
    assert len(rows) == 2*n+1
    g = np.zeros((len(rows), len(rows)), dtype=object)
    for i, line in enumerate(rows):
        entries = list(map(int, line.split()))
        assert len(entries) == i+1
        g[i,:i+1] = g[:i+1,i] = entries
    positive_determinant(g)
    eye = np.eye(len(g), dtype=object)
    x, d, t = eye[:n], eye[n:-1], eye[-1]
    slack = a.T @ x + d - t
    tails, heads = np.where(a)
    forms = np.vstack([eye, slack, t-x, t-d, t-x[tails]-d[heads]])
    assert forms.shape == (363,55)
    assert (forms @ g @ forms.T).min() >= 0
    assert np.all(np.diag(d @ g @ slack.T) == 0)
    cost = (nonedge_matrix(a)*g[:n,:n]).sum() + 3*np.trace(g[n:-1,n:-1])
    assert (cost, g[-1,-1]) == (2958904848, 1000594451)
    assert cost - 3*g[-1,-1] == -42878505
    print("dan27_rev clipped DNN cost", F(cost, g[-1,-1]), "< 3")


def prime_dnn():
    core = CUBE
    marks = list(range(0, 64, 4))
    ident = np.eye(64, dtype=int)
    a = np.block([[core, (1-core-ident)[marks].T],
                  [ident[marks], core[np.ix_(marks, marks)]]])
    structural(a, prime=True)

    # The three levels have neighboring/opposite coefficients (6,0), (21,0), (17,13).
    y = 156 * ident
    for m, adj, opp in [(1,6,0), (4,21,0), (16,17,13)]:
        block = adj * (C4 + C4.T) + opp * (C4 @ C4)
        y += np.kron(np.eye(16//m, dtype=int), np.kron(block, np.ones((m,m), dtype=int)))

    # Integral orthogonal eigenbasis, avoiding numerical PSD tolerances.
    basis = [np.ones(64, dtype=int)]
    for m in [1,4,16]:
        for start in range(0, 64, 4*m):
            for v in [[1,0,-1,0], [0,1,0,-1], [1,-1,1,-1]]:
                z = np.zeros(64, dtype=int)
                z[start:start+4*m] = np.repeat(v, m)
                basis.append(z)
    b = np.array(basis)
    assert b.shape == (64,64)
    for mat in [b @ b.T, b @ y @ b.T]:
        assert np.array_equal(mat, np.diag(np.diag(mat))) and min(np.diag(mat)) >= 0
    assert min(np.diag(b @ b.T)) > 0
    assert np.all(y.sum(axis=1) == 1088) and 1088*5933 > 64*293**2

    # Last coordinate is t. Add one feasible rank-one term for strict positivity.
    g = np.zeros((81, 81), dtype=int)
    g[:64,:64] = y
    g[:64,-1] = g[-1,:64] = 293
    g[-1,-1] = 5933
    z = np.array([1]*80 + [20])
    g = 2*g + np.outer(z,z)
    eye = np.eye(81, dtype=int)
    x, t = eye[:-1], eye[-1]
    lifts = np.vstack([eye, t-x, a.T @ x - t])
    assert (lifts @ g @ lifts.T).min() == 1
    q = g[:-1,:-1]
    cost = int((q * nonedge_matrix(a)).sum())
    cross = int(g[:-1,-1].sum())
    assert (cost, int(q.sum()), cross, g[-1,-1]) == (28720, 145664, 39104, 12266)
    assert np.all((q @ a) >= g[:-1,-1,None])
    assert 3*cost + q.sum() - 6*cross == -2800
    assert cost - 3*g[-1,-1] == -8078
    print("Prime 80, 3 times ONE-VEC pairing -2800, homogeneous FDN pairing -8078")


if __name__ == "__main__":
    controls()
    dan27_stationary()
    dan27_dnn()
    base_obstruction()
    for index in [3, 4, 5, 6, 7, 8, 9, 10, 40]:
        near_three(index)
    prime_dnn()
