"""Exact two-price covers. Run with Python, NumPy and SciPy, with assertions enabled.

Floating-point optimization proposes pairs of vectors. Every branch that closes is
checked over the integers, independently of the optimizer's termination status.
"""

from collections import Counter
from fractions import Fraction
from math import lcm

import numpy as np
from scipy.optimize import linprog

from check_seymour_cap import (
    B, C4, CUBE, ROWS, circulant, is_q_free, masks_to_adj, nonedge_matrix, substitute,
)


def rationalize(z):
    values = [Fraction(float(t)).limit_denominator(10**6) for t in z]
    scale = lcm(*(t.denominator for t in values))
    return scale, np.array([int(t * scale) for t in values], dtype=object)


def forced(a, lo, hi):
    # j is forced slack if a head k has no possible parent outside I_j,
    # and at least one forced parent of j misses k.
    subsets = (1 - a[hi].T) @ a[hi] == 0
    more = a[lo].T @ (1 - a[lo]) > 0
    return np.any(subsets & more, axis=1)


def verify(a, q, lo, hi, scale, y, v):
    """Check DomPrices.Cert for every support between lo and hi."""
    assert scale > 0 and np.all(lo <= hi)
    assert np.all(y[~lo] <= 0) and min(v) >= 0
    assert sum(v) >= q*(q-2)*scale
    assert np.all((nonedge_matrix(a) @ y)[hi] >= (a @ v)[hi])
    for j in np.flatnonzero(a.T @ y > scale):
        # Verify the set inclusions directly, separate from the LP setup.
        assert any(not np.any(hi & (a[:, k] > a[:, j])) and
                   np.any(lo & (a[:, j] > a[:, k])) for k in range(len(a)))


def certify(a, q, lo, hi, signed=False):
    n = len(a)
    x, h = np.split(np.eye(2*n), 2)
    active = ~forced(a, lo, hi)
    ub = np.vstack([(a.T @ x)[active], (a @ h - nonedge_matrix(a) @ x)[hi]])
    rhs = np.r_[np.ones(active.sum()), np.zeros(hi.sum())]
    bounds = [(None if signed else 0, None if i else 0) for i in lo] + [(0, None)]*n
    lp = linprog(np.zeros(2*n), A_ub=ub, b_ub=rhs, A_eq=[h.sum(0)],
                 b_eq=[q*(q-2)], bounds=bounds)
    if not lp.success:
        return False
    scale, vals = rationalize(lp.x)
    y, v = np.split(vals, 2)
    verify(a, q, lo, hi, scale, y, v)
    return True


def cover(a, q=3, core=0):
    """Partition by the support outside the core, then split only unresolved boxes."""
    n = len(a)
    assert is_q_free(a, q)
    counts = Counter()

    def box(lo, hi, depth):
        if not a[hi].sum(axis=0).min():
            counts["empty"] += 1
            return
        if certify(a, q, lo, hi):
            counts["pair"] += 1
            return
        if certify(a, q, lo, hi, signed=True):
            counts["signed"] += 1
            return
        if not depth:
            counts["split"] += 1
        pending = hi & ~lo
        assert pending.any(), (lo, hi)
        # Try each possible first parent of a head which has no forced parent.
        zeros = np.flatnonzero(a[lo].sum(axis=0) == 0)
        if len(zeros):
            j = min(zeros, key=lambda k: a[hi,k].sum())
            left = hi.copy()
            for i in np.flatnonzero(pending & (a[:,j] > 0)):
                forced_in = lo.copy()
                forced_in[i] = True
                box(forced_in, left, depth+1)
                left[i] = False
            assert not a[left,j].any()
            counts["empty"] += 1
        else:
            i = np.flatnonzero(pending)[0]
            forced_in, forced_out = lo.copy(), hi.copy()
            forced_in[i], forced_out[i] = True, False
            box(forced_in, hi, depth+1)
            box(lo, forced_out, depth+1)

    for bits in range(1 << (n-core)):
        lo = np.array([False]*core + [bool(bits >> i & 1) for i in range(n-core)])
        hi = lo.copy()
        hi[:core] = True
        box(lo, hi, 0)
    return counts

def family(k):
    """Reverse the construction of check_sparse_squares.graph, with arbitrary k."""
    n = 3*k + 1
    center = circulant(n, range(1, k+1))
    a = substitute(circulant(7, [1,2]), [center] + [np.zeros((1,1), dtype=int)]*6)
    a[n+5,0] = 0
    a = np.pad(a, ((0,2),(0,2)))
    a[[0,n+3,n+4],-2] = 1
    a[-2,k+1:2*k+1] = 1
    a[-2,[n,n+5]] = 1
    a[:k+1,-1] = 1
    a[n+4,-1] = 1
    a[-1,k+1:2*k+1] = 1
    a[-1,[n,n+1,n+6]] = 1
    return a.T


def exterior(k):
    """Check the hypotheses of DomPrices.Exterior directly, without an LP."""
    a = family(k)
    assert is_q_free(a, 3)
    if k == 6:
        assert np.array_equal(a, masks_to_adj(ROWS).T)
    n = 3*k + 1
    e = nonedge_matrix(a)
    for j, parents in enumerate([[1,2], [2,3], [3,4], [4,5,6]]):
        assert set(np.flatnonzero(a[:,n+j])) == {n+i for i in parents}
    assert a[n+1,0] and a[n+1,n+7] and a[n+6,0] and a[n+6,n+7]
    assert set(np.flatnonzero(a[:,n+5])) == set(range(1,n+1))
    for y, v, overloaded, unpaid in [
        ([2,3], [3,5,5], [1], [0,4]),
        ([0,2,3], [2,4,5], [1], []),
        ([1,3,4], [0,3,6], [2], [2,5]),
        ([1,3,5], [0,3,5], [], []),
        ([1,3,6], [0,3,6], [-n,7], [5]),
        ([0,2,4], [2,4,5], [], range(1-n,0)),
    ]:
        yp = np.bincount(n + np.array(y), minlength=len(a))
        vp = np.bincount(n + np.array(v), minlength=len(a))
        assert set(np.flatnonzero(a.T @ yp > 1) - n) == set(overloaded)
        assert set(np.flatnonzero(a @ vp > e @ yp) - n) == set(unpaid)
    for j in range(1, n):
        yp = np.bincount([j,n+2,n+4], minlength=len(a))
        vp = np.bincount([(j+k) % n,n+1,n+4], minlength=len(a))
        assert np.all(a.T @ yp <= 1) and np.all(a @ vp <= e @ yp)


def products():
    for q in range(3, 8):
        for k in [1,2,3]:
            n = q*k + 1
            a = circulant(n, range(1,k+1))
            all_rows = np.ones(n, dtype=bool)
            verify(a, q, all_rows, all_rows, n, np.full(n,q), np.full(n,q*(q-2)))
    all_rows = np.ones(64, dtype=bool)
    verify(CUBE, 3, all_rows, all_rows, 64, np.full(64,3), np.full(64,3))
    circle = circulant(10, [1,2,3])
    transitive = np.triu(np.ones((6,6), dtype=int), 1)
    mix = substitute(C4, [circle, circle, transitive, transitive])
    # Each block receives three quarters of each price. Concentrate
    # both transitive prices at their sources.
    y = np.array([3]*20 + [30] + [0]*5 + [30] + [0]*5)
    all_rows = np.ones(32, dtype=bool)
    verify(mix, 3, all_rows, all_rows, 40, y, y)
    check_kernel(mix, 20, 21)
    # The limiting circulant blocks have internal ratio 1/3. For the
    # transitive blocks, only the source gives an inclusion-minimal head.
    a = C4.astype(object) + np.diag([Fraction(1,3)]*2 + [0]*2)
    e = nonedge_matrix(C4).astype(object) + np.diag([Fraction(1,3)]*2 + [0]*2)
    p = np.array([Fraction(3,4)]*4)
    assert np.all(a.T @ p <= 1) and np.all(e @ p >= a @ p)
    print("Intervals, C4 cube and finite and limiting mixed products pass")


def check_kernel(a, i, j):
    """A nonpositive direction on all inclusion-minimal columns."""
    s = np.ones(len(a), dtype=bool)
    keep = ~forced(a, s, s)
    z = np.eye(len(a), dtype=int)[i] - np.eye(len(a), dtype=int)[j]
    assert np.all((a.T @ z)[keep] == 0)
    assert z @ nonedge_matrix(a) @ z <= 0


def four_free():
    # Uniform KKT prices on the tight 4-free intervals with in-load one.
    for k in range(1, 12):
        n = 4*k + 1
        a = circulant(n, range(1, k+1))
        assert is_q_free(a, 4)
        x = np.array([Fraction(1,k)]*n)
        h = 2*x
        e = nonedge_matrix(a)
        assert np.all(a.T @ x == 1) and np.all(e @ x == a @ h)
        m, g, b = sum(x), x @ e @ x, h @ a @ h
        assert sum(h) == g
        assert 6*m <= m*m + 2*g
        assert 4*g + 4*b <= 3*g*g
        assert np.all(x + a.T @ x <= 1 + (e @ x)/3 + e @ h)
        assert m*m <= 2*m + 5*g/3 + 2*b and g > 3
    print("4-free scalar and reverse-price checks pass")


def sample():
    # Each graph contains a spanning cycle. Add every available arc in
    # randomized order and verify the resulting full-support LP exactly.
    from random import Random
    rng = Random(1205)
    for q in [3,4,5,6]:
        for _ in range(100):
            n = rng.randint(q+2, 3*q+10)
            a = circulant(n, [1])
            candidates = [(i,j) for i in range(n) for j in range(n) if i != j and not a[i,j]]
            rng.shuffle(candidates)
            for i,j in candidates:
                row = a[j].copy()
                for step in range(1, q):
                    if row[i]:
                        break
                    if step < q-1:
                        row = row @ a
                else:
                    a[i,j] = 1
            assert is_q_free(a,q)
            s = np.ones(n, dtype=bool)
            assert certify(a,q,s,s) or certify(a,q,s,s,signed=True)
        print("q =", q, "100 full-support certificates verified")


def main():
    if not __debug__:
        raise RuntimeError("Run this checker without -O")
    for name,a in [
        ("dan27_rev", masks_to_adj(ROWS).T),
        ("dan27", masks_to_adj(ROWS)),
        ("dan10", masks_to_adj([254,508,8,16,32,68,140,284,572,125])),
        ("mixed13", masks_to_adj([7056,8,7088,1125,2818,7057,4916,2,2690,2178,4436,130,18])),
        ("pointwise obstruction", B),
    ]:
        counts = cover(a, core=19 if len(a)==27 else len(a))
        if name == "dan10":
            check_kernel(a, 1, 7)
        if name == "mixed13":
            check_kernel(a, 0, 2)
        print(name, "all supports covered", dict(counts))
    for k in [1,2,3,4,5,6,10,23]:
        exterior(k)
    print("Exterior integer lists pass")
    products()
    four_free()
    sample()


if __name__ == "__main__":
    main()
