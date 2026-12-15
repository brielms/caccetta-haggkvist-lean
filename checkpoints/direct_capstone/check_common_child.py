"""Colab checks for prices shared between one-vertex extensions."""
import argparse
from collections import Counter
from fractions import Fraction

import numpy as np
from scipy.optimize import linprog

from check_graph_discounts import NINE, SIXTEEN
from check_neighborhood_weights import circulant, matrix, substitute
from check_pivot_routing import flat_weights, square_candidates
from check_prime_transfers import is_prime
from check_ranked_corners import EIGHT, PRIME12A, PRIME12B, PRIME22, COMPOSITE
from check_restore_prices import aggregate, integral, safe, saturated
from check_transport_reversal import CASES


def separated(a):
    # Close a pair by repeatedly adjoining all rows distinguishing
    # the first vertex from another member.
    n = len(a)
    for i in range(n):
        for j in range(i):
            seen, todo = {i, j}, [j]
            while todo and len(seen) < n:
                new = set(np.flatnonzero(a[:, i] != a[:, todo.pop()])) - seen
                seen.update(new)
                todo.extend(new)
            if len(seen) < n:
                return False
    return True


def masks(a):
    return [sum(1 << int(j) for j in np.flatnonzero(row)) for row in a]


def exits(a):
    return all(np.any(a[j] > a[i]) for i, j in zip(*np.nonzero(a)))


def extensions(b):
    """All saturated extensions with the indicated filters, also for nonsaturated b."""
    n = len(b)
    full = (1 << n) - 1
    out, inc = masks(b), masks(b.T)
    # For K=O_x and I=I_x, saturation forces I=V minus the closed
    # outgoing neighborhood of K, and symmetrically K from I.
    unions = {0}
    for i, row in enumerate(out):
        unions |= {s | row | (1 << i) for s in unions}
    # A missing return in the child has to use the new vertex.
    need = (1 - b - b.T - np.eye(n, dtype=int)) * (b.T @ b.T == 0)
    tails, heads = np.nonzero(need)
    must_k = sum(1 << int(i) for i in set(tails))
    must_i = sum(1 << int(i) for i in set(heads))
    for s in sorted(unions - {0, full}):
        I = full ^ s
        if I & must_i != must_i:
            continue
        K = s
        for i, row in enumerate(inc):
            if (I >> i) & 1:
                K &= ~row
        if not K or K & must_k != must_k:
            continue
        if any(row & K == K for row in out) or any(row & I == I for row in inc):
            continue
        a = np.pad(b, ((0, 1), (0, 1)))
        a[n, :n] = [(K >> j) & 1 for j in range(n)]
        a[:n, n] = [(I >> j) & 1 for j in range(n)]
        saturated(a)
        if separated(a) and separated(a.T):
            assert n in safe(a)
            yield a


def check_common(b, records):
    if not exits(b):
        return
    n = len(b)
    H = np.eye(n, dtype=int) + 3*b - 1
    ext = list(extensions(b))
    if not ext:
        return
    records["children"] += 1
    records["extensions"] += len(ext)
    # The new column has value 3*[i in I_x]-1 on the old rows.
    rows = [H.sum(axis=1) + 3*a[:n, n] - 1 for a in ext]
    M = np.vstack([H.T, rows])
    r = linprog(np.zeros(n), A_ub=M, b_ub=np.zeros(len(M)),
                A_eq=[np.ones(n)], b_eq=[1], method="highs")
    if not r.success:
        records["unverified"] += 1
        print("no common law proposed", masks(b))
        return
    p, scale = integral(r.x)
    if min(p) < 0 or sum(p) != scale or max(M @ p) > 0:
        # Large denominators can exceed the direct recovery bound.
        # Extract an exact basis among the active homogeneous rows.
        import sympy as sp
        support = np.flatnonzero(r.x > 1e-10)
        active = np.flatnonzero(abs(M @ r.x) < 1e-9)
        eq = sp.Matrix([[1]*len(support)] + M[np.ix_(active, support)].tolist())
        basis = list(eq.T.rref()[1])
        assert len(basis) == len(support) and 0 in basis
        vec = eq[basis, :].inv()[:, 0]
        scale = int(sp.ilcm(*(v.q for v in vec))) if len(vec) > 1 else 1
        p = np.zeros(n, dtype=object)
        p[support] = [int(v*scale) for v in vec]
        records["basis"] += 1
    assert min(p) >= 0 and sum(p) == scale and max(M @ p) <= 0
    records["verified"] += 1


def example():
    # Delete 4 from NINE, substitute a directed square at the last
    # vertex, then restore 4 with changed incidence. New label is 11.
    b = np.delete(np.delete(matrix(NINE), 4, axis=0), 4, axis=1)
    b = substitute(b, [np.zeros((1, 1), int)]*7 + [circulant(4, 1)])
    a = np.pad(b, ((0, 1), (0, 1)))
    a[[1, 3, 6, 10], 11] = 1
    a[11, [4, 7, 8]] = 1
    saturated(a)
    assert is_prime(a) and separated(a) and separated(a.T)
    assert exits(a) and exits(a.T) and exits(b)
    assert any(np.array_equal(g, a) for g in extensions(b))
    assert safe(a) == {2, 5, 7, 11}
    H = np.eye(12, dtype=int) + 3*a - 1
    # Upper bound from the price w, lower bound from z. Both use
    # small integers and do not require an LP solver.
    w = np.array([1750, 610, 370, 610, 160, 370, 1810, 313, 529, 457, 481, 160], dtype=object)
    z = np.array([4, 1, 1, 1, 0, 1, 4, 1, 1, 1, 1, 0], dtype=object)
    assert min(w) == w[11] == 160 and list(H @ w) == [10]*11 + [-4454]
    slack = -z @ H
    assert min(z) >= 0 and sum(z) == 16 and not z[11]
    assert min(slack[:11]) >= 0 and sum(slack) == -1
    assert max(slack[:11]*(w[:11]-w[11])) == 0
    # Even signed transfers cannot fix this deletion. Every pure
    # donation has strictly negative credit at the same w.
    credits = [2*w[11] - 3*sum(w[j] for j in np.flatnonzero(a[11]*(1-a[i])))
               for i in np.flatnonzero(a[:, 11])]
    assert credits == [-2686, -2686, -160, -1267]
    assert min(flat_weights(a, 3)[0]) < 0 and min(flat_weights(a.T, 3)[0]) < 0
    totals = {x: aggregate(a, x) for x in sorted(safe(a))}
    assert totals == {2: Fraction(127, 104), 5: Fraction(127, 104),
                      7: Fraction(65, 41), 11: Fraction(-1, 16)}
    print("extension", masks(a), "best total slack", totals)


def replay(draws):
    records = Counter()
    cases = [c[0] for c in CASES] + [NINE, SIXTEEN, EIGHT, PRIME12A, PRIME12B, PRIME22, COMPOSITE]
    for b in [matrix(r) for r in cases] + [circulant(3*r+1, r) for r in range(1, 8)]:
        check_common(b, records)
        check_common(b.T, records)
    for a, w, _ in square_candidates(draws, Counter(), 3, 94352):
        if len(set(w)) > 1:
            check_common(a, records)
            check_common(a.T, records)
    print("saturated children", dict(records))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--draws", type=int)
    args = parser.parse_args()
    example()
    if args.draws is not None:
        replay(args.draws)
