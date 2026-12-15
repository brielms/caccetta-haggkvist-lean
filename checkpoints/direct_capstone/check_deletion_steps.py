"""Exact controls for deletion on a square substitution and a tournament."""

from fractions import Fraction as F
from itertools import combinations


def square():
    rows = []
    for i in range(4):
        for j in range(4):
            rows.append((15 << (4 * ((i+1) % 4))) | (1 << (4*i + (j+1) % 4)))
    return rows


def induce(rows, keep):
    return [sum(1 << j for j, v in enumerate(keep) if rows[i] >> v & 1) for i in keep]


def change(rows, deleted, t):
    a, z = 1+t, 1+3*t
    n = len(rows)
    b = [z**(-r.bit_count()) for r in rows]
    s = sum(1 << j for j in deleted)
    keep = [i for i in range(n) if not (s >> i & 1)]
    cost = sum(b[i] * z**((rows[i] & s).bit_count()) for i in keep)
    before = a**n * sum(b)
    after = a**len(keep) * sum(z**(-r.bit_count()) for r in induce(rows, keep))
    assert after == cost * a**len(keep)
    if len(deleted) == 1:
        j = deleted[0]
        incoming = sum(b[i] for i, r in enumerate(rows) if r >> j & 1)
        assert cost == sum(b) - b[j] + 3*t*incoming
    return before, after


def check_square():
    rows = square()
    n = len(rows)
    assert all(r.bit_count() == 5 for r in rows)
    best = {}
    for k in range(1, n):
        def loss(T):
            m = sum(1 << j for j in T)
            return max((r & m).bit_count() - k//3
                       for i, r in enumerate(rows) if not (m >> i & 1))
        best[k] = min(map(loss, combinations(range(n), k)))
    print("Best maximum excess over floor(k/3)", best)
    assert next(k for k in best if best[k] <= 0) == 12
    for k in range(3, n, 3):
        change(rows, range(k), F(1, 8))
    for t in (F(1, 8), F(1, 16), F(1, 32)):
        d = rows
        order = []
        left = list(range(n))
        while len(d) > 1:
            old, new, j = min((*change(d, [j], t), j) for j in range(len(d)))
            assert new <= old
            order.append(left.pop(j))
            d = induce(d, [i for i in range(len(d)) if i != j])
        print("Nonincreasing steps", t, order)


def check_triangle_control():
    # The cyclic tournament contains 0 -> 40 -> 80 -> 0.
    n = 81
    rows = [sum(1 << ((i+k) % n) for k in range(1, 41)) for i in range(n)]
    a = F(4, 3)
    before, after = change(rows, [0], F(1, 3))
    assert before == n * a**n / 2**40 < 1 < after
    # On any induced m-vertex tournament the mean outdegree is (m-1)/2.
    # Squared AM-GM lower bound for the energy at z = 2.
    assert all(m*m * a**(2*m) > 2**(m-1) for m in range(1, n))
    print("Tournament energy below 1, every proper nonempty subset above 1")


def check_width():
    # Replace 0 -> 2 by 0 -> 3 in C_8(1,2).
    heads = [(1,3), (2,3), (3,4), (4,5), (5,6), (6,7), (7,0), (0,1)]
    assert all(i not in js and len(set(js)) == 2 for i, js in enumerate(heads))
    assert all(i not in heads[j] for i, js in enumerate(heads) for j in js)
    assert all(i not in heads[h] for i, js in enumerate(heads)
               for j in js for h in heads[j])
    k, t = 256, F(1,64)
    n, a, z = 8*k, 1+t, 1+3*t
    # For the first 29 deletions the band bound is equivalent to width <= 1.
    limit = 3*t+2
    assert t*n*(z-1) <= limit < t*(n-29)*(z**2-1)
    assert [i for i, js in enumerate(heads) if 3 in js] == [0,1,2]
    assert 3*t*(3*k-29) > (t*n+1)*z
    # All losses must be L or L+1. The equations from rows 0,2,3,4,5,6,7
    # determine c1,c4,c5,c6,c7,c0 and then c7+c0 = loss6.
    from itertools import product
    best = 0
    for e in product((0,1), repeat=8):
        c0 = e[7]-e[0]
        c5 = e[3]-e[2]
        c7 = e[5]-e[4]+c5
        L = c0+c7-e[6]
        c = [c0,L+e[0],L+e[1],0,L+e[2],c5,L+e[4]-c5,c7]
        assert all(c[j]+c[h] == L+e[i] for i,(j,h) in enumerate(heads))
        if min(c) >= 0:
            best = max(best, sum(c))
    print("Maximum deletions with width <= 1 and class 3 intact", best)
    assert best == 16
    assert z**2 < a**8
    assert a < 8*a**8 / z**2
    print("Deleting one complete transversal preserves regularity and lowers energy.")


def check_switched():
    import sympy as sp
    for r in range(2, 22, 2):
        n = 3*r+2
        edges = [[(i+j) % n for j in range(1, r+1)] for i in range(n)]
        edges[0][-1] = r+1
        a = sp.Matrix([[int(j in row) for j in range(n)] for row in edges])
        assert a.det() != 0 and sum(a[:,r+1]) == r+1
        assert all((a**k).trace() == 0 for k in range(1, 4))
    print("Switched circulants passed for even r through 20")


if __name__ == "__main__":
    check_square()
    check_triangle_control()
    check_width()
    check_switched()
