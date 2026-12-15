"""Integer checks for ThreeSteps.md. Run on Colab without -O."""
from itertools import product
import numpy as np

from check_common_child import separated
from check_cyclic_width import circle, read_rule
from check_neighborhood_weights import matrix
from check_prime_transfers import is_prime
from check_restore_prices import safe, saturated


# Within each pair, 0 is penultimate (E) and 1 is last (L).
MATCH = [(), ((0, 0),), ((1, 0),), ((0, 1),), ((1, 1),),
         ((0, 0), (1, 1)), ((0, 1), (1, 0))]
# Denominator and the three numerators on E. Include all rotations.
MENU = [(1, (0, 0, 0)), (9, (5, 3, 0)), (25, (9, 1, 3)),
        (23, (15, 11, 5)), (3, (0, 0, 1)), (9, (0, 1, 3))]


def valid(code, t, v):
    for i, m in enumerate(code):
        j = (i+1) % 3
        for x, y in MATCH[m]:
            price = v[i] if x == 0 else t-v[i]
            if y == 0 and 3*price+v[j] > 3*t:
                return False
            if y == 1 and 3*price+2*v[j] > 2*t:
                return False
    return True


def pairs():
    count = 0
    for code in product(range(7), repeat=3):
        a = np.zeros((6, 6), dtype=int)
        for i, j in enumerate(code):
            a[2*i, 2*i+1] = 1
            for x, y in MATCH[j]:
                a[2*i+x, (2*i+2+y) % 6] = 1
        if np.trace(a @ a @ a):
            continue
        count += 1
        choices = [(t, e) for t, v in MENU for k in range(3)
                   if valid(code, t, e := v[k:]+v[:k])]
        assert choices
        for t, v in choices:
            p = np.array([x for e in v for x in (e, t-e)])
            assert min(p) >= 0 and sum(p) == 3*t and max(p+3*(p @ a)) <= 3*t
    print("3-free matching patterns", count, "of", 7**3)


def price(k, offsets):
    if 0 not in offsets:
        return 1, [0, 0, 0]
    if offsets.count(0) == 1:
        j = offsets.index(0)
        t, v = 25, [9, 1, 3]
    else:
        j = (offsets.index(1)+1) % 3
        t, v = (23, [15, 11, 5]) if k == 2 else (9, [5, 3, 0])
    return t, [v[(i-j) % 3] for i in range(3)]


def rotations(limit):
    count = 0
    for k in range(2, limit+1):
        for r, s in product(range(k), repeat=2):
            offsets = [r, s, (1-r-s) % k]
            t, v = price(k, offsets)
            for i, a in enumerate(offsets):
                j = (i+1) % 3
                pen = v[i]*(a == 0) + (t-v[i])*(a == k-1)
                last = v[i]*(a == 1) + (t-v[i])*(a == 0)
                assert 3*pen+v[j] <= 3*t
                assert 3*last+2*v[j] <= 2*t
            if k <= 18:
                # Every arc up to the farthest target except those
                # forced absent by the two consecutive cycle edges.
                n = 3*k
                f = [((i//k+1) % 3)*k+(i % k+offsets[i//k]) % k for i in range(n)]
                b = np.array([[int(0 < (j-i) % n <= (f[i]-i) % n)
                               for j in range(n)] for i in range(n)])
                for i in range(n):
                    b[f[f[i]], i] = 0
                z = np.zeros(n, dtype=int)
                for i in range(3):
                    z[(i+1)*k-2:(i+1)*k] = [v[i], t-v[i]]
                assert sum(z) == 3*t and max(z+3*(z @ b)) <= 3*t
            count += 1
    print("rotation triples", count)


def insertion():
    # A failure of reusing a particular price after inserting a vertex.
    a = matrix([22, 2076, 40, 176, 2144, 960, 3968, 2817, 1537, 1027, 15, 260])
    saturated(a)
    assert is_prime(a) and separated(a) and separated(a.T) and 11 in safe(a)
    H = np.eye(len(a), dtype=int)+3*a-1
    Q = read_rule()
    candidates = {}
    for s in product((0, 1), repeat=11):
        b, p = circle(s, Q, return_price=True)
        if np.all(a[:11, :11] <= b):
            slack = -np.array(p+[0]) @ H
            assert min(slack[:11]) >= 0
            candidates["".join(map(str, s))] = (sum(slack), sum(p))
    assert candidates == {"10001001111": (-25110, 307476),
                          "10101001111": (-26001, 289656)}
    q = np.array([48, 45, 72, 0, 33, 36, 16, 0, 47, 54, 0, 0])
    gaps = -q @ H
    assert min(gaps[:11]) >= 0 and sum(gaps) > 0
    print("insertion", candidates, "alternative", sum(gaps), sum(q))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    pairs()
    rotations(131)
    insertion()
