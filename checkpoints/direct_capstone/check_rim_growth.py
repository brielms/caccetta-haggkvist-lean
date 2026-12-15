"""Exact checks for RimGrowth.md. Run on Colab with assertions enabled."""
from fractions import Fraction as F
from itertools import combinations
from math import isqrt


def circle(n, r):
    return [{(i + j) % n for j in range(1, r + 1)} for i in range(n)]


def stacked(r, a):
    """A center, a tight circle on 3a+1 vertices, and a bottom circle."""
    m = 3*a + 1
    assert r >= m
    bottom = circle(3*r + 1, r)
    return ([set(range(1, r + 1))] +
            [{x + 1 for x in row} | set(range(m + 1, m + 1 + r - a))
             for row in circle(m, a)] +
            [{x + m + 1 for x in row} for row in bottom])


def cuts(rows):
    n = len(rows)
    V = set(range(n))
    r = min(map(len, rows))
    parents = [{i for i in V if j in rows[i]} for j in V]
    gaps = [V - rows[i] - parents[i] - {i} for i in V]
    assert all(i not in rows[i] and rows[i].isdisjoint(parents[i]) for i in V)
    assert all(rows[j].isdisjoint(parents[i]) for i in V for j in rows[i])
    for i in V:
        for size in range(1, len(rows[i]) + 1):
            for T in combinations(rows[i], size):
                reach = set.union(*(rows[j] for j in T)) & gaps[i]
                f = r + size - len(rows[i]) - len(reach)
                if f > 0:
                    assert f <= min(len(rows[j].intersection(T)) for j in T)
                    yield i, T, f


def check_schedule(rows, x):
    """Check all raw shortfalls and the exact weighted identity independently."""
    n = len(rows)
    r = min(map(len, rows))
    assert all(F(0) <= u <= 1 for u in x)
    bad = list(cuts(rows))
    for _, T, f in bad:
        assert sum(x[j] for j in T) >= f
    E = [(i, j) for i in range(n) for j in range(n)
         if i != j and j not in rows[i] and i not in rows[j]]
    v = [1 - u for u in x]
    d = [len(R) for R in rows]
    b = [u - r for u in d]
    slack = [sum(1 for i, _ in E if i == j) + b[j] - sum(v[l] for l in rows[j])
             for j in range(n)]
    assert min(slack) >= 0
    path = (len(E) + sum(v[i]*v[j] for i, j in E) + 2*sum(b)
            - 2*sum(v[j] for R in rows for j in R))
    expanded = (sum(x)**2 - sum(x[i]*x[j] for i, j in E)/2
                - sum((1+x[i])*(1+3*d[i]-n) - (1+2*x[i])*b[i]
                      + 2*x[i]*slack[i] + x[i]**2 for i in range(n)))
    assert path == 2*expanded and path >= 0
    return bad


def examples():
    for r in range(1, 10):
        a = circle(3*r + 1, r)
        assert not check_schedule(a, [F(0)]*len(a))
    for t in (1, 2, 3):
        m = 3*t + 1
        for r in (m, m+2):
            a = stacked(r, t)
            x = [F(0)] + [F(t, m)]*m + [F(0)]*(3*r+1)
            bad = check_schedule(a, x)
            assert (0, tuple(range(1, m+1)), t) in bad
            assert all(i == 0 for i, _, _ in bad) and sum(x) == t
            print(f'r={r}, a={t}, n={len(a)}, positive cuts={len(bad)}, '
                  f'minimum price={t}, constant price at least {len(a)*F(t,m)}')
            # Vary the outdegrees while keeping the floor fixed.
            a[0].add(r + 1)
            check_schedule(a, x)


def scales():
    for k in (1, 2, 3, 10, 100, 10000):
        b = 16
        while True:
            d = k*b
            n = (240*d*d)**2
            if n*k < 2**b:
                break
            b += 1
        for m in (n, n+1, n + 2*isqrt(n), 10*n):
            s = isqrt(m)
            area = lambda L: k*(60*L+2*d) + F(m*d, L)
            large = sum(area(2*L)*F(d,L) for L in (s*2**j for j in range(b)))
            assert large <= 122*k*d*b + F(m*d*d, s*s)
            cost = 32*d*d + area(s)/(16*d) + large
            assert cost < s
        print(f'k={k}, b={b}, n={n}, earlier test at same b={4000000*k**8*b**4}')


if __name__ == '__main__':
    examples()
    scales()
