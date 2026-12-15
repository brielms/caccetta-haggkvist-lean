"""Exact finite checks for RimSquare.md. Run on Colab with assertions enabled."""
from fractions import Fraction
from functools import lru_cache
from itertools import combinations

from check_rim_overlap import example, members


def subsets(S):
    for i in range(1, len(S)+1):
        yield from map(frozenset, combinations(sorted(S), i))


def packing(weights):
    """Maximum sum of needs on disjoint members."""
    sets = tuple(weights)

    @lru_cache(None)
    def best(candidates):
        if not candidates:
            return 0, ()
        T = sets[candidates[0]]
        lo = candidates[1:]
        a, left = best(lo)
        b, right = best(tuple(i for i in lo if T.isdisjoint(sets[i])))
        return (a, left) if a >= b+weights[T] else (b+weights[T], (T,)+right)

    return best(tuple(range(len(sets))))


def checks(D):
    n = len(D)
    V = set(range(n))
    r = min(map(len, D))
    I = [{u for u in V if i in D[u]} for i in V]
    need = {}
    active = set()
    M = []
    d = 1
    for i, row in enumerate(D):
        P = {}
        for T in subsets(row):
            exits = set.union(*(D[j] for j in T))
            h = max(0, r - len(exits-T))
            d = max(d, min(len(D[j] & T) for j in T))
            if h:
                P[T] = h
                need[T] = h
            gaps = exits - row - I[i] - {i}
            f = r+len(T)-len(row)-len(gaps)
            assert f <= h
            if f > 0:
                active.add(T)
        # Build a minimal cover by removing each unnecessary charge.
        B = set(row)
        for j in sorted(row):
            if all(len((B-{j}) & T) >= h for T, h in P.items()):
                B.remove(j)
        assert len(B) == packing(P)[0]
        M.append(B)

    # These 3-free controls have n>3r. Include their extra n-3r in
    # the local comparison only. The counterexample hypothesis is not used.
    slack = n-3*r
    levy = [r+d+slack-len(a) for a in I]
    assert min(levy) >= 0
    tally = [sum(j in row for row in M) for j in V]
    price = [Fraction(tally[j] + 6*levy[j] + 2*d, r) for j in V]
    for T in active:
        for v in T:
            for j in T:
                assert len(I[v]-I[j]) <= levy[j]+2*len(T)
        assert r*need[T] <= sum(tally[j]+2*levy[j] for j in T)+2*len(T)**2
        if len(T) <= d or 2*sum(levy[j] <= len(T) for j in T) <= len(T):
            assert sum(price[j] for j in T) >= need[T]
    L = d
    while L < n:
        pool = {T: need[T] for T in active if len(T) <= 2*L}
        _, winners = packing(pool)
        coverage = [0]*n
        for S in winners:
            region = {j for T in pool if S & T for j in T if levy[j] <= len(T)}
            for j in region:
                coverage[j] += need[S]
        for T, h in pool.items():
            assert sum(need[S] for S in winners if S & T) >= h
            assert all(coverage[j] >= h for j in T if levy[j] <= len(T))
        for j in V:
            price[j] += Fraction(2*coverage[j], L)
        L *= 2
    assert all(sum(price[j] for j in T) >= need[T] for T in active)
    print(f'n={n}, r={r}, positive sets={len(active)}, sum of parent covers={sum(tally)}')


def coefficients():
    for k in [1, 3, 10, 100, 10000, 10**9]:
        b = 1
        while True:
            d = k*b
            n = ((30+488*b)*d)**2
            if n*k < 2**b:
                break
            b += 1
        assert (30*d + b*2*122*2*d)**2 <= n
        assert d * 2**b >= n
        print(f'k={k}, b={b}, square-root test at n={n}, '
              f'fourth-root test at same b={(240*d*d)**2}')


if __name__ == '__main__':
    for d, k, r in [(2, 1, 8), (2, 1, 9), (2, 1, 10)]:
        rows, _, _ = example(d, k, r)
        checks([set(members(row)) for row in rows])
    # On the triangle control the closed neighborhood comparison must fail.
    r = 6
    D = [{(i+j) % (3*r) for j in range(1, r+1)} for i in range(3*r)]
    T = D[0]
    exits = set.union(*(D[i] for i in T))
    incoming = {i for i in range(3*r) if 0 in D[i]}
    assert r-len(exits-T-incoming) == 1 and r-len(exits-T) == 0
    coefficients()
