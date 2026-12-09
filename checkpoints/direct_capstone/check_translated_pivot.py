"""Exact translated-potential and substitution controls for the one-pivot proof."""
from fractions import Fraction
from itertools import product
from random import Random

import numpy as np

from check_neighborhood_weights import defect, layers, matrix, min_defect, psi, substitute


def pivot_graph(word):
    n = len(word)
    a = np.triu(np.ones((n+1,n+1), dtype=int), 1)
    a[:n,n] = word
    a[n,:n] = 1-np.array(word)
    return a


def abs_integral(left, right, intercept):
    def primitive(s):
        h = intercept - 2*s
        return -Fraction(h * abs(h), 4)
    return primitive(right) - primitive(left)


def pivot_formula(word, w, t):
    b, a = sum(w[:-1]), w[-1]
    plus = sum(x for x,g in zip(w,word) if g)
    leading = trailing = minus = inv = position = area = 0
    for g, x in zip(word, w):
        if g:
            inv += minus * x
            if not minus:
                leading += x
            trailing = 0
        else:
            minus += x
            trailing += x
        area += abs_integral(position, position+x, b+t+(a if g else -a))
        position += x
    return (area + psi(a,t+b-2*plus) - psi(a+b,t) - Fraction(b*b,2)
            + inv - a*(leading+trailing))


def check_pivots():
    rng = Random(9832)
    total = 0
    for n in range(1,9):
        for word in product((0,1), repeat=n):
            a = pivot_graph(word)
            w = [rng.randrange(1,10) for _ in a]
            t = Fraction(rng.randrange(-2*sum(w),2*sum(w)+1), 2)
            assert pivot_formula(word,w,t) == defect(a,w,t)
            assert min_defect(a,w) >= 0
            total += 1
    nposet = matrix([18,28,1,21,4])
    assert np.array_equal(nposet[np.ix_([1,3,4,2,0],[1,3,4,2,0])], pivot_graph([0,1,0,1]))
    print(f"{total} pivot words checked at all offsets for the sampled integer weights.")


def check_deletions():
    rng = Random(710)
    tested = 0
    for _ in range(500):
        n = rng.randrange(3,11)
        a = pivot_graph([rng.randrange(2) for _ in range(n)])
        edges = list(zip(*np.nonzero(a)))
        rng.shuffle(edges)
        d = a.copy()
        for i,j in edges:
            d[i,j] = 0
            if np.any(layers(d,3) < layers(a,3)+a-d):
                d[i,j] = 1
        if np.any(a != d):
            w = [rng.randrange(1,8) for _ in a]
            for t in (-sum(w), -3, 0, 2, sum(w)):
                assert defect(d,w,t) >= defect(a,w,t)
            tested += 1
    print(f"{tested} proper oriented subgraphs checked against their tournament completions.")


def check_substitution():
    # A nonzero quotient transfer enters a nontrivial fiber.
    q = 3
    h = matrix([6,20,8,16,32,197,138,3])
    U = np.array([0,0,0,0,0,1,1,0])
    V = np.array([0,0,1,0,0,0,0,1])
    # Mix its pure-transfer certificate with a root certificate, using exact LP output.
    from check_prime_transfers import integral
    from scipy.optimize import linprog
    def score(a):
        return layers(a,q) + a.T - (q-1)*a
    p0 = linprog(np.zeros(len(h)), A_ub=-score(h).T, b_ub=np.zeros(len(h)),
                 A_eq=[np.ones(len(h))], b_eq=[1])
    P = integral(p0.x)
    base_slack = score(h).T @ P + q*h.T @ (U-V) - V
    assert min(base_slack) >= 0
    fibers = [matrix([2,4,8,1]) for _ in h]
    parent = substitute(h, fibers)
    p = np.repeat(P,4)  # All parent quantities are scaled by four.
    alpha = np.zeros(len(p), dtype=int)
    alpha[::4] = 4*U
    beta = np.repeat(V,4)
    slack = score(parent).T @ p + q*parent.T @ (alpha-beta) - beta
    expected = 4*np.repeat(base_slack,4)
    expected[1::4] += 4*q*U
    assert np.array_equal(slack, expected)


def profile_graph(word, core):
    n = len(word)
    a = np.zeros((n+len(core),n+len(core)), dtype=int)
    a[:n,:n] = np.triu(np.ones((n,n),dtype=int),1)
    a[n:,n:] = core
    g = np.array(word)
    a[:n,n:], a[n:,:n] = g > 0, (g < 0).T
    return a


def compress_profiles(word, line_weights, pivot_weights, t):
    # The tests use even input masses/offset, giving integral cell endpoints.
    ends = list(map(int, np.cumsum(line_weights)))
    starts = [0] + ends[:-1]
    b = ends[-1]
    profiles = set(word)
    center = {g: b+t+sum(x*y for x,y in zip(g,pivot_weights)) for g in profiles}
    cuts = {0,b} | {c//2 for c in center.values() if 0 < c < 2*b}
    for k in range(len(pivot_weights)):
        cuts.add(next((s for s,g in zip(starts,word) if g[k]<0),b))
        cuts.add(max((s for s,g in zip(ends,word) if g[k]>0),default=0))
    compact, weights = [], []
    ordered = sorted(cuts)
    for lo,hi in zip(ordered,ordered[1:]):
        mass = {}
        for s,e,g in zip(starts,ends,word):
            x = min(e,hi)-max(s,lo)
            if x>0:
                mass[g] = mass.get(g,0)+x
        types = list(mass)
        # Append the last block. Terms depending on order are pair costs.
        slope = {g: -2 if center[g]>=2*hi else 2 for g in types}
        best = {0:(0,())}
        for mask in range(1,1<<len(types)):
            candidates = []
            for j,g in enumerate(types):
                if not mask & (1<<j):
                    continue
                rest = mask ^ (1<<j)
                cost, order = best[rest]
                for h in order:
                    inv = any(x<0<y for x,y in zip(h,g))
                    cost += mass[h]*mass[g]*(slope[g]+int(inv))
                candidates.append((cost,order+(g,)))
            best[mask] = min(candidates)
        order = best[(1<<len(types))-1][1]
        compact.extend(order)
        weights.extend(mass[g] for g in order)
    return compact, weights


def check_compression():
    rng = Random(11472)
    for ternary in (False, True):
        core = matrix([2,0])
        alphabet = (-1,0,1) if ternary else (-1,1)
        types = list(product(alphabet,repeat=2))
        largest = 0
        for _ in range(60):
            word = [rng.choice(types) for _ in range(76)]
            w = [2*rng.randrange(1,7) for _ in word]
            pivot = [2*rng.randrange(1,35) for _ in core]
            t = 2*rng.randrange(-sum(w)//2,sum(w)//2+1)
            out, weights = compress_profiles(word,w,pivot,t)
            old = defect(profile_graph(word,core),w+pivot,t)
            new = defect(profile_graph(out,core),weights+pivot,t)
            assert new <= old
            assert len(out) <= len(types)*(len(types)+5)
            largest = max(largest,len(out)+2)
        print("two-pivot compression", alphabet, "largest output in control set", largest)


if __name__ == "__main__":
    check_pivots()
    check_deletions()
    check_substitution()
    check_compression()
