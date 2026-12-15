"""Automatic path discounts for GraphDiscounts.md. Run on Colab, without -O."""
import argparse
import json
from collections import Counter
from fractions import Fraction as F
from math import lcm
from random import Random

import networkx as nx
import numpy as np

from check_neighborhood_weights import circulant, matrix, substitute
from check_pivot_routing import flat_weights, square_candidates
from check_transport_reversal import CASES


def data(a):
    n = len(a)
    assert n and a.shape == (n,n) and np.all((a == 0) | (a == 1))
    assert not np.diagonal(a).any() and not (a * a.T).any()
    gaps = 1 - a - a.T - np.eye(n, dtype=int)
    reach = a @ a > 0
    return gaps, gaps * reach * reach.T


def levels(a, u, v):
    """Exact coverage prices, peeling the cheapest density first.

    At a trial price t the minimum cut computes the minimum of
    u(B(T)) - t*v(T), plus a constant t*v(row). Capacities are
    integers after clearing the denominators.
    """
    n = len(v)
    gaps, _ = data(a)
    h, spare = {}, {}
    for i in range(n):
        live = set(map(int, np.flatnonzero(a[i])))
        free = set(map(int, np.flatnonzero(gaps[i])))
        targets = {j: set(map(int, np.flatnonzero(a[j]))) & free for j in live}
        last = F(0)
        while live:
            group = live.copy()
            while True:
                covered = set().union(*(targets[j] for j in group)) & free
                rate = sum((F(u[k]) for k in covered), F(0)) / sum(v[j] for j in group)
                if rate <= 0:
                    raise ValueError("A first arc has no continuation to a gap")
                scale = lcm(*(z.denominator for z in
                              [rate*v[j] for j in live] + [F(u[k]) for k in free]))
                demand = {j: int(rate*v[j]*scale) for j in live}
                total = sum(demand.values())
                g = nx.DiGraph()
                g.add_nodes_from([-2,-1])
                for j in live:
                    g.add_edge(-2, j, capacity=demand[j])
                    for k in targets[j] & free:
                        g.add_edge(j, n+k, capacity=total+1)
                        g.add_edge(n+k, -1, capacity=int(u[k]*scale))
                value, (source, _) = nx.minimum_cut(g,-2,-1)
                if value == total:
                    break
                assert value < total
                group = source & live
                assert group
            assert last <= rate
            last = rate
            for j in group:
                h[i,j] = rate
            live -= group
            free -= covered
        mass = F(0)
        for k in map(int, np.flatnonzero(gaps[i])):
            p = max((1/h[i,j] for j in targets if k in targets[j]), default=F(0))
            spare[i,k] = 1-p
            mass += p*u[k]
        assert mass == sum(v[j] for j in targets)
    return h, spare


def automatic(a, w, u=None):
    u = w if u is None else u
    assert len(u) == len(w) == len(a) and min(u+w) > 0
    h, _ = levels(a, u, w)
    c = [F(1)]*len(w)
    for (i,j), p in h.items():
        c[j] = min(c[j], p)
    v = [p*t for p,t in zip(c,w)]
    bill, raw, s = account(a, w, u, v)
    return bill, raw, [1-z for z in c], s


def account(a, w, u, v):
    x = [z-t for z,t in zip(w,v)]
    _, s = levels(a, u, v)
    assert all(0 <= z <= 1 for z in s.values())
    _, diag = data(a)
    credit = sum((u[i]*u[j]*s[i,j]*s[j,i] for i,j in s), F(0))
    raw = 2*sum(u[int(i)]*x[int(j)] for i,j in zip(*np.nonzero(a)))
    raw += sum(x[i]*x[j] - 2*w[i]*x[j] - (0 if diag[i,j] else v[i]*v[j]) for i,j in s)
    return raw-credit, raw, s


NINE = [78, 148, 136, 208, 288, 69, 130, 272, 33]
SIXTEEN = [2062, 7184, 20498, 41476, 20672, 4099, 905, 41, 163, 59648,
           8392, 58368, 3648, 33076, 1440, 16692]


BANKS = (130816, 433921, 290689, 233221, 240449, 30477, 355105, 317201, 261632,
         523264, 116817920, 116477952, 116556800, 116721664, 83006464, 116793344,
         116413440, 133439488, 133695488, 511, 34078974, 72876154, 43516028,
         35127518, 67633279, 17301758, 5243134)


def obstruction(a):
    """A regular oriented row with no good second arc forces a triangle."""
    gaps, _ = data(a)
    for i, j in zip(*np.nonzero(a)):
        if not np.any(gaps[i]*a[j]):
            return int(i), int(j)
    return None


def boundaries():
    for r in range(1, 10):
        a = circulant(3*r+1, r)
        bill, _, discounts, _ = automatic(a, [1]*len(a))
        assert bill == 0 and max(discounts) == 0
        if r >= 2:
            a = circulant(3*r, r)
            n = len(a)
            assert np.trace(a @ a @ a) > 0 and obstruction(a) is None
            bill, _, discounts, _ = automatic(a, [1]*n)
            assert discounts == [F(1, r)]*n
            assert bill == F(n*(3*r-1), r*r) < 2*n
    a = matrix(BANKS)
    assert np.all(a.sum(axis=1) == 9)
    i, j = obstruction(a)
    k = next(k for k in range(len(a)) if a[j,k] and a[k,i])
    print('regular controls passed, bank triangle', i, j, k)


def check_template(base, cells):
    """Check both price rounds after substitution and the additive bill."""
    a = substitute(base, cells)
    assert not np.trace(a @ a @ a)
    w, _ = flat_weights(a, 3)
    assert min(w) > 0
    bill, _, x, _ = automatic(a, w)
    v = [wi*(1-d) for wi,d in zip(w,x)]
    blocks = []
    start = 0
    for b in cells:
        blocks.append(slice(start, start+len(b)))
        start += len(b)
    W = [sum(w[t]) for t in blocks]
    V = [sum(v[t]) for t in blocks]
    _, _, top, _ = automatic(base, W)
    outside = account(base, W, W, V)[0]
    total = outside
    for i, (part, t) in enumerate(zip(cells, blocks)):
        _, _, inner, _ = automatic(part, w[t])
        assert x[t] == [max(d,top[i]) for d in inner]
        total += account(part, w[t], w[t], v[t])[0]
    assert total == bill
    return W, V, outside


def templates():
    unit = np.zeros((1,1),int)
    for r in range(1, 5):
        n = 3*r+1
        a = circulant(n,r)
        cells = [unit]*n
        cells[0] = matrix(NINE)
        cells[r] = matrix(CASES[0][0])
        W, V, outside = check_template(a, cells)
        z = [W[(j+r) % n] - V[j] for j in range(n)]
        assert min(z) >= 0
        gaps, _ = data(a)
        lower = 2*sum(W[i]*W[j]*(int(a[i,j])-int(gaps[i,j]))
                      for i in range(n) for j in range(n))
        _, raw, _ = account(a, W, W, V)
        assert raw-lower == sum(z[int(i)]*z[int(j)] for i,j in zip(*np.nonzero(gaps)))
        assert lower <= outside <= raw
        if r == 1:
            assert lower == outside
    base = matrix(NINE)
    cells = [unit]*len(base)
    cells[3] = matrix(CASES[0][0])
    check_template(base, cells)
    print('template identities passed')


def nested():
    square, single = circulant(4, 1), np.zeros((1, 1), int)
    n, rescued = 0, 0
    for rows in [c[0] for c in CASES] + [NINE, SIXTEEN]:
        a = matrix(rows)
        for depth in range(4):
            assert not np.trace(a @ a @ a)
            w, c = flat_weights(a, 3)
            mass = sum(w)
            bill, raw, discounts, _ = automatic(a, w)
            assert c < mass and bill < 0 and max(discounts) < F(1, 3)
            if depth:
                scale = F(w[0], previous[0])
                assert [scale*z for z in previous] == w[:-3]
                assert 4*(mass-c) == scale*delta
                assert bill == scale**2 * (old - F(3, 20)*delta**2)
            if raw > 0:
                print('reserve needed', len(rows), depth, raw/mass**2, bill/mass**2)
                rescued += 1
            previous, delta, old = w, mass-c, bill
            n += 1
            a = substitute(square, [a, single, single, single])
    print('nested controls', n, 'positive before reserves', rescued)


def replay(number):
    for seed in (79467, 95529, 16721):
        count = Counter()
        for a, w, c in square_candidates(number, count, 3, seed):
            assert not np.trace(a @ a @ a)
            bill, raw, discounts, _ = automatic(a, w)
            count['bill <= 0'] += int(bill <= 0)
            count['raw > 0'] += int(raw > 0)
            count['nonconstant'] += int(len(set(discounts)) > 1)
            count['zero discounts'] += int(max(discounts) == 0)
            count['above third'] += int(max(discounts) > F(1, 3))
            count['strict shifted failure'] += int(sum(w) < c)
            if bill > 0:
                masks = [sum(1 << int(k) for k in np.flatnonzero(row)) for row in a]
                print('positive bill', masks, bill/sum(w)**2)
        print(seed, dict(count))


def extensions():
    """Stress the reserve term at one, two or three substituted vertices."""
    rng = Random(1045)
    cases = [c[0] for c in CASES]+[NINE, SIXTEEN]
    unit = np.zeros((1,1), int)
    stats = Counter()
    for k in range(280):
        r = 1+k%10 if k < 90 else rng.randrange(1,8)
        base = circulant(3*r+1, r)
        cells = [unit]*len(base)
        size = 1 if k < 90 else rng.randrange(1,4)
        for i in rng.sample(range(len(base)), size):
            cells[i] = matrix(cases[k//10 if k < 90 else rng.randrange(len(cases))])
        a = substitute(base, cells)
        w, _ = flat_weights(a, 3)
        assert min(w) > 0 and not np.trace(a @ a @ a)
        bill, raw, _, _ = automatic(a, w)
        stats['tested'] += 1
        stats['raw > 0'] += int(raw > 0)
        stats['bill > 0'] += int(bill > 0)
    print('extensions', dict(stats))


def inspect(rows, mode):
    if not isinstance(rows, list) or not rows or not all(
            type(v) is int and 0 <= v < (1 << len(rows)) for v in rows):
        raise ValueError("Expected a nonempty JSON array of n bitmasks in [0,2^n)")
    a = matrix(rows)
    if mode == "unit":
        u = w = [1]*len(a)
    else:
        w, _ = flat_weights(a, 3)
        u = w
        if mode == "reverse":
            back, _ = flat_weights(a.T, 3)
            u, w = [sum(w)*v for v in back], [sum(back)*v for v in w]
    if min(u+w) <= 0:
        raise ValueError("The requested equalizers are not strictly positive")
    off = obstruction(a)
    if off is not None:
        i, j = off
        print('no continuation to a gap on arc', i, j)
        if np.all(a.sum(axis=1) == a.sum(axis=1)[0]):
            k = next(k for k in range(len(a)) if a[j,k] and a[k,i])
            print('directed triangle', i, j, k)
        return
    bill, raw, discounts, spare = automatic(a, w, u)
    print('relative discounts', list(map(str, discounts)))
    print('gap reserves', {k: str(v) for k,v in spare.items() if v})
    print('normalized before reserves', raw / F(sum(w)**2))
    print('normalized after reserves', bill / F(sum(w)**2))
    if mode == "unit":
        n = len(a)
        r = int(min(a.sum(axis=1)))
        threshold = 2*n*(1+3*r-n)
        print('bill', bill, 'strict threshold', threshold, 'passes', bill < threshold)


def main():
    if not __debug__:
        raise RuntimeError("Run without -O")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--rows', type=json.loads, help='JSON list of outgoing bitmasks')
    parser.add_argument('--mode', choices=['forward', 'reverse', 'unit'], default='forward')
    parser.add_argument('--draws', type=int, default=0, help='attempts per seed')
    parser.add_argument('--extensions', action='store_true', help='280 circulant substitutions')
    args = parser.parse_args()
    if args.rows is None:
        boundaries()
        templates()
        nested()
    else:
        inspect(args.rows, args.mode)
    if args.draws:
        replay(args.draws)
    if args.extensions:
        extensions()


if __name__ == '__main__':
    main()
