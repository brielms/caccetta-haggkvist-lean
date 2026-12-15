"""Check ranked path certificates by integer arithmetic. Run on Colab."""
import argparse
import json
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
from math import lcm
from random import Random

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

from check_graph_discounts import BANKS, NINE, SIXTEEN, data
from check_neighborhood_weights import circulant, matrix, substitute
from check_prime_transfers import is_prime
from check_pivot_routing import complete, flat_weights, planted, reduce_candidate, square_candidates
from check_transport_reversal import CASES


COMPOSITE = [12300, 15365, 15880, 13184, 12295, 13329, 14353, 12560, 12402,
            12768, 12488, 12456, 24576, 49152, 98304, 196608, 135167, 8191]
PRIME12A = [14, 3076, 3592, 896, 7, 1041, 2065, 784, 114, 352, 200, 168]
PRIME12B = [12, 3077, 3592, 896, 7, 1041, 2065, 272, 114, 480, 200, 168]
PRIME22 = [196878, 201732, 258184, 256896, 196675, 198661, 196649, 206608,
           205826, 198704, 197216, 200978, 517312, 214544, 230928, 198544,
           393216, 786432, 1572864, 3145728, 2158591, 131071]
EIGHT = [4, 9, 56, 144, 224, 194, 3, 65]
GREEDY = [138, 4, 712, 16, 834, 522, 129, 296, 546, 65]


def packets(a, order):
    # Distinct priorities, smaller comes first. Only the order within
    # the out-neighborhood of each head is used.
    gap, _ = data(a)
    n = len(a)
    assert len(order) == n
    where = [[] for _ in a]
    groups = [[[] for _ in a] for _ in a]
    for j, rank in enumerate(order):
        assert set(rank) == set(np.flatnonzero(a[j])) and len(rank) == len(set(rank))
        for i in map(int, np.flatnonzero(a[:, j])):
            for k in rank:
                if gap[i, k]:
                    groups[i][k].append(j)
                    break
    for l in range(n):
        for k in map(int, np.flatnonzero(a[:, l])):
            options = [(int(i), groups[i][k]) for i in np.flatnonzero(a[l]) if groups[i][k]]
            where[l].append((k, options))
    return where


def balances(a, choices, w):
    """All best replies with one weight vector, in integer arithmetic."""
    credit = []
    for l, row in enumerate(choices):
        incoming = sum(w[k] for k, _ in row)
        outgoing = sum(w[int(j)] for j in np.flatnonzero(a[l]))
        best = sum(max((sum(w[j] for j in packet) for _, packet in opt), default=0)
                   for _, opt in row)
        credit.append(incoming + best - 2*outgoing)
    return credit


def columns(a, choices, z, y):
    """Verify the compact dual, allowing a common positive scale."""
    n = len(a)
    if min(z) < 0 or sum(z) <= 0 or any(t < 0 for t in y):
        return None
    assert len(z) == len(choices)
    slack = [sum(t*(int(a[j,i%n])-2*int(a[i%n,j])) for i,t in enumerate(z)) for j in range(n)]
    source = iter(y)
    for l, row in enumerate(choices):
        for _, opts in row:
            used = 0
            for _, packet in opts:
                b = next(source)
                used += b
                for j in packet:
                    slack[j] += b
            if used > z[l]:
                return None
    assert next(source, None) is None
    return slack


def exact(values):
    for denom in (10000, 10**6, 10**9):
        q = [Fraction(float(x)).limit_denominator(denom) for x in values]
        scale = lcm(*(x.denominator for x in q))
        yield [int(x*scale) for x in q]


def classify(a, order):
    """Return a verified certificate or a verified separating weight."""
    return joint(a, [order])


def joint(a, orders):
    """Allow the choice of order and pivot to depend on the prices."""
    assert orders
    choices = [row for order in orders for row in packets(a,order)]
    N = len(choices)
    n = len(a)
    m = sum(map(len, choices))

    def tests(w):
        return [b for i in range(0,N,n) for b in balances(a,choices[i:i+n],w)]
    row, col, val = [], [], []

    def put(i, j, x):
        if x:
            row.append(i)
            col.append(j)
            val.append(x)

    # Maximize the minimum of minus the pivot balances over probabilities.
    # Each incoming arc has a separate variable for its best reply.
    block = n
    r = N
    for h, arcs in enumerate(choices):
        l = h % n
        for j in range(n):
            put(h, j, int(a[j,l])-2*int(a[l,j]))
        put(h, n+m, 1)
        for _, opts in arcs:
            put(h, block, 1)
            for _, packet in opts:
                for j in packet:
                    put(r, j, 1)
                put(r, block, -1)
                r += 1
            block += 1
    M = coo_matrix((val, (row,col)), shape=(r,n+m+1)).tocsr()
    opt = linprog(np.r_[np.zeros(n+m), -1.], A_ub=M, b_ub=np.zeros(r),
                  A_eq=[np.r_[np.ones(n),np.zeros(m+1)]], b_eq=[1.],
                  bounds=[(0,None)]*(n+m) + [(None,None)], method="highs")
    if not opt.success:
        raise RuntimeError(opt.message)
    dual = -opt.ineqlin.marginals
    # On a strict certificate give each pivot room for rounding the
    # splits. Every candidate is subsequently checked over the integers.
    for scale in (10**8, 10**12):
        y = [max(0, int(t*scale)) for t in dual[N:]]
        z = [max(0, int(t*scale)+n) for t in dual[:N]]
        slack = columns(a, choices, z, y)
        if slack is not None and min(slack) >= 0:
            return True, (z, y, slack)
        w = [max(0, int(t*scale)) for t in opt.x[:n]]
        b = tests(w)
        if sum(w)>0 and max(b)<0:
            return False, (w,b)
    for v in exact(dual):
        z, y = v[:N], v[N:]
        slack = columns(a, choices, z, y)
        if slack is not None and min(slack) >= 0:
            return True, (z, y, slack)
    for w in exact(opt.x[:n]):
        b = tests(w)
        if min(w) >= 0 and sum(w) > 0 and max(b) < 0:
            return False, (w, b)
    raise ArithmeticError(f"No exact decision certified at {-opt.fun} for {orders}")


def order_by(a, merit):
    return [sorted(map(int,np.flatnonzero(a[j])), key=lambda k: -merit[j,k])
            for j in range(len(a))]


def eight():
    a = matrix(EIGHT)
    gap, _ = data(a)
    assert not np.trace(a@a@a)

    def options(j):
        parents = np.flatnonzero(a[:, j])
        seen = set()
        for p in permutations(map(int,np.flatnonzero(a[j]))):
            key = tuple(next((k for k in p if gap[i,k]), None) for i in parents)
            if key not in seen:
                seen.add(key)
                yield p

    count = Counter()
    for order in product(*(options(j) for j in range(len(a)))):
        ok, _ = classify(a, order)
        assert ok == (order[2][0] != 3)
        count[order[2][0], ok] += 1
    assert sum(count.values()) == 576
    print("eight by first choice at 2", dict(count))


def priorities(a):
    gap, _ = data(a)
    width = a.T @ gap
    paths = (a @ a @ a).T
    degree = a.sum(axis=1)[None,:]
    # First compare densities, then averages. Ties use the smaller label.
    density = np.maximum(1, width*degree)
    both = np.maximum(1, width*(gap @ a.T))
    for den in (density, np.maximum(1,width), np.ones_like(paths), both):
        yield order_by(a, np.array([[Fraction(int(h),int(d)) for h,d in zip(x,y)]
                                   for x,y in zip(paths,den)], dtype=object))


def test_one(a, stats):
    stats["tested"] += 1
    for i, order in enumerate(priorities(a)):
        ok, _ = classify(a, order)
        if ok:
            stats[f"first success {i}"] += 1
            return True
    stats["miss"] += 1
    print("no certificate from four priorities",
          [sum(1 << int(j) for j in np.flatnonzero(row)) for row in a])
    return False


def replay(draws):
    for seed in (79467, 95529, 16721):
        count = Counter()
        for a, w, _ in square_candidates(draws, count, 3, seed):
            assert min(w) > 0 and not np.trace(a @ a @ a)
            test_one(a, count)
        print(seed, dict(count))


def order_comparison():
    """Optimize over *common* priorities using subsets of processed endpoints."""
    a = matrix(GREEDY)
    w, _ = flat_weights(a, 3)
    n = len(w)
    gap, _ = data(a)
    W = sum(w)
    v = np.array(w,dtype=object)
    arc_mass = v @ a @ v
    full = (1 << n)-1
    best = [0]*(full+1)
    bottleneck = [0]*(full+1)
    next_step = {}
    for state in range(full-1, -1, -1):
        seen = [j for j in range(n) if (state >> j)&1]
        # Still unassigned if no endpoint tried so far is available.
        left = (a*(gap[:,seen] @ a[:,seen].T == 0))*v
        sums = (left @ a)*gap
        paying = np.array([sums[np.flatnonzero(row)].max(axis=0) for row in a])
        gains = (paying*a.T).T @ v - v @ sums
        moves = [(gains[k], k, state | (1 << k)) for k in range(n) if k not in seen]
        best[state] = max(gain + best[s] for gain, k, s in moves)
        bottleneck[state] = max(min(gain, bottleneck[s]) for gain, k, s in moves)
        gain, k, s = max(moves, key=lambda move: move[0])
        next_step[state] = (k,s)
    prefix, state = [], 0
    while state < full:
        k, state = next_step[state]
        prefix.append(k)
    order = [[k for k in prefix if row[k]] for row in a]
    b = balances(a, packets(a,order), w)
    greedy = sum(wi*bi for wi,bi in zip(w,b))
    assert greedy < 0 < best[0] and bottleneck[0] < 0
    assert max(b) >= 0
    print("global comparison", W, arc_mass, greedy, best[0], bottleneck[0], max(b))


def wave():
    base = matrix(CASES[3][0])
    k = len(base)
    a = substitute(circulant(4,1), [base]*4)
    for u, v, start in [(0,2*k+5,k), (2*k+8,9,3*k)]:
        a[v,u] = 1
        a[u,start] = 0
        a[start+1:start+k,v] = 0
    assert is_prime(a) and not np.trace(a@a@a)
    assert np.all(a+a.T+np.eye(len(a))+(a@a>0) > 0)
    for b in (a,a.T):
        assert all(classify(b,p)[0] for p in priorities(b))
    print("44-vertex control passed in both orientations")


def stress(size):
    """Completions, substitutions and perturbations, without a flat-price filter."""
    rng = Random(842101)
    cases = [c[0] for c in CASES]+[NINE,SIXTEEN]
    count = Counter()
    for t in range(size):
        n = rng.randrange(7,26)
        if t%3 == 0:
            a = planted(n,3,rng)
        elif t%3 == 1:
            a = complete(circulant(n,1),3,rng)
        else:
            cell = matrix(rng.choice(cases))
            r = rng.randint(1,4)
            a = substitute(circulant(3*r+1,r),[cell]+[np.zeros((1,1),int)]*(3*r))
            for i,j in rng.sample(list(zip(*np.nonzero(a))),rng.randint(0,6)):
                a[i,j] = 0
            a = complete(a,3,rng)
        if t%5:
            a = reduce_candidate(a,rng)
        if len(a) < 4:
            continue
        assert not np.trace(a @ a @ a)
        assert np.all(a+a.T+np.eye(len(a))+(a@a>0) > 0)
        count["tested"] += 1
        if classify(a,next(priorities(a)))[0]:
            count["forward"] += 1
        elif classify(a.T,next(priorities(a.T)))[0]:
            count["reverse"] += 1
        else:
            count["neither"] += 1
            if not test_one(a,Counter()):
                count["miss"] += 1
    print("completions",dict(count))


def substitution():
    """Check additivity for nonuniform weights, including zero coordinates."""
    unit = np.zeros((1,1),int)
    inner = [matrix(EIGHT), circulant(7,2), unit, matrix(NINE)]
    for outer in (circulant(4,1), matrix(EIGHT), matrix(NINE)):
        blocks = inner+[unit]*(len(outer)-4)
        a = substitute(outer,blocks)
        sizes = [len(cell) for cell in blocks]
        start = [sum(sizes[:i]) for i in range(len(blocks))]
        outer_order = next(priorities(outer))
        inner_orders = [next(priorities(cell)) for cell in blocks]
        order = []
        for i, local in enumerate(inner_orders):
            ext = [start[b]+j for b in outer_order[i] for j in range(sizes[b])]
            for seq in local:
                order.append([start[i]+j for j in seq]+ext)
        selected = packets(a,order)
        for w in ([1]*len(a), [(17*j+2)%11 for j in range(len(a))]):
            mass = [sum(w[k:k+b]) for k,b in zip(start,sizes)]
            top = balances(outer, packets(outer,outer_order), mass)
            fine = balances(a,selected,w)
            for i, cell in enumerate(blocks):
                k = start[i]
                local = balances(cell,packets(cell,inner_orders[i]),w[k:k+sizes[i]])
                assert [top[i]+b for b in local] == fine[k:k+sizes[i]]
    print("additivity on three templates passed")


def density_orders(a):
    """All density ties, identifying orders with identical assignments."""
    gap, _ = data(a)
    width = a.T @ gap
    paths = (a @ a @ a).T
    degree = a.sum(1)

    def options(j):
        parents = np.flatnonzero(a[:,j])
        merit = {k: Fraction(int(paths[j,k]),max(1,int(width[j,k]*degree[k])))
                 for k in map(int,np.flatnonzero(a[j]))}
        seen = set()
        for order in permutations(merit):
            if any(merit[x]<merit[y] for x,y in zip(order,order[1:])):
                continue
            key = tuple(next((k for k in order if gap[i,k]),None) for i in parents)
            if key not in seen:
                seen.add(key)
                yield order
    return product(*(options(j) for j in range(len(a))))


def twelve():
    for rows in (PRIME12A, PRIME12B):
        a = matrix(rows)
        assert not np.trace(a @ a @ a)
        assert np.all(a+a.T+np.eye(12)+(a@a>0) > 0)
        assert is_prime(a)
        for b in (a, a.T):
            w, c = flat_weights(b,3)
            assert min(w)>0 and c<sum(w)
            # Every proper nonsingleton set is split by an exterior row.
            masks = [sum(1<<int(k) for k in np.flatnonzero(row)) for row in b]
            for m in range(1, 2**12-1):
                if m & (m-1):
                    assert any(0 < (t & m) < m for j,t in enumerate(masks) if not (m >> j)&1)
            orders = list(density_orders(b))
            good = sum(classify(b,p)[0] for p in orders)
            assert (good,len(orders)) == ((44,64) if rows == PRIME12A else (0,4))
            initial, alternative = list(priorities(b))[:2]
            assert not classify(b,initial)[0] and classify(b,alternative)[0]
            assert max(balances(b, packets(b,initial), w)) == sum(w)-c
            print("density ties", rows[:2], "passes", good, "of", len(orders))
            if rows == PRIME12B:
                # Any two distinct routing patterns jointly suffice.
                for pair in combinations(orders, 2):
                    assert joint(b,pair)[0]
                # Small exact counterprices for each single pattern.
                bad = ([87,75,130,169,169,18,43,87,130,75,18,43] if b is a
                       else [75,87,169,130,130,18,43,75,169,87,18,43])
                prices = []
                for left, right in product((False,True),repeat=2):
                    price = bad.copy()
                    if left:
                        price[5], price[6] = price[6], price[5]
                    if right:
                        price[10], price[11] = price[11], price[10]
                    prices.append(price)
                for p in orders:
                    assert any(balances(b, packets(b,p), w) == [-1]*12 for w in prices)
                print("all six pairs of orders certified")


def menus(a):
    """All inclusion-maximal cover sets, one actual reply vector per set."""
    out = [sum(1<<int(j) for j in np.flatnonzero(r)) for r in a]
    inc = [sum(1<<int(j) for j in np.flatnonzero(r)) for r in a.T]
    for l in range(len(a)):
        rows = {0: ()}
        for k in np.flatnonzero(a[:,l]):
            options = {out[i]&inc[k]: int(i) for i in np.flatnonzero(a[l])}
            if not options:
                continue
            candidates = {s|t: replies+(i,) for s,replies in rows.items()
                          for t,i in options.items()}
            rows = {}
            for s in sorted(candidates,key=int.bit_count,reverse=True):
                if all(s & t != s for t in rows):
                    rows[s] = candidates[s]
        for mask, response in rows.items():
            yield l, mask, response


def rowmatrix(a,acts):
    return np.array([[int(a[j,l])-2*int(a[l,j])+((s>>j)&1) for j in range(len(a))]
                     for l,s,_ in acts])


def partial_example():
    """A seven-action ReturnLaw and an obstruction to using only full covers."""
    a = matrix(PRIME12B)
    acts = list(menus(a))
    m = rowmatrix(a,acts)
    gaps, _ = data(a)
    full = [i for i,(l,s,f) in enumerate(acts) if s.bit_count() == sum(gaps[l])]
    assert {acts[i][0] for i in full} == {0,2,3,4,7,8}
    w = np.array([1,11,21,21,21,1,1,1,21,11,1,1])
    assert max(m[full] @ w) == -8
    law = [(0,(3,3,2,2)), (2,(9,9,11)), (3,(8,9,9,9)),
           (9,(8,5)), (8,(1,6,6)), (6,(11,4,4)), (4,(2,2,2,2))]
    support = [l for l,_ in law]
    assert np.array_equal(a[np.ix_(support,support)],circulant(7,2))
    slack = check_actions(a, law, [1]*len(law))
    assert slack == [0,1,0,0,0,0,0,1,0,0,4,0]
    print("seven-action cover certificate",slack)


def unequal_example():
    """Even the unrestricted nonedge bound cannot use a uniform subset."""
    a = matrix([44,1,24,176,130,208,6,66])
    assert not np.trace(a @ a @ a)
    for b in (a, a.T):
        data(b)
        for mask in range(1, 1<<len(a)):
            z = np.array([(mask>>i)&1 for i in range(len(a))])
            assert max(z+3*b.T@z-sum(z)) >= 1
    acts = [(0, (5,)), (1, (0,0,0)), (2, (4,3)), (4, (7,1,7)), (5, (7,6)), (7, (1,6,6))]
    slack = check_actions(a, acts, [3,3,1,1,2,2])
    assert slack == [0,0,2,0,2,1,0,1]
    print("unequal pivot weights", slack)


def check_actions(a, actions, multipliers):
    assert len(multipliers) == len(actions) and all(t>0 for t in multipliers)
    slack = [0]*len(a)
    for (l, f), t in zip(actions,multipliers):
        incoming = np.flatnonzero(a[:,l])
        assert len(f)==len(incoming) and all(a[l,i] for i in f)
        covered = {j for k,i in zip(incoming,f) for j in range(len(a)) if a[i,j] and a[j,k]}
        slack = [b+t*(int(a[j,l])-2*int(a[l,j])+int(j in covered))
                 for j,b in enumerate(slack)]
    return slack


def controls():
    count = Counter()
    for rows in [c[0] for c in CASES]+[NINE,SIXTEEN,EIGHT,GREEDY,PRIME22,COMPOSITE]:
        a = matrix(rows)
        assert not np.trace(a @ a @ a)
        assert test_one(a, count)
    print("controls", dict(count))
    for rows in [EIGHT, CASES[5][0], PRIME22, COMPOSITE]:
        a = matrix(rows)
        assert is_prime(a) == (rows != COMPOSITE)
        if rows == COMPOSITE:
            assert np.all(a[:12,12:] == a[0,12:]) and np.all(a[12:,:12] == a[12:,:1])
        for b in (a, a.T):
            w, _ = flat_weights(b, 3)
            signs = [classify(b, p)[0] for p in priorities(b)]
            print(len(a), "forward" if b is a else "reverse",
                  "positive", min(w) > 0, "certificates", signs)
    for r in range(1, 10):
        a = circulant(3*r+1,r)
        p = next(priorities(a))
        b = balances(a, packets(a,p), [1]*len(a))
        assert min(b) == max(b) == 0
        if r >= 2:
            a = circulant(3*r,r)
            p = next(priorities(a))
            b = balances(a,packets(a,p),[1]*len(a))
            assert max(b) >= 0 and np.trace(a @ a @ a) > 0
    a = matrix(BANKS)
    b = balances(a,packets(a,next(priorities(a))),[1]*len(a))
    print("bank best balance", max(b), "at", b.index(max(b)))


def main():
    if not __debug__:
        raise RuntimeError("Run without -O")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--draws", type=int, default=0)
    parser.add_argument("--stress", type=int, default=0)
    parser.add_argument("--rows", type=json.loads)
    args = parser.parse_args()
    if args.rows is not None:
        if not isinstance(args.rows,list) or not args.rows or not all(
                type(v) is int and 0 <= v < (1 << len(args.rows)) for v in args.rows):
            raise ValueError("Expected a list of n outgoing bitmasks")
        a = matrix(args.rows)
        for p in priorities(a):
            ok, proof = classify(a,p)
            print("order", p)
            print("certificate (pivot mass, splits, slack)" if ok else
                  "separating weights and pivot balances", proof)
            if ok:
                break
        return
    controls()
    twelve()
    partial_example()
    unequal_example()
    eight()
    wave()
    substitution()
    order_comparison()
    if args.draws:
        replay(args.draws)
    if args.stress:
        stress(args.stress)


if __name__ == "__main__":
    main()
