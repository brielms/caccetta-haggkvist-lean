#!/usr/bin/env python3
"""Run python3 -B -W error verify_sylvester.py. Standard library only.
A modular minor proves a rational lower rank bound. Universal proofs
and symbolic upper rank bounds are in report.md.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from random import Random

P = 1_000_003


def check(ok, *context):
    if not ok:
        raise AssertionError(context)


def graph(n, edges):
    rows = [set() for _ in range(n)]
    for i, j in edges:
        check(i != j and i not in rows[j], i, j)
        rows[i].add(j)
    return rows


def arcs(g):
    return [(i, j) for i, r in enumerate(g) for j in sorted(r)]


def rev(g):
    a = [set() for _ in g]
    for i, r in enumerate(g):
        for j in r:
            a[j].add(i)
    return a


def ball(g):
    return [r.union(*(g[j] for j in r)) for r in g]


def free(g, q):
    paths = [sum(1 << j for j in r) for r in g]
    for k in range(1, q+1):
        if any((row >> i) & 1 for i, row in enumerate(paths)):
            return False
        if k < q:
            old, paths = paths, []
            for nei in g:
                acc = 0
                for j in nei:
                    acc |= old[j]
                paths.append(acc)
    return True


def count(g):
    return sum(map(len, g))


def scores(g):
    return [len(u)-len(v) for u, v in zip(g, rev(g))]


def rank(cols, prime=P):
    pivots = {}
    for col in cols:
        v = {i: x % prime for i, x in col.items() if x % prime}
        while v:
            j = min(v)
            if j not in pivots:
                inv = pow(v[j], -1, prime)
                pivots[j] = {i: inv*x % prime for i, x in v.items()}
                break
            f = v[j]
            for i, x in pivots[j].items():
                t = (v.get(i, 0)-f*x) % prime
                if t:
                    v[i] = t
                else:
                    v.pop(i, None)
    return len(pivots)


def values(g, rng):
    return {e: rng.randrange(1, P) for e in arcs(g)}


def columns(g, x, y):
    """Unit diagonals. Group incoming P columns and outgoing Q rows."""
    n = len(g)
    xc, yr = [{i: 1} for i in range(n)], [{i: 1} for i in range(n)]
    for (i, j), v in x.items():
        check(j in g[i])
        xc[j][i] = v
    for (i, j), v in y.items():
        check(j in g[i])
        yr[i][j] = v
    incoming, outgoing = [[] for _ in g], [[] for _ in g]
    for i, j in arcs(g):
        incoming[j].append({n*i+k: v for k, v in yr[j].items()})
        outgoing[i].append({n*k+j: v for k, v in xc[i].items()})
    return incoming+outgoing


def flat(groups):
    return (col for group in groups for col in group)


def nullity(g, x, y):
    return 2*count(g)-rank(flat(columns(g, x, y)))


def first_nullity(g, x, y):
    n, ig = len(g), rev(g)
    def cols():
        for i, j in arcs(g):
            v = {n*i+k: y.get((j, k), 0) for k in g[j]-g[i]}
            v.update({n*k+j: -x.get((k, i), 0) for k in ig[i]-ig[j]})
            yield v
    return count(g)-rank(cols())


def euler_graphs(n):
    """Complete a vertex at a time, forcing its last edge."""
    a, t = [set() for _ in range(n)], [0]*n

    def visit(i, j, m):
        if i == n-1:
            if m:
                check(t[i] == 0)
                yield [r.copy() for r in a]
            return
        for sign in (-1, 0, 1):
            if abs(t[i]+sign) > n-j-1:
                continue
            if sign:
                u, v = (i, j) if sign > 0 else (j, i)
                a[u].add(v)
                t[i] += sign
                t[j] -= sign
            if j == n-1:
                yield from visit(i+1, i+2, m+bool(sign))
            else:
                yield from visit(i, j+1, m+bool(sign))
            if sign:
                t[i] -= sign
                t[j] += sign
                a[u].remove(v)
    yield from visit(0, 1, 0)


def census():
    rng = Random(743509)
    counts = Counter()
    for n in range(3, 7):
        for g in euler_graphs(n):
            x, y = values(g, rng), values(g, rng)
            check(not any(scores(g)))
            check(nullity(g, x, y) == 0, arcs(g))
            check(nullity(g, x, x) >= 1)
            counts[n] += 1
    check(counts == {3: 2, 4: 14, 5: 218, 6: 7838})
    print('Eulerian census, independent full and tied singular', dict(counts))


def rado_check():
    rng = Random(3158)
    pairs = list(combinations(range(4), 2))
    total = 0
    for state in product((-1, 0, 1), repeat=len(pairs)):
        g = graph(4, ((i, j) if s == 1 else (j, i)
                      for (i, j), s in zip(pairs, state) if s))
        groups = columns(g, values(g, rng), values(g, rng))
        k = [min(len(r), len(s)) for r, s in zip(g, rev(g))]*2
        active = [i for i, a in enumerate(k) if a]
        defect = max(sum(k[i] for i in z) -
                     rank(flat(groups[i] for i in z))
                     for d in range(len(active)+1)
                     for z in combinations(active, d))
        best = min(sum(k)-rank(flat(z)) for z in product(
            *(combinations(group, quota) for group, quota in zip(groups, k))))
        check(defect == best == 0)
        total += 1
    check(total == 729)
    print('Rado subsets vs best coordinate selection', total)


def lift(base, q):
    t = scores(base)
    pos = [i for i, z in enumerate(t) for _ in range(z)]
    neg = [i for i, z in enumerate(t) for _ in range(-z)]
    check(len(pos) == len(neg))
    holes = dict(enumerate(zip(pos, neg), 1))
    m, n = len(holes)+1, len(base)
    h = q*m+1

    def edges():
        for a in range(h):
            for i, j in arcs(base):
                yield a*n+i, a*n+j
            for s in range(1, m+1):
                for i, j in product(range(n), repeat=2):
                    if (i, j) != holes.get(s):
                        yield a*n+i, ((a+s) % h)*n+j
    return graph(h*n, edges()), h, m, holes


def test_lifts():
    for n in (3, 4, 5):
        b = graph(n, combinations(range(n), 2))
        g, h, m, holes = lift(b, 4)
        check(free(g, 4) and not any(scores(g)))
        quota = sum(min(len(i), len(j)) for i, j in zip(b, rev(b)))
        check(count(ball(g))-2*count(g) == h*(count(ball(b))-2*quota))
        x = {(a*n+i, ((a+m) % h)*n+i): 1 for a in range(h) for i in range(n)}
        y, used = {}, Counter()
        for s, (i, j) in holes.items():
            b0 = i+1+used[i]
            used[i] += 1
            for a in range(h):
                y[a*n+b0, ((a+s) % h)*n+j] = 1
        defect = h*(count(b)-len(holes))
        check(first_nullity(g, x, y) == defect)
        # For TT_n the opposite tests delete coordinates with i+j
        # on opposite sides of the antidiagonal, including equality.
        y = {e: 7 for e in y}
        used_in = Counter()
        for s, (i, j) in holes.items():
            l = j-1-used_in[j]
            used_in[j] += 1
            for a in range(h):
                x[a*n+i, ((a+s) % h)*n+l] = 7
        check(nullity(g, x, y) == 0, n)
        print('Lift TT', n, 'vertices', len(g), 'leading defect', defect, 'full defect 0')


def d21(k, h):
    w = k+2
    def edges():
        for a in range(h):
            for j in range(1, k+1):
                yield a*w, a*w+j
                yield a*w+j, a*w+k+1
            for s in range(1, k+1):
                for i, j in product(range(w), repeat=2):
                    if (i, j) != (0, k+1):
                        yield a*w+i, ((a+s) % h)*w+j
    return graph(h*w, edges())


def test_cyclic():
    for b in (4, 5, 6):
        n = 2**b-1
        g = graph(n, ((i, (i+(1 << j)) % n) for i in range(n) for j in range(b)))
        check(free(g, b-1) and not any(scores(g)))
        check(nullity(g, dict.fromkeys(arcs(g), 1), {}) == 0)
        print('Mersenne', n, 'one-sided rank', 2*count(g))
    for k, h in ((2, 9), (3, 13), (4, 17)):
        g = d21(k, h)
        check(free(g, 4) and not any(scores(g)))
        w = k+2
        x, y = {}, {}
        for a in range(h):
            for i in range(w):
                x[a*w+i, ((a+k) % h)*w+i] = 2
            y[a*w+1, a*w+k+1] = 1
            for s in range(1, k+1):
                x[a*w, ((a+s) % h)*w+s] = 2
                y[a*w+s, ((a+s) % h)*w+k+1] = 1
        check(nullity(g, x, y) == 0)
        check(first_nullity(g, x, y) == (k-1)*h)
        check(nullity(g, x, {}) >= k*h and nullity(g, {}, y) >= k*h)
        print('D21', k, h, 'vertices', len(g), 'leading defect', (k-1)*h, 'full defect 0')


def partitions(n):
    """0 is absent. Other labels in order of their first occurrence."""
    def go(t, k):
        if len(t) == n:
            if k >= 2:
                yield t
        else:
            for j in range(k+2):
                yield from go(t+(j,), max(k, j))
    yield from go((), 0)


def rank_two_profiles():
    total = 0
    for n in (3, 4, 5):
        types = list(partitions(n))
        for g in euler_graphs(n):
            for u in types:
                i = sum(bool(x) for x in u)
                mixed, star_sum = set(), 0
                for j, r in enumerate(g):
                    seen = {u[k] for k in r | {j}} - {0}
                    star_sum += min(2, len(seen))
                    if len(seen) >= 2 and u[j]:
                        mixed.add(u[j])
                # Largest admissible S. If every active vertex points to j,
                # a fresh class for j maximizes the required lower bound.
                labels = []
                for j in range(n):
                    missing = {u[k] for k in range(n) if j not in g[k]} - {0}
                    if len(missing) <= 1:
                        labels.append(next(iter(missing), n+1+j))
                l = len(set(labels))
                if l < 2:
                    continue
                f = len(mixed.difference(labels))
                check(star_sum-i-len(labels) >= l-2+f, g, u, labels)
                total += 1
    check(total == 3066)
    print('Rank-two one-sided profile checks', total)


def signed(c, q, a, b, t, n):
    """Build actual adjacency bitsets. Check girth, all H2 rows, game,
    the symbolic rectangle and the independent pivots of the upper bound.
    No dense Jacobian is allocated for this test.
    """
    h, w = 2*q+1, a+b+t+n+1
    d = int((c+F(1, 2))*t) if n else 0
    z = a+b+t
    check((c+1)*t == (c+F(1, 2))*b and a > 2*(c+1)*t)
    check((c-1)*(a+b) == (c-F(1, 2))*n)
    if n:
        check(d == (c+F(1, 2))*t and n > q*(2*d+1) and n <= a+b)
    J, T, N = ((1 << b)-1) << a, ((1 << t)-1) << (a+b), ((1 << n)-1) << z
    full = (1 << w)-1
    mask = [0]*(h*w)
    for layer in range(h):
        for i in range(w):
            r = J if i < a else 0
            if z <= i < z+n:
                r |= T
                for s in [*range(1, d+1), 2*d+1]:
                    r |= 1 << (z+(i-z+s) % n)
            mask[layer*w+i] = r << (layer*w)
            for s in (1, 2):
                hole = i < a+b and s == (1 if n else 2)
                mask[layer*w+i] |= (full ^ (T if hole else 0)) << (((layer+s) % h)*w)

    def bits(r):
        while r:
            bit = r & -r
            yield bit.bit_length()-1
            r ^= bit

    def advance(r):
        acc = 0
        for j in bits(r):
            acc |= mask[j]
        return acc

    # Rotation by a whole layer is an automorphism. Only layer 0 is needed.
    H, indeg, h_in = [], [0]*w, [0]*w
    for i in range(w):
        p = mask[i]
        check(not p & (1 << i))
        for j in range(2, q+1):
            p = advance(p)
            check(not p & (1 << i))
            if j == 2:
                H.append(mask[i] | p)
        check(H[i] >> w == (1 << (4*w))-1)
        for j in bits(mask[i]):
            indeg[j % w] += 1
        for j in bits(H[i]):
            h_in[j % w] += 1
    r = [(1+c)*mask[i].bit_count()+(1-c)*indeg[i]-
         F(H[i].bit_count()+h_in[i], 2) for i in range(w)]
    # For the neutral distribution, test both game equalities.
    neutral = sum(1 << (layer*w+w-1) for layer in range(h))
    for i in range(w):
        check((mask[i] & neutral).bit_count() == 2)
        check((H[i] & neutral).bit_count() == 4)
        clones = sum(1 << (layer*w+i) for layer in range(h))
        check((mask[w-1] & clones).bit_count() == 2)
        check((H[w-1] & clones).bit_count() == 4)
    cost = b*((c-F(1, 2))*a+(c+1)*t)
    check(r == [0]*a+[-cost/b]*b+[0]*(t+n+1))
    check(sum(map(abs, r))/c == cost/c < a*b)
    # For every i in I and j in J, closed incoming i is contained in
    # incoming j and closed outgoing j is contained in outgoing i.
    for i in range(a):
        for j in range(a, a+b):
            check((mask[j] | (1 << j)) & ~mask[i] == 0)
        check(all((row & J) == J for row in mask if row & (1 << i)))
        check(mask[i] & J == J)
    # Shift two identities pivot all cross columns. The remaining Q0
    # has independent pivots on N x N and (I union J) x T.
    check(all(mask[i] & (1 << (2*w+i)) for i in range(w)))
    for i in range(n):
        check(mask[i] & (1 << (w+z+i)))
        check(mask[z+i] & (1 << (z+(i+2*d+1) % n)))
        check(mask[i] & (T << w) == 0)
        check((mask[z+(i+2*d+1) % n] & N) & mask[z+i] == 0)
    dom = 2*h*sum(row.bit_count() for row in mask[:w])
    cod = h*sum(row.bit_count() for row in H)
    check(cod-dom == h*cost)
    print('Signed', c, 'n', h*w, 'nullity', h*a*b, 'allowance', h*cost/c,
          'cokernel', cod-dom+h*a*b)


def hybrid_search():
    """Each coefficient is constant on layer translates. Split input
    and output by the h characters over F_p, testing every mode.
    """
    p = 47431
    check(all(p % d for d in range(2, 218)))
    rng = Random(41491)
    for h, root, q in ((15, 12193, 3), (31, 35, 4)):
        steps = [1 << i for i in range(q+1)]
        check(pow(root, h, p) == 1 and len({pow(root, j, p) for j in range(h)}) == h)
        for n in (3, 4, 5):
            # TT_n. Hole sets per shift are matchings from positive to
            # negative types, with the prescribed total multiplicities.
            if n == 3:
                holes = [[(0, 2)], [(0, 2)]]
            elif n == 4:
                holes = [[(0, 2)], [(0, 3)], [(0, 3)], [(1, 3)]]
            else:
                holes = [[(0, 4), (1, 3)], [(0, 4), (1, 3)], [(0, 4)], [(0, 4)]]
                if q == 4:
                    holes[1].pop()
                    holes.append([(1, 3)])
            holes += [[] for _ in range(len(steps)-len(holes))]
            rng.shuffle(holes)
            base = [(i, j, 0) for i, j in combinations(range(n), 2)]
            for s, omit in zip(steps, holes):
                base.extend((i, j, s) for i, j in product(range(n), repeat=2)
                            if (i, j) not in omit)
            g = graph(h*n, ((a*n+i, ((a+s) % h)*n+j)
                            for a in range(h) for i, j, s in base))
            check(not any(scores(g)) and free(g, q) and count(g) == h*len(base))
            check(all((i, i, s) in base for i in range(n) for s in steps))
            check(sum(map(len, holes)) == n*n//4)
            # Use translation-invariant weights. The diagonal part of
            # X separates all cross shifts by unordered binary sums.
            x = {(i, i, s): 1 for s in steps for i in range(n)}
            y = {}
            pc, qc = Counter(), Counter()
            for s, omit in zip(steps, holes):
                for i, j in omit:
                    x[i, j-1-pc[j], s] = 7
                    y[i+1+qc[i], j, s] = 7
                    pc[j] += 1
                    qc[i] += 1
            check(set(x).union(y) <= set(base))
            for i in range(n):
                x[i, i, 0] = y[i, i, 0] = 1
            left, right = [[] for _ in range(n)], [[] for _ in range(n)]
            for (i, j, s), v in x.items():
                left[j].append((i, s, v))
            for (i, j, s), v in y.items():
                right[i].append((j, s, v))

            def mode(z):
                for i, j, s in base:
                    yield {((s+t) % h, i, l): v for l, t, v in right[j]}
                    yield {((s+t) % h, l, j): v*pow(z, t, p) % p
                           for l, t, v in left[i]}
            ranks = [rank(mode(pow(root, j, p)), p) for j in range(h)]
            check(sum(ranks) == 2*count(g), n, h, ranks)
            print('Hybrid', h, n, 'vertices', n*h, 'rank', sum(ranks),
                  'leading defect at least', h*(n*(n-1)//2-n*n//4))


def main():
    census()
    rank_two_profiles()
    rado_check()
    test_cyclic()
    test_lifts()
    hybrid_search()
    signed(F(1), 4, 13, 4, 3, 0)
    signed(F(3, 2), 3, 99, 5, 4, 52)
    print('PASS')


if __name__ == '__main__':
    main()
