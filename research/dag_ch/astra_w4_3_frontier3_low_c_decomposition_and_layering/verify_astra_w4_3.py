"""Exact checks for the report. Standard library only, no input files."""
from fractions import Fraction as F
from math import gcd, isqrt
from itertools import combinations, product


def tour(n, arrow):
    return [{j for j in range(n) if j != i and arrow(i, j)} for i in range(n)]


def rotation(n, flip=()):
    assert n % 2
    flipped = {frozenset(e) for e in flip}
    return tour(n, lambda i, j: ((j-i) % n <= n//2) ^ (frozenset((i, j)) in flipped))


def lex(base, inners):
    labels = [(i, j) for i, s in enumerate(inners) for j in range(len(s))]
    def arc(u, v):
        i, x = labels[u]
        j, y = labels[v]
        return y in inners[i][x] if i == j else j in base[i]
    return tour(len(labels), arc)


def nod():
    a = [set() for _ in range(11)]
    x, z, h = range(1, 4), range(4, 7), range(7, 11)
    a[0].update([*z, 9, 10])
    for group in (x, z):
        for i, v in enumerate(group):
            a[v].add(group[(i+1) % 3])
    for s, t in ((x, z), (z, h), (h, x), ([*x, 7, 8], [0])):
        for i in s:
            a[i].update(t)
    for i, j in ((8, 7), (9, 10), (7, 9), (10, 7), (9, 8), (10, 8)):
        a[i].add(j)
    return a


class Host:
    def __init__(self, rows):
        self.rows = rows
        self.n = n = len(rows)
        self.arcs = arcs = [(i, j) for i in range(n) for j in sorted(rows[i])]
        self.m = len(arcs)
        idx = {e: t for t, e in enumerate(arcs)}
        assert self.m == n*(n-1)//2 and all(i != j and i not in rows[j] for i, j in arcs)
        ins = [set() for _ in rows]
        for i, j in arcs:
            ins[j].add(i)
        self.tri = [(t, idx[j, k], idx[k, i]) for t, (i, j) in enumerate(arcs)
                    for k in sorted(rows[j] & ins[i]) if i < min(j, k)]
        self.c = [len(rows[j] & ins[i]) for i, j in arcs]
        self.tau = [len(rows[i] & ins[j]) for i, j in arcs]
        self.L = [[idx[j, k] for k in sorted(rows[i] & rows[j])] +
                  [idx[k, i] for k in sorted(ins[i] & ins[j])] for i, j in arcs]
        for e, (i, j) in enumerate(arcs):
            assert len(self.L[e]) + self.c[e] + self.tau[e] == n-2
            assert all(e in self.L[f] for f in self.L[e])
            assert len(rows[i] ^ rows[j]) == 2*self.c[e]+len(rows[i])-len(rows[j])
        assert sum(self.c) == 3*len(self.tri)

    def D(self, w):
        dw = [0]*self.m
        for a, b, c in self.tri:
            s = w[a]+w[b]+w[c]
            dw[a] += s
            dw[b] += s
            dw[c] += s
        return dw

    def div(self, w):
        d = [0]*self.n
        for (i, j), v in zip(self.arcs, w, strict=True):
            d[i] += v
            d[j] -= v
        return d

    def J(self, w, restricted=True):
        assert min(w) >= 0
        h = [0]*self.n
        if restricted:
            inc = [0]*self.n
            for (i, j), v in zip(self.arcs, w, strict=True):
                inc[i] += v
                inc[j] += v
            assert inc == [2]*self.n
            h = [-F(x, 2) for x in self.div(w)]
        dw = self.D(w)
        val = sum(c*v+max(0, 2+h[i]-h[j]-d) for (i, j), c, v, d in
                  zip(self.arcs, self.c, w, dw, strict=True))
        if restricted:
            assert val == sum((self.n-2-t)*v-min(c*v, sum(w[j] for j in row))
                              for t, c, v, row in zip(self.tau, self.c, w, self.L, strict=True))
        return val

    def lower(self, x):
        assert min(x) >= 0 and max(x) <= 1 and not any(self.div(x))
        return 2*sum(x)-self.n*max(d-c for d, c in zip(self.D(x), self.c, strict=True))


# Optimal basis masks obtained with exact simplex. Bits in order correspond to
# positive z, negative z, u, arc slacks, upper-bound slacks. Only the basis
# (not the primal or dual entries) is saved. Recompute and verify both witnesses.
BASES = (
    0x1cef0dad6e73984620e02101084ffffbffffffffbc007ff,
    0xe3cbe7cf9fbcfbce38ec7a30e008934530c38877e7dfff9e3cf3df7df7c001fff,
    0x1c1e1f1f1f3f1f1e3c7cf3e3d7a7f4f0707472727461d3864c1400f9fbfff9faf8f9f7e7dfdf7efc0007fff,
    0xe1e30e70f08f9df0f1d47973ce203dc10814180fffdffff9fffffbf7efc001fff,
    0x3ef0fd1fcc6377def1dcb1f70e0f87c1f837cf3ae27fde8e310629ee0870f0182c0f093f4fe5f3bde9f3ff37fffffffff9fed7c0001ffff,
    0x3f80f8f48841038787e3f8fe1fc1fc0fe0001f07fff780fa5c3e1c0700a03e43d11fdfff7f5ffffffffbfbffffbfefff8ff07fc0001ffff,
    0x100200402425094270a43f81fc07f01f403ff5beeddbded6bf9b5b267e5bf807f99feffffffffffbfeffbfffc0fe8ffbbfe1ffc0003fffe,
)


def linear(matrix, rhs):
    """Integer row elimination and rational back substitution."""
    n = len(rhs)
    a = [list(r)+[b] for r, b in zip(matrix, rhs, strict=True)]
    for j in range(n):
        k = min((i for i in range(j, n) if a[i][j]), key=lambda i: abs(a[i][j]))
        a[k], a[j] = a[j], a[k]
        pivot = a[j]
        for i in range(j+1, n):
            if not a[i][j]:
                continue
            u, v = a[i][j], pivot[j]
            tail = [v*x-u*y for x, y in zip(a[i][j+1:], pivot[j+1:], strict=True)]
            g = gcd(*tail)
            a[i][j:] = [0]+([x//g for x in tail] if g > 1 else tail)
    x = [0]*n
    for i in reversed(range(n)):
        x[i] = F(a[i][-1]-sum(a[i][j]*x[j] for j in range(i+1, n) if a[i][j]), a[i][i])
    return x


def solve_basis(A, b, cost, mask):
    p, q = len(cost), len(b)
    assert mask.bit_count() == q and mask < 1 << (p+q)
    cols = [j for j in range(p) if mask >> j & 1]
    rows = [i for i in range(q) if not mask >> (p+i) & 1]
    assert len(rows) == len(cols)
    matrix = [[A[i][j] for j in cols] for i in rows]
    primal = linear(matrix, [b[i] for i in rows])
    dual = linear(zip(*matrix, strict=True), [cost[j] for j in cols])
    x, y = [0]*p, [0]*q
    for j, v in zip(cols, primal, strict=True):
        x[j] = v
    for i, v in zip(rows, dual, strict=True):
        y[i] = v
    assert min(x) >= 0 and min(y) >= 0
    return x, y


def solve(t, mask):
    n, m = t.n, t.m
    A = []
    for e, (i, j) in enumerate(t.arcs):
        row = [0]*(2*n+m)
        row[i] = row[j] = 1
        row[n+i] = row[n+j] = -1
        row[2*n+e] = t.c[e]
        for f in t.L[e]:
            row[2*n+f] = -1
        A.append(row)
    for e in range(m):
        row = [0]*(2*n+m)
        row[2*n+e] = 1
        A.append(row)
    x, y = solve_basis(A, t.c+[1]*m, [2]*n+[-2]*n+[0]*m, mask)
    z = [x[i]-x[i+n] for i in range(n)]
    u = x[2*n:]
    assert 0 <= min(u) and max(u) <= 1
    for e, (i, j) in enumerate(t.arcs):
        assert z[i]+z[j] <= t.c[e]*(1-u[e])+sum(u[f] for f in t.L[e])
    assert t.J(y[:m]) == 2*sum(z)
    return 2*sum(z)


def controls():
    def perturb(n):
        return rotation(n, [(i, (i+s) % n) for i in range(n)
                            for s in (1, 2, n//2-1, n//2)
                            if (i*i+3*i*s+5*s+1) % 11 < 3])
    def skew(base, sizes):
        return lex(base, [tour(k, lambda i, j: i < j) for k in sizes])
    yield "noD", nod()
    yield "T13", rotation(13, [(0, 2), (2, 8), (8, 0)])
    yield "T15", rotation(15, [(0, 3), (3, 9), (9, 0)])
    yield "band13", perturb(13)
    yield "spike", skew(nod(), [7]+[1]*10)
    yield "skew", skew(rotation(5), [8, 5, 2, 1, 1])
    yield "spread", tour(17, lambda i, j: (i < j) ^ ((min(i, j)*11+max(i, j)*7) % 23 == 1))


def check_duals():
    expected = [F(32514, 661), F(2192, 29), F(31731501, 310583),
                F(29462512502489080711, 445302542285085305),
                F(592, 5), F(13242869, 108426), F(19295, 156)]
    for (name, rows), val, mask in zip(controls(), expected, BASES, strict=True):
        t = Host(rows)
        assert solve(t, mask) == val <= t.m
        print(name, "degree-two minimum", val, "budget", t.m)
    for h in (0, 1, 4):
        t = Host(lex(rotation(9), [tour(3, lambda i, j: i < j)]*h + [rotation(3)]*(9-h)))
        steps = [(j//3-i//3) % 9 for i, j in t.arcs]
        x = [(1, 1, 1, F(1, 3), 0)[s] if s or i//3 >= h else 0
             for s, (i, j) in zip(steps, t.arcs, strict=True)]
        w = [F(s == 4, 3) for s in steps]
        assert t.lower(x) == 378-6*h > t.m == 351
        assert t.J(w) == 378
        if not h:
            free = [v + F(2*(s == 0), 3) for v, s in zip(w, steps, strict=True)]
            assert t.J(free, False) == 342
            feasible = [(F(1, 3), 1, 1, 0, 0)[s] for s in steps]
            assert not any(t.div(feasible)) and 2*sum(feasible) == 342
            assert all(d <= c for d, c in zip(t.D(feasible), t.c, strict=True))
    print("P9[P3] restricted 378, budget 351, unrestricted 342")
    t = Host(lex(rotation(9), [rotation(9)]*9))
    x, w = [], []
    for i, j in t.arcs:
        b = 9 if i//9 != j//9 else 1
        s = (j//b-i//b) % 9
        x.append((0, 1, 1, F(1, 3*b), 0)[s])
        w.append(F(s == 4, b))
    assert t.lower(x) == t.m+54 and sum(w) == 2*t.n
    assert t.J(w, False) == t.m
    print("P9 squared, minimum total weight at budget", sum(w))


def check_scalars():
    h, c, a, z = F(11, 50), F(18459, 5000), F(1, 24), F(279714, 1000000)
    mu = (1+4/c)/3-a/18
    r = (3+mu)/2-a*a*c/36
    poly = r*z*z-(F(1, 2)+h)*z+h/2-h*h/2-mu/24+a*a*(2*c*h*z-(1+c)*h*h)/36
    assert c > 1 and 4/(1+c) > F(1, 3)
    assert c*(z-h)-h > 0 and (c+1)*z-c*h > F(1, 2) and c-1-1/c > 0
    assert mu > 0 and r > c/2 and 2*r*z > F(1, 2)+h and poly > 0
    assert 997500*z*z-388800*z+30707 < 0 and 4*z < F(1118891, 1000000)
    # The normalized polynomial identity has degree <= 2 in mean and
    # degree <= 1 in each of variance and normalized gap count.
    for mean, var, gaps in product((F(0), z, F(1)), (0, 1), (0, 1)):
        second = mean*mean+var
        raw = (3*second/2-(F(1, 2)+h)*mean+h/2-h*h/2
               -(1+4/c)*gaps/3-c*var/2
               +(2*a*gaps-a*a*(c*(second-2*h*mean+h*h)+h*h))/36)
        compact = (r*mean*mean-(F(1, 2)+h)*mean+h/2-h*h/2-mu/24
                   +a*a*(2*c*h*mean-(1+c)*h*h)/36+(r-c/2)*var)
        assert raw == compact+mu*(F(1, 24)-second/2-gaps)
    for mean, short in product((F(0), z, F(1)), (0, h, 1)):
        delta = c*(mean-h)-h
        at_cap = ((h-short-c*(mean-h+short))**2/(2*c)
                  +short*(h-short)/c-short*(F(1, 2)-2*h)-F(3, 2)*short**2)
        assert at_cap == (delta**2/(2*c)+short*((c+1)*mean-c*h-F(1, 2))
                          +short**2*(c-1-1/c)/2)
    print("unrestricted factor", 4*z, "polynomial", poly, "variance", r-c/2)
    # Three-block inequalities, including error tolerances.
    d = F(1, 12)
    assert min(3*d/4-d*d/2, F(1, 4), 3*d/4-3*d*d/16) >= F(1, 18)
    assert F(1, 16)-2*d*d/3 >= F(1, 18)
    for k, size, denom in ((F(1, 13000), F(3), 114), (F(1, 400000), F(297, 100), 632)):
        assert k*denom*denom <= 1
        assert F(3, 2)+F(25, 36)+2*k+F(6, denom) < size*size/4
    assert F(99, 100)-F(160, 13000)-F(9, 10) > F(1, 20) > F(160, 13000)
    assert F(99, 100)-F(2, 80) > F(19, 20)
    assert F(8, 25)+F(1, 40) < F(237, 2000)*F(297, 100)
    assert F(99, 100)*F(98, 100)/2-F(101, 100)*F(25, 64)-F(160, 13000) > F(7, 100)
    assert F(99, 20)+F(1, 800) < 9 and F(29, 20)+F(1, 800) < 27


def check_layers():
    # Exhaust every labelled host and admissible marking over three 2-vertex classes.
    total = 0
    for bits in product((0, 1), repeat=3):
        t = Host(lex(rotation(3), [tour(2, lambda i, j: i == bit) for bit in bits]))
        for mask in range(1 << t.m):
            if any(((mask >> a) & 1)+((mask >> b) & 1)+((mask >> c) & 1) > 1
                   for a, b, c in t.tri):
                continue
            total += 1
            x = [(mask >> e) & 1 for e in range(t.m)]
            g = t.div(x)
            h = [int(v < 0) for v in g]
            cost = sum(v*(1+h[i]-h[j]) for v, (i, j) in zip(x, t.arcs, strict=True))
            assert 2*cost == 2*sum(x)-sum(map(abs, g))
            assert cost <= 3+F(100, 36)+F(1, 4)
    print("three-block marking checks", total)
    # Integer bitsets for a noisy cyclic join. No cluster labels are used in recovery.
    b = 120
    n = 3*b
    rows = [sum(1 << j for j in range(n) if (j//b-i//b) % 3 == 1 or
                (j//b == i//b and i < j)) for i in range(n)]
    rows[0] ^= 1 << b
    rows[b] ^= 1
    balls = [sum(1 << j for j, y in enumerate(rows) if 20*(x ^ y).bit_count() <= 19*b)
             for x in rows]
    assert all((20*(balls[i] & balls[j]).bit_count() > b) == (i//b == j//b)
               for i in range(n) for j in range(n))
    low = sum(2000*(rows[j] & ~rows[i]).bit_count() < 237*n
              for i in range(n) for j in range(n) if rows[i] >> j & 1)
    assert low*100 >= 21*b*b
    print("noisy join, recovered 3 classes, low pairs", low)


def check_interleavings():
    """Exercise both deletion stages, including tied indices and empty intervals."""
    def check(rows):
        n = len(rows)
        # Minimum backward order by putting a vertex last.
        dp = [(0, ())]
        for mask in range(1, 1 << n):
            def option(i):
                r, order = dp[mask ^ (1 << i)]
                return r+len(set(order) & rows[i]), order+(i,)
            dp.append(min(option(i) for i in range(n) if mask >> i & 1))
        fas, order = dp[-1]
        assert 3*fas <= n*(n-1)//2-sum(map(len, rows))
        for cut in range(1, n):
            a, b = order[:cut], order[cut:]
            def absent(s):
                return sum(j not in rows[i] for i, j in combinations(s, 2))
            qa, qb = absent(a), absent(b)
            f = {(i, j) for i, u in enumerate(a) for j, v in enumerate(b) if v in rows[u]}
            g = {(i, j) for i, u in enumerate(a) for j, v in enumerate(b) if u in rows[v]}
            t = len(g)
            for j in range(len(b)):
                for edges, rev in ((f, True), (g, False)):
                    vals = sorted((i for i, h in edges if h == j), reverse=rev)
                    edges.difference_update((i, j) for i in vals[:isqrt(qa)])
            for i, j in f:
                for l, k in g:
                    if i >= l and j <= k:
                        assert j < k and b[k] not in rows[b[j]]
            for i in range(len(a)):
                for edges, rev in ((f, False), (g, True)):
                    vals = sorted((j for h, j in edges if h == i), reverse=rev)
                    edges.difference_update((i, j) for j in vals[:isqrt(qb)])
            assert all(i < l or j > k for i, j in f for l, k in g)
            assert t <= 2*(len(b)*isqrt(qa)+len(a)*isqrt(qb))
            m = n*(n-1)//2-sum(map(len, rows))
            c = F(18459, 5000)
            ma = len(a)*(len(a)-1)//2-sum(len(rows[i] & set(a)) for i in a)
            mb = len(b)*(len(b)-1)//2-sum(len(rows[i] & set(b)) for i in b)
            loss = (1+1/c)*(F(m, 3)-t)+ma/c+mb
            assert 36*(c*len(b)**2+len(a)**2)*loss >= m*m
    count = 0
    for n in (5, 6, 7, 9, 10, 11, 13):
        for s in range(1, (n-1)//4+1):
            for seed in range(5):
                check(tour(n, lambda i, j: 1 <= (j-i) % n <= s and
                           (seed == 0 or (7*i+3*j+i*j+2*seed) % 11 >= seed)))
                count += 1
    for sizes in ((2, 2, 2, 2, 2), (3, 1, 4, 2, 1), (1, 1, 4, 4, 1)):
        blocks = [i for i, size in enumerate(sizes) for _ in range(size)]
        check(tour(len(blocks), lambda i, j: (blocks[j]-blocks[i]) % 5 == 1
                   or (blocks[i] == blocks[j] and i < j)))
        count += 1
    print("minimum-order merge tests", count)



def check_extension():
    b, q = 169, 15
    z = rotation(q)
    pool = []
    for tup in combinations(range(q), 7):
        r = set(tup)
        if all(r-out-{i} and out-r for i, out in enumerate(z)):
            pool.append(r)
    assert len(pool) == 6330
    chosen = pool[:27*b]
    assert len({frozenset(r) for r in chosen}) == 27*b
    separation = min(sum(i not in r and j in r for r in chosen)
                     for i in range(q) for j in range(q) if i != j)
    assert separation == 722
    assert 27*b*b-29*b*q-q*(q-1)//2 == 697527
    assert 9*b*b-99*b*q-q*(q-1)//2 == 5979
    assert 8*(3*b-2+q) < 27*b+q
    assert 2*7**8 < 8**8 and 21*24*28 < 15000
    print("prime extension", 27*b+q, "column separation", separation)


if __name__ == "__main__":
    check_scalars()
    check_layers()
    check_interleavings()
    check_extension()
    check_duals()
    print("All exact checks passed.")
