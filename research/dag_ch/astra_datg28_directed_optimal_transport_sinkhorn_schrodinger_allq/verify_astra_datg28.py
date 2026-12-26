#!/usr/bin/env python3
"""Finite exact checks for DATG 28. Run with python -u -B -W error.

All mathematical decisions use integers, fractions or pairs of fractions in
Q[s]/(s^2-D) with the positive root. No external solver or file output.
"""
from collections import Counter, deque
from fractions import Fraction as F
from itertools import permutations
from math import factorial, prod
import resource
import sys


if not __debug__:
    raise RuntimeError("Assertions must be enabled.")


def transpose(a):
    return [list(row) for row in zip(*a)]


def graph(n, edges):
    a = [[0] * n for _ in range(n)]
    for i, j in edges:
        assert i != j
        a[i][j] = 1
    return a


def cayley(n, steps=(1,)):
    return graph(n, ((i, (i + k) % n) for i in range(n) for k in steps))


def score(a, q):
    return [[q * x + int(i == j) for j, x in enumerate(row)]
            for i, row in enumerate(a)]


def lex(base, children):
    labels = [(i, x) for i, child in enumerate(children) for x in range(len(child))]
    return [[children[i][x][y] if i == j else base[i][j] for j, y in labels]
            for i, x in labels]


def distances(a):
    out = [[i for i, bit in enumerate(row) if bit] for row in a]
    ds = []
    for source in range(len(a)):
        d = [-1] * len(a)
        d[source] = 0
        queue = deque([source])
        while queue:
            x = queue.popleft()
            for y in out[x]:
                if d[y] < 0:
                    d[y] = d[x] + 1
                    queue.append(y)
        ds.append(d)
    return ds


def strong_free(a, q):
    d = distances(a)
    assert all(min(row) >= 0 for row in d)
    assert all(d[j][i] >= q for i, row in enumerate(a) for j, bit in enumerate(row) if bit)
    return d


def mv(a, x):
    return [sum(t * v for t, v in zip(row, x) if t) for row in a]


def game(m, x, y, value):
    assert sum(x) == sum(y) == 1 and min(x + y) >= 0
    assert min(mv(m, x)) == max(mv(transpose(m), y)) == value


def solve(a, b):
    """Gauss-Jordan over rationals, with substitution against the input."""
    n = len(a)
    rows = [list(map(F, row + [c])) for row, c in zip(a, b)]
    for i in range(n):
        k = next(k for k in range(i, n) if rows[k][i])
        rows[i], rows[k] = rows[k], rows[i]
        pivot = rows[i][i]
        rows[i] = [x / pivot for x in rows[i]]
        for k in range(n):
            if k != i and rows[k][i]:
                scale = rows[k][i]
                rows[k] = [x - scale * y for x, y in zip(rows[k], rows[i])]
    result = [r[-1] for r in rows]
    assert mv(a, result) == b
    return result


class Quad:
    """a+b sqrt(D). Division below only uses denominators of nonzero norm."""
    D = F(2)

    def __init__(self, a=0, b=0):
        self.a, self.b = F(a), F(b)

    def __add__(self, y):
        if not isinstance(y, Quad):
            return Quad(self.a + y, self.b)
        return Quad(self.a + y.a, self.b + y.b)

    __radd__ = __add__

    def __neg__(self):
        return Quad(-self.a, -self.b)

    def __sub__(self, y):
        return self + (-y)

    def __mul__(self, y):
        if not isinstance(y, Quad):
            return Quad(self.a * y, self.b * y)
        return Quad(self.a * y.a + self.D * self.b * y.b,
                    self.a * y.b + self.b * y.a)

    __rmul__ = __mul__

    def inv(self):
        norm = self.a**2 - self.D * self.b**2
        assert norm
        return Quad(self.a / norm, -self.b / norm)

    def __truediv__(self, y):
        return self * (y.inv() if isinstance(y, Quad) else F(1, y))

    def __eq__(self, y):
        if not isinstance(y, Quad):
            return self.b == 0 and self.a == y
        return self.a == y.a and self.b == y.b

    def positive(self):
        if self.a >= 0 and self.b >= 0:
            return self.a + self.b > 0
        if self.a <= 0 and self.b <= 0:
            return False
        return (self.a**2 - self.D * self.b**2) * self.a > 0


def scaled(k, u, b):
    assert len(k) == len(u) == len(b)
    assert all(z.positive() for z in u + b)
    assert all(z * x == 1 for z, x in zip(u, mv(k, b)))
    assert all(z * x == 1 for z, x in zip(b, mv(transpose(k), u)))
    # These products specify both cap(K)^(-1) and the labeled diagonal.
    return [x * y for x, y in zip(u, b)]


def rook(k):
    """Partial matchings by the subset of already used columns."""
    table = {0: 1}
    for row in k:
        nxt = table.copy()
        for mask, count in table.items():
            for j, x in enumerate(row):
                if x and not mask >> j & 1:
                    dest = mask | (1 << j)
                    nxt[dest] = nxt.get(dest, 0) + count * x
        table = nxt
    result = [0] * (len(k) + 1)
    for mask, count in table.items():
        result[mask.bit_count()] += count
    return result


def transfer(n, weights):
    width = len(weights) - 1
    ans = 0
    for initial in range(1 << width):
        states = {initial: 1}
        for _ in range(n):
            nxt = {}
            for mask, count in states.items():
                for j, w in enumerate(weights):
                    if w and not mask >> j & 1 and (mask & 1 or j == 0):
                        target = (mask | (1 << j)) >> 1
                        nxt[target] = nxt.get(target, 0) + w * count
            states = nxt
        ans += states.get(initial, 0)
    return ans


def cover_support(k):
    perms = [p for p in permutations(range(len(k))) if all(k[i][j] for i, j in enumerate(p))]
    return {(i, j) for p in perms for i, j in enumerate(p)}


def support_tests():
    for q in range(2, 8):
        assert cover_support(score([[0, 1], [0, 0]], q)) == {(0, 0), (1, 1)}
        g = q + 1
        doubled = lex(cayley(g), [[[0, 0], [0, 0]]] + [[[0]]] * q)
        strong_free(doubled, q)
        assert rook(doubled)[-1] == 0
        edges = [(2*i+a, 2*((i+1) % g)+a) for i in range(g) for a in (0, 1)]
        edges += [(0, 3), (1, 2), (2, 5)]
        d = graph(2*g, edges)
        strong_free(d, q)
        # There are two choices on the full interface and one on every other.
        if g <= 5:
            assert rook(d)[-1] == 2
            d[2][5] = 0
            assert rook(d)[-1] == 2
    # Boundary prescribed face and a full-support nonuniform bridge.
    k = [[1, 7], [0, 1]]
    u, b = [F(2), F(3)], [F(1, 8), F(1, 4)]
    pi = [[u[i] * k[i][j] * b[j] for j in range(2)] for i in range(2)]
    assert list(map(sum, pi)) == [F(15, 4), F(3, 4)]
    assert list(map(sum, transpose(pi))) == [F(1, 4), F(17, 4)]
    assert cover_support(k) == {(0, 0), (1, 1)}


def regular_tests():
    for q in range(2, 10):
        for b in range(1, 5):
            n = q*b+1
            a = cayley(n, range(1, b+1))
            d = strong_free(a, q)
            assert all(Counter(row) == {0: 1, **{j: b for j in range(1, q+1)}} for row in d)
            m = score(a, q)
            law = [F(1, n)] * n
            game(m, law, law, 1)
            assert set(map(sum, m)) == set(map(sum, transpose(m))) == {n}
            # Score tilt, derivative, Schur-complement minimizer h=0 by balance.
            for t in (F(1, 2), F(q)):
                R = 1 + t*b
                row_move = t*b/R
                assert n*row_move*(1-row_move) == n*t*b/R**2
                assert all(sum(row) == R for row in score(a, t))
                z = F(1, q+1)
                Rbeta = 1+b*sum(z**i for i in range(1, q+1))
                assert all(sum(z**i for i in row) == Rbeta for row in d)
            s = F(b-1, q*b*b-1)
            x = (1-s)/b
            assert s+b*x == 1 and 0 <= s < 1 and x*(1-x) == q*s*(1-s)
            if n <= 12:
                assert solve(m, [1]*n) == law
                per = rook(m)[-1]
                assert per == transfer(n, [1]+[q]*b)
                assert rook(a)[-1] == transfer(n, [0]+[1]*b)
                assert factorial(n) <= per <= n**n
                # (13) <= per^(1/n), checked after clearing exponents.
                den = s.denominator*x.denominator
                bethe = prod(base**int(e*den) for base, e in (
                    (s, -s), (1-s, 1-s), (q/x, b*x), (1-x, b*(1-x))))
                assert bethe**n <= per**den
            if b == 1:
                assert transfer(n, [1, q]) == 1+q**n
        g = q+1
        inner = cayley(g)
        tower = lex(cayley(g), [inner]*g)
        d = strong_free(tower, q)
        assert all(Counter(row) == {0: 1, **{i: g+1 for i in range(1, g)}} for row in d)
        assert set(map(sum, score(tower, q))) == {g*g}


def scaling_tests():
    for q in range(2, 13):
        g = q + 1
        Quad.D = F(2)
        h = Quad(0, 1)
        gamma = Quad(g) + q*h
        child = [[0, 1], [0, 0]]
        a = lex(cayley(g), [child]*g)
        strong_free(a, q)
        diag = scaled(score(a, q), [(gamma*h).inv(), gamma.inv()]*g, [h, Quad(1)]*g)
        assert all(p*gamma == 1 for p in diag)
        assert (gamma-2*g).positive() == (2*q*q > g*g)
        assert (2*q*q > g*g) == (q > 2)
        law = [F(0), F(1, g)]*g
        game(score(a, q), law, law, 1)
        per = 1+(q*(q+2))**g+(2*q*q)**g
        assert per < (2*g)**(2*g)
        if 2*g <= 14:
            assert rook(score(a, q))[-1] == per
        # Nonconstant type scaling of the irregular bipartite example.
        m = 4*q
        Quad.D = F(q+2, q)
        h = Quad(0, 1)
        gamma = Quad(1+q*m) + q*m*h
        u, b = [(gamma*h).inv(), gamma.inv()], [h, Quad(1)]
        quotient = [[1+q*m, q*(m+8)], [q*m, 1+q*m]]
        scaled(quotient, u, b)
        assert (sum(u)*g*m-1).positive()
        assert (h-1).positive() and max(map(sum, quotient)) == 2*m*g+1
        assert all((Quad(1)-x).positive() or x == 1 for x in mv(transpose(quotient), u))
        if q <= 5:
            bip = graph(2*m, ((i, m+(i+j) % m) for i in range(m) for j in range(8)))
            a = lex(cayley(g), [bip]*g)
            strong_free(a, q)
            assert set(map(sum, a)) == set(map(sum, transpose(a))) == {2*m, 2*m+8}
        # Counterexamples on either side of n*v, with no large graph allocation.
        n = 5*q+4
        assert n*q > 4*q*g and 1+q+F(q*(4*g-1), n) < 2*q+1
        size = 128*g*g
        assert q*q*(size//2) > (2*g)**4 and size % 2 == 0
    # Small asymmetric base, unequal fibers, all cross counts in (8).
    for q in range(2, 6):
        g = q+1
        children = [[[0, 1], [0, 0]], [[0, 0], [0, 0]]] + [[[0]]]*(g-2)
        a = lex(cayley(g), children)
        strong_free(a, q)
        for t in (1, q, q+1):
            rm = [rook(score(h, t)) for h in children]
            cross = sum(factorial(k)**g*t**(g*k)*prod(r[-1-k] for r in rm)
                        for k in range(2))
            assert cross == rook(score(a, t))[-1]
            # (6) before minimization, at a nonconstant positive vector.
            v = list(range(1, len(a)+1))
            full = prod(F(y, x) for x, y in zip(v, mv(score(a, t), v)))
            blocks = [v[:2], v[2:4]] + [[x] for x in v[4:]]
            child_product = F(1)
            for i, block in enumerate(blocks):
                lam = F(t*sum(blocks[(i+1) % g]), sum(block))
                ki = [[x+lam for x in row] for row in score(children[i], t)]
                child_product *= prod(y/x for x, y in zip(block, mv(ki, block)))
            assert full == child_product


def assignment(cost):
    """Integer Hungarian algorithm, followed by independent dual checks."""
    n = len(cost)
    assert n and all(len(r) == n for r in cost)
    u, v, mate, via = ([0]*(n+1) for _ in range(4))
    for row in range(1, n+1):
        mate[0] = row
        j = 0
        slack = [None]*(n+1)
        used = [False]*(n+1)
        while mate[j]:
            used[j] = True
            i = mate[j]
            for k in range(1, n+1):
                if not used[k]:
                    red = cost[i-1][k-1] - u[i] - v[k]
                    if slack[k] is None or red < slack[k]:
                        slack[k], via[k] = red, j
            delta, nxt = min((slack[k], k) for k in range(1, n+1) if not used[k])
            for k in range(n+1):
                if used[k]:
                    u[mate[k]] += delta
                    v[k] -= delta
                else:
                    slack[k] -= delta
            j = nxt
        while j:
            mate[j] = mate[via[j]]
            j = via[j]
    u, v = u[1:], v[1:]
    assert sorted(mate[1:]) == list(range(1, n+1))
    val = sum(cost[i-1][j] for j, i in enumerate(mate[1:]))
    assert all(u[i]+v[j] <= cost[i][j] for i in range(n) for j in range(n))
    assert val == sum(u)+sum(v)
    return val, u


def transport(d, sources, targets, p=1):
    """Each item is one atom. Equal-valued atoms can repeat."""
    n = len(sources)
    assert n == len(targets)
    cost = [[d[i][j]**p for j in targets] for i in sources]
    val, u = assignment(cost)
    if p == 1:
        phi = [min(d[i][j]-u[k] for k, i in enumerate(sources)) for j in range(len(d))]
        assert all(phi[j]-phi[i] <= dij for i, row in enumerate(d) for j, dij in enumerate(row))
        assert sum(phi[j] for j in targets)-sum(phi[i] for i in sources) == val
    return F(val, n)


def polygon(q, k, p):
    a, r = divmod(max(q+1, 2*k), 2*k)
    return (2*k-r)*a**p + r*(a+1)**p


def bouquet(q, k, common):
    """Two cycles sharing one positive mark, with multiplicities 2 and 1."""
    edges, starts, ends = [], [0]*common, [0]*common
    n = 1
    for length, weight in ((k, 2), (k+1, 1)):
        num = 2*length
        size = max(q+1, num)
        cycle = [0]+list(range(n, n+size-1))
        n += size-1
        edges.extend(zip(cycle, cycle[1:]+[0]))
        a, r = divmod(size, num)
        pos = 0
        for step in range(num):
            (ends if step % 2 else starts).extend([cycle[pos]]*weight)
            pos += a + int(step < r)
        assert pos == size
    d = strong_free(graph(n, edges), q)
    assert len(starts) == len(ends) == 3*k+1+common
    imbalance = [starts.count(i)-ends.count(i) for i in range(n)]
    assert max(map(abs, imbalance)) == 3 and sum(map(abs, imbalance)) == 2*(3*k+1)
    for p in ([1] if common else [1, 2, 3]):
        val = transport(d, starts, ends, p) + transport(d, ends, starts, p)
        assert val == F(2*polygon(q, k, p)+polygon(q, k+1, p), len(starts))


def partial_costs(d, sources, targets, p):
    table = {0: 0}
    for i in sources:
        nxt = table.copy()
        for mask, old in table.items():
            for j, y in enumerate(targets):
                if not mask >> j & 1:
                    new = mask | (1 << j)
                    value = old+d[i][y]**p
                    nxt[new] = min(value, nxt.get(new, value))
        table = nxt
    return [min(c for mask, c in table.items() if mask.bit_count() == k)
            for k in range(min(len(sources), len(targets))+1)]


def substitution_transport(q):
    g = q+1
    base = cayley(g)
    children = [cayley(g+2), graph(2, [(0, 1)])] + [[[0]]]*(g-2)
    d = strong_free(lex(base, children), q)
    db = distances(base)
    labels, local = [], []
    for i, a in enumerate(children):
        labels.extend([i]*len(a))
        local.extend(range(len(a)))
    child_d = [[[g if x == -1 else min(g, x) for x in row] for row in distances(a)]
               for a in children]
    for x, i in enumerate(labels):
        for y, j in enumerate(labels):
            assert d[x][y] == (db[i][j] if i != j else child_d[i][local[x]][local[y]])
    for src, dst in [([0, 0, 1, g+3, g+4, g+4], [0, g+1, g+1, g+2, g+2, g+4]),
                     ([g+2, 0, g+4, g+4], [g+3, g+1, g+2, 0])]:
        source_blocks = [labels[x] for x in src]
        target_blocks = [labels[x] for x in dst]
        for p in (1, 2):
            parts = [partial_costs(child_d[i],
                                   [local[x] for x in src if labels[x] == i],
                                   [local[x] for x in dst if labels[x] == i], p)
                     for i in range(g)]
            values = []
            for perm in set(permutations(target_blocks)):
                diag = Counter(i for i, j in zip(source_blocks, perm) if i == j)
                values.append(sum(parts[i][diag[i]] for i in range(g)) +
                              sum(db[i][j]**p for i, j in zip(source_blocks, perm)))
            assert F(min(values), len(src)) == transport(d, src, dst, p)


def transport_tests():
    for q in range(2, 14):
        g = q+1
        for k in range(1, g//2+2):
            bouquet(q, k, 0)
            bouquet(q, k, 2)
        n = 2*g
        d = strong_free(cayley(n), q)
        x, y = list(range(0, n, 2)), list(range(1, n, 2))
        for p in (1, 2, 3):
            assert transport(d, x, y, p) == transport(d, y, x, p) == 1
        d = strong_free(cayley(g), q)
        assert transport(d, [0, 1], [1, 2], 2) == 1
        start, end = [0, 0, 1, g-1], [1, 2, 2, 2]
        prefix = [sum(start.count(i)-end.count(i) for i in range(j+1)) for j in range(g)]
        assert transport(d, start, end) == F(sum(prefix)-g*min(prefix), len(start))
        assert (transport(d, start, end)+transport(d, end, start)
                == F(g*(max(prefix)-min(prefix)), len(start)))
        # Primal and dual tangent certificates for both directions at every time.
        for t in range(1, g):
            for source, length in ((0, t), (t, g-t)):
                phi = [g*min((i-source) % g, length) for i in range(g)]
                flux = [int((i-source) % g < length) for i in range(g)]
                inc = [flux[i-1]-flux[i] for i in range(g)]
                assert inc == [int(i == (source+length) % g)-int(i == source) for i in range(g)]
                primal = g*sum(x*x for x in flux)
                dual = 2*sum(x*y for x, y in zip(inc, phi))-sum(
                    F(max(0, phi[(i+1) % g]-phi[i])**2, g) for i in range(g))
                assert dual == primal == g*length
        if q <= 8:
            substitution_transport(q)


def entropy_tests():
    for q in range(2, 13):
        k, n = q+1, 2*q*(q+1)+2
        steps = (1, 2, 2*k)
        offsets = [2*i for i in range(q)]+[2*k]
        assert q*max(steps) < n
        assert set(offsets) <= {0, 2*k} | {2*i for i in range(1, q)}
        counts = Counter((i+j) % n for i in offsets for j in steps)
        assert counts[0] == 0 and max(counts.values()) == 2
        assert [prod(counts[(i+j) % n] for i in offsets) for j in steps] == [1, 2, 2]
        # Exponentiated entropy at zero leakage. Rational price bound at epsilon.
        assert k**k > 2*q**k
        B = factorial(n+1)*q**(n+1)
        eps = F(1, 16*B*k)
        assert 2*k <= B and 2*B*eps == F(1, 8*k) < F(1, 4*k)
        assert 2*(1-eps)*q > k
        assert all((i+1) % n in range(0, n, 2) for i in range(1, n, 2))
        # Directed KR witness for W = epsilon: phi(even)=1, phi(odd)=0.
        phi = [int(i % 2 == 0) for i in range(n)]
        assert max(phi[(i+j) % n]-phi[i] for i in range(n) for j in steps) == 1
        assert sum(phi[i]-((1-eps)*phi[i]+eps*phi[i+1])
                   for i in range(0, n, 2))*F(2, n) == eps
        # Check the actual posterior masses after perturbation, in scaled units.
        extra = Counter((1+j) % n for j in steps)
        for y, count in counts.items():
            new_mass = (1-eps)*count/k+eps*extra[y]
            assert 0 < new_mass <= (1+k*eps)*count/k
        for width in (1, 2, q+1):
            for excess in (0, q):
                N = q*width+1+excess
                destinations = [(t*width+j) % N for t in range(q)
                                for j in range(1, width+1)]
                assert sorted(destinations) == list(range(1, q*width+1))
                if excess:
                    assert q*(q-1)*width < (q-1)*(N-1)


def cyclic_equalizers(labels, q):
    n = len(labels)
    matrix = [[q*int(j == (i+1) % n)+int(i == j)*labels[i] for j in range(n)]
              for i in range(n)]
    x = solve(matrix, [1]*n)
    y = solve(transpose(matrix), [1]*n)
    z = sum(x)
    assert z == sum(y) and min(x+y) > 0
    series = sum(F((-1)**k, q**(k+1)) *
                 sum(prod(labels[(i+j) % n] for j in range(k)) for i in range(n))
                 for k in range(n))
    assert z == series/(1-F((-1)**n, q**n)*prod(labels))
    return z, [a/z for a in x], [a/z for a in y]


def distance_profiles(d):
    return sorted((tuple(sorted(a)), tuple(sorted(b))) for a, b in zip(d, transpose(d)))


def blindness_tests():
    for q in range(2, 9):
        g, length = q+1, q+2
        # r_0 = g gives two equal-sized types and a quadratic scaling system.
        core = [(i, (i+1) % g) for i in range(g)]
        H = graph(2*g, core+[(i, j) for i in range(g, 2*g) for j in range(g)])
        HR = transpose(H)
        laws = [[F(1, g)]*g+[F(0)]*g, [F(0)]*g+[F(1, g)]*g]
        game(score(H, q), laws[0], laws[0], 1)
        game(score(HR, q), laws[1], laws[1], F(1, g))
        first = lex(cayley(g), [H]*g)
        reverse = transpose(first)
        d = strong_free(first, q)
        assert strong_free(reverse, q) == transpose(d)
        assert max(map(max, d)) == g
        assert min(map(sum, first)) == 2*g+1 and min(map(sum, reverse)) == 2*g
        for bit, a in enumerate((first, reverse)):
            law = [w/g for w in laws[bit]]*g
            game(score(a, q), law, law, (q+F(1, g**bit))/g)
        # (6): K_i+qJ, rotation symmetry, block normalization after transposing.
        beta = q*g
        alpha, delta = beta+q+1, beta+1
        Quad.D = F(delta, 2*alpha)
        root = Quad(0, 1)
        b = [root]*g+[Quad(1)]*g
        u = [(alpha*root+beta).inv()]*g+[(2*beta*root+delta).inv()]*g
        ki = [[x+q for x in row] for row in score(H, q)]
        diag = scaled(ki, u, b)
        s = sum(b)/sum(u)
        br, ur = [s*x for x in u], [x/s for x in b]
        assert sum(br) == sum(b) and sum(ur) == sum(u)
        assert scaled(transpose(ki), ur, br) == diag
        data = []
        for marked in ({0, 1}, {0, 2}):
            bits = [int(i not in marked) for i in range(length)]
            labels = [F(1, g**bit) for bit in bits]
            z, x, y = cyclic_equalizers(labels, q)
            a = lex(cayley(length), [HR if bit else H for bit in bits])
            d = strong_free(a, q)
            assert max(map(max, d)) == length
            m = score(a, q)
            full_x = [w*t for w, bit in zip(x, bits) for t in laws[bit]]
            full_y = [w*t for w, bit in zip(y, bits) for t in laws[bit]]
            game(m, full_x, full_y, 1/z)
            full_u = [w for bit in bits for w in (ur if bit else u)]
            full_b = [w for bit in bits for w in (br if bit else b)]
            assert scaled(m, full_u, full_b) == diag*length
            data.append((z, distance_profiles(d)))
        b0 = F(1, g)
        diff = (1-b0)**2/q**3 * sum((-b0/q)**j for j in range(length-3))
        diff /= 1-F((-1)**length, q**length)*b0**(length-2)
        assert data[0][0]-data[1][0] == diff > 0 and data[0][1] == data[1][1]
        # Coefficients for each child at enough integer evaluations to certify
        # polynomial equality (degree <= 2g). Formula (8) then applies for all t.
        if g <= 5:
            for t in range(2*g+1):
                assert rook(score(H, t)) == rook(score(HR, t))


def entropy_power(values):
    return prod(x**x for x in values if x)


def bridge_tests():
    """Check (7) after exponentiation on integer-mass, prescribed bridges."""
    for q in range(2, 8):
        g = q+1
        # Invert the cycle bridge marginals for a nonconstant positive table.
        loops = [(i+1)*(g-i) for i in range(g)]
        forward = [q*(i+1)*(g-(i+1) % g) for i in range(g)]
        r = [x+y for x, y in zip(loops, forward)]
        c = [x+forward[i-1] for i, x in enumerate(loops)]
        shifts = [sum(r[:i+1])-sum(c[:i+1]) for i in range(g)]
        z = forward[-1]
        assert max(-s for s in shifts) < z < min(x-s for x, s in zip(r, shifts))
        assert [z+s for s in shifts] == forward
        assert prod(forward) == q**g*prod(loops)
        # Unequal tight classes. The consistency polynomial has a unique
        # root in (0,1). Compare cleared products at g+1 distinct rationals
        # to certify the entire degree-g polynomial identity.
        sizes = [g]+[1]*(g-1)
        def polynomial(w):
            return w**g-q**g*prod(n-w for n in sizes)
        assert polynomial(0) < 0 < polynomial(1)
        for j in range(g+1):
            w = F(j+1, g+2)
            alpha = [(n-w)/(n*n) for n in sizes]
            cross = [w/(q*n*sizes[(i+1) % g]) for i, n in enumerate(sizes)]
            assert all(n*alpha[i]+q*cross[i]*sizes[(i+1) % g] == 1
                       and n*alpha[i]+q*cross[i-1]*sizes[i-1] == 1
                       for i, n in enumerate(sizes))
            assert (prod(cross)-prod(alpha))*q**g*prod(sizes)**2 == polynomial(w)
        base = cayley(g)
        cells = [[[0, 1], [0, 0]] if i % 2 else [[0, 0], [0, 0]] for i in range(g)]
        k = score(lex(base, cells), q)
        u = [1+(i % 3) for i in range(2*g)]
        b = [1+((i+1) % 2) for i in range(2*g)]
        plan = [[u[i]*x*b[j] for j, x in enumerate(row)] for i, row in enumerate(k)]
        r, c = list(map(sum, plan)), list(map(sum, transpose(plan)))
        direct = prod(a**x for a, x in zip(u, r))*prod(a**x for a, x in zip(b, c))
        split = F(1)
        for i in range(g):
            rows = [2*i, 2*i+1]
            cols = [2*((i+1) % g)+j for j in range(2)]
            split *= prod((u[x]*b[y])**plan[x][y] for x in rows for y in rows)
            rho = [sum(plan[x][y] for y in cols) for x in rows]
            sigma = [sum(plan[x][y] for x in rows) for y in cols]
            total = sum(rho)
            assert total == sum(sigma)
            assert all(plan[x][y]*total == rho[s]*sigma[t] for s, x in enumerate(rows)
                       for t, y in enumerate(cols))
            split *= F(total, q)**total * F(entropy_power(rho)*entropy_power(sigma),
                                          total**(2*total))
        assert split == direct
        # (18) at the uniform DS optimizer on a tight cycle: both losses vanish.
        cyc = score(cayley(g), q)
        joint = [[F(x, g*g) for x in row] for row in cyc]
        assert set(map(sum, joint)) == set(map(sum, transpose(joint))) == {F(1, g)}
        assert all(joint[i][j]*g*g == x for i, row in enumerate(cyc) for j, x in enumerate(row))


def main():
    tests = (support_tests, regular_tests, scaling_tests, bridge_tests, transport_tests,
             entropy_tests, blindness_tests)
    for test in tests:
        test()
        print("PASS", test.__name__)
    # Linux ru_maxrss is reported in KiB. The external timed run also measures RSS.
    peak = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    if sys.platform.startswith("linux"):
        assert peak*1024 < 600_000_000
        print("Peak RSS (KiB)", peak)
    print("PASS all exact finite checks for DATG 28")


if __name__ == "__main__":
    main()

