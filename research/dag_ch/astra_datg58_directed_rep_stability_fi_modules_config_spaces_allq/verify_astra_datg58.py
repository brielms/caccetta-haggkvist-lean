#!/usr/bin/env python3
"""Finite checks for DATG 58. All vector spaces are over Q."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import cache
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb, factorial, prod


def interval(q, d):
    n = q * d + 1
    return {x: {(x + j) % n for j in range(1, d + 1)} for x in range(n)}


def substitute(base, graphs):
    return {(x, u): {(x, v) for v in graphs[x][u]} |
            {(y, v) for y in base[x] for v in graphs[y]}
            for x in base for u in graphs[x]}


def expand(base, sizes):
    return substitute(base, {x: {u: set() for u in range(sizes[x])} for x in base})


def invsign(word):
    return (-1) ** sum(a > b for a, b in combinations(word, 2))


def reduce_column(col, pivots, wanted=None):
    coeff = 0
    while col:
        i = min(col)
        if i not in pivots:
            break
        mult = col[i]
        if i == wanted:
            coeff = mult
        for j, val in pivots[i].items():
            rem = col.get(j, 0) - mult * val
            if rem:
                col[j] = rem
            else:
                col.pop(j, None)
    return coeff


def image_trace(columns, act):
    """Echelon coordinates of a signed permutation on a column space."""
    pivots = {}
    for col in columns:
        reduce_column(col, pivots)
        if col:
            i = min(col)
            lead = col[i]
            if lead != 1:
                col = {j: F(val, lead) for j, val in col.items()}
            pivots[i] = col
    if act is None:
        return len(pivots)
    tr = 0
    for i, vec in pivots.items():
        col = {}
        for j, val in vec.items():
            sign, k = act(j)
            col[k] = sign * val
        tr += reduce_column(col, pivots, i)
        assert not col
    return tr


def words(graph, kind, top):
    if kind == "nerve":
        hoods = [sorted(x for x in graph if y in graph[x]) for y in graph]
        return [{s for h in hoods for s in combinations(h, i + 1)} for i in range(top + 1)]
    levels = [{(x,) for x in graph}]
    for _ in range(top):
        levels.append({p + (y,) for p in levels[-1] for y in graph[p[-1]]
                       if kind == "path" or all(y in graph[x] for x in p)})
    return levels


def chain_traces(levels, perm=None, marked=False, nerve=False):
    """Compute tr(Omega), tr(H) using full and forbidden boundary images."""
    def act(p):
        r = tuple(perm[x] for x in p)
        return (invsign(r), tuple(sorted(r))) if nerve else (1, r)

    total, full, bad = [], [], []
    for i, level in enumerate(levels):
        total.append(len(level) if perm is None else
                     sum(s for p in level for s, r in [act(p)] if p == r))
        cols, illegal = [], []
        if i:
            for p in level:
                c = {}
                for j, x in enumerate(p):
                    if marked and x[1]:
                        continue
                    f = p[:j] + p[j + 1:]
                    c[f] = c.get(f, 0) + (-1) ** j
                c = {f: a for f, a in c.items() if a}
                cols.append(c)
                illegal.append({f: a for f, a in c.items() if f not in levels[i - 1]})
        full.append(image_trace(cols, act if perm else None))
        bad.append(image_trace(illegal, act if perm else None))
    return [(total[i] - bad[i], total[i] - full[i] - full[i + 1] + bad[i + 1])
            for i in range(len(total) - 1)]


def marked_polynomial(graph, kind, top):
    """Work at base size only, with one formal contrast per marked letter."""
    base = words(graph, kind, top + 1)
    groups = defaultdict(lambda: [set() for _ in base])
    for i, level in enumerate(base):
        for p in level:
            for mask in product((0, 1), repeat=i + 1):
                tag = tuple(x for x, bit in zip(p, mask) if bit)
                groups[tag][i].add(tuple(zip(p, mask)))
    return {tag: chain_traces(levels, marked=True) for tag, levels in groups.items()}


def evaluate_marks(polys, fixed, top):
    values = [[0, 0] for _ in range(top + 1)]
    for tag, levels in polys.items():
        mult = prod(fixed[x] - 1 for x in tag)
        for v, (a, b) in zip(values, levels):
            v[0] += mult * a
            v[1] += mult * b
    return list(map(tuple, values))


def direct_characters():
    count = 0
    for q in (2, 3, 5):
        for d in (1, 2):
            graph = interval(q, d)
            n = len(graph)
            for kind in ("flag", "path", "nerve"):
                top = 2
                base = words(graph, kind, top + 1)
                base_h = [h for _, h in chain_traces(base)]
                assert base_h == ([n, 0, 0] if d == 1 and kind == "nerve" else [1, 1, 0])
                if kind != "nerve":
                    polys = marked_polynomial(graph, kind, top)
                for sizes in ([2] * n, [1 + (x % 2) for x in range(n)]):
                    enlarged = expand(graph, sizes)
                    levels = words(enlarged, kind, top + 1)
                    for mask in (0, 1, 2):
                        switch = [int(s == 2 and (mask == 1 or (mask == 2 and x % 3 != 0)))
                                  for x, s in enumerate(sizes)]
                        perm = {(x, i): (x, i ^ switch[x]) for x, i in enlarged}
                        fixed = [s - 2 * b for s, b in zip(sizes, switch)]
                        actual = chain_traces(levels, perm, nerve=kind == "nerve")
                        if kind != "nerve":
                            assert actual == evaluate_marks(polys, fixed, top)
                        expected = base_h.copy()
                        if kind == "flag":
                            for x in graph:
                                expected[d] += prod(fixed[(x + j) % n] - 1 for j in range(d))
                                expected[d] += prod(fixed[(x + j) % n] - 1 for j in range(d + 1))
                        if kind == "path" and len(set(fixed)) == 1:
                            m = fixed[0]
                            assert [a for a, _ in actual] == [n*m, n*d*m*m, n*d*m*m*(d*m-1)]
                        assert [h for _, h in actual] == expected
                        count += 1
    # A diamond, a transitive graph with nonzero marked H_2, and a fork.
    for graph in ({0: {1, 2}, 1: {3}, 2: {3}, 3: set()},
                  {0: {1, 2}, 1: {2}, 2: set()}, {0: {1, 2}, 1: set(), 2: set()}):
        for kind in ("path", "flag"):
            polys = marked_polynomial(graph, kind, 2)
            blown = expand(graph, [2] * len(graph))
            for bits in product((0, 1), repeat=len(graph)):
                perm = {(x, i): (x, i ^ bits[x]) for x, i in blown}
                levels = words(blown, kind, 3)
                assert chain_traces(levels, perm) == evaluate_marks(
                    polys, [2 - 2 * b for b in bits], 2)
                count += 1
    print("Direct chain and homology character comparisons:", count)


@cache
def partitions(m, bound=None):
    if m == 0:
        return ((),)
    return tuple((j,) + tail for j in range(1, min(m, bound or m) + 1)
                 for tail in partitions(m - j, j))


def zpart(nu):
    return prod(j ** c * factorial(c) for j, c in Counter(nu).items())


@cache
def young(lam, nu):
    """Coefficient of the alternating monomial in Vandermonde times p_nu."""
    if not nu:
        return int(not lam)
    a = tuple(x + len(lam) - 1 - i for i, x in enumerate(lam))
    val = 0
    for i in range(len(a)):
        b = a[:i] + (a[i] - nu[0],) + a[i + 1:]
        if min(b) < 0 or len(set(b)) < len(b):
            continue
        shape = tuple(x - len(b) + j + 1 for j, x in enumerate(sorted(b, reverse=True)))
        val += invsign(b[::-1]) * young(tuple(x for x in shape if x), nu[1:])
    return val


def decompose(m, trace):
    coef = {nu: F(trace(nu), zpart(nu)) for nu in partitions(m)}
    mult = {lam: sum(c * young(lam, nu) for nu, c in coef.items()) for lam in partitions(m)}
    assert all(c >= 0 and c.denominator == 1 for c in mult.values())
    for nu in coef:
        assert sum(c * young(lam, nu) for lam, c in mult.items()) == trace(nu)
    return {lam[1:]: int(c) for lam, c in mult.items() if c}


def check_young():
    for q in (2, 5, 9):
        for d in (1, 2, 3):
            n = q * d + 1
            for kind in ("flag", "omega", "squarefree"):
                a = d + 1

                def trace(nu):
                    x = nu.count(1)
                    if kind == "flag":
                        return (d == 1) + n * x * (x - 1) ** d
                    if kind == "omega":
                        return n * d * x * x * (d * x - 1) ** (d - 1)
                    poly = [1] + [0] * a
                    for j in nu:
                        for i in range(a, j - 1, -1):
                            poly[i] += poly[i - j]
                    return poly[a]

                tables = {m: decompose(m, trace) for m in range(1, 2 * a + 3)}
                assert tables[2*a] == tables[2*a + 1] == tables[2*a + 2]
                assert (a,) in tables[2*a] and (a,) not in tables[2*a - 1]
                if kind == "flag" and d == 1:
                    assert tables[4] == {(): n+1, (1,): 2*n, (2,): n, (1, 1): n}
    print("Young decompositions and sharp onsets through S_10 checked")


def cycle_type(perm):
    seen, sizes = set(), []
    for x in range(len(perm)):
        if x not in seen:
            j = x
            size = 0
            while j not in seen:
                seen.add(j)
                j = perm[j]
                size += 1
            sizes.append(size)
    return tuple(sorted(sizes, reverse=True))


def check_plethysm():
    # Average the trace on the full binary set of an imprimitive action.
    for b, h in ((2, 2), (2, 3), (3, 2)):
        direct, pleth = Counter(), Counter()
        for outer in permutations(range(b)):
            for inner in product(permutations(range(h)), repeat=b):
                perm = tuple(h * outer[i] + inner[i][j] for i in range(b) for j in range(h))
                typ = cycle_type(perm)
                direct[typ] += F(2 ** len(typ), factorial(b) * factorial(h) ** b)
        for nu in partitions(b):
            for inners in product(partitions(h), repeat=len(nu)):
                typ = tuple(sorted((r * j for r, mu in zip(nu, inners) for j in mu), reverse=True))
                pleth[typ] += F(2 ** len(typ), zpart(nu) * prod(map(zpart, inners)))
        assert direct == pleth
    for q in (2, 3, 5):
        # Non-independent marked runs with nontrivial child permutation.
        base = interval(q, 1)
        fiber = {0: {1, 2}, 1: set(), 2: set()}
        larger = substitute(base, {x: fiber for x in base})
        for kind in ("path", "flag"):
            marked = marked_polynomial(base, kind, 2)
            for perm in ({0: 0, 1: 1, 2: 2}, {0: 0, 1: 2, 2: 1}):
                inside = chain_traces(words(fiber, kind, 3), perm)
                actual = chain_traces(words(larger, kind, 3),
                                      {(x, i): (x, perm[i]) for x, i in larger})
                for mode in (0, 1):
                    r = [pair[mode] - (i == 0) for i, pair in enumerate(inside)]
                    predicted = [0] * 3
                    for tag, levels in marked.items():
                        coef = [pair[mode] for pair in levels]
                        for _ in tag:
                            coef = [sum(coef[j] * r[i-j] for j in range(i+1)) for i in range(3)]
                        predicted = [x + y for x, y in zip(predicted, coef)]
                    assert predicted == [pair[mode] for pair in actual]
    print("Marked substitution and wreath plethysm checked")


def weak(total, length):
    if length == 1:
        yield (total,)
        return
    for a in range(total + 1):
        for rest in weak(total - a, length - 1):
            yield (a,) + rest


def score_trace(out, perm, level, mass):
    verts = tuple(out)
    inc = {v: [u for u in verts if v in out[u]] for v in verts}
    count = 0
    for units in combinations_with_replacement(verts, mass):
        z = Counter(units)
        if all(z[v] == z[perm[v]] and z[v] + level[0] * sum(z[u] for u in inc[v]) <= level[1]
               for v in verts):
            count += 1
    return count


@cache
def capped(typ, bound, size):
    if bound < 0:
        return 0
    values = [1] + [0] * size
    for j in typ:
        values = [sum(values[i - j * a] for a in range(min(i // j, bound) + 1))
                  for i in range(size + 1)]
    return values[size]


def check_scores():
    tests = 0
    for q in (2, 3, 5):
        for base in (interval(q, 1), {0: {1, 2}, 1: {2}, 2: set()}):
            for nonempty in (0, 1):
                children = {i: ({0: {1}, 1: set()} if nonempty and i == 0 else {0: set(), 1: set()})
                            for i in base}
                big = substitute(base, children)
                for switch in (set(), {1}, set(base) - {0}):
                    perm = {(i, x): (i, x ^ (i in switch)) for i, x in big}
                    for L in (q, q + 1, 2*q + 1):
                        for h in range(5):
                            total = 0
                            for y in weak(h, len(base)):
                                num = 1
                                for i in base:
                                    cap = L - q * sum(y[j] for j in base if i in base[j])
                                    if nonempty and i == 0:
                                        num *= score_trace(children[i], {0: 0, 1: 1}, (q, cap), y[i])
                                    else:
                                        num *= capped((2,) if i in switch else (1, 1), cap, y[i])
                                total += num
                            assert total == score_trace(big, perm, (q, L), h)
                            tests += 1
        # Multicolour full-cycle trace, computed directly on q clones.
        for graph in (interval(q, 1), {0: {1}, 1: set()}):
            big = expand(graph, [q] * len(graph))
            for L in (q, q*q, q*q+1):
                for mass in (0, 1, 2):
                    predicted = sum(all(z[i] + q*q*sum(z[j] for j in graph if i in graph[j]) <= L
                                        for i in graph) for z in weak(mass, len(graph)))
                    actual = 0
                    for z in weak(mass, len(graph)):
                        values = {(i, j): z[i] for i, j in big}
                        assert all(values[i, j] == values[i, (j+1) % q] for i, j in big)
                        actual += all(values[v] + q*sum(values[u] for u in big if v in big[u]) <= L
                                      for v in big)
                    assert predicted == actual
    print("Score-cone Hilbert traces:", tests, "plus full-cycle checks")


def repair(q, out, y, L, defect):
    inc = opposite_graph(out)
    n = len(y)
    assert n > q and max(y) * q <= L
    loads = [y[j] + q * sum(y[i] for i in inc[j]) for j in range(n)]
    assert all(loads[j] <= L + defect[j] for j in out)
    h = sum(y)
    dec = sorted(defect, reverse=True)
    delta = F(sum(dec[:q]), q)
    for tau in (dec[q], dec[q-1], F(dec[q] + dec[q-1], 2)):
        cost = tau + sum(F(max(0, x-tau), q) for x in dec)
        assert cost == delta
        drop = [F(0)] * n
        for j in out:
            if loads[j] > L + tau:
                mass = sum(y[i] for i in inc[j])
                rate = F(loads[j] - L - tau, q * mass)
                assert 0 < rate < 1
                for i in inc[j]:
                    drop[i] = max(drop[i], rate * y[i])
        z = [x - a for x, a in zip(y, drop)]
        assert sum(z) >= h - delta + tau
        assert all(z[i] >= 0 and bool(z[i]) == bool(y[i]) for i in out)
        assert max(z[j] + q*sum(z[i] for i in inc[j]) for j in out) <= L + tau
    return h - L - delta


def check_repair():
    for q in range(2, 12):
        rim = interval(q, 1)
        assert repair(q, rim, [q] * (q+1), q*q+1, [q-1] * (q+1)) == 0
        n = q + 2
        out = {i: {(i + 1) % n} for i in range(n)}
        out[0].add(n)
        out[n] = {1}
        inc = cert_incoming(q, out)
        b = 2*q + 1
        u = (q-1)*b + 2
        weights = [u+b] + [u]*(n-1) + [0]
        y = [q*x for x in weights]
        defect = [(q-1)*x for x in weights]
        L = max(weights[j] + q*sum(y[i] for i in inc[j]) for j in out)
        assert L == q*q*(u+b) + u and sum(y) < L + max(defect)
        assert repair(q, out, y, L, defect) == F(q+1, q)
        if q <= 5:
            for t in range(1, 6):
                for z in weak(t, q+1):
                    y = [q*x for x in z]
                    L = max(z[j] + q*y[j-1] for j in rim)
                    assert repair(q, rim, y, L, [(q-1)*x for x in z]) <= 0
    print("Top-q correction, sharp cycles and 10 irregular prime ears checked")


def koszul_basis(kind, S, T, g):
    """Integral bases in ambient permutation coordinates, with literal inclusions."""
    if kind == "constant+":
        if S:
            yield {(): 1}
    elif kind == "free1":
        for a in S:
            yield {(a,): 1}
    elif kind == "free2":
        for a, b in permutations(S, 2):
            yield {(a, b): 1}
    elif kind == "augmentation":
        for a in S[1:]:
            yield {(a,): 1, (S[0],): -1}
    elif kind in ("tensor", "external"):
        if kind == "tensor":
            T = S
        for a, b in product(S[1:], T[1:]):
            x, y = S[0], T[0]
            yield {(a, b): 1, (a, y): -1, (x, b): -1, (x, y): 1}
    else:
        assert kind == "rim"
        if S:
            t = S[0]
            yield {(i, t, t): 1 for i in range(g)}
            for i in range(g):
                j = (i - 1) % g
                for a in S[1:]:
                    yield {(j, t, a): 1, (j, t, t): -1, (i, a, t): 1, (i, t, t): -1}
                for a, b in product(S[1:], repeat=2):
                    yield {(i, a, b): 1, (i, a, t): -1, (i, t, b): -1, (i, t, t): 1}


def koszul_table(kind, n, m=0, g=0):
    """Rank each subset differential over Q by sparse fraction-free reduction."""
    size = n + m
    dims, ranks = [0] * (size + 1), [0] * (size + 2)
    for i in range(size + 1):
        pivots = {}
        for deleted in combinations(range(size), i):
            S = tuple(j for j in range(n) if j not in deleted)
            T = tuple(j for j in range(n, size) if j not in deleted)
            faces = [(deleted[:j] + deleted[j + 1:], (-1) ** j) for j in range(i)]
            for basis in koszul_basis(kind, S, T, g):
                dims[i] += 1
                col = {(face, key): s * val for face, s in faces for key, val in basis.items()}
                while col:
                    p = min(col)
                    if p not in pivots:
                        pivots[p] = col
                        break
                    other = pivots[p]
                    a, b = other[p], col[p]
                    if a != 1:
                        col = {u: a * v for u, v in col.items()}
                    for u, v in other.items():
                        c = col.get(u, 0) - b * v
                        if c:
                            col[u] = c
                        else:
                            col.pop(u, None)
        ranks[i] = len(pivots)
    h = [d - ranks[i] - ranks[i + 1] for i, d in enumerate(dims)]
    assert min(h) >= 0
    return {i: x for i, x in enumerate(h) if x}


def check_koszul():
    # Initial H_0 dimensions, start n of the tail H_{n-start}, t_0, t_1, reg.
    specs = [
        ("constant+", 0, {}, 1, (1, 2, 1)),
        ("free1", 0, {1: 1}, None, (1, -1, 1)),
        ("free2", 0, {2: 2}, None, (2, -1, 2)),
        ("augmentation", 0, {}, 2, (2, 3, 2)),
        ("tensor", 0, {2: 1}, 3, (3, 4, 3)),
    ]
    for q in (2, 5, 8):
        g = q + 1
        specs.append(("rim", g, {1: 1, 2: 2 * g - 1}, 3, (3, 4, 3)))
    for kind, g, initial, start, expected in specs:
        support = []
        for n in range(6):
            h = koszul_table(kind, n, g=g)
            target = {0: initial[n]} if n in initial else {}
            if start is not None and n >= start:
                target[n - start] = 1
            assert h == target, (kind, n, h)
            support.extend((n, i) for i in h)
        t = tuple(max((n for n, i in support if i == j), default=-1) for j in (0, 1))
        assert (*t, max(n - i for n, i in support)) == expected
    support = []
    for n, m in product(range(5), repeat=2):
        h = koszul_table("external", n, m)
        assert h == ({n + m - 4: 1} if min(n, m) >= 2 else {})
        support.extend((n + m, i) for i in h)
    assert [max(n for n, i in support if i == j) for j in (0, 1)] == [4, 5]
    assert max(n - i for n, i in support) == 4
    print("Koszul: 48 single-size and 25 two-colour homology tables")


def oi_map(q, target, indices):
    """Image of *, followed by q blocks in cyclic order. Indices start at 1."""
    return (0,) + tuple(a * target + i for a in range(q) for i in indices)


def oi_minimum(q, d, units):
    n = q * d + 1
    mass = [0] * n
    for v in units:
        mass[v] += 1
    window = sum(mass[1:d + 1])
    low = q * len(units)
    for x in range(n):
        low = min(low, mass[x] + q * window)
        window += mass[(x + d + 1) % n] - mass[(x + 1) % n]
    return low


def oi_insertions(q, d, units):
    return [oi_minimum(q, d + 1, [image[v] for v in units])
            for image in (oi_map(q, d + 1, keep)
                          for keep in combinations(range(1, d + 2), d))]


def oi_path_tests(q):
    # Generate simple paths independently of the cyclic gap criterion.
    for k in range(1, 4):
        patterns = Counter()
        for d in range(13 // q + 1):
            n = q * d + 1
            paths = {(x, 1 << x) for x in range(n)}
            for _ in range(k):
                paths = {(y, mask | (1 << y)) for x, mask in paths
                         for r in range(1, d + 1) for y in [(x + r) % n] if not mask & (1 << y)}
            bad = bytearray(1 << n)
            for _, mask in paths:
                bad[mask] = 1
            counts = Counter()
            for mask in range(1 << n):
                if bad[mask]:
                    for x in range(n):
                        bad[mask | (1 << x)] = 1
                    continue
                size = mask.bit_count()
                assert size <= (q - 1) * k
                counts[size] += 1
                if len({(v - 1) % d for v in range(1, n) if mask >> v & 1}) == d:
                    patterns[d, size] += 1
            assert all(counts[j] == sum(comb(d, s) * patterns[s, j] for s in range(d + 1))
                       for j in range(n + 1))
        d = (q - 1) * k
        witness = [a * d + a * k + i for a in range(q - 1) for i in range(1, k + 1)]
        assert len({(v - 1) % d for v in witness}) == d
        assert all((y - x) % (q * d + 1) > d
                   for i, x in enumerate(witness) for j, y in enumerate(witness)
                   if i // k != j // k)


def oi_score_tests(q, t, stop):
    patterns = Counter()
    for d in range(stop + 1):
        direct = Counter()
        for units in combinations_with_replacement(range(q * d + 1), t):
            m = oi_minimum(q, d, units)
            direct.update(range(1, m + 1))
            if not m or len({(v - 1) % d for v in units if v}) != d:
                continue
            extra = oi_insertions(q, d, units)
            for b in range(1, m + 1):
                g = sum(value >= b for value in extra)
                patterns[b, d, g] += 1
                r = (b + q - 1) // q
                if t < q * r or (t == q * r and b != t - q + 1):
                    assert g == 0
                elif t == q * r:
                    assert g <= r + 1
        predicted = Counter()
        resolution = Counter()
        for (b, s, g), mult in patterns.items():
            predicted[b] += mult * (comb(d - s + g - 1, g - 1) if g else int(d == s))
            f = s + 1 - g
            resolution[b] += mult * sum(
                (-1) ** i * comb(d, s + i) * (comb(f + i - 1, i) if f else int(i == 0))
                for i in range(d - s + 1))
        assert direct == predicted == resolution


def check_ordered():
    for q in range(2, 7):
        for e in range(6):
            for d in range(e + 1):
                for keep in combinations(range(1, e + 1), d):
                    image = oi_map(q, e, keep)
                    assert all((0 < (y - x) % (q * d + 1) <= d) ==
                               (0 < (b - a) % (q * e + 1) <= e)
                               for x, a in enumerate(image) for y, b in enumerate(image))
        oi_path_tests(q)
        for r in range(1, 4):
            full = range(1, q * r + 1)
            assert min(oi_insertions(q, r, full)) == q * (r - 1) + 1
            h = q * r + 1
            for t in (h, h + 2):
                d = 2 * h
                units = [1 + v * 2 * q for v in range(h)] + [2, 4][:t - h]
                labels = sorted({(v - 1) % d for v in units})
                assert len(labels) == t
                pattern = [(v - 1) // d * t + 1 + labels.index((v - 1) % d) for v in units]
                assert min(oi_insertions(q, t, pattern)) >= q * r
    for q, stop in ((2, 5), (3, 4), (4, 3)):
        for t in range(1, max(q + 2, 5)):
            oi_score_tests(q, t, stop)
    print("OI intervals, simple-path ideals, score gaps and resolutions checked")


def oi_rank(columns):
    """Sparse fraction-free elimination with no division."""
    pivots = {}
    for col in columns:
        while col:
            p = min(col)
            if p not in pivots:
                pivots[p] = col
                break
            other = pivots[p]
            u, v = other[p], col[p]
            if u != 1:
                col = {x: a * u for x, a in col.items()}
            for x, a in other.items():
                new = col.get(x, 0) - v * a
                if new:
                    col[x] = new
                else:
                    col.pop(x, None)
    return len(pivots)


def oi_magnitude(q, d, length):
    """One starting vertex, all endpoints. Record steps by positive displacements."""
    n = q * d + 1
    cost = [0] + [(a + d - 1) // d for a in range(1, n)]
    groups = [[] for _ in range(length + 1)]

    def visit(path, left):
        if not left:
            groups[len(path)].append(path)
            return
        for a in range(1, min(n, left * d + 1)):
            visit(path + (a,), left - cost[a])

    def boundary(path):
        col = {}
        for i, (a, b) in enumerate(zip(path, path[1:])):
            c = (a + b) % n
            if cost[c] == cost[a] + cost[b]:
                col[path[:i] + (c,) + path[i + 2:]] = (-1) ** i
        if len(path) == 3 and sum(path) >= n:
            assert len(col) == 2 and sum(col.values()) == 0
        return col

    visit((), length)
    ranks = [oi_rank(map(boundary, group)) for group in groups] + [0]
    betti = [len(group) - ranks[i] - ranks[i + 1] for i, group in enumerate(groups)]
    expected = [0] * (length + 1)
    expected[length] = d * (d - 1) ** (length - 1)
    if length == q + 1:
        expected[2] = d
        assert all((d, (q - 1) * d + b) in groups[2] for b in range(1, d + 1))
    assert betti == expected


def oi_endpoint_koszul(q, size):
    """Deletion homology of the winding endpoint representation."""
    dims, ranks = [], []
    for i in range(size + 1):
        d = size - i
        dims.append(comb(size, i) * (q * d + 1) * d)

        def columns():
            for removed in combinations(range(1, size + 1), i):
                keep = [v for v in range(1, size + 1) if v not in removed]
                image = oi_map(q, size, keep)
                faces = [(removed[:a] + removed[a + 1:], (-1) ** a) for a in range(i)]
                for x in range(q * d + 1):
                    for jump in range(d):
                        u, v = image[x], image[(x + jump) % (q * d + 1)]
                        assert (v - u) % (q * size + 1) < size
                        yield {(face, u, v): sign for face, sign in faces}

        ranks.append(oi_rank(columns()))
    ranks.append(0)
    for i, dim in enumerate(dims):
        wanted = {1: 1, 2: 2, 3: 1}.get(size - i, 0)
        if i == 0:
            wanted += {1: q, 2: 2 * q - 1}.get(size, 0)
        assert dim - ranks[i] - ranks[i + 1] == wanted


def check_transition():
    for q in range(2, 5):
        for d in (1, 2):
            for length in range(1, q + 2):
                oi_magnitude(q, d, length)
        for size in range(q + 4):
            oi_endpoint_koszul(q, size)
    print("Interval magnitude groups and winding endpoint syzygies checked")


def cert_shadows(n, a, bad):
    """Lower bounds for a largest set avoiding the forbidden (a+1)-tuples."""
    if not bad:
        return (), (n,)
    sizes = tuple(len({s for edge in bad for s in combinations(sorted(edge), j)})
                  for j in range(1, a + 2))
    return sizes, tuple(n - (f - comb(a, j)) // comb(a, j - 1)
                        for j, f in enumerate(sizes, 1))


def cert_hypergraphs():
    # Independently determine every maximum set, including the uniqueness case.
    for a in range(1, 5):
        vertices = range(5)
        edges = [frozenset(e) for e in combinations(vertices, a + 1)]
        sets = [frozenset(s) for k in range(6) for s in combinations(vertices, k)]
        for mask in range(1, 1 << len(edges)):
            bad = [e for i, e in enumerate(edges) if (mask >> i) & 1]
            maxima = [s for s in sets if not any(e <= s for e in bad)]
            m = len(maxima[-1])
            sizes, lower = cert_shadows(5, a, bad)
            assert max(lower) <= m
            if len(maxima[-2]) != m:
                for j, f in enumerate(sizes, 1):
                    per = comb(a, j - 1) + (comb(a - 1, j - 2) if j > 1 else 0)
                    assert f >= (5 - m) * per + comb(a, j) + comb(a - 1, j - 1)


def cert_incoming(q, out):
    """Check strong connectivity, girth, primeness and irregularity."""
    v = set(out)
    inc = {x: {i for i in v if x in out[i]} for x in v}
    for x in v:
        layer = reached = {x}
        for _ in range(q):
            layer = set().union(*(out[i] for i in layer))
            assert x not in layer
            reached = reached | layer
        while reached != v:
            more = reached.union(*(out[i] for i in reached))
            assert more != reached
            reached = more
    # An entering arc of a proper module has to enter its whole vertex set.
    for hood in out.values():
        for k in range(2, len(hood) + 1):
            for subset in combinations(hood, k):
                s = set(subset)
                assert any(0 < len(h[x] & s) < k for x in v - s for h in (out, inc))
    assert len(set(map(len, out.values()))) > 1
    return inc


def cert_paths(q, out):
    """Enumerate all ordered paths with mutually disjoint open exits."""
    reach = {r: set() for r in out}
    omitted = {r: set() for r in out}
    for r in out:
        stack = [((r,), out[r])]
        while stack:
            p, used = stack.pop()
            if len(p) == q:
                assert r not in used and len(set(p)) == q
                reach[r].update(p)
                omitted[r].update(set(out) - used - {r})
            else:
                for y in out[p[-1]]:
                    if not used & out[y]:
                        stack.append((p + (y,), used | out[y]))
    return reach, omitted


def cert_strict(q, out, first, second):
    """Perturb the mean of two feasible indicators to a strict rational dual."""
    r = sorted(first)
    h = min(first - second)
    n = len(r)
    assert n == len(second)
    for s in (first, second):
        if (n-1) % q == 0 and all(q*sum(x in out[i] for i in s) <= n-1 for x in out):
            level = q*(n-1)+1
            assert max((x in s) + q*q*sum(x in out[i] for i in s) for x in out) <= level
            assert q*n - level == q-1
        assert all((x in s) + q * sum(x in out[i] for i in s) <= n for x in out)
    # Solve (I+qA_R)^T u = e_h by rational elimination.
    mat = [[F((i == x) + q * (x in out[i])) for i in r] + [F(x == h)] for x in r]
    for j in range(n):
        pivot = mat[j][j]
        assert pivot
        mat[j] = [c / pivot for c in mat[j]]
        for i in range(n):
            t = mat[i][j]
            if i != j and t:
                mat[i] = [c - t * b for c, b in zip(mat[i], mat[j])]
    u = {x: row[-1] for x, row in zip(r, mat)}
    assert sum(u.values()) != 0
    step = F(1 if sum(u.values()) > 0 else -1, 2) / (1 + q * sum(map(abs, u.values())))
    p = {x: F((x in first) + (x in second), 2) + step * u.get(x, 0) for x in out}
    assert min(p.values()) >= 0 and sum(p.values()) > n
    assert max(p[x] + q * sum(p[i] for i in out if x in out[i]) for x in out) <= n


def cert_star_test(inc, a):
    bad = {frozenset(e) for rows in inc.values() for e in combinations(rows, a + 1)}
    return cert_shadows(len(inc), a, bad)


def check_certificates():
    cert_hypergraphs()
    for q in range(2, 9):
        m = 2 * q + 1
        out = {i: {(i + 1) % m, (i + 2) % m} for i in range(m)}
        reach, omitted = cert_paths(q, out)
        assert all((x + 2) % m in reach[x] and not omitted[x] for x in out)
        assert all(1 + q * len(row) == m for row in out.values())
        out[m] = {1, 2}
        out[m - 1].add(m)
        inc = cert_incoming(q, out)
        assert 1 + q * max(map(len, inc.values())) > len(out)
        assert max(cert_star_test(inc, 1)[1]) < q + 1
        assert cert_star_test(inc, 2) == ((4, 5, 2), (m - 1,) * 3)
        reach, omitted = cert_paths(q, out)
        base = set(range(m))
        assert all((x + 2) % m in reach[x] and reach[x] <= base for x in base)
        assert 2 in reach[m] and m in omitted[0] and len(out[m] & base) < 3
        cert_strict(q, out, base, (base - {0}) | {m})

        g = q + 1
        out = {i: {(i + 1) % g} for i in range(g)}
        out[0].add(g)
        for i in range(g, m):
            out[i] = {i + 1}
        out[m - 1].add(1)
        out[m] = set(range(g))
        inc = cert_incoming(q, out)
        assert 1 + q * max(map(len, inc.values())) > len(out)
        assert not cert_paths(q, out)[0][m]
        assert cert_star_test(inc, 2) == ((3, 3, 1), (m,) * 3)
        cert_strict(q, out, set(out) - {0}, set(out) - {m})

        n = q + 3
        out = {i: {(i + 1) % n} for i in range(n)}
        out[0].add(2)
        out[2].add(4)
        inc = cert_incoming(q, out)
        assert cert_star_test(inc, 1) == ((4, 2), (q, q + 1))
        cert_strict(q, out, set(out) - {0, 2}, set(out) - {1, 3})

        for a in (2, 3):
            n = q * a + 3
            out = {i: {(i + 1) % n} for i in range(n)}
            for i in range(n - a - 2, n - 1):
                out[i].add(0)
            inc = cert_incoming(q, out)
            assert 1 + q * max(map(len, inc.values())) > n
            f, lower = cert_star_test(inc, a)
            assert f[0] == f[-1] == a + 2 and lower[0] == n - 2 > lower[-1]
            cert_strict(q, out, set(out) - {n - 1, n - 2}, set(out) - {n - 1, n - 3})
    print("Shadow bounds on 2,078 nonempty hypergraphs, 35 prime strict duals and 7 tight intervals")


def opposite_family(q, types):
    """Vertices are numbered by type first, phase second."""
    g = q + 1
    out = {}
    for i in range(g):
        j = (i + 1) % g
        out[i] = {j, g + j}
        out[g + i] = {i, j}
        if types == 3:
            out[2 * g + i] = {i, j}
            out[i].add(2 * g + j)
            out[g + i].add(2 * g + j)
    return out


def opposite_graph(out):
    rev = {v: set() for v in out}
    for u in out:
        for v in out[u]:
            rev[v].add(u)
    return rev


def opposite_chains(out):
    """Test reversal on full boundaries, including forbidden GLMY faces."""
    rev = opposite_graph(out)
    paths = [(x,) for x in out]
    for k in range(1, 4):
        paths = [p + (y,) for p in paths for y in out[p[-1]]]
        sign = (-1) ** (k * (k + 1) // 2)
        prev = (-1) ** (k * (k - 1) // 2)
        for p in paths:
            r = p[::-1]
            assert all(y in rev[x] for x, y in zip(r, r[1:]))
            flag = all(y in out[x] for x, y in combinations(p, 2))
            assert flag == all(y in rev[x] for x, y in combinations(r, 2))
            for j in range(k + 1):
                a = p[:j] + p[j + 1:]
                b = r[:k - j] + r[k - j + 1:]
                assert b == a[::-1] and prev * (-1) ** j == sign * (-1) ** (k - j)
                # A single deletion never creates a stutter in an orientation.
                assert j == 0 or j == k or p[j - 1] != p[j + 1]
                if 0 < j < k:
                    assert (p[j + 1] in out[p[j - 1]]) == (r[k - j + 1] in rev[r[k - j - 1]])


def opposite_cubes(out):
    """Compare all ordered two-particle cells with disjoint closures."""
    def cells(graph):
        pieces = [(x,) for x in graph] + [(x, y) for x in graph for y in graph[x]]
        return {(a, b) for a, b in product(pieces, repeat=2) if set(a).isdisjoint(b)}

    def boundary(cell):
        res = {}
        s = 1
        for i, part in enumerate(cell):
            if len(part) == 2:
                for j, x in enumerate(part):
                    res[cell[:i] + ((x,),) + cell[i + 1:]] = s * (2 * j - 1)
                s = -s
        return res

    def reverse(cell):
        return tuple(a[::-1] for a in cell)

    orig, rev = cells(out), cells(opposite_graph(out))
    assert {reverse(c) for c in orig} == rev
    for c in orig:
        assert c[::-1] in orig and reverse(c[::-1]) == reverse(c)[::-1]
        assert boundary(reverse(c)) == {reverse(f): -s for f, s in boundary(c).items()}


def opposite_dowker(out, rev):
    """Check that the two Dowker closures have anti-isomorphic images."""
    def common(graph, face):
        return frozenset.intersection(*(frozenset(graph[x]) for x in face))

    def faces(graph):
        return {frozenset(a) for h in graph.values() for r in range(1, len(h) + 1)
                for a in combinations(h, r)}

    left, right = faces(rev), faces(out)
    for G, H, src, tgt in ((out, rev, left, right), (rev, out, right, left)):
        for face in src:
            dual = common(G, face)
            closure = common(H, dual)
            assert dual in tgt and face <= closure and closure in src
            assert common(G, closure) == dual


def check_opposites():
    for q in (*range(2, 12), 23):
        g = q + 1
        for types in (2, 3):
            out = opposite_family(q, types)
            rev = opposite_graph(out)
            V, C, A = set(out), set(range(g)), set(range(g, 2 * g))
            for x in V:
                layer = {x}
                reached = {x}
                for _ in range(q):
                    layer = set().union(*(out[u] for u in layer))
                    assert x not in layer
                    reached |= layer
                while not V <= reached:
                    bigger = reached.union(*(out[u] for u in reached))
                    assert bigger != reached
                    reached = bigger
            # A proper module in a strong graph lies in an out-neighborhood.
            for hood in out.values():
                for r in range(2, len(hood) + 1):
                    for subset in combinations(hood, r):
                        S = set(subset)
                        assert any(0 < len(S & h[x]) < r for x in V - S for h in (out, rev))
            for graph, transpose, rows, value in ((out, rev, C, F(1)), (rev, out, A, F(q, g))):
                assert min(F((x in C) + q * len(graph[x] & C), g) for x in V) == value
                assert max(F((x in rows) + q * len(transpose[x] & rows), g) for x in V) == value
            # One fixed orbit distinguishes opposite orientations despite the common topology.
            for graph, transpose, active, capacity in (
                    (out, rev, C, q*q+1), (rev, out, A, q*q)):
                z = [int(i in active) for i in range(len(out))]
                assert max(z[i] + q*q*len(transpose[i] & active) for i in V) == capacity
                assert repair(q, graph, [q*t for t in z], capacity,
                              [(q-1)*t for t in z]) == (active == A)
            assert max((i in A) + q*q*len(rev[i] & A) for i in V) == 2*q*q
            assert (len(out[g]), len(rev[g])) == (types, 1)
            if q in (2, 5, 8):
                opposite_dowker(out, rev)
                opposite_cubes(out)
                blown = {(x, i): set(product(out[x], range(2))) for x in V for i in range(2)}
                opposite_chains(blown)
                for perm in permutations(range(2)):
                    fixed = sum(i == j for i, j in enumerate(perm))
                    for h, deg in ((blown, types), (opposite_graph(blown), 1)):
                        assert sum(perm[i] == i and perm[j] == j
                                   for i in range(2) for _, j in h[g, i]) == deg * fixed ** 2
    print("Opposites: 22 prime pairs, 6 Dowker, cubical and doubled path-chain comparisons")


def check_late_words():
    # Count normal words by total displacement without enumerating d^k words.
    for q in range(2, 7):
        for k in range(q + 1, 2*q + 4):
            h, a = divmod(k - 1, q)
            for d in range(1, k + h + 4):
                weights = Counter({0: 1})
                for step in range(k):
                    nxt = Counter()
                    for s, c in weights.items():
                        for j in range(1, d + (step == k-1)):
                            nxt[s+j] += c
                    weights = nxt
                assert sum(weights.values()) == d * (d-1)**(k-1)
                count = sum(weights[a*d + j - ((q-1)*d+i) + (h+1)*(q*d+1)]
                            for i, j in product(range(1, d+1), repeat=2))
                assert count == comb(max(0, d-h), k+1)
    print("Late winding summands and normal words checked")


def check_homology_shadows():
    for q in (2, 4, 6):
        graph = interval(q, 2)
        graph[len(graph)] = {1, 2}
        graph[2*q].add(2*q+1)
        inc = opposite_graph(graph)
        bad = [sorted(s) for s in inc.values() if len(s) == 3]
        for j in range(1, 4):
            faces = {f for h in bad for f in combinations(h, j)}
            values = []
            for m in range(1, j+2):
                lifted = {tuple(zip(f, labels)) for f in faces for labels in product(range(m), repeat=j)}
                cols = [{p[:i] + p[i+1:]: (-1)**i for i in range(j)} for p in lifted]
                values.append(len(lifted) - oi_rank(cols))
            for _ in range(j):
                values = [b-a for a, b in zip(values, values[1:])]
            assert values == [factorial(j)*len(faces)]
    print("Leading coefficients of reduced homology from actual lifted face boundaries checked")


def check_particles():
    """Barycentric complement in a two-particle circle, including the swap."""
    for q in (2, 4, 6):
        n = q + 1
        faces = set()
        for i, j in product(range(n), repeat=2):
            a, b = (i+1) % n, (j+1) % n
            for mid in ((a, j), (i, b)):
                tri = ((i, j), mid, (a, b))
                for s in (1, 2, 3):
                    for f in combinations(tri, s):
                        if any(x != y for x, y in f):
                            faces.add(frozenset(f))
        number = {f: i for i, f in enumerate(sorted(faces, key=lambda u: (len(u), sorted(u))))}
        inc = {number[f]: {number[h] for h in faces if f < h} for f in faces}
        swap = {number[f]: number[frozenset((y, x) for x, y in f)] for f in faces}
        flags = words(inc, "flag", 3)
        for action in (None, swap):
            assert [b for _, b in chain_traces(flags, action)] == [1, 1, 0]
    # Two ordered particles on an independent clone set, in both S_2 types.
    for m in range(1, 8):
        for nu in partitions(m):
            perm = []
            for size in nu:
                start = len(perm)
                perm.extend(start + (i+1) % size for i in range(size))
            for sign in (-1, 1):
                tr = sum((perm[x] == x and perm[y] == y)
                         + sign * (perm[x] == y and perm[y] == x)
                         for x, y in permutations(range(m), 2))
                assert tr == 2 * (comb(nu.count(1), 2) + sign * nu.count(2))
    print("Continuous two-particle complements and joint particle characters checked")


def check_score_support():
    # One independent cell with cap two. Sort by used clone labels.
    for h in range(1, 5):
        tables = {}
        for m in range(1, 2*h+2):
            tables[m] = decompose(m, lambda nu: capped(nu, 2, h))
            for nu in partitions(m):
                direct = capped(nu, 2, h)
                counts = Counter(nu)
                coeff = 0
                for chosen in product(*(range(c+1) for c in counts.values())):
                    sub = tuple(j for j, a in zip(counts, chosen) for _ in range(a))
                    if sum(sub) <= h:
                        mult = prod(comb(c, a) for c, a in zip(counts.values(), chosen))
                        coeff += mult * capped(sub, 1, h-sum(sub))
                assert direct == coeff
        assert tables[2*h] == tables[2*h+1] and (h,) in tables[2*h]
    print("Score support polynomials and their padded onsets checked")


def main():
    if not __debug__:
        raise RuntimeError("Run without -O to enable the exact assertions")
    direct_characters()
    check_young()
    check_particles()
    check_score_support()
    check_plethysm()
    check_koszul()
    check_ordered()
    check_transition()
    check_late_words()
    check_scores()
    check_repair()
    check_homology_shadows()
    check_certificates()
    check_opposites()
    print("All finite checks passed.")


if __name__ == "__main__":
    main()
