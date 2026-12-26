#!/usr/bin/env python3
"""Pillar 16. Exact finite checks independent of the paper's universal proofs."""
from collections import Counter, deque
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, permutations, product
from math import comb, factorial, prod

INF = 10**6  # exceeds every finite distance in these fixtures
PRIMES = (2, 3, 5)
stats = Counter()


def interval(q, d):
    n = q*d + 1
    return tuple(frozenset((x+i) % n for i in range(1, d+1)) for x in range(n))


def reverse(g):
    return tuple(frozenset(i for i, row in enumerate(g) if j in row) for j in range(len(g)))


def chain(h):
    return tuple(frozenset(range(i+1, h)) for i in range(h))


def empty(h):
    return (frozenset(),)*h


def subst(g, hs):
    off = [0]
    for h in hs:
        off.append(off[-1]+len(h))
    return tuple(frozenset({off[i]+x for x in row} |
                           {z for j in g[i] for z in range(off[j], off[j+1])})
                 for i, h in enumerate(hs) for row in h)


def dist(g):
    out = []
    for x in range(len(g)):
        row = [INF]*len(g)
        row[x] = 0
        queue = deque([x])
        while queue:
            u = queue.popleft()
            for v in g[u]:
                if row[v] == INF:
                    row[v] = row[u]+1
                    queue.append(v)
        out.append(tuple(row))
    return tuple(out)


def subs(s):
    z = tuple(sorted(s))
    return (t for i in range(1, len(z)+1) for t in combinations(z, i))


def dowker(g, r):
    return {w for col in zip(*dist(g)) for w in subs(i for i, t in enumerate(col) if t <= r)}


def barcode(cells, p, regular=False):
    """Ordinary PH by clearing the largest boundary row, tied faces first."""
    seq = sorted(cells, key=lambda w: (cells[w], len(w), w))
    ids = {w: i for i, w in enumerate(seq)}
    result, pivots, born = Counter(), {}, set()
    for j, w in enumerate(seq):
        col = {}
        if len(w) > 1:
            for a in range(len(w)):
                face = w[:a] + w[a+1:]
                if regular and any(x == y for x, y in zip(face, face[1:])):
                    continue
                i = ids[face]
                assert i < j
                v = (col.get(i, 0) + (-1)**a) % p
                if v:
                    col[i] = v
                else:
                    col.pop(i, None)
        while col:
            i = max(col)
            if i not in pivots:
                assert i in born
                born.remove(i)
                inv = pow(col[i], -1, p)
                pivots[i] = {a: b*inv % p for a, b in col.items()}
                if cells[seq[i]] < cells[w]:
                    result[len(seq[i])-1, cells[seq[i]], cells[w]] += 1
                break
            f = col[i]
            for a, b in pivots[i].items():
                c = (col.get(a, 0) - f*b) % p
                if c:
                    col[a] = c
                else:
                    col.pop(a, None)
        else:
            born.add(j)
    for j in born:
        result[len(seq[j])-1, cells[seq[j]], None] += 1
    return result


def direct(g, kind, end, regular_dim=None):
    d = dist(g)
    n = len(g)
    if kind in ('dowker', 'plus'):
        dd = list(zip(*d)) if kind == 'dowker' else d
        return {w: r for w in subs(range(n))
                if (r := min(max(row[x] for x in w) for row in dd)) <= end}
    op = {'min': min, 'max': max, 'sum': lambda a, b: a+b,
          'flag': lambda a, b: a}[kind]
    cells = {}
    def extend(w, r):
        if w:
            cells[w] = r
            if regular_dim is not None and len(w) == regular_dim+1:
                return
        for y in range(w[-1]+1 if w and kind != 'flag' else 0, n):
            if (regular_dim is None and y in w) or (w and w[-1] == y):
                continue
            t = max([r]+[op(d[x][y], d[y][x]) for x in w])
            if t <= end:
                extend(w+(y,), t)
    extend((), 0)
    return cells


def circles(q, d, kind):
    """Run-length encoding of the two cyclic homotopy tables."""
    n = q*d + 1
    out = Counter({(0, 0, None): 1})
    if kind == 'sum':
        out[0, 0, q+1] = n-1
        return out
    by_degree = {}
    for r in range(q):
        s = r*d
        t = n - (2 if kind == 'min' else 1)*s
        if t <= 0:
            continue
        h, j = divmod(s, t)
        k, c = 2*h+bool(j), 1 if j else t-1
        if c:
            by_degree.setdefault(k, []).append((r, c))
    for k, a in by_degree.items():
        r, c = a[0]
        assert a == [(i, c) for i in range(r, r+len(a))]
        out[k, r, r+len(a)] += c
    return out


def _orbit_bar_rank(bars, k, a, b):
    return sum(count for (degree, birth, death), count in bars.items()
               if degree == k and birth <= a and (death is None or b < death))


def check_max_low(q, d, p, bars):
    """Check the component and triangular-cycle formulas on all scale pairs."""
    from math import gcd
    n = q * d + 1

    def betti(t):
        if n <= 2 * t or n >= 4 * t:
            return 0
        if n <= 3 * t:
            return n * (n - 2 * t + 1) // 2 - n + 1 - (t if n == 3 * t else 0)
        return 1 + n * (4 * t - n - 1) // 2

    def rank1(t, u):
        if t == u:
            return betti(t)
        if n <= 2 * t or n >= 4 * u:
            return 0
        if n <= 3 * u or t > n - 2 * u:
            return betti(t)
        if t < n - 2 * u:
            return betti(u)
        c = gcd(n, t)
        return n * (4 * u - n - 1) // 2 - c + 1 + int(((n - 3 * t) // c) % p != 0)

    checked = 0
    for a in range(q + 1):
        for b in range(a, q + 1):
            t, u = n - a * d, n - b * d
            components = n if 2 * u > n else (n // 2 if 2 * u == n else 1)
            for k, expected in enumerate((components, rank1(t, u))):
                actual = _orbit_bar_rank(bars, k, a, b)
                assert actual == expected, (q, d, p, k, a, b, actual, expected)
                checked += 1
            if t >= 2 * u and n >= 2 * t:
                # Contiguity of the explicit vertex shift and the inclusion.
                def move(x):
                    if x < u:
                        return x + u
                    return x - u if x > n - u else x

                def gap(i, j):
                    return min((i - j) % n, (j - i) % n)

                for i in range(n):
                    assert gap(0, move(i)) >= u
                    assert i == move(i) or gap(i, move(i)) >= u
                    for j in range(i):
                        if gap(i, j) >= t:
                            assert min(gap(x, y) for x in (i, move(i))
                                       for y in (j, move(j))) >= u
                assert not any(count and k > 0 and birth <= a and (death is None or b < death)
                               for (k, birth, death), count in bars.items())
    return checked


def _orbit_pid_rank(rows, relations, columns, p):
    """Compute the degree drop of a determinant divisor over F_p[z].

    Each pivot is a polynomial column, indexed by its last nonzero row.
    A polynomial is a tuple in ascending degree. Column swaps and monomial
    subtractions implement the Euclidean algorithm without factorization.
    """
    if not rows:
        return 0
    indices = {row: i for i, row in enumerate(rows)}
    pivots = []
    dimension = 0
    for i, row in enumerate(rows):
        h, sign = relations[row]
        pivots.append({i: ((-sign) % p,) + (0,) * (h - 1) + (1,)})
        dimension += h

    def add(v, i, scale, shift, poly):
        new = list(v.get(i, ()))
        new.extend([0] * (len(poly) + shift - len(new)))
        for j, x in enumerate(poly, shift):
            new[j] = (new[j] + scale * x) % p
        while new and not new[-1]:
            new.pop()
        if new:
            v[i] = tuple(new)
        else:
            v.pop(i, None)

    for terms in columns:
        v = {}
        for row, sign, shift in terms:
            if row in indices:
                add(v, indices[row], sign, shift, (1,))
        while v:
            i = max(v)
            if len(v[i]) < len(pivots[i][i]):
                pivots[i], v = v, pivots[i]
            g = pivots[i]
            scale = -v[i][-1] * pow(g[i][-1], -1, p) % p
            shift = len(v[i]) - len(g[i])
            for j, poly in g.items():
                add(v, j, scale, shift, poly)
    return dimension - sum(len(v[i]) - 1 for i, v in enumerate(pivots))


def check_orbit(q, d, p, kind, bars):
    """Signed gap necklaces or first-letter-anchored words, independent of PH reduction."""
    assert kind in ('max', 'flag', 'min', 'dowker')
    n = q * d + 1
    flag = kind == 'flag'
    orbits = [[] for _ in range(n + 2)]
    relations, birth, boundary = {}, {}, {}

    def normalize(word):
        if flag:
            return tuple((x - word[0]) % n for x in word), 1, word[0]
        # Cyclically rotate to the lexicographically first gap necklace.
        return min((tuple((x - base) % n for x in word[j:] + word[:j]),
                    (-1) ** (j * (len(word) - j)), base)
                   for j, base in enumerate(word))

    # Min-Rips can already be a full simplex before radius q.
    for m in range(1, n+int(kind == 'min')):
        make = permutations if flag else combinations
        for tail in make(range(1, n), m - 1):
            w = (0,) + tail
            if flag:
                span = max(((y - x) % n for i, x in enumerate(w) for y in w[i + 1:]),
                           default=0)
                h, eps = n, 1
            else:
                if normalize(w)[0] != w:
                    continue
                gaps = [y-x for x, y in zip(w, w[1:]+(n,))]
                if kind == 'min':
                    span = max((min(y-x, n-y+x) for x, y in combinations(w, 2)), default=0)
                else:
                    span = n - (min(gaps) if kind == 'max' else max(gaps))
                h, eps = n, 1
                for j, base in enumerate(w[1:], 1):
                    if tuple((x - base) % n for x in w[j:] + w[:j]) == w:
                        h, eps = base, (-1) ** (j * (m - j))
                        break
            r = (span + d - 1) // d
            if r == q:
                continue
            birth[w], relations[w] = r, (h, eps)
            orbits[m].append(w)
            terms = []
            if m > 1:
                for j in range(m):
                    row, sign, exponent = normalize(w[:j] + w[j + 1:])
                    assert birth[row] <= r
                    terms.append((row, (-1) ** j * sign, exponent))
            boundary[w] = terms

    @lru_cache(None)
    def projected(m, b, after):
        rows = [w for w in orbits[m - 1] if after < birth[w] <= b]
        cols = (boundary[w] for w in orbits[m] if birth[w] <= b)
        return _orbit_pid_rank(rows, relations, cols, p)

    # Terminal injective words have top Betti number !n. The other
    # terminal complexes are simplices. Only H_0 survives from earlier grades.
    der_old, der = 1, 0
    for i in range(2, n + 1):
        der_old, der = der, (i - 1) * (der + der_old)
    checked = 0
    for a in range(q + 1):
        for b in range(a, q + 1):
            for k in range(n):
                m = k + 1
                if b == q:
                    expected = int(k == 0) + (der if flag and a == q and m == n else 0)
                else:
                    size = sum(relations[w][0] for w in orbits[m] if birth[w] <= a)
                    if kind == 'max':
                        t = n - a * d
                        assert size == (n * comb(n - m * t + m - 1, m - 1) // m
                                        if m * t <= n else 0)
                    expected = (size - projected(m, a, -1) - projected(m + 1, b, -1)
                                + projected(m + 1, b, a))
                actual = _orbit_bar_rank(bars, k, a, b)
                assert expected == actual, (kind, q, d, p, k, a, b, expected, actual)
                if flag and k == 1:
                    assert actual == int(1 <= a and 2 * b * d <= n)
                checked += 1
    assert not any(count and (k >= n or birth > q or (death is not None and death > q))
                   for (k, birth, death), count in bars.items())
    if kind == 'max':
        check_max_low(q, d, p, bars)
    return checked


def check_intervals():
    for q in range(2, 11):
        for d in range(1, 10//q+1):
            g = interval(q, d)
            n = len(g)
            assert dist(g)[0] == tuple((x+d-1)//d for x in range(n))
            for kind in ('dowker', 'plus', 'min', 'max', 'sum', 'flag'):
                if kind == 'flag' and n > 7:
                    continue
                cells = direct(g, kind, q+1)
                if kind == 'flag':
                    census = Counter((tuple(sorted(w)), r) for w, r in cells.items())
                    for w in subs(range(n)):
                        gaps = [y-x for x, y in zip(w, w[1:]+(w[0]+n,))]
                        total = 0
                        for r in range(q+1):
                            cuts = [i for i, a in enumerate(gaps) if a >= n-r*d]
                            total += census[w, r]
                            ways = 0
                            if cuts:
                                lengths = [j-i for i, j in zip(cuts, cuts[1:]+[cuts[0]+len(w)])]
                                ways = factorial(len(w))//prod(map(factorial, lengths))
                            assert ways == total
                            stats['shuffle census'] += 1
                for p in PRIMES:
                    actual = barcode(cells, p)
                    if kind in ('max', 'flag'):
                        stats['orbit ranks'] += check_orbit(q, d, p, kind, actual)
                    else:
                        expected = circles(q, d, 'dowker' if kind == 'plus' else kind)
                        assert actual == expected, (q, d, p, kind, actual, expected)
                    if kind in ('min', 'dowker') and n <= 8:
                        stats['orbit ranks'] += check_orbit(q, d, p, kind, actual)
                    stats['interval barcodes'] += 1
            if n <= 6:
                cells = direct(g, 'flag', q, regular_dim=4)
                for p in PRIMES:
                    got = barcode(cells, p, regular=True)
                    assert Counter({k:v for k, v in got.items() if k[0] < 4}) == Counter(
                        {k:v for k, v in circles(q, d, 'dowker').items() if k[0] < 4})
                    stats['repeated-word truncations'] += 1


def times(x, y):
    z = Counter()
    for i, a in x.items():
        for j, b in y.items():
            z[i+j] += a*b
    return z


def image(bars, a, b, shift=0):
    out = Counter()
    for (k, s, t), m in bars.items():
        if s <= a and (t is None or b < t):
            out[k+shift] += m
    return out


def reduced(cells, a, b, p, shift):
    if not any(t <= a for t in cells.values()):
        return Counter() if any(t <= b for t in cells.values()) else Counter({shift-1: 1})
    out = image(barcode(cells, p), a, b, shift)
    out[shift] -= 1
    return +out


def local_distances(g, hs):
    base = dist(g)
    cap = [min([INF]+[1+base[j][i] for j in row]) for i, row in enumerate(g)]
    block = [i for i, h in enumerate(hs) for _ in h]
    ds = [dist(h) for h in hs]
    inds = [(i, j) for i, h in enumerate(hs) for j in range(len(h))]
    data = tuple(tuple(base[i][j] if i != j else min(cap[i], ds[i][x][y])
                       for j, y in inds) for i, x in inds)
    assert data == dist(subst(g, hs))
    return base, block, cap, ds


def sub_rank(g, hs, kind, end):
    base, block, cap, ds = local_distances(g, hs)
    is_d = kind in ('dowker', 'plus')
    if kind == 'dowker':
        base = tuple(zip(*base))
    outer = direct(g, kind, end)
    if kind == 'flag':
        outer = {tuple(sorted(w)): t for w, t in outer.items()}
    fibers = []
    for i, h in enumerate(hs):
        f = direct(h, kind, end)
        if kind == 'flag':
            assert cap[i] > end
            f = {tuple(sorted(w)): t for w, t in f.items()}
        for w in subs(range(len(h))):
            if kind == 'sum':
                r = max((min(ds[i][x][y], cap[i])+min(ds[i][y][x], cap[i])
                         for x, y in combinations(w, 2)), default=0)
            else:
                r = min(f.get(w, INF), cap[i])
            if r <= end:
                f[w] = r
        fibers.append(f)
    terms = []
    for s in subs(range(len(g))):
        birth = max(base[i][j] for i in s for j in s) if is_d else outer.get(s, INF)
        if birth > end:
            continue
        residual, side = {}, []
        for r in range(birth, end+1):
            if is_d:
                rows = [i for i in range(len(g)) if i not in s and all(base[i][j] <= r for j in s)]
                cols = [j for j in range(len(g)) if j not in s and all(base[i][j] <= r for i in s)]
                side.append(bool(rows)+bool(cols))
                for i in rows:
                    for w in subs(j for j in cols if base[i][j] <= r):
                        residual.setdefault(w, r)
            else:
                for w, t in outer.items():
                    if t <= r and set(w).isdisjoint(s) and outer.get(tuple(sorted(w+s)), INF) <= r:
                        residual.setdefault(w, r)
        terms.append((s, birth, residual, side))

    def test(p, bars):
        bb = barcode(outer, p)
        h = 2 if is_d else 1
        for a in range(end+1):
            for b in range(a, end+1):
                ans = image(bb, a, b, h)
                for s, start, residual, side in terms:
                    if start > a:
                        continue
                    if is_d and side[a-start] < 2:
                        z = Counter({0:1}) if not side[b-start] else Counter()
                    else:
                        z = reduced(residual, a, b, p, h)
                    for i in s:
                        if z:
                            z = times(z, reduced(fibers[i], a, b, p, h))
                    ans.update(z)
                assert ans == image(bars, a, b, h), (kind, a, b, p, ans, image(bars, a, b, h))
                stats['substitution ranks'] += 1
    return test


def shuffled(g, hs, end):
    base, block, cap, ds = local_distances(g, hs)
    offsets = [block.index(i) for i in range(len(hs))]
    out = {}
    for size in range(1, len(block)+1):
        for pattern in product(range(len(g)), repeat=size):
            counts = [pattern.count(i) for i in range(len(g))]
            if any(c > len(hs[i]) for i, c in enumerate(counts)):
                continue
            outer = max(base[x][y] for j, x in enumerate(pattern) for y in pattern[j:])
            if outer > end:
                continue
            for words in product(*(permutations(range(len(h)), c) for h, c in zip(hs, counts))):
                r = max([outer]+[min(cap[i], ds[i][x][y]) for i, w in enumerate(words)
                                  for j, x in enumerate(w) for y in w[j+1:]])
                if r <= end:
                    it = list(map(iter, words))
                    out[tuple(offsets[i]+next(it[i]) for i in pattern)] = r
    return out


def check_substitution():
    for q in range(2, 6):
        g = interval(q, 1)
        one = empty(1)
        cases = [(g, [empty(2), chain(2)]+[one]*(q-1)),
                 (g, [one]*q+[interval(q, 1)]),
                 (chain(3), [chain(2), empty(2), empty(2)]),
                 (empty(2), [chain(2), g])]
        if q <= 3:
            cases.append((g, [empty(2)]*(q+1)))
        for base, hs in cases:
            graph = subst(base, hs)
            early = direct(graph, 'flag', q//2)
            test = sub_rank(base, hs, 'flag', q//2)
            for p in PRIMES:
                test(p, barcode(early, p))
            for kind in ('min', 'max', 'sum', 'dowker', 'plus', 'flag'):
                if kind == 'flag' and len(graph) > 7:
                    continue
                end = 2*q+2 if kind == 'sum' else q+1
                cells = direct(graph, kind, end)
                if kind == 'flag':
                    model = shuffled(base, hs, end)
                    assert model == cells
                    for p in PRIMES:
                        assert barcode(cells, p) == barcode(model, p)
                        stats['flag shuffles'] += 1
                else:
                    test = sub_rank(base, hs, kind, end)
                    for p in PRIMES:
                        test(p, barcode(cells, p))


def _return_words(D, root, cap, letters=None):
    """Ordinary rooted return cells through cap, including nonadjacent repeats."""
    out = {}

    def extend(w, u, cost):
        if len(w) == letters:
            return
        for v in range(len(D)):
            if v == root or v == u:
                continue
            prefix = cost + D[u][v]
            length = prefix + D[v][root]
            if length <= cap:
                word = w + (v,)
                out[word] = length
                extend(word, v, prefix)
    extend((), root, 0)
    return out


def _return_rank_oracle(cells, p):
    """Ordinary boundary ranks by independent elimination with first-row pivots."""
    groups = {}
    by_dim = {}
    for w, birth in cells.items():
        k = len(w) - 1
        by_dim.setdefault(k, []).append(birth)
        if k:
            col = {}
            for i in range(k + 1):
                face = w[:i] + w[i+1:]
                if i and i < k and w[i-1] == w[i+1]:
                    continue
                assert cells[face] <= birth
                col[face] = (-1)**i
            groups.setdefault(k, []).append((birth, col))
    memo = {}

    def rank(k, end, after=None):
        key = (k, end, after)
        if key not in memo:
            pivots = {}
            for birth, boundary in groups.get(k, ()):
                if birth > end:
                    continue
                col = {f: a % p for f, a in boundary.items()
                       if after is None or cells[f] > after}
                while col:
                    lead = min(col)
                    c = col[lead]
                    if lead not in pivots:
                        inv = pow(c, -1, p)
                        pivots[lead] = {f: a * inv % p for f, a in col.items()}
                        break
                    for f, a in pivots[lead].items():
                        b = (col.get(f, 0) - c * a) % p
                        if b:
                            col[f] = b
                        else:
                            col.pop(f, None)
            memo[key] = len(pivots)
        return memo[key]

    def rho(k, a, b):
        size = sum(t <= a for t in by_dim.get(k, ()))
        return size - rank(k, a) - rank(k+1, b) + rank(k+1, b, a)
    return rho


def _return_facets(G, x, q):
    """Enumerate first facets from arc walks, independently of metric words."""
    paths = [(x,)]
    for _ in range(q):
        paths = [w + (v,) for w in paths for v in G[w[-1]] if v not in w]
    return [w[1:] for w in paths if x in G[w[-1]]]


def _return_phi(q, b):
    s = 0
    while True:
        u, r = divmod(s, q)
        if u**(q-r) * (u+1)**r >= b:
            return s
        s += 1


def _return_capacity(facets, law, x, q, p, counts):
    """Threshold an entire facet by its lightest interior letter."""
    cells = {}
    for facet in facets:
        birth = 1 - min(law[v] for v in facet)
        for k in range(1, q+1):
            for face in combinations(facet, k):
                cells[face] = min(cells.get(face, 1), birth)
    bars = barcode(cells, p, regular=True)
    rho = _return_rank_oracle(cells, p)
    total = Fraction()
    levels = sorted({Fraction(), *law})
    for lo, t in zip(levels, levels[1:]):
        a = 1 - t
        c = sum(m for (k, b, e), m in bars.items()
                if k == 0 and b <= a and (e is None or a < e))
        top = sum(m for (k, b, e), m in bars.items()
                  if k == q-1 and b <= a and e is None)
        assert c == rho(0, a, a) and top == rho(q-1, a, 1)
        budget = q*c + _return_phi(q, top)
        used = {v for f in facets if min(law[u] for u in f) >= t for v in f}
        assert budget <= len(used) <= sum(v != x and law[v] >= t for v in range(len(law)))
        total += (t - lo) * budget
        counts['return_thresholds'] += 1
    assert total <= 1 - law[x]
    counts['return_capacities'] += 1
    return total, bars


def check_returns():
    """Compare finite restrictions only. A right-censored end is recorded as None."""
    counts = Counter()
    for q in range(2, 6):
        g = q + 1
        cycle = interval(q, 1)
        layers = subst(cycle, [(frozenset(), frozenset()) for _ in cycle])
        cases = [(interval(q, d), d, g + (2 if d <= 2 else 1))
                 for d in range(1, q+2) if q*d <= 12]
        cases.append((layers, 0, 2*g if q <= 3 else 2*g-1))
        for G, d, cap in cases:
            n = len(G)
            D = dist(G)
            words = _return_words(D, 0, cap)
            facets = _return_facets(G, 0, q)
            assert min(words.values()) == g
            assert {w for w, b in words.items() if b == g and len(w) == q} == set(facets)
            if d:
                for w, birth in words.items():
                    assert birth == sum(((v-u) % n + d-1)//d
                                        for u, v in zip((0,) + w, w + (0,)))
            for p in PRIMES:
                bars = barcode(words, p, regular=True)
                rho = _return_rank_oracle(words, p)
                for a in range(g, cap+1):
                    for b in range(a, cap+1):
                        for k in range(cap-1):
                            observed = sum(m for (i, s, e), m in bars.items()
                                           if i == k and s <= a and (e is None or e > b))
                            assert observed == rho(k, a, b)
                            counts['return_ranks'] += 1
                assert bars[0, g, None] == 1
                if d:
                    first = Counter({(0, g, None): 1})
                    if d > q:
                        first[q-1, g, g+1] = comb(d-1, q)
                    assert Counter({k: m for k, m in bars.items() if k[1] == g}) == first
                    assert all((k, b, e) == (0, g, None) or (b == cap if e is None else e == b+1)
                               for k, b, e in bars)
                    marked = [f for f in facets if all((v-u) % n == d
                                                       for u, v in zip(f, f[1:]))]
                    assert len(marked) == d and len(set().union(*map(set, marked))) == n-1
                    raw = [1 + (v-1) % d for v in range(n)]
                    for masses in ([1]*n, raw):
                        law = [Fraction(t, sum(masses)) for t in masses]
                        bound, _ = _return_capacity(marked, law, 0, q, p, counts)
                        assert bound == q * sum(law[v] for v in G[0]) == 1 - law[0]
                    _return_capacity(facets, law, 0, q, p, counts)
                else:
                    expected = Counter({(0, g, None): 1, (q-1, g, 2*g if cap >= 2*g else None): 1})
                    assert bars == expected
                    law = [Fraction(1, n)] * n
                    bound, _ = _return_capacity(facets, law, 0, q, p, counts)
                    assert bound == Fraction(q, g)
                counts['return_barcodes'] += 1

        if q <= 4:
            tower = subst(cycle, [cycle for _ in cycle])
            n = len(tower)
            facets = _return_facets(tower, 0, q)
            law = [Fraction(1, n)] * n
            for p in PRIMES:
                bound, bars = _return_capacity(facets, law, 0, q, p, counts)
                t = 1 - law[0]
                assert bars == Counter({(0, t, None): 2, (q-1, t, None): (g-1)**q})
                assert bound == 1 - law[0]
                assert all(q * sum(law[u] for u in range(n) if v in tower[u]) == bound
                           for v in range(n))
                counts['return_tower_duals'] += 1
    return dict(counts)


def _bif_direct(nodes, active, cells, threshold, records, p):
    """Homology on the full grid. Keep cycles and reduce images modulo boundaries."""
    count = Counter()
    ids, basis, reductions = {}, [], []

    def subtract(v, w, scale):
        for a, b in w.items():
            c = (v.get(a, 0) - scale*b) % p
            if c:
                v[a] = c
            else:
                v.pop(a, None)

    def identify(simplices):
        if simplices in ids:
            return ids[simplices]
        pivot, chains, live = {}, {}, {}
        for simplex in sorted(simplices, key=lambda x: (len(x), x)):
            col = {simplex[:a]+simplex[a+1:]: (-1)**a % p
                   for a in range(len(simplex))} if len(simplex) > 1 else {}
            pre = {simplex: 1}
            while col:
                i = max(col)
                if i not in pivot:
                    u = pow(col[i], -1, p)
                    pivot[i] = {x: v*u % p for x, v in col.items()}
                    chains[i] = {x: v*u % p for x, v in pre.items()}
                    del live[i]
                    break
                factor = col[i]
                subtract(col, pivot[i], factor)
                subtract(pre, chains[i], factor)
            else:
                live[simplex] = pre
        by_degree = {}
        for word, cycle in live.items():
            by_degree.setdefault(len(word)-1, []).append(cycle)
        ids[simplices] = len(basis)
        basis.append(by_degree)
        reductions.append(pivot)
        return ids[simplices]

    zero = identify(frozenset())
    node_id = {x: identify(cells[x]) for x in nodes}
    rank_cache = {}

    def rank(sources, targets, k):
        key = sources, targets, k
        if key in rank_cache:
            return rank_cache[key]
        piv = {}
        for source in sources:
            for cycle in basis[source].get(k, ()):
                col = {}
                for j, target in enumerate(targets):
                    if k not in basis[target]:
                        continue
                    v = cycle.copy()
                    while v:
                        z = max(v)
                        if z in reductions[target]:
                            subtract(v, reductions[target][z], v[z])
                        else:
                            col[j, z] = v.pop(z)
                while col:
                    i = max(col)
                    if i in piv:
                        subtract(col, piv[i], col[i])
                    else:
                        inv = pow(col[i], -1, p)
                        piv[i] = {x: v*inv % p for x, v in col.items()}
                        break
        rank_cache[key] = len(piv)
        return len(piv)

    # Reject any extra homology in any degree, including at equal grades.
    for r, j in nodes:
        i = node_id[r, j]
        for s, l in nodes:
            if s < r or l < j:
                continue
            z = node_id[s, l]
            predicted = Counter()
            for k, a, b, mult, profile in records:
                if a <= r and (b is None or s < b) and threshold[j] <= profile[r]:
                    predicted[k] += mult
            computed = Counter({k: rank((i,), (z,), k) for k in basis[i]})
            computed[-1] = len(active[r, j])
            assert computed == predicted, (p, r, j, s, l, computed, predicted)
            assert active[r, j] <= active[s, l]
            count['bif_pairs'] += 1

    # The separate degree -1 below denotes the discrete vertex module.
    expected, observed = Counter(), Counter()
    grade = {tau: j for j, tau in enumerate(threshold)}
    for k, a, b, mult, profile in records:
        previous = None
        for r in range(a, len(profile) if b is None else b):
            j = grade[profile[r]]
            if previous is None or j < previous:
                expected[r, j, k, 0] += mult
                if previous is not None:
                    expected[r, previous, k, 1] += mult
                previous = j
        if b is not None:
            expected[b, previous, k, 1] += mult

    for r, j in nodes:
        square = ((r, j), (r-1, j), (r, j-1), (r-1, j-1))
        c, left, down, diag = (node_id.get(x, zero) for x in square)
        for k in {-1}.union(*(basis[i] for i in (c, left, down, diag))):
            if k == -1:
                C, L, D, U = (active.get(x, frozenset()) for x in square)
                n, m, h = len(C), len(L) + len(D), len(U)
                first, second = len(L | D), len(U)
            else:
                n, nl, nd, h = (len(basis[i].get(k, ())) for i in (c, left, down, diag))
                m = nl + nd
                first = rank((left, down), (c,), k)
                second = rank((diag,), (left, down), k)
            for z, value in enumerate((n-first, m-first-second, h-second)):
                if value:
                    observed[r, j, k, z] += value
        count['bif_nodes'] += 1
    assert observed == expected, (p, observed-expected, expected-observed)
    count['bif_betti_entries'] += len(observed)
    return count


def check_bif():
    """Closed common-target complexes induced on the mass superlevels."""
    result = Counter()
    examples = [(q, d, False) for q, d in ((2, 1), (2, 2), (3, 2), (4, 2), (5, 1), (6, 1))]
    examples += [(q, 1, True) for q in (2, 3, 4)]
    for q, d, blocks in examples:
        g = interval(q, d)
        if blocks:
            sizes = [3] + [2]*q
            g = subst(g, [chain(h) for h in sizes])
            first = Fraction(1, 5*(q+1))
            weights = tuple(a for h in sizes for a in [first]+[4*first/(h-1)]*(h-1))
        else:
            weights = (Fraction(1, len(g)),)*len(g)
        n, dd = len(g), dist(g)
        assert sum(weights) == 1 and min(weights) > 0
        R = max(map(max, dd))
        assert R == q + int(blocks)
        scores = [tuple(weights[x]/q + sum(weights[y] for y in range(n)
                                          if 0 < dd[x][y] <= r)
                        for x in range(n)) for r in range(R+1)]
        peak = tuple(map(max, scores))
        for r, row in enumerate(scores):
            if blocks and r:
                value = Fraction(min(r+1, q+1), q+1) - (1-Fraction(1, q))*first
                start = 0
                for h in sizes:
                    assert max(row[start:start+h]) == row[start] == value
                    for x in range(start, start+h):
                        if r <= q:
                            wanted = weights[x]/q + Fraction(r, q+1) + sum(weights[x+1:start+h])
                        else:
                            wanted = 1 - (1-Fraction(1, q))*weights[x]
                        assert row[x] == wanted
                    start += h
            elif not blocks:
                assert set(row) == {(Fraction(1, q)+r*d)/n}
        threshold = sorted({Fraction(), Fraction(1), Fraction(1, q)}.union(*scores), reverse=True)
        nodes = list(product(range(R+1), range(len(threshold))))
        active, cells = {}, {}
        allfaces = [dowker(g, r) for r in range(R+1)]
        for r, j in nodes:
            A = frozenset(i for i, score in enumerate(scores[r]) if score >= threshold[j])
            active[r, j] = A
            cells[r, j] = frozenset(w for w in allfaces[r] if A.issuperset(w))
        score = min(weights[i] + q*sum(weights[y] for y in g[i]) for i in range(n))
        assert q*max(tau for j, tau in enumerate(threshold) if len(active[1, j]) == n) == score
        assert (score < 1 if blocks else score == 1)
        assert sum(x > Fraction(1, q) for x in scores[1]) < n

        records = [(0, 0, None, 1, peak)]
        anchor = weights.index(max(weights))
        for i in range(n):
            if i != anchor:
                records.append((0, 0, 1, 1, (scores[0][i],)))
            records.append((-1, 0, None, 1, tuple(row[i] for row in scores)))
        for (k, a, b), mult in circles(q, d, 'dowker').items():
            if k > 0:
                records.append((k, a, b, mult, peak))
        for p in PRIMES:
            result.update(_bif_direct(nodes, active, cells, threshold, records, p))
            result['bif_cases'] += 1
    return dict(result)


def qfree(g, q):
    dd = dist(g)
    return all(dd[i][j]+dd[j][i] > q for i, j in combinations(range(len(g)), 2))


def scores(g, q, w):
    return [w[i]+q*sum(w[j] for j in row) for i, row in enumerate(g)]


def laws(n):
    for m in ([1]*n, list(range(1, n+1)), [i % 3 for i in range(n)], [1]+[0]*(n-1)):
        yield [Fraction(x, sum(m)) for x in m]


def check_ch():
    for q in range(2, 8):
        for d in range(1, 4):
            tight = interval(q, d)
            n = len(tight)
            sparse = (frozenset({1}),)+tight[1:]
            for g in (tight, sparse):
                assert qfree(g, q)
                dd = dist(g)
                h, s = q//2, (q+1)//2
                # At the lower scale the signed increment extends over
                # both complexes. Test all triples, regardless of dimension.
                def arc(i, j):
                    return (j-i+n//2) % n-n//2

                for i, j, k in permutations(range(n), 3):
                    if (max(dd[i][j], dd[i][k], dd[j][k]) <= h
                            or any(max(dd[i][z], dd[j][z], dd[k][z]) <= h for z in range(n))):
                        assert arc(i, j)+arc(j, k) == arc(i, k)
                for x in range(n):
                    v = x
                    seen = set()
                    for _ in range(q):
                        assert not seen.intersection(g[v]) and x not in g[v]
                        seen.update(g[v])
                        v = max(g[v], key=lambda y: arc(v, y))
                    if g == tight:
                        assert len(seen) == n-1
                    paths = [(x,)]
                    for k in range(1, q+1):
                        paths = [w+(y,) for w in paths for y in g[w[-1]]]
                        for w in paths:
                            if w[-1] in g[x] and k > 1:
                                assert sum(arc(a, b) for a, b in zip(w, w[1:])) == arc(x, w[-1])
                                c = w[k//2]
                                assert max(dd[x][c], dd[c][w[-1]], dd[x][w[-1]]) <= s
                                stats['shortcut fans'] += 1
                # A cyclic enlargement by strict radius one and, on
                # separately tested longer cycles below, larger radii.
                for w in laws(n):
                    z = scores(g, q, w)
                    assert min(z) <= 1
                    if min(w) > 0:
                        assert (min(z) == 1) == (g == tight and max(w) == min(w))
                    assert sum(max(0, 1-q*sum(w[j] for j in row)) for row in g) >= 1
                    # Pair restrictions recover both ordered ball contributions.
                    mass = [sum(w[x]*w[y]*((min(dd[x][y], dd[y][x]) <= r)
                                          + (max(dd[x][y], dd[y][x]) <= r))
                                for x, y in combinations(range(n), 2)) for r in range(q+1)]
                    for a in range(1, q):
                        assert mass[a]+mass[q-a] <= 1-sum(t*t for t in w)
                        if q*mass[1] <= mass[a]+mass[q-a]:
                            assert min(z) <= sum(v*v for v in w)+q*mass[1] <= 1
                            stats['pair certificates'] += 1
                    stats['weighted laws'] += 1
            for r in range(q+1):
                assert sum(len(row) for row in tight) == n*d
                assert all(sum(0 < z <= r for z in row) == r*d for row in dist(tight))
        ring = interval(2*q, 1)
        # Strict radius-two rows are circular. Every q-target set misses a row.
        balls = [{j for j, z in enumerate(row) if 0 < z <= 2} for row in dist(ring)]
        for targets in combinations(range(len(ring)), q):
            assert any(b.isdisjoint(targets) for b in balls)
            stats['circular cover exclusions'] += 1
        for w in laws(len(ring)):
            assert sum(max(0, 1-q*sum(w[j] for j in b)) for b in balls) >= 1


def check_bands():
    # The residual is the independence complex of a bipartite band graph.
    for t in range(2, 9):
        for c in range(1, 7):
            cells = {w:0 for w in subs(range(2*c))
                     if all(not (0 <= j-c-i < t-1) for i in w if i < c for j in w if j >= c)}
            a, b = divmod(c, t)
            for p in PRIMES:
                expected = Counter({2*a+b:1}) if b <= 1 else Counter()
                assert reduced(cells, 0, 0, p, 1) == expected
                stats['band reductions'] += 1
    for q in range(2, 8):
        for d in range(1, 3*q+1):
            n = q*d+1
            for r in range(1, q):
                t = n-r*d
                if d >= 2*q:
                    assert n % t > n//t
                if n > 13:
                    continue
                for s in subs(range(n)):
                    gaps = [(x, y-x) for x, y in zip(s, s[1:]+(s[0]+n,))]
                    if min(g for _, g in gaps) < t:
                        continue
                    rows = [((x+t+a) % n, x, a) for x, g in gaps for a in range(g-t)]
                    cols = [((x+1+a) % n, x, a) for x, g in gaps for a in range(g-t)]
                    assert {i for i, _, _ in rows} == {i for i in range(n) if i not in s
                                                       and all((j-i) % n <= r*d for j in s)}
                    assert {i for i, _, _ in cols} == {i for i in range(n) if i not in s
                                                       and all((i-j) % n <= r*d for j in s)}
                    for i, x, a in rows:
                        for j, y, b in cols:
                            assert ((j-i) % n > r*d) == (x == y and 0 <= b-a < t-1)
                    stats['gap factorizations'] += 1


def check_blindness():
    for q in range(2, 7):
        m = q+1
        for d in (2, 3):
            g = interval(q, d)
            v = len(g)
            h = (g[0] | {v},)+g[1:]+(g[0],)
            op = reverse(h)
            assert qfree(h, q) and max(map(max, dist(h))) < INF
            assert (min(map(len, h)), min(map(len, op))) == (d, 1)
            assert dist(op) == tuple(zip(*dist(h)))
            for kind in ('dowker', 'min', 'max', 'sum', 'flag'):
                if len(h) > (7 if kind == 'flag' else 11):
                    continue
                left = direct(h, kind, 2*m)
                right = direct(op, kind, 2*m)
                for p in PRIMES:
                    assert barcode(left, p) == barcode(right, p)
                    stats['opposite barcode pairs'] += 1
        # Verify the large tight/slack construction via its entire
        # spectrum of possible residual gap degrees, without listing 2^N faces.
        for d in (2*q, 2*q+1):
            base = interval(q, d)
            n = len(base)
            for r in range(1, q):
                t = n-r*d
                good = {0}
                for z in range(1, n+1):
                    if any(z-g in good for g in range(t, z+1) if g % t <= 1):
                        good.add(z)
                assert n not in good
            for fiber, delta in ((interval(q, 1), d*m+1), (chain(m), d*m)):
                graph = subst(base, [fiber]*n)
                assert min(map(len, graph)) == delta
                assert (len(graph)-1-q*delta) == (0 if delta == d*m+1 else q)
                assert max(map(max, dist(fiber))) <= q or fiber == chain(m)
                assert any(len(row) == m-1 for row in fiber) or len(dowker(fiber, q)) == 2**m-1
                assert qfree(fiber, q) and qfree(base, q)
            stats['tight/slack gap tests'] += 1
        # Unequal transitive blocks give small direct, non-opposite collisions.
        if q <= 4:
            left, right = (subst(interval(q, 1), [chain(h) for h in sizes])
                           for sizes in ([2]*m, [1, 3]+[2]*(m-2)))
            assert min(map(len, left)) == 2 and min(map(len, right)) == 1
            for kind in ('min', 'dowker'):
                for p in PRIMES:
                    a, b = (barcode(direct(g, kind, m), p) for g in (left, right))
                    pred = circles(q, 1, kind)
                    pred[0, 0, 1] += m
                    assert a == b == pred
                    stats['block barcode pairs'] += 1


def matching(left, right, eps):
    """Exact bottleneck feasibility, including the diagonal and infinite ends."""
    for k in {x[0] for x in left+right}:
        a, b = ([w[1:] for w in z.elements() if w[0] == k] for z in (left, right))
        x, y = a+[None]*len(b), b+[None]*len(a)

        def ok(u, v):
            if u is None or v is None:
                z = u or v
                return z is None or (z[1] is not None and z[1]-z[0] <= 2*eps)
            return abs(u[0]-v[0]) <= eps and ((u[1] is v[1] is None) or
                   (None not in (u[1], v[1]) and abs(u[1]-v[1]) <= eps))

        # Infinite intervals cannot be matched to the diagonal.
        if sum(t is None for _, t in a) != sum(t is None for _, t in b):
            return False
        mate = {}
        def augment(i, seen):
            for j, v in enumerate(y):
                if j not in seen and ok(x[i], v):
                    seen.add(j)
                    if j not in mate or augment(mate[j], seen):
                        mate[j] = i
                        return True
            return False
        if not all(augment(i, set()) for i in range(len(x))):
            return False
    return True


def check_stability():
    for q in range(2, 6):
        g = interval(q, 1)
        n = len(g)
        h = subst(g, [empty(2)]+[empty(1)]*q)
        proj = (0,)+tuple(range(n))
        dd, ee = dist(g), dist(h)
        eps = max(abs(dd[proj[i]][proj[j]]-ee[i][j]) for i in range(n+1) for j in range(n+1))
        assert eps == n
        for kind in ('dowker', 'plus', 'min', 'max', 'sum', 'flag'):
            a, b = direct(g, kind, 2*n), direct(h, kind, 2*n)
            for p in PRIMES:
                good = matching(barcode(a, p), barcode(b, p), eps*(2 if kind == 'sum' else 1))
                assert good == (kind != 'flag')
                stats['correspondence tests'] += 1
            # An identity correspondence after rational dilation.
            ratio = Fraction(10*q+1, 10*q)
            for p in PRIMES:
                assert matching(barcode(a, p), barcode({w:t*ratio for w, t in a.items()}, p),
                                Fraction(2 if kind == 'sum' else 1, 10))
                stats['dilation tests'] += 1
        for w in laws(n):
            assert min(scores(g, q, w)) >= min(w)
            for v in laws(n):
                tv = sum(abs(x-y) for x, y in zip(w, v))/2
                assert abs(min(scores(g, q, w))-min(scores(g, q, v))) <= q*tv
                stats['score perturbations'] += 1
        for p in PRIMES:
            # Include only degrees whose chain spaces are complete at this cap.
            for k in range(2):
                top = (k+3)*q
                ret = _return_words(dd, 0, top, letters=k+2)
                scaled = {v: b*ratio for v, b in ret.items()}
                a, b = (Counter({x:t for x, t in barcode(c, p, regular=True).items()
                                 if x[0] == k}) for c in (ret, scaled))
                assert matching(a, b, Fraction(k+3, 10))
                stats['rooted dilation tests'] += 1
        assert min(scores(g, q, [Fraction(1, n)]*n)) == 1
        assert min(scores(empty(n), q, [Fraction(1, n)]*n)) == Fraction(1, n)
        assert max(map(max, dd))*(ratio-1) == Fraction(1, 10)


def check_colorful():
    """Join image ranks by Kunneth, compared to actual all-color restrictions."""
    for q in range(2, 5):
        for g in (interval(q, 1), interval(2*q, 1), interval(q, 2)):
            n, dd = len(g), dist(g)
            indeg = reverse(g)
            c = next(r for r in range(1, n+1)
                     if any(all(any(0 < dd[i][j] <= r for j in targets) for i in range(n))
                            for targets in combinations(range(n), q)))
            assert c > 1
            strict = {w: t for w in subs(range(n))
                      if (t := min((max(dd[i][j] for i in w)
                                   for j in range(n) if j not in w), default=INF)) < c}
            for p in PRIMES:
                for first_large in (2, q+1, n+1):
                    detected, small = False, False
                    for w in subs(range(n)):
                        k = len(w)
                        if k < 2:
                            continue
                        a = c-1 if k-1 >= first_large else 1
                        b = c-1 if k >= first_large else 1
                        cells = {s:t for s, t in strict.items() if set(s).issubset(w)}
                        factor = reduced(cells, a, b, p, 1)
                        value = Counter({0: 1})
                        for _ in range(q):
                            value = times(value, factor)
                        rank = value[k-1]
                        if rank:
                            detected = True
                            if k <= q*max(len(row.intersection(w)) for row in indeg):
                                small = True
                            else:
                                for law in laws(n):
                                    z = scores(g, q, law)
                                    assert sum(z[x] for x in w) <= k
                        if n <= 5 and len(w) == n and first_large == q+1:
                            # Literal join, including at mixed grades.
                            full = {}
                            for words in product([()]+list(cells), repeat=q):
                                u = tuple(i*n+x for i, s in enumerate(words) for x in s)
                                if u:
                                    full[u] = max(cells.get(s, 0) for s in words)
                            assert reduced(full, a, b, p, 1) == value
                            stats['direct colorful joins'] += 1
                        stats['colorful restrictions'] += 1
                    assert detected
                    if not small:
                        assert min(map(len, g))*q+1 <= n
                        stats['colorful certificates'] += 1


def check_phases_and_marks():
    for q in range(2, 6):
        for g in (interval(q, 1), interval(q, 2), interval(q+2, 1), chain(q+2)):
            n, dd = len(g), dist(g)
            pairs = list(combinations(range(n), 2))
            girth = min([INF]+[dd[i][j]+dd[j][i] for i, j in pairs])
            assert qfree(g, q)
            onset = min(max(dd[i][j], dd[j][i]) for i, j in pairs)
            assert onset == ((girth+1)//2 if girth < INF else INF)
            first_cycles = [set((x,)+w) for x in range(n) for w in _return_facets(g, x, q)]
            for i, j in pairs:
                assert (dd[i][j]+dd[j][i] == q+1) == any({i, j} <= z for z in first_cycles)
                restrictions = {(i,): 0, (j,): 0}
                for x, y in ((i, j), (j, i)):
                    if dd[x][y] < INF:
                        restrictions[x, y] = dd[x][y]
                a, b = sorted([dd[i][j], dd[j][i]])
                for p in PRIMES:
                    expected = Counter({(0, 0, None): 1})
                    expected[0, 0, a if a < INF else None] += 1
                    if b < INF:
                        expected[1, b, None] += 1
                    assert barcode(restrictions, p) == expected
                    stats['two-label barcodes'] += 1
            flags = direct(g, 'flag', q//2)
            for r in range(q//2+1):
                f = [tuple(sorted(w)) for w, t in flags.items() if t <= r]
                v = set(direct(g, 'min', r))
                assert len(set(f)) == len(f) and set(f) <= v
                assert set(f) <= dowker(g, r) and set(f) <= dowker(reverse(g), r)
                if 3*r <= q:
                    assert set(f) == v
                stats['early comparisons'] += 1
            for w in laws(n):
                for r in range(q+1):
                    for i in range(n):
                        a = sum(w[j] for j in range(n) if 0 < dd[i][j] <= r)
                        b = sum(w[j] for j in range(n) if 0 < dd[j][i] <= q-r)
                        assert a+b <= 1-w[i]
                        stats['mass separation'] += 1
    # Directly reduce both cycle/transitive substitutions up to the last
    # nonterminal grade for a small base satisfying the exact gap test.
    q, d = 2, 2
    base = interval(q, d)
    for fiber in (interval(q, 1), chain(q+1)):
        graph = subst(base, [fiber]*len(base))
        dd = dist(graph)
        for r in range(1, q):
            t = len(base)-r*d
            assert len(base) % t > len(base)//t
        assert any(max(col) <= q for col in zip(*dd))
        # The known full simplex at q closes all finite classes in one step.
        cells = {w:r for r in range(q-1, -1, -1) for w in dowker(graph, r)}
        for p in PRIMES:
            bars = barcode(cells, p)
            ended = Counter()
            for (k, b, e), mult in bars.items():
                ended[k, b, q if k and e is None else e] += mult
            expected = circles(q, d, 'dowker')
            expected[0, 0, 1] += len(graph)-len(base)
            assert ended == expected
            stats['direct tight/slack diagrams'] += 1


def check_measured_bifiltration():
    """Compare nonuniform interval slices against ordinary persistence and a dilation."""
    for q, d in ((2, 2), (3, 1), (3, 2), (4, 1), (5, 1)):
        g = interval(q, d)
        n, dd = len(g), dist(g)
        w, v = list(laws(n))[1:3]
        alpha = Fraction(1, 10*q)
        eps = q*alpha
        eta = sum(abs(x-y) for x, y in zip(w, v))/2
        complexes = [dowker(g, r) for r in range(q+1)]
        profile = [tuple(w[i]/q + sum(w[(i+j) % n] for j in range(1, r*d+1))
                         for i in range(n)) for r in range(q+1)]
        for r in range(q+1):
            for x in range(n):
                source = profile[r][x]
                target = v[x]/q + sum(v[j] for j in range(n)
                                      if 0 < dd[x][j]*(1+alpha) <= r+eps)
                assert abs(source-target) <= eta
                stats['measured shifts'] += 1
            for s in range(r, q+1):
                # A target threshold no greater than the source gives an
                # arbitrary two-level restriction. Cross-check every rank.
                levels = [Fraction(0), Fraction(1, q), min(profile[r]), max(profile[r])]
                for u in levels:
                    for t in {u, min(u, min(profile[s])), Fraction()}:
                        a = {z for z in complexes[r] if min(profile[r][i] for i in z) >= u}
                        b = {z for z in complexes[s] if min(profile[s][i] for i in z) >= t}
                        assert a <= b
                        cells = {z:int(z not in a) for z in b}
                        # Independent interval-window enumeration from (3).
                        for z in subs(range(n)):
                            gap = max(y-x for x, y in zip(z, z[1:]+(z[0]+n,)))
                            assert (z in b) == (gap >= n-s*d and min(profile[s][i] for i in z) >= t)
                        for p in PRIMES:
                            bars = barcode(cells, p)
                            rho = _return_rank_oracle(cells, p)
                            for k in range(n):
                                assert rho(k, 0, 1) == _orbit_bar_rank(bars, k, 0, 1)
                                stats['nonuniform grid ranks'] += 1


def main():
    if not __debug__:
        raise RuntimeError('assertions are required')
    check_intervals()
    check_substitution()
    stats.update(check_returns())
    stats.update(check_bif())
    check_measured_bifiltration()
    check_ch()
    check_colorful()
    check_phases_and_marks()
    check_bands()
    check_blindness()
    check_stability()
    for label, value in sorted(stats.items()):
        print(f'{label} = {value}')
    print('PASS | exact finite tests only | primes 2, 3, 5')


if __name__ == '__main__':
    main()
