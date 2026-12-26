#!/usr/bin/env python3
"""Exact finite tests for Directed Algebraic & Topological Graph Theory 68."""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, product
from math import comb, factorial


if not __debug__:
    raise RuntimeError("Assertions must be enabled")


def increment(row, key, delta):
    row[key] = row.get(key, 0) + delta
    if not row[key]:
        del row[key]


def boundary_ranks(cells, boundary):
    """Each list contains a basis. Check d squared and compute homology."""
    old = {}
    ranks = [0]
    for layer in cells:
        images = {}
        for basis in layer:
            im = boundary(basis)
            square = {}
            for y, a in im.items():
                for z, b in old[y].items():
                    increment(square, z, a*b)
            assert not square
            images[basis] = im
        old = images
        ranks.append(hh_rank(images.values()))
    return [len(layer) - ranks[j+1] - (ranks[j+2] if j+2 < len(ranks) else 0)
            for j, layer in enumerate(cells)]


@lru_cache(None)
def cut_table(length, r, offsets):
    # The word is arbitrary. offsets records all forbidden windows.
    # A clean factorization cuts the interior of every forbidden window.
    masks = [((1 << (r-1)) - 1) << i for i in offsets]
    allowed = {s for s in range(1 << (length-1)) if all(s & m for m in masks)}
    levels = [[] for _ in range(length)]
    for s in allowed:
        levels[s.bit_count()].append(s)

    def boundary(s):
        return {s ^ bit: (-1)**j for j, bit in enumerate(1 << i for i in sep_bits(s))
                if s ^ bit in allowed}

    dims = boundary_ranks(levels, boundary)
    # Independently follow the minimal-prefix resolution.
    start, end, degree = 0, 1, 1
    while end < length:
        nxt = next((i+r for i in offsets if i >= start and i < end), None)
        if nxt is None:
            break
        assert end < nxt < end+r
        start, end, degree = end, nxt, degree+1
    assert dims == [int(j == degree and end == length) for j in range(1, length+1)]
    if length >= 3:
        assert bool(dims[2]) == (len(offsets) == 2 and offsets == (0, length-r)
                                 and r < length < 2*r)
    return tuple(dims)


def pure_degree(j, r):
    return r*(j//2)+(j % 2)


def check_cuts():
    count = 0
    for length in range(1, 10):
        for r in range(2, 8):
            limit = max(0, length-r+1)
            for s in range(1 << limit):
                tab = cut_table(length, r, tuple(sep_bits(s)))
                if s+1 == 1 << limit:
                    assert list(tab) == [int(length == pure_degree(i, r))
                                         for i in range(1, length+1)]
                count += 1
    print(f"Bar cuts: {count} relation masks with ranks and d^2")


def operation(args, r):
    # Suspended sign and unsuspended degree. Internal length is additive.
    if len(args) == 2 and any(x % 2 == 0 for x in args):
        return (-1)**args[0], sum(args)
    if len(args) == r and all(x % 2 for x in args):
        return -1, sum(args)+2-r
    return 0, 0


def check_quadratic():
    # (2.8) directly, with no rewriting. Within each cut space impose the
    # missing-jump relations, then measure the rank modulo the target relations.
    cases = 0
    for q in range(2, 6):
        for d in (1, 2, 3):
            n = q*d+1
            for j in range(2, 5 if d == 3 else 7):
                words = defaultdict(list)
                for w in product(range(1, d+1), repeat=j):
                    words[sum(w) % n].append(w)
                for endpoint, group in words.items():
                    relations = [[] for _ in range(j+1)]
                    merges = [[] for _ in range(j+1)]
                    size = [0]*(j+1)
                    for cuts in range(1 << (j-1)):
                        i = 1+cuts.bit_count()
                        size[i] += len(group)
                        for w in group:
                            if i >= 2:
                                merges[i].append({(cuts ^ (1 << t), w): (-1)**h
                                                  for h, t in enumerate(sep_bits(cuts))})
                            for t in range(j-1):
                                if cuts >> t & 1 or w[t] != d:
                                    continue
                                p = d+w[t+1]
                                relations[i].append({
                                    (cuts, w[:t]+(a, p-a)+w[t+2:]): 1
                                    for a in range(p-d, d+1)})
                    rr = [hh_rank(rows) for rows in relations]
                    maps = [0]*(j+2)
                    for i in range(2, j+1):
                        maps[i] = hh_rank(relations[i-1]+merges[i])-rr[i-1]
                    for i in range(1, j+1):
                        betti = size[i]-rr[i]-maps[i]-maps[i+1]
                        assert betti == (i == j and 1 <= (endpoint-(j-1)*d) % n <= d)
                        cases += 1
    print(f"Quadratic directed cochains: {cases} endpoint bidegrees")


def check_products():
    cases = 0
    for r in range(3, 8):
        # The defining cochains [p] have differential the two-block sum.
        # In the forbidden word, every split is present but no primitive.
        for j in range(2, r+1):
            rho = {(a, j-a): 1 for a in range(1, j)}
            derivative = {}
            for (a, b), coeff in rho.items():
                for i in range(1, a):
                    increment(derivative, (i, a-i, b), coeff)
                for i in range(1, b):
                    increment(derivative, (a, i, b-i), -coeff)
            assert not derivative
            assert rho[1, j-1] == 1
            assert cut_table(j, r, (0,) if j == r else ())[1] == int(j == r)
        # Exhaust the parity patterns at all possible arities of B squared.
        for size in (3, r+1, 2*r-1):
            for degrees in product((1, 2), repeat=size):
                total = 0
                for arity in (2, r):
                    for i in range(size-arity+1):
                        sign, inner = operation(degrees[i:i+arity], r)
                        if not sign:
                            continue
                        outer_sign, out = operation(degrees[:i]+(inner,)+degrees[i+arity:], r)
                        if outer_sign:
                            assert pure_degree(out, r) == sum(pure_degree(x, r) for x in degrees)
                            total += sign * outer_sign * (-1)**(sum(degrees[:i])-i)
                assert total == 0
                cases += 1
    print(f"Higher operations: {cases} signed identities and positive-cut obstructions")


def check_substitution():
    cases = 0
    for q in range(2, 7):
        N = q+1
        sizes = [N, 2]+[1]*(N-2)
        vs = [(i, a) for i, size in enumerate(sizes) for a in range(size)]
        inside = {v: ([(0, (v[1]+1) % N)] if v[0] == 0 else []) for v in vs}
        rows = {v: inside[v]+[u for u in vs if u[0] == (v[0]+1) % N] for v in vs}
        for x in vs:
            direct = Counter([x])
            runs = [direct]
            for j in range(1, 2*N+2):
                nxt = Counter()
                for y, c in direct.items():
                    for z in rows[y]:
                        nxt[z] += c
                direct = nxt
                # Last crossing followed by an internal run of length t.
                alt = Counter()
                if x[0] == 0:
                    alt[0, (x[1]+j) % N] += 1
                for t in range(j):
                    for y, c in runs[j-t-1].items():
                        i = (y[0]+1) % N
                        if i == 0 or t == 0:
                            for a in range(sizes[i]):
                                alt[i, a] += c
                assert direct == alt
                runs.append(alt)
                if j < N:
                    assert not direct[x]
                if j == N:
                    assert direct[x] == int(x[0] == 0) + (2*N)//sizes[x[0]]
                cases += 1
            # Close each cross arrow in all possible ways.
            for z in rows[x]:
                if z[0] == x[0]:
                    continue
                ways = Counter([z])
                for _ in range(q):
                    nxt = Counter()
                    for y, c in ways.items():
                        for w in rows[y]:
                            nxt[w] += c
                    ways = nxt
                assert ways[x] == 2*N//(sizes[x[0]]*sizes[z[0]])
        for d in range(1, 5):
            n = q*d+1
            counts = Counter({0: 1})
            for _ in range(q):
                counts = Counter({i: sum(counts[(i-h) % n] for h in range(1, d+1))
                                  for i in range(n)})
            assert [counts[-a % n] for a in range(1, d+1)] == [
                comb(q+a-2, q-1) for a in range(1, d+1)]
            assert all((j+d-1)//d+(n-j+d-1)//d == N for j in range(1, n))
    print(f"Substitution: {cases} start/length tables, 20 interval return counts")


def operad_graph(adj, cobar):
    n = len(adj)
    V = (1 << n)-1
    cols = [sum(1 << j for j, row in enumerate(adj) if (row >> i) & 1) for i in range(n)]
    modules = [s for s in range(1, V) if s.bit_count() > 1
               and all((r & s) in (0, s) for i in sep_bits(V ^ s) for r in (adj[i], cols[i]))]
    chains = [[] for _ in range(n-1)]

    def visit(face, pool):
        chains[len(face)].append(face)
        for i, a in enumerate(pool):
            visit(face+(a,), [b for b in pool[i+1:] if (a & b) in (0, a, b)])

    visit((), modules)
    hom = boundary_ranks(chains, lambda face: {face[:i]+face[i+1:]: (-1)**i
                                              for i in range(len(face))})
    expected = [0]*(n-1)
    if not modules:
        expected[0] = 1
    elif not any(adj):
        expected[-1] = factorial(n-1)
    elif sorted(r.bit_count() for r in adj) == list(range(n)):
        expected[-1] = 1
    assert hom == expected
    if cobar:
        layers = [[] for _ in range(n-1)]
        for faces in chains:
            for face in faces:
                for k in range(len(face)+1):
                    for unmarked in combinations(face, k):
                        layers[k].append((face, unmarked))

        def cobound(pair):
            face, unmarked = pair
            row = {}
            for i, x in enumerate(unmarked):
                new = unmarked[:i]+unmarked[i+1:]
                row[tuple(v for v in face if v != x), new] = (-1)**i
                row[face, new] = -(-1)**i
            return row

        assert boundary_ranks(layers, cobound) == [1]+[0]*(n-2)


def check_operad():
    cases = 0
    for n in range(2, 5):
        pairs = list(combinations(range(n), 2))
        for colors in product((0, 1, 2), repeat=len(pairs)):
            adj = [0]*n
            for (x, y), c in zip(pairs, colors):
                if c == 1:
                    adj[x] |= 1 << y
                elif c == 2:
                    adj[y] |= 1 << x
            operad_graph(adj, True)
            cases += 1
    for n in (5, 6):
        operad_graph([0]*n, n == 5)
        operad_graph([(1 << i)-1 for i in range(n)], True)
    print(f"Operadic bar: {cases+4} labeled composites, {cases+3} cobar complexes")


# Sparse integer elimination and the truncated bimodule resolution.
def hh_rank(rows):
    """Fraction-free elimination on sparse rows with arbitrary tuple keys."""
    basis = {}
    for raw in rows:
        row = dict(raw)
        while row:
            col = min(row)
            if col not in basis:
                basis[col] = row
                break
            pivot = basis[col]
            a, b = row[col], pivot[col]
            row = {j: b * x for j, x in row.items()}
            for j, y in pivot.items():
                value = row.get(j, 0) - a * y
                if value:
                    row[j] = value
                else:
                    row.pop(j, None)
    return len(basis)


def hh_words(n, d, limit):
    words = [{(i, i): [(i,)] for i in range(n)}]
    for _ in range(limit):
        level = {}
        for (i, j), paths in words[-1].items():
            for h in range(1, d + 1):
                k = (j + h) % n
                level.setdefault((i, k), []).extend(w + (k,) for w in paths)
        words.append(level)
    return words


def hh_delta_rows(words, r, b):
    for ends, paths in words[r + 1].items():
        for w in paths:
            for v in words[b + 1].get(ends, ()):
                row = {}
                if w[1] == v[1]:
                    row[w[1:], v[1:]] = 1
                if w[-2] == v[-2]:
                    col = (w[:-1], v[:-1])
                    if col in row:
                        del row[col]
                    else:
                        row[col] = -1
                if row:
                    yield row


def hh_check_interval(q, d):
    n, N = q * d + 1, q + 1
    words = hh_words(n, d, N + 1)
    steps = [[1] + [0] * (n - 1)]
    for _ in range(N + 1):
        steps.append([sum(steps[-1][(j - a) % n] for a in range(1, d + 1))
                      for j in range(n)])

    def pairs(a, b):
        count = sum(len(paths) * len(words[b].get(ends, ()))
                    for ends, paths in words[a].items())
        assert count == n * sum(x * y for x, y in zip(steps[a], steps[b]))
        return count

    incidence = hh_rank({i: 1, j: -1} for i, j in words[1])
    assert incidence == n - 1
    for r in (2, N):
        eps = int(r == N and d == 1)
        h1 = sum(pairs(1, b) for b in range(1, r)) - incidence
        h2 = sum(pairs(r, b) for b in range(r))
        h3 = sum(pairs(r + 1, b) for b in range(r))
        for b in range(r - 1):
            rank = hh_rank(hh_delta_rows(words, r, b))
            assert rank == pairs(r, b) - (eps if b == 0 else 0)
            h2 -= rank
            h3 -= rank
        # Rows of the even boundary read on the periodic 2r-segments.
        cuts = []
        for i in range(n):
            for loop in words[r + 1].get((i, i), ()):
                segment = loop + loop[1:r]
                row = {}
                for j in range(r):
                    block = segment[j:j + r + 2]
                    assert block[0] == block[-1]
                    assert segment[:j] + segment[j + r + 1:] == segment[:r]
                    row[block] = row.get(block, 0) + 1
                cuts.append(row)
        rank = hh_rank(cuts)
        assert rank == pairs(r + 1, 0)
        h3 -= rank
        assert h2 == pairs(r, r - 1) + eps
        assert h3 == sum(pairs(r + 1, b + 1) - pairs(r, b)
                         for b in range(r - 1)) + eps
        if eps:
            assert (h1, h2, h3) == (1, 1, 1)
    for h in range(d + 1, n):
        shortest = next(a for a in range(1, q) if (h, 0) in words[a])
        assert shortest == (n - h + d - 1) // d
    if d == 1:
        return

    def path(ds):
        p = (0,)
        for a in ds:
            p += ((p[-1] + a) % n,)
        assert p in words[len(ds)][0, p[-1]]
        return p

    word = path([1] * (N + 1))
    first = word[:-1]
    mid = path([2] + [1] * (N - 2))
    second = path([2] + [1] * (N - 1))
    out = path([2] + [1] * (N - 3) + [2])
    corrections = {first: mid, second: out}
    for w, v in corrections.items():
        assert w[-1] == v[-1] and v not in (w[:-1], w[1:])
    assert word[1:] not in corrections
    assert corrections[corrections[first] + word[-1:]] == out
    assert out[1] != word[1] and out[-2] != word[-2]


def hh_check_sliding_component(r):
    # Directed line with a shortcut h -> r. All r-windows shorten together.
    b = r // 2
    h = b - 1
    L = r + h
    words = [{(i, i): [(i,)] for i in range(L + 1)}]
    for _ in range(r + 1):
        level = {}
        for (i, j), paths in words[-1].items():
            exits = ([j + 1] if j < L else []) + ([r] if j == h else [])
            for k in exits:
                level.setdefault((i, k), []).extend(w + (k,) for w in paths)
        words.append(level)
    pairs = sum(len(paths) * len(words[b].get(ends, ()))
                for ends, paths in words[r].items())
    assert pairs == h + 1 and hh_rank(hh_delta_rows(words, r, b)) == h

    def mult(x, y):
        w = x + y[1:]
        if len(w) <= r:
            return 0, w
        assert h in w and r in w and w == tuple(range(w[0], w[-1] + 1))
        short = tuple(range(w[0], h + 1)) + tuple(range(r, w[-1] + 1))
        assert len(short) <= r
        return 1, short

    starts = [[] for _ in range(L + 1)]
    for layer in words[1:r]:
        for (i, _), paths in layer.items():
            starts[i].extend(paths)
    for paths in starts:
        for x in paths:
            for y in starts[x[-1]]:
                a, xy = mult(x, y)
                for z in starts[y[-1]]:
                    c, yz = mult(y, z)
                    d, left = mult(xy, z)
                    e, right = mult(x, yz)
                    assert (a + d, left) == (c + e, right)


def check_deformations():
    cases = [(q, d) for q in range(2, 7) for d in (1, 2)]
    cases += [(q, 3) for q in range(2, 5)]
    for q, d in cases:
        hh_check_interval(q, d)
    for r in range(3, 9):
        hh_check_sliding_component(r)
    print("Hochschild ranks and deformation walls:", len(cases), "intervals, 6 DAGs")

# Section 8. Missing matchings, fractional prices and strict cycle tilt.
def sep_bits(mask):
    while mask:
        v = mask & -mask
        mask ^= v
        yield v.bit_length() - 1


def sep_graph(q, variant):
    d, g = 16*q, q+1
    L = q*d+1
    layers = [((1 << L)-1) << (i*L) for i in range(g)]
    if variant == '*':
        layers[1] ^= 1 << (L+3)
    vertices = sum(layers)
    rows, cols = [0]*(g*L), [0]*(g*L)
    for x in sep_bits(vertices):
        i, a = divmod(x, L)
        j = (i+1) % g
        internal = sum(1 << (i*L+(a+s) % L) for s in range(1, d+1))
        rows[x] = (internal & layers[i]) | (layers[j] & ~(1 << (j*L+a)))
    rows[L-d] ^= 1
    rows[q*L+1] ^= 1 if variant == '-' else 2
    for x in sep_bits(vertices):
        for y in sep_bits(rows[x]):
            cols[y] |= 1 << x
    return d, L, layers, vertices, rows, cols


def sep_structure(q, variant, d, L, layers, vertices, rows, cols):
    g = q+1
    points = list(sep_bits(vertices))
    assert vertices.bit_count() == g*L - int(variant == '*')
    assert all(not (rows[x] & (1 << x)) for x in points)
    assert rows[L-d].bit_count() != cols[L-d].bit_count()
    assert rows[0] & 2 and not cols[0] & ~cols[1]
    assert len({rows[x].bit_count() for x in points}) > 1
    assert len({cols[x].bit_count() for x in points}) > 1
    maxload = 1 + q*max(cols[x].bit_count() for x in points)
    assert maxload == g*L - (q if variant == '-' else 0)

    # Directly check the hypotheses used in the layer and shortcut proofs.
    for i, layer in enumerate(layers):
        after = layers[(i+1) % g]
        missing = []
        for x in sep_bits(layer):
            assert not rows[x] & ~(layer | after)
            assert all(1 <= (y-x) % L <= d for y in sep_bits(rows[x] & layer))
            for s in (1, 2, 3):
                y = i*L+(x+s) % L
                assert not (layer >> y) & 1 or (rows[x] >> y) & 1
            assert (rows[x] & after).bit_count() >= L-2
            assert (cols[x] & layer).bit_count() <= d
            missing.append(after & ~rows[x])
        assert len(set(missing)) == len(missing)
        assert max((layer & ~cols[y]).bit_count() for y in sep_bits(after)) <= 2
    for data in (rows, cols):
        reached = todo = 1
        while todo:
            bit = todo & -todo
            extra = data[bit.bit_length()-1] & ~reached
            todo = (todo ^ bit) | extra
            reached |= extra
        assert reached == vertices
    if q == 2:
        # Independently close every pair under external distinguishers.
        for a in points:
            split = [(rows[a] ^ r) | (cols[a] ^ c) for r, c in zip(rows, cols)]
            for b in points:
                if b >= a:
                    break
                todo = 1 << b
                included = todo | (1 << a)
                while todo and included != vertices:
                    bit = todo & -todo
                    extra = split[bit.bit_length()-1] & ~included
                    todo = (todo ^ bit) | extra
                    included |= extra
                assert included == vertices


def sep_prices(q, d, L, layers, vertices, rows, cols):
    from fractions import Fraction
    from math import lcm
    h = d-2
    alpha = Fraction(1, 2*q)
    beta = (1-h*alpha/(L-1))/(L-2)
    assert 1+(q-1)*L*beta < q
    count = 0
    for step, out, inc in [(1, rows, cols), (-1, cols, rows)]:
        for r in sep_bits(vertices):
            if q > 3 and r % L not in (0, 1, 3, L-d):
                continue
            root = layers[r//L]
            prev = layers[(r//L-step) % (q+1)]
            middle = vertices ^ root ^ prev
            eligible = prev & ~inc[r]
            reserved = 1 << r
            pool = prev
            for tail in sep_bits(eligible):
                reserved |= root & ~out[tail]
                pool &= out[tail]
            assert reserved.bit_count() <= 2 and pool.bit_count() >= h
            group = root ^ reserved
            while pool.bit_count() > h:
                pool &= pool-1
            a, b, c = alpha/group.bit_count(), beta, (1-alpha)/h
            assert a*group.bit_count()+b*middle.bit_count()+c*h < q
            den = lcm(a.denominator, b.denominator, c.denominator)
            aa, bb, cc = [int(den*t) for t in (a, b, c)]
            for tail in sep_bits(vertices & ~inc[r]):
                row = out[tail]
                cost = (aa*(row & group).bit_count() + bb*(row & middle).bit_count()
                        + cc*(row & pool).bit_count())
                assert cost >= den
            count += 1
    return count


def sep_tilt(q, L, vertices, rows, cols):
    g, B = q+1, 8*(L-3)
    cycles = []
    for s in range(L):
        base = [i*L+(s+i) % L for i in range(g)]
        if s != 2:
            cycles.append((base, B if s else 7*(L-3)))
        else:
            for b in range(L):
                if b not in (2, 3, 4):
                    cycles.append(([base[0], L+b]+base[2:], 8))
    masks, covered = [], 0
    for cyc, weight in cycles:
        assert all((rows[x] >> y) & 1 for x, y in zip(cyc, cyc[1:]+cyc[:1]))
        mask = sum(1 << x for x in cyc)
        assert mask.bit_count() == g
        masks.append((mask, weight))
        covered |= mask
    assert covered == vertices
    total = sum(w for _, w in masks)
    assert total == B*L - B//8
    den = 100*q*L
    powers = [(den+1)**i * den**(2*q-i) for i in range(2*q+1)]
    for u in sep_bits(vertices):
        hist = [0]*(2*q+1)
        for mask, weight in masks:
            k = ((mask >> u) & 1)+q*(mask & cols[u]).bit_count()
            hist[k] += weight
        deficit = g*total - sum(i*t for i, t in enumerate(hist))
        assert 16*deficit >= q*B
        if u in (1, 2*L+3):
            assert 8*deficit == (q-1)*B
        assert sum(a*b for a, b in zip(hist, powers)) < powers[g]*total


def check_separations():
    prices = 0
    for q in range(2, 6):
        for variant in ('+', '-', '*'):
            obj = sep_graph(q, variant)
            sep_structure(q, variant, *obj)
            prices += sep_prices(q, *obj)
            d, L, layers, vertices, rows, cols = obj
            if variant == '*':
                sep_tilt(q, L, vertices, rows, cols)
    print(f"Prime separations: 12 graphs, {prices} priced roots, 4 strict tilts")

# Section 9. Two endpoint marginals, a four-entry switch and the game.
def blind_rows(n, switches):
    c, x, y, z = [[b*n + i % n for i in range(n + 5)] for b in range(4)]
    rows = [None] * (4*n)
    for i in range(n):
        rows[c[i]] = (c[i+1], c[i+2], x[i], y[i], z[i])
        rows[x[i]] = (c[i+2], c[i+3], z[i+2] if i in switches else c[i+4],
                      z[i], z[i+1])
        rows[y[i]] = (c[i+1], c[i+2], c[i+3], z[i+1],
                      c[i+4] if i in switches else z[i+2])
        rows[z[i]] = (c[i+2], c[i+3], c[i+4], z[i+1], z[i+2])
    return rows


def blind_structure(q, n, rows):
    vertices = range(4*n)
    incoming = [[] for _ in vertices]
    for i, row in enumerate(rows):
        assert i not in row and len(set(row)) == len(row) == 5
        for j in row:
            incoming[j].append(i)
    assert list(map(len, incoming)) == [11]*n + [1]*(2*n) + [7]*n
    for root in vertices:
        seen = {root}
        frontier = {root}
        for _ in range(q):
            frontier = {j for i in frontier for j in rows[i]}
            assert root not in frontier
            seen.update(frontier)
        while frontier:
            frontier = {j for i in frontier for j in rows[i]} - seen
            seen.update(frontier)
        assert len(seen) == 4*n

    outmask = [sum(1 << j for j in row) for row in rows]
    inmask = [sum(1 << j for j in row) for row in incoming]
    full = (1 << (4*n)) - 1
    for i in vertices:
        split = [(outmask[i] ^ outmask[j]) | (inmask[i] ^ inmask[j])
                 for j in vertices]
        for j in range(i):
            included = (1 << i) | (1 << j)
            pending = 1 << j
            while included != full and pending:
                bit = pending & -pending
                extra = split[bit.bit_length()-1] & ~included
                included |= extra
                pending = (pending ^ bit) | extra
            assert included == full
    return incoming


def blind_game(q, n, rows, incoming, switches):
    from fractions import Fraction
    assert [int(j < n) + q*sum(i < n for i in incoming[j])
            for j in range(4*n)] == [n]*n + [q]*(3*n)
    scores = [int(i < n) + q*sum(j < n for j in row)
              for i, row in enumerate(rows)]
    assert {i for i, s in enumerate(scores) if s < n} == {n+i for i in switches}
    if not switches:
        assert min(scores) == n
        return

    # Solve F^t b = e_{i+2}+e_{i+3} over the rationals.
    i = min(switches)
    targets = {(i+2) % n, (i+3) % n}
    aug = [[Fraction(int(r == s) + q*int(r in rows[s])) for s in range(n)]
           + [Fraction(int(r in targets))] for r in range(n)]
    for r in range(n):
        pivot = aug[r][r]  # Every leading principal determinant is 1 mod q.
        assert pivot
        aug[r] = [a / pivot for a in aug[r]]
        for s in range(n):
            t = aug[s][r]
            if s != r and t:
                aug[s] = [a - t*b for a, b in zip(aug[s], aug[r])]
    b = [row[-1] for row in aug]
    assert sum(b) == Fraction(2, n)
    K = 1 + q*max(map(abs, b))
    eps = Fraction(1, 4*n*q) / K
    p = [(1-eps/n)/n - q*eps*a for a in b] + [Fraction(0)]*(3*n)
    p[n+i] = eps
    assert sum(p) == 1 and min(p) >= 0
    load = [p[j] + q*sum(p[h] for h in col) for j, col in enumerate(incoming)]
    assert load[:n] == [1-eps/n]*n and max(load[n:]) < 1-eps/n < 1


def blind_powers(rows, limit):
    size = len(rows)
    matrix = [[int(i == j) for j in range(size)] for i in range(size)]
    yield matrix
    for _ in range(limit):
        matrix = [list(map(sum, zip(*(matrix[j] for j in row)))) for row in rows]
        yield matrix


def check_blindness():
    graphs = pairs = powers = 0
    for q in range(2, 7):
        n = 2*q+1
        size = 4*n
        base = blind_rows(n, set())
        ref = list(blind_powers(base, size))
        for switches in (set(), {0}, {n-1}, set(range(n)), set(range(0, n, 2))):
            rows = blind_rows(n, switches)
            incoming = blind_structure(q, n, rows)
            blind_game(q, n, rows, incoming, switches)
            graphs += 1
            pairs += size*(size-1)//2
            if not switches:
                continue
            # Construct the signed difference from actual changed bits.
            delta = {}
            for i, row in enumerate(rows):
                add = set(row) - set(base[i])
                drop = set(base[i]) - set(row)
                if add or drop:
                    assert len(add) == len(drop) == 1
                    delta[i] = (add.pop(), drop.pop())
            assert len(delta) == 2*len(switches)
            for h in switches:
                r, s = delta[n+h]
                assert delta[2*n+h] == (s, r)
                assert len({n+h, 2*n+h, r, s}) == 4
                assert r not in delta and s not in delta
                assert incoming[n+h] == incoming[2*n+h] == [h]
            # Power comparison through the matrix order suffices for the
            # characteristic polynomial by the Newton identities.
            for j, matrix in enumerate(blind_powers(rows, size)):
                assert list(map(sum, matrix)) == [5**j]*size
                assert list(map(sum, zip(*matrix))) == list(map(sum, zip(*ref[j])))
                assert sum(matrix[i][i] - ref[j][i][i] for i in range(size)) == 0
                for i in range(size):
                    if j and i in delta:
                        r, s = delta[i]
                        assert matrix[i] == [a+b-c for a, b, c in
                                             zip(ref[j][i], ref[j-1][r], ref[j-1][s])]
                    else:
                        assert matrix[i] == ref[j][i]
                powers += 1
    print(f"Blindness: {graphs} graphs, {pairs} pair closures, {powers} power comparisons")


def check_path_cochains():
    # The allowed-boundary kernel and the boundary rank on that kernel.
    sample = 0
    for q in range(2, 6):
        for d in (1, 2, 3):
            n = q*d+1
            walks = [(x,) for x in range(n)]
            dimensions, ranks = [n], [0]
            for j in range(1, 5):
                shorter = set(walks)
                walks = [w+((w[-1]+i) % n,) for w in walks for i in range(1, d+1)]
                allowed, forbidden = defaultdict(dict), defaultdict(dict)
                for w in walks:
                    for i in range(len(w)):
                        face = w[:i]+w[i+1:]
                        table = allowed if face in shorter else forbidden
                        increment(table[face], w, (-1)**i)
                f_rank = hh_rank(forbidden.values())
                dimensions.append(len(walks)-f_rank)
                ranks.append(hh_rank([*forbidden.values(), *allowed.values()])-f_rank)
            assert [dimensions[i]-ranks[i]-ranks[i+1] for i in range(4)] == [1, 1, 0, 0]
            sample += 1

    # Entries 12,23,34,13,24,14 of upper unitriangular matrices.
    identity = (0,)*6

    def mul(x, y):
        a, b, c, u, v, w = x
        d, e, f, r, s, t = y
        return a+d, b+e, c+f, u+r+a*e, v+s+b*f, w+t+a*s+u*f

    def inv(x):
        a, b, c, u, v, w = x
        y = (-a, -b, -c, a*b-u, b*c-v, -w+a*v+u*c-a*b*c)
        assert mul(x, y) == mul(y, x) == identity
        return y

    def comm(x, y):
        return mul(mul(x, y), mul(inv(x), inv(y)))

    for extra in product((-1, 0, 1), repeat=4):
        a, b = (1, 1, 0, *extra[:2], 0), (0, 0, 1, *extra[2:], 0)
        assert comm(a, b)[3:5] == (0, 1)
        assert comm(a, comm(a, b)) == (0, 0, 0, 0, 0, 1)
    a, b = (1, 1, 0, 0, 0, 0), (0, 0, 1, 0, 0, 0)
    c = comm(a, b)
    # Build (5.5) and flat labels modulo entry 14.
    labels = {}
    faces = set()

    def edge(u, v, mat):
        assert u != v
        assert labels.get((u, v), mat)[:5] == mat[:5]
        labels[u, v], labels[v, u] = mat, inv(mat)

    def triangle(x, y, z):
        assert mul(labels[x, y], labels[y, z])[:5] == labels[x, z][:5]
        for h in (1, 2, 3):
            faces.update(frozenset(s) for s in combinations([x, y, z], h))

    loops = {}
    for i, mat in enumerate((a, b, c), 1):
        loop = [0, 3*i-2, 3*i-1, 3*i, 0]
        loops[i], loops[-i] = loop, loop[::-1]
        for x, y in zip(loop, loop[1:]):
            edge(x, y, mat if y == 0 else identity)
    start = 10
    relators = ((1, 2, -1, -2, -3), (1, 3, -1, -3), (2, 3, -2, -3))
    for word in relators:
        vs = [x for h in word for x in loops[h][:-1]]
        ws = list(range(start, start+len(vs)))
        center = start+len(vs)
        start = center+1
        spoke = identity
        for i, x in enumerate(vs):
            j = (i+1) % len(vs)
            y, u, v = vs[j], ws[i], ws[j]
            edge(x, u, identity)
            edge(y, v, identity)
            edge(x, v, labels[x, y])
            edge(u, v, labels[x, y])
            edge(center, u, spoke)
            spoke = mul(spoke, labels[x, y])
            edge(center, v, spoke)
            triangle(x, y, v)
            triangle(x, u, v)
            triangle(center, u, v)
        assert spoke[:5] == identity[:5]

    def flag_label(x, y):
        return identity if min(x) == min(y) else labels[min(x), min(y)]

    flags = 0
    for f in faces:
        if len(f) != 3:
            continue
        for two in combinations(f, 2):
            e = frozenset(two)
            assert e in faces
            for x in e:
                vertex = frozenset([x])
                assert vertex in faces
                assert mul(flag_label(vertex, e), flag_label(e, f))[:5] == flag_label(vertex, f)[:5]
                flags += 1
    print(f"Path cochains: {sample} intervals, {flags} flags, 81 commutator lifts")


def neighbor_union(rows):
    # Many intervals share blocks of consecutive vertices. Cache the union
    # over 32-bit pieces of a frontier instead of listing every set bit again.
    @lru_cache(maxsize=8192)
    def block(pos, bits):
        out = 0
        for k in sep_bits(bits):
            out |= rows[pos+k]
        return out

    def expand(mask):
        out = 0
        while mask:
            pos = ((mask & -mask).bit_length()-1) & ~31
            bits = (mask >> pos) & 0xffffffff
            out |= block(pos, bits)
            mask ^= bits << pos
        return out
    return expand


def reach_layers(expand, vertices, root, q):
    seen = front = 1 << root
    spheres = [front]
    for _ in range(q):
        nxt = expand(front)
        assert not (nxt >> root) & 1
        front = nxt & ~seen
        spheres.append(front)
        seen |= front
        assert not seen & ~vertices
    return spheres


def check_certificate_families():
    tests = pairs = 0
    for q in range(2, 6):
        for variant in ("+", "-", "*"):
            d, L, layers, vertices, rows, cols = sep_graph(q, variant)
            n = vertices.bit_count()
            B = 2*q+4
            # Count the missing co-return partners by the two directed distances.
            # Checking the two size regimes in (7.3) avoids exponential enumeration.
            assert 7*(q*L-d-2-B) > 16*(q-1)*B
            outgoing, incoming = neighbor_union(rows), neighbor_union(cols)
            for root in sep_bits(vertices):
                forward = reach_layers(outgoing, vertices, root, q)
                reverse = reach_layers(incoming, vertices, root, q)
                good = sum(forward[j] & reverse[q+1-j] for j in range(1, q+1))
                assert good.bit_count() >= n-1-B
                pairs += n-1
                eligible = vertices & ~cols[root] & ~(1 << root)
                assert eligible.bit_count() >= q*L-d-2
                if variant != "*":
                    assert eligible.bit_count() >= (q-1)*cols[root].bit_count()
            if variant != "*":
                den = 100*q*L
                powers = [(den+1)**i * den**(2*q-i) for i in range(2*q+1)]
                masks = []
                for s in range(L):
                    cycle = [i*L+(s+i) % L for i in range(q+1)]
                    assert all((rows[x] >> y) & 1 for x, y in zip(cycle, cycle[1:]+cycle[:1]))
                    masks.append((sum(1 << x for x in cycle), 7 if variant == "+" and s == 0 else 8))
                for y in sep_bits(vertices):
                    diff = 0
                    for mask, coeff in masks:
                        load = ((mask >> y) & 1)+q*(mask & cols[y]).bit_count()
                        diff += coeff*(powers[q+1]-powers[load])
                    assert diff > 0
            if variant == "-":
                # Compute both actual marginals, even and odd, by appending arrows.
                totals = []
                for incidence in (rows, cols):
                    # Compute neighborhood sums from layer totals, subtracting
                    # holes. Use the actual adjacency masks in both orientations.
                    adj = []
                    for i, mask in enumerate(incidence):
                        A = layers[i//L]
                        j = (i//L + (1 if incidence is rows else -1)) % (q+1)
                        adj.append((j, list(sep_bits(mask & A)),
                                    list(sep_bits(layers[j] & ~mask))))
                    v = [1]*n
                    for level in range(q+2):
                        sums = [sum(v[j*L:(j+1)*L]) for j in range(q+1)]
                        w = [sums[j] + sum(map(v.__getitem__, within))
                             - sum(map(v.__getitem__, absent)) for j, within, absent in adj]
                        if level < q+1:
                            v = w
                    totals.append(sum(v))
                    assert min(v) > 0 and max(v)+q*max(w) < sum(v)
                assert totals[0] == totals[1]
            tests += 1
    print(f"Return cuts: {tests} graphs, {pairs} ordered pairs, 8 further strict tilts")


def check_collisions_and_minors():
    for q in range(2, 9):
        N = q+1
        d = 100*q
        L = 4*q*d
        m = 2*L
        assert q*(m-4*N+1) > 3*L
        assert (d+1)**N * (1+q*(d+1)) < L*d**N
        assert m <= d**2
        # Example 7.4. Use sliding sums on the long interval and explicit
        # splices at both ends of the two cross arrows. Keep linear storage.
        totals = []
        for step in (-1, 1):
            dense, sparse = [1]*L, [1]*m
            for j in range(1, N+2):
                old = dense
                scan = old[-d:]+old if step < 0 else old+old[:d]
                begin = 0 if step < 0 else 1
                window = sum(scan[begin:begin+d])
                dense = [window]
                for i in range(begin, begin+L-1):
                    window += scan[i+d] - scan[i]
                    dense.append(window)
                if step < 0:
                    dense[0] += sparse[2*N]
                    sparse = [sparse[-1]+old[0]+sum(sparse[2*N:m-2*N+1])] + sparse[:-1]
                    if j == 1:
                        assert q*sparse[0]+1 > 3*L
                else:
                    dense[0] += sparse[0]
                    hub = sparse[0]
                    sparse = sparse[1:]+[hub]
                    for i in range(2*N, m-2*N+1):
                        sparse[i] += hub
                    sparse[2*N] += old[0]
                if j == N:
                    top = max(max(dense), max(sparse))
                    total = sum(dense)+sum(sparse)
                    totals.append(total)
                    assert total >= L*d**N and top <= (d+1)**N
                if j == N+1:
                    assert top+q*max(max(dense), max(sparse)) < total
        assert totals[0] == totals[1]
        # Full marginal Newton reconstruction on an irregular switch graph.
        rows = blind_rows(2*q+1, {0})
        counts = [1]*len(rows)
        for _ in range(N):
            nxt = [0]*len(rows)
            for i, row in enumerate(rows):
                for j in row:
                    nxt[j] += counts[i]
            counts = nxt
        moments = [sum(x**j for x in counts) for j in range(len(rows)+1)]
        E = [1]
        for j in range(1, len(rows)+1):
            rhs = sum((-1)**(i-1)*E[j-i]*moments[i] for i in range(1, j+1))
            assert rhs % j == 0
            E.append(rhs//j)
        poly = [1]
        for x in counts:
            poly = [a+x*b for a, b in zip(poly+[0], [0]+poly)]
        assert poly == E
        # A two-row volume on q+2 disjoint return words with one extra join.
        h = q+2
        R = [(1, i) for i in range(h)]
        for target in range(h):
            values = [2**(N*int(i == target)+q*N*int(i == 0 and target == 1))
                      for i in range(h)]
            s00, s01, s11 = (sum(t*x**j for t, (_, x) in zip(values, R)) for j in range(3))
            assert s00*s11-s01*s01 == sum((i-j)**2*values[i]*values[j]
                                           for i, j in combinations(range(h), 2))
    print("Collision polynomials and squared minors: 7 cutoffs")


def main():
    check_cuts()
    check_quadratic()
    check_products()
    check_substitution()
    check_operad()
    check_path_cochains()
    check_deformations()
    check_separations()
    check_certificate_families()
    check_collisions_and_minors()
    check_blindness()
    print("All finite exact checks passed.")


if __name__ == "__main__":
    main()
