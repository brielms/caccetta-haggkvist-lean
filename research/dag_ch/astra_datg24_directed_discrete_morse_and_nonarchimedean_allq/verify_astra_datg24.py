"""Exact finite checks for DATG 24. Run with Python 3.10+ and assertions enabled."""
from collections import Counter, defaultdict, deque
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb, gcd, prod
from resource import RUSAGE_SELF, getrusage


if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


# Directed flags, first returns, and the restricted page differential


def mo_interval(n, d):
    return {i: {(i + a) % n for a in range(1, d + 1)} for i in range(n)}


def mo_flags(graph):
    """Generate flags by extending their forced forward order, including ∅."""
    faces = set()

    def extend(face, candidates):
        assert face not in faces
        faces.add(face)
        for v in candidates:
            extend(face | {v}, candidates & graph[v])

    extend(frozenset(), set(graph))
    return faces


def mo_matching(faces, pairs, expected):
    """Keys of expected are face sizes. Topologically sort every Hasse arrow."""
    mate = {}
    for low, high in pairs:
        assert low in faces and high in faces and low < high and len(high) == len(low) + 1
        assert low not in mate and high not in mate
        mate[low], mate[high] = high, low
    assert Counter(len(f) for f in faces if f not in mate) == expected
    indeg = dict.fromkeys(faces, 0)
    for f in faces:
        for v in f:
            child = f - {v}
            if child or child in faces:
                indeg[f if mate.get(f) == child else child] += 1
    ready = [f for f in faces if not indeg[f]]
    seen = 0
    while ready:
        f = ready.pop()
        seen += 1
        outgoing = [f - {v} for v in f]
        if f in mate and f < mate[f]:
            outgoing.append(mate[f])
        for h in outgoing:
            if h not in faces or (h < f and mate.get(f) == h):
                continue
            indeg[h] -= 1
            if not indeg[h]:
                ready.append(h)
    assert seen == len(faces)
    return mate


def mo_span(f, n, d):
    first, = [i for i in f if all((j - i) % n <= d for j in f)]
    return first, max((j - first) % n for j in f)


def mo_rim(faces, n, d):
    for f in faces:
        if len(f) >= 2:
            i, span = mo_span(f, n, d)
            v = (i + 1) % n
            if span >= 2 and v not in f:
                yield f, f | {v}
    for i in range(1, n):
        yield frozenset({i}), frozenset({i - 1, i})


def mo_link(base, t, n, d):
    """Augmented link. The two sides of a consecutive face use nearest pivots."""
    link = {s - t for s in base if t <= s}
    if not t:
        pairs = list(mo_rim(link, n, d)) + [(frozenset(), frozenset({0}))]
        return mo_matching(link, pairs, Counter({2: 1}))
    i, span = mo_span(t, n, d)
    gaps = [(i + j) % n for j in range(1, span) if (i + j) % n not in t]
    r = d - span
    left, right = (i - 1) % n, (i + span + 1) % n
    pairs = []
    for s in link:
        if gaps:
            pivot = gaps[0]
        elif not r or (r == 1 and right in s):
            continue
        else:
            far_left = any((i - j) % n in s for j in range(2, r + 1))
            far_right = any((i + span + j) % n in s for j in range(2, r + 1))
            pivot = right if far_right and not far_left else left
        if pivot not in s:
            pairs.append((s, s | {pivot}))
    expected = Counter({r: 1}) if not gaps and r <= 1 else Counter()
    return mo_matching(link, pairs, expected)


def mo_lex(q, d, mixed):
    n, g = q * d + 1, q + 1
    graph = mo_interval(n, d)
    base = mo_flags(graph)
    links = {t: mo_link(base, t, n, d) for t in base}
    fibers, match, sizes = {}, {}, {}
    for i in graph:
        if mixed and i % 4 == 1:
            fibers[i], sizes[i] = {0: set(), 1: set()}, 1
            pairs = []
        elif mixed and i % 4 == 2:
            fibers[i], sizes[i] = {0: {1}, 1: set()}, None
            pairs = [(frozenset({1}), frozenset({0, 1}))]
        else:
            fibers[i], sizes[i] = mo_interval(g, 1), 2
            pairs = list(mo_rim(mo_flags(fibers[i]), g, 1))
        pairs.append((frozenset(), frozenset({0})))
        expected = Counter() if sizes[i] is None else Counter({sizes[i]: 1})
        match[i] = mo_matching(mo_flags(fibers[i]), pairs, expected)
    large = {(i, a): ({(i, b) for b in fibers[i][a]} |
                      {(j, b) for j in graph[i] for b in fibers[j]})
             for i in graph for a in fibers[i]}
    faces = mo_flags(large)
    pairs = []
    for f in faces:
        t = frozenset(i for i, a in f if a != 0)
        for i in sorted(t):
            h = frozenset(a for j, a in f if j == i)
            if h in match[i]:
                h2 = match[i][h]
                if h < h2:
                    pairs.append((f, f | {(i, a) for a in h2 - h}))
                break
        else:
            u = frozenset(i for i, _ in f) - t
            u2 = links[t].get(u)
            if u2 is not None and u < u2:
                pairs.append((f, f | {(i, 0) for i in u2 - u}))
    expected = Counter({2: 1})
    for i in graph:
        for k in (d, d + 1):
            degrees = [sizes[(i + j) % n] for j in range(k)]
            if None not in degrees:
                expected[d + 1 - k + sum(degrees)] += 1
    mo_matching(faces, pairs, expected)


def mo_returns(q, d, colored):
    """Generate genuine shortest cycles first, then test the facet partition."""
    g, n = q + 1, q * d + 1
    base = mo_interval(n, d)
    color = {i: 1 + i % 3 if colored else 1 for i in base}
    graph = {(i, a): {(j, b) for j in base[i] for b in range(color[j])}
             for i in base for a in range(color[i])}
    root = (0, 0)
    dist = {root: 0}
    todo = deque([root])
    while todo:
        v = todo.popleft()
        for w in graph[v]:
            if w not in dist:
                dist[w] = dist[v] + 1
                todo.append(w)
    paths = [(root,)]
    for j in range(1, g):
        paths = [p + (v,) for p in paths for v in graph[p[-1]] if dist[v] == j]
    facets = []
    for path in paths:
        if root in graph[path[-1]]:
            row = tuple((j * d - v, a) for j, (v, a) in enumerate(path[1:], 1))
            assert all(0 <= s < d for s, _ in row)
            assert all(s <= t for (s, _), (t, _) in zip(row, row[1:]))
            facets.append((row, path[1:]))
    faces, pairs = set(), []
    for row, path in sorted(facets):
        fixed = {path[j] for j, (s, a) in enumerate(row)
                 if a or s > (row[j - 1][0] if j else 0)}
        pivot = next((v for v in path if v not in fixed), None)
        for size in range(1, g):
            for subword in combinations(path, size):
                f = frozenset(subword)
                assert (f not in faces) == (fixed <= f)
                if f not in faces and pivot is not None and pivot not in f:
                    pairs.append((f, f | {pivot}))
                faces.add(f)
    top = sum(prod(color[j * d - s] - int(s == seq[j - 1])
                   for j, s in enumerate(seq[1:], 1))
              for seq in ((0,) + a for a in combinations_with_replacement(range(d), q)))
    assert colored or top == comb(d - 1, q)
    mo_matching(faces, pairs, Counter({1: 1, q: top}))


def mo_rank(columns):
    """Sparse rational rank by primitive integer column elimination."""
    basis, order = {}, {}
    for col in columns:
        for key in col:
            if key not in order:
                order[key] = len(order)
        while col:
            row = min(col, key=order.__getitem__)
            if row not in basis:
                basis[row] = col
                break
            pivot = basis[row]
            a, b = col[row], pivot[row]
            tmp = {k: b * v for k, v in col.items()}
            for k, v in pivot.items():
                tmp[k] = tmp.get(k, 0) - a * v
            common = gcd(*tmp.values()) or 1
            col = {k: v // common for k, v in tmp.items() if v}
    return len(basis)


def mo_top(q, d):
    """Compute the restricted d¹ in arc-word coordinates without using orbits."""
    n, g = q * d + 1, q + 1
    columns = []
    for x in range(n):
        block = []
        for jumps in combinations(range(1, d), q):
            seq = (0,) + jumps
            column, interior = Counter(), Counter()
            for bits in product((0, 1), repeat=q):
                path = (x,) + tuple((x + j * d - seq[j - bit]) % n
                                    for j, bit in enumerate(bits, 1)) + (x,)
                assert all(1 <= (v - u) % n <= d for u, v in zip(path, path[1:]))
                sign = (-1) ** sum(bits)
                column[path[1:]] += sign
                column[path[:-1]] += (-1) ** g * sign
                for j in range(1, g):
                    interior[path[:j] + path[j + 1:]] += (-1) ** j * sign
            assert not any(interior.values()) and all(column.values())
            block.append(column)
        assert mo_rank(block) == len(block)
        columns.extend(block)
    kernel = len(columns) - mo_rank(columns)
    assert kernel * g == n * comb(d - 2, q)
    return kernel


def mo_surface():
    triangles = ('123', '126', '135', '145', '146', '234', '245', '256', '346', '356')
    poset = {frozenset(s) for f in triangles for i in range(1, 4) for s in combinations(f, i)}
    faces = mo_flags({v: {w for w in poset if v < w} for v in poset}) - {frozenset()}
    graph, incident = defaultdict(list), defaultdict(list)
    columns = []
    for f in faces:
        if len(f) == 2:
            for v in f:
                graph[frozenset({v})].append((f - {v}, f))
        if len(f) == 3:
            oriented = sorted(f, key=len)
            columns.append({f - {v}: (-1) ** i for i, v in enumerate(oriented)})
            for v in f:
                incident[f - {v}].append(f)
    assert mo_rank(columns) == len(columns)

    def tree(adj):
        root = next(iter(adj))
        found, queue = {root}, deque([root])
        while queue:
            u = queue.popleft()
            for v, edge in adj[u]:
                if v not in found:
                    found.add(v)
                    queue.append(v)
                    yield v, edge
        assert found == set(adj)

    pairs = list(tree(graph))
    used = {e for _, e in pairs}
    dual = defaultdict(list)
    for edge, (a, b) in incident.items():  # exactly two cofaces, so a mod-two cycle
        if edge not in used:
            dual[a].append((b, edge))
            dual[b].append((a, edge))
    pairs.extend((e, t) for t, e in tree(dual))
    mo_matching(faces, pairs, Counter({1: 1, 2: 1, 3: 1}))


def check_glmy():
    """Construct the actual integral path bases and projected boundaries."""
    cases = 0
    for q in range(2, 7):
        for d in range(1, 5):
            n = q*d+1
            alphabet = range(1, d+1)
            forms = {}

            def normal(u):
                if u in forms:
                    return forms[u]
                if d not in u[:-1]:
                    result = {u: 1}
                else:
                    i = u.index(d)
                    j = u[i+1]
                    temp = Counter()
                    for a in range(j, d):
                        v = u[:i]+(a, d+j-a)+u[i+2:]
                        for w, c in normal(v).items():
                            temp[w] -= c
                    result = {w: c for w, c in temp.items() if c}
                forms[u] = result
                return result

            previous = {(): {(): 1}}
            for k in range(1, 6):
                basis = defaultdict(dict)
                for u in product(alphabet, repeat=k):
                    for w, c in normal(u).items():
                        basis[w][u] = c
                assert len(basis) == d*(d-1)**(k-1)
                # Tail zero suffices by translation. Key each face by tail and steps.
                for w, col in basis.items():
                    boundary = Counter()
                    for u, c in col.items():
                        assert sum(u) == sum(w)
                        boundary[u[0] % n, u[1:]] += c
                        boundary[0, u[:-1]] += (-1)**k*c
                        for j in range(1, k):
                            merged = u[:j-1]+(u[j-1]+u[j],)+u[j+1:]
                            boundary[0, merged] += (-1)**j*c
                    coordinates = {(i, u): c for (i, u), c in boundary.items()
                                   if c and u in previous}
                    reconstructed = Counter()
                    for (i, u), c in coordinates.items():
                        for v, a in previous[u].items():
                            reconstructed[i, v] += c*a
                    assert reconstructed == boundary  # includes forbidden rows
                    if k > 1 and w[-1] == 1:
                        same = {(i, u): c for (i, u), c in coordinates.items()
                                if sum(u) == sum(w) and u[-1] >= 2}
                        partner = w[:-2]+(w[-2]+1,)
                        assert same == {(0, partner): (-1)**(k-1)}
                        assert all(sum(u) <= sum(w) for i, u in coordinates)
                previous = basis
            cases += 1
    print("GLMY: integral basis, forbidden rows, and unit pivots through degree 5 on",
          cases, "intervals")


def check_morse():
    for q in range(2, 8):
        for d in range(1, 6):
            n = q * d + 1
            faces = mo_flags(mo_interval(n, d)) - {frozenset()}
            mo_matching(faces, mo_rim(faces, n, d), Counter({1: 1, 2: 1}))
    for q, d in [(2, 1), (2, 3), (3, 2), (4, 2), (5, 1)]:
        for mixed in (False, True):
            mo_lex(q, d, mixed)
    for q in range(2, 6):
        for d in (1, q, q + 1):
            mo_returns(q, d, False)
        mo_returns(q, 3, True)
    kernels = [mo_top(q, q + j) for q in range(2, 6) for j in (1, 2, 3)]
    mo_surface()
    print("Morse checks passed (30 flags, 10 substitutions, 16 returns, projective plane).")
    print("Restricted d¹ kernel dimensions", kernels)


# Directed gradients and weighted certificates


def wt_reverse(rows):
    rev = [set() for _ in rows]
    for v, row in enumerate(rows):
        for u in row:
            rev[u].add(v)
    return rev


def wt_model(q, d, extra):
    """Unequal interval children, optionally with the extra vertices t_i."""
    k = q*d + 1
    blocks, rows = [], []
    for i in range(k):
        r = 3 if i == 0 else 2
        size = q*r + 1
        labels = list(range(len(rows), len(rows) + size))
        blocks.append(set(labels))
        for j in range(size):
            rows.append({labels[(j+h) % size] for h in range(1, r+1)})
    for i, block in enumerate(blocks):
        for v in block:
            for h in range(1, d+1):
                rows[v].update(blocks[(i+h) % k])
    if extra:
        assert d == 1
        for i, block in enumerate(blocks):
            a = min(block)
            rows[a].add(len(rows))
            rows.append({a+1} | blocks[(i+1) % k] | blocks[(i+2) % k])
    return rows, blocks


def wt_graph_checks(rows, q):
    """Breadth first searches for strong connectivity and shortest returns."""
    n = len(rows)
    girth = n + 1
    for v in range(n):
        dist = {v: 0}
        queue = [v]
        for u in queue:
            for z in rows[u]:
                if z not in dist:
                    dist[z] = 1 + dist[u]
                    queue.append(z)
                if z == v:
                    girth = min(girth, 1 + dist[u])
        assert len(dist) == n
    assert girth == q+1
    period = 0
    for v, row in enumerate(rows):
        for u in row:
            period = gcd(period, dist[v] + 1 - dist[u])
    assert period == 1


def wt_prime(rows, rev):
    """Close each pair under vertices distinguishing in- or out-incidence."""
    n = len(rows)
    full = (1 << n) - 1
    out = [sum(1 << x for x in r) for r in rows]
    inc = [sum(1 << x for x in r) for r in rev]
    for v in range(n):
        forced = [(out[v] ^ out[u]) | (inc[v] ^ inc[u]) for u in range(n)]
        for u in range(v):
            closure = (1 << v) | (1 << u)
            todo = 1 << u
            while todo and closure != full:
                bit = todo & -todo
                new = forced[bit.bit_length()-1] & ~closure
                closure |= new
                todo = (todo ^ bit) | new
            assert closure == full


def wt_regions(rows, rev, blocks, q, d):
    """Include two overlapping induced cycles strictly inside the first cell."""
    first = sorted(blocks[0])
    cycles = [{first[(s+3*j) % len(first)] for j in range(q+1)} for s in (0, 3)]
    a, b = cycles
    assert a & b and a - b and b - a
    regions = blocks + cycles
    for region in regions:
        root = min(region)
        for adj in (rows, rev):
            queue = [root]
            seen = {root}
            for v in queue:
                for u in (adj[v] & region) - seen:
                    seen.add(u)
                    queue.append(u)
            assert seen == region
            assert all(1 + q*len(adj[v] & region) == len(region) for v in region)
    # The last full block in each nonzero shell is the selected terminal SCC.
    for index, region in enumerate(regions):
        base = index if index < len(blocks) else 0
        ball = region.copy()
        covered = set()
        for j in range(q):
            selected = region if j == 0 else blocks[(base+j*d) % len(blocks)]
            assert selected <= ball
            boundary = set().union(*(rows[v] for v in selected)) - selected
            assert boundary and not (boundary & ball)
            enlarged = ball.union(*(rows[v] for v in ball))
            assert boundary <= enlarged - ball
            assert not (covered & boundary)
            covered |= boundary
            ball = enlarged
        if index < len(blocks) and len(rows) == sum(map(len, blocks)):
            assert covered == set(range(len(rows))) - region


def wt_certificates(rows, rev, blocks, q, extra):
    k = len(blocks)
    law = [Fraction(0)] * len(rows)
    core = set().union(*blocks)
    for block in blocks:
        for v in block:
            law[v] = Fraction(1, k*len(block))
    assert sum(law) == 1
    for v, row in enumerate(rows):
        primal = law[v] + q*sum(law[u] for u in row)
        dual = law[v] + q*sum(law[u] for u in rev[v])
        if v in core:
            assert primal == dual == 1
        else:
            assert primal > 1 > dual
    if extra:
        assert all(rows[v] & rows[u] for v in range(len(rows)) for u in rows[v])
        low = min(core, key=lambda v: len(rev[v] & core))
        high = max(core, key=lambda v: len(rev[v] & core))
        diff = len(rev[high] & core) - len(rev[low] & core)
        assert diff > 0
        delta = min(law[v] for v in core) / (2*q)
        law[low] -= delta
        law[high] += delta
        assert min(law) >= 0 and sum(law) == 1
        deficit = sum(max(0, 1 - q*sum(law[u] for u in row)) for row in rows)
        assert deficit == 1 - q*delta*diff < 1


def check_weighted():
    for q in range(2, 8):
        for d, extra in ((1, True), (2, False)):
            rows, blocks = wt_model(q, d, extra)
            rev = wt_reverse(rows)
            wt_graph_checks(rows, q)
            wt_regions(rows, rev, blocks, q, d)
            wt_certificates(rows, rev, blocks, q, extra)
            if extra:
                wt_prime(rows, rev)
    print("Weighted CH: 6 prime separations and 6 tight substitutions, overlapping SCCs")


# Local slopes and lexicographic substitutions


def np_v(x, p):
    """Normalized prime order of a nonzero integer."""
    assert x
    e = 0
    while x % p == 0:
        x //= p
        e += 1
    return e


def np_slopes(coeff, p):
    """Lower hull of det(I-zT), in ascending coefficient order."""
    hull = []
    for j, c in enumerate(coeff):
        if not c:
            continue
        t = np_v(c, p)
        while len(hull) >= 2:
            (a, b), (r, s) = hull[-2:]
            if (s-b)*(j-r) < (t-s)*(r-a):
                break
            hull.pop()
        hull.append((j, t))
    result = []
    for (a, b), (r, s) in zip(hull, hull[1:]):
        result += [Fraction(s-b, r-a)]*(r-a)
    return result


def np_char(traces):
    """Newton identities. Entry zero of traces is the dimension."""
    f = [1]
    for j in range(1, len(traces)):
        c, rem = divmod(-sum(f[j-i]*traces[i] for i in range(1, j+1)), j)
        assert not rem
        f.append(c)
    return f


def np_cyclic_char(n, d, mark):
    """Trace powers by cyclic convolution on a single row, no eigenvalues."""
    row = [1] + [0]*(n-1)
    traces = [n]
    for _ in range(n):
        total = sum(row[-d:])
        nxt = []
        for i, x in enumerate(row):
            nxt.append(x + mark*total if mark else total)
            total += x-row[i-d]
        row = nxt
        traces.append(n*row[0])
    return np_char(traces)


def np_tame(q, m, p):
    """Nonunit local Smith orders of multiplication by S_m modulo S_q-q."""
    k = q-1

    def shift(v):
        return [(q-1)*v[-1]] + [a-v[-1] for a in v[:-1]]

    v, col = [1] + [0]*(k-1), [0]*k
    for _ in range(m):
        col = [x+y for x, y in zip(col, v)]
        v = shift(v)
    a = []
    for _ in range(k):
        a.append(col)  # transposed presentation
        col = shift(col)
    # Bareiss on minimum-valuation pivots. Each trailing block is
    # the previous pivot times the local Schur complement.
    prev, orders = 1, []
    for t in range(k):
        _, i, j = min((np_v(a[i][j], p), i, j)
                      for i in range(t, k) for j in range(t, k) if a[i][j])
        a[i], a[t] = a[t], a[i]
        for row in a:
            row[j], row[t] = row[t], row[j]
        pivot = a[t][t]
        orders.append(np_v(pivot, p)-np_v(prev, p))
        for i in range(t+1, k):
            for j in range(t+1, k):
                a[i][j], rem = divmod(pivot*a[i][j]-a[i][t]*a[t][j], prev)
                assert not rem
        prev = pivot
    assert orders == sorted(orders) and orders[0] >= 0
    return [v for v in orders if v]


def np_interval(q, d, p):
    n = q*d+1
    if q % p == 0:
        return [0]*n
    h, b = np_v(n, p), np_v(q-1, p)
    m = n // p**h
    out = [h]
    if b:
        g = gcd(m, q-1)
        out += [b]*(g-1)
        for a in range(1, h+1):
            phi = (p-1)*p**(a-1)
            if a <= b:
                out += [b]*(g*phi)
            else:
                e = Fraction(1, (p-1)*p**(a-b-1))
                out += [e]*(phi*(g-1)) + [e-Fraction(1, phi)]*phi
    else:
        tame = np_tame(q, m, p)
        out.extend(tame)
        for a in range(1, h+1):
            phi = (p-1)*p**(a-1)
            out += [Fraction(1, phi)]*(phi*(1+len(tame)))
    assert len(out) <= n
    return sorted(out+[0]*(n-len(out)))


def np_cycle(q, p):
    n = q+1
    h = np_v(n, p)
    if not h:
        return [0]*(n-1)+[np_v(1-(-q)**n, p)]
    out = [h]
    for a in range(1, h+1):
        phi = (p-1)*p**(a-1)
        val = np_v(q-1, 2) if p == 2 and a == h == 1 else Fraction(1, phi)
        out += [val]*phi
    return sorted(out + [0]*(n-len(out)))


def np_data(a, mark):
    """Direct f=det(I-zT) and g=1^t adj(I-zT)1 via power matrices."""
    n = len(a)
    rows = [[(j, (mark*x+int(i == j)) if mark else x)
             for j, x in enumerate(r) if x or (mark and i == j)]
            for i, r in enumerate(a)]
    mat = [[int(i == j) for j in range(n)] for i in range(n)]
    traces, sums = [n], [n]
    for _ in range(n):
        nxt = [[0]*n for _ in range(n)]
        for row, dest in zip(rows, nxt):
            for j, w in row:
                for t, c in enumerate(mat[j]):
                    dest[t] += w*c
        mat = nxt
        traces.append(sum(row[i] for i, row in enumerate(mat)))
        sums.append(sum(map(sum, mat)))
    f = np_char(traces)
    return f, [sum(f[i]*sums[j-i] for i in range(j+1)) for j in range(n)]


def np_mul(f, g):
    out = [0]*(len(f)+len(g)-1)
    for i, x in enumerate(f):
        for j, y in enumerate(g):
            out[i+j] += x*y
    return out


def np_lex_data(base, children, mark):
    """Polynomial determinant and Cramer column replacements on the base."""
    k = len(base)
    n = sum(map(len, children))
    local = [np_data(h, mark) for h in children]
    f, g = [0]*(n+1), [0]*n
    for perm in permutations(range(k)):
        sign = (-1)**sum(perm[i] > perm[j] for i in range(k) for j in range(i+1, k))
        # A permutation using two missing edges cannot contribute,
        # even with one replaced column.
        absent = [i for i, j in enumerate(perm) if i != j and not base[i][j]]
        if len(absent) > 1:
            continue
        for replacement in (absent if absent else range(-1, k)):
            term = [sign]
            for i, j in enumerate(perm):
                fi, gi = local[i]
                if i == replacement:
                    entry = gi
                elif i == j:
                    entry = fi
                else:
                    entry = [0]+[-(mark or 1)*x for x in gi]
                term = np_mul(term, entry)
            dest = f if replacement == -1 else g
            for j, value in enumerate(term):
                dest[j] += value
    return f, g


def np_band(n, d):
    return [[int(1 <= (j-i) % n <= d) for j in range(n)] for i in range(n)]


def np_lex(base, children):
    return [[children[i][x][y] if i == j else base[i][j]
             for j, h in enumerate(children) for y in range(len(h))]
            for i, h in enumerate(children) for x in range(len(h))]


def np_regular_data(base, children, mark):
    sizes = list(map(len, children))
    degrees = [sum(h[0]) for h in children]
    quotient = [[degrees[i] if i == j else x*sizes[j]
                 for j, x in enumerate(row)] for i, row in enumerate(base)]
    result = np_data(quotient, mark)[0]
    for child, d in zip(children, degrees):
        f = np_data(child, mark)[0]
        root = 1+mark*d if mark else d
        for j in range(1, len(f)):
            f[j] += root*f[j-1]
        assert f.pop() == 0
        result = np_mul(result, f)
    return result


def check_newton():
    primes = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31)
    samples = {(q, d) for q in range(2, 13) for d in range(1, 8)}
    # (7,5) in the grid has the dyadic tie with a nontrivial tame part.
    # (10,8) and (17,15) have large wild parts at three and two.
    samples.update({(10, 8), (13, 11), (17, 15), (5, 19)})
    count = 0
    for q, d in sorted(samples):
        n = q*d+1
        adj = np_cyclic_char(n, d, 0)
        marked = np_cyclic_char(n, d, q)
        for p in primes:
            assert np_slopes(adj, p) == [0]*(n-1)+[np_v(d, p)]
            got = np_slopes(marked, p)
            assert got == np_interval(q, d, p), (q, d, p, got)
            assert sum(got) == np_v(marked[-1], p)
            if d == 1:
                assert got == np_cycle(q, p)
            count += 1
    assert np_tame(11, 56, 29) == [1, 2]
    assert np_tame(5, 3, 7) == [1]
    lex_count = 0
    for q in range(2, 7):
        base = np_band(q+1, 1)
        tight = np_band(q+1, 1)
        mixed = [[[0]], [[0, 1], [0, 0]], tight] + [
            np_band(1+i%3, 0) for i in range(3, len(base))]
        regular = [[[0]], np_band(2, 0)] + [tight]*(len(base)-2)
        for children in [mixed, regular, [tight]*len(base)]:
            whole = np_lex(base, children)
            for mark in (0, q):
                f, g = np_data(whole, mark)
                assert (f, g) == np_lex_data(base, children, mark)
                if children is not mixed:
                    assert f == np_regular_data(base, children, mark)
                if mark and children[0] == tight:
                    for p in primes:
                        one = np_cycle(q, p)
                        expected = [s+np_v(q+1, p) for s in one]
                        one.remove(np_v(q+1, p))
                        expected.extend(one*len(base))
                        assert np_slopes(f, p) == sorted(expected)
                lex_count += 1
    print("Newton polygons:", count, "interval-prime pairs,", lex_count,
          "lex polynomial pairs")


# Exact linear algebra, independent of the local Smith and trace calculations
def eye(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def transpose(a):
    return list(map(list, zip(*a)))


def mul(a, b):
    cols = transpose(b)
    return [[sum(x*y for x, y in zip(row, col) if x and y)
             for col in cols] for row in a]


def add(a, b, scale=1):
    return [[x + scale*y for x, y in zip(r, s)] for r, s in zip(a, b)]


def inverse_det(a):
    n = len(a)
    aug = [list(map(Fraction, r+e)) for r, e in zip(a, eye(n))]
    det = Fraction(1)
    for i in range(n):
        j = next(t for t in range(i, n) if aug[t][i])
        if i != j:
            aug[i], aug[j] = aug[j], aug[i]
            det = -det
        v = aug[i][i]
        det *= v
        aug[i] = [x/v for x in aug[i]]
        for j, row in enumerate(aug):
            if j != i and row[i]:
                aug[j] = [x-row[i]*y for x, y in zip(row, aug[i])]
    assert det.denominator == 1
    inv = [r[n:] for r in aug]
    assert mul(a, inv) == eye(n)
    return inv, det.numerator


def series(a, q, k):
    s = eye(len(a))
    for _ in range(k-1):
        s = add(eye(len(a)), mul(a, s), -q)
    return s


def val(a, p):
    """None represents infinite valuation."""
    return min((np_v(x.numerator, p)-np_v(x.denominator, p)
                for r in a for x in r if x), default=None)


def digits(counts, q):
    carry, value = 0, 0
    for j, a in enumerate(counts):
        carry, digit = divmod(carry+(-1)**j*a, q)
        value += digit*q**j
    return value


def summarizes(a):
    return list(sum(a, [])) + list(map(sum, a)) + list(map(sum, zip(*a))) + [sum(map(sum, a))]


def primes_of(q):
    return [p for p in range(2, q+1) if q % p == 0 and
            all(p % r for r in range(2, p))]


def check_local():
    instances = 0
    for q in range(2, 11):
        g = q+1
        for d in (1, 2):
            a = np_band(q*d+1, d)
            if d == 2:
                # A nonuniform induced example for the two different marginals.
                a[0][1] = 0
            n = len(a)
            ident = eye(n)
            m = add(ident, a, q)
            inv, det = inverse_det(m)
            assert (det-1) % q**g == 0
            moments = [ident]
            for _ in range(g+3):
                moments.append(mul(a, moments[-1]))
            summaries = list(zip(*(summarizes(w) for w in moments)))
            for i in range(n):
                assert all(not w[i][i] for w in moments[1:g])
                assert (inv[i][i]-1-(-q)**g*moments[g][i][i]).numerator % q**(g+1) == 0
            exact = summarizes(inv)
            for k in range(1, len(moments)):
                for u, seq in zip(exact, summaries):
                    assert (u-digits(seq[:k], q)).numerator % q**k == 0
                delta = add(inv, series(a, q, k), -1)
                for p in primes_of(q):
                    assert val(delta, p) == k*np_v(q, p)+val(moments[k], p)
            powers = [ident]
            for _ in range(16):
                powers.append(mul(m, powers[-1]))
            for v in (ident, [[j+1] for j in range(n)], [[1] for _ in range(n)]):
                orbit = [mul(t, v) for t in powers]
                for p in primes_of(q):
                    first = val(add(orbit[1], orbit[0], -1), p)
                    second = val(add(orbit[2], orbit[0], -1), p)
                    for i, j in combinations(range(len(orbit)), 2):
                        r = np_v(j-i, p)
                        expected = first+r
                        if p == 2 and q % 4 == 2 and r:
                            expected = second+r-1
                        assert val(add(orbit[j], orbit[i], -1), p) == expected
            instances += 1
    # Check the extra dyadic delay directly by cyclic convolution.
    for q in (2, 6, 10, 14):
        m = q+1
        n = 2**m-1
        steps = {1 << j for j in range(m)}
        square = Counter((a+b) % n for a in steps for b in steps)
        assert {i for i, c in square.items() if c % 2} == steps
        assert min(np_v(q*q*c+2*q*int(i in steps), 2) for i, c in square.items()) == 3
        # A sum of at most q unit bits cannot represent a positive multiple of n.
        assert all((n*i).bit_count() == m for i in range(1, m+1))
    print("Resolvents, every digit, orbits:", instances, "graphs and 4 dyadic delays")


def lift_test(a, q, k, ell, x, y):
    """Theorem 7. Construct the least-residue transportation lift, if feasible."""
    r = ell-sum(x)
    if min(x+y+[r]) <= 0 or sum(x) != sum(y):
        return None
    modulus = r*q**k
    s = series(a, q, k)
    n = len(a)
    c = [[(x[i]*y[j]+r*ell*s[i][j]) % modulus for j in range(n)] for i in range(n)]
    dr = [ell*t-sum(row) for t, row in zip(x, c)]
    dc = [ell*t-sum(col) for t, col in zip(y, zip(*c))]
    if any(t < 0 or t % modulus for t in dr+dc):
        return None
    for i in range(n):
        for j in range(n):
            take = min(dr[i], dc[j])
            c[i][j] += take
            dr[i] -= take
            dc[j] -= take
    assert not any(dr+dc)
    assert all(sum(row) == ell*t for row, t in zip(c, x))
    assert all(sum(col) == ell*t for col, t in zip(zip(*c), y))
    return c


def check_transport():
    """Strict algebraic controls deliberately include graphs with digons."""
    yes = no = transition = 0
    for q in range(2, 9):
        for n in range(2, 6):
            a = np_band(n, n-1)
            inv, det = inverse_det(add(eye(n), a, q))
            ell = abs(det)
            rr = [[t*ell for t in row] for row in inv]
            assert all(z.denominator == 1 for row in rr for z in row)
            x = [sum(row).numerator for row in rr]
            y = [sum(col).numerator for col in zip(*rr)]
            r = ell-sum(x)
            h, _ = inverse_det([[int(i == j)+q*t-1 for j, t in enumerate(row)]
                                for i, row in enumerate(a)])
            target = [[t*ell*r for t in row] for row in h]
            assert target == [[r*rr[i][j]+x[i]*y[j] for j in range(n)] for i in range(n)]
            assert min(x+y+[r]) > 0
            feasible = min(map(min, target)) >= 0
            assert feasible == (n == 2)
            k, previous, early = 1, True, False
            while True:
                lifted = lift_test(a, q, k, ell, x, y)
                passed = lifted is not None
                assert not passed or previous
                assert not feasible or passed
                previous = passed
                early |= passed
                if r*q**k > ell*max(q*max(y), r+max(y)):
                    assert passed == feasible
                    if passed:
                        assert lifted == target
                    break
                k += 1
            yes += feasible
            no += not feasible
            transition += early and not feasible
    assert yes and no and transition
    print("Matrix controls:", yes, "positive,", no, "excluded,", transition,
          "excluded after passing at lower precision")


def lap_trace(n, d, k):
    """Independent upper-bounded composition DP on residues, no binomials."""
    row = [1]+[0]*(n-1)
    diag = [1]
    for _ in range(k):
        window = sum(row[-d:])
        nxt = []
        for i in range(n):
            nxt.append(window)
            window += row[i]-row[i-d]
        diag.append(nxt[0])
        row = nxt
    return diag


def check_cartesian():
    """Full Hasse matching and actual return counts on products, including (30)."""
    count = 0
    for q in range(2, 8):
        g = q+1
        for t in ([1, q**2] if q == 2 else [1]):
            n = 2*g*t+1
            for d in (t, 2*t):
                graph = {(i, j): {((i+1) % g, j)} |
                         {(i, (j+a) % n) for a in range(1, d+1)}
                         for i in range(g) for j in range(n)}
                faces = mo_flags(graph) - {frozenset()}
                pairs = []
                horizontal = mo_flags(mo_interval(n, d)) - {frozenset()}
                for i in range(g):
                    for low, high in mo_rim(horizontal, n, d):
                        pairs.append((frozenset((i, j) for j in low),
                                      frozenset((i, j) for j in high)))
                for i in range(1, g):
                    pairs.append((frozenset({(i, 0)}), frozenset({(i-1, 0), (i, 0)})))
                mo_matching(faces, pairs, Counter({1: 1, 2: g*n+1}))
                for start in graph:
                    w = Counter({start: 1})
                    for j in range(1, g+1):
                        z = Counter()
                        for u, mult in w.items():
                            for v in graph[u]:
                                z[v] += mult
                        assert z[start] == int(j == g)
                        w = z
                count += 1
    print("Cartesian products:", count, "full matchings and rooted walk counts")


def check_blindness():
    count = 0
    for q in range(2, 6):
        g = q+1
        for k in range(1, 5 if q == 2 else 4):
            t = q**(2*k)
            for b in (q, g):
                n = 2*b*t+1
                order = n*(g if b == g else 1)
                lists = []
                for d in (t, 2*t):
                    diag = lap_trace(n, d, max(k, g))
                    assert not any(diag[1:g])
                    if d == 2*t and b == q:
                        assert diag[g] == comb(d+q-1, q)
                    else:
                        assert diag[g] == 0
                    if b == g:
                        diag = [sum(comb(j, i)*diag[j-i] for i in range(0, j+1, g))
                                for j in range(len(diag))]
                        assert diag[g] == 1
                    f = np_char([order*v for v in diag[:k+1]])
                    score = 1+q*(d+int(b == g))
                    inv = Fraction(1, score)
                    lists.append((diag[1:k+1]+f+[inv, order*inv], Fraction(score, order)))
                assert all((u-v).numerator % q**k == 0 for u, v in zip(lists[0][0], lists[1][0]))
                gap = lists[1][1]-lists[0][1]
                if b == g:
                    assert gap >= Fraction(q, g*(2*g+1))
                else:
                    assert lists[1][1] == 1 and lists[0][1] < Fraction(3, 5)
                count += 1
    # Exercise (28) at lengths where several nonempty wraps actually contribute.
    for q in range(2, 8):
        for d in (1, 2, 4, 7):
            n = q*d+1
            for j, observed in enumerate(lap_trace(n, d, 3*q+2)[1:], 1):
                expected = sum((-1)**a*comb(j, a)*comb(t*n-a*d-1, j-1)
                               for t in range(1, j) for a in range(j+1)
                               if t*n-a*d >= j)
                assert observed == expected
    for q, k in ((2, 1), (2, 2), (3, 1), (4, 1), (5, 1)):
        s, n = q**k, 2*q+1
        child = [[int(j > i) for j in range(s)] for i in range(s)]
        local, _ = inverse_det(add(eye(s), child, q))
        u = [(1-q)**(s-i-1) for i in range(s)]
        assert list(map(sum, local)) == u
        z = sum(u)
        assert z % q**k == 0
        for d in (1, 2):
            base = np_band(n, d)
            graph = np_lex(base, [child]*n)
            actual, det = inverse_det(add(eye(n*s), graph, q))
            red, det2 = inverse_det(add(eye(n), base, q*z))
            assert det == det2
            cross = mul(red, base)
            for i, row in enumerate(actual):
                a, j = divmod(i, s)
                for h, x in enumerate(row):
                    b, l = divmod(h, s)
                    primary = local[j][l] if a == b else 0
                    assert x == primary-q*cross[a][b]*u[j]*u[s-1-l]
                    if a == b:
                        assert (x-primary).numerator % q**(k+2) == 0
    # Entire-polynomial comparison for independent blowups (small direct cases).
    for q in range(2, 5):
        g = q+1
        for ell, size in ((g, (g+1)*q), (g+1, g*q)):
            graph = np_lex(np_band(ell, 1), [np_band(size, 0)]*ell)
            # Transitivity identifies all diagonal entries, so propagate one row.
            n = len(graph)
            outgoing = [[j for j, v in enumerate(row) if v] for row in graph]
            walks, traces = [1]+[0]*(n-1), [n]
            for _ in range(n):
                new = [0]*n
                for i, a in enumerate(walks):
                    if a:
                        for j in outgoing[i]:
                            new[j] += a
                walks = new
                traces.append(n*walks[0])
            f = np_char(traces)
            assert f[ell] == -size**ell and f[0] == 1
            assert not any(t for j, t in enumerate(f) if j not in (0, ell))
    print("Blindness:", count, "regular pairs, 24 composition sweeps, 10 block inverses, 6 blowups")


if __name__ == "__main__":
    check_morse()
    check_glmy()
    check_weighted()
    check_newton()
    check_local()
    check_transport()
    check_cartesian()
    check_blindness()
    peak = getrusage(RUSAGE_SELF).ru_maxrss
    print("PASS. Linux peak RSS (KiB):", peak)
    assert peak < 600_000_000 // 1024

