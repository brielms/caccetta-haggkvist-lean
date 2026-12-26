"""Finite exact regression tests for DATG 9. Standard library only. Run with -B."""
from collections import Counter, deque
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import comb, factorial


def graph(n, arcs):
    out = [set() for _ in range(n)]
    for x, y in arcs:
        out[x].add(y)
    return tuple(tuple(sorted(row)) for row in out)


def edges(d):
    return [(x, y) for x, row in enumerate(d) for y in row]


def reverse(d):
    return graph(len(d), ((y, x) for x, y in edges(d)))


def interval(n, t=1):
    return graph(n, ((i, (i + a) % n) for i in range(n) for a in range(1, t + 1)))


def substitute(base, parts):
    offsets = [0]
    for part in parts:
        offsets.append(offsets[-1] + len(part))
    blocks = [range(a, b) for a, b in zip(offsets, offsets[1:])]
    arcs = [(x, y) for i, j in edges(base) for x in blocks[i] for y in blocks[j]]
    for i, part in enumerate(parts):
        arcs.extend((offsets[i] + x, offsets[i] + y) for x, y in edges(part))
    return graph(offsets[-1], arcs)


def dist(d, r):
    a = [len(d) + 1] * len(d)
    a[r] = 0
    queue = deque([r])
    while queue:
        x = queue.popleft()
        for y in d[x]:
            if a[y] > a[x] + 1:
                a[y] = a[x] + 1
                queue.append(y)
    return a


def check_girth(d, q):
    rev = reverse(d)
    for x in range(len(d)):
        a = dist(d, x)
        assert all(a[y] >= q for y in rev[x])


def subsets(seq, limit=None):
    seq = tuple(seq)
    for size in range(1 + (len(seq) if limit is None else min(limit, len(seq)))):
        yield from combinations(seq, size)


def zeros(n, m):
    return [[0] * m for _ in range(n)]


def elimination(a):
    """Rank and signed pivot product (determinant for square input)."""
    a = [list(map(F, row)) for row in a]
    i, det = 0, F(1)
    for j in range(len(a[0]) if a else 0):
        k = next((b for b in range(i, len(a)) if a[b][j]), None)
        if k is None:
            continue
        if k != i:
            a[k], a[i] = a[i], a[k]
            det = -det
        pivot = a[i][j]
        det *= pivot
        for b in range(i + 1, len(a)):
            if a[b][j]:
                s = a[b][j] / pivot
                for c in range(j, len(a[b])):
                    a[b][c] -= s * a[i][c]
        i += 1
    return i, det if i == len(a) else 0


def at(a, z):
    return elimination([[z * (i == j) - v for j, v in enumerate(row)]
                        for i, row in enumerate(a)])[1]


def lap(d, gain):
    n = len(d)
    delta = zeros(len(edges(d)), n)
    l = zeros(n, n)
    for row, (x, y) in zip(delta, edges(d)):
        row[x], row[y] = -gain, 1
        for u, v in product((x, y), repeat=2):
            l[u][v] += row[u] * row[v]
    assert elimination(delta)[0] == elimination(l)[0]
    return l


def frob2(a):
    return sum(x*x for row in a for x in row)


def magnetic_fourth(d):
    """K^2 over Z[z,z^{-1}]. Return coefficients of tr K^4."""
    row = [{} for _ in d]
    for x, y in edges(d):
        row[x][y], row[y][x] = -1, 1
    result = Counter()
    for neighbors in row:
        square = {}
        for y, a in neighbors.items():
            for z, b in row[y].items():
                square.setdefault(z, Counter())[a + b] += 1
        for p in square.values():
            for a, b in product(p, repeat=2):
                result[a - b] += p[a] * p[b]
    return result


def sheaves():
    for q, t in product(range(2, 7), (1, 2)):
        m, h = q*t + 1, max(4, q + 1)
        g = interval(m, t)
        cycle = interval(h)
        broken = graph(h, (set(edges(cycle)) - {(0, 1)}) | {(1, 0)})
        a, b = (substitute(g, [part] * m) for part in (cycle, broken))
        check_girth(a, q)
        check_girth(b, q)
        assert min(map(len, a)) == t*h + 1 and min(map(len, b)) == t*h
        gain = 2 if t == 2 else F(1, 2)
        la, lb = lap(a, gain), lap(b, gain)
        assert frob2(lb) - frob2(la) == 2*m*(gain**2 - 1)**2
        p = magnetic_fourth(b)
        p.subtract(magnetic_fourth(a))
        c = 4*m*(h == 4)
        want = {0: 32*m*t*h, 2: c - 16*m*t*h, -2: c - 16*m*t*h, 4: -c, -4: -c}
        assert all(p[k] == want.get(k, 0) for k in set(p) | set(want))
        base, inner = lap(g, gain), lap(cycle, gain)
        u, v = (1-gain)**2, t*h*(1+gain**2)
        for s in range(1, 4):
            z = -s
            assert at(la, z) == h**m * at(base, F(z-u, h)) * (
                at(inner, z-v) / (z-v-u))**m
        assert elimination(la)[0] == len(a)
        assert elimination(lap(g, 1))[0] == m-1
        # Flat gains z^j and faces 1+(j-1)=j.
        arc_id = {e: i for i, e in enumerate(edges(g))}
        for z in (F(1), F(1, 2)):
            d0, d1 = zeros(m*t, m), []
            for (x, y), i in arc_id.items():
                j = (y-x) % m
                d0[i][x], d0[i][y] = -z**j, 1
                if j > 1:
                    mid = (x+1) % m
                    row = [0] * (m*t)
                    row[arc_id[x, mid]], row[arc_id[mid, y]], row[i] = z**(j-1), 1, -1
                    d1.append(row)
            assert all(not sum(a*b for a, b in zip(row, col))
                       for row in d1 for col in zip(*d0))
            assert m*t - elimination(d1)[0] - elimination(d0)[0] == (z == 1)
    # Nonregular fibers of different sizes. Check the Schur identity at N+1 points.
    base = interval(3)
    parts = (graph(2, [(0, 1)]), interval(3), graph(1, []))
    gain = F(2, 3)
    full = lap(substitute(base, parts), gain)
    for z in range(-1, -len(full)-2, -1):
        value, small = F(1), zeros(3, 3)
        for i, part in enumerate(parts):
            l = lap(part, gain)
            x = z - len(parts[i-1]) - gain**2 * len(parts[(i+1) % 3])
            det = at(l, x)
            # det(T+11^T)/det(T)-1 = 1^T T^{-1}1.
            g = at([[a-1 for a in row] for row in l], x) / det - 1
            value *= det
            for j in range(3):
                small[j][i] = 1 if i == j else gain*g
        assert at(full, z) == value * elimination(small)[1]
    print("Sheaves: 10 reversal pairs, Laurent moments, twisted faces, Schur determinants")


def phase_checks():
    count = 0
    for q, d in product(range(2, 9), range(1, 5)):
        n = q*d + 1
        a = interval(n, d)
        for r in range(n):
            f = [F(i == r) for i in range(n)]
            for _ in range(q):
                old = f[:]
                for x, y in edges(a):
                    f[y] = max(f[y], old[x]/2)
            assert f == [F(1, 2**j) for j in dist(a, r)]
            selected = [(r+i*d) % n for i in range(q)]
            assert sorted(y for x in selected for y in a[x]) == [i for i in range(n) if i != r]
            count += 1
        grad = [F((x*x) % 7, 20*n*q) for x in range(n)]
        h = F(1, 10*n*q)
        for x, y in edges(a):
            turn = F((y-x) % n, n) + grad[y] - grad[x]
            target = turn + h
            assert 0 < turn < F(1, q)
            assert turn - (F(y-x, n) + grad[y] - grad[x]) == int(y < x)
            assert h < min(target, F(1, q) - target)
    print("Ordered sections and phase partitions:", count, "roots")


def circuit_checks():
    """Signed simple circuits versus difference constraints in integral units."""
    n = 4
    pairs = list(combinations(range(n), 2))
    circuits = [tuple(zip(order, order[1:]+order[:1]))
                for k in range(3, n+1) for order in permutations(range(n), k)
                if order[0] == min(order)]
    passed = failed = 0
    for choice in product((-1, 0, 1), repeat=len(pairs)):
        arcs = [e[::k] for e, k in zip(pairs, choice) if k]
        for q in (2, 5, 8):
            for winding in (0, 1):
                # Multiply by nq. The lower and upper bounds become 1 and n.
                a = {(x, y): winding*int(x > y) for x, y in arcs}
                costs = {}
                for (x, y), k in a.items():
                    costs[x, y] = n-n*q*k
                    costs[y, x] = n*q*k-1
                feasible = True
                for c in circuits:
                    if all(e in costs for e in c):
                        fwd = sum(e in a for e in c)
                        period = sum(a.get(e, 0)-a.get(e[::-1], 0) for e in c)
                        if q*period > fwd or (q*period == fwd and fwd < len(c)):
                            feasible = False
                            break
                f = [0]*n
                for _ in range(n-1):
                    for (x, y), val in costs.items():
                        f[y] = min(f[y], f[x]+val)
                assert feasible == all(1 <= n*q*k+f[y]-f[x] <= n
                                       for (x, y), k in a.items())
                if feasible:
                    passed += 1
                else:
                    failed += 1
    assert passed and failed
    print("Signed circuits versus potentials:", passed, "feasible,", failed, "infeasible")


def maxflow(n, arcs, source, sink):
    adj = [dict() for _ in range(n)]
    for x, y, val in arcs:
        adj[x][y] = adj[x].get(y, 0) + val
        adj[y].setdefault(x, 0)
    value = 0
    while True:
        pred = [-1] * n
        pred[source] = source
        queue = deque([source])
        while queue and pred[sink] == -1:
            x = queue.popleft()
            for y, val in adj[x].items():
                if val and pred[y] == -1:
                    pred[y] = x
                    queue.append(y)
        if pred[sink] == -1:
            return value
        v, path = sink, []
        while v != source:
            path.append((pred[v], v))
            v = pred[v]
        val = min(adj[x][y] for x, y in path)
        for x, y in path:
            adj[x][y] -= val
            adj[y][x] += val
        value += val


def link(d, starts, targets, cap=None, time=0):
    """Vertex splitting, optional waits with final-layer targets."""
    n = len(d)
    cap = [1]*n if cap is None else cap
    big = sum(cap) + 1
    end = 2*n*(time+1)
    arcs = [(end, 2*x, big) for x in starts]
    arcs.extend((2*(n*time+y)+1, end+1, big) for y in targets)
    for i in range(time+1):
        for x, row in enumerate(d):
            u = 2*(n*i+x)
            arcs.append((u, u+1, cap[x]))
            if not time or i < time:
                for y in row + ((x,) if time else ()):
                    arcs.append((u+1, 2*(n*(i+int(bool(time)))+y), big))
    return maxflow(end+2, arcs, end, end+1)


def physical_paths(d, targets, q):
    """All vertex masks through first target, one list for each possible source."""
    def visit(x, mask, depth, result):
        if x in targets:
            result.add(mask)
        elif depth:
            for y in d[x]:
                if not (mask >> y) & 1:
                    visit(y, mask | (1 << y), depth-1, result)
    masks = []
    for x in range(len(d)):
        result = set()
        visit(x, 1 << x, q, result)
        masks.append(sorted(result, key=lambda m: (m.bit_count(), m)))
    return masks


def possible(masks, xs):
    def search(todo, used):
        if not todo:
            return True
        rows = [[m for m in masks[x] if not m & used] for x in todo]
        i = min(range(len(todo)), key=lambda j: len(rows[j]))
        return any(search(todo[:i]+todo[i+1:], used | m) for m in rows[i])
    return search(tuple(xs), 0)


def transversal(sets):
    match = {}

    def augment(x, seen):
        for y in sorted(sets[x]):
            if y not in seen:
                seen.add(y)
                if y not in match or augment(match[y], seen):
                    match[y] = x
                    return True
        return False
    return sum(augment(x, set()) for x in range(len(sets)))


def duality():
    # All labelled orientations with missing edges on four vertices, all targets.
    pairs = list(combinations(range(4), 2))
    all_sets = list(subsets(range(4)))
    checks = 0
    for choice in product((-1, 0, 1), repeat=len(pairs)):
        d = graph(4, (e[::k] for e, k in zip(pairs, choice) if k))
        for b in all_sets:
            for x in combinations(range(4), len(b)):
                sets = [({v} | set(d[v])) - set(x) for v in range(4) if v not in b]
                assert (link(d, x, b) == len(x)) == (transversal(sets) == len(sets))
                checks += 1
    d = graph(3, [(0, 1), (1, 2)])
    assert link(d, [0], [2]) == 1 and link(reverse(d), [1, 2], [0, 1]) == 1
    print("Strict bases versus complementary transversals:", checks)


def layers_and_counts(d, q, expected):
    n = len(d)
    out, inc = dist(d, 0), dist(reverse(d), 0)
    layers = [[x for x in range(n) if out[x] == i and inc[x] == q+1-i]
              for i in range(1, q+1)]
    r = len(d[0])
    assert all(len(row) == r for row in layers)
    perm_product = 1
    for u, v in zip(layers, layers[1:]):
        dp = {0: 1}
        for x in u:
            nxt = Counter()
            for mask, val in dp.items():
                for j, y in enumerate(v):
                    if y in d[x] and not (mask >> j) & 1:
                        nxt[mask | (1 << j)] += val
            dp = nxt
        perm_product *= dp[(1 << r)-1]
    assert perm_product == expected
    assert link(d, d[0], reverse(d)[0], time=q-1) == r
    tight = graph(n, ((x, y) for x, y in edges(d) if out[y] == out[x]+1 and x))
    j = q//2
    for xs in subsets(layers[j]):
        ys = set(layers[j])-set(xs)
        assert link(reverse(tight), xs, layers[0]) + link(tight, ys, layers[-1]) == r


def model_checks():
    checks = 0
    for q, t in ((2, 1), (2, 2), (3, 1), (4, 1), (5, 2), (7, 1)):
        m, h = q*t + 1, q + 1
        base = interval(m, t)
        mod = substitute(base, [interval(h)] * m)
        for d in (base, mod):
            n, r = len(d), len(d[0])
            check_girth(d, q)
            if r <= 8:
                layers_and_counts(d, q, 1 if d is base else factorial(h)**(t*(q-1)))
            for b in (d[0], reverse(d)[0]):
                # P is the full block t for O, block 0 for I, in actual labels.
                p = set(range(t*h, (t+1)*h) if b == d[0] else range(h))
                if d is base:
                    p = set(range(n))
                masks = physical_paths(d, b, q) if n <= 20 else None
                if n <= 16:
                    cases = subsets(range(n), r)
                else:
                    orders = (list(range(n)), sorted(set(range(n))-p) + sorted(p),
                              sorted(range(n), key=lambda x: (x % h, -x)))
                    cases = (tuple((x+i) % n for x in order[:s])
                             for order in orders for s in (r-1, r) for i in range(n))
                hist = Counter()
                ranks = [0]*(1 << n) if n <= 16 else None
                for i, xs in enumerate(cases):
                    rank = link(d, xs, b)
                    assert rank == min(len(xs), r - int(not p.intersection(xs)))
                    hist[len(xs), rank] += 1
                    if ranks is not None:
                        ranks[sum(1 << x for x in xs)] = rank
                    if masks is not None:
                        assert possible(masks, xs) == (rank == len(xs))
                    if n <= 9 or i % 37 == 0 or (rank < len(xs) and i % 5 == 0):
                        assert link(d, xs, b, time=q) == len(xs)
                    checks += 1
                if ranks is not None:
                    # Extend the measured ranks by deletion, independently of (19).
                    pmask = sum(1 << x for x in p)
                    for mask in range(1, len(ranks)):
                        s = mask.bit_count()
                        if s < r:
                            continue
                        smaller = [ranks[mask ^ (1 << j)] for j in range(n) if mask >> j & 1]
                        if s > r:
                            ranks[mask] = max(smaller)
                            hist[s, ranks[mask]] += 1
                        k = (mask & pmask).bit_count()
                        assert ranks[mask] == r - int(k == 0)
                        circuit = ranks[mask] < s and min(smaller) == s-1
                        assert circuit == ((s == r and not k) or (s == r+1 and k >= 2))
                    for u, v in ((0, 0), (-3, -1), (2, 3)):
                        actual = sum(c * u**(r-k) * v**(s-k) for (s, k), c in hist.items())
                        uniform = sum(comb(n, s)*u**max(0, r-s)*v**max(0, s-r)
                                      for s in range(n+1))
                        correction = sum(comb(n-len(p), s)*v**(s-r)
                                         for s in range(r, n-len(p)+1))
                        assert actual == uniform + (u*v-1)*correction
    print("Interval and module source sets:", checks, "plus seams and flower counts")


def boundary_checks():
    count = 0
    for q in range(2, 13):
        n = 2*q+1
        d = interval(n, 2)
        for i in range(q):
            b = (2*i, 2*q)
            paths = physical_paths(d, b, q)
            assert all(paths)
            for x, y in combinations(range(n), 2):
                bad = x == 0 and y % 2 == 0 and y <= 2*i
                assert possible(paths, [x, y]) != bad
                count += 1
        # Root 0, sources a,b,c, targets x,y. Private chains.
        arcs = [(0, 1), (0, 2), (0, 3), (1, 2), (4, 0), (5, 0)]
        v = 6
        for x, y, length in ((2, 4, q-1), (3, 4, q-1), (2, 5, q)):
            chain = [x, *range(v, v+length-1), y]
            arcs.extend(zip(chain, chain[1:]))
            v += length-1
        d = graph(v, arcs)
        check_girth(d, q)
        b = reverse(d)[0]
        assert all(x < v for x in dist(d, 0) + dist(reverse(d), 0))
        p = physical_paths(d, b, q)
        assert possible(p, [1]) and possible(p, [2, 3])
        assert not possible(p, [1, 2]) and not possible(p, [1, 3])
        assert link(d, [1, 2], b, time=q) == link(d, [1, 3], b) == 2
    print("Two-target star classification:", count, "pairs and 11 strong exchange failures")


def poly_remainder(p, g):
    p = p[:]
    while len(p) >= len(g):
        c = p[-1]
        for i, b in enumerate(reversed(g), 1):
            p[-i] -= c*b
        assert p.pop() == 0
    return p


def cyclotomic(n):
    p = [-1] + [0]*(n-1) + [1]
    for k in range(1, n):
        if n % k == 0:
            g = cyclotomic(k)
            quotient = []
            while len(p) >= len(g):
                c = p[-1]
                quotient.append(c)
                for i, b in enumerate(reversed(g), 1):
                    p[-i] -= c*b
                assert p.pop() == 0
            assert not any(p)
            p = quotient[::-1]
    return p


def fourier():
    for q, d in product(range(2, 6), (1, 2, 3)):
        n = q*d + 1
        gain = F(2, 3)
        phi = cyclotomic(n)
        l = lap(interval(n, d), gain)
        for z in range(-n-1, 0):
            p = [1]+[0]*(n-1)
            for k in range(n):
                p = [(z-d*(1+gain**2))*p[j] + gain*sum(
                    p[(j+k*s) % n]+p[(j-k*s) % n] for s in range(1, d+1))
                     for j in range(n)]
            p[0] -= at(l, z)
            assert not any(poly_remainder(p, phi))
    print("Fourier: 12 complete characteristic polynomials modulo cyclotomic relations")


def return_value(d, r, p):
    return link(d, d[r], reverse(d)[r], [0 if x == r else c for x, c in enumerate(p)])


def price(d, r, p):
    rev = reverse(d)
    return sum(p[x] for x in rev[r])


def check_dual(d, q, p, require_section=True):
    check_girth(d, q)
    for r in range(len(d)):
        a = dist(d, r)
        c = price(d, r, p)
        if require_section:
            assert return_value(d, r, p) == c
        for k in range(1, q+1):
            assert k*c <= sum(p[x] for x, j in enumerate(a) if 0 < j <= k)


def returns():
    roots = 0
    for q in range(2, 9):
        g = q+1
        # A rim with a different number of length-two detours per edge.
        arcs = edges(interval(g))
        n = g
        for i in range(g):
            for _ in range(1+i % 3):
                arcs.extend([(i, n), (n, (i+1) % g)])
                n += 1
        d = graph(n, arcs)
        check_dual(d, q, [1]*g+[0]*(n-g))
        roots += n
        # Unequal tight components, integral rescaling of the product law.
        parts = [interval(1+i*q, i) for i in range(3)]
        parts = [parts[i % 3] for i in range(g)]
        scale = (q+1)*(2*q+1)
        p = [scale//len(part) for part in parts for _ in part]
        base = interval(g)
        d = substitute(base, parts)
        check_dual(d, q, p)
        assert all(p[x]+q*price(d, x, p) == sum(p) for x in range(len(d)))
        roots += len(d)
        # Additivity independently of balance, with some zero costs.
        costs = [0 if i <= q else (i*i+2*i) % 7 for i in range(len(d))]
        offsets = [sum(map(len, parts[:i])) for i in range(g+1)]
        masses = [sum(costs[i:j]) for i, j in zip(offsets, offsets[1:])]
        for i, part in enumerate(parts):
            for x in range(len(part)):
                u = offsets[i]
                assert return_value(d, u+x, costs) == (
                    return_value(base, i, masses) +
                    return_value(part, x, costs[u:u+len(part)]))
        # Summing the necessary inequalities on the B side eliminates A.
        m = 2*q+1
        arcs = [(i, m+i) for i in range(m)] + [(i, m+(i+1) % m) for i in range(m)]
        d = graph(2*m, arcs + [(m+i, (i+1) % m) for i in range(m)])
        b = [0]*m+[1]*m
        check_dual(d, q, b, False)
        for x in range(2*m):
            assert sum(b[y] for y in d[x])-price(d, x, b) == 1-b[x]
            assert return_value(d, x, b) == 0
    print("Common return sections:", roots, "roots plus additivity and 7 strict separations")


def trace_matching(d, q, r):
    centers = {x for x, j in enumerate(dist(d, r)) if j < q}
    traces = {frozenset(centers.intersection(row)) for row in reverse(d)}
    maximal = sorted((t for t in traces if t and not any(t < u for u in traces)),
                     key=lambda s: tuple(sorted(s)))
    pairs = []
    size = len(maximal)
    for x in sorted(centers):
        h = [i for i, t in enumerate(maximal) if x in t]
        assert 1 <= len(h) <= 2
        if len(h) == 1:
            h.append(size)
            size += 1
        pairs.append(h)
    nb = [set() for _ in range(size)]
    for i, j in pairs:
        nb[i].add(j)
        nb[j].add(i)
    return transversal(nb)


def trace_tests():
    count = 0
    for q in range(2, 10):
        m = q+1
        base = graph(3*m, ((3*i+j, 3*((i+1) % m)+h)
                           for i, j, h in product(range(m), range(3), range(3)) if j != h))
        d = substitute(base, [graph(1+x % 4, []) for x in range(3*m)])
        check_girth(d, q)
        for r in range(len(d)):
            assert trace_matching(d, q, r) == 4+3*(q-2)
            count += 1
        for g in (m, m+2):
            # Forced prefix, cycle, common head, long return.
            z = q-2
            ys = range(z+1, z+1+g)
            t = z+1+g
            arcs = [(i, i+1) for i in range(z)]
            for i, y in enumerate(ys):
                arcs.extend([(z, y), (y, ys[(i+1) % g]), (y, t)])
            arcs.extend((i, i+1) for i in range(t, t+q-1))
            d = graph(t+q, arcs+[(t+q-1, 0)])
            check_girth(d, q)
            assert {i for i, j in enumerate(dist(d, 0)) if j < q} == set(range(t))
            h = [[int(j in d[i]) for j in range(1, t+1)] for i in range(t)]
            assert abs(elimination(h)[1]) == g
            p = [0]+[g]*z+[1]*g+[g-1]+[0]*(q-1)
            assert all(sum(p[y] for y in d[x]) == g for x in range(t))
            assert sum(p) == q*g-1
            # DP over all integer prices 0..b for each cycle vertex, capped sum at b.
            for b in range(1, 2*g+1):
                optimum = q*b+1
                for c in range(b+1):
                    dp = {0: 0}
                    for _ in ys:
                        nxt = {}
                        for j, cost in dp.items():
                            for a in range(b-c, b+1):
                                key = min(b, j+a)
                                nxt[key] = min(nxt.get(key, g*b), cost+a)
                        dp = nxt
                    optimum = min(optimum, z*b+c+dp[b])
                assert optimum == q*b-b//g
    print("Doubled trace matchings:", count, "roots and 16 integral multicover profiles")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so the checks are enabled")
    sheaves()
    fourier()
    phase_checks()
    circuit_checks()
    duality()
    model_checks()
    boundary_checks()
    returns()
    trace_tests()
    print("DATG 9: all exact checks passed")

