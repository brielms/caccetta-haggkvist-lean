"""Exact regression for DATG 100. Run from the repository root with -B -W error."""
from fractions import Fraction as Q
from itertools import combinations
from math import comb, factorial


def transpose(g):
    inc = [set() for _ in g]
    for x, row in enumerate(g):
        assert x not in row
        for y in row:
            assert 0 <= y < len(g) and x not in g[y]
            inc[y].add(x)
    return inc


def spans(g, omit=-1):
    alive = set(range(len(g))) - {omit}
    seen = {min(alive)}
    todo = list(seen)
    while todo:
        i = todo.pop()
        for j in g[i] - seen - {omit}:
            todo.append(j)
            seen.add(j)
    return seen == alive


def balls(g, q):
    seen = [set() for _ in g]
    levels = [seen]
    for _ in range(q):
        seen = [row.union(*(g[y] for y in seen[x])) for x, row in enumerate(g)]
        assert all(x not in row for x, row in enumerate(seen))
        levels.append(seen)
    return levels


def modules(g, rev, twin=None):
    # Force the smallest module containing each pair with an exterior predecessor.
    # Each distinguisher must enter. A proper module in a strong graph must
    # have a common predecessor, which is used for early termination.
    masks = [[sum(1 << j for j in row) for row in rel] for rel in (g, rev)]
    out, inc = masks
    full = (1 << len(g)) - 1
    small = set()
    for x, y in combinations(range(len(g)), 2):
        pred = inc[x] & inc[y]
        if not pred:
            continue
        chosen = (1 << x) | (1 << y)
        todo = 1 << y
        while todo and pred and chosen != full:
            bit = todo & -todo
            todo ^= bit
            j = bit.bit_length() - 1
            pred &= inc[j]
            extra = ((out[x] ^ out[j]) | (inc[x] ^ inc[j])) & ~chosen
            chosen |= extra
            todo |= extra
        if pred and chosen != full:
            assert twin == (x, y) and chosen.bit_count() == 2
            small.add((x, y))
    assert small == ({twin} if twin else set())


def interval(q, d):
    n = q*d+1
    return [{(x+j) % n for j in range(1, d+1)} for x in range(n)]


def gate_example(q, d, t):
    # Start one base vertex above the hypothetical order. This is a free
    # control, not a tight CH counterexample. Test one padding step too.
    base = interval(q, d)
    base.append(base[0].copy())
    base[-2].remove(0)
    base[-2].add(len(base)-1)
    assert spans(base) and spans(transpose(base))
    balls(base, q)
    n = len(base)*t + 1
    x, y, z = 0, n-1, 1
    graph = []
    blocks = [set(range(i*t, (i+1)*t)) for i in range(len(base))]
    blocks[0].add(y)
    for a in range(n):
        b, label = divmod(a if a != y else 0, t)
        targets = sorted(base[b])
        internal = {b*t + (label+1) % t}
        if 0 in internal:
            internal.add(y)
        outside = set().union(*(blocks[i] for i in targets))
        for j in range(len(internal) + int(0 in targets)):
            outside.remove(t*targets[label % d]+1+(label+j) % (t-1))
        graph.append(internal | outside)
    for sibling in (False, True):
        if sibling:
            graph[x].remove(z)
            graph[x].add(y)
        rev = transpose(graph)
        assert all(len(row) == d*t for row in graph)
        assert spans(graph) and spans(rev)
        balls(graph, q)
        for a, row in enumerate(base):
            for b in row:
                assert max(len(blocks[b] - graph[i]) for i in blocks[a]) in (1, 2)
                assert max(len(blocks[a] - rev[i]) for i in blocks[b]) <= 6
        for rel in (graph, rev):
            matches = {(a,b) for a,b in combinations(range(n), 2) if rel[a] == rel[b]}
            assert matches == (set() if sibling else {(x, y)})
        modules(graph, rev, None if sibling else (x, y))
        if sibling:
            assert rev[y] == rev[x] | {x}
            assert graph[x] - graph[y] == {y} and graph[y] - graph[x] == {z}
            extra = [row.copy() for row in graph]
            extra[x].add(z)
            balls(extra, q)
        else:
            quot = [row - {y} for row in graph[:-1]]
            assert spans(quot) and spans(transpose(quot))
            modules(quot, transpose(quot))
    assert n - (q*d*t+1) == 2*t


def gate_verify():
    for q in range(2, 7):
        for d in (2, 3):
            gate_example(q, d, 16)
    # LYM by maximal chains, plus the restricted binomial envelope.
    for u in range(17):
        for j in range(u+1):
            assert comb(u, j)*factorial(j)*factorial(u-j) == factorial(u)
            assert max(comb(u, k) for k in range(j, u+1)) == comb(u, max(j, u//2))
    for q in range(5, 501):
        k = q//2+2
        assert min(2*q+k-2, q+1+q*q//4) >= 2*q+q//2
    print("Gate: 10 padded controls, 20 lifts, 10 prime quotients; antichain and atom floors OK")


def loads(g, p, q):
    v = list(p)
    for i, row in enumerate(g):
        for j in row:
            v[j] += q*p[i]
    return v


def freeze(g, rev, q):
    n = len(g)
    x = [Q(0)]*n
    live = set(range(n))
    while live:
        choices = {}
        for j, row in enumerate(rev):
            demand = int(j in live) + q*len(row & live)
            if demand:
                used = (0 if j in live else x[j]) + q*sum(x[i] for i in row-live)
                choices[j] = Q(1-used, demand)
        level = min(choices.values())
        frozen = set().union(*(rev[j] | {j} for j, value in choices.items() if value == level)) & live
        assert frozen and level > max(x)
        for i in frozen:
            x[i] = level
        live -= frozen
    val = loads(g, x, q)
    assert max(val) == 1 and min(x) > 0
    for i in range(n):
        assert any(val[j] == 1 and x[i] == max(x[a] for a in rev[j] | {j})
                   for j in g[i] | {i})
    return x


def uniform(n, support):
    return [Q(int(i in support), len(support)) for i in range(n)]


def families(q, m, second):
    r = 2*q+7
    if not second:
        g = [{(i+1) % r, (i+2) % r} for i in range(r)]
        g[0].add(r)
        g.extend({1, i+1} if i+1 < m+r else {1} for i in range(r, m+r))
        hot = [1]
        fan = set(range(r, m+r))
    else:
        g = [{(i+1) % (m+q+1)} for i in range(m+q+1)]
        for i in range(m):
            g[i].update(range(m, m+min(2, i)+1))
        hot = [m, m+1, m+2]
        fan = set(range(m))
    n = len(g)
    inc = transpose(g)
    assert spans(g) and spans(inc)
    modules(g, inc)
    assert len(set(map(len, g))) > 1 and len(set(map(len, inc))) > 1
    assert any(len(g[i]) != len(inc[i]) for i in range(n))
    assert [i for i in range(n) if 1+q*len(inc[i]) > n] == hot
    assert [len(inc[i]) for i in hot] == ([m,m,m-1] if second else [m+2])
    cuts = {i for i in range(n) if not (spans(g, i) and spans(inc, i))}
    x = freeze(g, inc, q)
    if second:
        assert sum(x) <= Q(m+q+3, 1+q*m)+Q(q-2, q) < 1
        selected = {0} | set(range(m+1, n))
        assert selected <= cuts
        assert max(loads(g, uniform(n, selected), q)) == 1
        assert max(loads(g, uniform(n, selected | {m}), q)) < 1
    else:
        assert cuts == {0,1} | set(range(r, n-1))
        assert cuts - {1} <= inc[1] and g[1]
        assert sum(x) >= Q(r-3, 2*q+1) > 1
        assert max(loads(g, uniform(n, set(range(0, 2*q+1, 2))), q)) <= 1

    # Both extremal cuts in X.3, for every root, rank and priced column.
    H, R = balls(g, q+1), balls(inc, q+1)
    for i in range(n):
        for j in range(1, q):
            lower = H[j][i]
            upper = set(range(n)) - R[q-j][i] - {i}
            assert lower <= upper
            def boundary(F):
                return g[i].union(*(g[a] for a in F)) - F
            assert boundary(lower).isdisjoint(boundary(upper))
    price = [1 if i in fan and i != 0 else 2*m for i in range(n)]
    if q > 2:
        for i in range(n):
            assert (q-1)*sum(price[j] for j in g[i]) > sum(price[j] for j in inc[i])

    # Exact deletion residuals and the contraction obstruction for any K.
    def profile(law):
        assert sum(law.values()) == 1
        return [law.get(i, Q(0)) for i in range(n)]
    points = {(i, j) for i in hot for j in inc[i] if g[j] == {i}}
    if second:
        assert points == {(m+1,m), (m+2,m+1)}
        alpha = Q(q-2, q*(q-1)-1)
        assert 0 <= alpha < Q(1,q) and (q+1)*alpha <= 1
        law = {0: Q(1,q), 2: (1-alpha)/q}
        law.update({i: alpha for i in range(m+2, n)})
        actions = [profile(law), profile({m: 1}), profile({m+1: 1})]
        expected = [[1-alpha,-alpha,0], [0,q-1,-1], [-1,0,q-1]]
        assert alpha < (1-alpha)*(q-1)**2
    else:
        assert points == {(1,n-1)}
        actions = [profile({n-1: 1})]
        expected = [[q-1]]
    for root, p, row in zip(hot, actions, expected, strict=True):
        v = loads(g, p, q)
        assert p[root] == 0 and v[root] > 1
        assert max(v[:root]+v[root+1:]) <= 1
        assert [v[j]-1 for j in hot] == row
    assert fan <= inc[hot[0]]
    assert all(i+1 in g[i] for i in sorted(fan)[:-1])
    assert any(j not in g[i] and i not in g[j] for i,j in combinations(range(n),2))
    for a in range(m//2, m+1):
        assert Q(3*q*a, 4*(a+r+1)) > 1


def weight_verify():
    for q in range(2, 10):
        for d in range(1, 5):
            g = interval(q, d)
            p = uniform(len(g), set(range(len(g))))
            assert freeze(g, transpose(g), q) == p
            assert all(v == 1 for v in loads(g, p, q))
            assert all(sum(j in cut for cut in g) == d for j in range(len(g)))
        for m in (8*(2*q+7), 8*(2*q+7)+1):
            for second in (False, True):
                families(q, m, second)
    print("F, S: 32 positive equality controls and 32 separating graphs, including P38 and P83")


def cn_rows_union(rows, mask):
    result = 0
    while mask:
        bit = mask & -mask
        result |= rows[bit.bit_length() - 1]
        mask ^= bit
    return result


def cn_transpose(rows):
    incoming = [0] * len(rows)
    for i, row in enumerate(rows):
        while row:
            bit = row & -row
            incoming[bit.bit_length() - 1] |= 1 << i
            row ^= bit
    return incoming


def cn_check_degree_free(rows, degree, q):
    incoming = cn_transpose(rows)
    assert len(set(rows)) == len(set(incoming)) == len(rows)
    for x, row in enumerate(rows):
        assert row.bit_count() == incoming[x].bit_count() == degree
        assert (row & incoming[x]) == 0
        ball = 0
        layer = row
        for j in range(1, q + 1):
            ball |= layer
            assert not (ball & (1 << x))
            assert ball.bit_count() >= j * degree
            layer = cn_rows_union(rows, layer) & ~ball
    return incoming


def cn_verify():
    families = 0
    for q in range(2, 11):
        for c in range(1, 4):
            h = q * c + 1
            inner = [sum(1 << ((i + step) % h) for step in range(1, c + 1))
                     for i in range(h)]
            cn_check_degree_free(inner, c, q)
            # Follow the unique sink in the open successor interval.
            orbit = [0]
            while len(orbit) < h:
                i = orbit[-1]
                sinks = [z for z in range(h) if (inner[i] >> z) & 1
                         and not (inner[z] & inner[i])]
                assert sinks == [(i + c) % h]
                orbit.append(sinks[0])
            assert len(set(orbit)) == h
            for j, x in enumerate(orbit):
                union = 1 << x
                for shift in range(q):
                    row = inner[orbit[(j + shift) % h]]
                    assert not union & row
                    union |= row
                assert union == (1 << h) - 1
            n = (q + 1) * h
            d = h + c
            blocks = [((1 << h) - 1) << (i * h) for i in range(q + 1)]
            rows = [(inner[z] << (i * h)) | blocks[(i + 1) % (q + 1)]
                    for i in range(q + 1) for z in range(h)]
            assert n == q * d + 1
            # The all-points ball assertion above is for the inner interval.
            # Products can have smaller initial balls, so test freeness alone.
            incoming = cn_transpose(rows)
            assert len(set(rows)) == len(set(incoming)) == n
            for x, row in enumerate(rows):
                assert row.bit_count() == incoming[x].bit_count() == d
                ball = 0
                layer = row
                for _ in range(q):
                    ball |= layer
                    assert not ball & (1 << x)
                    layer = cn_rows_union(rows, layer) & ~ball
            for i, block in enumerate(blocks):
                # Complete joins prove survival after any h-1 vertex losses.
                cut = blocks[(i + 1) % (q + 1)]
                assert (cn_rows_union(rows, block) & ~block) == cut
                assert (block | cut).bit_count() < n
                for z in range(i * h, (i + 1) * h):
                    assert (rows[z] & ~block) == cut
                    assert (incoming[z] & ~block) == blocks[i - 1]
                reached = block
                for t in range(1, q + 1):
                    new = cn_rows_union(rows, reached) & ~reached
                    assert new == blocks[(i + t) % (q + 1)]
                    reached |= new
                assert reached == (1 << n) - 1
            families += 1
    assert families == 27
    print("C.1, C.6: 27 interval and 27 cyclic-product checks passed")


def ap_verify():
    """Integer checks for the fragment induction and alternating argument."""
    def iterate(q, k, d, z):
        for _ in range(q - 1):
            z += max(k, d - (z - 1) // q)
        return z

    for q in range(2, 33):
        assert sum(q - 2 * i + 1 for i in range(1, q // 2 + 1)) == q * q // 4
        for u in range(q + 1, 4 * q + 1):
            assert 2 * u + q - u // q >= 2 * q + u - 2
        for d in range(2, 17):
            if q >= 5 and d >= 4:
                k = d - 1
                assert 3 + (q - 2) * d - (2 * q + k - 2) == (q - 3) * (d - 2)
                assert min(2 * q + k - 2, q + 1 + q * q // 4) >= 2 * q + 1
            for k in range(1, d):
                h = d - k
                images = [iterate(q, k, d, z) for z in range(1, k + 1)]
                extra = images[-1] - q * k
                assert extra >= 0
                assert all(0 <= v - u <= 1 for u, v in zip(images, images[1:]))
                if k > q * h:
                    assert extra == 0
                # t+r ranges over 1,...,(q-1)k-1 by (A1).
                for tr in range(1, (q - 1) * k):
                    assert d - (q * k - tr - 1) // q == h + tr // q + 1
                    amin = q * h + max(1, tr - (q - 2))
                    assert min(k, tr + extra) <= amin
    # Check the Hall formula independently by building all reachable masks of
    # used right endpoints, allowing partial matchings in arbitrary subsets.
    count = 0
    for m in range(1, 4):
        for n in range(1, 5):
            for mask in range(1 << (m * n)):
                rows = [(mask >> (i * n)) & ((1 << n) - 1) for i in range(m)]
                used = {0}
                for row in rows:
                    nxt = set(used)
                    for taken in used:
                        free = row & ~taken
                        while free:
                            bit = free & -free
                            nxt.add(taken | bit)
                            free ^= bit
                    used = nxt
                hall = m
                for subset in range(1 << m):
                    neighbors = 0
                    for i, row in enumerate(rows):
                        if (subset >> i) & 1:
                            neighbors |= row
                    hall = min(hall, m - subset.bit_count() + neighbors.bit_count())
                assert max(x.bit_count() for x in used) == hall
                count += 1
    print("Fragment growth and alternating counts checked, Hall matrices", count)


# Section P. Backward pair counts, shell prices, and the degree window.
def bp_ceil(numerator, denominator):
    return (numerator + denominator - 1) // denominator


def bp_graph(rows, q):
    from fractions import Fraction as F

    n = len(rows)
    vertices = set(range(n))
    d = len(rows[0])
    assert d and all(len(row) == d and row <= vertices for row in rows)
    inc = [set() for _ in vertices]
    for x, row in enumerate(rows):
        for y in row:
            inc[y].add(x)

    def balls(rel):
        h = [[set() for _ in vertices]]
        for _ in range(q):
            h.append([rel[x].union(*(rel[y] for y in h[-1][x])) for x in range(n)])
            assert all(x not in h[-1][x] for x in vertices)
        return h

    H, R = balls(rows), balls(inc)
    i = q // 2
    ell = q - i
    k = [[len(row & other) for other in rows] for row in rows]
    gaps = [(x, y) for x in vertices for y in vertices - {x}
            if y not in H[i][x] and x not in H[ell][y]]
    V = sum((len(col) - d) ** 2 for col in inc)
    for a in range(1, n):
        beta = sum(len(inc[x]) - d for x in range(a))
        assert n * beta ** 2 <= V * a * (n - a)
    miss = sum(d * (d - 1) // 2 - sum(k[x][y] for y in rows[x]) for x in vertices)
    assert miss >= 0
    assert sum(k[x][y] for x in vertices for y in vertices - {x}) == n*d*(d-1)+V
    assert sum(k[x][y] for x in vertices for y in rows[x]) == n*d*(d-1)//2 - miss
    U = sum(len(H[i][x]) + len(H[ell][x]) - q*d for x in vertices)
    U += F(sum(k[x][y] for x, y in gaps), d)
    assert n*d*(n-1-q*d) == d*U + sum(d-k[x][y] for x, y in gaps)
    extra = sum(d-k[x][y] for j in (i, ell) for x in vertices
                for y in H[j][x] - rows[x])
    assert d*U == V + 2*miss + extra - (q-2)*n*d*d
    J = max(k[x][y] for x in vertices for y in rows[x])
    K = max(k[x][y] for x in vertices for y in vertices - {x})
    u = d - J
    assert u >= 1
    B = bp_ceil(d*u*u, u + (d-1)*K)
    floor = [0, d]
    for j in range(2, q+1):
        centers = floor[-1]+1
        floor.append(max(floor[-1], d+B if j == 2 else 0,
                         bp_ceil(centers*d*d, d+(centers-1)*K)))
        assert all(len(H[j][x]) >= floor[j] for x in vertices)
    assert all(floor[j]+floor[q-j] <= n-1 for j in range(q+1))
    # Compare the actual adjacent-layer charge in both orientations and
    # with its expansion as a sum of differences of reverse balls.
    weights = [min(F(d, 24), len(vertices - {x} - H[ell][x] - R[ell][x])
                   + max(0, len(H[ell][x])-ell*d)) for x in range(n)]
    charge = sum(weights[x] * j for j in range(1, q+1)
                 for y in vertices for x in H[j][y] - H[j-1][y])
    assert charge == sum(weights[x] * j * (len(R[j][x])-len(R[j-1][x]))
                         for x in vertices for j in range(1, q+1))
    assert charge == sum(weights[x] * (len(R[q][x])-len(R[j][x]))
                         for x in vertices for j in range(q))
    path_moments(rows, inc, H, k, q, d)
    return H, V, U


def bp_thin(q):
    # One root, a cycle of d points, d-1 common exits, q return blocks.
    d = q+1
    cycle = list(range(1, d+1))
    exits = set(range(d+1, 2*d))
    blocks = [set(range((i+2)*d, (i+3)*d)) for i in range(q)]
    rows = [set(cycle)]
    rows += [{(x % d)+1} | exits for x in cycle]
    rows += [blocks[0].copy() for _ in exits]
    for nxt in blocks[1:] + [set(cycle)]:
        rows.extend(nxt.copy() for _ in range(d))
    rows[-1].remove(1)
    rows[-1].add(0)
    H, V, _ = bp_graph(rows, q)
    assert H[2][0] - H[1][0] == exits and len(H[2][0]) == 2*d-1 and V > 0
    prefix = H[1][0]
    for floor in (d-1, d):
        copies = {x: 1 for x in prefix}
        for x in prefix:
            retained = rows[x] & prefix
            assert len(retained) == 1
            copies[min(retained)] += max(0, floor-len(retained))
        assert sum(copies.values()) == d + d*(floor-1)
        lifted = [(x, a) for x in prefix for a in range(copies[x])]
        new = [{j for j, (y, _) in enumerate(lifted) if y in rows[x]} for x, _ in lifted]
        assert min(map(len, new)) == floor
        for root in range(len(new)):
            ends = {root}
            for _ in range(q):
                ends = set().union(*(new[y] for y in ends))
                assert root not in ends


def bp_verify():
    from fractions import Fraction as F
    from math import comb

    # Exact rational consequences of P5 through P12.
    eps = F(1, 320) + F(1, 57600)
    assert (F(1, 16)-F(1, 360))**2 > eps
    assert 1-F(1, 180)-24*eps >= F(11, 12)
    assert F(1, 2)+F(1, 32)+F(1, 24)+F(1, 320)+F(3, 720) <= F(7, 12)
    assert F(7, 12)+F(1, 24) == F(5, 8)
    assert 3*F(5, 8) <= 2-F(1, 120)
    assert F(11-7, 12*24)-F(7, 2*24*24) == F(1, 128)
    assert 4*(F(1, 128)-F(1, 8*180)) > F(1, 40)
    assert F(1, 160)+F(1, 720) < F(1, 128)
    for h in range(3, 1025):
        d = 40*h*h
        q = 2*d-h
        s, t = h//2, (h+1)//2
        assert 2*(q//2) <= q and q//2 > F(5*d, 8)
        assert (h+3)**2 < 4*d and (h+3)**2+(h+2)**2 < 4*d
        assert 4*(comb(s+2, 2)+comb(t+2, 2)) <= (h+3)**2
        assert 4*(comb(s, 2)+comb(t, 2)) <= h*h
        assert 8*comb(t-1, 2) <= h*h and 8*(h-2) <= h*h
        assert 180*(h-1) <= d and 360*(t-1) <= d and 4*t*(t-1) <= h*h
        assert 2*(d-h+1) > h*h//4
        assert 4*(F(1, 128)-F(h-1, 8*d)) > F(h*(h-1), d)
        assert F(t*(t-1), d)+F(t-1, 2*d) < F(1, 128)
    for d in range(2, 65):
        for j in range(2, 2*d+1):
            q = max(2*d-2, 2*j-1)
            for b in range(d):
                assert j*d-1-b+(2*d-1-b)*max(0, b-1) <= q*(d-1)
    for d in range(3, 129):
        for h in (3, 4):
            q = 2*d-h
            if q < 3:
                continue
            ell = q-d+2
            assert ell == (q+1)//2
            for b in range(1, d):
                assert (ell-1)*d-2*d+b*(2*d-1-b) <= q*(d-1)-h
                assert ell*d-2*d+b*(2*d-2-b) <= q*(d-1)+1-h
                assert ell*d-1-b+b*(2*d-1-b) <= q*d
            if q % 2 == 0:
                assert d*(d-2) > 2*d-1 and 2*d*(d-2) == q*d
    count = 0
    for q in range(2, 13):
        for d in range(1, 6):
            n = q*d+1
            rows = [{(x+i) % n for i in range(1, d+1)} for x in range(n)]
            H, V, U = bp_graph(rows, q)
            assert U == V == 0 and all(len(H[j][0]) == j*d for j in range(q+1))
            if q % 2:
                assert 2*len(H[q//2][0]) - q*d == -d
            n += q
            rows = [{(x+i) % n for i in range(1, d+1)} for x in range(n)]
            rows[0].remove(d)
            rows[0].add(d+1)
            _, V, _ = bp_graph(rows, q)
            assert V == 2
            count += 2
    for q in range(2, 11):
        bp_thin(q)
        count += 1
    print("P: complementary packing graphs", count, "thin-layer completions", 18,
          "gap boundaries", 1022)


def path_moments(rows, inc, H, k, q, d):
    n = len(rows)
    # Exact length and flat cumulative coefficients at the same root.
    for root in range(min(3, n)):
        p = [int(i == root) for i in range(n)]
        prefix = [0]*n
        for j in range(1, q+1):
            prefix = [a+b for a, b in zip(prefix, p, strict=True)]
            for weights in (prefix, p):
                active = [i for i, a in enumerate(weights) if a]
                energy = d*sum(a*a for a in weights) + 2*sum(
                    k[i][v]*weights[i]*weights[v] for i, v in combinations(active, 2))
                ends = [sum(weights[i] for i in col) for col in inc]
                assert sum(ends) == d*sum(weights) and sum(a*a for a in ends) == energy
                support = {i for i, a in enumerate(ends) if a}
                assert support <= H[j][root]
                assert (sum(ends)**2 + energy-1)//energy <= len(support)
                if weights is prefix:
                    assert support == H[j][root]
            p = ends
            assert sum(p) == d**j and p[root] == 0
    for j in range(2, (q+1)//2+1):
        m = 1+(j-1)*d
        assert m*d*d == j*d*(d+(m-1)*Q(d-1, j))
        for x in range(n):
            if len(H[j-1][x]) >= (j-1)*d and len(H[j][x]) < j*d:
                centers = [x] + sorted(H[j-1][x])[:m-1]
                assert 2*j*sum(k[u][v] for u, v in combinations(centers, 2)) > (d-1)*m*(m-1)


def cut_checks():
    # Enumerate every proper shore on small interval controls, including
    # nontranslated minimizers, and check the uncrossing identity.
    count = 0
    for q in range(2, 7):
        for d in range(1, 4):
            g = interval(q, d)
            n = len(g)
            if n > 13:
                continue
            rows = [sum(1 << j for j in row) for row in g]
            full = (1 << n)-1
            def boundary(x):
                return cn_rows_union(rows, x) & ~x
            fragments = {}
            for a in range(1, full):
                b = boundary(a)
                if (a | b) != full:
                    assert b.bit_count() >= d
                    if b.bit_count() == d:
                        fragments[a] = b
            assert all(1 << i in fragments for i in range(n))
            for a, b in combinations(fragments, 2):
                if not (a & b) or (a | b | fragments[a] | fragments[b]) == full:
                    continue
                u, v = fragments[a & b], fragments[a | b]
                assert (u & v) == (fragments[a] & fragments[b])
                assert (u | v) == (fragments[a] | fragments[b])
                count += 1
    assert count
    from math import isqrt
    def degree(q):
        gap = (1+isqrt(1+320*q))//160
        return (q+max(4, gap))//2
    for q in range(2, 100001):
        d = degree(q)
        h = 2*d-q
        assert h <= 4 or 40*h*h <= d
        assert h+2 >= 5 and 40*(h+2)**2 > d+1
    assert [degree(q) for q in (1995, 7990, 31980)] == [1000, 4000, 16000]
    for q in range(3, 50):
        for k in range(1, 2*q+1):
            d = k+2
            assert 1+2*(q-1)+(q-1)*k+k == q*d-1
            assert 1+3*(q-2)+1 == 3*q-4
            if k <= q:
                assert 2*k+1 < 2*q+2
            h = d-k
            for a in range(q*h+1, min(q*h+9, q*d-k)):
                b = q*d-k-a
                assert b > 0
                def lower(m, c):
                    return sum(max(0, d-c-j-(m-j-1)//q) for j in range(min(m, d-c)))
                assert lower(b+k, 0) >= sum(h+1-j for j in range(min(b+k,h+1)))
                assert lower(b+k, 0) >= lower(b, k)
            vals = [z+max(1, h+1-(z-1)//q) for z in range(1, 5*q)]
            assert all(0 <= y-x <= 1 for x, y in zip(vals, vals[1:]))
    print("Fragment arithmetic and anchored uncrossing pairs", count)


def parity_check(g, mu, q):
    n = len(g)
    inc = transpose(g)
    d = len(g[0])
    assert all(len(row) == d for row in g)
    assert sum(mu) == 1 and min(mu) > 0
    assert all(sum(mu[x] for x in inc[y]) == d*mu[y] for y in range(n))
    sigma = sum(z*z for z in mu)
    exact = [None, g]
    for _ in range(2, q+1):
        exact.append([set().union(*(g[y] for y in row)) for row in exact[-1]])
    odd = [set() for _ in g]
    even = [set() for _ in g]
    def phi(R):
        return sum(mu[x]*sum(mu[y] for y in row) for x, row in enumerate(R))
    for j in range(1, q+1):
        rel = odd if j % 2 else even
        for x in range(n):
            assert x not in exact[j][x]
            rel[x].update(exact[j][x])
        assert phi(rel) >= ((j+1)//2)*d*sigma
    H, Z = [], []
    for x in range(n):
        back = {z for z in range(n) if x in odd[z]}
        H.append(even[x] & back)
        Z.append(set(range(n)) - even[x] - back - {x})
    E = phi(odd) + phi(even) - q*d*sigma
    assert E >= 0 and 1 == (q*d+1)*sigma + E + phi(Z) - phi(H)
    b = max(len(H[y])+sum(y in row for row in H) for y in range(n))
    assert 2*phi(H) <= b*sigma
    if q > 2:
        active = sum(mu[x]*mu[z]*len(g[x]-inc[z]-g[z]) for x in range(n)
                     for z in exact[2][x])/d
        assert E >= active
    for a in range(1, n):
        shore = set(range(a))
        v = [d*int(x in shore)-len(g[x] & shore) for x in range(n)]
        mean = Q(sum(v), n)
        norm = sum((z-mean)**2 for z in v)
        assert norm or mean == 0
        lower = Q(1, n) + (mean**2/norm if norm else 0)
        assert sigma >= lower
        assert Q(b, 2) >= q*d+1 - 1/lower


def parity_verify():
    count = 0
    for q in range(2, 10):
        for d in range(1, 4):
            g = interval(q, d)
            n = len(g)
            mu = [Q(1,n)]*n
            parity_check(g, mu, q)
            count += 1
            if d > 1:
                g.append(g[0].copy())
                g[n-1].remove(0)
                g[n-1].add(n)
                mu.append(Q(1,n*d))
                mu[0] -= mu[-1]
                parity_check(g, mu, q)
                count += 1
            n = (q+1)*d
            ring = [{((x//d+1)*d+j) % n for j in range(d)} for x in range(n)]
            parity_check(ring, [Q(1,n)]*n, q)
            count += 1
    print("R: stationary identities, overlap and cut charges on", count, "graphs")


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    gate_verify()
    cn_verify()
    cut_checks()
    ap_verify()
    bp_verify()
    parity_verify()
    weight_verify()
    print("DATG 100: all exact checks passed")


if __name__ == "__main__":
    main()
