#!/usr/bin/env python3
"""Exact finite checks for DATG 57. Graph rows are sets of heads."""
from collections import Counter, deque
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import factorial


def graph(n):
    return [set() for _ in range(n)]


def reverse(a):
    b = graph(len(a))
    for i, row in enumerate(a):
        for j in row:
            b[j].add(i)
    return b


def interval(n, d=1):
    return [{(x + j) % n for j in range(1, d + 1)} for x in range(n)]


def undirected(a):
    return [s | t for s, t in zip(a, reverse(a))]


def distances(a, x, radius=None):
    dist = {x: 0}
    queue = deque([x])
    while queue:
        i = queue.popleft()
        if dist[i] != radius:
            for j in a[i]:
                if j not in dist:
                    dist[j] = dist[i] + 1
                    queue.append(j)
    return dist


def geometry(a, q, strong=True, prime=False):
    b = reverse(a)
    for i in range(len(a)):
        d = distances(a, i, None if strong else q-1)
        assert not strong or len(d) == len(a)
        assert all(j not in d or d[j] >= q for j in b[i])
    if prime:
        # A module containing a pair contains each distinguisher.
        dif = [[(a[i] ^ a[j]) | (b[i] ^ b[j]) for j in range(len(a))]
               for i in range(len(a))]
        for i, j in combinations(range(len(a)), 2):
            known = {i, j}
            queue = [j]
            while queue and len(known) < len(a):
                new = dif[i][queue.pop()] - known
                known.update(new)
                queue.extend(new)
            assert len(known) == len(a), (i, j, known)


def apply(a, q, w):
    return [w[i] + q * sum(w[j] for j in row) for i, row in enumerate(a)]


def feasible(a, q, p, w):
    assert min(p + w) >= 0 and max(p + w) <= 1
    assert max(apply(reverse(a), q, p)) <= 1 <= min(apply(a, q, w))
    assert sum(p) <= sum(w)


def saddle(a, q, p, w):
    feasible(a, q, p, w)
    assert sum(p) == sum(w)
    value = F(1, sum(p))
    if len(a) <= 110:
        u = undirected(a)
        for i in range(len(a)):
            layers = distances(u, i)
            mass = sum(w[j] for j in layers)
            assert max(layers.values()) + 1 < 2*q*mass
    return value


def acyclic(a, keep):
    keep = set(keep)
    b = reverse(a)
    queue = [i for i in keep if not b[i] & keep]
    while queue:
        i = queue.pop()
        keep.remove(i)
        queue.extend(j for j in a[i] & keep if not b[j] & keep)
    return not keep


def kernel(a, chosen, k=1):
    if any(a[i] & chosen for i in chosen):
        return False
    hit = set(chosen)
    for _ in range(k):
        hit |= {i for i, row in enumerate(a) if row & hit}
    return len(hit) == len(a)


def extragradient(a, q, steps, degree):
    n, b = len(a), reverse(a)
    scale = 1 + q * degree
    assert max(map(len, a + b)) <= degree

    def update(z, at):
        grad = [x - 1 for x in apply(a, q, at[n:])]
        grad += [1 - x for x in apply(b, q, at[:n])]
        return [max(0, min(1, x - F(d, scale))) for x, d in zip(z, grad)]

    z = total = [0] * (2 * n)
    for _ in range(steps):
        y = update(z, z)
        z = update(z, y)
        total = [u + v for u, v in zip(total, y)]
    p = [F(x, steps) for x in total[:n]]
    w = [F(x, steps) for x in total[n:]]
    loads = apply(b, q, p)
    fixed = [F(p[i], max(1, max(loads[j] for j in a[i] | {i}))) for i in range(n)]
    cover = [x + max(0, 1 - t) for x, t in zip(w, apply(a, q, w))]
    assert sum(p) - sum(fixed) <= sum(max(0, x - 1) for x in loads)
    feasible(a, q, fixed, cover)
    assert steps * (sum(cover) - sum(fixed)) <= n * scale
    return fixed, cover


def transport(a, q):
    n = len(a)
    f = [F(i + 1, n + 1) for i in range(n)]
    h = [F(1, 2 * i + 1) for i in range(n)]
    assert sum(x*y for x, y in zip(f, apply(a, q, h))) == sum(
        x*y for x, y in zip(apply(reverse(a), q, f), h))
    b, u = reverse(a), undirected(a)
    degree = max(map(len, u))
    balls = [distances(u, i, 3 * (q - 1)) for i in range(n)]
    if all(3 * (q - 1) in d.values() for d in balls):
        avg = [0] * n
        for d in balls:
            i = max(d, key=d.get)
            packet = [0] * n
            while True:
                if d[i] % 3 == 0:
                    packet[i] = F(1, q)
                if not d[i]:
                    break
                i = min(j for j in u[i] if d.get(j) == d[i] - 1)
            assert sum(packet) == 1 and max(apply(b, q, packet)) <= 1
            avg = [v + F(w, n) for v, w in zip(avg, packet)]
        assert sum(avg) == 1 and max(apply(b, q, avg)) <= 1
    for steps in (1, 3, 8):
        p, w = extragradient(a, q, steps, degree)
        for i in {0, n // 2, n - 1}:
            ids = {v: j for j, v in enumerate(distances(u, i, 2*steps+2))}
            small = [{ids[t] for t in a[v] if t in ids} for v in ids]
            local = extragradient(small, q, steps, degree)
            assert (p[i], w[i]) == (local[0][0], local[1][0])


def open_rank(a, q, k):
    b = reverse(a)
    h = [set().union(*(b[j] for j in row)) - {i} for i, row in enumerate(a)]
    rho = [min(1, F(k, 1 + len(neighbors))) for neighbors in h]
    assert max(apply(b, q, rho)) <= q * k + 1
    if len(a) <= 7:
        count = [0] * len(a)
        for order in permutations(range(len(a))):
            prev, group = set(), set()
            for x in order:
                if len(prev & h[x]) < k:
                    group.add(x)
                    count[x] += 1
                prev.add(x)
            assert all(len(r & group) <= k for r in b)
        assert count == [factorial(len(a)) * p for p in rho]
    return sum(rho)


def fan(q):
    n = q + 4
    a = interval(n)
    for i in range(q, n - 1):
        a[i].add(0)
    geometry(a, q, prime=True)
    assert 1 + q * max(map(len, reverse(a))) > n
    assert open_rank(a, q, 1) == q + 1
    c = [F(0)]
    for _ in range(q + 1):
        c.append((1 - c[-1]) / q)
    w = c[1:] + [0] * (n - q - 1)
    p = list(reversed(c[1:q+1])) + [0] * (n - q - 1) + [c[-1]]
    assert 1 / saddle(a, q, p, w) == 1 + (1 - F(-1, q)**(q+1)) / (q+1)**2
    return a


def split_rows(a, q, cells):
    active = set().union(*cells)
    while True:
        live = [c & active for c in cells]
        if not all(live):
            return None
        remove = set().union(*(a[next(iter(c))] for c in live if len(c) == 1))
        if not remove & active:
            break
        active -= remove
    p = [0] * len(a)
    for c in live:
        for i in c:
            p[i] = F(1, q * len(c))
    assert sum(p) == 1 and max(apply(reverse(a), q, p)) <= 1
    return p


def partition_family(q):
    sizes = [6] + [2] * (q - 1)
    n = sum(sizes)
    a = interval(n) + graph(q)
    cells, start = [], 0
    for j, size in enumerate(sizes):
        block = set(range(start, start + size))
        cells.append(block)
        for i in block:
            a[i].add(n + j)
        start += size
    for i in range(q):
        a[n + i].update(cells[(i + 1) % q])
    geometry(a, q, prime=True)
    assert 1 + q * max(map(len, reverse(a))) > len(a)
    for k in range(1, 9):
        assert open_rank(a, q, k) == sum(min(k, s + 1) for s in sizes)
    p = split_rows(a, q, cells)
    eps = F(q - 1, 2 * q * q)
    p = [F(x, 1 + eps) for x in p[:n] + [eps] * q]
    assert sum(p) > 1 and max(apply(reverse(a), q, p)) <= 1
    return a


def marked(q, k, j):
    n = 2 * k
    names = [(i, t) for i in range(n) for t in ("burht" if i in (0, j) else "burh")]
    ids = {v: i for i, v in enumerate(names)}
    a = graph(len(names))

    def v(i, t):
        return ids[i % n, t]

    p, w = [0] * len(a), [0] * len(a)
    for i in range(n):
        a[v(i, "b")] = {v(i+1, "b"), v(i, "u")}
        a[v(i, "h")] = {v(i+1, "b"), v(i+2, "b")}
        a[v(i, "u")] = a[v(i, "h")] | {v(i, "r")}
        a[v(i, "r")] = {v(i, "h"), v(i+1, "h")}
        p[v(i, "b")] = w[v(i, "b")] = F(1, q+1)
    for lo, hi in [(0, j), (j, n)]:
        a[v(lo, "u")].add(v(lo, "t"))
        a[v(lo, "t")].add(v(lo, "h"))
        p[v(lo, "t")] = w[v(lo, "h")] = F(1, q)
        for i in range(lo + 1, hi - 1, 2):
            p[v(i, "r")] = w[v(i+1, "h")] = F(1, q)
    geometry(a, q, prime=k <= 6)
    value = saddle(a, q, p, w)
    assert 1 / value == F(n, q + 1) + F(k + j % 2, q)
    assert kernel(a, {i for i, (_, t) in enumerate(names) if t in "uh"})
    assert all(acyclic(a, [i for i, (s, _) in enumerate(names) if s // k == z])
               for z in (0, 1))
    cut = [row.copy() for row in a]
    cut[v(n-1, "b")].remove(v(0, "b"))
    for i in range(n-3, n):
        cut[v(i, "b")].remove(v(i, "u"))
    assert acyclic(cut, range(len(cut)))
    used = set()
    for step, tag in [(1, 0), (3, 0), (3, 1), (3, 2)]:
        path = []
        for i in range(tag, n, step):
            path.append(v(i, "b"))
            if step == 3:
                path.extend([v(i, "u"), v(i, "r"), v(i+1, "h")])
        for x, y in zip(path, path[1:] + path[:1]):
            assert y in a[x] and (x, y) not in used
            used.add((x, y))
    return a, names, value


def compare_balls(q, r):
    k = 6 * (max(4*r + 1, q) // 6 + 1)
    n = 2*k

    def signatures(j):
        a, names, value = marked(q, k, j)
        u = undirected(a)
        hist = Counter()
        for x, (site, tag) in enumerate(names):
            def offset(y):
                i, t = names[y]
                return (i - site + k) % n - k, t
            ball = distances(u, x, r)
            verts = tuple(sorted(map(offset, ball)))
            edges = tuple(sorted((offset(i), offset(t)) for i in ball for t in a[i] if t in ball))
            hist[tag, verts, edges] += 1
        return hist, F(1, value * len(a))

    left, right = signatures(k), signatures(k-1)
    assert left[0] == right[0] and right[1] - left[1] == F(1, q * (4*n+2))


def lex(a, fibers):
    starts = [0]
    for h in fibers:
        starts.append(starts[-1] + len(h))
    out = graph(starts[-1])
    for i, h in enumerate(fibers):
        cross = {y for j in a[i] for y in range(starts[j], starts[j+1])}
        for x, row in enumerate(h):
            out[starts[i]+x] = cross | {starts[i]+y for y in row}
    return out


def feedback(a):
    return sum(i > j for i, row in enumerate(a) for j in row)


def compact(q):
    for d in (1, 2, 3):
        n = q*d + 1
        a = interval(n, d)
        geometry(a, q)
        p = [F(1, n)] * n
        assert saddle(a, q, p, p) == 1
        assert feedback(a) == d*(d+1)//2
        assert acyclic(a, range(d)) and acyclic(a, range(d, n))
        if n <= 13:
            sizes = Counter()
            for mask in range(1, 1 << n):
                chosen = {i for i in range(n) if mask >> i & 1}
                if kernel(a, chosen):
                    sizes[1] += 1
                if kernel(a, chosen, 2):
                    sizes[2] += 1
            assert sizes[1] == (d + 1 if n % (d+1) == 0 else 0)
            assert sizes[2]
        # A sparse rotation quotient with d+1 dividing the period.
        m = (q+2)*(d+1)
        sparse = interval(m, d)
        assert kernel(sparse, set(range(0, m, d+1)))
        assert saddle(sparse, q, [F(1, n)] * m, [F(1, n)] * m) == F(n, m)
        # First-return tails checked against reversed hitting probabilities.
        rev = reverse(a)
        alive = [int(i == 0) for i in range(n)]
        seen = [int(i == 0) for i in range(n)]
        surv_sum, hit_sum = 0, 1
        for t in range(1, q+5):
            surv_sum += sum(alive)
            alive = [sum(F(alive[j], d) for j in row) for row in rev]
            if t <= q:
                assert alive[0] == 0
            alive[0] = 0
            assert surv_sum == hit_sum
            seen = [1] + [sum(F(seen[j], d) for j in row) for row in rev[1:]]
            hit_sum = sum(seen)
        tower = lex(a, [a]*n)
        # Verify two transitive translations, then test one root.
        for shift in ([((i+n) % (n*n)) for i in range(n*n)],
                      [i//n*n + (i+1) % n for i in range(n*n)]):
            assert all({shift[j] for j in row} == tower[shift[i]]
                       for i, row in enumerate(tower))
        d0 = distances(tower, 0)
        assert len(d0) == n*n and all(d0[i] >= q for i, row in enumerate(tower) if 0 in row)
        p = [F(1, n*n)] * (n*n)
        assert saddle(tower, q, p, p) == 1
        assert feedback(tower) == (n*n+n)*feedback(a)
        # Product target using gaps d+1, with the remainder on the last gap.
        base_target = {i*(d+1) for i in range(n // (d+1))}
        target = {i*n+j for i in base_target for j in base_target}
        assert kernel(tower, target, 2)
        assert kernel(tower, target) == (n % (d+1) == 0)
    # Unequal tight fibers and diagonal compression.
    children = [interval(q+1) if i % 2 else graph(1) for i in range(q+1)]
    sub = lex(interval(q+1), children)
    p = [F(1, (q+1)*len(h)) for h in children for _ in h]
    assert saddle(sub, q, p, p) == 1


def substitution_checks(q):
    m = q+1
    # The base and all fibers are free. The middle layer exits the first.
    path = [{1}, {2}, set()]
    a = lex(path, [graph(2), graph(1), graph(1)])
    assert kernel(a, {0, 3}, 2) and not kernel(graph(2), {0}, 2)
    # Complete cyclic joins with common edgeless fibers of size two.
    base = interval(m)
    sub = lex(base, [graph(2)]*m)
    geometry(sub, q)
    p = [F(1, 2*q+1)]*(2*m)
    assert saddle(sub, q, p, p) == F(q + F(1, 2), m)
    assert feedback(sub) == 4
    for a, b in product(range(2), repeat=2):
        cycle = [2*i + (a if i % 2 == 0 else b) for i in range(m)]
        assert not acyclic(sub, cycle)
    # An internal cycle forces both colors in a two-color palette.
    h = lex(base, [interval(m)] + [graph(1)]*q)
    for first, rest in product(range(1, m), product(range(2), repeat=q)):
        bits = (0,)*first + (1,)*(m-first) + rest
        actual = all(acyclic(h, [i for i, b in enumerate(bits) if b == c])
                     for c in (0, 1))
        assert actual == (len(set(bits[m:])) == 2)
    # Finite circle grid with the right endpoint strictly excluded.
    a = interval(3*q, 2)
    assert kernel(a, set(range(0, 3*q, 3)))
    mass = [F(int(i % 3 == 0), q) for i in range(3*q)]
    assert apply(a, q, mass) == [1 - (q-1)*x for x in mass]


def packet_checks(q):
    n, radius = 8*q + 1, 2*q
    a = interval(n)
    b, u = reverse(a), undirected(a)
    packets = []
    for x in range(n):
        ball = distances(u, x, radius)
        # The rectangular row game is a directed path with a final target.
        c = [F(0)]
        for _ in ball:
            c.append((1-c[-1])/q)
        p, w = [0]*n, [0]*n
        for j in range(len(c)):
            pos = (x-radius+j) % n
            p[pos], w[pos] = c[-1-j], c[j]
        assert all(p[i] == 0 for i in range(n) if i not in ball)
        scores = apply(a, q, w)
        assert all(scores[i] == 1 for i in ball)
        assert sum(p) == sum(w) and max(apply(b, q, p)) <= 1
        p = [F(v, sum(c)) for v in p]
        assert sum(p) == 1
        assert max(apply(b, q, p)) <= F(2*q, radius+1)
        packets.append(p)
    # Translate a window and compose laws. Compare shared exponential choices.
    for width in (1, q, 2*q+1):
        laws = [[F(int((i-x) % n < width), width) for i in range(n)] for x in (0, 1)]
        smooth = [[sum(law[j]*packets[j][i] for j in range(n) if law[j])
                   for i in range(n)] for law in laws]
        for p in smooth:
            assert sum(p) == 1 and max(apply(b, q, p)) <= 1
        x, y = laws
        tv = sum(abs(c-d) for c, d in zip(x, y))/2
        assert tv == F(1, width)
        assert sum(abs(c-d) for c, d in zip(*smooth))/2 <= tv
        agree = sum(1/sum(max(x[j]/x[i], y[j]/y[i]) for j in range(n))
                    for i in range(n) if x[i] and y[i])
        assert 1 - agree <= 2*tv
    # A cut of the directed ring into paths, with exact cover and packing.
    block = q+2
    arcs = interval(block*3)
    removed = {block-1, 2*block-1, 3*block-1}
    inside = [row if i not in removed else set() for i, row in enumerate(arcs)]
    # The sink has mass one. Other tight constraints give opposite recurrences.
    c = [F(0)]
    for _ in range(block-2):
        c.append((1-c[-1])/q)
    w = c + [1]
    p = list(reversed(c)) + [1]
    val = saddle(inside, q, p*3, w*3)
    assert 0 <= F(1, val) - F(len(arcs), q+1) <= len(removed)
    trimmed = [0 if i in removed else v for i, v in enumerate(p*3)]
    assert max(apply(reverse(arcs), q, trimmed)) <= 1


def local_lower_bound(q):
    g, n = q+1, 3*q+1
    h = lex(interval(g), [interval(2*q+1, 2)] + [graph(1)]*q)
    p = [F(1, g*(2*q+1))]*(2*q+1) + [F(1, g)]*q
    geometry(h, q)
    assert saddle(h, q, p, p) == 1
    cycle = interval(n)
    assert saddle(cycle, q, [F(1, g)]*n, [F(1, g)]*n) < F(1, 2)
    for r in range((q-1)//2):
        root = 2*q+2+r
        ball = distances(undirected(h), root, r)
        assert sorted(ball) == list(range(root-r, root+r+1))
        assert all(h[i] == {i+1} and reverse(h)[i] == {i-1} for i in ball)
    # A local transfer sends one unit either to self or forward.
    # Check the exact overload event and its rational local lemma bounds.
    bias = F(1, 2**35)
    bad = 0
    for bits in product(range(2), repeat=3):
        x, y, z = bits
        load = (1-z+y) + q*(1-y+x)
        assert (load > 2*q) == (bits == (1, 0, 0))
        if load > 2*q:
            bad += bias**sum(bits) * (1-bias)**(3-sum(bits))
    assert bad == bias*(1-bias)**2
    assert bad * 5**8 <= F(1, 2**15) and bad <= F(1, 5)*F(4, 5)**4


def decorated(q, n):
    m = q+1
    block = m*(m-2)
    base = n + n*block
    a = interval(n) + graph(2*n*block)
    colors = [i % 2 for i in range(n)] + [0]*(2*n*block)
    if n % 2:
        colors[:n] = [2]*n
        colors[0] = 0
    cuts = set()
    disjoint = set()

    def cycle(path):
        for x, y in zip(path, path[1:]+path[:1]):
            assert y in a[x] and (x, y) not in disjoint
            disjoint.add((x, y))

    back_paths = [[] for _ in range(m)]
    for i in range(n):
        j = (i+1) % n
        start = n + i*block
        layers = [list(range(s, s+m)) for s in range(start, start+block, m)]
        for layer in layers:
            for x, y in zip(layer, layer[1:]+layer[:1]):
                a[x].update((y, x+n*block))
            colors[layer[0]] = 1
            cuts.add((layer[-1], layer[0]))
            cycle(layer)
        for src, dst in zip([[j]] + layers, layers + [[i]]):
            for x in src:
                a[x].update(dst)
        if i:
            cuts.add((i, j))
        else:
            cuts.update((j, z) for z in layers[0])
        cycle([i, j] + [layer[0] for layer in layers])
        for t in range(1, m):
            back_paths[t][:0] = [j] + [layer[t] for layer in layers]
    for path in back_paths[1:]:
        cycle(path)
    geometry(a, q, strong=False)
    assert all(acyclic(a, [x for x, c in enumerate(colors) if c == z]) for z in set(colors))
    assert len(cuts) == (n+1)*(m-1)
    for flip in (False, True):
        dag = [row.copy() for row in a]
        for x, y in cuts:
            dag[x].remove(y)
            if flip:
                dag[y].add(x)
        assert acyclic(dag, range(len(a)))
    leaves = set(range(base, len(a)))
    assert kernel(a, leaves, 2)
    assert sum(kernel(a, leaves | {i for i in range(n) if mask >> i & 1})
               for mask in range(1 << n)) == (0 if n % 2 else 2)
    p = [F(1, m)]*n + [0]*(n*block) + [1]*(n*block)
    assert saddle(a, q, p, p) == F(1, n*(block + F(1, m)))


def schreier(q):
    side = 2*q + 5
    n = side**2
    torus = [{((i+1) % side)*side+j, i*side+(j+1) % side}
             for i in range(side) for j in range(side)]
    geometry(torus, q)
    p = [F(1, 1+2*q)]*n
    assert saddle(torus, q, p, p) == F(1+2*q, n)
    length = q+1
    box = {i*side+j for i in range(length) for j in range(length)}
    border = {i for i in box if torus[i] - box}
    assert len(border) == 2*length-1
    inner = [row & box if i in box else set() for i, row in enumerate(torus)]
    feasible(inner, q, [p[i] if i in box else 0 for i in range(n)],
             [p[i] if i in box-border else 1 for i in range(n)])
    for step in (1, side):
        shifted = {(x+step) % n for x in box}
        assert F(len(shifted ^ box), 2*len(box)) == F(1, length)
    # Complete the partial right translations of a free ball to permutations.
    words = [()]
    for depth in range(3):
        words += [w+(t,) for w in words if len(w) == depth
                  for t in (1, -1, 2, -2) if not w or w[-1] != -t]
    ids = {w: i for i, w in enumerate(words)}
    maps = []
    for t in (1, 2):
        partial = {}
        for i, w in enumerate(words):
            z = w[:-1] if w and w[-1] == -t else w+(t,)
            if z in ids:
                partial[i] = ids[z]
        domain = set(range(len(words)))
        partial.update(zip(sorted(domain - partial.keys()), sorted(domain - set(partial.values()))))
        assert set(partial.values()) == domain
        maps.append(partial)
    # Separate generator labels by a cyclic coordinate and force positive height.
    m, size = q+1, len(words)

    def site(h, c, v):
        return ((h % m)*2 + c % 2)*size + v

    a = [{site(h+1, c+t, perm[v]) for t, perm in enumerate(maps)}
         for h in range(m) for c in range(2) for v in range(size)]
    geometry(a, q, strong=False)
    assert all(len(row) == 2 for row in a+reverse(a))
    p = [F(1, 1+2*q)]*len(a)
    assert saddle(a, q, p, p) == F(1+2*q, len(a))
    u = undirected(a)
    ball = distances(u, 0, 3)
    assert Counter(ball.values()) == {0: 1, 1: 4, 2: 12, 3: 36}
    for r in range(3):
        tile = {v for v, d in ball.items() if d <= r}
        assert sum(len(u[i]-tile) for i in tile) == 2*len(tile)+2


def period_checks(q):
    # Finite shift words test the parity obstructions and the trigger in each cycle.
    m = q + 1
    for n in (m, m+1):
        for bits in product(range(2), repeat=n):
            alternates = all(bits[i-1] != bits[i] for i in range(n))
            assert kernel(interval(n), {i for i, c in enumerate(bits) if c}) == alternates
        for marks in product(range(2), repeat=n):
            positions = [i for i, b in enumerate(marks) if b]
            if positions and n % 2 == 0 and len({i % 2 for i in positions}) == 1:
                moves = [next(j for j in range(n) if marks[(i+j) % n]) % 2
                         for i in range(n)]
                assert all(moves[i-1] != moves[i] for i in range(n))
        decorated(q, n)
    # Forced zeros, a feasible cascade and a contradictory cycle.
    a = graph(2*q-1)
    for i in range(q-1):
        a[2*i].add(2*i+1)
    cells = [{0}] + [{2*i-1, 2*i} for i in range(1, q)]
    assert split_rows(a, q, cells) == [F(1, q) if i % 2 == 0 else 0 for i in range(2*q-1)]
    a[-1].add(0)
    # For this negative control only the support restrictions are tested.
    assert split_rows(a, q, cells) is None
    # Equality on a radius-one identifiable set.
    a = graph(2*m)
    for i in range(m):
        j = (i+1) % m
        a[i].update((j, j+m))
        a[i+m].update((i, j))
    a[m].add(m+1)
    geometry(a, q, prime=True)
    p = [F(int(len(row) == 3), m) for row in reverse(a)]
    assert saddle(a, q, p, p) == 1 and sum(p) == 1
    # Window in the undirected-girth test, with equality in the outside cap.
    ring = interval(2*q) + [set()]
    ring[0].add(2*q)
    ring[q].add(2*q)
    geometry(ring, q, strong=False)
    u = undirected(ring)
    for i in range(len(u)):
        for j in list(u[i]):
            u[i].remove(j)
            assert distances(u, i).get(j, q+1) >= q+1
            u[i].add(j)
    loads = apply(reverse(ring), q, [F(1, 2*q)]*(2*q) + [0])
    assert max(loads) == loads[-1] == 1


def layer_check():
    # Piecewise-linear maximization in the directed cross density.
    def residual(x):
        return max(0, 1 - x/2)

    def weight(x):
        return 1 / (1 - x/2) if x < 1 else 2

    for i, j in product(range(37), repeat=2):
        x, y = F(i, 12), F(j, 12)
        points = [F(0), F(1)]
        if y:
            points.append(residual(x)/y)
        if x:
            points.append(1 - residual(y)/x)
        for a in points:
            if 0 <= a <= 1:
                lhs = weight(x)*min(residual(x), a*y) + weight(y)*min(residual(y), (1-a)*x)
                assert lhs <= min(x, 1) + min(y, 1)
                if 0 < x <= 1 and 0 < y <= 1 and lhs == x+y:
                    assert x == y == 1 and a == F(1, 2)


def main():
    layer_check()
    for q in (2, 3, 5, 7):
        compact(q)
        substitution_checks(q)
        packet_checks(q)
        local_lower_bound(q)
        period_checks(q)
        schreier(q)
        assert open_rank(interval(q+1), q, 1) == q+1
        for a in (fan(q), partition_family(q), interval(7*q)):
            transport(a, q)
        for r in (1, 2, 5):
            compare_balls(q, r)
        for n in (q+1, 3*(q+1)):
            a = interval(n)
            p = [F(1, q+1)]*n
            assert saddle(a, q, p, p) == F(q+1, n)
            for r in range(1, (q+1)//2):
                ball = distances(undirected(a), 0, r)
                assert sorted((i+n//2) % n - n//2 for i in ball) == list(range(-r, r+1))
        print(f"q={q}  exact finite checks passed")
    print("12 paired ball histograms | 8 decorated quotients | 12 interval towers | 4 Schreier models")


if __name__ == "__main__":
    main()
