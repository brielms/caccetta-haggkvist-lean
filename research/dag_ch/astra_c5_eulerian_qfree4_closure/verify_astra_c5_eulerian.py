#!/usr/bin/env python3
"""Deterministic integer, rational and prime-field checks accompanying report.md."""
from collections import Counter, deque
from fractions import Fraction
from itertools import combinations, product
from random import Random


def require(ok, *context):
    if not ok:
        raise AssertionError(context)


def graph(n, arcs):
    g = [set() for _ in range(n)]
    for i, j in arcs:
        require(0 <= i < n and 0 <= j < n and i != j and i not in g[j], i, j)
        g[i].add(j)
    return g


def edges(g):
    return [(i, j) for i, row in enumerate(g) for j in sorted(row)]


def reverse(g):
    return graph(len(g), ((j, i) for i, j in edges(g)))


def h2(g):
    return [row.union(*(g[v] for v in row)) for row in g]


def size(g):
    return sum(map(len, g))


def balanced(g):
    return list(map(len, g)) == list(map(len, reverse(g)))


def ball_bits(g):
    rows = key(g)
    ball = list(rows)
    for i, row in enumerate(g):
        for j in row:
            ball[i] |= rows[j]
    return ball


def free4(g):
    if len(g) > 60:
        b = ball_bits(g)
        r = ball_bits(reverse(g))
        return not any(x & y for x, y in zip(b, r))
    b = h2(g)
    return all(i not in b[j] for i, row in enumerate(b) for j in row)


def interval(n, d):
    return graph(n, ((i, (i + j) % n) for i in range(n) for j in range(1, d + 1)))


def substitute(g, blocks):
    n, ids, a = 0, [], []
    for block in blocks:
        ids.append(range(n, n + len(block)))
        a.extend((n + i, n + j) for i, j in edges(block))
        n += len(block)
    for i, j in edges(g):
        a.extend(product(ids[i], ids[j]))
    return graph(n, a)


def twins(g, r):
    return substitute(g, [graph(r, [])] * len(g))


def key(g):
    return tuple(sum(1 << j for j in row) for row in g)


def hall(g, half, root=None):
    """Exact min-cut, in doubled units. With a root, require both its copies."""
    back = reverse(g)
    a = edges(g)
    cap = 8 * len(a) + 1
    adj, cells, left = [[], []], {}, []

    def add(i, j, c):
        adj[i].append([j, c, len(adj[j])])
        adj[j].append([i, 0, len(adj[i]) - 1])

    for side in (0, 1):
        for i, j in a:
            u = len(adj)
            left.append((side, i, j))
            adj.append([])
            add(0, u, cap if (i, j) == root else 2)
            choices = ([(i, j)] + ([(i, w) for w in sorted(g[j])] if side == 0
                                    else [(w, j) for w in sorted(back[i])]))
            for x, y in choices:
                split = half and y not in g[x]
                cell = (x, y, side if split else -1)
                if cell not in cells:
                    cells[cell] = len(adj)
                    adj.append([])
                    add(cells[cell], 1, 1 if split else 2)
                add(u, cells[cell], cap)
    total = 0
    while True:
        level = [-1] * len(adj)
        level[0] = 0
        q = deque([0])
        while q:
            u = q.popleft()
            for v, c, _ in adj[u]:
                if c and level[v] < 0:
                    level[v] = level[u] + 1
                    q.append(v)
        if level[1] < 0:
            break
        idx = [0] * len(adj)

        def send(u, flow):
            if u == 1:
                return flow
            while idx[u] < len(adj[u]):
                e = adj[u][idx[u]]
                v, c, k = e
                if c and level[v] == level[u] + 1:
                    amt = send(v, min(flow, c))
                    if amt:
                        e[1] -= amt
                        adj[v][k][1] += amt
                        return amt
                idx[u] += 1
            return 0

        while (amt := send(0, cap)):
            total += amt
    selected = [left[k] for k, (v, _, _) in enumerate(adj[0]) if level[v] >= 0]
    reach = set()
    for side, i, j in selected:
        reach.add((i, j, -1))
        for w in (g[j] if side == 0 else back[i]):
            x, y = (i, w) if side == 0 else (w, j)
            reach.add((x, y, side if half and y not in g[x] else -1))
    deficit = 2 * len(selected) - sum(2 if z < 0 else 1 for _, _, z in reach)
    require(deficit == 4 * len(a) - total, deficit, total, len(a))
    if root is not None:
        require(sum((i, j) == root for _, i, j in selected) == 2)
    return deficit, len(selected)


def max_eulerian(g, rng):
    """Remove a minimum-size subgraph with prescribed divergence by unit augmentations."""
    n = len(g)
    arcs = edges(g)
    rng.shuffle(arcs)
    rem = set()
    b = [len(a) - len(c) for a, c in zip(g, reverse(g))]
    while max(b) > 0:
        dist = [0 if t > 0 else n + 1 for t in b]
        pred = [None] * n
        for _ in range(n):
            changed = False
            for e in arcs:
                i, j = e
                u, v, c = (j, i, -1) if e in rem else (i, j, 1)
                if dist[u] <= n and dist[u] + c < dist[v]:
                    pred[v] = (u, e)
                    dist[v] = dist[u] + c
                    changed = True
            if not changed:
                break
        v = min((i for i in range(n) if b[i] < 0), key=dist.__getitem__)
        require(dist[v] <= n)
        b[v] += 1
        while pred[v] is not None:
            u, e = pred[v]
            rem.symmetric_difference_update([e])
            v = u
        b[v] -= 1
    return graph(n, (e for e in arcs if e not in rem))


def switched(g, rng, count, q4):
    g = [row.copy() for row in g]
    for _ in range(count):
        i, j = rng.sample(range(len(g)), 2)
        if not g[i] or not g[j]:
            continue
        x, y = rng.choice(sorted(g[i])), rng.choice(sorted(g[j]))
        if (len({i, j, x, y}) < 4 or y in g[i] or i in g[y] or
                x in g[j] or j in g[x]):
            continue
        g[i].remove(x)
        g[j].remove(y)
        g[i].add(y)
        g[j].add(x)
        if q4 and not free4(g):
            g[i].remove(y)
            g[j].remove(x)
            g[i].add(x)
            g[j].add(y)
    return g


def triangle_counts(g):
    return [sum(len(g[j] & row) for j in row) for row in g]


def layers(k, rng, q4):
    # Internal cycle and regular cross blocks. Each layer is switched separately.
    h = 5 if q4 else 3
    a = []
    for s in range(h):
        perm = rng.sample(range(k), k)
        for i in range(k):
            a.append((s*k+i, s*k+(i+1) % k))
            for j in range(k-2):
                a.append((s*k+i, ((s+1) % h)*k+perm[(i+j) % k]))
    return graph(h*k, a)


def samples(rng):
    for n in range(9, 22):
        for rep in range(32):
            bias = (1, 3, 7, 11)[rep % 4]
            a = [(j, i) if rng.randrange(24) < bias else (i, j)
                 for i, j in combinations(range(n), 2) if rng.randrange(12) >= rep % 3]
            g = max_eulerian(graph(n, a), rng)
            if size(g) and max(triangle_counts(g)):
                yield 'skew', g
    for q4 in (False, True):
        for d in range(3, 8):
            for rep in range(24):
                n = (5 if q4 else 2) * d + 2 + rep % 5
                g = (layers(d+2, rng, q4) if q4 or rep % 2 else
                     switched(interval(n, d), rng, 8 * n, q4))
                if len(set(triangle_counts(g))) > 1:
                    yield 'regular4' if q4 else 'regular2', g
    for rep in range(128):
        h = 5 if rep % 2 else 3
        b = [graph(rng.randrange(3, 7), []) for _ in range(h)]
        for i, block in enumerate(b):
            b[i] = graph(len(block), combinations(range(len(block)), 2))
        g = max_eulerian(substitute(interval(h, 1), b), rng)
        yield 'blocks', g
    for rep in range(128):
        g = interval(13 + rep % 14, 1)
        for _ in range(80):
            c = rng.sample(range(len(g)), 5 + rng.randrange(3))
            add = list(zip(c, c[1:] + c[:1]))
            if any(j in g[i] or i in g[j] for i, j in add):
                continue
            for i, j in add:
                g[i].add(j)
            if not free4(g):
                for i, j in add:
                    g[i].remove(j)
        yield 'grafts', g


def walk(rng):
    # Optimize anchored deficit. Secondary score prefers large tight cuts.
    for q4 in (False, True):
        for rep in range(6):
            d = 3 + rep % 3
            g = layers(d+2, rng, q4)
            best = (-10**6, 0)
            for step in range(100):
                cand = [row.copy() for row in g]
                k = d + 2
                s = rng.randrange(5 if q4 else 3)
                for _ in range(2):
                    i, j = rng.sample(range(s*k, (s+1)*k), 2)
                    x = [v for v in sorted(cand[i]-cand[j]) if v//k != s]
                    y = [v for v in sorted(cand[j]-cand[i]) if v//k != s]
                    if x and y:
                        u, v = rng.choice(x), rng.choice(y)
                        cand[i] ^= {u, v}
                        cand[j] ^= {u, v}
                require(not q4 or free4(cand))
                a = edges(cand)
                r = reverse(cand)
                root = min(rng.sample(a, min(len(a), 12)),
                           key=lambda e: len(cand[e[1]] - cand[e[0]]) + len(r[e[0]] - r[e[1]]))
                score = hall(cand, True, root)
                require(score[0] <= 0, 'anchored violation', key(cand), root, score)
                yield 'walk', cand
                if score >= best or rng.randrange(13) == 0:
                    g, best = cand, score


def search():
    rng = Random(572041)
    seen, counts = set(), Counter()
    for stream in (samples(rng), walk(rng)):
        for name, g in stream:
            k = key(g)
            if k in seen:
                continue
            seen.add(k)
            require(balanced(g))
            for half in (True, False):
                require(hall(g, half)[0] == 0, 'Hall violation', half, k)
            counts[name] += 1
            counts['arcs'] += size(g)
            counts['q4'] += free4(g)
            counts['tt'] += bool(max(triangle_counts(g)))
            counts['regular_nvt'] += (len(set(map(len, g))) == 1 and len(set(triangle_counts(g))) > 1)
            counts['irregular'] += len(set(map(len, g))) > 1
    print('Hall search:', len(seen), dict(counts), 'anchored trials', 1200, 'violations', 0)


def exhaustive_six():
    count = m = strong_test = 0
    pairs = list(combinations(range(5), 2))
    for trits in product((-1, 0, 1), repeat=10):
        delta, a = [0]*5, []
        for (i, j), t in zip(pairs, trits):
            delta[i] += t
            delta[j] -= t
            if t:
                a.append((i, j) if t == 1 else (j, i))
        if max(map(abs, delta)) > 1:
            continue
        for i, value in enumerate(delta):
            if value:
                a.append((5, i) if value > 0 else (i, 5))
        g = graph(6, a)
        require(balanced(g))
        for half in (True, False):
            require(hall(g, half)[0] == 0, 'six-vertex violation', half, key(g))
        count += 1
        m += len(a)
        strong_test += free4(g)
    print('Six labels: 59049 partial orientations, Eulerian completions', count,
          'arcs', m, 'QFree(4)', strong_test, 'violations', 0)


def chain(length):
    n = 2 * length
    v = list(range(2, n + 3))
    p, y = 0, 1
    a = [(p, y), (p, v[0]), (p, v[1]), (y, v[0])]
    for jump in (1, 2):
        a.extend(zip(v, v[jump:]))
    for i, z in enumerate([v[-1], v[-1], v[-2]]):
        w = n + 3 + i * 3
        a.extend([(z, w), (w, w+1), (w+1, w+2), (w+2, p)])
    return graph(n + 12, a)


def min_cost(g, half):
    """Unit augmentations with integer costs. Reverse arcs undo earlier choices."""
    adj, cells = [[], []], {}
    unit = 2 if half else 1

    def link(i, j, c, cost):
        adj[i].append([j, c, cost, len(adj[j])])
        adj[j].append([i, 0, -cost, len(adj[i]) - 1])

    r = reverse(g)
    for side in (0, 1):
        for i, j in edges(g):
            u = len(adj)
            adj.append([])
            link(0, u, unit, 0)
            opts = [(i, j)] + ([(i, w) for w in sorted(g[j])] if not side else
                               [(w, j) for w in sorted(r[i])])
            for x, y in opts:
                split = half and y not in g[x]
                name = (x, y, side if split else -1)
                if name not in cells:
                    cells[name] = len(adj)
                    adj.append([])
                    link(cells[name], 1, 1 if split else unit, 0)
                link(u, cells[name], unit, int(y != j))
    total = 0
    for _ in range(2 * unit * size(g)):
        dist = [len(adj)] * len(adj)
        dist[0] = 0
        prev = [None] * len(adj)
        q, queued = deque([0]), {0}
        while q:
            u = q.popleft()
            queued.remove(u)
            for k, (v, c, cost, _) in enumerate(adj[u]):
                if c and dist[u] + cost < dist[v]:
                    dist[v] = dist[u] + cost
                    prev[v] = (u, k)
                    if v not in queued:
                        queued.add(v)
                        q.append(v)
        require(prev[1] is not None)
        v = 1
        while v:
            u, k = prev[v]
            adj[u][k][1] -= 1
            adj[v][adj[u][k][3]][1] += 1
            v = u
        total += dist[1]
    return Fraction(total, unit)


def rank(cols, prime):
    piv = {}
    for col in cols:
        while col:
            i = min(col)
            if i not in piv:
                inv = pow(col[i], -1, prime)
                piv[i] = {j: x * inv % prime for j, x in col.items()}
                break
            a = col[i]
            for j, x in piv[i].items():
                y = (col.get(j, 0) - x*a) % prime
                if y:
                    col[j] = y
                else:
                    col.pop(j, None)
    return len(piv)


def ladder(g, depth, tied, prime, seed):
    """Rank of the full coefficient system mod t^(depth+1), using P,Q directly."""
    a, b, rev = edges(g), edges(h2(g)), reverse(g)
    rng = Random(seed)
    x = {e: rng.randrange(1, prime) for e in a}
    y = x if tied else {e: rng.randrange(1, prime) for e in a}
    ix = {e: k for k, e in enumerate(b)}
    m = len(b)

    def columns():
        # Descending degree keeps most sparse eliminations in a single block.
        for d in reversed(range(depth + 1)):
            offset = (depth - d)*m
            for i, j in a:
                c = {offset + ix[i, j]: 1}
                if d < depth:
                    for w in g[j]:
                        c[offset - m + ix[i, w]] = y[j, w]
                yield c
            for i, j in a:
                c = {offset + ix[i, j]: 1}
                for w in rev[i]:
                    c[offset + ix[w, j]] = x[w, i]
                yield c
    return 2 * len(a) * (depth + 1) - rank(columns(), prime)


def chain_checks():
    cases = costs = ranks = attempts = 0
    for length, r in ([(l, 1) for l in range(2, 13)] + [(2, 2), (3, 2), (2, 3)]):
        g = twins(chain(length), r)
        cases += 1
        require(balanced(g) and free4(g) and max(triangle_counts(g)) > 0)
        require(len(g) == (2*length + 12)*r and size(g) == (4*length+15)*r*r)
        require(size(h2(g)) == 2 * size(g) + 8*r*r)
        require(min_cost(g, False) == (length+1)*r*r)
        require(min_cost(g, True) == (2*length+5)*r*r)
        costs += 2
        if length <= 6 or length == 12:
            for prime in (1009, 1000003):
                for tied in (False, True):
                    for d in range(length+3):
                        want = min(d+1, length+1)*r*r
                        for attempt in range(8):
                            attempts += 1
                            got = ladder(g, d, tied, prime, 734 + attempt)
                            require(got >= want, length, r, prime, tied, d, got)
                            if got == want:
                                break
                        require(got == want)
                        ranks += 1
    print('Chains:', cases, 'min-cost flows', costs, 'truncated ranks', ranks, 'evaluations', attempts)


def price_example(a, b, regular):
    # Six inner classes alternating sizes a,b. In the regular version b=5(b-a).
    blocks = [graph(a, []), interval(b, b-a if regular else 0)] * 3
    g = substitute(interval(6, 1), blocks)
    lab = ([0]*a + [1]*b)*3
    lo = Fraction(a, 2*b)
    h = Fraction(1, 2)
    price = {(i, j): (h if lab[i] == lab[j] else lo if lab[i] else 1-lo)
             for i, j in edges(g)}
    tests = 0
    for side, f in enumerate([g, reverse(g)]):
        for i, row in enumerate(f):
            for k in range(1, len(row)+1):
                for s in combinations(sorted(row), k):
                    hull = set(s).union(*(f[j] for j in s))
                    total = sum((1-price.get((j, i), h) if side else
                                 price.get((i, j), h)) for j in hull)
                    require(total >= k, a, b, i, s, total)
                    tests += 1
    return g, tests


def frame_checks():
    count = tests = 0
    for a, b, reg in [(1, 3, False), (1, 7, False), (2, 5, False), (4, 5, True),
                      (8, 10, True)]:
        g, t = price_example(a, b, reg)
        tests += t
        frame = substitute(interval(5, 1), [g]*5)
        require(balanced(frame) and free4(frame))
        require((len(set(map(len, frame))) == 1) == reg)
        require(sum(map(int.bit_count, ball_bits(frame))) - 2*size(frame)
                == 5*(size(h2(g))-2*size(g)))
        require(len(h2(g)[0]) == a+b < 2*len(g[0]))
        require(len(h2(reverse(g))[0]) == a+b)
        count += 1
    for length in (2, 4, 9):
        g = chain(length)
        for step in (1, 2, 5):
            h = 4*step+1
            frame = substitute(interval(h, step), [g]*h)
            require(balanced(frame) and free4(frame))
            require(sum(map(int.bit_count, ball_bits(frame))) - 2*size(frame) == 8*h)
            require(len(h2(g)[0]) == 5 < 2*len(g[0]))
            count += 1
    print('Frames:', count, 'exact local subset inequalities', tests)


def holes(g):
    h = ball_bits(g)
    return [(i, j) for i, j in combinations(range(len(g)), 2)
            if not ((h[i] >> j | h[j] >> i) & 1)]


def surplus(g):
    return 4*size(g) - len(g)*(len(g)-1)


def dense_fill(g, masses, k):
    return substitute(g, [interval(4*k*a, k*a-1) if a else [] for a in masses])


def path(g, i, j):
    q = deque([i])
    parent = {i: None}
    while q:
        v = q.popleft()
        if v == j:
            ans = []
            while v != i:
                ans.append((parent[v], v))
                v = parent[v]
            return ans[::-1]
        for w in sorted(g[v]):
            if w not in parent:
                parent[w] = v
                q.append(w)
    raise AssertionError('input not strong')


def bridge(g, k):
    missing = holes(g)
    routes = Counter(e for i, j in missing for e in path(g, i, j))
    require(k % 4 == 1 and k//4 > max(routes.values(), default=0))
    m, c = k*len(g), len(missing)
    b = m + c + ((1-m-c) % 4)
    h = substitute(g, [interval(k, k//4)]*len(g)) + [set() for _ in range(b-m)]
    for (i, j), a in routes.items():
        for r in range(k):
            for t in range(a):
                h[i*k+r].remove(j*k+(r+t) % k)
    for z, (i, j) in enumerate(missing, m):
        for r in range(k):
            h[i*k+r].add(z)
            h[z].add(j*k+r)
    require(balanced(h) and free4(h) and b % 4 == 1)
    require(all(j >= m for i, j in holes(h)))
    require(surplus(h) == k*k*surplus(g) + 4*k*(2*c-sum(routes.values()))
            - (b-m)*(b+m-1))
    return h


def frame(g, marks):
    b = len(g)
    require(b % 4 == 1 and 1 <= marks < b)
    f = substitute(interval(5, 1), [g] + [interval(b, b//4)]*4)
    for i in range(5):
        for j in range(marks):
            f[i*b+j].remove(((i+1) % 5)*b+j)
    require(balanced(f) and free4(f) and surplus(f) == surplus(g)-20*marks)
    require(holes(f) == holes(g))
    return f


def prime_graph(g):
    # The smallest module containing a pair must include all its distinguishers.
    n = len(g)
    rows = key(g)
    cols = key(reverse(g))
    full = (1 << n)-1
    for i, j in combinations(range(n), 2):
        mask = pending = (1 << i) | (1 << j)
        while pending and mask != full:
            bit = pending & -pending
            pending ^= bit
            v = bit.bit_length()-1
            add = ((rows[i] ^ rows[v]) | (cols[i] ^ cols[v])) & ~mask
            mask |= add
            pending |= add
        if mask != full:
            return False
    return True


def reduction_checks():
    fills = towers = prime_tests = 0
    for n in (5, 6, 8, 9):
        g = interval(n, (n-1)//4)
        for a in ([1]*n, [1, 2]*(n//2) if n % 2 == 0 else [2]*n):
            for k in (1, 2, 3):
                h = dense_fill(g, a, k)
                require(balanced(h) and free4(h))
                x = [Fraction(v, sum(a)) for v in a]
                score = sum(t*t for t in x) + 4*sum(x[i]*x[j] for i, j in edges(g))
                require(Fraction(4*size(h), len(h)**2) == score - Fraction(4, len(h)))
                fills += 1
    for g in (interval(5, 1), interval(6, 1), interval(7, 1), interval(10, 2),
              graph(9, edges(interval(5, 1)) + [(0, 5), (5, 6), (6, 7), (7, 8), (8, 0)]),
              substitute(interval(6, 1), [graph(1, []), graph(2, [])]*3)):
        r = Counter(e for i, j in holes(g) for e in path(g, i, j))
        k = 4*max(r.values(), default=0)+5
        h = bridge(g, k)
        towers += 1
        if len(h) < 120:
            f = frame(h, len(h)-1)
            require(prime_graph(f))
            prime_tests += 1
    for a in range(1, 18):
        require(prime_graph(interval(4*a+1, a)))
        prime_tests += 1
    g = frame(graph(5, []), 4)
    for s in (1, 1):
        g = frame(g, s)
        require(prime_graph(g))
        prime_tests += 1
    print('Reduction: weighted fills', fills, 'bridge graphs', towers, 'prime tests', prime_tests)


def balancing_checks():
    count = 0
    rng = Random(371)
    for n in range(4, 10):
        for rep in range(12):
            g = graph(n, (e for e in combinations(range(n), 2) if rng.randrange(3)))
            if rep % 2 and n >= 5:
                g = interval(n, 1)
                for i in range(n):
                    j = (i+2) % n
                    if rng.randrange(2):
                        g[i].add(j)
                        if not free4(g):
                            g[i].remove(j)
            r = reverse(g)
            d = [len(row)-len(c) for row, c in zip(g, r)]
            pos = [i for i, a in enumerate(d) for _ in range(a)]
            neg = [i for i, a in enumerate(d) for _ in range(-a)]
            k = len(pos)+1
            h = 4*k+1
            f = substitute(interval(h, k), [g]*h)
            for s, (i, j) in enumerate(zip(pos, neg), 1):
                for v in range(h):
                    f[v*n+i].remove(((v+s) % h)*n+j)
            semi = [min(len(u), len(v)) for u, v in zip(g, r)]
            require(balanced(f) and free4(f))
            require(list(map(len, f)) == [k*n+a for a in semi]*h)
            require(surplus(f) == h*(4*sum(semi)-n*(n-1)))
            count += 1
    print('Semidegree lifts:', count)


def rectangle_checks():
    t = list(map(set, [[6], [0, 6], [0, 1, 3, 4, 5], [0, 1, 5, 6],
                       [0, 1, 3], [0, 1, 4, 6], [2, 4]]))
    arms = [([1], [6]), ([3, 5], [0, 6]), ([6], [4]), ([2, 4], [0, 1]),
            ([2, 5], [0, 1]), ([2, 3], [0, 1]), ([5], [4])]
    require(size(graph(7, edges(t))) == 21)
    back = reverse(t)
    for v, (x, y) in enumerate(arms):
        require(len(x) == len(y) and set(x) <= back[v] and set(y) <= t[v])
        require(all(j in t[i] for i in x for j in y))
        m = len(x)+1
        require(not any(len(t[v].intersection(*(t[i] for i in s))) >= m
                        for s in combinations(back[v], m)))
    require(sum(len(x) for x, y in arms) == 11)
    # Enumerate all locally consistent masks on this tournament by conflict-free recursion.
    a = edges(t)
    conflicts = [set() for _ in a]
    for p, (i, j) in enumerate(a):
        for q, (u, v) in enumerate(a):
            if j == u and i in t[v]:
                conflicts[p].add(q)
                conflicts[q].add(p)
    count, best = 0, 0
    deg = [[0, 0] for _ in t]

    def visit(cand):
        nonlocal count, best
        count += 1
        best = max(best, sum(min(ds) for ds in deg))
        while cand:
            b = min(cand)
            cand.remove(b)
            i, j = a[b]
            deg[i][0] += 1
            deg[j][1] += 1
            visit(cand-conflicts[b])
            deg[i][0] -= 1
            deg[j][1] -= 1
    visit(set(range(len(a))))
    require(2*best <= size(t))
    print('Tournament: 7 optimal local rectangles, compatible masks', count, 'max semidegree sum', best)


def lagrange(labels, value, prime):
    coeff = []
    for a in labels:
        num = den = 1
        for b in labels:
            if a != b:
                num = num*(value-b) % prime
                den = den*(a-b) % prime
        coeff.append(num*pow(den, -1, prime) % prime)
    return coeff


def invert(a, prime):
    n = len(a)
    z = [row[:] + [int(i == j) for j in range(n)] for i, row in enumerate(a)]
    for j in range(n):
        pivot = next(i for i in range(j, n) if z[i][j] % prime)
        z[j], z[pivot] = z[pivot], z[j]
        inv = pow(z[j][j], -1, prime)
        z[j] = [x*inv % prime for x in z[j]]
        for i in range(n):
            if i != j:
                z[i] = [(x-z[i][j]*y) % prime for x, y in zip(z[i], z[j])]
    return [row[n:] for row in z]


def matrix_rank(g, coeff, scalar, prime, constant):
    # C1c stacks the off-arc entries of BZ and ZB. Otherwise use full Phi.
    rev = reverse(g)
    n = len(g)

    def columns():
        for i, j in edges(g):
            if constant:
                c = {u*n+j: coeff[u, i] for u in rev[i] if j not in g[u] and coeff.get((u, i))}
                c.update({n*n+i*n+w: coeff[j, w] for w in g[j] if w not in g[i] and coeff.get((j, w))})
                yield c
            else:
                yield {i*n+j: 1, **{i*n+w: scalar*coeff[j, w] % prime for w in g[j]
                                    if coeff.get((j, w))}}
                yield {i*n+j: 1, **{u*n+j: coeff[u, i] for u in rev[i] if coeff.get((u, i))}}
    return rank(columns(), prime)


def moments():
    instances = checks = evaluations = 0
    for k, r in ((2, 1), (3, 1), (2, 2)):
        s, b, d = (4*k+1)*r, (4*k+2)*r, (5*k+1)*r
        g = substitute(interval(6, 1), [interval(s, d-b), interval(b, d-s)]*3)
        back = reverse(g)
        require(balanced(g) and free4(g) and set(map(len, g)) == {d})
        m = size(g)
        for prime in (1009, 1000003):
            instances += 1
            # Preserve all d moments everywhere. Only the local exterior ranks
            # are needed to certify the kernel lower bound.
            locked = {}
            for j, tails in enumerate(back):
                lab = sorted(tails)
                vec = lagrange(lab, j, prime)
                locked.update({(i, j): c for i, c in zip(lab, vec)})
                for a in range(d):
                    require(sum(c*pow(i, a, prime) for i, c in zip(lab, vec)) % prime
                            == pow(j, a, prime))
                    checks += 1
            for start in range(0, len(g), s+b):
                prev = [(start-b+j) % len(g) for j in range(b)]
                cols = [{i: locked[i, j] for i in prev} for j in range(start, start+s)]
                require(rank(cols, prime) <= s-(d-b))
            if k == 2 and r == 1:
                for const in (False, True):
                    ncols = m if const else 2*m
                    require(matrix_rank(g, locked, 3, prime, const) <= ncols-3*(d-b)*(b-s))
                    evaluations += 1
            # At the local threshold b, interpolate onto each preceding large class.
            # Also test an unconstrained sparse witness with coordinate joins.
            for boundary in (False, True):
                if boundary and (k, r) != (2, 1):
                    continue
                coeff = {}
                for start in range(0, len(g), s+b):
                    large = start+s
                    prev = [(start-b+j) % len(g) for j in range(b)]
                    for first, width, jump in ((start, s, d-b), (large, b, d-s)):
                        for i in range(width):
                            coeff[first+i, first+(i+jump) % width] = 7
                    if boundary:
                        # A left inverse of D_i(0) from the first s rows.
                        basis = [lagrange(prev, start+j, prime)[:s] for j in range(s)]
                        left = invert([list(x) for x in zip(*basis)], prime)
                        for u in range(s):
                            for v in range(s):
                                coeff[(start-b-s+u) % len(g), prev[v]] = left[u][v]
                                require(sum(left[u][w]*basis[v][w] for w in range(s)) % prime
                                        == int(u == v))
                    for j in range(s):
                        if not boundary:
                            coeff[start+j, large+j] = 1
                        if not boundary:
                            coeff[prev[j], start+j] = 1
                            continue
                        u, v = start+j, start+(j-d+b) % s
                        x = lagrange(prev, u, prime)
                        y = lagrange(prev, v, prime)
                        for i, cx, cy in zip(prev, x, y):
                            coeff[i, u] = (cx-7*cy) % prime
                        for a in range(b):
                            require(sum(coeff.get((i, u), 0)*pow(i, a, prime)
                                        for i in back[u]) % prime == pow(u, a, prime))
                            checks += 1
                require(all(j in g[i] for i, j in coeff))
                for const in (False, True):
                    ncols = m if const else 2*m
                    require(matrix_rank(g, coeff, 3, prime, const) == ncols, k, r, prime, boundary, const)
                    evaluations += 1
    print('Moment examples:', instances, 'scalar moment identities', checks,
          'operator ranks', evaluations)


if __name__ == '__main__':
    moments()
    rectangle_checks()
    balancing_checks()
    reduction_checks()
    frame_checks()
    chain_checks()
    exhaustive_six()
    search()
    print('PASS')
