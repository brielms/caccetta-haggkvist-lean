"""DATG 72. Independent finite checks with exact arithmetic only."""
from collections import Counter, deque
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, prod
from pathlib import Path

checks = Counter()


def check(ok, *witness):
    if not ok:
        raise AssertionError(witness)


def rank(rows):
    """Integer elimination, including rectangular observation matrices."""
    a = [list(row) for row in rows]
    if not a:
        return 0
    r = 0
    for j in range(len(a[0])):
        p = next((i for i in range(r, len(a)) if a[i][j]), None)
        if p is None:
            continue
        a[p], a[r] = a[r], a[p]
        for i in range(r + 1, len(a)):
            u, v = a[r][j], a[i][j]
            if v:
                a[i] = [u*x-v*y for x, y in zip(a[i], a[r], strict=True)]
        r += 1
    return r


def graph(n):
    return [set() for _ in range(n)]


def vertices(a):
    return range(len(a))


def reverse(a):
    b = graph(len(a))
    for x, row in enumerate(a):
        for y in row:
            b[y].add(x)
    return b


def interval(q, d, extra=0):
    n = q*d+1+extra
    return [{(x+i) % n for i in range(1, d+1)} for x in range(n)]


def substitute(base, children):
    layers, n = [], 0
    for child in children:
        layers.append(list(range(n, n+len(child))))
        n += len(child)
    a = graph(n)
    for i, layer in enumerate(layers):
        for j, x in enumerate(layer):
            a[x].update(layer[z] for z in children[i][j])
            for k in base[i]:
                a[x].update(layers[k])
    return a, layers


def validate(a, q, strong=True):
    distances = []
    for x in vertices(a):
        dist = [None]*len(a)
        dist[x] = 0
        todo = deque([x])
        while todo:
            v = todo.popleft()
            for y in a[v]:
                if dist[y] is None:
                    dist[y] = dist[v]+1
                    todo.append(y)
        if strong:
            check(None not in dist, "not strong", x)
        distances.append(dist)
    for x in vertices(a):
        for y in a[x]:
            d = distances[y][x]
            check(d is None or d >= q, "short return", x, y)
    return distances


def prime(a):
    """Least module containing each pair using distinguishing bit masks."""
    every = (1 << len(a))-1
    f, b = [[sum(1 << x for x in row) for row in z] for z in (a, reverse(a))]
    for i in vertices(a):
        diff = [(f[i] ^ f[j]) | (b[i] ^ b[j]) for j in vertices(a)]
        for j in range(i):
            mask = (1 << i) | (1 << j)
            todo = 1 << j
            while todo and mask != every:
                head = todo & -todo
                todo ^= head
                new = diff[head.bit_length()-1] & ~mask
                todo |= new
                mask |= new
            check(mask == every, "module", i, j, mask)
        checks["pair closures"] += i


def diagonal(a, length, subset=None):
    """Diagonal of A^length on an induced domain, by walk DP."""
    s = set(vertices(a)) if subset is None else set(subset)
    out = [0]*len(a)
    rows = {x: a[x] & s for x in s}
    for start in s:
        v = {start: 1}
        for _ in range(length):
            nxt = {}
            for x, count in v.items():
                for y in rows[x]:
                    nxt[y] = nxt.get(y, 0)+count
            v = nxt
        out[start] = v.get(start, 0)
    return out


def scores(a, q, w):
    return [w[x]+q*sum(w[y] for y in a[x]) for x in vertices(a)]


def saddle(a, q, w, p, value):
    check(sum(w) == sum(p) == 1 and min(w+p) >= 0)
    lo, hi = scores(a, q, w), scores(reverse(a), q, p)
    check(min(lo) == value == max(hi), "game", q, value, min(lo), max(hi))
    check(all(not p[x] or lo[x] == value for x in vertices(a)))
    check(all(not w[x] or hi[x] == value for x in vertices(a)))
    checks["exact saddles"] += 1
    return lo, hi


def star_checks():
    for n in range(7):
        for k in range(1, 4):
            for bits in product(range(2), repeat=n):
                maps = [[int(j == i % k)*(1+bits[i]) for j in range(k)]
                        for i in range(n)]
                for m in range(n+1):
                    r = rank(maps[:m])
                    check((k-r)-(m-r) == k-m)
                    check((k-(m+1))-(k-m) == -1)
                    check(r == len({i % k for i in range(m)}))
                    checks["Morse fibers"] += 1
    check(rank([[0]]) == 0 and rank([[1]]) == 1)


def indices(a, order):
    pos = {x: i for i, x in enumerate(order)}
    b = reverse(a)
    neg = [sum(pos[y] < pos[x] for y in a[x] | b[x]) for x in vertices(a)]
    check(sum(1-j for j in neg) == len(a)-sum(map(len, a)))
    for x in vertices(a):
        for y in a[x] | b[x]:
            r = rank([[int(x in a[y])]])
            check((1-r, 1-r) == ((0, 0) if y in b[x] else (1, 1)))
    checks["index sums"] += 1
    return neg


def interval_checks(q, d):
    a = interval(q, d)
    g, n = q+1, len(a)
    dist = validate(a, q)
    neg = indices(a, vertices(a))
    check(neg == [min(x, d)+max(0, x+d-n+1) for x in vertices(a)])
    check(dist[0] == [(i+d-1)//d for i in vertices(a)])
    for j in vertices(a):
        check(max(abs(u-v) for u, v in zip(dist[0], dist[j], strict=True))
              == max(dist[0][j], dist[j][0]))
    walks = [1]+[0]*(n-1)
    for m in range(1, 2*g+1):
        walks = [sum(walks[(y-s) % n] for s in range(1, d+1)) for y in vertices(a)]
        # Bounded compositions by inclusion-exclusion, independently of walk DP.
        counts = [0]*n
        for e in range(m*(d-1)+1):
            counts[(m+e) % n] += sum(
                (-1)**i*comb(m, i)*comb(e-i*d+m-1, m-1) for i in range(e//d+1))
        check(counts == walks)
        if m < g:
            check(not walks[0])
        if m == g:
            check(walks[0] == comb(g+d-2, g-1))
        checks["history layers"] += 1


def tower_checks(q, height):
    g = q+1
    a = graph(1)
    first = 0
    for _ in range(height):
        m = len(a)
        old = a
        a, layers = substitute(interval(q, 1), [old]*g)
        first += m**q
        degree = (len(a)-1)//q
        check(all(len(row) == degree for row in a+reverse(a)))
        outer = indices(interval(q, 1), range(g))
        inner = indices(old, vertices(old))
        check(indices(a, vertices(a)) == [j+m*h for h in outer for j in inner])
        dist = validate(a, q)
        expected = Counter({j: degree for j in range(1, g)})
        expected[0] = 1
        check(all(Counter(row) == expected for row in dist))
        check(diagonal(a, g) == [first]*len(a))
        check(len(a)*(1-degree) ==
              g*(m-sum(map(len, old)))-sum(len(z)**2 for z in layers))
        checks["tower levels"] += 1


def flags(a):
    # A flag has a unique first vertex. Append only common forward neighbors.
    seen = set()

    def visit(face, allowed):
        check(face not in seen)
        seen.add(face)
        for x in allowed:
            visit(face | {x}, allowed & a[x])

    visit(frozenset(), set(vertices(a)))
    return seen


def subsets(s):
    for size in range(len(s)+1):
        for f in combinations(s, size):
            yield frozenset(f)


def flag_index(a, faces):
    # Resolve the constant line into closed simplices by upper inversion.
    nonempty = faces - {frozenset()}
    cofaces = {f: [] for f in nonempty}
    for face in nonempty:
        for sub in subsets(face):
            if sub:
                cofaces[sub].append(face)
    coefficients = {f: sum((-1)**(len(z)-len(f)) for z in upper)
                    for f, upper in cofaces.items()}
    check(sum(coefficients.values()) ==
          sum((-1)**(len(f)-1) for f in nonempty) == 0)
    vertex_sum = 0
    for f, upper in cofaces.items():
        check(sum(coefficients[z] for z in upper) == 1)
        link = [z-f for z in upper]
        support = frozenset().union(*link)
        lower = frozenset(x for x in support if x < min(f))
        masks = set(subsets(support)) if len(support) <= 6 else {
            lower, support, frozenset(), frozenset(x for x in support if x % 2)}
        for neg in masks:
            insert = [z for z in link if z <= neg]
            index = sum((-1)**len(z) for z in insert)
            check(index == sum(coefficients[z] for z in upper if not z & neg))
            if len(f) == 1 and neg == lower:
                vertex_sum += index
            # Differential (9a), augmented at the empty insertion.
            order = sorted(insert, key=lambda z: (len(z), sorted(z)))
            pos = {z: i for i, z in enumerate(order)}
            matrix = [[0]*len(order) for _ in order]
            for row, face in enumerate(order):
                for i, x in enumerate(sorted(face)):
                    matrix[row][pos[face-{x}]] = (-1)**i
            for row in matrix:
                idx = [j for j, z in enumerate(row) if z]
                if len(idx) > 1:
                    check(all(sum(row[j]*matrix[j][k] for j in idx) == 0
                              for k in range(len(order))))
            if len(order) <= 16:
                even = [i for i, z in enumerate(order) if len(z) % 2 == 0]
                odd = [i for i, z in enumerate(order) if len(z) % 2]
                killed = rank([matrix[i] for i in even])+rank([matrix[i] for i in odd])
                check(killed <= min(len(even), len(odd)))
                check((len(even)-killed)-(len(odd)-killed) == index)
            checks["flag chambers"] += 1
    check(vertex_sum == 0)


def flag_checks(q):
    g = q+1
    for d in range(1, 4):
        a = interval(q, d)
        faces = flags(a)
        counts = Counter(map(len, faces))
        check(len(faces) == 1+len(a)*2**d)
        check(all(counts[j+1] == len(a)*comb(d, j) for j in range(d+1)))
        flag_index(a, faces)
    base = interval(q, 1)
    tower, layers = substitute(base, [base]*g)
    actual = flags(tower)
    composed = set()
    small = flags(base)-{frozenset()}
    for outer in flags(base):
        for inner in product(small, repeat=len(outer)):
            composed.add(frozenset(layers[i][x] for i, child in zip(outer, inner, strict=True)
                                   for x in child))
    check(actual == composed and len(actual) == 1+g*len(small)*(1+len(small)))
    flag_index(tower, actual)


def interleaving_checks():
    # Enumerate Hom scalars over F_2, using doubled endpoints and advances.
    bars = list(combinations(range(0, 12, 2), 2))

    def alive(j, t):
        return j[0] <= t < j[1]

    def morphisms(j, k, e):
        yield set()
        support = {t for t in range(12) if alive(j, t) and alive(k, t+e)}
        if support and all(((t in support) and alive(k, t+1+e)) ==
                           ((t+1 in support) and alive(j, t)) for t in range(12)):
            yield support

    def feasible(j, k, e):
        for f, h in product(morphisms(j, k, e), morphisms(k, j, e)):
            if all(((t in f and t+e in h) == (alive(j, t) and alive(j, t+2*e)))
                   and ((t in h and t+e in f) == (alive(k, t) and alive(k, t+2*e)))
                   for t in range(12)):
                return True
        return False

    for j, k in product(bars, repeat=2):
        e = next(i for i in range(12) if feasible(j, k, i))
        check(e == min(max(abs(j[0]-k[0]), abs(j[1]-k[1])),
                       max(j[1]-j[0], k[1]-k[0])//2))
        checks["interleavings"] += 1


def multiply(a, b):
    cols = list(zip(*b, strict=True))
    return [[sum(x*y for x, y in zip(row, col, strict=True))
             for col in cols] for row in a]


def category_checks(q):
    g = q+1
    base = interval(q, 2)
    m = len(base)
    n = 3*m
    window = graph(n)
    for x in range(2*m):
        window[x].update((x//m+1)*m+y for y in base[x % m])
    c = [[int(x == y)-int(y in window[x]) for y in range(n)] for x in range(n)]
    # Count paths directly to construct C^{-1}; verify the Serre pairing.
    paths = [[int(x == y) for y in range(n)] for x in range(n)]
    for x in reversed(range(n)):
        for y in window[x]:
            for z in range(n):
                paths[x][z] += paths[y][z]
    ct = list(map(list, zip(*c, strict=True)))
    check(multiply(c, multiply(paths, ct)) == ct)
    check(not any(diagonal(window, g)))
    for period in (2, g):
        cover = graph(period*m)
        for x in vertices(cover):
            cover[x].update(((x//m+1) % period)*m+y for y in base[x % m])
        for h in range(1, 2*g+1):
            check(sum(diagonal(cover, h)) ==
                  (0 if h % period else period*sum(diagonal(base, h))))
            checks["cyclic trace tests"] += 1

    def move(lst, i):
        u, v = lst[i:i+2]
        euler = sum(x*c[j][k]*y for j, x in enumerate(u) if x
                    for k, y in enumerate(v) if y)
        repl = [b-euler*a for a, b in zip(u, v, strict=True)]
        return lst[:i]+[repl, u]+lst[i+2:]

    for middle in base[0]:
        for end in base[middle]:
            tri = [[int(x == i) for x in range(n)] for i in (0, m+middle, 2*m+end)]
            check(move(move(move(tri, 0), 1), 0) == move(move(move(tri, 1), 0), 1))
            checks["braid identities"] += 1


def delayed(q, ds):
    a, layers = substitute(interval(q, 1), [interval(q, d) for d in ds])
    n = len(a)
    a.extend(graph(q))
    a[0].add(n)
    for j in range(1, q+1):
        t = n+j-1
        a[layers[j][0]].add(t)
        if j < q:
            a[t].add(t+1)
            a[t].update(layers[j+1])
            a[t].update(layers[j][1:ds[j]+2])
        else:
            a[t].update(layers[0]+layers[1])
    return a, layers


def observation_check(a, q, active, y, chains):
    """Specialize arrow parameters then propagate the rows of (19)."""
    incoming = {x for x in active if y in a[x]}
    check({chain[0] for chain in chains} == incoming)
    pred = {}
    for chain in chains:
        check(len(chain) == q)
        for x, z in zip(chain, chain[1:]):
            check(x in a[z] and x in active and z in active)
            pred[x] = z
    # Here the specialized observation rows are one-hot or zero.
    rows = [y] if y in active else []
    for x in incoming:
        for _ in range(q):
            rows.append(x)
            x = pred.get(x)
    check(None not in rows and len(set(rows)) == len(rows), y, chains)
    if len(active) <= 32:
        check(rank([[int(x == z) for z in active] for x in rows]) == len(rows))
    check((len(rows) == len(active)) == (y in active))
    checks["observation ranks"] += 1


def balance(a, q, dist, masses, tight):
    """Scaled (25b), including unreachable pairs and positive excess."""
    total = sum(masses)
    s = [x for x in vertices(a) if masses[x]]
    b = reverse(a)
    lhs = rhs = 0
    for y in s:
        incoming = sum(masses[x] for x in b[y])
        slack = total-masses[y]-q*incoming
        check(slack >= 0 and (not tight or slack == 0))
        rhs += (q-1)*slack*masses[y]
        prefix = 0
        for r in range(q+1):
            shell = sum(masses[x] for x in s if dist[x][y] == r)
            prefix += shell
            e = prefix-masses[y]-r*incoming
            check(e >= 0 and (not tight or e == 0))
            if tight and r:
                check(q*shell == total-masses[y])
            if r < q:
                lhs += 2*masses[y]*e
        if tight:
            check(masses[y]+q*sum(masses[x] for x in a[y]) == total)

    def truncated(d):
        return q if d is None else min(q, d)

    for x, y in combinations(s, 2):
        surplus = truncated(dist[x][y])+truncated(dist[y][x])-q-1
        check(surplus >= 0 and (not tight or surplus == 0))
        lhs += 2*masses[x]*masses[y]*surplus
    check(lhs == rhs and (tight or rhs > 0))
    checks["round-trip identities"] += 1


def region_obstruction(a, layers, core):
    """Relax the maximum-region constraints, then prune empty slot-one lists.

    Allow even disconnected extensions of the core parts in Theorem 14.
    A surviving true library would give a directed cycle in this larger set.
    """
    extras = list(subsets(set(vertices(a))-core))
    groups = {}
    for layer in layers:
        parts = [set(layer)]+[{x} for x in layer]
        for part in parts:
            expected = (a[next(iter(part))] & core)-part
            for t in extras:
                region = frozenset(part | t)
                exits = set().union(*(a[x] for x in region))-region
                if exits & core != expected:
                    continue
                mass = F(len(part), len(layer))
                groups.setdefault(mass, {})[region] = exits
    for group in groups.values():
        choices = {}
        for region, exits in group.items():
            ball = region | exits
            choices[region] = {z for z, out in group.items()
                               if z <= ball and not (out & ball)}
        live = set(group)
        while live:
            keep = {z for z in live if live & choices[z]}
            check(keep != live, "surviving maximum regions", len(live))
            live = keep
        checks["pruned region candidates"] += len(group)


def negative_controls(q):
    # Correct unsigned row count and nonzero degree-one obstruction.
    middle = q*q
    y = middle+3
    a = graph(y+1)
    for x in range(3):
        a[x].update(range(3, y))
    for x in range(3, 3+q):
        a[x].add(y)
    validate(a, q, False)
    b = reverse(a)
    active = {x for x in vertices(a) if len(b[x]) >= 3}
    check((y in active) == (len(b[y]) >= 3))
    check(len(active) >= int(y in active)+q*len(b[y] & active))
    check(all(not (b[x] & active) for x in b[y]))
    check(all(int(i in active)+q*len(b[i] & active) <= len(active) for i in vertices(a)))
    # Final capacity alone cannot enforce the early return deadlines.
    g = q+1
    unit, _ = substitute(interval(q, 1), [interval(q, 1)]*g)
    a, copies = substitute(graph(q+1), [unit]*(q+1))
    stop = len(a)
    a.append(set())
    for x in copies[0]:
        a[x].add(stop)
    d = validate(a, q, False)
    b = reverse(a)
    active = set(range(stop))
    check(sum(int(d[x][stop] is not None and d[x][stop] <= 2) for x in active)
          < 2*len(b[stop]))
    check(q*len(b[stop]) < len(active))
    checks["negative controls"] += 2


def delayed_checks(q, ds):
    g = q+1
    a, layers = delayed(q, ds)
    n = sum(map(len, layers))
    core = set(range(n))
    b = reverse(a)
    dist = validate(a, q)
    prime(a)
    indices(a, vertices(a))
    check(len(set(map(len, a))) > 1 and len(set(map(len, b))) > 1)
    check(any(len(a[x]) != len(b[x]) for x in vertices(a)))
    w = [F(1, g*len(layer)) for layer in layers for _ in layer]+[F(0)]*q
    lo, hi = saddle(a, q, w, w, 1)
    scale = g*prod(map(len, layers))
    balance(a, q, dist, [int(x*scale) for x in w], True)
    inside = validate([a[x] & core for x in range(n)], q)
    check(all(inside[x][y] == dist[x][y] for x in core for y in core))
    check(all(lo[x] > 1 > hi[x] for x in range(n, len(a))))
    check({x for x in vertices(a) if len(b[x]) >= 3} == core)
    region_obstruction(a, layers, core)
    # Local forcing used in the obstruction to the fractional region test.
    for j, layer in enumerate(layers):
        nxt = set(layers[(j+1) % g])
        for x in layer:
            check(nxt <= a[x])
            check(all(nxt <= a[z] for z in a[x] & set(layer)))
            check(all(a[z] & nxt for z in nxt))
        if j:
            t = n+j-1
            check(t in a[layer[0]] and (t in a[t-1] if j > 1 else t in a[0]))
    check(set(layers[1]) <= a[-1] and not (set(layers[1]) & a[layers[q][0]]))
    check(n in a[0] & a[layers[1][0]] and n not in a[1])
    if len(set(ds)) == 1:
        d = ds[0]
        for j, layer in enumerate(layers):
            for i, y in enumerate(layer):
                chains = [[layer[(i-s-h*d) % len(layer)] for h in range(q)]
                          for s in range(1, d+1)]
                chains += [[layers[(j-1-h) % g][k] for h in range(q)]
                           for k in range(len(layer))]
                observation_check(a, q, core, y, chains)
        for y in range(n, len(a)):
            chains = [[layer[-h] for h in range(q)] for layer in layers if layer[0] in b[y]]
            observation_check(a, q, core, y, chains)
    else:
        check(max(scores(b, q, [int(x in core) for x in vertices(a)])) > n)

    counts = diagonal(a, g)
    active = {x for x in vertices(a) if counts[x] >= g**q}
    if ds[0] == q+2:
        check(len(a)-1 in active and lo[-1] > 1)
        checks["A-only primes"] += 1
        return
    check(active == core, "birth threshold", q, ds, counts)
    for i in range(1, g):
        computed = int(i < q)+sum(g**(q-k) for k in range(i, g))+sum(g**(j-1) for j in range(1, i+1))
        check(counts[n+i-1] == computed, "extra laps", i, counts[n+i-1], computed)
    front = graph(len(a))
    for j, layer in enumerate(layers):
        for x in layer:
            links = diagonal(a, g, a[x] & active)
            front[x] = {z for z in a[x] & active if links[z]}
            check(front[x] == set(layers[(j+1) % g]))
    p = prod(map(len, layers))
    for scale in range(1, q+1):
        r = diagonal(front, scale*g)
        check(r == [p**scale//len(layer) for layer in layers for _ in layer]+[0]*q)
        check([F(x, sum(r)) for x in r] == w)
        for y in vertices(a):
            for h in range(g):
                demand = r[y]+h*sum(r[x] for x in b[y])
                supply = sum(r[x] for x in core if dist[x][y] <= h)
                check(demand <= supply)
                if h == q:
                    check((demand == sum(r)) == (y in core))
                checks["filtered deadlines"] += 1
    checks["A+B primes" if ds[0] == 1 else "B-only primes"] += 1


def flip_graph(q, restored, flips):
    g = q+1
    a = graph(2*g)
    for i in range(g):
        x, y = 2*i, 2*((i+1) % g)
        a[x].update((y, y+1))
        a[x+1].add(y)
        if i in restored:
            a[x+1].add(y+1)
        a[x+int(i not in flips)].add(x+int(i in flips))
    return a


def blind_data(a, q):
    dist = validate(a, q)
    prime(a)
    b = reverse(a)
    edges = tuple(tuple(sorted(a[i] | b[i])) for i in vertices(a))
    cyclic = frozenset(tuple(sorted((x, y, z))) for x in vertices(a)
                       for y in a[x] for z in a[y] if x in a[z])
    bars = tuple(tuple(sorted((dist[x][y], dist[y][x])))
                 for x, y in combinations(vertices(a), 2))
    returns = tuple(min(1+dist[y][x] for y in a[x]) for x in vertices(a))
    check(set(returns) == {q+1})
    return edges, cyclic, bars, returns, indices(a, vertices(a))


def flip_checks(q):
    g = q+1
    u = F(1, g)
    for restored in ({0}, set(range(0, 2*(g//2), 2))):
        before = flip_graph(q, restored, set())
        data = blind_data(before, q)
        for mask in product((0, 1), repeat=len(restored)):
            flips = {x for x, bit in zip(sorted(restored), mask, strict=True) if bit}
            a = flip_graph(q, restored, flips)
            check(blind_data(a, q) == data)
            sinks = [2*i+int(i in flips) for i in range(g)]
            sources = [x ^ 1 for x in sinks]
            p = [u*int(x in sinks) for x in vertices(a)]
            hi = scores(reverse(a), q, p)
            check(all(hi[x] == 1 for x in sinks) and max(hi[x] for x in sources) < 1)
            check(rank([[int(i == j)+q*int(j in a[i]) for j in sinks] for i in sinks]) == g)
            if not flips:
                saddle(a, q, p, p, 1)
            else:
                check(min(scores(a, q, p)) == q*u)
            checks["unsigned profiles"] += 1
    a = flip_graph(q, {0}, {0})
    c = [[F((-q)**((j-i) % g), 1-(-q)**g) for j in range(g)] for i in range(g)]
    beta = 1+c[-1][0]
    t = 1/(q*g*beta)
    value = 1/(1+t/g)
    p, w = [F(0)]*(2*g), [F(0)]*(2*g)
    for i in range(g):
        s = 2*i+int(i == 0)
        w[s ^ 1] = t*int(i == 0)
        w[s] = u+c[i][0]*t-w[s ^ 1]
        p[s ^ 1] = t*int(i == q)
        p[s] = u-q*t*c[-1][i]
    saddle(a, q, [x*value for x in w], [x*value for x in p], value)
    check(0 < value < 1 and beta >= F(5, 7))
    check((3, 1) not in set(zip(map(len, a), map(len, reverse(a)), strict=True)))
    checks["strict flip values"] += 1


def main():
    check(not (Path(__file__).parent / "__pycache__").exists())
    star_checks()
    interleaving_checks()
    for q in range(2, 10):
        for d in range(1, 6):
            interval_checks(q, d)
        flip_checks(q)
        sparse = interval(q, 3, 1)
        balance(sparse, q, validate(sparse, q), [1]*len(sparse), False)
        twin = substitute(graph(2), [interval(q, 1)]*2)[0]
        balance(twin, q, validate(twin, q, False), [1]*len(twin), False)
        if q <= 6:
            negative_controls(q)
            flag_checks(q)
            tower_checks(q, 3 if q <= 3 else 2)
            category_checks(q)
            for d in (1, 2):
                delayed_checks(q, [d]+[1]*q)
        if q <= 4:
            delayed_checks(q, [q+2]*(q+1))
    check(not (Path(__file__).parent / "__pycache__").exists())
    for name, n in sorted(checks.items()):
        print(f"{name} = {n}")
    print("DATG 72 exact finite checks passed")


if __name__ == "__main__":
    main()

