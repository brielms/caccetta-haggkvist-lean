"""Finite checks for Directed horns, coherent composition and the weighted girth game.

All decisions are over integers, bit sets or rational numbers. No random sampling.
"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, lcm


def bits(mask):
    while mask:
        one = mask & -mask
        yield one.bit_length() - 1
        mask ^= one


def mask_of(xs):
    m = 0
    for x in xs:
        m |= 1 << x
    return m


def interval(start, size):
    return ((1 << size) - 1) << start


def expand(rows, subset):
    result = 0
    for i in bits(subset):
        result |= rows[i]
    return result


def closure(rows, seed, allowed):
    visited = seed
    while seed:
        seed = expand(rows, seed) & allowed & ~visited
        visited |= seed
    return visited


class Graph:
    def __init__(self, n):
        self.n = n
        self.all = (1 << n) - 1
        self.out = [0] * n
        self.inc = [0] * n

    def join(self, sources, targets):
        assert sources & targets == 0
        for x in bits(sources):
            self.out[x] |= targets
        for y in bits(targets):
            self.inc[y] |= sources

    def edge(self, x, y):
        self.join(1 << x, 1 << y)

    def has(self, x, y):
        return (self.out[x] >> y) & 1

    def strong(self):
        return all(closure(a, 1, self.all) == self.all for a in (self.out, self.inc))

    def check_free(self, q, layers=None):
        # Count crossing positions. Any short closed walk is internal.
        if layers is None:
            layers = [self.all]
        else:
            assert len(layers) > q
        assert sum(s.bit_count() for s in layers) == self.n
        assert sum(layers) == self.all
        for i, layer in enumerate(layers):
            next_layer = layers[(i + 1) % len(layers)]
            for x in bits(layer):
                assert not self.out[x] & ~(layer | next_layer)
                assert not self.out[x] & self.inc[x]
            # If the actual internal rows rotate, one start represents
            # every start. Test the symmetry before using it.
            n = layer.bit_count()
            low = layer & -layer
            contiguous = layer == low*((1 << n)-1)
            first = low.bit_length()-1
            expected = self.out[first] & layer
            cyclic = contiguous
            if contiguous:
                for x in bits(layer):
                    if self.out[x] & layer != expected:
                        cyclic = False
                        break
                    wrap = low if expected & (low << (n-1)) else 0
                    expected = ((expected << 1) & layer) | wrap
            for x in bits(low if cyclic else layer):
                frontier = seen = 1 << x
                for _ in range(q):
                    targets = expand(self.out, frontier) & layer
                    assert not targets & (1 << x)
                    frontier = targets & ~seen
                    seen |= frontier
                    if not frontier:
                        break

    def check_prime(self):
        # A module containing 0 must be closed under all distinguishers
        # of 0 and x for each member x. Test strong connectivity of that
        # implication graph on the remaining vertices.
        a, b, other = self.out, self.inc, self.all ^ 1
        imp = [((u ^ a[0]) | (v ^ b[0])) & other for u, v in zip(a, b)]
        assert closure(imp, 2, other) == other
        reached = 2
        while reached != other:
            old = reached
            for x in bits(other ^ reached):
                if imp[x] & reached:
                    reached |= 1 << x
            assert old != reached
        # Every module avoiding 0 stays together in the following refinement.
        queue = [other]
        while queue:
            block = queue.pop()
            if block & (block - 1) == 0:
                continue
            parts = defaultdict(int)
            for x in bits(block):
                parts[a[x] & ~block, b[x] & ~block] |= 1 << x
            assert len(parts) > 1
            queue.extend(parts.values())

    def check_irregular(self):
        out = [r.bit_count() for r in self.out]
        inc = [r.bit_count() for r in self.inc]
        assert len(set(out)) > 1 and len(set(inc)) > 1 and out != inc

    def loads(self, q, weights, dual):
        classes = defaultdict(int)
        for x, w in enumerate(weights):
            classes[w] |= 1 << x
        rows = self.inc if dual else self.out
        return [weights[i] + q * sum(w * (r & m).bit_count()
                                    for w, m in classes.items())
                for i, r in enumerate(rows)]

    def saddle(self, q, col, row, value):
        assert len(col) == len(row) == self.n
        assert min(col + row) >= 0 and sum(col) == sum(row) == 1
        assert min(self.loads(q, col, False)) == value
        assert max(self.loads(q, row, True)) == value


def rim(d, start, n, step=1):
    for i in range(n):
        j = (i+1) % n
        h = min(n-j, step)
        heads = interval(start+j, h) | interval(start, step-h)
        d.join(1 << (start+i), heads)


def flags(d):
    def visit(path, available):
        for x in bits(available):
            new = path + (x,)
            yield new
            yield from visit(new, available & d.out[x])
    yield from visit((), d.all)


def endpoint_counts(d):
    return Counter((len(f) - 1, f[0], f[-1]) for f in flags(d))


def rational_rank(columns):
    pivots = {}
    for col in columns:
        z = {i: F(x) for i, x in col.items() if x}
        while z:
            i = max(z)
            factor = z[i]
            if i not in pivots:
                pivots[i] = {j: a / factor for j, a in z.items()}
                break
            for j, b in pivots[i].items():
                v = z.get(j, 0) - factor * b
                if v:
                    z[j] = v
                else:
                    z.pop(j, None)
    return len(pivots)


def betti(cells, boundary):
    ranks = [0]
    for layer in cells[1:]:
        ranks.append(rational_rank(boundary(f) for f in layer))
    ranks.append(0)
    result = [len(layer) - ranks[j] - ranks[j + 1]
              for j, layer in enumerate(cells)]
    assert all(b >= 0 for b in result)
    while result and not result[-1]:
        result.pop()
    return result


def flag_betti(d, cutoff=None):
    cells = []
    for f in flags(d):
        if cutoff is not None and len(f) > cutoff + 1:
            continue
        if len(cells) < len(f):
            cells.append([])
        cells[len(f) - 1].append(f)

    def boundary(f):
        return {f[:i] + f[i + 1:]: (-1) ** i for i in range(len(f))}
    return betti(cells, boundary)


def advance_betti(h, d, cutoff):
    # 0 absent, 1 compulsory seam, 2 variable.
    cells = [[] for _ in range(h)]
    for word in product(range(3), repeat=h - 1):
        gap = moving = 0
        for x in word + (1,):
            gap += 1
            moving += x == 2
            if gap > d or moving >= cutoff:
                break
            if x == 1:
                gap = moving = 0
        else:
            cells[word.count(2)].append(word)

    def boundary(w):
        stars = [i for i, x in enumerate(w) if x == 2]
        return {w[:i] + (v,) + w[i + 1:]: (-1) ** j * (2 * v - 1)
                for j, i in enumerate(stars) for v in (0, 1)}
    return betti(cells, boundary)


def horn_counts(d):
    h = [0, 0, 0]
    for x, y, z in product(range(d.n), repeat=3):
        tests = (y == z or d.has(y, z), x == z or d.has(x, z),
                 x == y or d.has(x, y))
        if sum(tests) == 2:
            h[tests.index(0)] += 1
    t = sum(len(f) == 3 for f in flags(d))
    incoming = [r.bit_count() for r in d.inc]
    outgoing = [r.bit_count() for r in d.out]
    assert h == [sum(v*v for v in outgoing) - t,
                 sum(a*b for a, b in zip(incoming, outgoing)) - t,
                 sum(v*v for v in incoming) - t]
    return h


def check_horns():
    # Check relative degree-two counts and the left/right lift equivalences.
    graphs = []
    for signs in product(range(3), repeat=3):
        a = Graph(3)
        for (x, y), v in zip(combinations(range(3), 2), signs):
            if v:
                a.edge(x, y) if v == 1 else a.edge(y, x)
        horn_counts(a)
        graphs.append(a)
    maps = 0
    for a in graphs:
        for b in graphs:
            for f in product(range(3), repeat=3):
                def r(x, y):
                    return x == y or a.has(x, y)

                def s(x, y):
                    return f[x] == f[y] or b.has(f[x], f[y])

                if any(r(x, y) and not s(x, y)
                       for x, y in product(range(3), repeat=2)):
                    continue
                maps += 1
                h = [0, 0, 0]
                for x, y, z in product(range(3), repeat=3):
                    if s(x, y) and s(x, z) and s(y, z):
                        tests = (r(y, z), r(x, z), r(x, y))
                        if sum(tests) == 2:
                            h[tests.index(0)] += 1
                for i, (u, v) in enumerate(((a.out, b.out), (a.inc, b.inc))):
                    onto = bijective = True
                    for x in range(3):
                        domain = u[x] | (1 << x)
                        image = mask_of(f[y] for y in bits(domain))
                        onto &= image == (v[f[x]] | (1 << f[x]))
                        bijective &= image.bit_count() == domain.bit_count()
                    assert (onto and not h[1] and not h[2*i]) == (
                        onto and bijective and not h[1])
    print("Relative horns and closed-star tests:", maps, "maps")


def check_intervals():
    for q in range(2, 9):
        for step in range(1, 6):
            n = q*step + 1
            a = Graph(n)
            rim(a, 0, n, step)
            a.check_free(q)
            counts = endpoint_counts(a)
            target = Counter((0, x, x) for x in range(n))
            for j in range(1, step + 1):
                for x in range(n):
                    for k in range(j, step + 1):
                        target[j, x, (x + k) % n] = comb(k - 1, j - 1)
            assert counts == target
            assert horn_counts(a)[1] == n*step*(step + 1)//2
            assert flag_betti(a) == [1, 1]
            if q < step:
                expected = [1, 1] + [0]*(q - 2) + [n*comb(step - 1, q)]
                assert flag_betti(a, q) == expected
            if step == 2:
                for u in range(n):
                    # Single deleted chord. The full matrix is the
                    # identity modulo q. Test all affected entries directly.
                    v = (u + 2) % n
                    a.out[u] ^= 1 << v
                    a.inc[v] ^= 1 << u
                    assert a.strong()
                    scores = a.loads(q, [1]*n, False)
                    assert scores[u] == n - q and sum(scores) == n*n - q
                    assert max(a.loads(q, [1]*n, True)) == n
                    a.edge(u, v)
        if q <= 6:
            assert advance_betti(q + 1, q + 1, q) == [1] + [0]*(q - 2) + [1]
            assert advance_betti(q, q + 1, q) == [1]
    for h in range(1, 8):
        for d in range(1, 5):
            assert advance_betti(h, d, h + 1) == [1]
    print("Intervals, cubical boundaries, truncation and optional markings: OK")


def tower(q, k):
    g = q + 1
    n = g**k
    a = Graph(n)
    m = 1
    while m < n:
        for origin in range(0, n, g*m):
            for i in range(g):
                a.join(interval(origin + i*m, m),
                       interval(origin + (i+1) % g*m, m))
        m *= g
    return a


def check_towers():
    for q in range(2, 8):
        g = q + 1
        smaller = Counter({(0, 0, 0): 1})
        for k in range(1, 3 + int(q == 2)):
            a = tower(q, k)
            a.check_free(q)
            m = g**(k-1)
            row, col = Counter(), Counter()
            target = Counter()
            for (j, x, y), count in smaller.items():
                row[j, x] += count
                col[j, y] += count
                for i in range(g):
                    target[j, i*m+x, i*m+y] += count
            for (s, x), n1 in row.items():
                for (t, y), n2 in col.items():
                    for i in range(g):
                        target[s+t+1, i*m+x, ((i+1) % g)*m+y] += n1*n2
            smaller = endpoint_counts(a)
            assert smaller == target
            u = [F(1, a.n)] * a.n
            a.saddle(q, u, u, 1)
            if k == 2:
                assert flag_betti(a) == [1, 1, g, g]
                h = horn_counts(a)
                assert h[1] == sum(r.bit_count()**2 for r in a.out) - sum(
                    count for (j, _, _), count in smaller.items() if j == 2)
                assert flag_betti(a, q) == (
                    [1, 1, g, g] if q >= 3 else [1, 1, g**3])
    print("Tower endpoint matrices, classifying homology and games: OK")


def check_diamond():
    # Compute the 0- and 1-cells of Map(a,b) without an a->b edge.
    for m in (2, 3):
        end = 3 + m
        d = Graph(end + 1)
        d.join(1, interval(1, end-1))
        d.join(interval(1, end-1), 1 << end)
        d.join(interval(1, 2), interval(3, m))

        def extend(path):
            if path[-1] == end:
                yield path
            else:
                for x in bits(d.out[path[-1]]):
                    yield from extend(path + (x,))

        words = list(extend((0,)))
        changes = []
        for w in words:
            assert len(w) <= 4
            for j in range(1, len(w) - 1):
                if d.has(w[j-1], w[j+1]):
                    changes.append((w, w[:j] + w[j+1:]))
        assert betti([words, changes], lambda e: {e[0]: 1, e[1]: -1}) == [1, m-1]
        assert flag_betti(d) == [1, 0, m-1]
        d.edge(0, end)
        assert flag_betti(d) == [1]
    print("Nontrivial word mapping spaces and suspensions: OK")


def blind_graph(q, kind):
    g = q + 1
    a = Graph(g + 9)
    rim(a, 0, g)
    u, v, w, s, a1, a2, b1, b2, t = range(g, g+9)
    a.join(1 << u, mask_of([v, w]))
    middle = interval(a1, 4)
    a.join(1 << s, middle)
    a.join(middle, 1 << t)
    a.join(mask_of([a1, a2]), mask_of([b1, b2]))
    extra = interval(g, 9)
    a.join(1, extra)
    a.join(extra, 2)
    if kind == 1:
        a.join(extra, 4)
    if kind == -1:
        a.join(1 << q, extra)
    return a


def walk_sums(d, weak):
    v = [1]*d.n
    for _ in range(2*d.n):
        yield sum(v)
        v = [sum(v[y] for y in bits(mask)) + (v[x] if weak else 0)
             for x, mask in enumerate(d.out)]


def check_blindness():
    for q in range(2, 16):
        g = q + 1
        a, b, base = (blind_graph(q, k) for k in (1, -1, 0))
        for d in (a, b, base):
            assert d.strong()
            d.check_free(q)
        assert Counter(x.bit_count() for x in a.out) != Counter(
            x.bit_count() for x in b.inc)
        core = set(flags(base))
        ff = []
        for d, pivot in ((a, 1), (b, 0)):
            fs = set(flags(d))
            ff.append(Counter(map(len, fs)))
            assert core <= fs
            # Independent inner collapse in reverse. Find a free inner face.
            while fs != core:
                cofaces = defaultdict(list)
                for f in fs - core:
                    for j in range(len(f)):
                        cofaces[f[:j] + f[j+1:]].append(f)
                for f in sorted(fs - core, key=lambda h: (-len(h), h)):
                    if pivot not in f[1:-1]:
                        continue
                    small = tuple(v for v in f if v != pivot)
                    if small not in core and cofaces[small] == [f]:
                        assert not cofaces[f]
                        fs.remove(f)
                        fs.remove(small)
                        break
                else:
                    raise AssertionError("inner collapse stuck")
        assert ff[0] == ff[1]
        assert horn_counts(a)[1] == horn_counts(b)[1]
        for weak in (False, True):
            # A direct sum of the two adjacency operators has size 2n.
            # Cayley-Hamilton makes this initial segment sufficient.
            assert list(walk_sums(a, weak)) == list(walk_sums(b, weak))
        c = F(1, g)
        uni = [c]*g + [0]*9
        a.saddle(q, uni, uni, 1)
        lam = F(q, 3*q+1)
        r = F(-1, q)
        h = (1-lam)*c / (q+lam*r**q)
        x = [c+r**q*h] + [c+r**(j-1)*h for j in range(1, g)]
        assert min(x) > 0
        value = 1 / sum(x)
        assert value < 1
        col = [0] + x[1:] + [
            0, lam*x[0], lam*x[0], 0, lam*x[0]/q, 0, 0, 0, lam*x[0]]
        row = [0] + x[:0:-1] + [
            0, lam*x[0], lam*x[0], lam*x[0]/q, 0, 0, 0, 0, lam*x[0]]
        b.saddle(q, [v*value for v in col], [v*value for v in row], value)
    print("Blindness: relative inner collapses, walks, flags and exact saddles: OK")


def check_cutoff_pair():
    for q in range(2, 16):
        g = q+1
        graphs = []
        for last in (None, 2, g+1):
            a = Graph(2*g)
            rim(a, 0, g)
            for i in range(g):
                a.edge(i, i+g)
                a.edge(i+g, (i+1) % g)
                if i:
                    a.edge(i+g, (i+2) % g)
            if last is not None:
                a.edge(g, last)
            assert a.strong()
            a.check_free(q)
            graphs.append(a)
        base, full, changed = graphs
        core = set(flags(base))
        starts = []
        weights = [F(1, g)]*g + [0]*g
        for a, y in ((full, 2), (changed, g+1)):
            fs = set(flags(a))
            assert fs - core == {(g, y), (g, 1, y)}
            assert core <= fs
            assert max(map(len, fs)) == 3
            assert all(row.bit_count() == 2 for row in a.out)
            starts.append(Counter((f[0], len(f)) for f in fs))
            assert a.loads(q, weights, True) == [1]*g + [F(q, g)]*g
        assert starts[0] == starts[1]
        full.saddle(q, weights, weights, 1)
        assert changed.loads(q, weights, False)[g] == F(q, g)
        assert set(m.bit_count() for m in full.inc) == {1, 3}
        assert 2 in {m.bit_count() for m in changed.inc}
    print("Cutoff-stable blindness pairs and flags per source: OK")


def groups(sizes):
    start = 0
    masks = []
    for size in sizes:
        masks.append(interval(start, size))
        start += size
    return masks


def check_separation(d, q, layers, weights):
    assert d.strong()
    d.check_free(q, layers)
    d.check_irregular()
    d.check_prime()
    loads = d.loads(q, weights, True)
    assert max(loads) < sum(weights)
    assert max(d.loads(q, [1]*d.n, True)) > d.n
    # For each distinct crossing-head set verify that its cyclic parts
    # have empty common out-set. Internal exits must enter this set.
    checked = set()
    for i, layer in enumerate(layers):
        target = layers[(i + 1) % len(layers)]
        for x in bits(layer):
            k = d.out[x] & target
            assert k
            for y in bits(d.out[x] & layer):
                assert d.out[y] & k
            if k in checked:
                continue
            checked.add(k)
            left = k
            while left:
                p = left & -left
                scc = closure(d.out, p, k) & closure(d.inc, p, k)
                assert scc.bit_count() > 1
                common = d.all
                # The cyclic order of the SCC must itself be a directed
                # cycle. This tests the cycle version of Lemma 12.
                prev = scc.bit_length()-1
                for y in bits(scc):
                    assert d.has(prev, y)
                    common &= d.out[y]
                    prev = y
                assert not common
                left ^= scc
    return checked


def displacement_example(q, d):
    g, t = q+1, q*d+1
    sizes = [8*q*d+1]+[t]*q
    layers = groups(sizes)
    graph = Graph(sum(sizes))
    colors = []
    weights = []
    scale = lcm(*sizes)
    for m, group in zip(sizes, layers):
        step = (m-1)//q
        start = (group & -group).bit_length()-1
        rim(graph, start, m, step)
        weights.extend([scale//m]*m)
        colors.append([mask_of(range(start+j, start+m, t)) for j in range(t)])
        # Test (23) on every local coordinate, with all other factors
        # charged the worst possible aggregate q. Translation reduces to y=0.
        for x in range(m):
            assert (x == 0) + sum(1 <= (-x-h*step) % m <= step
                                   for h in range(q)) == 1
    for i in range(g):
        j = (i+1) % g
        for c, group in enumerate(colors[i]):
            missing = 0
            for k in (0, 3, 7):
                missing |= colors[j][(c+k) % t]
            graph.join(group, layers[j] ^ missing)
    check_separation(graph, q, layers, weights)
    return graph.n


def homology_example(q):
    g, length = q+1, 7*(q+1)
    lengths = [9*length]+[length]*q
    layers = groups([7*m for m in lengths])
    graph = Graph(sum(7*m for m in lengths))
    rims = []
    for layer, m in zip(layers, lengths):
        start = (layer & -layer).bit_length()-1
        starts = [start+j*m for j in range(7)]
        rims.append([interval(i, m) for i in starts])
        for i in starts:
            rim(graph, i, m)
        for j in range(7):
            x, y = sorted((starts[j], starts[(j+1) % 7]))
            graph.edge(x, y)
    for i, m in enumerate(lengths):
        choices = defaultdict(int)
        for j in range(m):
            if i:
                selected = tuple(k for k in range(7) if k != j % 7)
            else:
                k = max(0, j-(m-7))
                selected = (k, (k+1) % 7)
            group = sum(rims[(i+1) % g][k] for k in selected)
            for block in rims[i]:
                choices[group] |= (block & -block) << j
        for target, sources in choices.items():
            graph.join(sources, target)
    # Independent graph homology calculation. The internal heads form a DAG.
    k_betti = {}
    b1, b2 = [], []
    for i, layer in enumerate(layers):
        for x in bits(layer):
            inside = graph.out[x] & layer
            for v in bits(inside):
                assert not closure(graph.out, 1 << v, inside) & graph.inc[v]
            k = graph.out[x] & ~layer
            if k not in k_betti:
                root = k & -k
                undirected = [a | b for a, b in zip(graph.out, graph.inc)]
                assert closure(undirected, root, k) == k
                edges = 0
                for v in bits(k):
                    successors = graph.out[v] & k
                    edges += successors.bit_count()
                    assert not expand(graph.out, successors) & successors
                k_betti[k] = edges-k.bit_count()+1
            h = k_betti[k]
            assert h == (6 if i else 2)
            b1.append(2*h)
            b2.append(h*h)
    assert max(graph.loads(q, b1, True)) > sum(b1)
    assert check_separation(graph, q, layers, b2) == set(k_betti)
    return graph.n


def main():
    if not __debug__:
        raise RuntimeError("Run without optimization to retain exact checks")
    check_horns()
    check_intervals()
    check_towers()
    check_diamond()
    check_blindness()
    check_cutoff_pair()
    sizes = [displacement_example(q, d) for q in (2, 3, 5, 8, 11)
             for d in (13, 17)]
    print("Displacement primes:", len(sizes), "graphs, largest order", max(sizes))
    sizes = [homology_example(q) for q in (2, 3, 5, 7)]
    print("Homology primes:", len(sizes), "graphs, largest order", max(sizes))
    print("All exact finite checks passed.")


if __name__ == "__main__":
    main()

