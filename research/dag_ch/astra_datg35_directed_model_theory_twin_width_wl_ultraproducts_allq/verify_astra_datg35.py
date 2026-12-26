#!/usr/bin/env python3
"""Finite certificates for DATG 35. Standard library, exact arithmetic only."""

import sys
sys.dont_write_bytecode = True

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations, product
from pathlib import Path
from resource import RUSAGE_SELF, getrusage
from time import monotonic_ns


def vertices(g):
    return range(len(g))


def graph(n, arcs):
    out = [set() for _ in range(n)]
    for i, j in arcs:
        assert i != j and 0 <= i < n and 0 <= j < n
        out[i].add(j)
    return tuple(map(frozenset, out))


def edges(g):
    return [(i, j) for i in vertices(g) for j in g[i]]


def reverse(g):
    return graph(len(g), ((j, i) for i, j in edges(g)))


def interval(q, d):
    n = q*d + 1
    return graph(n, ((i, (i+j) % n) for i in range(n) for j in range(1, d+1)))


def cycle(n):
    return interval(n-1, 1)


def substitute(base, kids):
    assert len(kids) == len(base) and all(kids)
    offsets, blocks, arcs, n = [], [], [], 0
    for child in kids:
        offsets.append(n)
        blocks.append(range(n, n+len(child)))
        arcs.extend((n+i, n+j) for i, j in edges(child))
        n += len(child)
    for i, j in edges(base):
        arcs.extend(product(blocks[i], blocks[j]))
    return graph(n, arcs), offsets


def reach(g, i, bound=None):
    seen, layer = {i}, {i}
    for _ in range(len(g) if bound is None else bound):
        layer = set().union(*(g[x] for x in layer)) - seen
        if not layer:
            break
        seen.update(layer)
    return seen


def qfree(g, q):
    back = reverse(g)
    return all(not (reach(g, i, q-1) & back[i]) for i in vertices(g))


def strong(g):
    return all(len(reach(h, 0)) == len(g) for h in (g, reverse(g)))


def prime(g):
    # Close each pair under distinguishers, the least module containing it.
    for a, b in combinations(vertices(g), 2):
        part = {a, b}
        while True:
            extra = {z for z in vertices(g) if z not in part and
                     len({(x in g[z], z in g[x]) for x in part}) > 1}
            if not extra:
                break
            part.update(extra)
        if len(part) != len(g):
            return False
    return True


def certify(g, q, w, p, v):
    assert len(w) == len(p) == len(g) and min(w+p) >= 0
    assert sum(w) == sum(p) == 1
    assert min(w[i]+q*sum(w[j] for j in g[i]) for i in vertices(g)) == v
    r = reverse(g)
    assert max(p[i]+q*sum(p[j] for j in r[i]) for i in vertices(g)) == v
    return v


def uniform(g, q):
    law = [F(1, len(g))]*len(g)
    return certify(g, q, law, law, F(1+q*len(g[0]), len(g)))


def game(g, q):
    """Bland simplex on max sum p with M^T p <= 1. Check both laws afresh."""
    n = len(g)
    tab = [[F((i == j) + q*(j in g[i])) for i in range(n)] +
           [F(i == j) for i in range(n)] + [F(1)] for j in range(n)]
    tab.append([F(-1)]*n + [F(0)]*(n+1))
    basis = list(range(n, 2*n))
    while True:
        e = next((j for j in range(2*n) if tab[n][j] < 0), None)
        if e is None:
            break
        _, _, i = min((tab[i][-1]/tab[i][e], basis[i], i)
                      for i in range(n) if tab[i][e] > 0)
        basis[i] = e
        tab[i] = [x/tab[i][e] for x in tab[i]]
        for r in range(n+1):
            if r != i and (a := tab[r][e]):
                tab[r] = [u-a*v for u, v in zip(tab[r], tab[i])]
        assert tab[i][e] == 1 and tab[n][e] == 0
    val = 1/tab[n][-1]
    p = [F(0)]*n
    for i, j in enumerate(basis):
        if j < n:
            p[j] = val*tab[i][-1]
    w = [val*x for x in tab[n][n:2*n]]
    return certify(g, q, w, p, val)


def refine(graphs, dim):
    """Shared color names, witnesses for pairs counted inside each graph."""
    def compress(rows):
        ids = {}
        return [[ids.setdefault(x, len(ids)) for x in row] for row in rows], len(ids)
    colors, ncols = compress([
        [0]*len(g) if dim == 1 else
        [(i == j, j in g[i], i in g[j]) for i in vertices(g) for j in vertices(g)]
        for g in graphs])
    while True:
        signatures = []
        for g, c in zip(graphs, colors):
            n = len(g)
            if dim == 1:
                rev = reverse(g)
                signatures.append([(c[i], tuple(sorted(c[j] for j in g[i])),
                                    tuple(sorted(c[j] for j in rev[i]))) for i in vertices(g)])
            else:
                signatures.append([(c[n*i+j], tuple(sorted((c[n*i+k], c[n*k+j])
                                                            for k in range(n))))
                                   for i in range(n) for j in range(n)])
        colors, count = compress(signatures)
        if count == ncols:
            return [Counter(c) for c in colors]
        ncols = count


def ball_code(g, root, r):
    """Exact rooted isomorphism code. Permute only within distance shells."""
    rev = reverse(g)
    seen, front = {root}, {root}
    shells = [(root,)]
    for _ in range(r):
        front = set().union(*(g[x] | rev[x] for x in front)) - seen
        if not front:
            break
        seen.update(front)
        shells.append(tuple(front))
    codes = []
    for blocks in product(*(permutations(s) for s in shells)):
        order = sum(blocks, ())
        codes.append(tuple(sum(1 << j for j, y in enumerate(order) if y in g[x])
                           for x in order))
    return min(codes)


def hanf(g, r):
    return Counter(ball_code(g, v, r) for v in vertices(g))


def shortcuts(n, h):
    return graph(n, edges(cycle(n)) + [(0, 2), (h, h+2)])


def shortcut_value(g, h, q):
    w, p = [F(0)]*len(g), [F(0)]*len(g)
    for a, b in ((0, h), (h, len(g))):
        for j in range(1, b-a):
            x = (1-F(-1, q)**j)/(q+1)
            w[(a+1+j) % len(g)] = x
            p[b-j] = x
    v = 1/sum(w)
    return certify(g, q, [x*v for x in w], [x*v for x in p], v)


def probe(q, d, hits):
    g = interval(q, d)
    return graph(len(g)+1, edges(g)+[(0, len(g))]+[(len(g), i) for i in hits])


def two_slot(q, a, b):
    def tower(h):
        g = graph(1, [])
        for _ in range(h):
            g, _ = substitute(cycle(q+1), [graph(1, [])]*q + [g])
        return g
    kids = [graph(1, [])]*(2*q+1)
    kids[1], kids[4] = tower(a), tower(b)
    g, offsets = substitute(interval(q, 2), kids)
    hits = [offsets[2], offsets[3], offsets[4]+q*b] + [offsets[1]+q*i for i in range(a)]
    return graph(len(g)+1, edges(g)+[(0, len(g))]+[(len(g), i) for i in hits])


def encoding(q, src):
    core = interval(q, 3)
    n, k = len(core), len(src)
    arcs = edges(core)
    for i in range(k):
        a, b, c = n+i, n+k+i, n+2*k+i
        arcs.extend([(a, b), (b, c)])
        arcs.extend((a, n+2*k+j) for j in src[i])
        for l, x in enumerate((a, b, c)):
            arcs.append((0, x))
            arcs.extend((x, j) for j in range(1, 5+l))
    return graph(n+3*k, arcs)


def check_logic():
    for q in range(2, 7):
        m = q+1
        x = interval(q, q+2)
        y = substitute(cycle(m), [cycle(m)]*m)[0]
        assert len(x) == len(y) == m*m
        assert uniform(x, q) == uniform(y, q) == 1
        for dim in (1, 2):
            a, b, c = refine([x, y, reverse(x)], dim)
            assert (a == b) == (dim == 1) and a == c
        for d in (2, 4):
            for k in (d, d+1):
                s = probe(q, d, range(1, k+1))
                assert qfree(s, q) and strong(s) and prime(s)
                v = game(s, q)
                assert v <= 1 and (v == 1) == (k > d)
        # The two runs of a two-letter word have lengths 3,4 or 4,3.
        d = 7
        for a in (3, 4):
            hits = [i*d+j for i in (0, 1) for j in range(1, a+1)]
            s = probe(q, d, hits)
            assert qfree(s, q) and strong(s) and prime(s)
            v = game(s, q)
            assert v <= 1 and (v == 1) == (2*a > d)
        for a, b in ((1, 2), (2, 1), (2, 2)):
            s = two_slot(q, a, b)
            assert qfree(s, q) and strong(s)
            v = game(s, q)
            assert v <= 1 and (v == 1) == (a >= b)
        e = encoding(q, graph(4, [(0, 1), (1, 0), (1, 2), (2, 1)]))
        assert strong(e) and prime(e) and qfree(e, q)
        assert game(e, q) == 1
    print("WL: 5 matched interval/tower pairs, 10 relabeling controls")
    print("LP: 30 single probes, 15 two-slot probes, 5 prime encodings")
    for r in range(1, 5):
        h = 4*r+8
        n = 2*h+6
        gs = [shortcuts(n, t) for t in (h, h+2)]
        assert all(prime(g) and strong(g) and qfree(g, n-3) for g in gs)
        assert hanf(gs[0], r) == hanf(gs[1], r)
        a, b = refine(gs, 1)
        assert a != b
        for q in (2, 5, n-3):
            vs = [shortcut_value(g, t, q) for g, t in zip(gs, (h, h+2))]
            assert vs[0] != vs[1] and max(vs) < 1
            if r == 1:
                assert vs == [game(g, q) for g in gs]
    print("Hanf: 4 exact histogram pairs, 12 distinct-value comparisons")


def first_red(g):
    """Exhaust all possible first contractions, counting both directions once."""
    r = reverse(g)
    return min((len(((g[x] ^ g[y]) | (r[x] ^ r[y])) - {x, y})
                for x, y in combinations(vertices(g), 2)), default=0)


def replay_width(g, word):
    """A pair (a,b) absorbs b into a. Mixed ordered rectangles are red."""
    parts = {i: {i} for i in vertices(g)}
    peak = 0
    for a, b in word:
        assert a != b and a in parts and b in parts
        parts[a].update(parts.pop(b))
        deg = Counter()
        for x, y in combinations(parts, 2):
            if len({(j in g[i], i in g[j]) for i in parts[x] for j in parts[y]}) > 1:
                deg[x] += 1
                deg[y] += 1
        peak = max(peak, max(deg.values(), default=0))
    assert len(parts) == 1
    return peak


def sector_word(q, d):
    word = [(i*d, i*d+k) for k in range(1, d) for i in reversed(range(q))]
    return word + [((q-1)*d, q*d)] + [(0, i*d) for i in range(1, q)]


def width_substitution(q, d, kids, words):
    base = interval(q, d)
    g, offsets = substitute(base, kids)
    assert qfree(g, q)
    # Lower bound by induced restrictions. The trace downstairs uses representatives.
    low = first_red(base)
    trace = []
    for a, child, word in zip(offsets, kids, words, strict=True):
        width = replay_width(child, word)
        assert width == first_red(child)
        low = max(low, width)
        trace.extend((a+x, a+y) for x, y in word)
    trace.extend((offsets[i], offsets[j]) for i, j in sector_word(q, d))
    assert replay_width(g, trace) == low
    return g, offsets


def homomorphisms(g, h):
    """Enumerate all maps by forward checking, with no injectivity condition."""
    back, rev = reverse(g), reverse(h)
    order = sorted(vertices(g), key=lambda v: -len(g[v] | back[v]))
    f = [-1]*len(g)

    def extend(dom, depth):
        if depth == len(g):
            assert all(f[j] in h[f[i]] for i, j in edges(g))
            yield tuple(f)
            return
        i = min((x for x in order if f[x] < 0), key=lambda x: len(dom[x]))
        for y in dom[i]:
            f[i] = y
            new = dom.copy()
            for j in g[i]:
                if f[j] < 0:
                    new[j] = new[j] & h[y]
            for j in back[i]:
                if f[j] < 0:
                    new[j] = new[j] & rev[y]
            if all(new):
                yield from extend(new, depth+1)
            f[i] = -1

    yield from extend([frozenset(vertices(h))]*len(g), 0)


def check_fibres(q, d):
    b = interval(q, d)
    rotations = {tuple((i+s) % len(b) for i in vertices(b)) for s in vertices(b)}
    assert set(homomorphisms(b, b)) == rotations
    kids = [graph(1, []) for _ in b]
    words = [[] for _ in b]
    kids[1], words[1] = cycle(q+1), sector_word(q, 1)
    for i in (0, 2):
        kids[i], words[i] = graph(2, []), [(0, 1)]
    g, off = width_substitution(q, d, kids, words)
    blocks = [range(a, a+len(t)) for a, t in zip(off, kids)]
    # The unique cyclic child pins the base rotation. Every map on either
    # independent pair and every rotation of the cyclic child should occur.
    maps = set(homomorphisms(g, g))
    assert len(maps) == 16*(q+1)
    assert all(all(f[x] in block for block in blocks for x in block) for f in maps)
    retr = [f for f in maps if all(f[f[i]] == f[i] for i in vertices(g))]
    assert Counter(len(set(f)) for f in retr) == {
        len(g): 1, len(g)-1: 4, len(g)-2: 4}
    core, _ = substitute(b, [kids[1] if i == 1 else graph(1, []) for i in vertices(b)])
    assert all(len(set(f)) == len(core) for f in homomorphisms(core, core))
    assert game(core, q) == 1 and game(g, q) < 1
    return len(maps)


def check_cover(q, d, sheets):
    h = interval(q, d)
    n = sheets*len(h)
    g = graph(n, ((i, (i+j) % n) for i in range(n) for j in range(1, d+1)))
    assert qfree(g, q) and strong(g)
    for a, b in ((g, h), (reverse(g), reverse(h))):
        for x in vertices(a):
            assert Counter(y % len(b) for y in a[x]) == Counter(b[x % len(b)])
    assert sheets*uniform(g, q) == uniform(h, q) == 1
    # A locally injective non-surjection in the opposite value direction.
    h = graph((q+1)*d, ((i, (i+j) % ((q+1)*d))
                        for i in range((q+1)*d) for j in range(1, d+1)))
    c = cycle(q+1)
    assert qfree(h, q) and strong(h) and all(d*j in h[d*i] for i, j in edges(c))
    assert uniform(c, q) > uniform(h, q)


def dot_layers(q, k):
    m = (1 << k)-1
    n = (q+1)*m
    return graph(n, ((i*m+x, ((i+1)*m+y) % n) for i in range(q+1)
                     for x in range(m) for y in range(m)
                     if ((x+1) & (y+1)).bit_count() % 2))


def small_order(g, undirected):
    """Find an elimination order, adding exactly the required fill edges."""
    start = [set(s) for s in g]
    if undirected:
        for i, j in edges(g):
            start[j].add(i)

    def visit(adj):
        if not adj:
            return ()
        for i, row in adj.items():
            if len(row) > (2 if undirected else 1):
                continue
            child = {j: ((s | row) if i in s else s) - {i, j}
                     for j, s in adj.items() if j != i}
            suffix = visit(child)
            if suffix is not None:
                return (i,) + suffix
        return None

    return visit(dict(enumerate(start)))


def check_elimination():
    # Enumerate all oriented four-vertex graphs up to relabelling.
    pairs = list(combinations(range(4), 2))
    seen = set()
    tests = 0
    for status in product(range(3), repeat=len(pairs)):
        arcs = [p if t == 1 else p[::-1] for p, t in zip(pairs, status) if t]
        if frozenset(arcs) in seen:
            continue
        seen.update(frozenset((f[x], f[y]) for x, y in arcs)
                    for f in permutations(range(4)))
        g = graph(4, arcs)
        if any(small_order(g, undirected) is not None for undirected in (False, True)):
            for q in (2, 3, 5):
                if qfree(g, q):
                    assert game(g, q) <= 1
                    tests += 1
    assert len(seen) == 3**6
    for q in (2, 3, 5, 8, 11):
        for t in (2, 4):
            kids = [graph(t, [])] + [graph(1, [])]*q
            g, _ = substitute(cycle(q+1), kids)
            assert strong(g) and qfree(g, q)
            assert all(small_order(g, flag) is not None for flag in (False, True))
            assert game(g, q) <= 1
            tests += 1
    return tests


def check_width():
    widths = Counter()
    for q, d in product((2, 3, 4, 5, 8, 11), (1, 2, 3, 5, 7)):
        g = interval(q, d)
        assert qfree(g, q) and strong(g) and uniform(g, q) == 1
        w = replay_width(g, sector_word(q, d))
        assert w == first_red(g) == min(2, q-1)
        widths[w] += 1
    endos = 0
    for q, d in product((2, 3, 5, 8), (1, 2)):
        endos += check_fibres(q, d)
        check_cover(q, d+1, 2)
    for q in (2, 3, 5):
        m = 2*q+1
        g, _ = width_substitution(q, 2, [cycle(q+1)]*m, [sector_word(q, 1)]*m)
        assert uniform(g, q) == 1
    for q, k in product((2, 3, 5, 8), (2, 3, 4)):
        g = dot_layers(q, k)
        assert strong(g) and qfree(g, q)
        assert first_red(g) == 1 << k
        assert uniform(g, q) == F(1+q*(1 << (k-1)), len(g)) < 1
    print("widths", dict(widths), "substitutions", 11, "heterogeneous endomorphisms",
          endos, "covers", 8, "dot layers", 12, "elimination games", check_elimination())


def rank_one_tree(g, tree):
    """Check a binary tree of nested disjoint cuts in both directions."""
    all_vertices = set(vertices(g))

    def visit(node):
        if isinstance(node, int):
            a = {node}
        else:
            left, right = map(visit, node)
            assert not left & right
            a = left | right
        b = all_vertices - a
        for source, target in ((a, b), (b, a)):
            # Binary rank <= 1 iff all nonzero rows are identical.
            assert len({g[x] & target for x in source if g[x] & target}) <= 1
        return a
    assert visit(tree) == all_vertices


def check_rank():
    def chain(nodes):
        t = nodes[0]
        for x in nodes[1:]:
            t = (t, x)
        return t

    tests = 0
    for q in (2, 3, 5, 7):
        for sizes in ([1]*(q+1), [2]*(q+1), [2+i % 2 for i in range(q+1)]):
            g, off = substitute(cycle(q+1), [graph(s, []) for s in sizes])
            tree = chain([chain(range(i, i+s)) for i, s in zip(off, sizes)])
            rank_one_tree(g, tree)
            assert qfree(g, q) and strong(g)
            v = game(g, q)
            assert v <= 1 and (v == 1) == (max(sizes) == 1)
            if min(sizes) == max(sizes):
                assert v == uniform(g, q)
            tests += 1
    print("Directional rank-one trees:", tests, "games")


def normal(g, live, below):
    # Flood in the live subgraph in each direction from the protected part.
    def flood(h):
        found = set(below)
        while True:
            bigger = found | (set().union(*(h[x] for x in found)) & live)
            if found == bigger:
                return found
            found = bigger
    return flood(g) & flood(reverse(g)) == below


def check_guards():
    """Exhaust all ternary guard / below / outside assignments on small joins."""
    checks = 0
    for q in range(2, 7):
        kids = [graph(2, [(0, 1)]), graph(2, [(1, 0)])] + [graph(1, [])]*(q-1)
        base = cycle(q+1)
        g, offsets = substitute(base, kids)
        for s in product(range(3), repeat=len(g)):
            active, occupied, partial, leave, enter = (set() for _ in range(5))
            local = True
            for i, h in enumerate(kids):
                live = {x for x in vertices(h) if s[offsets[i]+x]}
                below = {x for x in live if s[offsets[i]+x] == 1}
                local &= normal(h, live, below)
                if live:
                    active.add(i)
                if below:
                    occupied.add(i)
                if live - below:
                    partial.add(i)
                if any(h[x] & (live-below) for x in below):
                    leave.add(i)
                if any(h[x] & below for x in live-below):
                    enter.add(i)
            # Reachability by positive walks in the live quotient.
            path = [set(base[i] & active) if i in active else set() for i in vertices(base)]
            for i in active:
                for j in active:
                    if i in path[j]:
                        path[j].update(path[i])
            fwd = set().union(*(path[i] for i in occupied))
            back = {i for i in active if path[i] & occupied}
            verdict = local and not ((partial & fwd & back) | (leave & back) | (enter & fwd))
            assert verdict == normal(g, {i for i in vertices(g) if s[i]},
                                     {i for i in vertices(g) if s[i] == 1})
            checks += 1
    print("Guard profiles:", checks, "tri-partitions")


def check_maps():
    for q in range(2, 8):
        a = cycle(q+1)
        b = cycle(q+2)
        assert len(list(homomorphisms(b, b))) == len(b)
        assert uniform(b, q) < 1
        assert not list(homomorphisms(b, a))
        # Two petals of consecutive lengths, identified only at vertex zero.
        z = [0]+list(range(len(a), len(a)+len(b)-1))+[0]
        g = graph(len(a)+len(b)-1, edges(a)+list(zip(z, z[1:])))
        assert strong(g) and qfree(g, q)
        assert list(homomorphisms(g, g)) == [tuple(vertices(g))]
        assert game(g, q) < uniform(a, q)
        # Adding arbitrarily many clones with compatible exits preserves the value.
        tail = len(a)
        arcs = edges(a)
        for j in range(tail, tail+5):
            arcs.extend(((0, j), (j, 1), (j, 2)))
        ext = graph(tail+5, arcs)
        assert qfree(ext, q) and strong(ext) and game(ext, q) == 1
    print("Cores: 6 slack cycles, 6 rigid bouquets, 6 extensions")


def main():
    if not __debug__:
        raise RuntimeError("Use Python without -O so all certificate checks run.")
    start = monotonic_ns()
    check_width()
    check_rank()
    check_maps()
    check_logic()
    check_guards()
    rss_kib = getrusage(RUSAGE_SELF).ru_maxrss
    elapsed = monotonic_ns() - start
    assert rss_kib*1024 < 600_000_000
    assert elapsed < 60_000_000_000
    assert not list(Path(__file__).resolve().parent.rglob("__pycache__"))
    print("PASS", elapsed//1_000_000, "ms,", rss_kib, "KiB peak RSS, no __pycache__")


if __name__ == "__main__":
    main()
