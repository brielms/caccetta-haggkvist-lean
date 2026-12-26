#!/usr/bin/env python3
"""Exact finite checks for DATG 13. Standard library, no external data.

Column operations are fraction-free over Z with content removal, hence over Q.
The full filtered calculation knows nothing about intervals or substitutions.
"""
from collections import Counter, deque
from fractions import Fraction
from itertools import product
from math import comb, gcd
import resource
import sys

if not __debug__:
    raise RuntimeError("Assertions must be enabled")


def graph(n, edges):
    rows = [set() for _ in range(n)]
    for v, w in edges:
        assert v != w and 0 <= v < n and 0 <= w < n
        rows[v].add(w)
    return tuple(tuple(sorted(row)) for row in rows)


def interval(n, d=1):
    return graph(n, ((v, (v + i) % n) for v in range(n) for i in range(1, d + 1)))


def opposite(G):
    return graph(len(G), ((v, u) for u, row in enumerate(G) for v in row))


def lex(G, fibers):
    blocks = []
    edges = []
    n = 0
    for F in fibers:
        blocks.append(range(n, n + len(F)))
        edges.extend((n + v, n + w) for v, row in enumerate(F) for w in row)
        n += len(F)
    for i, row in enumerate(G):
        for j in row:
            edges.extend(product(blocks[i], blocks[j]))
    return graph(n, edges), tuple(i for i, block in enumerate(blocks) for _ in block)


def distances(G):
    result = []
    for x in range(len(G)):
        d = [None] * len(G)
        d[x] = 0
        queue = deque([x])
        while queue:
            v = queue.popleft()
            for w in G[v]:
                if d[w] is None:
                    d[w] = d[v] + 1
                    queue.append(w)
        result.append(tuple(d))
    return tuple(result)


def girth(G):
    D = distances(G)
    return min((1 + D[w][v] for v, row in enumerate(G) for w in row
                if D[w][v] is not None), default=None)


def add_scaled(col, other, factor):
    for i, a in other.items():
        v = col.get(i, 0) + factor * a
        if v:
            col[i] = v
        else:
            col.pop(i, None)


def pivot(col, basis):
    """Reduce in place. Highest row wins, respecting the length ordering."""
    while col:
        i = max(col)
        if i not in basis:
            basis[i] = col
            return i
        b = basis[i]
        g = gcd(col[i], b[i])
        u, v = b[i] // g, col[i] // g
        if u != 1:
            for j in col:
                col[j] *= u
        add_scaled(col, b, -v)
        if col and (abs(u) > 1 or abs(v) > 1):
            content = gcd(*col.values())
            if content > 1:
                for j in col:
                    col[j] //= content
    return None


def levels(D, L, roots=None, K=None):
    """Generate by degree, sorted by (length, vertex word) in each degree."""
    layer = [(0, (x,)) for x in (range(len(D)) if roots is None else roots)]
    steps = [[(w, a) for w, a in enumerate(row) if a] for row in D]
    for k in range(1 + min(L, L if K is None else K)):
        if not layer:
            break
        yield k, layer
        if k != L and k != K:
            layer = sorted((l + a, p + (w,)) for l, p in layer
                           for w, a in steps[p[-1]] if l + a <= L)


def faces(p, internal=False):
    for i in range(int(internal), len(p) - int(internal)):
        if 0 < i < len(p) - 1 and p[i-1] == p[i+1]:
            continue
        yield i, p[:i] + p[i+1:], (-1 if i % 2 else 1)


def magnitude(D, L, roots=None, K=None, blocks=None):
    """Endpoint MC and MH. K, when set, includes one extra boundary degree.

    With blocks, omit mergers of two runs (the external-length graded complex).
    """
    mc, mh = Counter(), Counter()
    old = {}
    for k, layer in levels(D, L, roots, None if K is None else K + 1):
        basis = {}
        for l, p in layer:
            key = (p[0], p[-1], k, l)
            mc[key] += 1
            mh[key] += 1
            col = {}
            for i, face, sign in faces(p, True):
                if blocks and blocks[p[i-1]] == blocks[p[i+1]] != blocks[p[i]]:
                    continue
                j, lf = old[face]
                if lf == l:
                    col[j] = col.get(j, 0) + sign
            if pivot({i: a for i, a in col.items() if a}, basis) is not None:
                mh[key] -= 1
                mh[p[0], p[-1], k-1, l] -= 1
        old = {p: (i, l) for i, (l, p) in enumerate(layer)}
    assert all(v >= 0 for v in mh.values())
    if K is not None:
        mh = Counter({key: v for key, v in mh.items() if key[2] <= K})
    return +mc, +mh


def total(H):
    out = Counter()
    for (_, _, k, l), a in H.items():
        out[k, l] += a
    return +out


def euler(H, L):
    c = [0] * (L + 1)
    for (k, l), a in H.items():
        c[l] += (-1)**k * a
    return c


def inverse_check(D, L, mc, mh):
    """Independently invert Z by row recursion, checking every endpoint."""
    n = len(D)
    for a in range(n):
        row = [[int(a == b) for b in range(n)]]
        for l in range(1, L + 1):
            row.append([-sum(row[l-D[u][b]][u] for u in range(n)
                             if D[u][b] and D[u][b] <= l) for b in range(n)])
        for l in range(L + 1):
            for b in range(n):
                for H in (mc, mh):
                    assert row[l][b] == sum((-1)**k * H[a, b, k, l]
                                             for k in range(l + 1))


def filtered(D, L):
    """Persistent reduction. Pair length differences are page numbers."""
    cells, pairs = Counter(), Counter()
    old, old_boundary, lengths, zero = {}, [], [], set()
    for k, layer in levels(D, L):
        boundary, basis, births = [], {}, set()
        for j, (l, p) in enumerate(layer):
            cells[k, l] += 1
            col = {}
            if k:
                for _, face, sign in faces(p):
                    i = old[face]
                    assert lengths[i] <= l
                    col[i] = col.get(i, 0) + sign
            col = {i: a for i, a in col.items() if a}
            square = {}
            for i, a in col.items():
                add_scaled(square, old_boundary[i], a)
            assert not square
            boundary.append(col)
            i = pivot(col.copy(), basis)
            if i is None:
                births.add(j)
            else:
                assert i in zero
                pairs[l - lengths[i], k, l] += 1
        old = {p: i for i, (_, p) in enumerate(layer)}
        old_boundary, lengths, zero = boundary, [l for l, _ in layer], births
    return cells, pairs


def pages(cells, pairs, L):
    """Full pages for the subcomplex F_L, through stabilization."""
    E = cells.copy()
    yield +E
    for r in range(L + 1):
        for (s, k, l), m in pairs.items():
            if r == s:
                E[k, l] -= m
                E[k-1, l-r] -= m
        assert all(v >= 0 for v in E.values())
        yield +E


def interval_series(n, d, L):
    """Positive binomial form, independent of the boundary reductions."""
    a, r = divmod(n-1, d)
    b, c = d-r, d-1
    result = Counter()
    for m in range(L // (a+1) + 1):
        for j in range(L - (a+1)*m + 1):
            for i in range(min(j, m) + 1):
                f = comb(j, i) * c**(j-i)
                if i < j:
                    f += comb(j-1, i) * c**(j-i-1)
                result[2*m+j, (a+1)*m+j] += (
                    n * comb(m, i) * b**(m-i) * (d*(b-1))**i * f)
    return +result


def check_pages(G, L, q=None, expected=None):
    D = distances(G)
    mc, mh = magnitude(D, L)
    inverse_check(D, L, mc, mh)
    cells, pairs = filtered(D, L)
    E = list(pages(cells, pairs, L))
    assert cells == total(mc) and E[1] == total(mh)
    if expected is not None:
        assert E[1] == expected
    if q is not None:
        h = q + 1
        # Start at the bottom of each d1 strand. The remaining incoming
        # rank at a target is the outgoing rank of its unique possible source.
        for (k, l), dim in E[1].items():
            if l < L:
                survive = int((k % 2) + (k // 2)*h == l)
                assert dim - survive - pairs[1, k, l] == pairs[1, k+1, l+1]
        # Incoming differentials up to page r-1 need at most l+r-1.
        for r in range(2, L+2):
            safe = L-r+1
            want = Counter({(0, 0): 1})
            if r <= q:
                for m in range(L // h + 1):
                    for j in (0, 1):
                        want[2*m+j, h*m+j] = 1
            assert {u: v for u, v in E[r].items() if u[1] <= safe} == {
                u: v for u, v in want.items() if u[1] <= safe}
        higher = {(r, k, l): v for (r, k, l), v in pairs.items() if r >= 2}
        assert higher == {(q, 2*m, m*h): 1 for m in range(1, L // h + 1)}
    print(f"  n={len(G):2d}  L={L:2d}  cells={sum(cells.values()):6d}  "
          f"Euler={euler(E[1], L)}  "
          f"higher={sorted((r, k, l, m) for (r,k,l),m in pairs.items() if r >= 2)}")
    return E, pairs, mh


def mul(A, B, L):
    C = Counter()
    for (i, l), a in A.items():
        for (j, m), b in B.items():
            if l+m <= L:
                C[i+j, l+m] += a*b
    return +C


def decoration(G, fibers, L):
    """Expand the tensor formula using only the base and capped fibers."""
    DG = distances(G)
    n = len(G)
    _, H = magnitude(DG, L)
    B = [[Counter() for _ in G] for _ in G]
    for (i, j, k, l), a in H.items():
        B[i][j][k, l] += a
    one = Counter({(0, 0): 1})
    R = []
    for i, F in enumerate(fibers):
        cap = min((1 + DG[v][i] for v in G[i] if DG[v][i] is not None),
                  default=None)
        D = distances(F)
        if cap:
            D = tuple(tuple(min(a, cap) if a is not None else cap for a in row)
                      for row in D)
        R.append(total(magnitude(D, L)[1]) - one)
    answer = total(H)
    suffix = [sum(row, Counter()) for row in B]
    row = [mul(sum((B[i][j] for i in range(n)), Counter()), R[j], L)
           for j in range(n)]
    for _ in range(L+1):
        if not any(row):
            break
        for i in range(n):
            answer.update(mul(row[i], suffix[i], L))
        row = [mul(sum((mul(row[i], B[i][j] - (one if i == j else Counter()), L)
                        for i in range(n)), Counter()), R[j], L) for j in range(n)]
    assert not any(row)
    return answer


def transfer_block(words, blocks):
    """Compute (20) on one fixed (length, start, end) using rational splittings."""
    index = {p: i for i, p in enumerate(words)}
    d0, delta = [], []
    for p in words:
        base, merge = {}, {}
        for i, f, sign in faces(p, True):
            if f in index:
                col = merge if blocks[p[i-1]] == blocks[p[i+1]] != blocks[p[i]] else base
                col[index[f]] = Fraction(sign)
        d0.append(base)
        delta.append(merge)

    def apply(matrix, v):
        result = {}
        for j, c in v.items():
            add_scaled(result, matrix[j], c)
        return result

    # Triangular basis: normalized boundaries, chosen lifts and other cycles.
    bd, lift, cycles, change = {}, {}, {}, {}
    for j, boundary in enumerate(d0):
        x, v = boundary.copy(), {j: Fraction(1)}
        while x and max(x) in bd:
            p = max(x)
            a = x[p]
            add_scaled(x, bd[p], -a)
            add_scaled(v, lift[p], -a)
        if x:
            p = max(x)
            a = x[p]
            bd[p] = {i: b/a for i, b in x.items()}
            lift[p] = {i: b/a for i, b in v.items()}
            change[j] = lift[p]
        else:
            cycles[j] = v
            change[j] = v
    assert bd.keys() <= cycles.keys()
    change.update(bd)
    keep = sorted(cycles.keys() - bd.keys())

    def project(v):
        pi, h = {}, {}
        while v:
            i = max(v)
            c = v[i] / change[i][i]
            add_scaled(v, change[i], -c)
            if i in bd:
                add_scaled(h, lift[i], c)
            elif i in cycles:
                pi[i] = c
        return pi, h

    reduced = {}
    for j in keep:
        x = apply(delta, cycles[j])
        reduced[j] = {}
        for _ in range(len(words)+1):
            if not x:
                break
            term, lifted = project(x)
            add_scaled(reduced[j], term, 1)
            x = apply(delta, {i: -c for i, c in lifted.items()})
        assert not x
    for v in reduced.values():
        assert not apply(reduced, v)
    ranks = {}
    dims = Counter(len(words[j])-1 for j in keep)
    for j in keep:
        v = reduced[j].copy()
        while v and max(v) in ranks:
            i = max(v)
            add_scaled(v, ranks[i], -v[i]/ranks[i][i])
        if v:
            ranks[max(v)] = v
            k = len(words[j])-1
            dims[k] -= 1
            dims[k-1] -= 1
    return +dims


def transfer(D, L, blocks):
    result = Counter()
    for start in range(len(D)):
        buckets = {}
        for _, layer in levels(D, L, [start]):
            for l, p in layer:
                buckets.setdefault((l, p[-1]), []).append(p)
        for (l, _), words in buckets.items():
            for k, dim in transfer_block(words, blocks).items():
                result[k, l] += dim
    return result


def check_decoration(G, fibers, L, merges):
    X, blocks = lex(G, fibers)
    D = distances(X)
    predicted = decoration(G, fibers, L)
    split = total(magnitude(D, L, blocks=blocks)[1])
    assert split == predicted
    mc, mh = magnitude(D, L)
    inverse_check(D, L, mc, mh)
    actual = total(mh)
    if merges:
        assert transfer(D, L, blocks) == actual
    assert all(actual[u] <= split[u] for u in actual)
    assert (split != actual) == merges
    assert euler(actual, L) == euler(split, L)
    print(f"  n={len(X)}  L={L}  split-minus-actual={sorted((split-actual).items())}")


def compare_families(q):
    h = q + 1
    base = interval(h)
    X, _ = lex(base, [interval(h)]*h)
    Y = interval(h*h, h+1)
    assert len(X) == len(Y) and girth(X) == girth(Y) == h
    # Both graphs are vertex transitive. Degree 3 supplies all boundaries here.
    results = []
    for G in (Y, X):
        _, H = magnitude(distances(G), h, roots=[0], K=2)
        assert total(H)[2, h] == h+1
        assert all(k == l or (k, l) == (2, h) for k, l in total(H))
        results.append(H[0, 0, 2, h])
    assert results == [1, 2]
    # The reversed-edge fiber need not be vertex transitive. Sum all starts
    # in one base block, using cyclic symmetry of the base only.
    s = max(4, h)
    path = graph(s, [(i, i+1) for i in range(s-1)] + [(0, s-1)])
    L = s-1
    dims = []
    for F in (interval(s), path):
        Z, _ = lex(base, [F]*h)
        _, H = magnitude(distances(Z), L, roots=range(s), K=2)
        dims.append(h * total(H)[2, L])
    assert dims[1]-dims[0] == (-5 if h == 3 else 1)*h
    print(f"  q={q}  MH(2,{h}) per start={h+1}  rooted={results}  "
          f"reversal at length {L}={dims}")


def return_check(G, x, L):
    """Independent interior-word calculation for the return subquotient."""
    D = distances(G)
    _, H = magnitude(D, L, roots=[x])
    g = min(D[x][v]+D[v][x] for v in range(len(G))
            if v != x and D[x][v] and D[v][x])
    answer, previous = Counter(), {}
    for k, layer in levels(D, L, [x]):
        if k < 2:
            continue
        words = [(l, p[1:-1]) for l, p in layer
                 if p[-1] == x and x not in p[1:-1]]
        basis = {}
        for l, word in words:
            answer[k, l] += 1
            col = {}
            if k > 2:
                for _, face, sign in faces(word):
                    j, lf = previous[face]
                    if lf == l:
                        col[j] = col.get(j, 0) + sign
            if pivot({i: a for i, a in col.items() if a}, basis) is not None:
                answer[k, l] -= 1
                answer[k-1, l] -= 1
        previous = {w: (j, l) for j, (l, w) in enumerate(words)}
    for l in range(1, min(2*g, L+1)):
        for k in range(2, l+1):
            assert H[x, x, k, l] == answer[k, l]
    return +answer, Counter({(k, l): a for (_, z, k, l), a in H.items()
                            if z == x and l})


def disjoint_rows(G, q, root):
    """Recursive certificate in the unique two-geodesic theorem."""
    chosen = [root]
    while len(chosen) < q:
        S = set(G[chosen[-1]])
        sinks = [u for u in sorted(S) if S.isdisjoint(G[u])]
        if sinks:
            chosen.append(sinks[0])
            continue
        # Find a terminal strong component by minimizing the reachability set.
        def reachable(u):
            T, stack = {u}, [u]
            while stack:
                for v in G[stack.pop()]:
                    if v in S and v not in T:
                        T.add(v)
                        stack.append(v)
            return sorted(T)
        T = min((reachable(u) for u in sorted(S)), key=len)
        assert 1 < len(T) < len(G)
        H = graph(len(T), ((i, T.index(v)) for i, u in enumerate(T)
                           for v in G[u] if v in T))
        return [T[i] for i in disjoint_rows(H, q, 0)]
    return chosen


def check_certificate(G, q):
    assert all(G) and girth(G) > q
    D = distances(G)
    _, H = magnitude(D, q)
    assert all(k == l and (k != 2 or v in G[u]) for u, v, k, l in H)
    # Check the full Boolean-cut dimension formula.
    paths = [(u,) for u in range(len(G))]
    for k in range(q+1):
        assert Counter((p[0], p[-1]) for p in paths) == Counter(
            {(a, b): m for (a, b, j, _), m in H.items() if k == j})
        paths = [p+(w,) for p in paths for w in G[p[-1]]
                 if k == 0 or w in G[p[-2]]]
    for x in range(len(G)):
        rows = disjoint_rows(G, q, x)
        targets = [v for u in rows for v in G[u]]
        assert len(set(rows)) == q and x not in targets
        assert len(set(targets)) == len(targets)
        w = [Fraction((j*x+2*j+1) % 7, j+2) for j in range(len(G))]
        w[x] = max(w)
        assert sum(w[i] + q*sum(w[v] for v in G[i]) for i in rows) <= q*sum(w)


def check_persistent_arcs(G, q, cycle=None, survives=False):
    """Independently span differences of arc realizations through level q."""
    assert girth(G) is None or girth(G) > q
    _, pairs = filtered(distances(G), q)
    paths = [(x,) for x in range(len(G))]
    basis, first = {}, {}
    for l in range(1, q+1):
        paths = [p+(v,) for p in paths for v in G[p[-1]]]
        before = len(basis)
        for p in paths:
            assert len(set(p)) == len(p)
            arcs = dict.fromkeys(zip(p, p[1:]), 1)
            key = p[0], p[-1]
            if key not in first:
                first[key] = arcs
            else:
                add_scaled(arcs, first[key], -1)
                pivot(arcs, basis)
        if l >= 2:
            assert len(basis)-before == pairs[l-1, 2, l]
    if cycle is not None:
        # A first-return fan has exactly one leading triangle, while its
        # boundary is the arc cycle. Test that cycle modulo the actual B_q.
        D = distances(G)
        assert cycle[0] == cycle[-1] and len(cycle) == q+2
        boundary = {}
        for i in range(1, q+1):
            p = (cycle[0], cycle[i], cycle[i+1])
            assert D[p[0]][p[1]] == i and D[p[1]][p[2]] == 1
            for _, face, sign in faces(p):
                add_scaled(boundary, {face: sign}, 1)
        assert boundary == dict.fromkeys(zip(cycle, cycle[1:]), 1)
        assert (pivot(boundary, basis) is not None) == survives


def main():
    print("Filtered reductions (higher entries are page, source k, source length, rank)")
    for n, d, L in [(5, 2, 7), (11, 2, 7), (6, 1, 12), (13, 2, 8),
                    (8, 3, 6), (9, 3, 5), (6, 4, 5), (5, 4, 4)]:
        a = (n-1) // d
        E, pairs, _ = check_pages(interval(n, d), L, a if a >= 2 else None,
                                  interval_series(n, d, L))
        if a == 1:
            assert all(s <= 1 for s, _, _ in pairs)
            assert {u: m for u, m in E[2].items() if u[1] < L} == {(0, 0): 1}
    X, _ = lex(interval(3), [interval(3)]*3)
    check_pages(X, 5, 2, interval_series(9, 4, 5))
    print("Substitution, including the external-length graded approximation")
    check_decoration(interval(3), [interval(3)]*3, 5, False)
    check_decoration(graph(3, [(0, 1), (1, 2), (0, 2)]),
                     [interval(3), graph(2, []), graph(2, [(1, 0)])], 5, False)
    check_decoration(interval(3), [graph(2, []), interval(3), graph(1, [])], 6, True)
    print("Tight pair and Hodge-isospectral pair")
    for q in range(2, 8):
        compare_families(q)
    print("Rooted return subquotient")
    for G, L in [(interval(5, 2), 6), (X, 4), (interval(3), 6)]:
        R, H = return_check(G, 0, L)
        print(f"  n={len(G)}  L={L}  return={sorted(R.items())}  loop={sorted(H.items())}")
    assert H[4, 6] == 1 and R[4, 6] == 0
    print("Short concentration, weighted certificates and blind spots")
    for q in range(2, 9):
        h = q+1
        cone = graph(h+1, [(i, (i+1) % h) for i in range(h)] +
                     [(h, i) for i in range(h)])
        check_certificate(cone, q)
        check_persistent_arcs(cone, q, list(range(h)) + [0])
        bypass = graph(h, [(i, i+1) for i in range(q)] + [(0, q)])
        check_persistent_arcs(bypass, q)
        _, H = magnitude(distances(bypass), q)
        assert H[0, q, 2, q] == 1
    G = interval(11, 2)
    check_persistent_arcs(G, 5, [0, 2, 4, 6, 8, 10, 0], True)
    Z = graph(12, [(i, v) for i, row in enumerate(G) for v in row] +
              [(0, 11)] + [(11, v) for v in G[0]])
    assert girth(Z) == 6 and (min(map(len, Z)), min(map(len, opposite(Z)))) == (2, 1)
    assert filtered(distances(Z), 5) == filtered(distances(opposite(Z)), 5)
    rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    peak = rss if sys.platform == "darwin" else rss * 1024
    assert peak < 600_000_000
    print(f"PASS  peak RSS {peak} bytes")


if __name__ == "__main__":
    main()
