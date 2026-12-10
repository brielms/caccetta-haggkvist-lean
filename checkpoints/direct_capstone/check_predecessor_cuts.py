"""Exact predecessor-union, hereditary peeling and localized-separator controls."""

from functools import cache
from itertools import combinations
from math import comb

import numpy as np
import networkx as nx
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_flow

from check_completed_pivots import distances
from check_cyclic_overlap import members
from check_cyclic_pivots import bank_data, bit_rows, prime_by_distinguishers
from check_neighborhood_weights import circulant, matrix, substitute


def subsets(mask):
    s = mask
    while True:
        yield s
        if not s:
            break
        s = (s-1) & mask


def union_rows(rows, mask):
    result = 0
    for i in members(mask):
        result |= rows[i]
    return result


def column_data(f, g, middle, baseline):
    """Incoming columns, their closed middle predecessors and signed demands."""
    columns = bit_rows(g.T)
    mandatory = bit_rows((g + middle@g > 0).T)
    costs = (f@g > 0).sum(axis=0) + np.array([p.bit_count() for p in mandatory])
    return columns, mandatory, [int(c)-baseline for c in costs]


def peeling_cost(columns, mandatory, demands, middle_size):
    m = len(columns)
    middle = (1 << middle_size)-1

    @cache
    def price(s):
        if not s:
            return 0
        size = s.bit_count()
        cap = (size-1)//3
        best = float("inf")
        for b in members(s):
            rest = s ^ (1 << b)
            for extra in subsets(middle ^ mandatory[b]):
                count = extra.bit_count()
                if demands[b]+count > m-size+cap:
                    continue
                paid = max(0, count-max(0, -demands[b]))
                eligible = sum(not (columns[c] & ~(mandatory[b] | extra))
                               for c in members(rest))
                holes = max(0, size-1-cap-eligible)
                best = min(best, paid+holes+price(rest))
        return best

    return price((1 << m)-1)


def tight_controls():
    c4 = circulant(4, 1)
    depth2 = substitute(c4, [c4]*4)
    hybrid = substitute(circulant(7, 2), [c4]*7)
    results = []
    for a in (circulant(13, 4), depth2, substitute(c4, [depth2]*4), hybrid):
        inherited = 0
        for root in range(len(a)):
            _, b, z, f, g, zz, bb, _ = bank_data(a, root)
            p, m, c = column_data(f, g, zz, 1+len(z))
            inc = bit_rows(bb.T)
            for j in range(len(b)):
                new = union_rows(p, inc[j]) & ~m[j]
                assert c[j]+new.bit_count() == bb[j].sum()
                inherited += new.bit_count()
        results.append((len(a), inherited))
    return results


def five_columns():
    # F and G are rectangular; their row masks use their own target labels.
    aa = matrix([2, 20, 8, 1, 8]).astype(int)
    zz = matrix([0, 24, 2, 48, 1, 20]).astype(int)
    f = np.array([[mask >> j & 1 for j in range(6)] for mask in (43, 42, 46, 58, 46)])
    g = np.array([[mask >> j & 1 for j in range(5)] for mask in (17, 7, 15, 7, 27, 7)])
    assert all(not np.any((a@a)*a.T) and not np.any(a*a.T) for a in (aa, zz))
    assert np.all(aa.sum(1)+f.sum(1) == 5)
    required = np.maximum(0, (f+aa@f+f@zz > 0).sum(0)-zz.sum(1))
    assert required.tolist() == g.sum(1).tolist() == [2, 3, 4, 3, 4, 3]
    p, m, demands = column_data(f, g, zz, 7)
    assert p == [63, 62, 46, 20, 17] and m == [63, 62, 46, 62, 59]
    assert demands == [4, 3, 2, 1, 0] and p[0] & ~m[1] == 1
    assert sum(demands) == comb(5, 2)
    assert all(sum(demands[i] for i in members(s)) <= 10-comb(5-s.bit_count(), 2)
               for s in range(32))
    # On the zero-hole budget enumerate every tournament. Proper subgraphs of
    # the unique passing old orientation have sinks in reverse numerical order.
    pairs = list(combinations(range(5), 2))
    old = new = 0
    for mask in range(1 << len(pairs)):
        out = [0]*5
        inc = [0]*5
        for k, (i, j) in enumerate(pairs):
            if mask >> k & 1:
                i, j = j, i
            out[i] |= 1 << j
            inc[j] |= 1 << i
        if all(o.bit_count() >= l for o, l in zip(out, demands)):
            old += 1
            assert mask == 0
            new += all(out[i].bit_count() >= demands[i]+(union_rows(p, inc[i]) & ~m[i]).bit_count()
                       for i in range(5))
    assert (old, new) == (1, 0)
    return dict(old_orientations=old, full_orientations=new, hereditary_price=peeling_cost(p, m, demands, 6))


JOIN_ROWS = (130816, 433921, 290689, 233221, 240449, 30477, 355105, 317201, 261632,
             523264, 116817920, 116477952, 116556800, 116721664, 83006464, 116793344,
             116413440, 133439488, 133695488, 511, 34078974, 72876154, 43516028,
             35127518, 67633279, 17301758, 5243134)


def proper_boundary_minimum(a):
    """Exact minimum of 3|N+[S]|-2|S| over nonempty proper S, using 2(n-1) cuts."""
    n = len(a)
    source, sink = 2*n, 2*n+1
    network = np.zeros((2*n+2, 2*n+2), dtype=np.int64)
    network[source, :n] = 2
    network[n:2*n, sink] = 3
    network[:n, n:2*n] = 10*n*(a+np.eye(n, dtype=int))
    values = []
    for v in range(1, n):
        for inside, outside in ((0, v), (v, 0)):
            edges = network.copy()
            edges[source, inside] += 10*n
            edges[outside, sink] += 10*n
            values.append(maximum_flow(csr_matrix(edges), source, sink).flow_value-2*n)
    return min(values)


def matching_controls():
    from check_cyclic_overlap import neighborhood_ranks
    from check_completed_pivots import SEVEN

    total = 0
    for a in (matrix(SEVEN).astype(int), circulant(10, 3)):
        n, r = len(a), int(min(a.sum(1)))
        out, inc = bit_rows(a), bit_rows(a.T)
        closed, rank, _ = neighborhood_ranks(a, r)
        full = (1 << n)-1
        for parents in range(1, full):
            u0 = union_rows(out, parents)
            w = full ^ closed[u0]
            if not w:
                continue
            t = union_rows(inc, w) & ~w
            d = u0.bit_count()-rank[u0]
            zeta = d-r+(closed[u0] & ~u0).bit_count()
            for basis in subsets(u0):
                if basis.bit_count() != rank[u0] or rank[basis] != rank[u0]:
                    continue
                paid_roots = u0 ^ basis
                mid = list(members(t))
                graph = nx.Graph()
                graph.add_nodes_from(mid)
                for h in mid:
                    graph.add_edges_from((h, x) for x in members(inc[h] & basis))
                matched = nx.bipartite.maximum_matching(graph, top_nodes=mid)
                missed = sum(1 << h for h in mid if h not in matched)
                assert missed.bit_count() <= zeta
                for y in members(w):
                    pw = t & inc[y]
                    inherited = union_rows(inc, inc[y] & w) & t
                    bw = ((union_rows(inc, pw) & t | inherited) & ~pw).bit_count()
                    aw = (union_rows(inc, pw) & paid_roots).bit_count()
                    mw = (w & ~(out[y] | inc[y] | (1 << y))).bit_count()
                    rhs = 1+3*r-n+2*(inc[y].bit_count()-r)+mw+aw+bw-(pw & missed).bit_count()
                    assert (w & inc[y]).bit_count() >= rhs
                total += 1
    return total


def maximal_anchor_controls():
    from check_cyclic_overlap import neighborhood_ranks
    from check_completed_pivots import PRIME, SEVEN
    from check_separator_transport import NINE

    count = 0
    for a in (matrix(SEVEN), matrix(NINE), matrix(PRIME), circulant(10, 3)):
        n, r = len(a), int(min(a.sum(1)))
        full = (1 << n)-1
        out, inc = bit_rows(a), bit_rows(a.T)
        closed, rank, _ = neighborhood_ranks(a, r)
        for v, p in enumerate(out):
            if any(other != p and (other & p) == p for other in out):
                continue
            u = union_rows(out, p)
            w = full ^ closed[u]
            t = union_rows(inc, w) & ~w
            source = sum(1 << i for i in members(p) if not (inc[i] & p))
            z = full ^ (p | inc[v] | (1 << v))
            assert w & ~p == 1 << v and w.bit_count() in (1, 2)
            assert t == inc[v] and u == z | (p & ~source)
            h = r-(closed[u] & ~u).bit_count()
            assert h == r-inc[v].bit_count()-source.bit_count()+w.bit_count()-1
            remaining = p & ~source
            assert p.bit_count()-rank[p] == remaining.bit_count()-rank[remaining]
            d = u.bit_count()-rank[u]
            best = max(((u ^ basis) & z).bit_count() for basis in subsets(u)
                       if basis.bit_count() == rank[u] and rank[basis] == rank[u])
            assert best == d-(remaining.bit_count()-rank[remaining])
            assert d-h >= 1+3*r-n+2*(inc[v].bit_count()-r)+best
            count += 1
    return count


def localized_control():
    from check_localized_parents import restricted_nullity

    a = matrix(JOIN_ROWS).astype(int)
    n, r = 27, 9
    u, t, w = list(range(9, 19)), list(range(19, 27)), list(range(9))
    p, j = 8, 9
    masks = [sum(1 << i for i in block) for block in (u, t, w)]
    um, tm, wm = masks
    full = (1 << n)-1
    inc = bit_rows(a.T)
    assert np.all(a.sum(1) == r) and not np.any(a*a.T) and not np.any(np.diag(a))
    assert prime_by_distinguishers(a) and distances(a).max() < n
    assert [a[:, i].sum() for i in (0, p, j)] == [9, 9, 9]
    assert a[0] @ np.maximum(0, a.sum(0)-r+1) == 12
    assert restricted_nullity(a, full ^ (inc[0] | 1), r) == 1
    assert JOIN_ROWS[p] | JOIN_ROWS[j] == um and (inc[p] | (1 << p)) & (inc[j] | (1 << j)) == wm
    for root in (0, p, j):
        assert JOIN_ROWS[root] | union_rows(JOIN_ROWS, JOIN_ROWS[root]) == full ^ (inc[root] | (1 << root))
        assert inc[root] | union_rows(inc, inc[root]) == full ^ (JOIN_ROWS[root] | (1 << root))
    assert um | union_rows(JOIN_ROWS, um) == um | tm
    assert a[0, p] and a[0, j] and not (inc[0] & um)
    pair = (1 << p) | (1 << j)
    assert all((JOIN_ROWS[i] & pair) == pair for i in w[:-1])
    assert not a[np.ix_(u, w)].any() and not a[np.ix_([p, j], t)].any()
    assert proper_boundary_minimum(a) == 3*r+1
    common = JOIN_ROWS[p] & JOIN_ROWS[j]
    def deficiency(s):
        return r-(union_rows(JOIN_ROWS, s) & ~s).bit_count()
    for s in subsets(um):
        if s:
            h = deficiency(s)
            assert h <= 1 and (h <= 0 or s & (1 << 10))
    assert all(deficiency(s) == 1 for s in (common, JOIN_ROWS[p], JOIN_ROWS[j], um))
    # Every proper two-block union has hereditary CH in both directions.
    for bank in (um | tm, tm | wm, wm | um):
        for s in subsets(bank):
            if s:
                for rel in (JOIN_ROWS, inc):
                    assert 3*min((rel[i] & s).bit_count() for i in members(s)) <= s.bit_count()-1
    triangles = [(i, j, k) for i, j, k in combinations(range(n), 3)
                 if (a[i, j] and a[j, k] and a[k, i]) or (a[i, k] and a[k, j] and a[j, i])]
    assert len(triangles) == 191
    assert all(all(set(v) & set(bank) for bank in (u, t, w)) and not set(v) & {0, p, j}
               for v in triangles)
    f, g, zz = a[np.ix_(u, t)], a[np.ix_(t, w)], a[np.ix_(t, t)]
    assert np.all(f.sum(0) > 0) and np.all(g.sum(1) > 0)
    _, _, demands = column_data(f, g, zz, len(u)+len(t)-r)
    assert demands == [0]+[8]*7+[-1] and sum(max(0, l) for l in demands) == 56
    assert comb(len(w), 2) == 36
    return dict(proper_boundary_sets=full-1, triangles=len(triangles), required_pairs=56, available_pairs=36)


if __name__ == "__main__":
    print("tight orders and inherited head counts", tight_controls())
    print("five columns", five_columns())
    print("exterior matchings and basis choices", matching_controls())
    print("inclusion-maximal anchors", maximal_anchor_controls())
    print("complete join at n=3r", localized_control())
