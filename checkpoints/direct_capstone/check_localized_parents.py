"""Replay localization on maximal supports and the distinction between boundary and nullity."""

from random import Random

import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_flow

from check_completed_pivots import PRIME, SEVEN, check_support, complete, distances
from check_cyclic_overlap import bits, members, neighborhood_ranks
from check_cyclic_pivots import bit_rows
from check_neighborhood_weights import circulant, matrix, substitute
from check_separator_transport import NINE


def join_controls(a):
    check_support(a, 3, prime=False)
    n, r = len(a), int(min(a.sum(axis=1)))
    full = (1 << n)-1
    out, inc = bit_rows(a), bit_rows(a.T)
    closed, rank, _ = neighborhood_ranks(a, r)
    count = 0
    for p in range(1, full+1):
        roots = list(members(p))
        u, common = 0, full
        for i in roots:
            u |= out[i]
            common &= inc[i] | (1 << i)
        w = full ^ closed[u]
        assert w == common and (w & p).bit_count() <= 1 and not (w & u)
        t = closed[u] & ~u
        for y in members(w):
            assert p & ~(out[y] | (1 << y)) == 0
            assert not inc[y] & (u | (t & p))
        # The exact closed-upstream quota of each full child.
        for i in roots:
            s = out[i]
            h = r-(closed[s] & ~s).bit_count()
            assert h == r+s.bit_count()+inc[i].bit_count()+1-n
            assert h <= s.bit_count()-rank[s]
        count += 1
    return count


def boundary_controls():
    # Strict outdegree slack at the same n and r. Adding an arc preserves
    # every proper boundary inequality of the original circle.
    a = circulant(9, 3)
    a[0, 4] = 1
    closed, rank, _ = neighborhood_ranks(a, 3)
    full = (1 << len(a))-1
    assert closed[1].bit_count() == 5 and rank[1] == 1 and rank[full] == 6
    assert all(3*(s.bit_count()-rank[s]) <= s.bit_count()-1 for s in range(1, full))
    c4 = circulant(4, 1)
    a = substitute(c4, [c4]*4)
    closed, rank, _ = neighborhood_ranks(a, 5)
    out = bit_rows(a)
    for parents in ((4, 5), (4, 6)):
        u = out[parents[0]] | out[parents[1]]
        assert (u.bit_count()-rank[u]) == 1
        assert 5-(closed[u] & ~u).bit_count() == (0 if parents == (4, 5) else -1)
        assert all(s.bit_count()-rank[s] >= 1 for s in (out[p] for p in parents))
        assert not (closed[u] & 1)
    return a


def low_anchor_control(k):
    # Alternate two fibers with only internal high successors and two
    # fibers with a full high successor fiber. Keep all rows regular.
    d = 4*k+1
    inner = circulant(3*k+1, k)
    c4 = circulant(4, 1)
    fiber = substitute(c4, [inner]*4)
    m, r = len(fiber), 4*d
    a = substitute(c4, [fiber]*4)
    for j in range(4):
        for x in range(m):
            tail = j*m+x
            if j % 2 == 0:
                head = (j+1)*m+x
            else:
                pos = x % len(inner)
                head = j*m+(x-pos)+(pos+1) % len(inner)
            assert a[tail, head]
            a[tail, head] = 0
    out, inc = a.sum(axis=1), a.sum(axis=0)
    high, quota = inc >= r, np.maximum(inc-r+1, 0)
    local = a@quota
    assert len(a) == 3*r+4 and np.all(out == r)
    assert np.all(inc[high] == r+1) and np.all(inc[~high] == r-1)
    assert np.all(local[high] == 2*d) and np.all(local[~high] == 2*m)
    assert not np.any((a@a)*a.T) and not np.any(a*a.T)
    for root in np.flatnonzero(high):
        j = root//m
        own_sub = (root % m)//len(inner)
        labels = [np.arange((j+offset) % 4*m, ((j+offset) % 4+1)*m) for offset in (1, 2)]
        sub_start = j*m+(own_sub+1) % 4*len(inner)
        labels.append(np.arange(sub_start, sub_start+len(inner)))
        quotas = []
        for s in labels:
            assert root not in s and not np.any(a[s, root])
            exterior = np.any(a[s], axis=0)
            exterior[s] = False
            quotas.append(r-int(exterior.sum()))
        assert quotas == [d-1, d-1, k-1]
        assert sum(quotas) >= local[root]
        # This high parent's own quota is funded on its real successors.
        succ = np.flatnonzero(a[root] & (np.arange(len(a))//m == (j+1) % 4))
        ext = np.any(a[succ], axis=0)
        ext[succ] = False
        assert r-int(ext.sum()) == d-2 >= quota[root]
    # The two vertex types are orbits: inner rotations and simultaneous
    # fiber shifts preserve the matching deleted at the outer joins.
    exact = []
    for i in (0, m):
        outside = a[:, i] == 0
        outside[i] = False
        exact.append(restricted_nullity(a, bits(np.flatnonzero(outside)), r))
    assert k != 3 or exact == [28, 28]
    return dict(n=len(a), r=r, high_score=2*d, certified_nullity=2*d+k-3,
                low_score=2*m, exact_high_low_nullities=exact)


def restricted_nullity(a, vertices, r):
    # Add x iff every subset of the trial basis containing x expands by r.
    # Subsets avoiding x were certified by the previous iteration.
    n = len(a)
    source, sink = 2*n, 2*n+1
    graph = np.zeros((2*n+2, 2*n+2), dtype=np.int64)
    graph[:n, n:2*n] = 10*n*(a+np.eye(n, dtype=int))
    graph[n:2*n, sink] = 1
    size = 0
    for x in members(vertices):
        graph[source, x] = 10*n
        trial = maximum_flow(csr_matrix(graph), source, sink).flow_value
        keep = trial >= size+1+r
        graph[source, x] = int(keep)
        size += int(keep)
    return vertices.bit_count()-size


def radius_data(a, q, i, r):
    dist = distances(a)
    layers = [bits(np.flatnonzero(dist[i] == t)) for t in range(1, q)]
    rows, inc = bit_rows(a), bit_rows(a.T)
    full = (1 << len(a))-1
    u = back = cumulative = separate = 0
    for layer, nxt in zip(layers, layers[1:]):
        heads = 0
        for x in members(layer):
            heads |= rows[x]
        assert heads & ~(u | layer) == nxt
        back += (heads & u).bit_count()
        separate += r-(heads & ~layer).bit_count()
        cumulative += r-nxt.bit_count()
        u |= layer
    assert (u | layers[-1]) == full ^ (inc[i] | (1 << i))
    k = (q-2)*r+rows[i].bit_count()+inc[i].bit_count()+1-len(a)
    nu = restricted_nullity(a, u, r)
    assert k == cumulative and nu >= separate and k-nu == back-(nu-separate)
    return k, nu, back, [s.bit_count() for s in layers]


def repeated_radii(q, r):
    m = q*r+1
    i = m
    chain = list(range(i+1, i+q-1))
    n = m+q-1+(q-1)*(r-1)
    bank = list(range(i+q-1, n))
    a = np.zeros((n, n), dtype=int)
    a[:m, :m] = circulant(m, r)
    a[i, :m], a[0, chain[0]], a[chain[-1], bank], a[bank, i] = 1, 1, 1, 1
    for x, y in zip(chain, chain[1:]):
        a[x, y] = 1
    rng = Random(0)
    for x in bank+chain[:-1]:
        a[x, rng.sample(range(1, r+1), r-1)] = 1
    a = complete(a, q, Random(912))
    check_support(a, q, prime=False)
    k, nu, back, layers = radius_data(a, q, i, r)
    assert min(a.sum(1)) >= r and layers == [m]+[1]*(q-2)
    assert k == int(a[:, i].sum())-r+1 == (q-2)*(r-1) and nu == r-1
    return dict(q=q, n=n, quota=k, nullity=nu, backward_heads=back)


if __name__ == "__main__":
    cantor = boundary_controls()
    print("maximal parent families", sum(join_controls(a) for a in
          (matrix(SEVEN), matrix(NINE), matrix(PRIME), cantor)))
    print(low_anchor_control(3))
    for q in (3, 4, 5):
        for a in (circulant(2*q+1, 2), substitute(circulant(q+1, 1), [circulant(q+1, 1)]*(q+1))):
            check_support(a, q, prime=False)
            k, nu, back, _ = radius_data(a, q, 0, int(a[0].sum()))
            assert k == 0 and (back > 0) == (q > 3 and len(a) == (q+1)**2)
        print(repeated_radii(q, 3))
