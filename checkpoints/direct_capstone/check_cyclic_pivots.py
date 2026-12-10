"""Replay the rooted bank obstruction, collective cuts and partial-parent bounds."""

from itertools import combinations
import numpy as np

from check_neighborhood_weights import circulant, matrix, substitute


SKELETON = (96, 53, 80, 6, 65, 68, 8)


def pivot_obstruction(t):
    sizes = [18*t+1, 78*t, 20*t, 82*t, 25*t, 20*t, 83*t]
    degrees = [6*t, 26*t-1, t, 11*t, 8*t-1, 6*t, 27*t]
    starts = np.cumsum([0]+sizes[:-1])
    labels = np.repeat(np.arange(7), sizes)
    a = matrix(SKELETON)[np.ix_(labels, labels)].astype(np.int32)
    for j, (size, k) in enumerate(zip(sizes, degrees)):
        v = np.arange(size)
        for step in range(1, k+1):
            a[starts[j]+v, starts[j]+(v+step) % size] = 1
    # Root zero keeps the tight circle in its own fiber. Each changed row
    # exchanges one exterior neighbor for a single extra clockwise step.
    for j, h in enumerate((None, 4, 4, 1, 0, 2, 3)):
        if h is None:
            continue
        dest = starts[h]+(sizes[0]-1 if h == 0 else 0)
        x, y = starts[j], starts[j]+degrees[j]+1
        assert a[x, dest] and not a[x, y]
        a[x, dest], a[x, y] = 0, 1
    return a, labels


def bit_rows(a):
    return [sum(1 << int(j) for j in np.flatnonzero(row)) for row in a]


def reachable(rows, start, allowed):
    seen = 0
    pending = 1 << start
    while pending:
        bit = pending & -pending
        seen |= bit
        pending = (pending | rows[bit.bit_length()-1]) & allowed & ~seen
    return seen


def prime_by_distinguishers(a):
    """For each anchor, all other vertices must generate one another by distinction."""
    out, inc = bit_rows(a), bit_rows(a.T)
    full = (1 << len(a))-1
    for i in range(len(a)):
        allowed = full ^ (1 << i)
        start = int(i == 0)
        forward = [(out[i] ^ o) | (inc[i] ^ p) for o, p in zip(out, inc)]
        reverse = [(~inc[j] if a[i, j] else ~out[j] if a[j, i] else out[j] | inc[j])
                   for j in range(len(a))]
        if reachable(forward, start, allowed) != allowed or reachable(reverse, start, allowed) != allowed:
            return False
    return True


def bank_data(a, root):
    out, inc = a[root].astype(bool), a[:, root].astype(bool)
    zv = ~out & ~inc
    zv[root] = False
    A, B, Z = (np.flatnonzero(v) for v in (out, inc, zv))
    az, zb, zz = a[np.ix_(A, Z)], a[np.ix_(Z, B)], a[np.ix_(Z, Z)]
    aa, bb, bz = a[np.ix_(A, A)], a[np.ix_(B, B)], a[np.ix_(B, Z)]
    assert not np.any(a[np.ix_(A, B)])
    assert np.array_equal(az@zb > 0, a[np.ix_(B, A)].T == 0)
    assert not np.any((zb + zb@bb)*bz.T) and not np.any((bz + bz@zz)*zb.T)
    banned_by_a = az+aa@az > 0
    banned_by_z = az+az@zz > 0
    za = a[np.ix_(Z, A)]
    assert not np.any(banned_by_a.T*za)
    allowed = ~(banned_by_a | banned_by_z).T
    return A, B, Z, az, zb, zz, bb, allowed


def tight_controls():
    c4, c7 = circulant(4, 1), circulant(7, 2)
    cantor = substitute(c4, [c4]*4)
    hybrid = substitute(c7, [cantor]*7)
    for a in (circulant(13, 4), substitute(c4, [cantor]*4), hybrid):
        r = (len(a)-1)//3
        assert np.all(a.sum(axis=1) == r)
        for i in range(len(a)):
            A, B, Z, f, g, zz, bb, allowed = bank_data(a, i)
            reverse = (g + zz@g + g@bb == 0).T
            assert np.array_equal(allowed, a[np.ix_(Z, A)])
            assert np.array_equal(reverse, a[np.ix_(B, Z)])
            assert np.all(zz.sum(axis=1)+g.sum(axis=1)+allowed.sum(axis=1) == r)
            assert np.all(1+bb.sum(axis=1)+reverse.sum(axis=1)+(f@g == 0).sum(axis=0) == r)


def collective_column_control():
    c4 = circulant(4, 1)
    z = substitute(c4, [c4]*4)
    d, r = 5, 17
    f = np.ones((r, len(z)), dtype=int)
    f[np.arange(r), np.arange(r) % len(z)] = 0
    aa = circulant(r, 2)
    assert np.all(aa.sum(axis=1)+f.sum(axis=1) == r)
    assert np.all((f + aa@f + f@z) > 0)
    ell = r-z.sum(axis=1)
    assert np.all(ell == 2*d+2)
    checked = 0
    for size in (1, 2, 3):
        for roots in combinations(range(len(z)), size):
            shared = int(sum(ell[list(roots)])-(size-1)*r)
            pre = np.any(z[:, roots], axis=1)
            pre[list(roots)] = True
            cost = int(np.any(f[:, roots], axis=1).sum()+pre.sum())
            assert cost+shared-(shared-1)//3 <= 2*r
            checked += 1
    assert r-4*d <= 0 and sum(ell) > r*(r-1)//2
    return dict(common_target_cuts=checked, required_pairs=int(sum(ell)), available_pairs=r*(r-1)//2)


def partial_parent_control():
    # The two parents have disjoint sets of children. An exterior head
    # reached by three children points back to the first partial parent.
    a = np.zeros((10, 10), dtype=int)
    a[:7, :7] = circulant(7, 2)
    a[:3, 7], a[7, 8], a[8, 3:5], a[9, :3] = 1, 1, 1, 1
    assert not np.any(a*a.T) and not np.any((a@a)*a.T)
    child, parents = set(range(7)), (8, 9)
    def heads(s):
        return s | {h for x in s for h in np.flatnonzero(a[x])}
    whole = heads(child)
    kappa = len(whole)-len(child)
    subsets = [set(s) for size in range(1, len(child)) for s in combinations(child, size)]
    eta = min(len(heads(s))-len(s)-kappa for s in subsets)
    assert kappa == eta == 1
    for s in subsets:
        forced = {h for h in whole if all(x in s for x in child if x == h or a[x, h])}
        assert forced == whole-heads(child-s) and len(forced) <= len(s)-eta
    labels = {h: {p for p in parents if h == p or a[h, p]} for h in whole}
    missed = {x: {p for p in parents if not a[p, x]} for x in child}
    assert not set.intersection(*(child & heads({p}) for p in parents))
    for p, other in (parents, parents[::-1]):
        for weight in (1, 2, 5):
            def price(s):
                return int(p in s)+weight*int(bool(s & {p, other}))
            v = sum(price(s) for s in labels.values())
            u = [price(s) for s in missed.values()]
            assert v <= sum(u)+kappa*min(u)-eta*(max(u)-min(u))
    h = 7
    missed_roots = {x for x in child if not a[x, h]}
    seen_by_parents = {x for p in labels[h] for x in child if a[p, x]}
    assert seen_by_parents <= missed_roots and len(seen_by_parents) == 2
    return dict(proper_child_cuts=len(subsets), exterior=kappa, strict_cut_gain=eta)


def controls(t):
    a, labels = pivot_obstruction(t)
    n, r = 326*t+1, 109*t
    assert len(a) == n and min(a.sum(axis=1)) == max(a.sum(axis=1)) == a[:, 0].sum() == r
    assert not np.any(a*a.T) and not np.any(np.diag(a)) and prime_by_distinguishers(a)
    aa = a@a
    triangle_count = int((a*aa.T).sum())//3
    assert triangle_count == 20*t*(82*t*83*t-1)
    A, B, Z, f, g, zz, bb, allowed = bank_data(a, 0)
    assert np.array_equal((g + zz@g + g@bb == 0).T, a[np.ix_(B, Z)])
    for v in (A, B, Z):
        block = a[np.ix_(v, v)]
        assert not np.any((block@block)*block.T)
    assert np.all((a[0] | a[:, 0] | (np.arange(n) == 0)) | ((aa[0] > 0) & (aa[:, 0] > 0)))
    c = np.flatnonzero(labels == 6)
    need = np.maximum(0, len(c)-zz.sum(axis=1)-g.sum(axis=1))
    available = allowed[:, np.isin(A, c)].sum(axis=1)
    trapped = labels[Z] == 2
    assert np.all(need[trapped] == 57*t) and not np.any(available[trapped])
    assert set(np.flatnonzero(np.any(a[c], axis=0))) - set(c) == set(np.flatnonzero(labels == 3))
    ell = np.maximum(0, len(A)-allowed.sum(axis=1)-zz.sum(axis=1))
    pair = [np.flatnonzero(labels[Z] == j)[1] for j in (2, 3)]
    incoming = np.any(zz[:, pair], axis=1)
    incoming[pair] = True
    union = int(np.any(f[:, pair], axis=1).sum()+incoming.sum())
    shared = int(ell[pair].sum()-len(B))
    assert list(ell[pair]) == [108*t, 78*t] and union >= 185*t and shared == 77*t
    assert union+shared-(shared-1)//3 > n-r
    return dict(n=n, r=r, triangles=triangle_count, rows_cut=int(trapped.sum()),
                certified_shortfall=int(sum(need[trapped]-available[trapped])))


if __name__ == "__main__":
    tight_controls()
    print(collective_column_control())
    print(partial_parent_control())
    for scale in (1, 2):
        print(controls(scale))
