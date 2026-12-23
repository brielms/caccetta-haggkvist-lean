"""Reproducible finite checks for astra_skew_oai_report.md. No file I/O."""
from collections import Counter
from fractions import Fraction
from math import exp, lcm
from random import Random

import numpy as np
from scipy.optimize import linprog


def valid(a):
    assert np.all((a == 0) | (a == 1)) and np.all(a + a.T <= 1)


def second(a):
    return ((a @ a > 0) & (a == 0)).astype(np.int64)


def triangles(a):
    return int(((a @ a) * a.T).sum()) // 3


def circ(n, steps):
    i = np.arange(n)
    a = np.isin((i[None, :] - i[:, None]) % n, list(steps)).astype(np.int64)
    valid(a)
    return a


def substitute(a, blocks):
    labels = np.repeat(np.arange(len(a)), [len(b) for b in blocks])
    r = a[np.ix_(labels, labels)]
    k = 0
    for b in blocks:
        r[k:k+len(b), k:k+len(b)] = b
        k += len(b)
    return r


def trans(n):
    return np.triu(np.ones((n, n), np.int64), 1)


def regular(n):
    assert n % 2 == 1
    return circ(n, range(1, (n+1)//2))


def integerize(p, cap):
    v = [Fraction(float(t)).limit_denominator(cap) for t in p]
    d = lcm(*(t.denominator for t in v))
    return np.array([int(t*d) for t in v], dtype=object)


def gamescore(a, stats, t=1):
    """LP guides the search. A nonnegative integer row combination certifies sign."""
    valid(a)
    n = len(a)
    m = (1+t)*a - t*a.T - second(a)
    lp = linprog([0]*n + [1], A_ub=np.column_stack([m.T, -np.ones(n)]),
                 b_ub=np.zeros(n), A_eq=[[1]*n + [0]], b_eq=[1],
                 bounds=[(0, None)]*n + [(None, None)], method='highs')
    assert lp.success
    for cap in (10000, 10**6, 10**9):
        q = integerize(lp.x[:-1], cap)
        if min(q) >= 0 and sum(q) > 0 and max(q @ m) <= 0:
            break
    else:
        w = integerize(-lp.ineqlin.marginals, 10**8)
        raise AssertionError(('check primal', a.tolist(), w.tolist(), (m @ w).tolist()))
    stats['game triangle' if triangles(a) else 'game TF'] += 1
    stats['game max n'] = max(stats['game max n'], n)
    return lp.fun


def mean(a, w, stats):
    valid(a)
    assert min(w) > 0 and np.all((a-a.T) @ w == 0)
    gap = int(w @ (second(a)-a) @ w)
    assert gap >= 0, (a.tolist(), w.tolist(), gap, triangles(a))
    tri = triangles(a)
    mode = 'unit' if max(w) == 1 else 'weighted'
    stats[mode + (' triangle' if tri else ' TF')] += 1
    if np.ptp(a @ w) > 0:
        stats[mode + ' irregular'] += 1
    stats[mode + ' max triangles'] = max(stats[mode + ' max triangles'], tri)
    return -gap


def structured(rng, stats):
    for k in (3, 5, 7):
        for base in (trans(k), regular(k), circ(k, [1])):
            for f in (trans, regular, lambda n: trans(n)*0):
                blocks = [f(rng.choice([1, 3, 5])) for _ in range(k)]
                gamescore(substitute(base, blocks), stats)
    for n in range(4, 25):
        for steps in ([1], range(1, (n-1)//3+1), range(1, (n+1)//2)):
            a = circ(n, steps)
            gamescore(a, stats)
            mean(a, np.ones(n, np.int64), stats)
        for parts in (2, 3, 5, 8):
            labels = [rng.randrange(parts) for _ in range(n)]
            a = trans(n)*0
            for i in range(n):
                for j in range(i):
                    if labels[i] != labels[j]:
                        u, v = (i, j) if rng.random() < .75 else (j, i)
                        a[u, v] = 1
            gamescore(a, stats)
    for n in range(3, 10):
        for outer in (circ(n, [1]), circ(n, range(1, (n+1)//2))):
            for _ in range(7):
                w, blocks = [], []
                for _i in range(n):
                    if rng.random() < .5:
                        k = rng.choice([1, 3, 5])
                        blocks.append(regular(k))
                        w.extend([15//k]*k)
                    else:
                        cuts = [0] + sorted(rng.sample(range(1, 15), 2)) + [15]
                        blocks.append(trans(3)*0)
                        w.extend(np.diff(cuts))
                a = substitute(outer, blocks)
                mean(a, np.array(w, np.int64), stats)
                gamescore(a, stats)


def anneal_game(rng, stats):
    for n in (9, 14, 19, 24):
        for tf in (False, True):
            a = circ(n, range(1, (n-1)//(3 if tf else 2)+1))
            score = gamescore(a, stats)
            for step in range(320):
                i, j = rng.sample(range(n), 2)
                b = a.copy()
                b[i, j] = b[j, i] = 0
                if not a[i, j] and not a[j, i]:
                    b[i, j] = 1
                elif rng.random() < .45:
                    b[i, j], b[j, i] = a[j, i], a[i, j]
                if tf and triangles(b):
                    continue
                s = gamescore(b, stats)
                if s >= score or rng.random() < exp((s-score)/(.04*.035**(step/320))):
                    a, score = b, s


def anneal_mean(rng, stats):
    # Add a signed unit of circulation around a short cycle. With two weight
    # classes use an alternating cycle so the two neighbors have equal weight.
    for n in (10, 16, 24):
        for weighted in (False, True):
            for tf in (False, True):
                h = n//2
                w = np.array([1]*h + [3 if weighted else 1]*h, dtype=np.int64)
                a = trans(n)*0
                for i in (0, h):
                    a[i:i+h, i:i+h] = circ(h, range(1, (h-1)//(3 if tf else 2)+1))
                score = mean(a, w, stats)
                for step in range(3200):
                    if weighted and rng.random() < .55:
                        size = rng.choice([2, 3])
                        c = [v for pair in zip(rng.sample(range(h), size),
                                              rng.sample(range(h, n), size)) for v in pair]
                    else:
                        start = rng.choice([0, h]) if weighted else 0
                        c = rng.sample(range(start, start + (h if weighted else n)),
                                       rng.choice([3, 3, 4, 5]))
                    pairs = list(zip(c, c[1:]+c[:1]))
                    if any(a[i, j] for i, j in pairs):
                        if not all(a[i, j] for i, j in pairs):
                            continue
                        b = a.copy()
                        for i, j in pairs:
                            b[i, j], b[j, i] = 0, 1
                    else:
                        b = a.copy()
                        for i, j in pairs:
                            b[i, j], b[j, i] = 1-a[j, i], 0
                    if tf and triangles(b):
                        continue
                    s = mean(b, w, stats)
                    temp = (28 if weighted else 6)*.025**(step/3200)
                    if s >= score or rng.random() < exp((s-score)/temp):
                        a, score = b, s
                gamescore(a, stats)


def quick():
    stats = Counter()
    rng = Random(391037)
    structured(rng, stats)
    anneal_mean(rng, stats)
    anneal_game(rng, stats)
    print('Certified instance counts (including repeats)', dict(sorted(stats.items())), flush=True)


def shortcut_match(a):
    from scipy.sparse import csr_matrix
    from scipy.sparse.csgraph import maximum_bipartite_matching
    n = len(a)
    arcs = list(zip(*np.nonzero(a)))
    r = a + np.eye(n, dtype=np.int64)
    nbr = [[i*n+k for k in np.flatnonzero(r[j])] for i, j in arcs]
    nbr += [[h*n+j for h in np.flatnonzero(r[:, i])] for i, j in arcs]
    graph = csr_matrix(([1]*sum(map(len, nbr)), [z for row in nbr for z in row],
                        np.cumsum([0]+list(map(len, nbr)))), shape=(len(nbr), n*n))
    m = maximum_bipartite_matching(graph, perm_type='column')
    if min(m) >= 0:
        assert len(set(m)) == len(m) and all(z in s for z, s in zip(m, nbr))
        return 0
    inv = {z:i for i, z in enumerate(m) if z >= 0}
    x = set(np.flatnonzero(m < 0))
    while True:
        y = set().union(*(nbr[i] for i in x))
        new = x | {inv[z] for z in y}
        if new == x:
            assert len(x) > len(y)
            return len(x)-len(y)
        x = new


def core(a):
    """Use a circulation LP to select a candidate. Check balance directly."""
    i, j = np.nonzero(a)
    incidence = np.eye(len(a))[i] - np.eye(len(a))[j]
    lp = linprog(-np.ones(len(i)), A_eq=incidence.T, b_eq=np.zeros(len(a)),
                 bounds=(0, 1), method='highs')
    assert lp.success
    b = a.copy()
    b[i, j] = lp.x > .5
    assert np.all(b.sum(axis=1) == b.sum(axis=0))
    return b


def certify_deletion(a):
    """All boundary ratios and all nonzero Eulerian subsets of the arc set."""
    valid(a)
    n = len(a)
    old = second(a).sum(axis=1)
    def image(mask):
        return (mask @ a > 0).astype(np.int64)
    masks = np.arange(1, (1 << n)-1, dtype=np.int64)
    s = (masks[:, None] >> np.arange(n)) & 1
    x = image(s)
    y = image(x)
    den = (x*(1-s)).sum(axis=1)
    num = (y*(1-x)).sum(axis=1)
    if np.any(num >= 2*den):
        return None
    # Also test all intermediate T in the augmentation, with the whole
    # remaining Q of a single tail, including when W splits a twin class.
    for row, first in zip(s, x):
        ext = np.flatnonzero(first*(1-row))
        bits = np.arange((1 << len(ext))-1, dtype=np.int64)
        ts = np.zeros((len(bits), n), dtype=np.int64)
        ts[:, ext] = (bits[:, None] >> np.arange(len(ext))) & 1
        inside = row*first
        def potential(t):
            return (image(t)*(1-inside)*(1-t)).sum(axis=1)
        base = potential(ts)
        passed = np.zeros(len(ts), dtype=bool)
        for v in np.flatnonzero(row):
            q = a[v]*(1-row)*(1-ts)
            passed |= potential(ts+q)-base < 2*q.sum(axis=1)
        assert passed.all()
    # Branch over the arc set, pruning degree differences outside the
    # interval attainable by all remaining arcs.
    arcs = list(zip(*np.nonzero(a)))
    left = a.sum(axis=1)
    right = a.sum(axis=0)
    diff = left*0
    deld = a*0
    count = [0, 0, 0]
    def rec(k):
        if k == len(arcs):
            if deld.any():
                assert not diff.any()
                new = second(a-deld).sum(axis=1)
                deg = deld.sum(axis=1)
                if np.all(old-new >= deg):
                    return False
                count[0] += 1
                count[1] = max(count[1], int(deg.sum()))
                count[2] = max(count[2], int(deg.max()))
            return True
        i, j = arcs[k]
        left[i] -= 1
        right[j] -= 1
        for d in (0, 1):
            deld[i, j] = d
            diff[i] += d
            diff[j] -= d
            if -left[i] <= diff[i] <= right[i] and -left[j] <= diff[j] <= right[j]:
                if not rec(k+1):
                    return False
            diff[i] -= d
            diff[j] += d
        left[i] += 1
        right[j] += 1
        return True
    if rec(0):
        return count, max(Fraction(int(u), int(v)) for u, v in zip(num, den))
    return None


def deletion_examples():
    for sizes, expected in [([2, 3, 2, 3], [1859, 24, 3]), ([2, 2, 2, 3], [309, 16, 2])]:
        a = substitute(circ(4, [1]), [trans(k)*0 for k in sizes])
        assert triangles(a) == 0
        result = certify_deletion(a)
        assert result == (expected, Fraction(3, 2))
        print('Eulerian deletions', sizes, result)
        if sizes == [2, 2, 2, 3]:
            f = a*0
            f[0, 3] = f[1, 2] = 1
            f[2:4, 4:6] = 1
            assert np.all(f <= a) and f.sum() == 6
            loss = (second(a)-second(a-f)).sum(axis=1)
            price = 2*f.sum(axis=1)-f.sum(axis=0)
            assert np.all(loss >= price)
            print('unbalanced deletion loss and price', loss.tolist(), price.tolist())


def endpoint_example():
    from sympy import Matrix
    a = trans(6)*0
    for i, row in enumerate([[1, 2], [2, 4], [3, 4], [0, 1, 5], [3], [0]]):
        a[i, row] = 1
    valid(a)
    u = a-a.T
    d = second(a)
    for i, j in [(4, 0), (4, 5), (5, 1)]:
        assert d[i, j] == 1 and a[j, i] == 0
        d[i, j] = 0
    b = a-d
    x = np.array([134, 61, 124, 130, 80, 16])
    p = np.array([112, 80, 92, 109, 122, 30])
    assert sum(x) == sum(p) == 545
    assert np.all((b+u) @ x == 14) and np.all(p @ (b+u) == 14)
    assert np.all(np.array([1, 0, 1, 0, 0, 1]) @ b <= 0)
    assert np.all(b @ np.array([1, 0, 1, 1, 0, 0]) >= 0)
    for sign, y, h, z in [
            (1, [2, 1, 0, 1, 3, 0], [0, 0, 1, 0, 0, 1], [1, 0, 2, 0, -2, 1]),
            (-1, [1, 0, 1, 1, 0, 0], [0, 1, 0, 0, 0, 0], [0, 1, 0, 0, -1, 0])]:
        assert np.array_equal(sign*u @ y, h)
        assert np.array_equal(y @ b, z)
    assert np.array_equal(u[1], [-1, 0, 1, -1, 1, 0])
    # All principal Eulerian laws. For a fixed S enumerate possible supports
    # J of extreme rays, using the complete system U[S,J] including zero rows.
    U, B = Matrix(u), Matrix(b)
    possible = []
    for mask in range(1, 64):
        s = [i for i in range(6) if mask >> i & 1]
        rays = []
        sub = mask
        while sub:
            j = [i for i in s if sub >> i & 1]
            basis = U.extract(s, j).nullspace()
            if len(basis) == 1 and min(basis[0]) > 0:
                w = Matrix.zeros(6, 1)
                for i, entry in zip(j, basis[0]):
                    w[i] = entry
                rays.append(w)
            sub = (sub-1) & mask
        if rays and all(any(w[i] for w in rays) for i in s):
            possible.append(''.join(map(str, s)))
            for w in rays:
                for z in rays:
                    assert (w.T*(B+B.T)*z)[0] <= 0
    print('Relaxed endpoint example, all positive balanced supports', possible)
    gamescore(a, Counter())


def check_shortcuts():
    for k in (3, 4, 7):
        for m in range(3, 11):
            a = core(substitute(circ(k, [1, 2] if k == 7 else [1]), [trans(m)]*k))
            mean(a, np.ones(len(a), np.int64), Counter())
            assert shortcut_match(a) == 0
    print('24 Eulerian cores with two copies of each arc matched')


def rectangle_example():
    # Order on the return path is y, q, p, z, w, r, x.
    R = [(6, 3), (3, 4), (4, 5), (5, 6)] + [(6, i) for i in (0, 1, 2)]
    S = [(0, 1), (1, 2), (2, 3), (3, 0)] + [(i, 0) for i in (6, 4, 5)]
    v = 7
    for i, count in enumerate([4, 5, 6, 6, 5, 4]):
        for _ in range(count):
            R.append((i, v))
            S.append((v, i+1))
            v += 1
    r, s = trans(v)*0, trans(v)*0
    r[tuple(zip(*R))] = 1
    s[tuple(zip(*S))] = 1
    c = ((r+s+r@s) > 0).astype(np.int64)
    assert v == 37 and r.sum() == s.sum() == 37 and c.sum() == 73
    assert np.all(r.sum(axis=0) == 1) and np.all(s.sum(axis=1) == 1)
    assert np.all(r.sum(axis=1) == s.sum(axis=0))
    assert np.all(c == np.maximum(r, s))
    valid(c)
    assert triangles(c) == 0
    reach = c.copy()
    for _ in range(v):
        reach = ((reach + reach @ c) > 0).astype(np.int64)
    assert reach.all()
    print('Two-relation barrier', v, int(r.sum() + s.sum()), int(c.sum()))


def balance_lift(a):
    n = len(a)
    h = (a-a.T).sum(axis=1)
    pos = np.repeat(np.arange(n), np.maximum(h, 0))
    neg = np.repeat(np.arange(n), np.maximum(-h, 0))
    assert len(pos) == len(neg)
    k = max(1, len(pos))
    m = 3*k+1
    base = substitute(circ(m, range(1, k+1)), [a]*m)
    b = base.copy()
    for layer in range(m):
        for step, (i, j) in enumerate(zip(pos, neg), 1):
            b[n*layer+i, n*((layer+step) % m)+j] = 0
    valid(b)
    assert not (b-b.T).sum(axis=1).any()
    assert not triangles(b) or triangles(a) > 0
    assert (base-second(base)).sum() == m*(a-second(a)).sum()
    assert (b-second(b)).sum() >= m*((a-second(a)).sum()-abs(h).sum())
    return len(b)


def connectors():
    from sympy import Matrix
    # Integer scaling for the proof. Uniform first-minus-second score is -1/18.
    a = substitute(circ(4, [1]), [trans(k)*0 for k in (1, 2, 1, 2)])
    n = len(a)
    u = a-a.T
    b = a-second(a)
    h = np.array([1, 0, 0, 1, 0, 0])
    assert not (u @ h).any() and b.sum() == -2
    for sig in (1, -1):
        edges = [(1, 3), (2, 3)] if sig == 1 else [(0, 1), (0, 2)]
        c = trans(n+len(edges))*0
        c[:n, :n] = a
        for z, (i, j) in enumerate(edges, n):
            assert a[i, j] and sig*(h[j]-h[i]) == 1
            c[i, z] = c[z, j] = 1
        valid(c)
        assert triangles(c) == 0
        assert np.array_equal(second(c)[:n, :n], second(a))
        aug = sig*(c-c.T)
        assert not (aug[:, :n] @ np.ones(n, np.int64)).any()
        # The projected difference is zero iff it belongs to im(U).
        # Here each arc coefficient is 4/18 and the two projected columns
        # are independent, even though U itself has a four-dimensional kernel.
        cols = aug[:n, n:]
        diff = -1-3*b.sum(axis=1)-4*cols.sum(axis=1)
        assert Matrix(np.column_stack([u, diff])).rank() == Matrix(u).rank() == 2
        assert Matrix(np.column_stack([u, cols])).rank() == 2+len(edges)
        assert np.all(aug[n:, :n] @ h == 1)
    print('Connector identities verified for both signs')


def compare_potential(a):
    # Exact kernel tests for a genuine altered problem with N2 price 1/2.
    # Work with twice the matrix so the inverse test uses only integers.
    from sympy import Matrix
    from itertools import product
    n = len(a)
    def mat(b):
        return 4*b-2*b.T-second(b)
    M = mat(a)
    H = Matrix(M).inv()
    assert min(H) >= 0
    den = lcm(*(int(v.q) for v in H))
    h = np.array((den*H).tolist(), dtype=np.int64)
    assert np.array_equal(M @ h, den*np.eye(n, dtype=np.int64))
    arcs = list(zip(*np.nonzero(a)))
    for bit in product((0, 1), repeat=len(arcs)):
        if not any(bit):
            continue
        f = a*0
        f[tuple(zip(*arcs))] = bit
        r = a-f
        # A broken directed cycle has a sink, supplying a pure dual.
        i = int(np.argmin(r.sum(axis=1)))
        assert f[i].any() and max(mat(r)[i]) <= 0
        assert np.all((M-mat(r))[i] @ h >= den*np.eye(n, dtype=np.int64)[i])
    count = 0
    for state in product(range(3), repeat=n):
        s = np.array(state) == 1
        ext = (s @ a > 0) & ~s
        t = np.array(state) == 2
        if not s.any() or np.any(t & ~ext) or not np.any(ext & ~t):
            continue
        def pot(t0):
            return ((t0 @ a > 0) & ~(((s @ a > 0) & s) | t0)).astype(np.int64)
        initial = t.copy()
        tails = np.zeros(n, np.int64)
        while np.any(ext & ~t):
            i = int(np.flatnonzero(s & (a @ (ext & ~t) > 0))[0])
            q = (a[i] > 0) & ext & ~t
            cost = 4*q.astype(np.int64)+pot(t)-pot(t | q)
            assert np.all(cost @ h >= den*np.eye(n, dtype=np.int64)[i])
            t |= q
            tails[i] += 1
        assert tails.max() <= 1
        assert np.all((4*(ext & ~initial).astype(np.int64)+pot(initial)-pot(ext)) @ h >= den*tails)
        count += 1
    print('Scaled deletion control', n, (1 << len(arcs))-1, count)


def rank_control():
    # Check the two marked-arc maxima on small TF graphs with an explicit
    # enumeration, independently of any matching or LP routines.
    from sympy import Matrix, ones, eye
    for a in [circ(4, [1]), circ(5, [1]), circ(7, [1, 2]),
              substitute(circ(4, [1]), [trans(k)*0 for k in [1, 1, 1, 2]])]:
        valid(a)
        n = len(a)
        arcs = list(zip(*np.nonzero(a)))
        g = 1-a-a.T-np.eye(n, dtype=np.int64)
        assert triangles(a) == 0
        y = (eye(n)+3*Matrix(a)).inv()*ones(n, 1)
        assert min(y) > 0
        scale = lcm(*(int(v.q) for v in y))
        equal = np.array([int(scale*v) for v in y])
        for h in (equal, np.arange(1, n+1, dtype=np.int64)):
            z = h + 3*a@h - h.sum()
            if np.array_equal(h, equal):
                assert np.ptp(z) == 0
            # Minimum local z is a lower bound on the chosen dual average.
            for i in range(n):
                o = np.flatnonzero(a[i])
                for mask in range(1, 1 << len(o)):
                    subset = [v for j, v in enumerate(o) if mask >> j & 1]
                    reach = (a[subset].sum(axis=0) > 0) & (g[i] > 0)
                    assert 3*h[reach].sum()-2*h[subset].sum() >= h[i]+min(z[subset])-z[i]
            def mass(m):
                return int(h @ m @ h)
            # For a given X keep a best scoring P, including its row charges.
            def bitset(m):
                return sum(1 << int(k) for k in np.flatnonzero(m))
            best = {}
            beta = 0
            for mask in range(1 << len(arcs)):
                p = a*0
                for k, e in enumerate(arcs):
                    if mask >> k & 1:
                        p[e] = 1
                x = (p @ a > 0) & (g > 0)
                yrev = (a @ p > 0) & (g > 0)
                beta = max(beta, mass(p)-mass(yrev))
                key = bitset(x)
                score = mass(p)-mass(x)
                if key not in best or best[key][0] < score:
                    charge = sum(int(h[i]*(h[i]+min(z[p[i] > 0])-z[i]))
                                 for i in range(n) if p[i].any())
                    best[key] = score, bitset(x.T), charge
            coupled, cost = max((v+w, c+d) for v, xt, c in best.values()
                                for key, (w, _, d) in best.items() if not key & xt)
            assert coupled >= h@z + beta
            assert 2*coupled+cost <= mass(g)
            assert 8*(h@z)+6*beta+3*cost <= h.sum()**2-h@h
            if np.ptp(z) == 0:
                skew = np.maximum(2*(a-a.T)@h-z[0], 0)
                assert 14*z[0]*h.sum()+6*(h@skew)+3*cost+h@h <= h.sum()**2
    print('Rooted and coupled bounds checked on eight graph/law inputs')



def stationary_control():
    from sympy import Matrix
    for n in (3, 4, 5, 8):
        a = substitute(circ(n, [1]), [trans(1+i % 3)*0 for i in range(n)])
        valid(a)
        w = np.arange(1, len(a)+1, dtype=np.int64)
        d, inc, s = a @ w, a.T @ w, second(a) @ w
        assert not (a*(a @ a)).any()
        assert np.all(s[:, None]*a >= a*d[None, :])
        kernel = Matrix((a*w).T - np.diag(d)).nullspace()
        assert len(kernel) == 1 and min(kernel[0]) > 0
        den = lcm(*(int(t.q) for t in kernel[0]))
        f = [int(t*den) for t in kernel[0]]
        assert np.array_equal((a*w).T @ f, d*f)
        assert max(inc*s-d*d) >= 0
        assert max(inc+s-2*d) >= 0
    a = substitute(circ(4, [1]), [trans(2)]*4)
    assert triangles(a) == 0
    d, inc, s = a.sum(axis=1), a.sum(axis=0), second(a).sum(axis=1)
    assert d.tolist() == [3, 2]*4 and inc.tolist() == [2, 3]*4
    assert s.tolist() == [2, 2]*4
    assert np.array_equal(a.T @ ([1, 2]*4), [3, 4]*4)
    assert Fraction(4, 9)**3 * Fraction(3, 2)**4 == Fraction(4, 9)
    print('Stationary inequalities and the negative logarithmic average verified')


if __name__ == '__main__':
    quick()
    deletion_examples()
    endpoint_example()
    check_shortcuts()
    rectangle_example()
    inputs = [trans(5), circ(5, [1, 2]), circ(7, [1, 2])]
    inputs.append(substitute(circ(4, [1]), [trans(k)*0 for k in (1, 2, 2, 1)]))
    print('Balanced lift orders', [balance_lift(a) for a in inputs])
    connectors()
    compare_potential(circ(4, [1]))
    compare_potential(circ(5, [1]))
    rank_control()
    stationary_control()
    one_arc = trans(2)
    assert np.all(2*(one_arc-second(one_arc))-(one_arc-one_arc.T) == one_arc+one_arc.T)
    assert np.array_equal((one_arc+one_arc.T) @ np.ones(2, np.int64), [1, 1])
    for a in range(1, 25):
        d = trans(2*a)
        assert not second(d).any() and d.sum() == a*(2*a-1)
        assert abs((d-d.T).sum(axis=1)).sum() == 2*a*a
    print('All assertions passed')
