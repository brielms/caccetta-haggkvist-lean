#!/usr/bin/env python3
"""Pillar 31. Exact finite certificates and small independent enumerations."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, permutations, product
from math import comb, factorial, prod
from resource import RUSAGE_SELF, getrusage


@lru_cache(None)
def pairs(n):
    return tuple(combinations(range(n), 2))


def arcs(word, n):
    return frozenset((i, j) if x == 1 else (j, i)
                     for (i, j), x in zip(pairs(n), word) if x)


def short(edges, n, q):
    reach = set(edges)
    for _ in range(2, min(n, q) + 1):
        reach = {(i, k) for i, j in reach for h, k in edges if j == h}
        if any(i == j for i, j in reach):
            return True
    return False


def orderword(labels, modulus, step):
    def direction(i, j):
        x = (labels[j] - labels[i]) % modulus
        return int(0 < x <= step) - int(0 < modulus - x <= step)
    return tuple(direction(i, j) for i, j in pairs(len(labels)))


def digit_laws(modulus, step, child=None):
    """First digit fixed to zero. Equal-digit blocks draw independently."""
    laws = {}
    for n in range(1, 5):
        counts = Counter()
        for tail in product(range(modulus), repeat=n-1):
            labels = (0,) + tail
            word = orderword(labels, modulus, step)
            if child is None or len(set(labels)) == n:
                counts[word] += 1
                continue
            blocks = [[k for k, x in enumerate(labels) if x == y] for y in set(labels)]
            blocks = [b for b in blocks if len(b) > 1]
            indices = [[pairs(n).index((b[i], b[j])) for i, j in pairs(len(b))]
                       for b in blocks]
            for assignment in product(*(child[len(b)].items() for b in blocks)):
                key = list(word)
                for ids, (w, _) in zip(indices, assignment):
                    for i, x in zip(ids, w):
                        key[i] = x
                counts[tuple(key)] += prod(weight for _, weight in assignment)
        laws[n] = {w: F(p, modulus**(n-1)) for w, p in counts.items()}
    return laws


def transform(law, n, sign):
    """Zeta or Möbius transform on the product of three-state forks."""
    result = Counter(law)
    for i in range(len(pairs(n))):
        for w, val in list(result.items()):
            if w[i]:
                result[w[:i] + (0,) + w[i+1:]] += sign*val
    return result


def phantom(r, size=6, levels=1, retain=F(1, 2)):
    laws = digit_laws(r*size-1, size)
    for _ in range(levels):
        laws = digit_laws(2*r+1, 2, laws)
    b = laws[2][(1,)]
    assert b == F(1, r) + F(1, r*(r*size-1)*(2*r+1)**levels)
    a = F(1, r) + (b-F(1, r))*retain
    M = transform(laws[4], 4, 1)
    for w in M:
        E = arcs(w, 4)
        M[w] = 0 if short(E, 4, r) else M[w]*(a/b)**len(E)
    return a, transform(M, 4, -1)


def psd_rank(mat):
    """Exact symmetric Schur complements, with the zero-pivot test."""
    A = [list(row) for row in mat]
    assert A == [list(row) for row in zip(*A)]
    rank = 0
    for i in range(len(A)):
        pivot = A[i][i]
        assert pivot >= 0
        if pivot == 0:
            assert not any(A[i][i:])
            continue
        rank += 1
        for j in range(i+1, len(A)):
            c = F(A[j][i], pivot)
            for k in range(i+1, len(A)):
                A[j][k] -= c*A[i][k]
    return rank


def flag_check(law, n, q, a):
    assert min(law.values()) >= 0 and sum(law.values()) == 1
    law = {w: p for w, p in law.items() if p}
    for w, p in law.items():
        E = arcs(w, n)
        assert not short(E, n, q)
        for pi in permutations(range(n)):
            key = tuple(int((pi[i], pi[j]) in E) - int((pi[j], pi[i]) in E)
                        for i, j in pairs(n))
            assert law[key] == p
    ranks = []
    for h in range(n):
        marginal = Counter()
        outgoing, incoming = Counter(), Counter()
        for w, p in law.items():
            d = dict(zip(pairs(n), w))
            typ = tuple(d[e] for e in pairs(h))
            marginal[typ] += p
            if h and d[0, h] == 1:
                outgoing[typ] += p
            if h and d[0, h] == -1:
                incoming[typ] += p
        if h:
            assert all(outgoing[t] == incoming[t] == a*p for t, p in marginal.items())
        t = (n-h)//2
        if not t:
            continue
        matrices = defaultdict(Counter)
        for w, p in law.items():
            d = dict(zip(pairs(n), w))
            typ = tuple(d[e] for e in pairs(h))
            flags = [tuple(d[i, j] for i, j in combinations(
                list(range(h)) + list(range(start, start+t)), 2) if j >= h)
                     for start in (h, h+t)]
            matrices[typ][tuple(flags)] += p
        for typ, mat in sorted(matrices.items()):
            inds = sorted({i for i, j in mat} | {j for i, j in mat})
            ranks.append(psd_rank([[mat[i, j] for j in inds] for i in inds]))
    return len(law), ranks



def check_flags():
    # The two orbits of nonempty 3-label patterns have six members each.
    law = Counter({(0, 0, 0): F(1, 25)})
    for w in product((-1, 0, 1), repeat=3):
        e = arcs(w, 3)
        if (not short(e, 3, 3) and
                any((x, y) in e and (y, z) in e for x, y, z in permutations(range(3)))):
            law[w] = F(2, 25)
    assert flag_check(law, 3, 3, F(2, 5)) == (13, [1, 1])
    for r in range(3, 5):
        a, law = phantom(r)
        assert a == F(1, r) + F(1, 2*r*(6*r-1)*(2*r+1))
        count, ranks = flag_check(law, 4, r, a)
        assert ranks == [1, 1, 3, 4, 3] and count == 549 - 6*(r-3)
        def prob(test):
            return sum(v for w, v in law.items() if v and test(arcs(w, 4)))

        def gap(E, i, j):
            return (i, j) not in E and (j, i) not in E

        P = prob(lambda E: {(0, 1), (1, 2)} <= E and gap(E, 0, 2))
        S = prob(lambda E: {(0, 1), (0, 2)} <= E and gap(E, 1, 2))
        B2 = prob(lambda E: {(0, 1), (1, 2), (0, 3), (3, 2)} <= E and gap(E, 0, 2))
        opp = prob(lambda E: {(0, 1), (1, 2), (2, 3), (3, 0)} <= E)
        G = 1-2*a
        assert 2*P == a*a+S and S+P <= a*G
        assert B2*G >= P*P and (B2+opp)*G >= 2*P*P
        assert B2 <= a**3/3 + 2*a*S
        assert r < 4 or (not opp and a <= F(1, 3))
        print("horizon 4, visible length", r, "density", a, "support", count, "ranks", ranks)
    for x in (F(i, 8) for i in range(17)):
        for b in (4, 5):
            assert (x*x/4 - x/3 - (1-x/2)*(b-x)/3
                    == (x*x + 2*b*x - 4*b)/12)
    # All-label cycle correction: verify the exact gap margins and loss budget.
    for q in range(3, 33):
        m, u = 2*q+1, F(1, 16*q*q)
        eps, a = u/(8*m*q), F(1, q)
        assert F(1, q-1)-u/4 > a+eps
        assert F(1, m**(q-1))*(q*eps)**(q-1) < F(1, m**q)*(u/4)**(q-1)
        for z in range(1, q):
            short_step, long_step = a-z*u, a+(q-z)*u
            assert (q-z)*short_step+z*long_step == 1
            assert short_step+u/4 < a+eps < long_step-u/4
            assert 2*(short_step-u/4) > a+eps


def graph(n, E):
    A = [set() for _ in range(n)]
    for i, j in E:
        A[i].add(j)
    return tuple(map(frozenset, A))


def edges(A):
    return {(i, j) for i, row in enumerate(A) for j in row}


def band(n, d):
    return graph(n, ((i, (i+j) % n) for i in range(n) for j in range(1, d+1)))


def tower(A, children):
    ids, E, n = [], set(), 0
    for child in children:
        ids.append(range(n, n+len(child)))
        E.update((n+i, n+j) for i, j in edges(child))
        n += len(child)
    for i, j in edges(A):
        E.update(product(ids[i], ids[j]))
    return graph(n, E)


def trace_counts(A, q):
    traces = [0]*(q+1)
    for i in range(len(A)):
        p = {i: 1}
        for k in range(1, q+1):
            nxt = defaultdict(int)
            for x, val in p.items():
                for y in A[x]:
                    nxt[y] += val
            p = nxt
            traces[k] += p.get(i, 0)
    return traces


def cycles(A, q):
    # Root a simple cycle at its least label.
    def extend(path):
        for j in A[path[-1]]:
            if j == path[0]:
                yield path
            if len(path) < q and j > path[0] and j not in path:
                yield from extend(path+(j,))
    for i in range(len(A)):
        yield from extend((i,))


def composition(r, k, d):
    if r < k or r > k*d:
        return 0
    return sum((-1)**i * comb(k, i)*comb(r-i*d-1, k-1)
               for i in range((r-k)//d+1))


def polynomial_check(A, missing, q, reverse=False):
    """Union expansion, tracking simple cycles and rooted returns separately."""
    base = edges(A)
    G = graph(len(A), base | set(missing))
    costs = defaultdict(lambda: [0, 0])
    def record(path, idx):
        used = frozenset(zip(path, path[1:]+path[:1]))
        S = used & frozenset(missing)
        keep = frozenset(e for e in missing if reverse and e[::-1] in used)
        assert S
        if not S & keep:
            costs[S, keep][idx] += 1
    for path in cycles(G, q):
        record(path, 0)

    def walk(path):
        for j in G[path[-1]]:
            if j == path[0]:
                record(path, 1)
            if len(path) < q:
                walk(path+(j,))
    for x in range(len(A)):
        walk((x,))
    P = Counter({(frozenset(), frozenset(), 0, 0): 1})
    for (S, keep), (c, t) in costs.items():
        new = P.copy()
        for (T, V, x, y), mult in P.items():
            if T & keep or S & V:
                continue
            new[T | S, V | keep, x+c, y+t] += mult
            new[T | S, V | keep, x, y] -= mult
        P = Counter({k: v for k, v in new.items() if v})
    result, brute = Counter(), Counter()
    for (T, V, x, y), mult in P.items():
        for e in range(len(T), len(missing)-len(V)+1):
            result[e, x, y] += mult * comb(len(missing)-len(T)-len(V), e-len(T))
    for e in range(len(missing)+1):
        for C in combinations(missing, e):
            removed = {e[::-1] for e in C} if reverse else set()
            H = graph(len(A), (base-removed) | set(C))
            brute[e, len(list(cycles(H, q))), sum(trace_counts(H, q))] += 1
    assert result == brute


def reversal_check(q, d):
    n = q*d+1
    E = edges(band(n, d))
    wrap = {(x, y) for x, y in E if y < x}
    seen = set()
    order = list(range(n))
    for i in range(n):
        for j in range(n-i):
            if j:
                order[j-1], order[j] = order[j], order[j-1]
            rank = {v: k for k, v in enumerate(order)}
            H = wrap | {(x, y) if rank[x] < rank[y] else (y, x) for x, y in E-wrap}
            assert not short(H, n, q)
            seen.update((len(H-E), len(E & H)))
    assert seen == set(range(n*d+1))


def check_counts():
    for q in range(2, 9):
        for d in range(1, 5):
            n = q*d+1
            A = band(n, d)
            E = edges(A)
            assert not any(trace_counts(A, q))
            for h in range(d+1, n):
                B = graph(n, E | {(0, h)})
                counts = Counter(map(len, cycles(B, q))) if q <= 5 else None
                expect = [composition(n-h, i, d) for i in range(1, q)]
                assert sum(expect) > 0
                if counts is not None:
                    assert [counts[i] for i in range(2, q+1)] == expect
                # Coefficients of (1-P)T=zP' count repeats, including powers.
                t = trace_counts(B, q)
                for k in range(2, q+1):
                    assert t[k] == k*expect[k-2]+sum(
                        expect[j-2]*t[k-j] for j in range(2, k+1))
                if n-h <= d and q <= 5:
                    rev = graph(n, edges(B)-{(h, 0)})
                    assert len(list(cycles(rev, q))) == sum(expect)-1
            if d <= 2:
                reversal_check(q, d)
        m = q+1
        L = graph(3, pairs(3))
        T = tower(band(m, 1), [L]*m)
        assert not any(trace_counts(T, q))
        for e, expected in [((1, 0), 1), ((0, 6), 3**(q-2))]:
            B = graph(len(T), edges(T) | {e})
            assert len(list(cycles(B, q))) == expected
        if q <= 5:
            polynomial_check(T, [(1, 0), (2, 1), (0, 6), (3, 0)], q)
            polynomial_check(T, [(1, 0), (2, 1), (2, 0), (3, 0)], q, reverse=True)
            polynomial_check(band(2*q+1, 2), [(x, (x+3) % (2*q+1))
                                               for x in range(5)], q)
    print("one-arc compositions, tower paths, joint polynomials, reversals passed")



def check_sparse():
    for q in range(3, 9):
        for d in range(2, 6):
            n = q*d+1
            a, b = n//2, 2*(n//(q+1)) + int(n % (q+1) == q)
            neg = [(x, (x-1) % n) for x in range(0, 2*a, 2)]
            pos = [((t*d) % n, (t*d+d+1) % n)
                   for t in ((i//2)*(q+1) + i % 2 for i in range(b))]
            base = edges(band(n, d))
            for C in (neg, pos, neg+pos):
                T = graph(n, base | set(C))
                expected = (q-q % 2)*len(set(C) & set(neg)) + q*len(set(C) & set(pos))
                assert sum(trace_counts(T, q)) == expected
                if q < 6:
                    assert len(list(cycles(T, q))) == len(C)
            if n <= 16:
                forbidden = [(x, (x+s) % n) for x in range(n) for s in range(2, q)]
                assert not any(all(x not in S or y not in S for x, y in forbidden)
                               for S in combinations(range(n), b+1))
                for x in range(1, n):
                    P = [(i*d % n, (i*d+d+1) % n) for i in (0, x)]
                    C = list(cycles(graph(n, base | set(P)), q))
                    assert (len(C) > 2) == (2 <= min(x, n-x) < q)
    print("sparse equality boundaries and conflict graphs passed")


def check_bands():
    for q in range(2, 10):
        for s in range(1, 4):
            d = (q-1)*(s+1)
            n = q*d+1
            expected = n*comb(q*s+q-2, q-1)
            A = band(n, d+s)
            T = trace_counts(A, q)
            assert not any(T[:q]) and T[q] == expected
            # Nonstationary rows in the one-turn window.
            B = graph(n, edges(band(n, d)) |
                      {(x, (x+d+h+(x % 2)) % n) for x in range(n)
                       for h in range(1, s+1)})
            assert trace_counts(B, q)[q] >= expected
            assert expected == n*prod(q*s+i for i in range(q-1))//factorial(q-1)
        if q > 2:
            p = q-2
            R = 4*q*2**q*factorial(p)
            assert 2*q*2**q*factorial(p) < R**p
            eta = F(1, 8*q**4*R**(q-1))
            assert (q-1)*(F(1, q)+q*R**(q-1)*eta) < 1
            # Split the exact continuous simplex by the old/new hyperplanes.
            # At j specified high increments remove lower bounds on their deficits.
            cells = [sum((-1)**k*comb(j, k)*((j-k)*eta)**(q-1)
                         for k in range(j+1))/factorial(q-1) for j in range(q+1)]
            assert all(x >= 0 for x in cells)
            assert sum(comb(q, j)*v for j, v in enumerate(cells)) == (
                (q*eta)**(q-1)/factorial(q-1))
    print("one-turn counts, simplex volumes and loss constants passed")


def inverse(A):
    n = len(A)
    rows = [list(map(F, row)) + [F(i == j) for j in range(n)] for i, row in enumerate(A)]
    for j in range(n):
        k = next(i for i in range(j, n) if rows[i][j])
        rows[k], rows[j] = rows[j], rows[k]
        rows[j] = [v/rows[j][j] for v in rows[j]]
        for i in range(n):
            if i != j and rows[i][j]:
                rows[i] = [x-rows[i][j]*y for x, y in zip(rows[i], rows[j])]
    return [row[n:] for row in rows]


def scores(A, w, q):
    return [w[i]+q*sum(w[j] for j in row) for i, row in enumerate(A)]


def transpose(A):
    return graph(len(A), ((j, i) for i, j in edges(A)))


def check_games():
    for q in range(2, 9):
        for d in range(1, 6):
            n = q*d+1
            A = band(n, d)
            R = inverse([[int(i == j)+q*int(j in row) for j in range(n)]
                         for i, row in enumerate(A)])
            y = 0
            m = min(R[y])
            assert all(min(row) == m and sum(row) == F(1, n) for row in R)
            for k in range(1, d+1):
                for S in combinations(range(n-d, n), k):
                    D = 1-q*sum(R[y][i] for i in S)
                    K = max(D/(q*k), -m)
                    cost = 1+1/(n*n*K)
                    B = graph(n, edges(A) - {(x, y) for x in S})
                    p = [(1+v/K)/n for v in R[y]]
                    support = S if K > -m else [R[y].index(m)]
                    w = [F(1, n) + sum(row[i] for i in support)/(n*K*len(support))
                         for row in R]
                    assert sum(w) == sum(p) == cost and min(w+p) >= 0
                    assert min(scores(B, w, q)) == max(scores(transpose(B), p, q)) == 1
                    assert cost > 1
            # A nonfree child is used only to test the algebra of amplification.
            H = band(q, 1)
            X = tower(A, [H]*n)
            law = [F(1, len(X))]*len(X)
            assert set(scores(X, law, q)) == {1+F(1, q*n)}
            assert set(scores(transpose(X), law, q)) == {1+F(1, q*n)}
            if d >= 2:
                # Replace a small terminal block and test both optimal strategies.
                h = q+1
                block = set(range(h))
                outside = set(range(h, n))
                keep = {(x, y) for x, y in edges(A) if x in outside and y in outside}
                Y = graph(n, keep | edges(band(h, 1)) | set(product(outside, block)))
                law = [F(1, h)]*h + [0]*(n-h)
                assert not any(trace_counts(Y, q))
                assert len(edges(A) ^ edges(Y)) <= 2*h*n
                assert min(scores(Y, law, q)) == max(scores(transpose(Y), law, q)) == 1
    print("star deletion primal/dual certificates and substitution formula passed")



def prime(A):
    # The least module containing each pair, using one fixed representative.
    n = len(A)
    mask = (1 << n)-1
    out, inc = [[sum(1 << i for i in row) for row in G] for G in (A, transpose(A))]
    for i, j in pairs(n):
        used = (1 << i) | (1 << j)
        todo = 1 << j
        while todo and used != mask:
            bit = todo & -todo
            todo ^= bit
            x = bit.bit_length()-1
            extra = ((out[x] ^ out[i]) | (inc[x] ^ inc[i])) & ~used
            todo |= extra
            used |= extra
        if used != mask:
            return False
    return True


def reachable(A, limit):
    rows = [sum(1 << i for i in row) for row in A]
    for x in range(len(A)):
        s = 1 << x
        for _ in range(limit):
            new = 0
            while s:
                bit = s & -s
                new |= rows[bit.bit_length()-1]
                s ^= bit
            s = new
            assert not s & (1 << x)
        seen = todo = 1 << x
        while todo:
            bit = todo & -todo
            todo ^= bit
            more = rows[bit.bit_length()-1] & ~seen
            seen |= more
            todo |= more
        assert seen == (1 << len(A))-1


def fence(q, d):
    h, t = q*d+1, d//2
    n = h+4*t
    E = edges(band(h, d))
    for u in range(4*t):
        E.add((0, h+u))
        E.update((h+u, j) for j in range(1, 2*d+1) if j != u+1)
    for i, j in ((0, 1), (2, 1), (2, 3)):
        E.update((h+i*t+x, h+j*t+y) for x, y in product(range(t), repeat=2))
    return graph(n, E)


def mixed(q, t):
    m, b = q+1, q*t+1
    s = m*b
    C = band(m, 1)
    Y = tower(C, [band(b, t)]*m)
    Z = band(s, m*t+1)
    G = tower(C, [Y]+[Z]*(m-1))
    removed = {(s*i+j, s*((i+1) % m)+j) for i in range(m) for j in range(1, s)}
    return G, graph(m*s, edges(G)-removed), Y, Z


def root_square(A, i):
    return F(sum(len(A[i] & row)**2 for row in A), len(A)**3)


def stability():
    for q in range(2, 10):
        a, m, d = F(1, q), q+1, 4
        B = fence(q, d)
        n, h = len(B), q*d+1
        p = [F(1, h)]*h + [0]*(n-h)
        assert min(scores(B, p, q)) == max(scores(transpose(B), p, q)) == 1
        assert prime(B) and len(set(map(len, B))) > 1
        reachable(B, q)
        for xs in product(*(range(h+i*d//2, h+(i+1)*d//2) for i in range(4))):
            assert {(i, j) for i, x in enumerate(xs) for j, y in enumerate(xs)
                    if y in B[x]} == {(0, 1), (2, 1), (2, 3)}
        R = 2*a**3/3
        diff = (1+4*a*a+R-m**3*R)/m**6
        assert diff == F(q*q-6*q+6, 3*q*q*m**6) and diff
        if q <= 6:
            G, H, Y, Z = mixed(q, 1)
            n, s = len(G), len(Y)
            assert prime(H) and set(map(len, H)) == {(n-1)//q, (n-1)//q-1}
            reachable(H, q)
            assert len(edges(G)-edges(H)) == m*(s-1)
            c = F((s-1)//q, s)
            for i, child in ((0, Y), (s, Z)):
                assert root_square(G, i) == (1+4*c*c+root_square(child, 0))/m**3
    print("two prime families: modules, reachability, game, induced and rooted tests passed")


def aligned(A, B):
    """Exact ordered L1 and cut norms. Gray-code the source set."""
    n = len(A)
    changes = [[(j, 1 if j in a else -1) for j in a ^ b] for a, b in zip(A, B)]
    col = [0]*n
    best = pos = neg = 0
    for k in range(1, 1 << n):
        i = (k & -k).bit_length()-1
        sign = 1 if k & (2 << i) == 0 else -1
        for j, s in changes[i]:
            v = col[j]
            col[j] += sign*s
            pos += max(0, col[j])-max(0, v)
            neg += min(0, v)-min(0, col[j])
        best = max(best, pos, neg)
    return F(sum(map(len, changes)), n*n), F(best, n*n)


def distances():
    for q in range(2, 9):
        n = 2*q+1
        A = band(n, 2)
        B = graph(n, edges(A)-{(0, 1), (1, 3)})
        assert aligned(A, B) == (F(2, n*n),)*2
        H = graph(n, edges(B) | {(1, 0), (3, 1)})
        assert aligned(A, H) == (F(4, n*n), F(2, n*n))
    for m in range(3, 5):
        n = m*m
        C = band(m, 1)
        G = tower(C, [C]*m)
        A = band(n, m+1)
        a = aligned(A, G)
        assert a == {9: (F(4, 27), F(2, 81)), 16: (F(1, 8), F(1, 32))}[n]
        print("interval vs. two digits, n =", n, "aligned edit/cut", *a)
        if n == 9:
            # Rotate the three slots, and rotate each internal triple.
            # Label 0 comes first in the first slot. Other triples start at their minimum.
            best = list(a)
            for p in permutations(range(1, n)):
                if p[2] > min(p[3:5]) or p[5] > min(p[6:8]):
                    continue
                ids = (0,)+p
                B = graph(n, ((ids[x], ids[y]) for x, y in edges(G)))
                best = list(map(min, best, aligned(A, B)))
            assert best == [F(4, 27), F(2, 81)]
            print("minimum over vertex bijections", *best)



def haar_and_reduction():
    for q in range(2, 12):
        b = F(1, q)+F(1, 3*q*(q-1))
        # Periodized slice of a q-dimensional box, translated to center c.
        def value(c):
            v = F(0)
            for h in range(-q, 2*q+1):
                v += sum((-1)**i*comb(q, i)*max(F(0), h-q*c+q*b/2-i*b)**(q-1)
                         for i in range(q+1))
            return v/factorial(q-1)
        v = value(F(1, 2*q))
        assert v == 2*((q*b-1)/2)**(q-1)/factorial(q-1)
        assert all(value(F(i, 8*q)) >= v for i in range(9))
        assert value(b/2) == 2**(q-2)*v
        # A single exceptional backward join. All cycles pass through this arc.
        s = 4
        N = s*q
        E = {(i*s+x, (i+1)*s+y) for i in range(q-1)
             for x, y in product(range(s), repeat=2)}
        A = graph(N, E | {((q-1)*s, 0)})
        assert trace_counts(A, q) == [0]*q+[q*s**(q-2)]
        assert not short(E, N, q)
        eps = F(1, 20)
        t, rho = eps/8, eps/4
        gamma = min(eps/8, (rho/2)**q/(2*q))
        mass = (rho/2)**q
        assert (rho-gamma)*(mass-gamma) >= rho*mass/2
        assert mass-q*gamma >= mass/2
        assert 4*t+gamma+rho <= eps
    print("translated Haar slices, removal constants and exceptional joins passed")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Checks require assertions enabled")
    check_counts()
    check_sparse()
    check_bands()
    check_games()
    stability()
    distances()
    check_flags()
    haar_and_reduction()
    print("All checks passed. Peak RSS (Linux KiB)", getrusage(RUSAGE_SELF).ru_maxrss)

