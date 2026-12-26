#!/usr/bin/env python3
"""Finite exact checks for DATG 43. Run with Python 3.10+ and -B -W error."""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from math import comb, factorial, prod
import resource
import sys


def eye(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def adj(n, edges):
    A = [[0]*n for _ in range(n)]
    for u, v in edges:
        assert u != v
        A[u][v] = 1
    return A


def interval(n, d):
    return adj(n, ((i, (i+j) % n) for i in range(n) for j in range(1, d+1)))


def tr(M):
    return [list(row) for row in zip(*M)]


def mm(A, B):
    T = tr(B)
    return [[sum(a*b for a, b in zip(row, col) if a and b)
             for col in T] for row in A]


def add(A, B, t=1):
    return [[a+t*b for a, b in zip(x, y)] for x, y in zip(A, B)]


def shift(A, t):
    return add(eye(len(A)), A, t)


def sub(A, I, J):
    return [[A[i][j] for j in J] for i in I]


def exchange(A):
    return add(A, tr(A), -1)


def mutate(B, k):
    return [[-v if k in (i, j) else v + max(0, B[i][k])*max(0, B[k][j])
             - min(0, B[i][k])*min(0, B[k][j])
             for j, v in enumerate(row)] for i, row in enumerate(B)]


def determinant(A):
    """Bareiss with pivoting, also exact on a rational input."""
    M = [r[:] for r in A]
    n, last, sign = len(M), 1, 1
    for k in range(n-1):
        i = next((i for i in range(k, n) if M[i][k]), None)
        if i is None:
            return 0
        if k != i:
            M[k], M[i] = M[i], M[k]
            sign = -sign
        p = M[k][k]
        for i in range(k+1, n):
            for j in range(k+1, n):
                v = p*M[i][j]-M[i][k]*M[k][j]
                if isinstance(v, int) and isinstance(last, int):
                    assert v % last == 0
                    M[i][j] = v // last
                else:
                    M[i][j] = F(v, last)
        last = p
    return sign*M[-1][-1] if n else 1


def inverse(A):
    n = len(A)
    W = [list(map(F, r+s)) for r, s in zip(A, eye(n))]
    for k in range(n):
        i = next(i for i in range(k, n) if W[i][k])
        W[k], W[i] = W[i], W[k]
        W[k] = [z/W[k][k] for z in W[k]]
        for j in range(n):
            if j != k and W[j][k]:
                W[j] = [a-W[j][k]*b for a, b in zip(W[j], W[k])]
    return [r[n:] for r in W]


def resolvent(A, I, J, t):
    return sub(inverse(shift(A, -t)), I, J)


def girth(A):
    n = len(A)
    best = n+1
    for r in range(n):
        dist, queue = {r: 0}, [r]
        for i in queue:
            for j, arc in enumerate(A[i]):
                if arc:
                    if j == r:
                        best = min(best, 1+dist[i])
                    if j not in dist:
                        queue.append(j)
                        dist[j] = dist[i]+1
    return best if best <= n else None


def strategy(A, q, x, y):
    n = len(A)
    assert len(x) == len(y) == n and min(x+y) >= 0 and sum(x) == sum(y) > 0
    M = shift(A, q)
    assert min(mm([x], tr(M))[0]) >= 1 >= max(mm([y], M)[0])
    return F(1, sum(x))


def cycles(A):
    """Simple directed cycles, rooted at their least label."""
    def visit(path):
        i = path[-1]
        if A[i][path[0]]:
            yield path
        for j in range(path[0]+1, len(A)):
            if A[i][j] and j not in path:
                yield from visit(path+(j,))
    for i in range(len(A)):
        yield from visit((i,))


def inventory(A):
    C = [frozenset(x) for x in cycles(A)]
    out = Counter()

    def extend(i, used, parts):
        out[tuple(sorted(parts, reverse=True))] += 1
        for j in range(i, len(C)):
            if C[j].isdisjoint(used):
                extend(j+1, used | C[j], parts+(len(C[j]),))
    extend(0, frozenset(), ())
    return out


# Dense integer polynomials in ascending order. Zero is the empty tuple.
def poly(a):
    a = list(a)
    while a and not a[-1]:
        a.pop()
    return tuple(a)


def plus(x, y, scale=1):
    z = list(x) + [0]*max(0, len(y)-len(x))
    for i, b in enumerate(y):
        z[i] += scale*b
    return poly(z)


def times(x, y):
    z = [0]*(len(x)+len(y))
    for i, a in enumerate(x):
        if a:
            for j, b in enumerate(y):
                z[i+j] += a*b
    return poly(z)


def ev(p, t):
    return sum(a*t**i for i, a in enumerate(p))


def pdet(M):
    @lru_cache(None)
    def rec(J):
        if not J:
            return (1,)
        row = M[len(M)-len(J)]
        a = ()
        for i, j in enumerate(J):
            if row[j]:
                a = plus(a, times(row[j], rec(J[:i]+J[i+1:])), (-1)**i)
        return a
    ans = rec(tuple(range(len(M))))
    rec.cache_clear()
    return ans


def pencil(A, sign=-1):
    return [[(1,) if i == j else ((0, sign) if b else ())
             for j, b in enumerate(row)] for i, row in enumerate(A)]


def rat_series(p, d, m):
    assert d[0] == 1
    out = []
    for j in range(m+1):
        out.append((p[j] if j < len(p) else 0) -
                   sum(d[k]*out[j-k] for k in range(1, min(j+1, len(d)))))
    return poly(out)


def sign_of(p):
    return (-1)**sum(v > w for i, v in enumerate(p) for w in p[i+1:])


def subsets(n):
    for k in range(n+1):
        yield from combinations(range(n), k)


def pairs(n):
    for I in subsets(n):
        for J in combinations(range(n), len(I)):
            yield I, J


def complement(n, I):
    return tuple(i for i in range(n) if i not in I)


def talaska(A, I, J, C):
    """Literal disjoint paths, then disjoint cycles. Return numerator and bare paths."""
    num, bare = [0]*(len(A)+1), [0]*(len(A)+1)

    def close(start, used, degree, sign):
        num[degree] += sign
        for i in range(start, len(C)):
            if not (C[i] & used):
                close(i+1, used | C[i], degree+len(C[i]), -sign)

    def extend(order, used, degree):
        if len(order) == len(I):
            s = sign_of(order)
            bare[degree] += s
            close(0, used, degree, s)
            return
        start = I[len(order)]
        if start in used:
            return

        def walk(v, seen, d):
            if v in J:
                extend(order+(v,), seen, d)
                return
            for w, b in enumerate(A[v]):
                if b and w not in seen and w not in I:
                    walk(w, seen | {w}, d+1)
        walk(start, used | {start}, degree)
    extend((), set(), 0)
    return poly(num), poly(bare)


def block_graph(B, children):
    labels = [i for i, H in enumerate(children) for _ in H]
    U = [eye(len(B))[i] for i in labels]
    D = mm(mm(U, B), tr(U))
    pos = 0
    for H in children:
        for i, row in enumerate(H):
            D[pos+i][pos:pos+len(H)] = row
        pos += len(H)
    return D, U


def check_woodbury(B, children, t):
    D, U = block_graph(B, children)
    Z = [[0]*len(D) for _ in D]
    offset, product_det = 0, 1
    for H in children:
        N = shift(H, -t)
        product_det *= determinant(N)
        for i, row in enumerate(inverse(N)):
            Z[offset+i][offset:offset+len(H)] = row
        offset += len(H)
    P = shift(mm(B, mm(mm(tr(U), Z), U)), -t)
    assert determinant(shift(D, -t)) == product_det*determinant(P)
    X = mm(mm(mm(Z, U), inverse(P)), B)
    assert add(Z, mm(X, mm(tr(U), Z)), t) == inverse(shift(D, -t))


def check_flows():
    total = 0
    singleton = [[0]]
    children = [[[0, 1], [0, 0]], singleton, [[0, 0], [0, 0]]]
    D, _ = block_graph(interval(3, 1), children)
    for q in range(2, 7):
        K = [interval(q+1, 1)] + [singleton]*(q-1) + [children[0]]
        for t in (F(1, 11), -q, q):
            check_woodbury(interval(q+1, 1), K, t)
    examples = [(2, D), (2, interval(5, 2)), (5, interval(6, 1)),
                (2, block_graph([[0, 0], [0, 0]], [interval(3, 1)]*2)[0]),
                (2, adj(4, [(0, 3), (1, 2)]))]
    for q, A in examples:
        n = len(A)
        C = list(map(set, cycles(A)))
        N, M = pencil(A), pencil(A, 1)
        d = pdet(N)
        assert poly(d[:q+1]) == (1,)
        assert talaska(A, (), (), C)[0] == d
        powers = [eye(n)]
        for _ in range(q+2):
            powers.append(mm(powers[-1], A))
        W = [[poly(P[i][j] for P in powers) for j in range(n)] for i in range(n)]
        R, score = inverse(shift(A, -q)), shift(A, q)
        chart = [a+b for a, b in zip(eye(n), R)]
        for I, J in pairs(n):
            Ic, Jc = complement(n, I), complement(n, J)
            num, bare = talaska(A, I, J, C)
            cofactor = pdet(sub(N, Jc, Ic))
            assert num == tuple((-1)**(sum(I)+sum(J))*a for a in cofactor)
            series = rat_series(num, d, q+2)
            assert series == poly(pdet(sub(W, I, J))[:q+3])
            assert poly(series[:q+1]) == poly(bare[:q+1])
            minor = determinant(sub(R, I, J))
            assert minor*ev(d, q) == ev(num, q)
            assert ev(pdet(sub(M, I, J)), q) == determinant(sub(score, I, J))
            chartcols = Ic + tuple(n+j for j in J)
            assert determinant(sub(chart, range(n), chartcols)) == sign_of(Ic+I)*minor
            total += 1
    for q, d in product(range(2, 8), (1, 2, 3)):
        n = q*d + 1
        A = interval(n, d)
        w = [F(1, n)]*n
        assert strategy(A, q, w, w) == 1
        R = inverse(shift(A, -F(1, d+1)))
        for i in range(n):
            assert R[i] == R[0][n-i:]+R[0][:n-i]
        det = determinant(shift(A, q))
        assert (det < 0) == (n % 2 == 0)
        ways = [1]+[0]*(n-1)
        for _ in range(q+1):
            ways = [sum(ways[(j-k) % n] for k in range(1, d+1)) for j in range(n)]
        assert ways[0] == comb(q+d-1, q)
    print(f"Flows: {total} rational minors, Taylor jets, Pluecker signs and score minors")


def is_tn(M):
    return all(determinant(sub(M, I, J)) >= 0 for I, J in pairs(len(M)))


def run_condition(A, t):
    """Interval closure, then the signed diagonal expansion on each directed run."""
    n = len(A)
    for i, row in enumerate(A):
        for j, edge in enumerate(row):
            if edge:
                for k in range(min(i, j)+1, max(i, j)):
                    if not (A[i][k] and A[k][j]):
                        return False
    for X in (A, tr(A)):
        for a in range(n-1):
            if a and X[a-1][a]:
                continue
            b = a
            while b < n-1 and X[b][b+1]:
                b += 1
            if b <= a+1:
                continue
            H = shift(sub(X, range(a, b+1), range(a, b+1)), 1)
            for I, J in pairs(len(H)):
                same = sorted(set(I) & set(J))
                value = 0
                for S in subsets(len(same)):
                    U = [same[k] for k in S]
                    K = [i for i in I if i not in U]
                    L = [j for j in J if j not in U]
                    e = sum(I.index(k)+J.index(k) for k in U)
                    m = determinant(sub(H, K, L))
                    assert m in (-1, 0, 1)
                    value += (-1)**e * m * (1-t)**len(U)*t**len(K)
                if value < 0:
                    return False
    return True


def oriented(n):
    pairs0 = list(combinations(range(n), 2))
    for pattern in product((-1, 0, 1), repeat=len(pairs0)):
        yield adj(n, [(i, j) if s > 0 else (j, i)
                      for s, (i, j) in zip(pattern, pairs0) if s])


def check_tn():
    count = 0
    for A in oriented(4):
        near = all(abs(i-j) <= 1 or not x
                   for i, row in enumerate(A) for j, x in enumerate(row))
        for t in (F(1, 5), 1, 2):
            assert is_tn(shift(A, t)) == run_condition(A, t)
            if t < 1:
                assert is_tn(shift(A, t)) == near
            if determinant(shift(A, -t)):
                assert is_tn(inverse(shift(A, -t))) == near
            W = add(shift(A, t), mm(A, A), t*t)
            if t != 1:
                assert is_tn(W) == (near and not any(map(any, mm(mm(A, A), A))))
            count += 1
    for q in range(2, 9):
        n = q+2
        W = [[int(0 <= j-i <= q) for j in range(n)] for i in range(n)]
        assert determinant(sub(W, (0, 1, q), (1, q, q+1))) == -1
        A = interval(q+1, 1)
        R = inverse(shift(A, -q))
        assert R[0][0] < 0
        assert determinant(sub(shift(A, q), (1, q), (0, 1))) == -q
    print(f"TN: {count} ordered tests plus long-run obstructions")



def _port_test(A, q, w, i, j):
    """Schur elimination, endpoint interpolation and the radical-free threshold."""
    P = (i, j)
    U = [k for k in range(len(A)) if k not in P]

    def pressure(x):
        return [[int(r == c) - q * h * z / (1 - h) for c, z in enumerate(row)]
                for r, (h, row) in enumerate(zip(x, A))]

    D = pressure(w)
    H = [[D[r][c] for c in U] for r in U]
    h = determinant(H)
    assert h > 0
    B = mm(mm([[A[r][c] for c in U] for r in P], inverse(H)),
           [[-D[r][c] for c in P] for r in U])
    K = [[A[r][c] + B[a][b] for b, c in enumerate(P)] for a, r in enumerate(P)]
    assert min(min(row) for row in K) >= 0
    a, b = w[i], w[j]
    s = a + b
    e, f = [1 - s - q * s * K[k][k] for k in range(2)]
    slope = 1 + q * (K[0][0] + K[1][1]) + q * q * determinant(K)
    assert e >= 0 and f >= 0
    for x in (a, s / 3, F(0), s):
        y = s - x
        t = w[:]
        t[i], t[j] = x, y
        E = determinant(pressure(t)) * (1 - x) * (1 - y) / h
        assert E == (x * e + y * f) / s + slope * x * y
    L = -s * s * slope - e - f
    return determinant(D), L, 4 * e * f


def _binary_transfer(q):
    """A shortest cycle and a ring of 4g binary layers share one vertex."""
    g = q + 1
    length = 4 * g
    poly = {}
    for anchor in (0, 1):
        for start in range(4):
            if anchor and start & 1:
                continue
            states = {start: 1}
            for step in range(1, length + 1):
                nxt = {}
                for old, count in states.items():
                    for new in ([start] if step == length else range(4)):
                        if old.bit_count() == new.bit_count():
                            nxt[new] = nxt.get(new, 0) + count * (1 + int(new == 3))
                states = nxt
            k = anchor * g + start.bit_count() * length
            poly[k] = poly.get(k, 0) + states[start]
    assert poly == {0: 1, g: 1, length: 2**length, 2*length: 2**length,
                    length+g: 2**(length-1)}
    cost = sum(c * F(q, g) * F(q, k-2)**(k-1) for k, c in poly.items() if k > g)
    assert cost <= 3 * 2**length * F(1, 4)**(length-1) < 1
    # Two moving vertices per layer yield one simple cycle exactly for odd parity.
    even, odd = 1, 0
    for _ in range(length):
        even, odd = even + odd, even + odd
    assert even == odd == poly[2*length] // 2
    # An outside vertex in layer zero excludes the shared vertex. Else both
    # choices in layer zero remain, with half of the one-track tours apiece.
    for through, avoiding in ((0, 2**(length-1)), (2**(length-2), 2**(length-2))):
        load = (F(q*through, length-1) + F(q*avoiding, length)) * F(q, length-2)**(length-1)
        load += F(q*odd, 2*length-1) * F(q, 2*length-2)**(2*length-1)
        assert 0 < load < 1
    # Independent strict dual, supported away from the shared layer.
    edges = [(i, (i+1) % g) for i in range(g)]
    blocks = [[0, g]] + [[g+2*i-1, g+2*i] for i in range(1, length)]
    for X, Y in zip(blocks, blocks[1:] + blocks[:1]):
        edges.extend((i, j) for i in X for j in Y)
    A = adj(g + 2*length - 1, edges)
    rows = [0]*(g+1) + [1]*(2*length - 2)
    assert max(b + q*sum(a*x for a, x in zip(col, rows))
               for b, col in zip(rows, tr(A))) == 1 + 2*q < sum(rows)


def _detour_test(q):
    """An optional extra vertex on every edge gives all 2^g extensions."""
    g = q + 1
    edges = []
    for i in range(g):
        j = (i + 1) % g
        edges.extend(((i, j), (i, i+g), (i+g, j)))
    A = adj(2*g, edges)
    assert girth(A) == g
    x = [F(1, q)]*g + [0]*g
    assert strategy(A, q, x, x[::-1]) == F(q, g)
    law = [F(2*i + 1, (2*g)**2) for i in range(2*g)]
    odds = [q*a/(1-a) for a in law]
    counts, total = {(): 1}, F(0)
    for mask in range(1 << g):
        C = []
        for i in range(g):
            C.append(i)
            if mask >> i & 1:
                C.append(i+g)
        v = F(1)
        for i, j in zip(C, C[1:] + C[:1]):
            assert A[i][j]
            v *= odds[i]
        total += v
        key = (len(C),)
        counts[key] = counts.get(key, 0) + 1
    if g <= 5:
        assert inventory(A) == counts
    assert 0 < total < sum(law[:g])
    assert sum(c * F(q, g) * F(q, k[0]-2)**(k[0]-1)
               for k, c in counts.items() if k and k[0] > g) > 1


def check_criteria():
    pairs = 0
    for q in range(2, 9):
        g = q + 1
        _binary_transfer(q)
        _detour_test(q)
        A = interval(g, 1)
        w = [F(1, g)] * g
        assert strategy(A, q, w, w) == 1
        # Basic cycle-count bound at its sharp value and with strict slack.
        for m in (g, g+1):
            M = interval(m, 1)
            assert inventory(M) == {(): 1, (m,): 1}
            assert (F(q, m-1)**m == 1) == (m == g)
            u = [F(1, g)]*m
            assert strategy(M, q, u, u) == F(g, m)
        # Replace slot zero by an edge g -> 0, preserving both outer joins.
        B = adj(g+1, [(i, (i+1) % g) for i in range(g)] +
                [(g-1, g), (g, 0), (g, 1)])
        assert strategy(B, q, w+[0], w+[0]) == 1
        u = [w[0]/2] + w[1:] + [w[0]/2]
        r = F(q, 2*q+1)
        for j in range(1, g):
            d, L, p = _port_test(A, q, w, 0, j)
            assert d == 0 and L >= 0 and L*L == p
            pairs += 1
        for i in range(g):
            for j in range(i+1, g+1):
                d, L, p = _port_test(B, q, u, i, j)
                assert d == 1 - 2*r - r*r
                assert (d < 0) == (q*q > 2*q+1)
                if d < 0:
                    assert L > 0 and L*L > p
                pairs += 1
    print(f"Criteria: {pairs} two-port tests, 7 binary-ring transfers and detour families")



def fz_seed(B, C, G, k):
    """Principal bottom block, with b_ij > 0 for i -> j."""
    n = len(B)
    old = [row[k] for row in C]
    eps = 1 if min(old) >= 0 else -1
    assert any(old) and all(eps * z >= 0 for z in old)
    E = eye(n)
    E[k] = [-1 if j == k else max(0, eps * B[k][j]) for j in range(n)]
    D, H, T = mm(C, E), mm(G, tr(E)), mutate(B, k)
    assert mm(tr(D), H) == eye(n) and mm(mm(tr(E), B), E) == T
    # Independent bottom-block update without sign coherence.
    for i in range(n):
        for j in range(n):
            a, b = C[i][k], B[k][j]
            assert D[i][j] == (-a if j == k else
                                C[i][j] + max(a, 0)*max(b, 0) - min(a, 0)*min(b, 0))
    return T, D, H, old


def fz_poly(U):
    """det(tU-U^T), highest coefficient first, by Newton identities."""
    n = len(U)
    V = eye(n)
    for i in reversed(range(n)):
        for j in range(i + 1, n):
            V[i][j] = -sum(U[i][k]*V[k][j] for k in range(i+1, j+1))
    assert mm(U, V) == eye(n)
    T = mm(tr(U), V)
    power, traces, coeff = eye(n), [0], [1]
    for k in range(1, n+1):
        power = mm(power, T)
        traces.append(sum(power[i][i] for i in range(n)))
        z = -sum(coeff[k-j]*traces[j] for j in range(1, k+1))
        assert z % k == 0
        coeff.append(z // k)
    assert coeff == [(-1)**n * c for c in reversed(coeff)]
    for t in (-1, 1, 2):
        assert sum(c*t**(n-i) for i, c in enumerate(coeff)) == determinant(
            [[t*U[i][j] - U[j][i] for j in range(n)] for i in range(n)])
    return coeff


def fz_local():
    # Double arrow constraint. Every incompatible third vertex reaches height 3.
    for a in range(-2, 3):
        for b in range(-2, 3):
            if a + b == 0:
                continue
            B = [[0, 2, a], [-2, 0, b], [-a, -b, 0]]
            layer = [B]
            for _ in range(4):
                layer = [mutate(X, k) for X in layer for k in range(3)]
                if any(max(map(max, X)) >= 3 for X in layer):
                    break
            else:
                raise AssertionError((a, b))
    # Shortest-gap contraction in the one-sided attachment argument.
    for g in range(4, 13):
        for h in range(1, g//2 + 1):
            if g-h+1 < 4:
                assert 2*h == g == 4
                continue
            B = exchange(adj(g+1, [(i, (i+1) % g) for i in range(g)] +
                                 [(0, g), (h, g)]))
            for k in range(1, h+1):
                B = mutate(B, k)
            assert B[0][g] == 2 and B[g-1][0] == 1 and B[g][g-1] == 0
    rim = [(i, (i+1) % 4) for i in range(4)] + [(0, 4), (2, 4)]
    for code in range(3**5):
        z = [code // (3**i) % 3 - 1 for i in range(5)]
        E = rim + [(i, 5) if a > 0 else (5, i) for i, a in enumerate(z) if a]
        B = mutate(mutate(exchange(adj(6, E)), 0), 3)
        assert B[2][4] == 2 and B[2][5]+B[4][5] == sum(z)-z[1]
        if z[4] == 1 and min(z[0], z[2]) >= 0 and z[1] == z[3] and sum(z) == z[1]:
            assert z == [0, -1, 0, -1, 1]
    E = rim + [(4, 5), (5, 1), (5, 3)]
    A = adj(6, E)
    assert girth(A) == 4
    assert all(sum(A[i][j] for i in (1, 3, 4, 5)) <= 1 for j in range(6))
    for a in range(-1, 2):
        for b in range(-1, 2):
            z = [a, b, a, b, -2*a-b, -2*b-a]
            if any(z) and max(map(abs, z)) <= 1:
                arcs = [(i, 6) if c > 0 else (6, i) for i, c in enumerate(z) if c]
                assert girth(adj(7, E + arcs)) == 3


def check_mutation():
    fz_local()
    for n in range(3, 13):
        B, C, G = exchange(interval(n, 1)), eye(n), eye(n)
        seq = list(range(n)) + list(range(n-3, -1, -1))
        roots = [[int(i <= k) for i in range(n)] for k in range(n-1)]
        roots += [eye(n)[k] for k in range(n-1, 0, -1)]
        assert len(seq) == len(roots) == 2*n-2
        for s, (k, root) in enumerate(zip(seq, roots)):
            B, C, G, c = fz_seed(B, C, G, k)
            assert c == root
            if s == n-3:
                assert girth([[int(z > 0) for z in row] for row in B]) is None
        perm = list(range(1, n-1)) + [0, n-1]
        assert tr(C) == [[-int(i == j) for i in range(n)] for j in perm]
        assert G == C
    count = 0
    for q in range(2, 8):
        for d in range(1, 5):
            n = q*d + 1
            B = exchange(interval(n, d))
            U = [[int(i == j) - (B[i][j] if i < j else 0)
                  for j in range(n)] for i in range(n)]
            if d > 1:
                T, C, G = B, eye(n), eye(n)
                for k in range(3):
                    T, C, G, c = fz_seed(T, C, G, k)
                    assert min(c) >= 0
                assert T[-1][0] == 4 + B[-1][2]
                assert girth([[int(x > 0) for x in row] for row in T]) == 3
                for k in (2, 1, 0):
                    T, C, G, c = fz_seed(T, C, G, k)
                    assert max(c) <= 0
                assert T == B and C == G == eye(n)
            if n > 17:
                continue
            coeff = fz_poly(U)
            count += 1
            m = n + coeff[1]
            if d == 1:
                assert coeff == [1, -1] + [0]*(n-3) + [(-1)**(n-1), (-1)**n]
                continue
            f = [1]
            for j in range(1, n):
                f.append(sum(f[-d:]))
            assert m == sum((n-h)*2**(h-1) - h*(f[n-h] -
                       (d-h+2)*2**(d-h)//2) for h in range(1, d+1))
            if n == 5:
                x = [1, 2, 2, 1, 0]
                assert m == 4 and sum(2*x[i]*U[i][j]*x[j]
                                     for i in range(n) for j in range(n)) == -2
            else:
                assert m < n-1
    print(f"FZ: 10 green words, 24 interval seeds, {count} Alexander polynomials,"
          " rank-three and attachment tests passed")



def fz_dist(A, roots):
    dist = [None] * len(A)
    todo = list(roots)
    for i in todo:
        dist[i] = 0
    for i in todo:
        for j, arc in enumerate(A[i]):
            if arc and dist[j] is None:
                dist[j] = dist[i]+1
                todo.append(j)
    return dist


def fz_shortcut_law():
    pairs = [(i, j) for i in range(4) for j in range(i+1, 4)]
    for code in range(3**len(pairs)):
        A = adj(4, [])
        for h, (i, j) in enumerate(pairs):
            s = (code // (3**h)) % 3
            A[i][j], A[j][i] = int(s == 1), int(s == 2)
        B = exchange(A)
        for k in range(4):
            X = [i for i in range(4) if A[i][k]]
            Y = [i for i in range(4) if A[k][i]]
            T = mutate(B, k)
            assert mutate(T, k) == B
            actual = girth([[int(x > 0) for x in row] for row in T])
            if any(not A[j][i] for i in X for j in Y):
                assert actual == 3
            else:
                H = [[int(A[i][j] and k not in (i, j) and not (i in Y and j in X))
                      for j in range(4)] for i in range(4)]
                dist = fz_dist(H, X)
                candidates = [2+dist[j] for j in Y if dist[j] is not None]
                if girth(H) is not None:
                    candidates.append(girth(H))
                assert actual == min(candidates, default=None)


def check_fz_geometry():
    fz_shortcut_law()
    balls = 0
    for q in range(2, 9):
        for d in range(1, 5):
            n = q*d+1
            A, V = interval(n, d), range(n)
            for r in V:
                dist = fz_dist(A, [r])
                assert dist == [((j-r) % n + d-1)//d for j in V]
                sign = [1 if j >= r else -1 for j in V]
                for i in V:
                    for j in V:
                        if A[i][j] and max(dist[i], dist[j]) < q:
                            assert (1 if j < i else -1)*sign[i]*sign[j] == -1
                            assert (i-r) % n < (j-r) % n
                rows = [(r+k*d) % n for k in range(q)]
                assert all(sum(A[i][j] for i in rows) == int(j != r) for j in V)
                balls += 1
        # A cyclic order with one position replaced by a single arrow.
        g = q+1
        E = [(i, (i+1) % g) for i in range(g)] + [(0, g), (g, 2), (g, 1)]
        A = adj(g+1, E)
        assert girth(A) == g
        order = [g, 1] + list(range(2, g))
        for i, x in enumerate(order):
            assert not any(A[x][y] for y in order[:i+1])
        dist = fz_dist(A, [0])
        rows = [0] + [next(x for x in reversed(order) if dist[x] <= h)
                      for h in range(1, q)] + [order[-1]]
        assert len(set(rows)) == g
        assert all(sum(A[i][j] for i in rows) <= 1 for j in range(g+1))
        w = [F(1, g)]*g + [F(0)]
        assert strategy(A, q, w, w) == 1
    print(f"FZ geometry: 2916 one-step mutations, {balls} switched balls, 7 feedback graphs")


def _same_ports(A, B, left, right, cycles):
    """Common denominator from cycle inventories, adjugates from n coefficients."""
    n = len(A)
    assert n == len(B) and inventory(A) == inventory(B) == cycles

    for M in (A, B, tr(A), tr(B)):
        reached = {0}
        queue = [0]
        for i in queue:
            for j, t in enumerate(M[i]):
                if t and j not in reached:
                    reached.add(j)
                    queue.append(j)
        assert len(reached) == n

    # The first two moments with just one hidden vertex reconstruct its star.
    for M in (A, B):
        square = mm(M, M)
        for k in range(n):
            S = complement(n, (k,))
            H = sub(M, S, S)
            diff = add(sub(square, S, S), mm(H, H), -1)
            assert [int(any(row)) for row in diff] == [M[i][k] for i in S]
            assert [int(any(col)) for col in tr(diff)] == [M[k][i] for i in S]

    def moments(M, ports):
        incoming = [[i for i in range(n) if M[i][j]] for j in range(n)]
        identity = eye(n)
        W = [identity[i] for i in ports]
        for _ in range(n):
            yield [[row[j] for j in ports] for row in W]
            W = [[sum(row[i] for i in pred) for pred in incoming] for row in W]

    for X, Y in zip(moments(A, left), moments(B, right)):
        assert X == Y
    t = F(1, n + 1)
    assert resolvent(A, left, left, t) == resolvent(B, right, right, t)


def _gateway(q):
    h = q + 1
    u, a, b, c, d = range(h, h + 5)
    n = h + 5
    edges = [(i, (i + 1) % h) for i in range(h)] + [(0, u)]
    edges += [(u, i) for i in (1, 2, a, b, c, d)]
    edges += [(i, 1) for i in (a, b, c, d)] + [(c, 2)]
    edges += [(i, 3 % h) for i in (b, c, d)]
    A, B = [adj(n, edges + [(i, 2)]) for i in (a, b)]
    assert girth(A) == girth(B) == h
    ports = [i for i in range(n) if i not in (a, b)]
    _same_ports(A, B, ports, ports, {(): 1, (h,): 5, (h + 1,): 3, (h + 2,): 4})
    T = eye(n)
    T[c][a], T[d][a], T[c][b], T[d][b] = -1, 1, 1, -1
    assert mm(mm(tr(T), A), T) == B
    assert mm(mm(tr(T), exchange(A)), T) == exchange(B)
    w = [F(1, h)] * h + [0] * 5
    assert strategy(A, q, w, w) == 1
    x, y = [0] * n, [0] * n
    r = F(0)
    for i, j in zip([*range(1, h), 0], [*range(q, 0, -1), a]):
        r = (1 - r) / q
        x[i] = y[j] = r
    assert strategy(B, q, x, y) == h / (h + r) < 1


def _cactus(L, m, s):
    U = list(range(L, L + m - 1))
    V = list(range(L + m - 1, L + m + s - 2))
    edges = []
    for cycle in (list(range(L)), [0] + U, [1] + V):
        edges.extend(zip(cycle, cycle[1:] + cycle[:1]))
    return adj(L + m + s - 2, edges), U, V


def _reverse_mutations(A, word):
    """Reduce to a tree, reverse its edges by source flips, undo the reduction."""
    B = exchange(A)
    for k in word:
        B = mutate(B, k)
    n = len(B)
    assert sum(abs(t) for row in B for t in row) == 2 * (n - 1)
    height = {0: 0}
    queue = [0]
    for i in queue:
        for j, t in enumerate(B[i]):
            if t and j not in height:
                height[j] = height[i] - t
                queue.append(j)
    assert len(height) == n
    # Along each i -> j both ends flip in order, then i flips once more.
    order = sorted(range(n), key=height.get, reverse=True)
    for level in range(min(height.values()) + 1, max(height.values()) + 1):
        for k in order:
            if height[k] >= level:
                assert min(B[k]) == 0
                B = mutate(B, k)
    for k in reversed(word):
        B = mutate(B, k)
    assert B == tr(exchange(A))


def _cactus_values(q):
    L = 2 * q + 1
    A, U, V = _cactus(L, L, L + 1)
    B, J, K = _cactus(L, L + 1, L)
    n = len(A)
    assert girth(A) == girth(B) == L
    sigma = [(1 - i) % L for i in range(L)] + K[::-1] + J[::-1]
    assert [[B[i][j] for j in sigma] for i in sigma] == tr(A)
    _same_ports(A, B, [1] + V, [0] + J,
                {(): 1, (L,): 2, (L + 1,): 1, (L + 1, L): 1})
    _reverse_mutations(A, list(range(2, L)) + U[:-1] + V[:-1])
    c, r = F(1, q + 1), F(1, q ** L)
    f = [c * (1 - F(-1, q) ** i) for i in range(2 * L)]
    x = [f[2 * L - 1]] + f[L:2 * L - 1] + f[:L - 1] + f[:L]
    y = [0] + f[1:L][::-1] + f[:L - 1][::-1] + f[L:2 * L][::-1]
    ZA = sum(f[:L - 1]) + sum(f)
    assert strategy(A, q, x, y) == 1 / ZA < 1

    u = c * (1 + r) / (2 + r)
    p = [c + (u - c) * F(-1, q) ** i for i in range(L + 1)]
    v, z = p[L - 2:L]
    assert p[L] == 2 * u and v >= f[L] >= u
    x = [v, z] + p[:L - 2] + f[:L] + p[:L - 1]
    y = [u, z] + p[1:L - 1][::-1] + f[:L][::-1] + p[:L - 1][::-1]
    ZB = sum(f[:L]) + 2 * sum(p[:L - 1]) + z
    assert len(x) == len(y) == n
    assert strategy(B, q, x, y) == 1 / ZB < 1
    assert ZA - ZB == c * q * r * (1 + r) * (q + 2 + r) / ((q + 1) * (2 + r)) > 0


def check_blindness():
    for q in range(2, 9):
        _gateway(q)
    for q in range(2, 6):
        _cactus_values(q)
    print("Blindness: 7 gateway pairs, 4 cactus pairs, exact transfers, games and mutations")


def partitions(n, cap=None):
    if n == 0:
        yield ()
        return
    for k in range(min(n, cap or n), 0, -1):
        for tail in partitions(n-k, k):
            yield (k,)+tail


@lru_cache(None)
def alternant(beta, mu):
    """Frobenius coefficient formula. Lower one exponent per power sum."""
    if not mu:
        return sign_of(beta[::-1])
    v = 0
    for i, b in enumerate(beta):
        if b >= mu[0] and b-mu[0] not in beta:
            a = beta[:i]+(b-mu[0],)+beta[i+1:]
            v += sign_of(a[::-1])*alternant(tuple(sorted(a, reverse=True)), mu[1:])
    return v


def chi(lam, mu):
    return alternant(tuple(x+len(lam)-1-i for i, x in enumerate(lam)), mu)


def zmu(mu):
    return prod(j**m*factorial(m) for j, m in Counter(mu).items())


def immanants(A):
    n = len(A)
    Z = inventory(A)
    ans = {}
    for lam in partitions(n):
        p = [0]*(n+1)
        for t, c in Z.items():
            k = sum(t)
            p[k] += c*chi(lam, t+(1,)*(n-k))
        ans[lam] = poly(p)
    return ans


def permanent(M):
    # Ryser, independent of the cycle enumeration.
    n = len(M)
    return sum((-1)**(n-len(J))*prod(sum(r[j] for j in J) for r in M)
               for J in subsets(n))


def transfer(n, d, t, S):
    Z = 0
    for start in range(1 << d):
        dp = {start: 1}
        for i in range(n):
            nxt = Counter()
            for mask, c in dp.items():
                for j in range(d+1 if i in S else 1):
                    if mask >> j & 1 or (j and not mask & 1):
                        continue
                    nxt[(mask | (1 << j)) >> 1] += c*(t if j else 1)
            dp = nxt
        Z += dp[start]
    return Z


def rook_cycle(children, t, S):
    """Cyclic base. The number exported from each child must be the same."""
    tables, start = [], 0
    for H in children:
        U = [i for i in range(len(H)) if start+i in S]
        X = sub(shift(H, t), U, U)
        tab = Counter()
        for I, J in pairs(len(X)):
            tab[len(X)-len(I)] += permanent(sub(X, I, J))
        tables.append(tab)
        start += len(H)
    return sum(prod(T[k]*factorial(k)*t**k for T in tables)
               for k in range(1+min(max(T) for T in tables)))


def check_characters():
    for n in range(1, 10):
        P = list(partitions(n))
        X = [[chi(a, b) for b in P] for a in P]
        assert mm(tr(X), X) == [[int(u == v)*zmu(u) for u in P] for v in P]
        for mu in P:
            h, r = (1,), (1,)
            for k in mu:
                h = times(h, (1,)+(0,)*(k-1)+(-(-1)**k,))
                r = times(r, (1,)+(0,)*(k-1)+(1,))
            assert times((1, 1), tuple(chi((n-j,)+(1,)*j, mu) for j in range(n))) == h
            for j in range(1, n//2+1):
                assert chi((n-j, j), mu) == r[j]-r[j-1]
    examples = []
    for q, d in ((2, 1), (2, 2), (3, 2), (2, 3), (4, 2), (8, 1)):
        n = q*d+1
        examples.append((interval(n, d), q, lambda S, n=n, d=d, q=q: transfer(n, d, q, S)))
    for q in (2, 3, 4):
        H = [interval(q+1, 1)] + [[[0]]]*q
        examples.append((block_graph(interval(q+1, 1), H)[0], q,
                         lambda S, H=H, q=q: rook_cycle(H, q, S)))
    H = [adj(2, [(0, 1)]), adj(2, []), interval(3, 1)]
    examples.append((block_graph(interval(3, 1), H)[0], 2, lambda S: rook_cycle(H, 2, S)))
    count = 0
    for A, q, per in examples:
        n, M, Z = len(A), shift(A, q), immanants(A)
        assert girth(A) > q
        assert Z[(1,)*n] == pdet(pencil(A, 1))
        a, b = [0]*(n+1), [0]*(n+1)
        for S in subsets(n):
            X, T = sub(M, S, S), complement(n, S)
            p = per(T)
            assert p == permanent(sub(M, T, T))
            a[len(S)] += determinant(X)*p
            b[len(S)] += permanent(X)*p
        for r in range(n):
            h = ev(Z[(n-r,)+(1,)*r], q)
            assert a[r] == h + (ev(Z[(n-r+1,)+(1,)*(r-1)], q) if r else 0)
        for r in range(1, n//2+1):
            assert b[r]-b[r-1] == ev(Z[(n-r, r)], q)
        for p in Z.values():
            assert poly(p[:q+1]) == (p[0],)
            assert abs(ev(p, q)) <= p[0]*b[0]
            count += 1
    for q in range(2, 13):
        m = 2*q+1
        assert 1-F(q**m, m-1) < 0 < 1+q**m
        for k in (m, m+1):
            assert determinant(shift(interval(k, 1), q)) == 1-(-q)**k
        # Eliminate the unique common vertex of an odd/even bouquet.
        edges = [(i, (i+1) % m) for i in range(m)]
        path = [0] + list(range(m, 2*m)) + [0]
        A = adj(2*m, edges+list(zip(path, path[1:])))
        assert inventory(A) == {(): 1, (m,): 1, (m+1,): 1}
        assert determinant(shift(A, q)) == 1+q**m-q**(m+1) < 0
    print(f"Characters: S_1 through S_9, {count} immanant polynomials, 10 transfer tests")


def check_supplement():
    # Every quotient in (4), including paths with zero edges.
    quotient_count = 0
    for q, d in ((2, 2), (3, 2), (5, 1)):
        A = interval(q*d+1, d)
        C = list(map(set, cycles(A)))
        D = pdet(pencil(A))
        for S in subsets(len(A)):
            T = complement(len(A), S)
            P = pdet(pencil(sub(A, T, T)))
            h = 2*q+1
            r = [1]+[0]*h
            for c in C:
                if len(c) <= h and not c.isdisjoint(S):
                    r[len(c)] += 1
            assert rat_series(P, D, h) == poly(r)
            assert min(rat_series(P, D, 3*h)) >= 0
            quotient_count += 1

    for q in range(2, 11):
        m = 2*q+1
        # Split one rim slot into two independent vertices.
        A = block_graph(interval(m, 1), [adj(2, [])]+[[[0]]]*(m-1))[0]
        assert inventory(A) == {(): 1, (m,): 2}
        n = m+1
        assert chi((n-2, 2), (m, 1)) == -1
        assert n*(n-3)//2 - 2*q**m < 0
        assert determinant(shift(A, q)) == 1 + 2*q**m
        # KL cover c = w s_(m-1). The only other supported permutation is e.
        w, c = list(range(1, m-1))+[0, m-1], list(range(1, m))+[0]
        assert w[:-2]+w[-2:][::-1] == c
        assert sign_of(w)*sign_of(c) == -1
        cycle = shift(interval(m, 1), q)
        assert -prod(cycle[i][j] for i, j in enumerate(c)) == -q**m
        for t in (1, q):
            W = [[t**(j-i) if 0 <= j-i <= q else 0
                  for j in range(q+2)] for i in range(q+2)]
            rows, cols = (0, 1, q), (1, q, q+1)
            assert determinant(sub(W, rows, cols)) == -t**(q+1)
            W[0][-1] = t
            assert determinant(sub(W, rows, cols)) == t-t**(q+1)
        for d in (1, 2, 3, 4):
            n = q*d+1
            A = interval(n, d)
            B, C, G = exchange(A), eye(n), eye(n)
            for k in range(d+1):
                B, C, G, col = fz_seed(B, C, G, k)
                assert col == [2**(k-j-1) if j < k else int(k == j) for j in range(n)]
            if d >= 2:
                last, comp = n-d-1, [1]
                for i in range(1, last+1):
                    comp.append(sum(comp[-d:]))
                B, C, G = exchange(A), eye(n), eye(n)
                cross = [[] for _ in range(d)]
                for k in range(n):
                    if k <= last:
                        expected = comp[:k+1][::-1]+[0]*(n-k-1)
                        for j, values in enumerate(cross, 1):
                            r = int(k < j)-int(k >= last+j-d)+sum(values[-d:])
                            assert r == B[last+j][k] >= 0
                            values.append(r)
                    else:
                        expected = [2**(k-i-1) if last < i < k else int(k == i)
                                    for i in range(n)]
                    B, C, G, col = fz_seed(B, C, G, k)
                    assert col == expected
                    if k == 0:
                        tri = (n-1, 1, 0)
                    elif k <= last:
                        tri = (n-1, max(0, k-2), k)
                    elif k == last+1 and last == d:
                        tri = (last, n-1, 0)
                    else:
                        tri = (k, last, 0)
                    assert all(B[i][j] > 0 for i, j in zip(tri, tri[1:]+tri[:1]))
            # First row of W_q from its step polynomial, without cancellation.
            row, term = [1]+[0]*(n-1), [1]
            for _ in range(q):
                term = times(term, (0,)+(1,)*d)
                row = list(plus(row, term))
            assert (len(set(row)) == 1) == (d == 1)
    print(f"Corrections: {quotient_count} determinant quotients, 9 sign families, 36 green prefixes, 27 full sweeps")


def check_signs():
    """Check the sign equations and switching without assuming an interval model."""
    passed = balls = 0
    for A in oriented(4):
        V = tuple(range(4))
        T = tr(A)
        edges = [(i, j) for i, j in combinations(V, 2) if A[i][j] or T[i][j]]
        constraints = []
        for S in subsets(4):
            if len(S) < 3:
                continue
            if not all(sum(A[i][j]+T[i][j] for j in S) == 2 for i in S):
                continue
            mask = sum(1 << k for k, (i, j) in enumerate(edges) if i in S and j in S)
            directed = all(sum(A[i][j] for j in S) == 1 for i in S)
            constraints.append((mask, directed))
        signs = next((s for s in range(1 << len(edges))
                      if all((s & m).bit_count() % 2 == t for m, t in constraints)), None)
        if signs is None:
            continue
        passed += 1
        q = (girth(A) or 5)-1
        for X in (A, T):
            for r in V:
                levels, flip, queue = {r: 0}, {r: 0}, [r]
                for i in queue:
                    if levels[i] == q-1:
                        continue
                    for j in V:
                        if X[i][j] and j not in levels:
                            k = edges.index((min(i, j), max(i, j)))
                            levels[j] = levels[i]+1
                            flip[j] = flip[i] ^ ((signs >> k) & 1)
                            queue.append(j)
                for k, (i, j) in enumerate(edges):
                    if i in levels and j in levels:
                        assert flip[i] ^ flip[j] == ((signs >> k) & 1)
                assert girth(sub(X, queue, queue)) is None
                if all(map(any, X)):
                    chosen = []
                    for h in range(q):
                        S = [i for i in queue if levels[i] <= h]
                        chosen.append(next(i for i in S if not any(X[i][j] for j in S)))
                    assert len(set(chosen)) == q
                    assert all(sum(X[i][j] for i in chosen) <= int(j != r) for j in V)
                balls += 1
    # Independent breadth-first distance to a red seed on the smallest circuits.
    for n in range(3, 6):
        start = (exchange(interval(n, 1)), eye(n))
        states, seen = [start], set()
        for depth in range(2*n-1):
            if any(all(max(row) <= 0 for row in C) for B, C in states):
                assert depth == 2*n-2
                break
            nxt = []
            for B, C in states:
                for k in range(n):
                    eps = 1 if min(row[k] for row in C) >= 0 else -1
                    E = eye(n)
                    E[k] = [-1 if j == k else max(0, eps * B[k][j]) for j in range(n)]
                    D = mm(C, E)
                    key = tuple(sorted(zip(*D)))
                    if key not in seen:
                        seen.add(key)
                        nxt.append((mutate(B, k), D))
            states = nxt
        else:
            raise AssertionError("missing red seed")
    print(f"Signs: {passed} admissible orientations, {balls} balls, 3 exact red distances")


if __name__ == "__main__":
    if not __debug__:
        sys.exit("Run without -O so that all checks execute.")
    check_flows()
    check_tn()
    check_signs()
    check_supplement()
    check_characters()
    check_criteria()
    check_mutation()
    check_fz_geometry()
    check_blindness()
    rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    assert rss*1024 < 600_000_000
    print(f"PASS. Linux peak RSS {rss} KiB.")
