"""DATG 109. Exact finite controls, independent of any input files."""
from fractions import Fraction as F
from math import gcd, lcm


def subsets(n, size=None):
    # Fixed-size subsets in colexicographic order.
    if size is None:
        for k in range(n + 1):
            yield from subsets(n, k)
    elif size == 0:
        yield ()
    elif size <= n:
        for last in range(size - 1, n):
            for earlier in subsets(last, size - 1):
                yield earlier + (last,)


def dot(a, b):
    return sum(x * y for x, y in zip(a, b, strict=True))


def tr(A):
    return [list(row) for row in zip(*A, strict=True)]


def mv(A, v):
    return [dot(row, v) for row in A]


def mm(A, B):
    cols = tr(B)
    return [[dot(row, col) for col in cols] for row in A]


def eye(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def block(A, rows, cols):
    return [[A[i][j] for j in cols] for i in rows]


def elim(A, B):
    """Return determinant and solution to AX=B, with a singular sentinel."""
    n = len(A)
    Z = [list(map(F, row + b)) for row, b in zip(A, B, strict=True)]
    det = F(1)
    for j in range(n):
        pivot = next((i for i in range(j, n) if Z[i][j]), None)
        if pivot is None:
            return F(0), None
        if pivot != j:
            Z[j], Z[pivot] = Z[pivot], Z[j]
            det = -det
        row = Z[j]
        d = row[j]
        det *= d
        row[j:] = [v / d for v in row[j:]]
        for i, other in enumerate(Z):
            if i != j and other[j]:
                c = other[j]
                other[j:] = [other[k] - c * row[k] for k in range(j, len(row))]
    return det, [row[n:] for row in Z]


def inv(A):
    return elim(A, eye(len(A)))


def solve(A, b=None):
    if b is None:
        b = [1] * len(A)
    _, U = elim(A, [[v] for v in b])
    return None if U is None else [r[0] for r in U]


def det(A):
    # Fraction-free elimination for the integral minor and cycle checks.
    Z = [row[:] for row in A]
    n, sign, prev = len(Z), 1, 1
    for k in range(n):
        i = next((i for i in range(k, n) if Z[i][k]), None)
        if i is None:
            return 0
        if i != k:
            Z[i], Z[k] = Z[k], Z[i]
            sign = -sign
        d = Z[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                value = Z[i][j] * d - Z[i][k] * Z[k][j]
                assert value % prev == 0
                Z[i][j] = value // prev
        prev = d
    return prev * sign


def residue(x, m):
    x = F(x)
    return (x.numerator * pow(x.denominator, -1, m)) % m


def mat(G, q, centered=False):
    return [[int(i == j) + q * (j in row) - int(centered)
             for j in range(len(G))] for i, row in enumerate(G)]


def rev(G):
    H = [set() for _ in G]
    for i, row in enumerate(G):
        for j in row:
            H[j].add(i)
    return H


def interval(n, d):
    return [{(i + j) % n for j in range(1, d + 1)} for i in range(n)]


def reach(G, start):
    seen, todo = {start}, [start]
    while todo:
        for j in G[todo.pop()] - seen:
            seen.add(j)
            todo.append(j)
    return seen


def strong(G):
    return all(G) and len(reach(G, 0)) == len(G) == len(reach(rev(G), 0))


def free(G, q):
    for i in range(len(G)):
        todo, seen = {i}, {i}
        for _ in range(q):
            nxt = set().union(*(G[j] for j in todo))
            if i in nxt:
                return False
            todo = nxt - seen
            if not todo:
                break
            seen.update(todo)
    return True


def prime(G):
    # A module containing a pair must absorb all its exterior distinguishers.
    # It suffices to try pairs in one exit set on a strong graph.
    n = len(G)
    I = rev(G)
    dif = [[sum(1 << v for v in ((G[i] ^ G[j]) | (I[i] ^ I[j])))
            for j in range(n)] for i in range(n)]
    full = (1 << n) - 1
    for i, j in {(a, b) for row in G for a in row for b in row if a < b}:
        closed, todo = 1 << i, 1 << j
        while todo and closed != full:
            bit = todo & -todo
            closed |= bit
            todo = (todo | dif[i][bit.bit_length() - 1]) & ~closed
        if closed != full:
            return False
    return True


def incidence_levels(G, q):
    """B1 label filter. Merge tails first, solve one recurrence per component."""
    I = rev(G)
    if not all(I):
        return None
    labels = [-1] * len(G)
    reps = []
    for i in range(len(G)):
        if labels[i] >= 0:
            continue
        a = len(reps)
        reps.append(i)
        todo = [i]
        labels[i] = a
        while todo:
            v = todo.pop()
            for j in G[v]:
                for k in I[j]:
                    if labels[k] < 0:
                        labels[k] = a
                        todo.append(k)
    if len(reps) > q + 1:
        return None
    B = eye(len(reps))
    for a, i in enumerate(reps):
        B[a][labels[min(I[i])]] += q * len(I[i])
    t = solve(B)
    b = [t[a] for a in labels]
    if min(b) <= 0 or sum(b) != 1:
        return None
    if any(b[j] + q * len(row) * b[min(row)] != 1 for j, row in enumerate(I)):
        return None
    L = lcm(*(v.denominator for v in b))
    w = [int(v * L) for v in b]
    assert gcd(*w) == 1 and len(set(w)) <= q
    assert all(gcd(L, v) == 1 for v in w)
    assert all(gcd(w[i], w[j]) == 1 for i, row in enumerate(G) for j in row)
    return b


def path_counts(B):
    """Independent expansions by simple cycles and simple paths, equation (15)."""
    cache = {frozenset(): 1}

    def cycles(U):
        if U in cache:
            return cache[U]
        a = min(U)
        value = B[a][a] * cycles(U - {a})

        def close(i, rest, weight):
            s = 0
            if i != a and B[i][a]:
                s += weight * B[i][a] * cycles(rest)
            for j in rest:
                if B[i][j]:
                    s += close(j, rest - {j}, -weight * B[i][j])
            return s

        cache[U] = value + close(a, U - {a}, 1)
        return cache[U]

    def paths(i, rest):
        return cycles(rest) - sum(B[i][j] * paths(j, rest - {j})
                                  for j in rest if B[i][j])

    U = frozenset(range(len(B)))
    return cycles(U), [paths(i, U - {i}) for i in range(len(B))]


def check_b1():
    # All labelled orientations with optional absence. A strong n-vertex graph
    # cannot be free for q >= n. Check all smaller cutoffs together.
    total = connected = candidates = passes = 0
    histogram = {}
    for n in range(3, 6):
        pairs = [(i, j) for i in range(n) for j in range(i)]
        for code in range(3 ** len(pairs)):
            G = [set() for _ in range(n)]
            total += 1
            for i, j in pairs:
                code, v = divmod(code, 3)
                if v == 1:
                    G[i].add(j)
                if v == 2:
                    G[j].add(i)
            if not strong(G):
                continue
            connected += 1
            for q in range(2, n):
                if not free(G, q):
                    break
                candidates += 1
                if (n - 1) % q:
                    assert incidence_levels(G, q) is None
                    continue
                b = incidence_levels(G, q)
                M = mat(G, q)
                p = solve(tr(M))
                ok = min(p) > 0 and sum(p) == 1 and all(
                    len({p[i] for i in row}) == 1 for row in rev(G))
                assert (b is not None) == ok
                if ok:
                    assert b == p
                    D, C = path_counts(M)
                    assert D == det(M) and mv(M, C) == [D] * n
                    if min(c * D for c in C) > 0:
                        passes += 1
                        histogram[n, q] = histogram.get((n, q), 0) + 1
                        assert all(q * len(row) == n - 1 for row in G + rev(G))
    print("B1 all labelled", total, "strong", connected, "free pairs", candidates,
          "positive passes", passes, histogram)


def compose(G, children):
    cells = []
    start = 0
    for child in children:
        cells.append(list(range(start, start + len(child))))
        start += len(child)
    H = []
    for i, child in enumerate(children):
        outside = {v for j in G[i] for v in cells[j]}
        for row in child:
            H.append(outside | {cells[i][j] for j in row})
    return H, cells


def tight(G, q, w, p):
    assert min(w + p) > 0 and sum(w) == sum(p) == 1
    for graph, vec in [(G, w), (rev(G), p)]:
        assert all(vec[i] + q * sum(vec[j] for j in row) == 1
                   for i, row in enumerate(graph))


def structured():
    count = 0
    for q in range(2, 13):
        g = q + 1
        for d in (1, 2, 3):
            G = interval(q * d + 1, d)
            w = [F(1, len(G))] * len(G)
            tight(G, q, w, w)
            assert strong(G) and free(G, q) and prime(G)
            assert incidence_levels(G, q) == w
            count += 1
        base = interval(g, 1)
        for indices in ({0}, set(range(g)), set(range(0, g, 2))):
            G, cells = compose(base, [base if i in indices else [set()] for i in range(g)])
            w = [F(1, g * len(cell)) for cell in cells for _ in cell]
            tight(G, q, w, w)
            assert strong(G) and free(G, q)
            assert (incidence_levels(G, q) is not None) == (len(indices) == g)
            count += 1
    # Unequal rational quotient scores, to check paths with nonunit diagonals.
    for q in range(2, 8):
        K = mat(interval(q + 1, 1), q)
        K[0][0] = F(1, 2)
        D, C = path_counts(K)
        assert D == inv(K)[0] and mv(K, C) == [D] * len(K)
    print("Structured free equalities", count, "rational quotient controls", 6)


def rounding_controls():
    # Forbidden base circuits test the rounding algebra, never CH examples.
    for q in range(4, 10):
        r, k = q - 1, 8 * q - 1
        base = interval(r, 1)
        assert not free(base, q)
        c = F(q - 2, q)
        K = mat(base, q - 2)
        assert solve(K) == [F(1, r)] * r
        m = (k * c.numerator + c.denominator - 1) // c.denominator + 1
        d = (k * r - 1) // q
        out = [m + int(i == 0) for i in range(r)]
        degrees = [d - out[i - 1] for i in range(r)]
        assert all(2 <= a <= (k - 1) // q for a in degrees)
        Q = [[F(1 + q * degrees[i], k) if j == i else
              F(q * out[i], k) if j in base[i] else F(0) for j in range(r)]
             for i in range(r)]
        sol = solve(Q)
        assert min(sol) > 0 and sum(sol) == 1
        D, C = path_counts(Q)
        assert all(c0 * D > 0 for c0 in C) and mv(Q, C) == [D] * r
        G = []
        for i in range(r):
            for l in range(k):
                G.append({i * k + (l + t) % k for t in range(1, degrees[i] + 1)}
                         | {((i + 1) % r) * k + (l + t) % k for t in range(out[i])})
        assert all(len(row) == d for row in rev(G))
        assert len(set(map(len, G))) > 1 and strong(G) and not free(G, q)
        if q == 4:
            assert prime(G)
        tight(G, q, [v / k for v in sol for _ in range(k)], [F(1, k * r)] * (k * r))
    print("Forbidden rounding controls", 6)


def share_point(G, q, theta):
    # Predict a policy by rational iteration, then certify its affine solution.
    t = [F(0)] * len(G)
    seen = set()
    for _ in range(64):
        policy = tuple(min(row, key=lambda j: (theta[i, j] * (1 - t[j]), j))
                       for i, row in enumerate(G))
        if policy not in seen:
            seen.add(policy)
            B = eye(len(G))
            b = []
            for i, j in enumerate(policy):
                c = theta[i, j] / q
                B[i][j] += c
                b.append(c)
            z = solve(B, b)
            if all(q * z[i] <= c * (1 - z[j]) for (i, j), c in theta.items()):
                return z
        t = [theta[i, j] * (1 - t[j]) / q for i, j in enumerate(policy)]
    raise AssertionError("uncertified policy")


def packing_best(M):
    # All tight minors, independent of projection.
    n, best = len(M), F(0)
    for k in range(1, n + 1):
        sets = list(subsets(n, k))
        for R in sets:
            for C in sets:
                b = solve(tr(block(M, R, C)))
                if b and min(b) >= 0 and sum(b) > best:
                    if max(mv(tr([M[i] for i in R]), b)) <= 1:
                        best = sum(b)
    return best


def project(M, t):
    n = len(t)
    L = mv(tr(M), t)
    assert min(t) >= 0 and max(L) <= 1
    C = {i for i in range(n) if L[i] == 1}
    D = [tr(M)[i] for i in C] + [[-v for v in eye(n)[i]] for i in range(n) if not t[i]]
    for J in subsets(len(D)):
        if len(J) > n:
            break
        B = [D[i] for i in J]
        co = solve(mm(B, tr(B)), list(map(sum, B))) if B else []
        if co is None or any(x < 0 for x in co):
            continue
        u = [1 - sum(v[i] * c for v, c in zip(B, co, strict=True)) for i in range(n)]
        if all(x <= 0 for x in mv(D, u)):
            assert sum(u) == dot(u, u)
            return C, u
    raise AssertionError("projection")


def allocations():
    counts = [0] * 5
    descents = 0
    for n in (3, 4):
        edges = [(i, j) for i in range(n) for j in range(i)]
        for code in range(3 ** len(edges)):
            G = [set() for _ in range(n)]
            for i, j in edges:
                code, v = divmod(code, 3)
                if v:
                    G[i if v == 1 else j].add(j if v == 1 else i)
            if not all(G):
                continue
            I = rev(G)
            for q in range(2, n):
                if not free(G, q):
                    break
                M = mat(G, q)
                optimum = packing_best(M)
                assert optimum >= 1
                counts[0] += 1
                eq = {(i, j): F(1, len(row)) for j, row in enumerate(I) for i in row}
                corner = {(i, j): F(int(i == min(I[j]))) for i, j in eq}
                for theta in (eq, corner):
                    t = share_point(G, q, theta)
                    counts[1] += int(min(t) == 0)
                    C, u = project(M, t)
                    loads = mv(tr(M), t)
                    for j, row in enumerate(I):
                        errors = [theta[i, j] * (1 - t[j]) - q * t[i] for i in row]
                        assert 1 - loads[j] == (sum(errors) if row else 1 - t[j])
                        assert (j in C) == (bool(row) and not any(errors))
                    assert (not any(u)) == (sum(t) == optimum)
                    if not any(u):
                        assert len(C) >= q + 1
                        counts[2] += 1
                        continue
                    counts[3] += 1
                    counts[4] += int(sum(t) < 1)
                    if sum(t) < 1 and C and len(C) < n:
                        # A unit law on C gives a direction even when it
                        # overloads columns outside C. Try equal mass first.
                        witness = None
                        for J in subsets(len(C)):
                            if not J:
                                continue
                            S = {sorted(C)[j] for j in J}
                            if all(sum(M[i][j] for i in S) <= len(S) for j in C):
                                witness = [F(i in S, len(S)) for i in range(n)]
                                break
                        assert witness is not None
                        move = [witness[i] - t[i] for i in range(n)]
                        assert sum(move) > 0 and all(move[i] >= 0 for i in range(n) if not t[i])
                        assert all(mv(tr(M), move)[j] <= 0 for j in C)
                        descents += 1
                    v = mv(tr(M), u)
                    ratios = [F(1)] + [t[i] / (-u[i]) for i in range(n) if u[i] < 0]
                    ratios += [(1 - loads[j]) / v[j] for j in range(n) if v[j] > 0]
                    step = min(ratios) / 2
                    b = [s + step * r for s, r in zip(t, u, strict=True)]
                    assert min(b) >= 0 and sum(b) > sum(t) and max(mv(tr(M), b)) <= 1
                    phi = {(i, j): q * b[i] / (1 - b[j]) for i, j in theta}
                    for j, row in enumerate(I):
                        if row:
                            phi[min(row), j] += 1 - sum(phi[i, j] for i in row)
                    mid = {(i, j): ((1 - t[j]) * theta[i, j] + (1 - b[j]) * phi[i, j])
                           / (2 - t[j] - b[j]) for i, j in theta}
                    assert min(mid.values()) >= 0
                    assert all(sum(mid[i, j] for i in row) == 1 for j, row in enumerate(I) if row)
                    z = share_point(G, q, mid)
                    error = sum(abs(z[i] - (b[i] + t[i]) / 2) for i in range(n))
                    assert sum(z) >= (sum(b) + sum(t)) / 2 + F(q - 1, q + 1) * error
    print("Allocation graphs, boundary policies, stationary, gains, subunit gains", counts)
    print("Nonempty proper tight-set descents", descents)


def wf(G, q):
    I = rev(G)
    t = [F(0)] * len(G)
    live = set(range(len(G)))
    while live:
        ratios = {}
        for j, row in enumerate(I):
            den = q * len(row & live) + int(j in live)
            if den:
                paid = sum((q * t[i] for i in row - live), F(0))
                if j not in live:
                    paid += t[j]
                ratios[j] = (1 - paid) / den
        price = min(ratios.values())
        for j, s in ratios.items():
            if s == price:
                for i in ({j} | I[j]) & live:
                    t[i] = price
                    live.remove(i)
    return sum(t)


def families():
    count, vertices, signed = 0, 0, 0
    for q in range(2, 15):
        for k in (5 * q, 7 * q + 3):
            r = 3 * q + 7
            m = k + r
            n = m + q
            for sister in (False, True):
                G = interval(n, 1)
                spine = set(range(q))
                fan = set(range(q, n))
                late = set(range(n - k, n))
                for i in fan:
                    G[i].add(0)
                for i in late:
                    G[i].update(range(q + 1))
                G[-1].add(q + 1)
                if sister:
                    G[q + 2].update(range(q + 4, 2 * q + 6))
                I = rev(G)
                assert strong(G) and free(G, q) and prime(G)
                assert len(G[0]) == 1 and I[0] == fan and 1 + q * m > n
                assert all(I[j] == late | {j - 1} for j in range(1, q + 1))
                assert max(len(row) for row in I[1:]) < m
                assert q - 1 - F(q, m) > 0 and 1 + F(1, q) > 1
                assert F(1, q) + F(1, k + 1) < 1
                bound = 1 - F((q - 1) * (q * k - 1), q * (1 + q * m))
                assert wf(G, q) <= bound < 1
                d = list(map(len, G))
                hi = {i for i in range(n) if d[i] == max(d)}
                lo = {i for i in range(n) if d[i] == min(d)}
                assert lo == spine and hi == ({q + 2} if sister else late)
                b = [F(0)] * n
                if sister:
                    # C and the exact blockers for R.
                    R = sorted(lo | hi)
                    C = list(range(q + 1))
                    K = [[int(i == j) + q * (j in G[i]) for i in R] for j in C]
                    vals = solve(K)
                    for i, value in zip(R, vals, strict=True):
                        b[i] = value
                    assert (q + 1) * sum(b) == q + 1 + b[q + 2]
                    assert all(len(I[j] - hi) == k + 1 for j in range(1, q + 1))
                else:
                    # R. In the C-restricted packing all donors pay at every spine exit.
                    assert all(I[j] & (lo | hi) == {j - 1} | hi for j in range(1, q + 1))
                    B = [[0] * (q + 1) for _ in range(q + 1)]
                    for j in range(q):
                        B[j][j], B[j][j + 1] = q, 1
                    B[q][0], B[q][q] = 1, q * r
                    vals = solve(B)
                    b[:q] = vals[:q]
                    b[q:q + r] = [vals[q]] * r
                    assert (q + 1) * sum(b) == q + 1 + (r - 1) * vals[q]
                    for j, row in enumerate(I):
                        ordinary = row - hi
                        fixed = b[j] + q * sum(b[i] for i in row & hi)
                        assert all(fixed + q * len(ordinary) * b[i] <= 1 for i in ordinary)
                assert min(b) >= 0 and sum(b) > 1
                assert max(b[j] + q * sum(b[i] for i in I[j]) for j in range(n)) <= 1
                if q <= 5 and (n - 1) % q:
                    N = mat(G, q, True)
                    dn, T = inv(N)
                    assert dn and min(map(min, T)) < 0 < max(map(max, T))
                    slack = [-a for a in mv(tr(N), b)]
                    assert min(slack) > 0
                    assert mv(tr(T), slack) == [-a for a in b]
                    assert all(b[i] == 0 for i in range(n) if i not in hi | lo) == sister
                    signed += 1
                count += 1
                vertices += n
    print("Strict separation graphs, total vertices", count, vertices)
    print("Direct mixed inverse and slack replays", signed)


def arithmetic_controls():
    splits = minors = 0
    # One extra source with two targets. These are free, but T has mixed signs.
    # For even q the prime powers of q-1 are units in det M.
    for q in range(4, 19, 2):
        n = q + 2
        G = interval(q + 1, 1) + [{0, 1}]
        M, N = mat(G, q), mat(G, q, True)
        dm, H = inv(M)
        dn, T = inv(N)
        assert free(G, q) and T[-1][-1] == 0 and min(map(min, T)) < 0
        assert det(block(N, range(n - 1), range(n - 1))) == 0
        assert gcd(int(dm), q - 1) == 1 and dn * (q + 1) == dm * (q - 1)
        for p in range(3, q):
            if (q - 1) % p or any(p % d == 0 for d in range(2, p)):
                continue
            h = 1
            while (q - 1) % (p ** (h + 1)) == 0:
                h += 1
            for k in range(1, h + 1):
                splits += 1
                supports = []
                for B, V, val in ((N, H, k), (tr(N), tr(H), h + 1 - k)):
                    mod = p ** val
                    S = [j for j, row in enumerate(V) if residue(sum(row), mod)]
                    supports.append(set(S))
                    assert S and sum(residue(sum(V[j]), mod) for j in S) % mod == 1
                    for rows in subsets(n, len(S)):
                        assert det(block(B, rows, S)) % mod == 0
                        minors += 1
                    for i in set(range(n)) - set(S):
                        assert any(B[i][j] == q - 1 for j in S)
                        Z = [[B[j][k0] - B[i][k0] for k0 in S] for j in S]
                        d0 = det(Z)
                        assert d0 != 0 and d0 % mod == 0
                        assert mod ** 2 <= (q * q * len(S)) ** len(S)
                assert supports[0] == set(range(q + 1))
                assert all(T[j][j] for j in supports[0] & supports[1])
    print("Modular support splits, maximal minors", splits, minors)


def digit_controls():
    # Exercise the mixed-contact test on direct sums of growing nullity.
    count = 0
    for r in range(1, 9):
        s, n = 4 * r, 5 * r + 1
        P = [[0] * s for _ in range(n)]
        R = [[0] * s for _ in range(n)]
        C = [[0] * n for _ in range(n)]
        for j in range(r):
            i, k = 5 * j + 1, 4 * j
            for a, pair in enumerate(((0, 2), (1, 2), (0, 3))):
                for b in pair:
                    P[i + a][k + b] = 1
            P[i + 3][k] = R[i + 3][k + 1] = C[i + 4][i + 3] = 1
        K = [[a - b for a, b in zip(u, v, strict=True)] + [-1]
             for u, v in zip(P, R, strict=True)]
        basis = [[(1 if i % 4 < 2 else -1) * int(i // 4 == j)
                  for i in range(s)] for j in range(r)]
        rows = [i for i in range(n) if i % 5 in (1, 2, 3)] + [0]
        cols = [i for i in range(s) if i % 4 != 3] + [s]
        assert abs(det(block(K, rows, cols))) == 1
        for j, b in enumerate(basis):
            assert not any(mv(K, b + [0]))
            u, v = mv(P, b), mv(R, b)
            assert u == v and any(u)
            p1, p2 = mv(C, u), mv(tr(C), v)
            quad = mv(R, [a * a for a in b])
            for t in range(1, r + 1):
                i = 5 * t
                assert K[i] == K[0] and quad[i] == quad[0]
                assert p1[i] - p2[i] - p1[0] + p2[0] == int(j == t - 1)
            count += 1
    # Recompute the nonlinear elimination (12) before taking a congruence.
    tests = 0
    for q in range(3, 14):
        P, R = [[1, 1], [1, 0], [0, 0]], [[0, 0], [0, 1], [1, 0]]
        C = mat([{2}, {0}, set()], q)
        D, E = mm(inv(C)[1], P), mm(inv(tr(C))[1], R)
        for scale in (1, q, q * q):
            b, z = [2 * scale, -scale], 3 * scale
            c = [F(-q * z - t, 1 - q * t) for t in b]
            assert all(t + u - q * t * u == -q * z for t, u in zip(b, c, strict=True))
            db, ec = mv(D, b), mv(E, c)
            A = [[(C[i][j] - int(i == j)) // q for j in range(3)] for i in range(3)]
            P0, R0 = mv(P, b), mv(R, b)
            lin1, lin2 = mv(A, P0), mv(tr(A), R0)
            quad = mv(R, [z + t * t for t in b])
            for i in range(3):
                full = db[i] + ec[i] + q * q * db[i] * ec[i] - z
                approx = P0[i] - R0[i] - z - q * (lin1[i] - lin2[i] + quad[i])
                assert residue(full - approx, q * q * scale) == 0
                tests += 1
    print("Mixed-contact kernel basis checks, digit expansions", count, tests)


def inverse_controls():
    blocks = singular = positives = 0
    for q in range(2, 10):
        graphs = [interval(q, 1), interval(q + 2, 1), interval(q + 2, 1)]
        graphs[2][0].add(2)
        for pos, G in enumerate(graphs):
            n = len(G)
            M, N = mat(G, q), mat(G, q, True)
            dm, H = inv(M)
            dn, T = inv(N)
            assert dm == det(M) and dn == det(N) and T is not None
            x, y = list(map(sum, H)), list(map(sum, tr(H)))
            W = sum(x)
            assert W == sum(y) and dn == dm * (1 - W)
            assert mm(N, T) == eye(n) and mm(M, H) == eye(n)
            assert free(G, q) == (pos != 0)
            for i in range(n):
                if pos:
                    assert residue(H[i][i], q ** (q + 1)) == 1
                for j in range(n):
                    assert T[i][j] == H[i][j] + x[i] * y[j] / (1 - W)
                    assert residue(dn * T[i][j], q) == ((1 - n) * int(i == j) + 1) % q
                    if j in G[i]:
                        assert residue(H[i][j] + q, q * q) == 0
            if pos == 0:
                assert min(map(min, T)) >= 0
                for i in range(n):
                    p = [v / sum(T[i]) for v in T[i]]
                    c = (1 - W) / x[i]
                    assert mv(tr(M), p) == [1 + c * int(j == i) for j in range(n)]
                    positives += 1
                # Here the Perron crossing is 1. Check the interval and endpoint.
                for s in (F(1, 4), F(1, 2), F(3, 4), F(1)):
                    Ns = [[N[i][j] - s * int(i == j) for j in range(n)] for i in range(n)]
                    Ms = [[M[i][j] - s * int(i == j) for j in range(n)] for i in range(n)]
                    assert sum(solve(Ms)) == F(q) / (q + 1 - s)
                    for i in range(n):
                        U = sorted(set(range(n)) - {i})
                        assert elim(block(Ns, U, U), [[] for _ in U])[0] * dn > 0
            elif pos == 2:
                assert W < 1 and min(x) < 0 and min(y) < 0
                p = [F(i != 1, q + 1) for i in range(n)]
                assert sum(p) == 1 and max(mv(tr(M), p)) <= 1
            # Jacobi for all small blocks, including singular complements.
            for S in subsets(n):
                if not S or len(S) == n or (n > 7 and len(S) not in (1, n - 1)):
                    continue
                U = sorted(set(range(n)) - set(S))
                B = block(N, U, U)
                d = det(B)
                Z = block(T, S, S)
                assert d == dn * elim(Z, [[] for _ in S])[0]
                blocks += 1
                if not d:
                    singular += 1
                elif len(S) == 1:
                    i = S[0]
                    bi = inv(B)[1]
                    assert bi == [[T[j][k] - T[j][i] * T[i][k] / T[i][i]
                                   for k in U] for j in U]
    print("Jacobi blocks, singular, excess simplex vertices", blocks, singular, positives)


def blindness():
    # Same sign matrix H and positive unit solutions. Both graphs are forbidden.
    signs = []
    for extra in (False, True):
        G = interval(5, 1)
        if extra:
            G[2].add(0)
        _, H = inv(mat(G, 5))
        _, T = inv(mat(G, 5, True))
        assert not free(G, 5) and min(map(sum, H)) > 0 and min(map(sum, tr(H))) > 0
        assert sum(map(sum, H)) == (F(2275, 3251) if extra else F(5, 6))
        assert min(map(min, T)) == (F(-189, 976) if extra else F(66, 521))
        signs.append([int(a > 0) - int(a < 0) for row in H for a in row])
    assert signs[0] == signs[1]
    for n, d in ((3, 1), (8, 3)):
        G = interval(n, d)
        H = inv(mat(G, 5))[1]
        T = inv(mat(G, 5, True))[1]
        assert sum(map(sum, H)) == F(1, 2) and (min(map(min, T)) > 0) == (n == 3)
        assert not free(G, 5)
    for q in range(2, 9):
        n = 2 * q + 1
        for steps in (1, 2):
            G = interval(n, steps)
            theta = {(i, j): F(1) if steps == 1 else
                     F(1 if j == (i + 1) % n else 2, 3) for i, j in
                     ((i, j) for i in range(n) for j in G[i])}
            t = share_point(G, q, theta)
            assert free(G, q)
            tight_arcs = {(i, j) for (i, j), a in theta.items() if q * t[i] == a * (1 - t[j])}
            assert tight_arcs == {(i, (i + 1) % n) for i in range(n)}
            assert (sum(t) == F(n, 1 + steps * q)) == (steps == 1)
    print("Blindness pairs", 9)


def main():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    check_b1()
    structured()
    rounding_controls()
    allocations()
    families()
    inverse_controls()
    arithmetic_controls()
    digit_controls()
    blindness()
    print("DATG 109 exact controls passed")


if __name__ == "__main__":
    main()

