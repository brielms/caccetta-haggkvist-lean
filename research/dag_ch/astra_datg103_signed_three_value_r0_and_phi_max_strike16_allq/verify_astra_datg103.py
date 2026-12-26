"""Exact finite proof steps and controls for DATG 103. No files or services needed."""

from itertools import combinations, product


def check_front():
    # §2. Positive balls, and the two deletion patterns in the proof.
    def distances(rows, source):
        dis = [len(rows) + 1] * len(rows)
        dis[source] = 0
        queue = [source]
        for i in queue:
            for j in rows[i]:
                if dis[j] > len(rows):
                    dis[j] = dis[i] + 1
                    queue.append(j)
        return dis

    def check_free(q, rows):
        for i, row in enumerate(rows):
            assert i not in row
            dis = distances(rows, i)
            assert all(dis[j] >= q for j, exits in enumerate(rows) if i in exits)

    def hist(rows):
        return [sum(y in row for row in rows) for y in range(len(rows))]

    for q in range(3, 16):
        n = 4 * q + 1
        rows = [{(i + e) % n for e in range(1, 5)} for i in range(n)]
        check_free(q, rows)
        for i in range(n):
            dis = distances(rows, i)
            assert [dis.count(k) for k in range(1, q + 1)] == [4] * q
            assert {j for j, exits in enumerate(rows) if i in exits} == {
                j for j in range(n) if dis[j] >= q}
    # Abstract predecessor data of four first vertices, external labels 4..7.
    # Each first vertex has exactly one predecessor in F, itself with one.
    # A common x has a common t, so assign the second pointers as a function.
    patterns = [0, 0]
    for first in product(range(8), repeat=4):
        src = [a for a in range(4) if first[a] >= 4]
        if not src:
            continue
        outside = sorted({first[a] for a in src})
        for pred in product(range(8), repeat=len(outside)):
            prev = dict(enumerate(first))
            prev.update(zip(outside, pred))
            valid = True
            for x in prev:
                t = x
                for _ in range(5):
                    if t not in prev:
                        break
                    t = prev[t]
                    if t == x:
                        valid = False
                        break
                if not valid:
                    break
            if valid:
                if any(prev[first[a]] >= 4 for a in src):
                    patterns[0] += 1
                else:
                    assert len(outside) >= 2
                    patterns[1] += 1
    assert patterns == [49788, 2880]
    print("Section 2: 13 interval controls; local predecessor patterns", patterns)

    # §3. Compare the integer threshold table and sorting with all fillings.
    masks = 0
    for q in range(3, 13):
        for a, r, bit, g in product(range(-5, 6), range(q), (-1, 0, 1), range(-6, 7)):
            threshold = a + ((bit == -1) if not r else (bit != 1) if r == 1 else 1)
            assert (bit + q * g >= q * a + r) == (g >= threshold)
    for m in range(5, 10):
        for d in range(4, m):
            choices = list(combinations(range(m), d))
            for plus in range(m + 1):
                for minus in range(m + 1 - plus):
                    f = [1] * plus + [-1] * minus + [0] * (m - plus - minus)
                    best = max(sum(f[j] for j in J) for J in choices)
                    assert best == min(d, plus) - max(0, d - m + minus)
                    for t in range(d + 1):
                        assert (best >= -t) == (minus <= t + m - d + min(d, plus))
                    masks += 1
    # Exact cut versus all integral choices, including parallel pairs.
    cuts = 0
    for multiplicity in product(range(3), repeat=4):
        edges = [(j // 2, 2 + j % 2) for j, m in enumerate(multiplicity) for _ in range(m)]
        loads = set()
        for chosen in product((0, 1), repeat=len(edges)):
            counts = [0] * 4
            for take, (x, y) in zip(chosen, edges):
                counts[x] += take
                counts[y] += take
            loads.add(tuple(counts))
        for cap in product(range(3), repeat=4):
            pack = max(sum(w[:2]) for w in loads if all(x <= y for x, y in zip(w, cap)))
            cut = min(sum(a * b for a, b in zip(cap, z)) +
                      sum(not z[x] and not z[y] for x, y in edges)
                      for z in product((0, 1), repeat=4))
            assert pack == cut
            cuts += 1
    assert cuts == 6561 and masks == 640
    print("Section 3: signed multiplicity profiles", masks, "cut comparisons", cuts)


    # Controls away from counting equality. All edges advance one phase.
    for q in range(3, 11):
        n = 7 * (q + 1)
        rows = []
        for x in range(n):
            j = x % 7
            base = (x - j + 7) % n
            offsets = {j % 2, 2 + j // 2, 5, 6} if j < 6 else {0, 1, 5, 6}
            rows.append({base + y for y in offsets})
        check_free(q, rows)
        before = hist(rows)
        assert before[:7] == [4, 4, 2, 2, 2, 7, 7]
        f = [1, 1, -1, -1, -1] + [0] * (n - 5)
        assert all(f[x] + q * sum(f[y] for y in row) >= sum(f) for x, row in enumerate(rows))
        assert [sorted(i for i, row in enumerate(rows) if y in row)
                for y in range(2, 5)] == [[n - 7 + 2*j, n - 6 + 2*j] for j in range(3)]
        for size in range(1, 7):
            changed = [row.copy() for row in rows]
            net = [0] * n
            for x in range(size):
                y = 7 + (1 - x % 2)
                assert y not in changed[x]
                changed[x].remove(12)
                changed[x].add(y)
                net[y] += 1
                net[12] -= 1
            check_free(q, changed)
            after = hist(changed)
            assert after == [h + a for h, a in zip(before, net)]
            assert sum(h*h for h in after) - sum(h*h for h in before) == sum(
                a * (a + 2*h) for h, a in zip(before, net))
    print("Section 3: 8 signed phase controls and 48 simultaneous exchanges")



SIEVE_COUNTS = """| 3 | 2 | 0 | 0 | 0 | 0 | 0 |
| 3 | 4 | 8 | 62 | 56 | 56 | 12 |
| 4 | 2 | 2 | 3 | 0 | 0 | 0 |
| 4 | 4 | 30 | 90 | 52 | 52 | 0 |
| 5 | 2 | 1 | 1 | 0 | 0 | 0 |
| 5 | 4 | 15 | 25 | 6 | 6 | 0 |
| 6 | 2 | 4 | 4 | 0 | 0 | 0 |
| 6 | 3 | 7 | 5 | 0 | 0 | 0 |
| 6 | 4 | 48 | 125 | 24 | 24 | 0 |
| 6 | 5 | 80 | 8483 | 101 | 101 | 0 |
| 7 | 2 | 2 | 1 | 0 | 0 | 0 |
| 7 | 4 | 24 | 55 | 14 | 14 | 0 |
| 8 | 2 | 6 | 4 | 0 | 0 | 0 |
| 8 | 4 | 76 | 89 | 4 | 3 | 0 |
| 9 | 2 | 3 | 2 | 0 | 0 | 0 |
| 9 | 4 | 35 | 41 | 1 | 1 | 0 |
| 10 | 2 | 8 | 5 | 0 | 0 | 0 |
| 10 | 3 | 9 | 0 | 0 | 0 | 0 |
| 10 | 4 | 88 | 63 | 0 | 0 | 0 |
| 10 | 5 | 165 | 330 | 9 | 0 | 0 |
| 14 | 5 | 242 | 146 | 0 | 0 | 0 |"""


def check_zero():
    from itertools import combinations_with_replacement as cr, permutations
    cb = combinations
    from collections import Counter
    from math import gcd

    # Generate sorted degree profiles, with optional reversal when all levels agree.
    def patterns(q, L):
        E = q * L // 2
        for s in range(2, L + 1):
            for ell in cr(range(1, L), s):
                if sum(ell) != L:
                    continue
                for a in product(*(range(t * q + 1) for t in ell[:-1])):
                    u = a + (E - sum(a),)
                    if not 0 <= u[-1] <= ell[-1] * q or any((ell[j] == ell[j - 1] and u[j] < u[j - 1] for j in range(1, s))):
                        continue
                    v = tuple((q * t - a for a, t in zip(u, ell)))
                    if max(u + v) > E - 2 or (u > v[::-1] and len(set(ell)) == 1):
                        continue
                    c0 = -3 * sum((a * a for a in u)) - L
                    for c in range(q):
                        if (c0 - 2 * c) % q or sum((a * (a * a + t + c) for a, t in zip(u, ell))) % q:
                            continue
                        yield (u, ell, c)

    # Backtrack on the upper triangle, checking the completed skew row immediately.
    def mats(u, ell, q, c):
        s = len(u)
        idx = range(s)
        target = tuple(((a * a + t + c) % q for a, t in zip(u, ell)))

        def go(J, ka, edges):
            if len(J) == 1:
                i = J[0]
                if (ka[i] - target[i]) % q == 0:
                    yield edges
                return
            i, *R = J
            for opt in product((-1, 0, 1), repeat=len(R)):
                if (sum((u[j] * a for j, a in zip(R, opt))) + ka[i] - target[i]) % q:
                    continue
                nxt = ka.copy()
                for j, a in zip(R, opt):
                    nxt[j] -= u[i] * a
                yield from go(R, nxt, edges + [(i, j) if a == 1 else (j, i) for j, a in zip(R, opt) if a])
        for D in go(list(idx), [0] * s, []):
            if any(((a, b) in D and (b, d) in D and ((d, a) in D) for a, b, d in permutations(idx, 3))):
                continue
            if q >= 4 and any((all(((w[i - 1], w[i]) in D for i in range(4))) for w in permutations(idx, 4))):
                continue
            if q >= 5 and any((all(((w[i - 1], w[i]) in D for i in range(5))) for w in permutations(idx, 5))):
                continue
            yield D

    def okrows(u, ell, q, c, D, order=None):
        s = len(u)
        idx = range(s)
        Path = set(D)
        for a in range(q - 3):
            Path |= {(i, k) for i, j in Path for v, k in D if j == v}
        R = [r for r in product((-1, 0, 1), repeat=s) if not (sum((j * x for j, x in zip(r, u))) - c) % q and (not any((r[i] == 1 and r[j] == -1 for i, j in Path))) and (not (order and any((r[i] == 1 and r[j] == -1 for i, j in cb(order, 2)))))]
        for sign in (-1, 1):
            for i in idx:
                I = {j for j, k in (D if sign == 1 else [(b, a) for a, b in D]) if k == i}
                if not any((r[i] == sign for r in R)) and len(I) < 3 + (q * ell[i] - u[i] if sign == 1 else u[i]):
                    return False
                for j in idx:
                    if i == j:
                        continue
                    J = {g for g, k in (D if sign == 1 else [(b, a) for a, b in D]) if k == j}
                    if len(I - J) < 2 and j not in I and (not any((r[i] == sign and r[j] != sign for r in R))):
                        return False
        return True

    def show(q, L):
        ans = []
        Ct = Counter()
        for u, ell, c in patterns(q, L):
            Ct[0] += 1
            for D in mats(u, ell, q, c):
                Ct[1] += 1
                if not okrows(u, ell, q, c, D):
                    continue
                Ct[2] += 1
                if q >= 2 * len(u) and (not any((okrows(u, ell, q, c, D, order) for order in permutations(range(len(u))) if all((order.index(i) < order.index(j) for i, j in D))))):
                    continue
                Ct[3] += 1
                ans.append((u, ell, c, D))
        bins[q, L] = tuple((Ct[i] for i in range(4)))
        return ans

    # Solvability of congruences by prime-power elimination and exact division.
    def ge(Z, b, q):
        for p in range(2, q + 1):
            if q % p:
                continue
            m = 1
            while q % p == 0:
                m *= p
                q //= p
            A = [r + [c] for r, c in zip(Z, b)]
            while m > 1:
                for j in range(len(Z[0])):
                    i = next((i for i, r in enumerate(A) if r[j] % p), None)
                    if i is None:
                        continue
                    u = A.pop(i)
                    a = pow(u[j], -1, m)
                    for r in A:
                        r[:] = [(x - a * r[j] * v) % m for x, v in zip(r, u)]
                if any((r[-1] % p for r in A)):
                    return False
                A = [[x // p for x in r] for r in A]
                m //= p
        return True

    # Third-digit congruences for the count variables and the unknown next order digit.
    def comp(q, u, e, c, D, k, t0, R, QB=(), *, weighted=False):
        s = len(u)
        rg = range(s)
        E = sum(u)
        v = [q * a - x for a, x in zip(e, u)]
        au = [sum((u[j] for i, j in D if i == h)) for h in rg]
        bv = [sum((v[i] for i, j in D if j == h)) for h in rg]
        P = sum((a * b for a, b in zip(u, v)))
        W = sum((a * b for a, b in zip(au, v)))
        t = t0
        d = t - k
        n = q * t + 2
        C = (t - E) // q + d * k + P - q * W
        V = 2 * E - q * (2 * d * E + 3 * P) + q * q * (2 * d * d * E + 2 * d * P + 4 * W)
        assert (V + q * n * C) % (q * q) == 0
        A = [[0] * len(R) + [n]]
        b = [-(V + q * n * C) // (q * q)]
        A.append([1] * len(R) + [0])
        b.append(n - s)
        for j in rg:
            A.append([int(r[j] == 1) for r in R] + [0])
            b.append(d + v[j] - sum((1 for a, g in D if g == j)))
            A.append([int(r[j] == -1) for r in R] + [0])
            b.append(d + u[j] - sum((1 for a, g in D if a == j)))
            H = u[j] * v[j] + au[j] + bv[j] - e[j]
            K = au[j] * v[j] + bv[j] * u[j] + sum((au[a] for i, a in D if i == j)) + sum((bv[a] for a, i in D if i == j))
            assert (H - C) % q == 0
            A.append([sum((u[i] for i in rg if r[i] == 1)) if r[j] == -1 else sum((v[i] for i in rg if r[i] == -1)) if r[j] == 1 else 0 for r in R] + [1])
            b.append((H - C) // q - K)
        if weighted:
            # Pair the ordinary carry equations with the ordinary exit indices.
            coeffs = []
            for r in R:
                a = sum(u[i] for i in rg if r[i] == 1)
                bb = sum(v[i] for i in rg if r[i] == -1)
                assert (a + bb - C) % q == 0
                h = (a + bb - C) // q
                h -= sum(au[i] for i in rg if r[i] == 1) + sum(bv[i] for i in rg if r[i] == -1)
                h -= c * (d - r.count(-1))
                coeffs.append(a * h)
            A.append(coeffs + [sum(au) - d * E - P])
            b.append(0)
        for i, h in QB:
            A.append([int(j == i) for j in range(len(R) + 1)])
            b.append(h)
        # All count identities retain three digits. The carry rows use only one.
        for i in [1] + [2 + 3 * j + h for j in rg for h in (0, 1)]:
            A[i][-1] = -q ** 3 if i == 1 else -q ** 2
        for i in [0] + [4 + 3 * j for j in rg]:
            A[i] = [z * q * q for z in A[i]]
            b[i] *= q * q
        for i in range(2 + 3 * s, len(A)):
            A[i] = [z * q * q for z in A[i]]
            b[i] *= q * q
        return ge(A, b, q ** 3)

    # Positive deletion-law relaxation, homogenized to lower bounds of one.
    def law(q, u, ell, D, k, R, delid, sign, M):
        s = len(u)
        idx = range(s)
        W = u if sign == 1 else tuple((q * a - b for a, b in zip(ell, u)))
        G = D if sign == 1 else [(b, a) for a, b in D]
        S = [i for i in idx if i != delid]
        n = len(S)
        m = len(R)
        A = []
        b = []

        def add(a, z, c=0, w=0):
            A.append(a + z + [c, w])
            b.append(-sum(a) - c - w)
        add([1] * n, [1] * m, -1)
        for i in idx:
            add([q * int((j, i) in G) + int(i == j) for j in S], [q * int(r[i] == sign) for r in R], -1, -int(delid == i))
        add([q * W[i] for i in S], [0] * m, -q * k - 1, -1)
        for i in range(n):
            for a in A:
                a.append(0)
            A.append([q * int(j == i) for j in range(n)] + [0] * m + [-1, 0] + [0] * i + [1])
            b.append(-q)
        for r in M:
            for a in A:
                a.append(0)
            h = [q * int(r[j] == -sign) for j in S]
            A.append(h + [0] * m + [-1, 0] + [0] * (len(A[0]) - n - m - 3) + [1])
            b.append(-sum(h))
        return lp(A, b) is not None

    # Phase I. Every rejection checks a separating multiplier against the original rows.
    def lp(A, b):
        k = len(b)
        n = len(A[0])
        for i, v in enumerate(b):
            if v < 0:
                b[i] = -v
                A[i] = [-z for z in A[i]]
        orig = [r.copy() for r in A]
        rhs = b.copy()
        for i, r in enumerate(A):
            r.extend((int(i == j) for j in range(k)))
            r.append(b[i])
        cost = list(map(sum, zip(*A)))
        for j in range(k):
            cost[n + j] -= 1
        A.append(cost)
        basis = list(range(n, n + k))
        den = 1
        while cost[-1]:
            j = next((i for i, a in enumerate(cost[:-1]) if a > 0), None)
            if j is None:
                y = [den + a for a in cost[n:-1]]
                assert sum((a * b for a, b in zip(y, rhs))) == cost[-1] > 0
                assert all((sum((a * b for a, b in zip(y, col))) <= 0 for col in zip(*orig)))
                return None
            m = None
            for i, r in enumerate(A[:-1]):
                if r[j] <= 0:
                    continue
                if m is None or r[-1] * A[m][j] < A[m][-1] * r[j] or (r[-1] * A[m][j] == A[m][-1] * r[j] and basis[i] < basis[m]):
                    m = i
            assert m is not None
            basis[m] = j
            u = A[m]
            w = u[j]
            for i, r in enumerate(A):
                if i == m:
                    continue
                x = r[j]
                if x or w != den:
                    r[:] = [(a * w - x * c) // den for a, c in zip(r, u)]
            den = w
        x = [0] * n
        for i, j in enumerate(basis):
            if j < n:
                x[j] = A[i][-1]
        assert den > 0 and min(x) >= 0 and all((sum((a * b for a, b in zip(row, x))) == den * v for row, v in zip(orig, rhs)))
        return x

    # Check the exterior incidence counts, short walks, laws and residue floors.
    def stab(q, u, ell, c, D, k, t0):
        s = len(u)
        idx = range(s)
        Path = set(D)
        for a in range(q - 3):
            Path |= {(i, k) for i, j in Path for v, k in D if j == v}
        R = [r for r in product((-1, 0, 1), repeat=s) if not (sum((j * x for j, x in zip(r, u))) - c) % q and (not any((r[i] == 1 and r[j] == -1 for i, j in Path)))]
        archive = set()

        def valid(R):
            if tuple(R) in archive:
                return
            archive.add(tuple(R))
            A = [[1] * len(R) + [-q]]
            b = [q * t0 + 2 - s]
            for sign in (-1, 1):
                for i in idx:
                    I = {j for j, g in (D if sign == 1 else [(b, a) for a, b in D]) if g == i}
                    A.append([int(r[i] == sign) for r in R] + [-1])
                    b.append(t0 - k + (q * ell[i] - u[i] if sign == 1 else u[i]) - len(I))
            for sign in (-1, 1):
                for i, j in permutations(idx, 2):
                    G = D if sign == 1 else [(b, a) for a, b in D]
                    I = {a for a, h in G if h == i}
                    J = {a for a, h in G if h == j}
                    if len(I - J) < 2 and j not in I:
                        for v in A:
                            v.append(0)
                        A.append([int(r[i] == sign and r[j] != sign) for r in R] + [0] * (len(A[0]) - len(R) - 1) + [-1])
                        b.append(2 - len(I - J))
                        if not any(A[-1][:-1]):
                            return
            if not comp(q, u, ell, c, D, k, t0, R):
                return
            orig = [row.copy() for row in A]
            full = b.copy()
            W = lp(A, b)
            if W is None:
                return
            pairs = {(i, j) for h in range(len(R)) for i, j in permutations(idx, 2) if R[h][i] == -1 and R[h][j] == 1}
            for l in range(2, min(q, s) + 1):
                for order in permutations(idx, l):
                    if order[0] != min(order):
                        continue
                    E = [(order[h - 1], order[h]) for h in range(l) if (order[h - 1], order[h]) not in D]
                    if l + len(E) <= q and all((e in pairs for e in E)):
                        for i, j in E:
                            ret = valid([r for r in R if r[i] != -1 or r[j] != 1])
                            if ret:
                                return ret
                        return
            for j in idx:
                for z in [1, -1]:
                    if not law(q, u, ell, D, k, R, j, z, []):
                        return
                    # Test the common external column capacities and branch on missing types.
                    if R:
                        M = [r for r in R if sum((a == -z for a in r)) >= 2]
                        if not law(q, u, ell, D, k, R, j, z, M):
                            for r in list(M):
                                if not law(q, u, ell, D, k, R, j, z, [a for a in M if a != r]):
                                    M.remove(r)
                            for r in M:
                                ret = valid([a for a in R if a != r])
                                if ret:
                                    return ret
                            return
            M = [next((h for h in range(q) if comp(q, u, ell, c, D, k, t0, R, QB=[(i, h)]))) for i in range(len(R))]
            if lp([row.copy() for row in orig], [v - sum((c * a for c, a in zip(row, M))) for row, v in zip(orig, full)]) is None:
                return
            return R
        return valid(R)

    def band(q, L, ans):
        Z = []
        for u, ell, c, D in ans:
            E = q * L // 2
            v = tuple((q * t - a for t, a in zip(ell, u)))
            for k in range((E - 2 - max(u + v)) // q + 1):
                t0 = next((t for t in range(3 + k, 3 + k + q * q + q) if q * t + 2 > 2 * E and (t - E) % q == 0 and (((t - E) // q + (t - k) * k - sum((z * z for z in u)) - c) % q == 0)), None)
                if t0 is None:
                    continue
                V = stab(q, u, ell, c, D, k, t0)
                if V:
                    Z.append((u, ell, c, D, k, t0, V))
        bins[q, L] += (len(Z),)
        return Z

    # Both orientations share one off-diagonal block on the exceptional vertices.
    # Ordinary rows/columns are summed by incidence type.
    def joint(q,u,ell,c,D,k,t0,R):
        s=len(u)
        idx=range(s)
        v=[q*a-b for a,b in zip(ell,u)]
        I=range(s+len(R))
        def arc(i,j):
            if i<s and j<s:return int((i,j) in D)
            if i<s:return int(R[j-s][i]==-1)
            if j<s:return int(R[i-s][j]==1)
            raise ValueError
        var=[(i,j) for i in I for j in I if (i<s or j<s) and (i!=j)]
        one=len(var)
        var += [('one',None)]+[(x,j) for x in 'XY' for j in idx]
        ind={p:i for i,p in enumerate(var)}
        A=[]
        b=[]
        def eq(items,z=0):
            a=[0]*len(var)
            for p,c0 in items:
                if p in ind:a[ind[p]]+=c0
            A.append(a);b.append(z-sum(a[one:one+1+2*s]))
        for i in idx:
            eq([((i,j),1) for j in I]+[(('X',i),-1)])
            eq([((j,i),1) for j in I]+[(('Y',i),-1)])
            eq([((i,j),q*u[j]) for j in idx]+[(('X',i),-1-q*k),(('one',None),-1)])
            eq([((j,i),q*v[j]) for j in idx]+[(('Y',i),-1-q*k),(('one',None),-1)])
            for j in idx:
                eq([((i,x),q*arc(x,j)+int(x==j)) for x in I]+[(('X',i),-1),(('one',None),-int(i==j))])
                eq([((x,i),q*arc(j,x)+int(x==j)) for x in I]+[(('Y',i),-1),(('one',None),-int(i==j))])

        def lower(items, threshold):
            eq(items,threshold)
            for row in A:
                row.append(0)
            var.append(None)
            A[-1][-1]=-1
        for i in idx:
            lower([(('X',i),1),(('one',None),1-t0+k-v[i])],0)
            lower([(('Y',i),1),(('one',None),1-t0+k-u[i])],0)
            for j in idx:
                if i==j:continue
                lower([((i,j),q),(('one',None),-arc(j,i))],1)
                lower([(('X',i),1),((i,j),-q)],1)
                lower([(('Y',j),1),((i,j),-q)],1)
        return lp(A,b) is not None

    def mat(L):
        for s in range(2, L + 1):
            for ell in product(range(1, L), repeat=s):
                if sum(ell) != L:
                    continue
                for A in product((0, 1), repeat=s * (s - 1) // 2):
                    K = [[0] * s for _ in ell]
                    for (i, j), a in zip(combinations(range(s), 2), A):
                        K[i][j] = a
                        K[j][i] = -a
                    yield (ell, K)

    def det(M):
        n = len(M)
        z = 1
        for i in range(n - 1):
            if not M[i][i]:
                j = next((j for j in range(i + 1, n) if M[j][i]), None)
                if j is None:
                    return 0
                M[i], M[j] = (M[j], M[i])
            u = M[i]
            w = u[i]
            for j in range(i + 1, n):
                v = M[j]
                x = v[i]
                for k in range(i + 1, n):
                    v[k], rem = divmod(v[k] * w - x * u[k], z)
                    assert not rem
            z = w
        return abs(M[-1][-1])

    # Multiplication in the squarefree spanning set after quadratic substitutions.
    def matgen(ell, K):
        s = len(K)

        def red(mask, i):
            if not mask >> i & 1:
                return ((mask | 1 << i, 1),)
            h = mask ^ 1 << i
            Z = {h: -ell[i]}
            for j, k in enumerate(K[i]):
                if k:
                    for m, u in M[h][j]:
                        Z[m] = Z.get(m, 0) + u * k
            return tuple(((m, u) for m, u in Z.items() if u))
        M = []
        for mask in range(1 << s):
            M.append([red(mask, i) for i in range(s)])
        for w in (0, 1, -1, 2, 3):
            coef = [1 + w * 3 * sum((r[j] for r in K)) for j in range(s)]
            B = []
            for mask in range(1 << s):
                U = [0] * (1 << s)
                U[mask] = -2 * w * sum(ell)
                for j, b in enumerate(coef):
                    for m, a in M[mask][j]:
                        U[m] += a * b
                B.append(U)
            yield B

    # Field echelon form for the stacked matrices.
    def lin(M, p):
        Z = {}
        for row in M:
            t = [a % p for a in row]
            for i in range(len(t)):
                a = t[i]
                if not a:
                    continue
                if i in Z:
                    t = [(b - a * c) % p for b, c in zip(t, Z[i])]
                else:
                    z = pow(a, -1, p)
                    Z[i] = [b * z % p for b in t]
                    break
        return Z

    def tests(L):
        C = Counter()
        out = []
        for el, K in mat(L):
            counts[len(el)] += 1
            h = 0
            B = []
            for W in matgen(el, K):
                B += W
                h = gcd(h, det([r.copy() for r in W]))
                while h and h % 2 == 0:
                    h //= 2
                while h and h % 3 == 0:
                    h //= 3
                if h == 1:
                    break
            assert h > 0
            p = 5
            while h > 1:
                if h % p:
                    p += 2
                    continue
                while h % p == 0:
                    h //= p
                Z = lin(B, p)
                codim = len(B[0]) - len(Z)
                C[p, codim] += 1
                if codim:
                    out.append((p, Z, el, K))
        assert C == Counter({(5,1):167, (5,2):142, (7,0):1, (7,1):53, (7,2):6,
                             (11,1):20, (11,2):1, (13,1):14, (13,2):7, (17,1):24,
                             (19,1):1, (29,1):42, (43,1):2, (79,1):2})
        print('field rank defects', sorted(C.items()))
        return out

    # Recover monomial vectors and test the quadratic equations directly.
    def supports(p, Z, el, K):
        s = len(el)
        idx = range(s)
        free = [i for i in range(1 << s) if i not in Z]
        for v in product(range(p), repeat=len(free)):
            a = [0] * (1 << s)
            for i, x in zip(free, v):
                a[i] = x
            for i in sorted(Z, reverse=True):
                a[i] = -sum((x * y for x, y in zip(Z[i], a))) % p
            if a[0] != 1:
                continue
            u = [a[1 << i] for i in idx]
            if any(((u[i] * u[i] + el[i] - sum((x * y for x, y in zip(K[i], u)))) % p for i in idx)):
                continue
            yield u

    def witness(p, u, el, K):
        s = len(u)
        idx = range(s)
        R = [r for r in product((-1, 0, 1), repeat=s) if not sum((a * b for a, b in zip(r, u))) % p and (not any((r[i] == 1 and r[j] == -1 for i, j in combinations(idx, 2))))]
        for sign in [-1, 1]:
            for i in idx:
                I = {k for k in idx if K[k][i] == sign}
                if len(I) < 3 and (not any((r[i] == sign for r in R))):
                    return False
                for j in idx:
                    if i == j:
                        continue
                    J = {k for k in idx if K[k][j] == sign}
                    if j not in I and len(I - J) < 2 and (not any((r[i] == sign and r[j] != sign for r in R))):
                        return False
        return True
    counts = Counter()
    field = Counter()
    for p, Z, el, K in tests(5):
        for u in supports(p, Z, el, K):
            if not witness(p, u, el, K):
                continue
            field[p, tuple(sorted(u))] += 1
            w = [(x + p // 2) % p - p // 2 for x in u]
            assert sum(map(abs, w)) < p
            assert sum((sum((a * b for a, b in zip(row, w))) for row in K)) % 2
    assert counts == Counter({2: 8, 3: 48, 4: 256, 5: 1024})
    assert field == Counter({(17, (0, 1, 1, 16, 16)): 24})
    # Extra skew pairing (5.10), applied before removing any type.
    def refine(q, ans):
        counts = Counter()
        for u, ell, c, D, k, t0, leaf in ans:
            s = len(u)
            R = [r for r in product((-1, 0, 1), repeat=s)
                 if (sum(x * z for x, z in zip(r, u)) - c) % q == 0]
            if not comp(q, u, ell, c, D, k, t0, R, weighted=True):
                continue
            assert comp(q, u, ell, c, D, k, t0, leaf, weighted=True)
            assert u == (1, 1, 2, 2) and ell == (1, 1, 1, 1) and k == 0
            # The internal digraph is empty or a transitive triple with
            # equal-weight endpoints and a middle of the opposite weight.
            if D:
                assert len(D) == 3 and any(
                    u[i] == u[h] != u[j] and set(D) == {(i,j),(i,h),(j,h)}
                    for i,j,h in permutations(range(s), 3))
            v = [q * f - x for f, x in zip(ell, u)]
            P = sum(x * y for x, y in zip(u, v))
            W = sum(v[i] * u[j] for i, j in D)
            orders = []
            for j in range(q):
                t = t0 + j * q ** 2
                n = q * t + 2
                d = t - k
                E = sum(u)
                C = (t - E) // q + d * k + P - q * W
                V = 2*E - q*(2*d*E + 3*P) + q*q*(2*d*d*E + 2*d*P + 4*W)
                if (V + q*n*C) % (q**3) == 0:
                    orders.append(t)
            counts[len(D), tuple(orders)] += 1
        assert counts == Counter({(0, (12,)): 1, (3, (30,)): 8})
        print("Ordinary skew pairing: internal arc counts and t representatives", sorted(counts.items()))

    bins = {}
    for q in range(3, 15):
        for L in range(2, 6):
            if q > 10 and (q, L) != (14, 5):
                continue
            if L % 2 and q % 4 != 2:
                continue
            ans = band(q, L, show(q, L))
            for items in ans:
                assert joint(q, *items)
            flags = Counter(((u, c, k, t0) for u, e, c, d, k, t0, V in ans))
            if (q, L) == (3, 4):
                refine(q, ans)
                assert flags == Counter({((0, 2, 2, 2), 1, 0, 9): 3, ((1, 1, 2, 2), 1, 0, 12): 9})
            else:
                assert not ans
    assert [list(key) + list(value) for key, value in sorted(bins.items())] == [
        [int(z.strip()) for z in line.split('|')[1:-1]] for line in SIEVE_COUNTS.splitlines()]
    print('exceptional degree and carry sieve', sorted(bins.items()))
    small = []
    for q in range(3, 11):
        for t in range(3, 6):
            n = q * t + 2
            if 2 * t % q or (q % 4 == 0 and t % q):
                continue
            for E in range((n + 1) // 2, 3 * q):
                r = (E - t) % q
                if r > 1 or (2 * E - r * n) % q:
                    continue
                if t == 3 and (r == 0 or n != 2 * E):
                    continue
                assert 2 * E == n
                small.append((q, t, E))
                for d in range(3, t + 1):
                    assert (n * d * (d + 1) - 2 * t // q - t * (t - n * d - E)) % q
    assert small == [(4, 4, 9), (6, 3, 10), (10, 5, 26)]

    # Affine planes and normal directions for four exceptions.
    def dt(a, b, c):
        return a[0] * (b[1] * c[2] - b[2] * c[1]) + a[1] * (b[2] * c[0] - b[0] * c[2]) + a[2] * (b[0] * c[1] - b[1] * c[0])

    def chk():
        V = [r for r in product((-1, 0, 1), repeat=4) if not any((a == 1 and b == -1 for a, b in combinations(r, 2)))]

        def good(W):
            if not all((any((r[i] == z and r[j] != z for r in W)) for i, z in [(0, 1), (3, -1)] for j in range(4) if i != j)):
                return False
            for A in product((0, 1), repeat=6):
                D = [(i, j) for a, (i, j) in zip(A, combinations(range(4), 2)) if a]
                ok = True
                for z in [-1, 1]:
                    G = D if z == 1 else [(b, a) for a, b in D]
                    C = [{h for h, j in G if j == i} for i in range(4)]
                    for i in range(4):
                        if len(C[i]) < 3 and (not any((r[i] == z for r in W))):
                            ok = False
                            break
                        if any((j not in C[i] and len(C[i] - C[j]) < 2 and (not any((r[i] == z and r[j] != z for r in W))) for j in range(4) if i != j)):
                            ok = False
                            break
                    if not ok:
                        break
                if ok:
                    return True
            return False
        assert len(V) == 48
        T = []
        for a, b, c in combinations(V, 3):
            u = tuple((v - h for v, h in zip(b, a)))
            v = tuple((x - h for x, h in zip(c, a)))
            p = next(((i, j) for i, j in combinations(range(4), 2) if u[i] * v[j] != v[i] * u[j]), None)
            if p is None:
                continue
            i, j = p
            other = [k for k in range(4) if k not in p]
            W = [z for z in V if all((dt((u[i], u[j], u[k]), (v[i], v[j], v[k]), (z[i] - a[i], z[j] - a[j], z[k] - a[k])) == 0 for k in other))]
            if good(W):
                T.append(W)
        assert len(T) == 4 and all((sorted(W) == [(0, -1, 0, -1), (0, 0, -1, -1), (1, 0, 1, 0), (1, 1, 0, 0)] for W in T))
        Z = {}
        for a, b, c, d in combinations(V, 4):
            U = [(x - y, h - y, k - y) for x, y, h, k in zip(b, a, c, d)]
            w = (dt(U[1], U[2], U[3]), -dt(U[0], U[2], U[3]), dt(U[0], U[1], U[3]), -dt(U[0], U[1], U[2]))
            g = gcd(*w)
            if not g:
                continue
            if next((x for x in w if x)) < 0:
                g = -g
            w = tuple((x // g for x in w))
            key = (w, sum((x * y for x, y in zip(a, w))))
            Z[key] = max(abs(g), Z.get(key, 0))
        assert len(Z) == 12706
        H = []
        for (w, c), g in Z.items():
            W = [r for r in V if sum((x * y for x, y in zip(r, w))) == c]
            if good(W):
                H.append((w, c, g, 2 * g * sum((x * x for x in w))))
        assert len(H) == 51 and max((h[3] for h in H)) == 88
        assert sum((h[1] == 0 for h in H)) == 5 and max((h[3] for h in H if not h[1])) == 56
        print('four exceptions: 48 rows, 1 plane excluded by strength, 51 hyperplanes, L <= 88')
    chk()

    # A rational null direction compatible with the incidence witnesses alone.
    witness_rows = [(0, 0, 0, 0)]
    for z in (-1, 1):
        for i in (0, 1):
            for j in (2, 3):
                witness_rows.extend([tuple(z * int(h in (i, j)) for h in range(4))] * 3)
    assert all(r[0] + r[1] == r[2] + r[3] for r in witness_rows)
    for i, j in permutations(range(4), 2):
        for z in (-1, 1):
            assert sum(r[i] == z and r[j] != z for r in witness_rows) >= 2
            assert sum(r[i] == z for r in witness_rows) >= 3
    for h in range(-2, 3):
        for q in range(11, 17):
            if (4 + 3 * h * h) % q == 0:
                assert q == 16 and abs(h) == 2
                a = (q - h) // 2
                assert (h * a - 1 - a * a) % q != 0


# Section 6. All cutoffs are represented as q = r+12*x, x >= 0.

def _positive_profiles():
    for R in (0, 1):
        for J, D in product(range(1, 12), repeat=2):
            for K in range(D):
                if R + bool(K) != 1:
                    continue
                a, b, c = (J - R, D - K, D * J - R * K)
                B, C = (R + D - 1, J + K - 1)
                assert B > 0
                det = B * (c - a) - C * (b - a)
                assert det > 0
                for z in range(1, 2 * max(B, C) + 1):
                    m1 = z * (c - a) - C * (c - 2 * a)
                    k1 = B * (c - 2 * a) - z * (b - a)
                    m0 = c - a - C * (2 - K - J - R + z)
                    k0 = B * (2 - K - J - R + z) - (b - a)
                    yield (R, J, D, K, z, det, m1, k1, m0, k0)

def _positive_bounds(p, q):
    R, J, D, K, z, det, m1, k1, m0, k0 = p
    m = m1 * q + m0
    k = k1 * q + k0
    t = det * (2 * q + 1) - m - k
    g = det * (q // 3 + 1)
    f = det * (q // 2 + 1)
    P = [m - g, t - g, k - g, t - k, det * q - k, m - R * det * (q + 1), k - bool(K) * f, t - bool(K) * f]
    for size, b, r, w in [(m, J, g, 6), (t, D, g, 6), (t, K, f, 4)]:
        if b:
            P.extend([size - (b - 1) * det - r, size - b * (q // w + 1) * det])
            if b >= 2:
                P.append(size - 2 * r + det)
            if b >= 3:
                P.append(size - 3 * r + 5 * det)
    return (P, [2 * m - 3 * g, 2 * k - 3 * g, 2 * t - 3 * g], [m - g * J, t - g * D], [2 * k - 3 * f, 2 * t - 3 * f] if K else [], [t - f * K] if K else [])

def _positive_interval(lo, hi, fs, gs):
    # Intersect with s+x*(t-s) >= 0, allowing an unbounded upper endpoint.
    assert len(fs) == len(gs)
    for s, t in zip(fs, gs):
        d = t - s
        if d > 0:
            lo = max(lo, -(s // d))
        if d < 0:
            hi = min(hi, s // -d) if hi is not None else s // -d
        if d == 0 and s < 0:
            return (1, 0)
    return (lo, hi)

def check_positive():
    out = [0, 0, 0]
    survivors = set()
    num_profiles = 0
    for p in _positive_profiles():
        num_profiles += 1
        R, J, D, K, z, det, m1, k1, m0, k0 = p
        a, b, c = (J - R, D - K, D * J - R * K)
        B, C = (R + D - 1, J + K - 1)
        assert B * m1 + C * k1 == z * det and B * m0 + C * k0 == det
        assert (b - a) * m1 + (c - a) * k1 == (c - 2 * a) * det
        assert (b - a) * m0 + (c - a) * k0 == (2 - K - J - R + z) * det
        for r in range(3, 15):
            fs, gs = (_positive_bounds(p, r), _positive_bounds(p, r + 12))
            lo, hi = _positive_interval(0, None, fs[0], gs[0])
            if hi is not None and lo > hi:
                out[0] += 1
                continue
            ok = False
            for i, j in product([1, 2], [3, 4] if K else [3]):
                u, v = _positive_interval(lo, hi, fs[i] + fs[j], gs[i] + gs[j])
                # Check one full period of the two integrality conditions.
                end = u + det if v is None else min(u + det, v + 1)
                for x in range(u, end):
                    q = r + 12 * x
                    m, rem_m = divmod(m1 * q + m0, det)
                    k, rem_k = divmod(k1 * q + k0, det)
                    if rem_m or rem_k:
                        continue
                    ok = True
                    t = 2 * q + 1 - m - k
                    survivors.add((R, J, D, K, z, r))
                    if (R, J, D, K, z) == (0, 2, 2, 1, 2):
                        assert v is not None and x + det > v
                        assert (q, m, k, t) == (5, 5, 3, 3)
                    else:
                        assert (R, J, D, K, z) == (1, 3, 1, 0, 2)
                        assert (3 * m1, 3 * m0) == (4 * det, det)
                        assert (3 * k1, 3 * k0) == (det, det)
                        assert q % 3 == 2 and k == t and (m == 4 * k - 1)
            out[2 if ok else 1] += 1
    assert num_profiles == 13662 and out == [163899, 40, 5]
    assert survivors == {(0, 2, 2, 1, 2, 5)} | {(1, 3, 1, 0, 2, r) for r in (5, 8, 11, 14)}
    # §6.4. Compare coefficient triples of (qA-1)(qB-1) for the equal shores.
    for d in (3, 5):
        left = {(a*b, -a-b, 1): (a, b)
                for a in range(1, d+1, 2) for b in range(a, d+1, 2)}
        assert len(left) == ((d+1)//2) * ((d+3)//2) // 2
        pairs = set()
        for u in range(1, 2*d, 2):
            for v in range(u+2, 2*d-1-u, 2):
                if (u*v, -u-v, 1) in left:
                    assert left[u*v, -u-v, 1] == (u, v)
                    pairs.add(((d+u)//2, (d+v)//2))
                else:
                    assert (d, u, v) == (5, 1, 7)
        assert pairs == ({(2, 3)} if d == 3 else {(3, 4), (3, 5), (4, 5)})
    assert [(i, j) for i in range(2) for j in range(4)
            if ((5-3*i)*(10-3*j), -(5-3*i)-2*(10-3*j)) == (8, -10)] == [(1, 2)]
    print('Section 6: arbitrary three levels at 2q+1, all-q interval checks', out)


# Sections 7-9.  All adjacency and mass-level sets are integer bit masks.
def check_criteria():
    from fractions import Fraction as Rat

    def members(mask):
        while mask:
            bit = mask & -mask
            yield bit.bit_length() - 1
            mask ^= bit

    def mask_of(points):
        mask = 0
        for x in points:
            mask |= 1 << x
        return mask

    def transpose(rows):
        cols = [0] * len(rows)
        for x, row in enumerate(rows):
            bit = 1 << x
            for y in members(row):
                cols[y] |= bit
        return cols

    def classes(rows):
        cells = {}
        for i, row in enumerate(rows):
            k = row.bit_count()
            cells[k] = cells.get(k, 0) | (1 << i)
        return [cells[k] for k in sorted(cells)]

    def load(q, cols, j, mask):
        return ((mask >> j) & 1) + q * (cols[j] & mask).bit_count()

    def cut_test(q, cols):
        # Group identical integer inequalities, then compare rational endpoints.
        n = len(cols)
        levels = classes(cols)
        prefixes = [0]
        for h in levels:
            prefixes.append(prefixes[-1] | h)
        all_v = prefixes[-1]
        for i, x in enumerate(prefixes):
            for y0 in prefixes[i:]:
                y = all_v ^ y0
                if y == all_v:
                    continue
                fsum = x.bit_count() - y.bit_count()
                inequalities = {
                    (1 + q * col.bit_count() - n,
                     load(q, cols, j, x) - load(q, cols, j, y) - fsum)
                    for j, col in enumerate(cols)}
                if any(a > 0 and not b for a, b in inequalities):
                    continue
                left = max([Rat(0)] + [Rat(-a, b) for a, b in inequalities if b < 0])
                right = min([Rat(1)] + [Rat(-a, b) for a, b in inequalities if b > 0])
                if left <= right:
                    return True
        return False

    def omission_prices(q, rows, t):
        prices = []
        count, total = 0, Rat(0)
        for h in classes(rows):
            s = h.bit_count()
            k = s - min(q, s // 2)
            z = sorted(int(x == t) + q * ((rows[x] >> t) & 1) for x in members(h))
            total += Rat(s * sum(z[:k]), k)
            count += s
            prices.append(total / count)
        return prices

    def structure(q, rows, cols, t):
        n = len(rows)
        full = (1 << n) - 1
        assert all(row & (1 << i) == 0 for i, row in enumerate(rows))
        assert len(classes(rows)) > 1 and len(classes(cols)) > 1
        assert rows[t].bit_count() != cols[t].bit_count()
        for matrix in (rows, cols):
            seen, pending = 1 << t, 1 << t
            while pending:
                bit = pending & -pending
                pending ^= bit
                new = matrix[bit.bit_length() - 1] & ~seen
                pending |= new
                seen |= new
            assert seen == full
        # A topological pass off t checks that every cycle uses t and finds
        # the shortest return, including the first and final arc.
        missing = full ^ (1 << t)
        distances = [n + 1] * n
        for x in members(rows[t]):
            distances[x] = 1
        while missing:
            layer = mask_of(x for x in members(missing) if not cols[x] & missing)
            assert layer
            for x in members(layer):
                for y in members(rows[x]):
                    distances[y] = min(distances[y], 1 + distances[x])
            missing ^= layer
        assert q < distances[t] <= n
        # Every proper module has an outside entrance. For each possible
        # containing row distinguish every pair by an outsider of that row.
        for h in set(rows):
            exterior = full ^ h
            assert len({(rows[x] & exterior, cols[x] & exterior)
                        for x in members(h)}) == h.bit_count()

    def old_tests(q, rows, cols, t, v, w, block, exterior_law):
        n = len(rows)
        full = (1 << n) - 1
        assert not cols[v] & ~cols[w] and (rows[v] >> w) & 1
        assert not block & ~cols[t]
        s = Rat(block.bit_count(), n)
        assert q * s > 1 and load(q, cols, t, full) > n
        assert not block & exterior_law and exterior_law
        u = (1 - s) / exterior_law.bit_count()
        into = 0
        for x in members(block):
            into |= cols[x]
        assert s + q * (into & exterior_law).bit_count() * u <= 1
        assert all(load(q, cols, y, exterior_law) * u <= 1
                   for y in members(full ^ block))

    def family_i(q, b, m):
        length = (q - 1) * b
        t = m
        size = m + length
        n = size + b
        rows = [1 << ((x + 1) % size) for x in range(size)] + [1 << t] * b
        for i in range(m):
            rows[i] |= 1 << t
        for j in range(b):
            rows[m - b + j] |= 1 << (size + j)
        cols = transpose(rows)
        structure(q, rows, cols, t)
        block = mask_of(range(m)) | mask_of(range(size, n))
        old_tests(q, rows, cols, t, size, t, block, mask_of(range(m, size)))
        assert not cut_test(q, cols)
        assert all(load(q, cols, t, h) > h.bit_count() for h in classes(rows))
        h = classes(rows)[0]
        retained = h ^ mask_of(range(size, size + q))
        assert retained.bit_count() == q * b - q == h.bit_count() - min(q, h.bit_count() // 2)
        assert all(load(q, cols, j, retained) < retained.bit_count() for j in range(n))

    def family_ii(q, r):
        from itertools import combinations, islice
        length = q + 2
        k = r + length - 1
        a, b = k // q + 1, (3 * k) // (2 * (q - 1))
        big = 8 * r
        tp = r + big + b
        t = tp + 1
        n = t + 1 + length
        rows = [0] * n
        for i in range(r):
            run = [(i + j) % r for j in range(a - 1)]
            for j in range(8):
                label = r + 8 * i + j
                for x in run + [(i + a - 1 + j) % r]:
                    rows[x] |= 1 << label
                rows[label] = (1 << t) | (1 << tp)
        for j, pair in enumerate(islice(combinations(range(r), 2), b)):
            label = r + big + j
            for x in pair:
                rows[x] |= 1 << label
            rows[label] = 1 << t
        for x in range(a):
            rows[x] |= 1 << tp
        for x in range(tp, n - 1):
            rows[x] = 1 << (x + 1)
        rows[t] |= 1 << (t + 2)
        rows[-1] = (1 << r) - 1
        cols = transpose(rows)
        structure(q, rows, cols, t)
        old_tests(q, rows, cols, t, t + 1, t + 2,
                  mask_of(range(r, tp)), mask_of(range(tp, n)))
        levels = classes(cols)
        assert [h.bit_count() for h in levels] == [k, b + 1, big, 1, 1]
        assert cut_test(q, cols)
        assert all(2 * load(q, cols, j, levels[0]) + load(q, cols, j, levels[1])
                   < 2 * k + b + 1 for j in range(n))
        prefix = 0
        full = (1 << n) - 1
        for i, h in enumerate(levels):
            prefix |= h
            target = t if i else tp
            assert load(q, cols, target, prefix) > prefix.bit_count()
            assert load(q, cols, target, full) > n
        assert all(price > 1 for price in omission_prices(q, rows, t))

    for q in range(2, 7):
        for b, m in [(q + 4, q + 5), (2 * q + 7, 3 * q + 11)]:
            family_i(q, b, m)
        family_ii(q, 16 * q * q)
        for d in range(2, 5):
            n = q * d + 1
            rows = [mask_of((i + j) % n for j in range(1, d + 1)) for i in range(n)]
            cols = transpose(rows)
            assert cut_test(q, cols)
            assert classes(rows) == classes(cols) == [(1 << n) - 1]
            assert all(1 + q * row.bit_count() == n for row in rows + cols)
            # The cyclic average of all translated omission masks is uniform.
            g = n - q
            masks = [mask_of((i + j) % n for j in range(g)) for i in range(n)]
            assert all(sum((h >> j) & 1 for h in masks) == g for j in range(n))
            assert all(max(load(q, cols, j, h) for j in range(n)) > g for h in masks)
    print('Sections 7-9: 10 family I, 5 family II, 15 equality controls passed')


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O. Assertions verify the certificates.")
    check_front()
    check_zero()
    check_positive()
    check_criteria()
    print("All DATG 103 exact checks passed.")
