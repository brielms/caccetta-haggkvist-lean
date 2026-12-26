"""Exact checks for DATG 93. Run with -B -W error, with assertions enabled."""
from fractions import Fraction as F
from itertools import combinations, product
from math import gcd

if not __debug__:
    raise RuntimeError("Enable assertions")


def bits93(s):
    while s:
        a = s & -s
        yield a.bit_length()-1
        s -= a


def roll93(mask, i, n):
    return ((mask << i) | (mask >> (n-i))) & ((1 << n)-1)


def union93(rows, mask):
    r = 0
    for i in bits93(mask):
        r |= rows[i]
    return r


def reverse93(rows):
    a = [0]*len(rows)
    for i, v in enumerate(rows):
        for j in bits93(v):
            a[j] |= 1 << i
    return a


def reach93(rows, k):
    reach = list(rows)
    for _ in range(1, k):
        reach = [v | union93(reach, v) for v in rows]
    return reach


def free93(rows, q):
    return not any(r >> i & 1 for i, r in enumerate(reach93(rows, q)))


def base93(q, d, loss=1):
    n = q*d+1
    for extra in combinations(range(2, n), d-1-loss):
        mask = 2 + sum(1 << j for j in extra)
        b = list(bits93(mask))
        r = mask
        for _ in range(q-2):
            new = r
            for j in b:
                new |= roll93(r, j, n)
            r = new
            if r & 1:
                break
        if r & 1 or any(r >> (n-j) & 1 for j in b):
            continue
        optional = sum(1 << j for j in range(1, n)
                       if not (r >> (n-j) & 1 or mask >> j & 1))
        yield mask, optional


def search93(q, d, loss, hole, spare, limit=None):
    # hole = 1 requires exactly one short row at a nonzero vertex
    n = q*d+1
    result = set()
    count = eligible = nodes = leaves = 0
    for mask, opt in base93(q, d, loss):
        if limit is not None and opt.bit_count() > limit:
            continue
        count += 1
        if opt.bit_count() < loss+spare:
            continue
        eligible += 1
        a = [roll93(mask, i, n) for i in range(n)]
        options = [roll93(opt, i, n) for i in range(n)]

        def extend(todo, short):
            nonlocal nodes, leaves
            nodes += 1
            if not todo:
                if not short:
                    leaves += 1
                    result.add((0, *a[1:]))
                return
            forbidden = reach93(reverse93(a), q-1)
            best = n+1
            must = 0
            for i in bits93(todo):
                ok = options[i] & ~forbidden[i]
                size = ok.bit_count()
                if size < loss:
                    must += 1
                    if must > short or size < loss-1:
                        return
                if size < best:
                    x, choices, best = i, ok, size
            old = a[x]
            for spend in range(short+1):
                for take in combinations(bits93(choices), loss-spend):
                    a[x] = old | sum(1 << j for j in take)
                    extend(todo ^ (1 << x), short-spend)
            a[x] = old
        for heads in combinations(bits93(opt), loss+spare):
            a[0] = mask | sum(1 << j for j in heads)
            extend((1 << n)-2, hole)
    return (count, eligible, nodes, leaves, len(result)), result


def anti93(rows):
    return all(u & ~v for i, u in enumerate(rows) for j, v in enumerate(rows) if i != j)


def adj93(rows, q):
    """Bareiss elimination with identity RHS and exact back substitution."""
    n = len(rows)
    a = [[int(i == j) + q*((v >> j) & 1) for j in range(n)] for i, v in enumerate(rows)]
    m = [r + [int(i == j) for j in range(n)] for i, r in enumerate(a)]
    prev = 1
    for k in range(n):
        pivot = m[k][k]
        assert pivot % q == 1
        for i in range(k+1, n):
            b = m[i][k]
            for j in range(k+1, 2*n):
                m[i][j], rem = divmod(pivot*m[i][j] - b*m[k][j], prev)
                assert rem == 0
        prev = pivot
    det = prev
    H = [[0]*n for _ in rows]
    for i in reversed(range(n)):
        for j in range(n):
            H[i][j], rem = divmod(det*m[i][n+j]-sum(m[i][k]*H[k][j]
                                  for k in range(i+1,n)), m[i][i])
            assert rem == 0
    for i, v in enumerate(rows):
        for j in range(n):
            assert H[i][j]+q*sum(H[k][j] for k in bits93(v)) == det*(i == j)
    return det, H


def blank93(rows, q, d, short):
    n = q*d+1
    assert len(rows) == n and not rows[0] and free93(rows, q)
    assert sorted(r.bit_count() for r in rows[1:]) == [d-1]*short+[d]*(n-1-short)
    assert anti93(rows[1:])
    # Recognize the normal forms in Proposition 3.5.
    family = set()
    for step in range(1,n):
        if gcd(n,step) == 1:
            pattern = sum(1 << (t*step % n) for t in range(1,d+1))
            arcsets = [0]+[roll93(pattern,x,n) for x in range(1,n)]
            if short:
                arcsets[-step] ^= 1
            family.add(tuple(arcsets))
            if short:
                label = [(j+step) % n for j in range(n)]
                label[0], label[-step] = label[-step], label[0]
                relabeled = [0]*n
                for j, row in enumerate(arcsets):
                    relabeled[label[j]] = sum(1 << label[k] for k in bits93(row))
                family.add(tuple(relabeled))
    assert tuple(rows) in family
    pred = reverse93(rows)
    P = list(bits93(((1 << n)-2) & ~reach93(pred, q-1)[0]))
    assert len(P) >= d + short
    det, H = adj93(rows, q)
    b = list(map(sum, zip(*H)))
    mod = q**(q+1)
    assert det % mod == 1
    assert all(H[k][k] % mod == 1 and b[k] % q == 1 for k in range(n))
    assert all(H[j][0] % (q**q) == 0 for j in P)
    for k in range(n):
        vec = [int(k == j) for j in range(n)]
        for _ in range(q):
            vec = [int(k == j)-q*sum(vec[t] for t in bits93(r)) for j, r in enumerate(rows)]
        assert all((vec[j] - H[j][k]) % mod == 0 for j in range(n))
    deg = [r.bit_count() for r in pred]
    level2 = [sum(deg[k] for k in bits93(v)) for v in pred]
    for k in range(n):
        ratio = 1+q*(deg[0]-deg[k])+q*q*(level2[k]-level2[0]+deg[0]*(deg[0]-deg[k]))
        assert (b[k]-ratio*b[0]) % q**3 == 0
    den = b[0]*det
    C = [[q*(b[k]*H[j][0]-H[j][k]*b[0]) for k in range(n)] for j in range(n)]
    assert not any(map(sum,zip(*C)))
    assert all(row[0] == 0 for row in C)
    if not short:
        assert n*sum(b) == n*det+(n-1)*b[0]
        for j in range(n):
            assert n*sum(H[j]) == det+(n-1)*H[j][0]
            assert n*sum(C[j]) == q*(n*det*H[j][0]-den)
    ans = [F(b[k],b[0])+sum(sorted(F(C[j][k],den) for j in P)[:d]) for k in range(n)]
    bottom = [None]*n
    for J in combinations(P,d):
        assert free93([sum(1 << j for j in J), *rows[1:]], q)
        z = [b[k]*det+sum(C[j][k] for j in J) for k in range(n)]
        h = det*(det+q*sum(H[j][0] for j in J))
        assert z[0] == den and h % mod == 1
        for k in range(n):
            assert z[k]+q*(sum(z[x] for x in bits93(pred[k]))+(k in J)*den) == h
            assert (z[k]-h*(1-q*(deg[k]+(k in J)))) % (q*q) == 0
            col = sum(H[j][k] for j in J)
            assert (z[k]*det**2-h*(b[k]*det-q*b[0]*col)) % (q*mod) == 0
            g = F(z[k],den)
            if bottom[k] is None or g < bottom[k]:
                bottom[k] = g
        if short:
            for y in J:
                if (pred[0] & ~pred[y]) == 0:
                    diff = pred[y] & ~pred[0]
                    assert z[y]+q*sum(z[x] for x in bits93(diff)) == (1-q)*den
        if not short:
            assert sum(z) == h
            assert all(v == den for v in z)
    assert bottom == ans
    if short:
        assert min(ans[1:]) <= F(1-q, q+1)
    return len(P), min(ans[1:])


def check_blanks():
    # (q,d) -> two (masks, eligible, nodes, boundary, short, short-antichain)
    # rows for losses 1,2. '-' in the paper is None here.
    cases = {
        (5,4): ((10,8,199,3,68,4), (4,4,37,2,1,1), F(-48373812544,43184777861)),
        (6,4): ((12,9,247,4,246,6), (4,4,44,3,2,2), F(-47892779001311,43475617349479)),
        (7,4): ((12,9,509,4,582,6), (6,6,46,3,2,2),
                F(-74254195006172881550017,68254803961856354157512)),
        (5,5): ((14,9,230,None,None,None), (23,10,74,3,2,2),
                F(-2169712723031664,1979358315244391)),
        (6,5): ((20,12,318,5,328,8), (27,15,108,5,4,4),
                F(-15391417774697475493025,14230220239859670543001)),
        (7,5): ((10,6,2592,None,None,None), (11,7,48,2,1,1),
                F(-16352522650379601517252,15272855636329748505719)),
        (5,6): ((30,15,253,6,170,10), (52,28,156,6,5,5),
                F(-24728495918734247379,22859293570466090726)),
        (7,6): ((30,15,1510,6,None,None), (40,28,171,6,None,None), None)}
    for (q,d), (first, second, margin) in cases.items():
        for loss, cap, expected in [(1, None, first), (2, 5, second)]:
            stats, target = search93(q,d,loss,0,1,cap)
            assert stats == (*expected[:3],0,0) and not target
            print("blank search", q, d, loss, stats, end=" ")
            if expected[3] is not None:
                _, boundary = search93(q,d,loss,0,0,cap)
                assert len(boundary) == expected[3]
                for rows in sorted(boundary):
                    assert blank93(rows,q,d,0) == (d,1)
                print("boundary", len(boundary), end=" ")
            if expected[4] is not None:
                _, short = search93(q,d,loss,1,1,cap)
                keep = [v for v in sorted(short) if anti93(v[1:])]
                assert (len(short), len(keep)) == expected[4:]
                assert {blank93(v,q,d,1) for v in keep} == {(d+1,margin)}
                print("short",len(short), len(keep), margin, end="")
            print()


def check_growth93():
    for q in range(3, 22):
        for d in range(4, 32):
            for t in range(1, (d+1)//4+1):
                h = d-t
                for m in range(t+1, (q-1)*t+1):
                    a = (m-1)//t
                    assert 1 <= a <= q-2 and a*h >= t+m-1
    # These algebraic controls are independent of the free search.
    # The cyclic order has d-1 short jumps and one step d+1 at every
    # nonblank vertex. Use only as a matrix check, without assuming freeness.
    for q in range(5,11):
        d = 4
        n = q*d+1
        mask = (1 << (d+1)) + (1 << d) - 2
        rows = [0] + [roll93(mask,x,n) for x in range(1,n)]
        det, adj = adj93(rows,q)
        b = list(map(sum,zip(*adj)))
        C = [[q*(b[k]*adj[j][0]-b[0]*adj[j][k]) for k in range(n)] for j in range(n)]
        assert not any(map(sum,zip(*C)))
        U = range(1,n)
        for j in U:
            for k in U:
                assert (C[j][k]+q*sum(C[j][x] for x in U if rows[x]>>k&1)
                        -sum(C[j])) == q*b[0]*det*(F(1,n)-int(j == k))
        assert anti93(rows[1:])
        vals = []
        laws = {}
        for J in combinations(range(1,d+3),d):
            filled = [sum(1 << j for j in J),*rows[1:]]
            indeg = [r.bit_count() for r in reverse93(filled)]
            vals.append(len(set(indeg)))
            z = [det*b[k]+sum(C[j][k] for j in J) for k in range(n)]
            laws[J] = len(set(z))
            assert sum(z) == det*(det+q*sum(adj[j][0] for j in J))
            assert all((z[k] - (1-q*indeg[k])*sum(z)) % (q*q) == 0 for k in range(n))
        assert vals.count(1) == 1 and vals.count(2) == 0
        for heads in combinations(range(1,d+3),d+1):
            assert sum(laws[J] <= 2 for J in combinations(heads,d)) <= 2
    print("Cyclic growth bounds and centered response checks passed")


def check_exchanges93():
    # A free control away from the counting boundary. In one phase each
    # tail other than y swaps one old exit for y. Check joint safety and
    # the exact objective increment, without assuming maximality.
    for q in range(2, 13):
        for d in range(4, 7):
            n = (q+1)*d
            base = [((1 << d)-1) << (((x//d+1) % (q+1))*d) for x in range(n)]
            assert free93(base,q)
            assert not (reach93(base,q-1)[0] & ((1 << d)-1))
            for f in range(1,d):
                for spread in [0,1]:
                    moves = base[:]
                    drop = [d + spread*j for j in range(f)]
                    for tail, head in enumerate(drop, 1):
                        moves[tail] ^= (1 << head) | 1
                    assert all(r.bit_count() == d for r in moves) and free93(moves,q)
                    inc = sum(row.bit_count()**2 for row in reverse93(moves))-n*d*d
                    assert inc == f*f+sum(drop.count(j)**2 for j in set(drop))
                    assert inc >= f*(f+1)
    print("Shared-head exchange identities passed")

def zero_incidence():
    rows = [r for r in product((-1, 0, 1), repeat=3)
            if any(r) and not any(r[i] == 1 and r[j] == -1
                                  for i, j in combinations(range(3), 2))]
    assert len(rows) == 19
    ds = set()
    for r, s, t, w in combinations(rows, 4):
        a, b, c = [[v[i] - r[i] for i in range(3)] for v in (s, t, w)]
        ds.add(abs(sum(a[i] * (b[(i+1) % 3]*c[(i+2) % 3]
                               - b[(i+2) % 3]*c[(i+1) % 3]) for i in range(3))))
    assert ds == set(range(11))
    for m, expected in ((7, 147), (8, 192), (9, 243), (25, 1875)):
        tested = passed = 0
        for i, a, b in product(range(3), range(m), range(m)):
            u = [a, b]
            u.insert(i, 1)
            tested += 1
            fibers = [[] for _ in range(m)]
            for r in rows:
                fibers[sum(x*y for x, y in zip(r, u)) % m].append(r)
            for vs in fibers:
                if not all(any(v[j] == s for v in vs)
                           for j in range(3) for s in (1, -1)):
                    continue
                if all(any(v[j] == s and v[k] != s for v in vs)
                       for j, s in ((0, 1), (2, -1)) for k in range(3) if j != k):
                    passed += 1
        assert (tested, passed) == (expected, 0)
        print('triple incidence', m, tested, passed)


def zero_carries(q):
    # Directed acyclic control with both minimum degrees zero.
    n = 9
    edges = [(0, 1), (0, 4), (1, 2), (2, 3), (2, 4), (3, 4),
             (5, 6), (5, 7), (6, 7), (7, 8)]
    def mul(x, rev):
        y = [0] * n
        for i, j in edges:
            if rev:
                i, j = j, i
            y[i] += x[j]
        return y

    def series(x, rev):
        terms = [x]
        for _ in range(n):
            terms.append(mul(terms[-1], rev))
        assert not any(terms[-1])
        hx = [sum((-q)**j * term[i] for j, term in enumerate(terms))
              for i in range(n)]
        assert [a+q*b for a,b in zip(hx,mul(hx,rev))] == x
        return terms, hx

    u = mul([1]*n, False)
    v = mul([1]*n, True)
    (u, a, aa, aaa, *_), x = series(u, False)
    (v, b, bb, bbb, *_), y = series(v, True)
    for m in range(q-1):
        for i in range(n):
            exact = x[i]+y[i]-q**(m+1)*x[i]*y[i]
            expansion = (u[i]+v[i]-q*(a[i]+b[i])+q*q*(aa[i]+bb[i])
                         -q**3*(aaa[i]+bbb[i])
                         -q**(m+1)*(u[i]*v[i]-q*(a[i]*v[i]+u[i]*b[i])
                                     +q*q*(aa[i]*v[i]+a[i]*b[i]+u[i]*bb[i])))
            assert (exact-expansion) % q**min(4,q-m) == 0
    # Test the ordinary-point substitution with a signed synthetic v.
    ell = [0, 1, 0, 1, 0, 0, 1, 0, 0]
    u = [0, 2, 0, 1, 0, 0, 3, 0, 0]
    v = [q*k-j for k,j in zip(ell,u)]
    (u, a, aa, aaa, *_), x = series(u, False)
    (_, b, *_), y = series(v, True)
    (_, at, att, attt, *_), _ = series(u, True)
    (_, le, lee, *_), _ = series(ell, True)
    for i in range(n):
        if not (u[i] or v[i]):
            expr = (a[i]-at[i]+q*(le[i]-aa[i]+att[i])
                    +q*q*(aaa[i]-attt[i]-lee[i]+a[i]*b[i]))
            assert (x[i]+y[i]-q*x[i]*y[i]+q*expr) % q**min(4,q) == 0


def check_zero():
    zero_incidence()
    for q in range(5, 39):
        zero_carries(q)
        for h in range(-2, 3):
            if q >= 11:
                assert all((h*a-1-a*a) % q for a in range(1, q)
                           if q-2*a == h)
            if h:
                assert all(1 <= h*h+f*h+1 <= 7 for f in (-1,0,1))
    print('zero diagonal: walk expansions and endpoint controls passed')


def prime_profiles(q):
    """All integral profiles through (6.7), including both orientations."""
    n = 3 * q + 1
    for e in range(3):
        for K in range(2, 5):
            for b in range(1, q * K + e):
                T = q * K + e - b
                if gcd(b, q) != 1 or b + q * (K - 2) + e <= 2:
                    continue
                classes = []
                for k in range(3):
                    pairs = []
                    for j in range(K + 1):
                        num = q * j + e - k
                        if num % b == 0 and 0 <= num <= b * q:
                            pairs.append((2 + num // b, K - j))
                    if not pairs:
                        break
                    assert len(pairs) == 1 or (k == e and len(pairs) == 2
                        and pairs == [(2, K), (q + 2, K - b)])
                    classes.append(pairs)
                if len(classes) != 3:
                    continue
                base = [p[0] for p in classes]
                for h in range(max(1, T - n + 1), (T - 1) // 2 + 1):
                    m = T - 2 * h
                    sizes = (n - m - h, m, h)
                    assert min(sizes) > 0
                    balance = sum((k * d - j) * sizes[k]
                                  for k, (d, j) in enumerate(base))
                    z, rem = divmod(-balance, e * q + b)
                    if rem or not 0 <= z < sizes[e] or (z and len(classes[e]) == 1):
                        continue
                    assert sum((b + q*k) * (d - 3) * sizes[k]
                               for k, (d, j) in enumerate(base)) + z*q*(b + e*q) == 0
                    yield e, K, b, sizes, base, z


def prime_filter(q, profile):
    e, K, b, sizes, base, z = profile
    lo, mid, hi = sizes
    for k, (d, j) in enumerate(base):
        if k == e and z:
            continue
        internal = (max(0, d - j), j % 2, max(0, j - d))[k]
        if ((internal >= 1 and sizes[k] <= q)
                or (internal >= 2 and sizes[k] <= 2*q)
                or internal * (q//2 + 1) > sizes[k]):
            return 1
        if 2 * max(0, d - j) > lo - int(k == 0):
            return 2
        if (k == 2 and j == 2*d) or (k == 0 and j == 0):
            return 3
    if z and q + 2 - (K - b) > lo - int(e == 0):
        return 4
    if e == 2 and K == 3 and hi - z > mid * (base[1][1]//2):
        return 5
    if e == 1 and K == 3 and mid - z > hi * base[2][1]:
        return 6
    if not z and base[0][1] > base[0][0] and base[2][0] > base[2][1] and 2*hi <= q:
        return 7
    return 0


def prime_walk_control(q):
    # Alternating one-point and g-cycle slots on the directed g-cycle.
    g = q + 1
    t = g // 2
    slots = []
    rows = []
    for j in range(g):
        length = 1 if j % 2 == 0 else g
        start = len(rows)
        slots.append(list(range(start, start + length)))
        rows.extend([set() for _ in range(length)])
    n = len(rows)
    classes = [j % 2 for j in range(g) for _ in slots[j]]
    atoms = [F(1, g * len(s)) for s in slots for _ in s]
    for j, slot in enumerate(slots):
        for i, u in enumerate(slot):
            rows[u].update(slots[(j+1) % g])
            if len(slot) > 1:
                rows[u].add(slot[(i+1) % g])
    cols = [set() for _ in rows]
    for u, row in enumerate(rows):
        for v in row:
            cols[v].add(u)
    assert sum(atoms) == 1
    for u in range(n):
        for side in (rows, cols):
            assert atoms[u] + q*sum(atoms[v] for v in side[u]) == 1
            assert [sum(classes[v] == c for v in side[u]) for c in range(2)] == (
                [0, g] if classes[u] == 0 else [1, 1])
        front = {u}
        for _ in range(q):
            front = {v for x in front for v in rows[x]}
            assert u not in front
    d = (n-1)//q
    assert n == q*d+1
    counts = [1] * n
    moment = 0
    for j in range(5):
        W = sum(counts)
        assert W % t == 0
        moment += (-q)**j * (W-n*d**j)
        assert moment % (q**(j+1)) == 0
        if j == 1:
            assert W - n*d == -t*q*((q-1)//2)
            assert 0 < abs(W-n*d) < d*n and W*(q//2+1) <= n*n
        counts = [sum(counts[v] for v in row) for row in rows]


def check_prime():
    bins = [0]*8
    for q in range(3, 49):
        for profile in prime_profiles(q):
            bins[prime_filter(q, profile)] += 1
    print("§6 scalar profiles, survivor then seven exclusions", bins)
    assert bins == [0, 77, 3, 0, 0, 1, 0, 22]
    for q in range(3, 20, 2):
        prime_walk_control(q)


def cert_loads(q, rows, weights):
    loads = list(weights)
    for i, mass in enumerate(weights):
        if mass:
            for j in rows[i]:
                loads[j] += q * mass
    return loads


def cert_two_cuts(q, rows, block, profiles):
    # Compute the full table in Theorem 8.1 for two flexible rows.
    n = len(rows)
    i, k = block
    cols = [(q * (j in rows[i]) + (j == i), q * (j in rows[k]) + (j == k))
            for j in range(n)]
    cap = [[1 - load for load in cert_loads(q, rows, y)] for y, s in profiles]
    table = list(zip(*cap))
    active = [j for j, col in enumerate(cols) if any(col)]
    for j in active:
        for b in cols[j]:
            if b and min(cols[j]) >= b:
                table.append(tuple(F(c[j], b) - s
                                   for c, (_, s) in zip(cap, profiles)))
    for j, l in combinations(active, 2):
        a, c = cols[j]
        b, d = cols[l]
        det = a * d - b * c
        if det:
            u, v = F(d - b, det), F(a - c, det)
            if min(u, v) >= 0:
                assert a * u + b * v == c * u + d * v == 1
                table.append(tuple(u * z[j] + v * z[l] - s
                                   for z, (_, s) in zip(cap, profiles)))
    lower, upper = F(0), F(1)
    for left, right in table:
        if left < right:
            lower = max(lower, F(-left, right - left))
        elif left > right:
            upper = min(upper, F(left, left - right))
        elif left < 0:
            return None
    return None if lower > upper else (lower, upper)


def cert_graph(q, m, second):
    n = m + 2 * q + 13
    a, d, b, c = m + 1, m + 3, m + 5, m + 6
    rows = [{(j + 1) % n} for j in range(n)]
    extra = {0: {b, c, c + 1 if second else a}, 2: {a, d}, 4: {a, b},
             6: {c, d}, 8: {b, c}}
    for j in range(m):
        rows[j] |= extra.get(j, {a, d, b, c})
    incoming = [set() for _ in rows]
    for j, row in enumerate(rows):
        assert (j + 1) % n in row
        for t in row:
            incoming[t].add(j)
        layer = {j}
        for _ in range(q):
            layer = set().union(*(rows[v] for v in layer))
            assert j not in layer
    assert len(set(map(len, rows))) > 1 and len(set(map(len, incoming))) > 1
    assert len(rows[b]) != len(incoming[b])
    # Every proper nontrivial module would fit in an exterior row.
    for row in rows:
        for size in range(2, len(row) + 1):
            for group in combinations(sorted(row), size):
                subset = set(group)
                first = group[0]
                assert any((rows[t] ^ rows[first]) - subset or
                           (incoming[t] ^ incoming[first]) - subset for t in group[1:])
    return rows, (a, d, b, c)


def cert_star(q, rows, labels, second):
    a, d, b, c = labels
    n = len(rows)
    K = [0] + list(range(c, n))
    length = len(K)
    assert length == 2 * q + 8
    # The blank restriction is a directed path ending at 0.
    H = [[int(i == j) for j in range(length)] for i in range(length)]
    for i in reversed(range(1, length)):
        nxt = (i + 1) % length
        assert rows[K[i]] == {K[nxt]}
        H[i] = [x - q * y for x, y in zip(H[i], H[nxt])]
    colsum = list(map(sum, zip(*H)))
    opts = sorted({1, a, d, c + 2} | ({c + 1} if second else set()))
    mandatory = {b, c}

    def response(heads):
        indices = [K.index(j) for j in heads if j in K]
        h = F(1 + q * sum(H[j][0] for j in indices), colsum[0])
        z = [h * colsum[r] - q * sum(H[j][r] for j in indices)
             for r in range(length)]
        assert z[0] == 1 and h
        full = [F(0)] * n
        for v, mass in zip(K, z):
            full[v] = mass
        loads = cert_loads(q, [heads] + rows[1:], full)
        assert all(loads[v] == h for v in K)
        total = sum(z)
        margins = z + [total - h] + [total - loads[j] for j in range(1, c)]
        return margins, [x / h for x in z]

    constant, _ = response(mandatory)
    singles = [response(mandatory | {v})[0] for v in opts]
    sorted_min = [x + sum(sorted(row[j] - x for row in singles)[:2])
                  for j, x in enumerate(constant)]
    direct = []
    actual_seen = False
    for pair in combinations(opts, 2):
        heads = mandatory | set(pair)
        margins, p = response(heads)
        direct.append(margins)
        if rows[0] == heads:
            actual_seen = True
            assert (min(margins) < 0) == second
        if not second:
            assert min(margins) > 0 and sum(p) > 1
        chords = [K.index(j) for j in heads if j in K and j != c]
        f = F(1, q + 1)
        if not chords:
            assert set(p) == {f}
        if len(chords) == 1:
            t = chords[0]
            assert p[t] - f == q * p[0] / (q**length - 1)
            assert p[t-1] - f == -(q**length) * p[0] / (q**length - 1)
            assert (p[t-1] < 0) == (t == 2)
    assert actual_seen and sorted_min == list(map(min, zip(*direct)))
    assert (min(sorted_min) < 0) == second


def cert_profiles(q, rows, labels, second):
    a, d, b, c = labels
    n = len(rows)
    assert 1 in rows[0] and 2 in rows[1] and 2 not in rows[0] and 0 not in rows[2]
    profiles = []
    for theta in (0, 1):
        y = [F(0)] * n
        s = F(9, 8 * q)
        y[4], y[6], y[8] = F(theta, 2*q), F(1-theta, 2*q), F(1, 4*q)
        for j in range(q):
            y[c + 3 + 2*j] = F(8*q - 15, 8*q*q)
        assert sum(y) + s == 1
        profiles.append((y, s))
        repaired = [set() if j in {0, 2} else row - {0, 2}
                    for j, row in enumerate(rows)]
        assert all(t > j for j, row in enumerate(repaired) for t in row)
        assert max(cert_loads(q, repaired, y) + [s]) <= 1
        split = y.copy()
        split[0] = split[2] = s / 2
        loads = cert_loads(q, rows, split)
        assert max(x for j, x in enumerate(loads) if j not in labels) <= 1
        assert loads[b] + loads[c] == F(17, 8)
    interval = cert_two_cuts(q, rows, (0, 2), profiles)
    assert interval == ((F(3, 8), F(5, 8)) if second else None)
    if second:
        p = [(x+y)/2 for x, y in zip(profiles[0][0], profiles[1][0])]
        p[0], p[2] = F(7, 16*q), F(11, 16*q)
        loads = cert_loads(q, rows, p)
        assert sum(p) == 1 and max(loads) < 1
        assert all(loads[j] == F(15, 16) for j in labels)
    seed = cert_loads(q, rows, [1] * n)
    assert all(seed[t] - n > q - 1 for t in labels)
    for tail, root, residual in [(b-1, b, (q-1, -1)), (b, c, (0, q-1))]:
        point = [int(j == tail) for j in range(n)]
        loads = cert_loads(q, rows, point)
        assert max(x for j, x in enumerate(loads) if j != root) <= 1
        assert (loads[b] - 1, loads[c] - 1) == residual
        assert loads[b] + loads[c] >= 2 and loads[root] > 1


def check_certs():
    total = 0
    for q in range(2, 11):
        g = q + 1
        cycle = [{(i + 1) % g} for i in range(g)]
        assert cert_loads(q, cycle, [F(1, g)] * g) == [1] * g
        delta, H = adj93([0] + [1 << ((i+1) % g) for i in range(1,g)], q)
        b = list(map(sum, zip(*H)))
        h = F(delta+q*H[1][0], b[0])
        z = [(h*b[k] - q*H[1][k])/delta for k in range(g)]
        assert h == sum(z) == g and set(z) == {1}
        profiles = []
        for sign in (-1, 1):
            y = [F(0)] * 2 + [F(1, g)] * (g-2)
            y[2] += F(sign, 2*g)
            profiles.append((y, 1 - sum(y)))
        assert cert_two_cuts(q, cycle, (0, 1), profiles) == (F(1, 2), F(1, 2))
        for m in (8*q + 20, 8*q + 23):
            for second in (False, True):
                rows, labels = cert_graph(q, m, second)
                cert_star(q, rows, labels, second)
                cert_profiles(q, rows, labels, second)
                total += 1
    print("Certificates: verified", total, "family members and 9 positive cycle pairs")


if __name__ == "__main__":
    check_growth93()
    check_exchanges93()
    check_blanks()
    check_zero()
    check_prime()
    check_certs()
    print("All exact checks passed.")
