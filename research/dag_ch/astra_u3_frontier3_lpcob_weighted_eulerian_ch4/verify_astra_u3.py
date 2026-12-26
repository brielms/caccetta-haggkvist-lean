"""Exact checks for the paper. No files, external packages, or floating point."""
from collections import defaultdict
from fractions import Fraction as Q
from math import comb, lcm


def bits(mask):
    while mask:
        low = mask & -mask
        yield low.bit_length() - 1
        mask ^= low


class Tournament:
    def __init__(self, rows):
        self.o = rows
        self.n = n = len(rows)
        self.m = n * (n - 1) // 2
        self.i = [((1 << n) - 1) ^ row ^ (1 << u) for u, row in enumerate(rows)]
        assert all(0 <= row < 1 << n and not row >> u & 1 for u, row in enumerate(rows))
        assert all(self.i[v] >> u & 1 for u, v in self.edges())
        assert sum(row.bit_count() for row in rows) == self.m

    def edges(self):
        for u, row in enumerate(self.o):
            for v in bits(row):
                yield u, v

    def arc(self, u, v):
        assert u != v
        return (u, v) if self.o[u] >> v & 1 else (v, u)

    def ret(self, u, v):
        return self.o[v] & self.i[u]

    def tau(self, u, v):
        return (self.o[u] & self.i[v]).bit_count()

    def triangles(self):
        for u, v in self.edges():
            if u < v:
                for z in bits(self.ret(u, v)):
                    if u < z:
                        yield (u, v), (v, z), (z, u)

    def regular(self):
        return all(2 * row.bit_count() == self.n - 1 for row in self.o)


def make(n, forward):
    return Tournament([sum(1 << j for j in range(n) if i != j and forward(i, j))
                       for i in range(n)])


def rotation(n):
    assert n % 2
    return make(n, lambda i, j: (j - i) % n <= n // 2)


def transitive(n):
    return make(n, lambda i, j: i < j)


def blocks(sizes):
    start, ans = 0, []
    for size in sizes:
        ans.append(range(start, start + size))
        start += size
    return ans


def join(base, inners):
    assert base.n == len(inners)
    groups = blocks([t.n for t in inners])
    masks = [sum(1 << v for v in group) for group in groups]
    rows = []
    for a, inner in enumerate(inners):
        cross = sum(masks[b] for b in bits(base.o[a]))
        rows.extend(cross | (row << groups[a].start) for row in inner.o)
    return Tournament(rows)


def dual(t, w, theta, check_degree=False):
    """Compute the literal triangle LP by adding each w to all three arcs.
    Also compute the independent tau and leakage expression when requested.
    """
    assert len(theta) == t.n
    den = lcm(*(x.denominator for x in (*theta, *w.values())))
    pot = [int(x * den) for x in theta]
    cover = defaultdict(int)
    cost = raw = refund = 0
    out = [dict() for _ in t.o]
    inc = [dict() for _ in t.o]
    for (u, v), weight in w.items():
        assert weight >= 0 and t.arc(u, v) == (u, v)
        val = int(weight * den)
        assert Q(val, den) == weight
        out[u][v] = inc[v][u] = val
        palette = t.ret(u, v)
        charge = val * palette.bit_count()
        cost += charge
        cover[u, v] += charge
        for z in bits(palette):
            cover[v, z] += val
            cover[z, u] += val
        raw += (t.n - 2 - t.tau(u, v)) * val
    assert sum(cover.values()) == 3 * cost
    slack = sum(max(0, 2 * den + pot[u] - pot[v] - cover.get((u, v), 0))
                for u, v in t.edges())
    if check_degree:
        for v in range(t.n):
            assert sum(out[v].values()) == den - pot[v]
            assert sum(inc[v].values()) == den + pot[v]
        for u, v in w:
            leak = sum(val for z, val in out[v].items() if t.o[u] >> z & 1)
            leak += sum(val for z, val in inc[u].items() if t.i[v] >> z & 1)
            diag = t.ret(u, v).bit_count() * out[u][v]
            assert leak - diag == 2 * den + pot[u] - pot[v] - cover[u, v]
            refund += min(diag, leak)
        assert raw - refund == cost + slack
    return Q(cost + slack, den)


def balanced_potential(t, w):
    theta = [Q(1)] * t.n
    for (u, _), val in w.items():
        theta[u] -= val
    return theta


def round_plain(t):
    n = t.n
    w = defaultdict(int)
    if n > 1:
        for i in range(n):
            a, b = t.arc(i, (i + n // 2) % n)
            assert t.tau(a, b) >= (b - a) % n - 1
            w[a, b] += 1
    if n < 2:
        return {}, [0] * n
    return w, balanced_potential(t, w)


def round_join(base, inners):
    sizes = [t.n for t in inners]
    n = sum(sizes)
    groups = blocks(sizes)
    big = max(range(base.n), key=sizes.__getitem__)
    reduced = list(sizes)
    reduced[big] = min(sizes[big], n - sizes[big])
    assert min(reduced) > 0
    h = sum(reduced)
    order = [a for a, size in enumerate(reduced) for _ in range(2 * size)]
    pairs = defaultdict(int)
    for i in range(h):
        a, b = base.arc(order[i], order[i + h])
        pairs[a, b] += 1
    row = [0] * base.n
    col = [0] * base.n
    w = {}
    for (a, b), count in pairs.items():
        row[a] += count
        col[b] += count
        for u in groups[a]:
            for v in groups[b]:
                w[u, v] = Q(count, sizes[a] * sizes[b])
    theta = []
    target = Q(n * (n - 1), 2)
    for a, inner in enumerate(inners):
        assert row[a] + col[a] == 2 * reduced[a]
        theta.extend([Q(col[a] - row[a], 2 * reduced[a])] * sizes[a])
        target -= Q((row[a] - col[a]) ** 2, 8)
        win, pin = round_plain(inner)
        assert not any(pin) and dual(inner, win, pin) <= inner.m
        for (u, v), value in win.items():
            w[groups[a][u], groups[a][v]] = value
    t = join(base, inners)
    cost = dual(t, w, theta)
    assert cost <= target
    return t.n, cost, target


def check_round():
    base = rotation(7)
    for sizes in ((3, 7, 1, 5, 3, 1, 9), (3, 7, 1, 5, 3, 1, 31)):
        n, value, bound = round_join(base, [rotation(k) for k in sizes])
        print(f"Round quotient with cyclic blocks n={n}, dual {value} <= {bound}")
    for sizes in ((1, 3, 2, 6, 9), (1, 3, 2, 6, 10)):
        t = join(rotation(5), [transitive(k) for k in sizes])
        w, pot = round_plain(t)
        cost = dual(t, w, pot, True)
        assert cost <= t.m - (0 if t.n % 2 else t.n // 2)
        print(f"Round order n={t.n}, dual {cost} <= {t.m}")


def band(k, r, reverse):
    """Indices i are positions in the step-r cycle, not in the circle."""
    n, d = 2 * r + 1, r - 3 * k - 3
    assert k >= 1 and d * d >= 64 * (k + 1) ** 3 and d > 0
    eps, lam = Q(4, d), Q(k, d)
    f = {(i, s) for i in range(n) for s in range(k + 1) if reverse(i, s)}
    v = lambda i: i * r % n
    edge = lambda i, s: (v(i), v(i + 2 * s + 1))
    rows = rotation(n).o.copy()
    for i, s in f:
        u, z = edge(i, s)
        assert (z - u) % n == r - s
        rows[u] ^= 1 << z
        rows[z] ^= 1 << u
    t = Tournament(rows)
    x = [Q(1)] * n
    other = defaultdict(Q)
    need = defaultdict(int)

    def alternating(i, s, amount):
        other[i, s] += amount
        for j in range(2 * s + 1):
            x[(i + j) % n] -= (-1) ** j * amount

    for i, s in sorted(f):
        if s == 0:
            continue
        alternating(i, s, lam * eps)
        pair = (1 - lam) * eps
        other[i, s] += pair
        if s == 1:
            x[(i + 1) % n] += pair
        else:
            other[(i + 1) % n, s - 1] += pair
        x[i] -= pair
        x[(i + 2 * s) % n] -= pair
        for j in range(1, s):
            for a in (i, (i + 2 * (s - j)) % n):
                if (a, j) not in f:
                    need[a, j] += 1
    for (i, s), count in sorted(need.items()):
        alternating(i, s, eps * count / d)
    assert min(x) >= Q(5, 16)
    w = {t.arc(*edge(i, 0)): x[i] for i in range(n)}
    for (i, s), value in other.items():
        w[t.arc(*edge(i, s))] = value
    for i in range(n):
        for s in range(k + 1):
            a, b = t.arc(*edge(i, s))
            c = t.ret(a, b).bit_count()
            assert c >= d
            if s == 0 or (i, s) in f:
                assert c * w[a, b] >= 4
            else:
                assert c * w.get((a, b), 0) >= eps * need.get((i, s), 0)
    gain = t.m - dual(t, w, balanced_potential(t, w), True)
    top = sum(s == 0 for _, s in f)
    claim = Q(5, 16) * top + 2 * eps * (len(f) - top)
    assert gain >= claim > 0
    print(f"Band n={n}, k={k}, flips={len(f)}, margin {gain} >= {claim}")

def audit_primal(t, a, clique):
    assert all(e == t.arc(*e) and 0 <= val <= 1 for e, val in a.items())
    div, load = [0] * t.n, defaultdict(int)
    for (u, v), val in a.items():
        div[u] += val
        div[v] -= val
    assert not any(div)
    for tri in t.triangles():
        val = sum(a.get(e, 0) for e in tri)
        if clique:
            assert val <= 1
        for e in tri:
            load[e] += val
    assert all(load[e] <= t.ret(*e).bit_count() for e in t.edges())
    return 2 * sum(a.values()) - t.m


def tight(n):
    assert n % 4 == 1
    t = rotation(n)
    return t, {e: 1 for e in t.edges() if (e[1] - e[0]) % n <= n // 4}


def product(t, a, s, b):
    j = join(t, [s] * t.n)
    c = {}
    for u, v in j.edges():
        p, i = divmod(u, s.n)
        q, k = divmod(v, s.n)
        val = b.get((i, k), 0) if p == q else a.get((p, q), 0)
        if val:
            c[u, v] = val
    return j, c


def neighborhood(t, selected):
    nset = set()
    for u, v in selected:
        for z in bits(t.ret(u, v)):
            nset.add((v, z))
            nset.add((z, u))
    assert nset.isdisjoint(selected)
    return nset


def check_lifts():
    t = rotation(7)
    a = {e: Q(1, 3) for e in t.edges()}
    gap = audit_primal(t, a, True)
    inner, mark = tight(5)
    assert audit_primal(inner, mark, True) == 0
    j, c = product(t, a, inner, mark)
    assert audit_primal(j, c, False) == 25 * gap
    j, c = product(inner, mark, t, a)
    assert audit_primal(j, c, True) == 5 * gap
    r = j.n // 2
    assert all(j.arc(u, (u + step) % j.n)[0] == u
               for u in range(j.n) for step in range(t.n, r - t.n + 1))
    marked = {(0, 1), (0, 2)}
    j, c = product(t, dict.fromkeys(marked, 1), inner, mark)
    assert len(c) - len(neighborhood(j, set(c))) == 25 * (
        len(marked) - len(neighborhood(t, marked)))
    # An averaged-feasible circulation with a genuine pointwise failure.
    # Rotation by seven has types (1,3,3), (2,2,3). Instead use nine
    # vertices, where step 3 has two distinct triangle types.
    u = rotation(9)
    vec = (Q(0), Q(1, 4), Q(2, 5), Q(0))
    x = {(i, j): vec[(j - i) % 9 - 1] for i, j in u.edges()}
    assert max(sum(x[e] for e in tri) for tri in u.triangles()) > 1
    gap = audit_primal(u, x, False)
    j, c = product(u, x, inner, mark)
    assert audit_primal(j, c, False) == 25 * gap
    j, c = product(inner, mark, u, x)
    assert audit_primal(j, c, False) == 5 * gap
    print(f"Both product directions, including strict clique separation, gap {gap}")


def local_match(t):
    assert t.regular()
    corners = {}
    for v in range(t.n):
        owner = {}

        def augment(x, seen):
            for y in bits(t.ret(x, v)):
                if y in seen:
                    continue
                seen.add(y)
                if y not in owner or augment(owner[y], seen):
                    owner[y] = x
                    return True
            return False

        for x in bits(t.i[v]):
            assert augment(x, set())
        for y, x in owner.items():
            corners[x, v] = (v, y)
    assert set(corners) == set(corners.values()) == set(t.edges())
    loads, shadow = defaultdict(int), defaultdict(int)
    for e, f in corners.items():
        x, v = e
        y = f[1]
        assert t.arc(y, x) == (y, x)
        loads[e] += Q(1, 2)
        loads[f] += Q(1, 2)
        shadow[y, x] += 1
    assert all(loads[e] == 1 and 1 + shadow[e] >= 1 for e in t.edges())
    return len(corners)


def paley43():
    squares = {j * j % 43 for j in range(1, 43)}
    return make(43, lambda u, v: (v - u) % 43 in squares)


def perturb():
    t = paley43()
    # One pivot repeatedly exchanges a won and a lost arc in a triangle.
    used = set()
    for _ in range(4):
        tri = next(tri for tri in t.triangles()
                   if tri[0][0] == 0 and all(u not in used for u in tri[1]))
        rows = t.o.copy()
        for u, v in tri:
            used.add(u)
            rows[u] ^= 1 << v
            rows[v] ^= 1 << u
        t = Tournament(rows)
    return t


def palette(t, selected):
    assert t.regular()
    nset = neighborhood(t, selected)
    masks = {e: t.ret(*e) for e in selected}
    c = {e: mask.bit_count() for e, mask in masks.items()}
    load = defaultdict(Q)
    rhs = Q(len(selected))
    full = unused = 0
    for (u, v), mask in masks.items():
        e = u, v
        for z in bits(mask):
            load[0, z, u] += Q(1, c[e])
            load[1, v, z] += Q(1, c[e])
        assert c[e] == 1 + t.tau(u, v)
        for z in bits(t.o[u] & t.i[v]):
            legs = [f for f in ((u, z), (z, v)) if f in selected]
            full += len(legs) == 2
            unused += len(legs) == 0
            rhs += Q(len(legs) - 1, c[e])
            for f in legs:
                rhs -= Q((masks[f] & ~mask).bit_count(), c[e] * c[f])
    assert len(load) <= 2 * len(nset)
    assert sum(load.values()) == 2 * len(selected)
    assert sum(x * x for x in load.values()) == 2 * rhs
    assert len(nset) * rhs >= len(selected) ** 2
    print(f"Palette identity |I|={len(selected)}, |N|={len(nset)}, "
          f"full={full}, unused={unused}, half energy={rhs}")


def polynomial_check():
    # Truncated-free polynomials in a−3 and r−2a+1.
    # A monomial maps to its coefficient. Multiplication uses convolution.
    def prod(*parts):
        p = {(0, 0): 1}
        for other in parts:
            q = defaultdict(int)
            for (i, j), u in p.items():
                for (k, h), v in other.items():
                    q[i + k, j + h] += u * v
            p = q
        return p

    a = {(1, 0): 1, (0, 0): 3}
    am = {(1, 0): 1, (0, 0): 2}
    t = {(1, 0): 1}
    rm = {(1, 0): 2, (0, 1): 1, (0, 0): 4}
    lhs = prod({(1, 0): 10, (0, 1): 5, (0, 0): 26}, am, rm)
    for sign, poly in ((-4, prod(a, a, rm)), (-8, prod(a, t, rm)), (4, prod(a, t, t))):
        for idx, val in poly.items():
            lhs[idx] += sign * val
    assert {k: v for k, v in lhs.items() if v} == {
        (1, 2): 5, (0, 2): 10, (2, 1): 8, (1, 1): 38,
        (0, 1): 56, (1, 0): 24, (0, 0): 64}


def check_matching():
    polynomial_check()
    t = perturb()
    low = min(t.ret(*e).bit_count() for e in t.edges())
    r = t.n // 2
    assert 16 * low >= 5 * r
    print(f"Regular threshold n={t.n}, c_min={low}, matched corners={local_match(t)}")
    t, a = tight(21)
    palette(t, set(a))
    t = rotation(17)
    palette(t, {(x, y) for x in (0, 1, 2) for y in (4, 5, 6)})

def is_prime(t):
    all_vertices = (1 << t.n) - 1
    for x, y in t.edges():
        group = (1 << x) | (1 << y)
        diff = t.o[x] ^ t.o[y]
        while diff & ~group:
            if (diff | group) == all_vertices:
                group = all_vertices
                break
            pending = diff & ~group
            z = (pending & -pending).bit_length() - 1
            group |= 1 << z
            diff |= t.o[x] ^ t.o[z]
        if group != all_vertices:
            return False
    return True


def check_extension():
    # An explicit code realizing the distance conditions in the report.
    old, a = tight(57)
    b, q = 58, 31
    z = rotation(q)
    full = (1 << q) - 1
    code = [sum(1 << (j - 1) for j in range(1, q + 1)
                if (i & j).bit_count() % 2 == 0) for i in range(1, q + 1)
            if i not in (16, 24)]
    assert len(code) == b // 2
    assert all(w.bit_count() == q // 2 for w in code)
    assert all(4 * (w ^ row).bit_count() >= q for w in code for row in z.i + z.o)
    words = code + [w ^ full for w in code]
    assert all(4 * (w ^ other).bit_count() >= q for i, w in enumerate(words)
               for other in words[:i])
    assert all(8 * sum(((w >> u) ^ (w >> v)) & 1 for w in code) >= b
               for u, v in z.edges())
    rows = old.o + [0]
    for i in range(57):
        if i < 28:
            rows[57] |= 1 << i
        else:
            rows[i] |= 1 << 57
    high = [j for j, row in enumerate(rows) if row.bit_count() == b // 2]
    low = [j for j in range(b) if j not in high]
    assert len(high) == len(low) == b // 2
    rows += [row << b for row in z.o]
    for j, w in zip(high + low, words, strict=True):
        rows[j] |= w << b
        for i in bits(full ^ w):
            rows[b + i] |= 1 << j
    t = Tournament(rows)
    assert t.regular() and is_prime(t)
    smallest = min((t.o[i] & t.i[j]).bit_count() for i in range(t.n)
                   for j in range(t.n) if i != j)
    assert smallest >= Q(q, 8) - 1
    assert audit_primal(t, a, True) == old.m - t.m
    print(f"Balanced extension n={t.n}, prime and regular, minimum two-path count {smallest}")
    # Use a single auxiliary rotation for five copies, as in Section 6.3.
    s = Tournament([row & ((1 << b) - 1) for row in t.o[:b]])
    outer, marking = tight(5)
    joint, carried = product(outer, marking, s, a)
    rows = joint.o.copy() + [row << joint.n for row in z.o]
    for u in range(joint.n):
        mask = t.o[u % b] >> b
        rows[u] |= mask << joint.n
        for j in bits(full ^ mask):
            rows[joint.n + j] |= 1 << u
    repeated = Tournament(rows)
    assert repeated.regular() and is_prime(repeated)
    assert min(repeated.ret(*e).bit_count() for e in repeated.edges()) >= smallest
    assert audit_primal(repeated, carried, True) == (
        5 * (old.m - s.m) - joint.n * q - z.m)
    print(f"Repeated balanced extension n={repeated.n}, prime and regular")


def check_local_obstruction():
    # Fixed integer draws for one instance of the sharpness construction.
    # The probabilistic proof in the report is independent of this instance.
    from random import Random
    rng = Random(5187)
    a = 257
    d, w = (a - 3) // 2, 2 * a - 2
    n = 4 * a - 1
    pivot = n - 1
    rows = [0] * n

    def add(u, v):
        rows[u] |= 1 << v

    def circulate(start, size):
        for j in range(1, (size + 1) // 2):
            step = j if rng.getrandbits(1) else -j
            for i in range(size):
                add(start + i, start + (i + step) % size)

    circulate(0, a)
    circulate(a, a)
    circulate(2 * a, w + 1)
    for i in range(a):
        add(i, pivot)
        add(pivot, a + i)
        for z in range(a, 2 * a):
            add(i, z)
        picked = set()
        while len(picked) < d:
            j = rng.getrandbits(9)
            if j < w:
                picked.add(j)
        for j in range(w):
            y = 2 * a + j
            win, lose = (i, i + a) if j in picked else (i + a, i)
            add(win, y)
            add(y, lose)
    t = Tournament(rows)
    assert t.regular()
    union = 0
    for i in range(a):
        union |= t.ret(i, pivot)
    assert union.bit_count() <= a - 1
    csum = sum(t.ret(u, v).bit_count() for u in range(a)
               for v in bits(t.o[u] & ((1 << a) - 1)))
    avg = Q(csum, comb(a, 2))
    r = 2 * a - 1
    bound = Q(a, a - 1) * (Q(a, 4) + Q(a - 3, 2) - Q((a - 3)**2, 4 * (r - 1)))
    assert avg <= bound < Q(5 * r + 1, 16)
    low = min(t.ret(*e).bit_count() for e in t.edges())
    assert 0 < 16 * low < 5 * r
    # Verify the completed squares at the pivot in both directions.
    for side, rev in ((range(a), False), (range(a, 2 * a), True)):
        columns = t.o if rev else t.i
        mask = sum(1 << i for i in side)
        profile = [Q((row & mask).bit_count(), a) for row in columns]
        variance = sum(p * (1 - p) for p in profile)
        errors = sum((profile[j] - Q(1, 2))**2 for j in side)
        errors += sum((profile[j] - Q(1, 4))**2 for j in range(2 * a, pivot))
        assert variance + errors == Q(5 * r - 5, 16) - Q(1, 4)
        assert variance >= Q(a - 1, a) * low
    print(f"Local Hall obstruction n={n}, rows={a}, neighbors={union.bit_count()}, "
          f"c_min={low}, mean within X={avg}")


def check_stability_constants():
    # Use the largest possible 1/r after Theorem 4. All terms below
    # are normalized by r, including the bounds on exceptional sets.
    eps, g = Q(1, 10**6), Q(1, 2000)
    inv, size = 16 * eps, Q(201, 100)
    lo, hi = Q(49, 100), Q(51, 100)
    mu = Q(5, 16) - eps
    assert 1 / inv == 62500 and 2 + inv <= size
    assert mu - g > Q(3, 10) and mu / Q(3, 10) <= Q(25, 24)
    assert Q(16, 5) * (eps + inv) <= g / 9
    assert 2 * (eps + inv) + 5 * g / 8 <= g
    diff = 4 * (eps + inv + 5 * g / 16)
    assert (1 - g - diff) / 2 >= lo and (1 + g / 9 + diff) / 2 <= hi
    assert 20 * (hi * g + mu * inv) <= 12 * g
    assert inv + 8 * (12 * g + g) <= 105 * g
    assert lo - 105 * g >= Q(1, 20) and 8 * lo - Q(28, 20) > size
    assert 1 - 105 * g / lo > Q(7, 8) and Q(3, 8)**2 >= Q(1, 8)
    assert inv + 8 * g <= 9 * g
    assert mu - size / 9 - 63 * g > Q(1, 25) > inv + 2 * g
    print("Stability constants verified down to c_min/r =", mu)


def main():
    check_round()
    band(5, 254, lambda i, s: (53 * i + 19 * s * s + 3 * i * s) % 41 < 22)
    band(3, 76, lambda i, s: True)
    check_lifts()
    check_matching()
    check_local_obstruction()
    check_stability_constants()
    check_extension()
    print("All exact checks passed.")


if __name__ == "__main__":
    main()
