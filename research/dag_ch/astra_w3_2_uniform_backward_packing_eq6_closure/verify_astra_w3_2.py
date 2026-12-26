"""Integer and rational checks for the accompanying report. No data files."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations_with_replacement, product


def bits(a):
    while a:
        b = a & -a
        yield b.bit_length() - 1
        a -= b


def mask(vertices):
    ans = 0
    for v in vertices:
        ans |= 1 << v
    return ans


def union(g, a):
    ans = 0
    while a:
        b = a & -a
        ans |= g[b.bit_length() - 1]
        a -= b
    return ans


def transpose(g):
    r = [0] * len(g)
    for i, a in enumerate(g):
        for j in bits(a):
            r[j] |= 1 << i
    return r


def reach(g, depth):
    a = list(g)
    for _ in range(1, depth):
        a = [row | union(g, row) for row in a]
    return a


def free(g, q):
    return all(not (row >> i & 1) for i, row in enumerate(reach(g, q)))


def strong(g):
    for rows in (g, transpose(g)):
        layer = seen = 1
        while layer:
            layer = union(rows, layer) & ~seen
            seen |= layer
        if seen.bit_count() != len(g):
            return False
    return True


def minima(rows, degrees):
    return [min(degrees[j] for j in bits(row | (1 << i)))
            for i, row in enumerate(rows)]


def classify(q, d):
    """Enumerate necessary bad-root patterns with a marked cycle and full head."""
    recorded = Counter()
    for m in range(q + 1, d):
        h = d - m
        full = (1 << m) - 1

        def rot(a, j):
            return ((a << j) & full) | (a >> (m - j))

        def path(a, length):
            ans = a
            for j in range(1, length + 1):
                ans |= rot(a, j)
            return ans

        types = [(a, b, path(b, q - 3))
                 for a in range(full + 1) for b in range(full + 1)
                 if not a & path(b, q - 2)]
        least = {t for t in types if all((rot(t[0], j), rot(t[1], j)) >= t[:2]
                                         for j in range(1, m))}
        for other in combinations_with_replacement(types, h - 1):
            if other and other[0] not in least:
                continue
            ts = other + ((0, full, full),)
            missing = m * (m - 3) // 2 + sum(m - (a | b).bit_count() for a, b, _ in ts)
            base = [1 << ((i + 1) % m) for i in range(m)] + [t[1] for t in ts]
            for j, (a, _, _) in enumerate(ts, m):
                for c in bits(a):
                    base[c] |= 1 << j
            upper = [r.bit_count() for r in base]
            opts = []
            for i in range(h):
                for j in range(i):
                    arcs = [None]
                    for u, v in ((i, j), (j, i)):
                        if not ts[u][0] & ts[v][2]:
                            arcs.append((m + u, m + v))
                            upper[m + u] += 1
                    opts.append(arcs)
            cap = sum(minima(reach(base, q - 2), upper))
            if 2 * missing >= (q - 2) * cap:
                continue
            for word in product(*opts):
                cost = 2 * (missing + word.count(None))
                if cost >= (q - 2) * cap:
                    continue
                g = base.copy()
                for arc in word:
                    if arc is not None:
                        g[arc[0]] |= 1 << arc[1]
                p = minima(reach(g, q - 2), [r.bit_count() for r in g])
                if (q - 2) * sum(p) <= cost or not free(g, q):
                    continue
                assert m == q + 1 and p == [1] * d
                assert all(b for _, b, _ in ts)
                mixed = [j for j, (a, _, _) in enumerate(ts) if a]
                assert len(mixed) <= 1
                if mixed:
                    j = mixed[0]
                    a, b, _ = ts[j]
                    assert max(a.bit_count(), b.bit_count()) <= 2
                    assert (a | b).bit_count() <= 3 and g[m + j] == b
                    assert all(o.bit_count() >= q for i, o, _ in ts if not i)
                recorded[bool(mixed)] += 1
    return sum(recorded.values()), recorded[True]


def finite_proof():
    for q, expected in ((3, [(1, 0), (2, 0), (40, 16)]),
                        (4, [(1, 0), (5, 0), (104, 20), (2984, 480)])):
        for h, want in enumerate(expected, 1):
            got = classify(q, q + 1 + h)
            print("local", q, h, got)
            assert got == want


def audit(g, q, euler=False):
    """Direct twin and center scores, and a separate allocation."""
    n = len(g)
    d = g[0].bit_count()
    inc = transpose(g)
    assert d and all(a.bit_count() == d for a in g)
    assert free(g, q) and strong(g)
    var = sum((a.bit_count() - d) ** 2 for a in inc)
    assert not euler or not var
    H = reach(g, 2)
    rev = transpose(H)
    B = []
    s = twins = overlap = residual = 0
    for x, row in enumerate(g):
        N = H[x] & ~row
        nonrec = N & ~rev[x]
        s += (q - 2) * (N.bit_count() - d) + (nonrec.bit_count() if q == 3 else 0)
        incomparable = ~(H[x] | rev[x] | (1 << x))
        twins += ((union(inc, row) | union(g, inc[x])) & incomparable).bit_count()
        miss = d * (d - 1) // 2
        a = 0
        for w in bits(row):
            overlap += (inc[w] & incomparable).bit_count()
            t = (row & g[w]).bit_count()
            miss -= t
            a += t - (N & ~(g[w] | inc[w])).bit_count()
            if q == 3:
                residual += (nonrec & ~inc[w]).bit_count()
        B.append(2 * miss // (q - 2) - a)
    score, delta = d * s + overlap, s + twins
    assert score == var + (q - 2) * sum(B) + residual
    assert 0 <= score <= d * delta <= d * n * (n - q * d - 1)
    return (n, d, var, sum(B), residual, score, delta), B


def piece(g, size, degree=0):
    block = list(range(len(g), len(g) + size))
    g.extend({block[(i + j) % size] for j in range(1, degree + 1)}
             for i in range(size))
    return block


def link(g, left, right):
    for i in left:
        g[i].update(right)


def cyclic(q, r, s, k, copies=2, balanced=True):
    """Ordered powers, several stages of heads, then a regular completion."""
    c, h = q * r + 1, q * s + 1
    d = c + k * h
    L = d - s
    g, pooled, slots = [], [], []
    for _ in range(copies):
        start = len(g)
        root = piece(g, 1)
        heads = piece(g, k * h)
        C = piece(g, c, r)
        groups = [piece(g, h, s) for _ in range(k)]
        Z = piece(g, L)
        pooled.extend(Z)
        link(g, root, heads + C)
        for j, group in enumerate(groups):
            for i in range(1, h + 1):
                pos = j * h + i
                off = i * (i - 1) // 2 if balanced else 0
                chunk = [group[(off + t) % h] for t in range(i)]
                link(g, [heads[pos - 1]], heads[pos:] + C + sum(groups[:j], []) + chunk)
            link(g, group, sum(groups[j + 1:], []) + Z[:L - (k - j - 1) * h])
        link(g, C, sum(groups, []) + Z[:c - r])
        for i in range(start, len(g)):
            vacancies = d - sum(i in row for row in g[start:])
            slots.extend([i] * max(0, vacancies))
            assert not balanced or vacancies >= 0
    # In the irregular version, drop enough unfilled slots, preserving one per root.
    t = len(pooled)
    excess = len(slots) - t * d
    slots = [v for i, v in enumerate(slots) if i >= excess or i == 0]
    if excess:
        slots.pop(1)
    assert len(slots) == t * d
    for _ in range(q):
        layer = piece(g, t)
        for i, x in enumerate(pooled):
            g[x].update(layer[(i + j) % t] for j in range(d))
        pooled = layer
    for i, v in enumerate(slots):
        g[pooled[i % t]].add(v)
    return [mask(a) for a in g]


def circular(q, r, s, h):
    c, b = q * r + 1, q * s + 1
    d = h + c
    assert h >= b
    g = []
    for size, deg in [(1, 0)] * (h + 1) + [(c, r), (b, s)] + [(1, 0)] * (q*d + 1):
        part = piece(g, size, deg)
        link(g, part, range(len(g), len(g) + d - deg))
    return [mask(y % len(g) for y in row) for row in g]


def cyclic_tests():
    for q in (3, 4):
        for r, s, k in [(1, 2, 1), (1, 2, 3), (2, 4, 2), (1, 2, 6)]:
            c, h = q * r + 1, q * s + 1
            d = c + k*h
            for balanced in (True, False):
                g = cyclic(q, r, s, k, balanced=balanced)
                stats, B = audit(g, q, balanced)
                assert B[0] == -k*h*r
                assert all(B[j*h] == c*r + j*h*s - d*s for j in range(1, k+1))
                if balanced:
                    for j in range(1, k//2 + 1):
                        for t in range(s//4 + 1):
                            assert 16 * B[j*h-t] <= -k*h*s
                print("chain", q, r, s, k, balanced, stats, min(B), sum(b < 0 for b in B))
        for r, s in [(1, 1), (1, 2), (2, 3), (3, 1)]:
            for h in (q*s+1, 2*q*s+1):
                g = circular(q, r, s, h)
                stats, B = audit(g, q)
                assert B[0] == -h*r
                if r == 1 and s == 1 and h == 2*q+1:
                    print("circular", q, stats, B[0], B[q+1])


def local_bound(D, q):
    d = len(D)
    t = [row.bit_count() for row in D]
    p = minima(reach(D, q-2), t)
    return (d*(d-1) - 2*sum(t)) // (q-2) - sum(p), t, p


def attain(D, q):
    """Attain the minimum in an Eulerian completion, with vertex d the root."""
    d = len(D)
    bound, t, p = local_bound(D, q)
    r = min(t)
    gadget = [set(bits(a)) for a in D] + [set(range(d))]
    for i in range(1, d-r+1):
        gadget.append({v for v in range(d) if i > d-p[v]})
        for v in range(d):
            if i <= d-t[v]:
                gadget[v].add(d+i)
    g = complete(gadget, d, q)
    stats, B = audit(g, q, True)
    assert B[d] == bound
    inc = transpose(g)
    for v in range(d):
        assert t[v] - (union(g, g[d]) & ~g[d] & ~(inc[v] | g[v])).bit_count() == p[v]
    return stats


def complete(gadget, d, q):
    """Fill distinct outgoing slots and incoming slots by a chain of layers."""
    outgoing = [v for v, a in enumerate(gadget) for _ in range(d-len(a))]
    incoming = [v for v in range(len(gadget)) for _ in range(d-sum(v in a for a in gadget))]
    b = len(outgoing)
    assert len(incoming) == b and d <= b <= d*d
    size = len(gadget)
    g = [{i*size+j for j in row} for i in range(d) for row in gadget]
    layers = [piece(g, b) for _ in range(q)]
    for j in range(b):
        for i in range(d):
            g[i*size+outgoing[j]].add(layers[0][j])
            g[layers[-1][j]].add(i*size+incoming[j])
    for k in range(q-1):
        offsets = list(range(0, b, d)) if k == 1 else []
        offsets += [i for i in range(d) if i not in offsets][:d-len(offsets)]
        for j, v in enumerate(layers[k]):
            g[v].update(layers[k+1][(j+i) % b] for i in offsets)
    return [mask(a) for a in g]


def half_tests():
    for q in (3, 4):
        for d in (2*q+2, 2*q+3, 4*q+2):
            K = d//2 + 1
            g = []
            root = piece(g, 1)
            heads = piece(g, K+1-(q+1))
            core = piece(g, q+1, 1)
            leaves = piece(g, d-K-1)
            for i, u in enumerate(heads):
                link(g, [u], heads[i+1:] + core)
            link(g, root, heads + core + leaves)
            rows = complete(g, d, q)
            assert max((rows[w] & row).bit_count() for row in rows for w in bits(row)) == K
            assert rows[0] & rows[1] == mask(heads[1:] + core)
            stats, B = audit(rows, q, True)
            assert min(B) >= 0
            print("half", q, d, K, stats[0], min(B))


def power_heads(q, r, h, mode):
    g = []
    heads = piece(g, h)
    for i in heads:
        link(g, [i], heads[i+1:])
    if mode == 'power':
        part = piece(g, q*r+1, r)
    else:
        groups = [piece(g, r) for _ in range(q+1)]
        for i, group in enumerate(groups):
            link(g, group, groups[(i+1) % (q+1)])
            if mode == 'TT':
                for j, v in enumerate(group):
                    link(g, [v], group[j+1:])
        part = sum(groups, [])
    link(g, heads, part)
    return [mask(row) for row in g]


def local_tests():
    for q in (3, 4):
        checked = 0
        for mode in ('power', 'TT', 'I'):
            for r in (1, 2, 3):
                for h in (1, 3, 7):
                    D = power_heads(q, r, h, mode)
                    value = -h*r + ((q+1)*r*(r-1)//(q-2) if mode == 'I' else 0)
                    assert local_bound(D, q)[0] == value
                    if r == 2 and h == 3:
                        attain(D, q)
                        checked += 1
        # A disconnected part and a sink force nonconstant p and return arcs.
        D = power_heads(q, 1, 2, 'power') + [0, 0]
        D[-2] = (1 << (len(D)-1)) | 1
        assert len(set(local_bound(D, q)[2])) > 1
        attain(D, q)
        print("Eulerian local completions", q, checked+1)


def mass_check(g, q, w, radius):
    """Independent weighted identity check, allowing nonconstant out-masses."""
    assert free(g, q) and len(w) == len(g)
    I = transpose(g)
    H = reach(g, radius)
    back = transpose(H)
    N2 = [union(g, row) & ~row for row in g]
    mass = lambda a: sum(w[i] for i in bits(a))
    d, k = list(map(mass, g)), list(map(mass, I))
    rho = max(d)
    direct = delta = rhs = 0
    base = min(q, 4)
    for x, row in enumerate(g):
        Q = H[x] & back[x]
        S = 2*mass(H[x]) - mass(Q) - q*d[x]
        far = H[x] & ~(row | N2[x])
        gap = ~(H[x] | back[x] | (1 << x))
        twins = (union(g, I[x]) | union(I, row)) & gap
        delta += w[x]*(S + mass(twins))
        direct += w[x]*(rho*S + sum(w[y]*mass(row & g[y]) for y in bits(twins)))
        diff = k[x] - d[x]
        val = diff**2 + (w[x]+base*d[x])*diff + (rho-d[x])*S - (q-base)*d[x]**2
        for u in bits(row):
            m = mass(row & ~(g[u] | I[u] | (1 << u)))
            a = mass(row & g[u]) - mass(N2[x] & ~(g[u] | I[u]))
            val += w[u]*(m - (base-2)*a)
            if q == 3:
                val += w[u]*mass(N2[x] & ~(Q | I[u]))
            if q > 4:
                val += w[u]*(2*mass(far & ~I[u]) - mass(Q & ~I[u]))
        rhs += w[x]*val
    W = sum(w)
    assert direct == rhs and direct <= rho*delta
    assert W**2 >= delta + sum(a*(a+q*b) for a, b in zip(w, d))
    return direct


def mass_tests():
    count = 0
    for q in range(3, 11):
        for r in (1, 2, 4):
            g = []
            piece(g, q*r+1, r)
            g = [mask(row) for row in g]
            for radius in sorted({max(2, q//2), (q+1)//2}):
                n = len(g)
                value = mass_check(g, q, [1]*n, radius)
                assert value == (-n*r*r if 2*radius < q else 0)
                for i in range(3):
                    w = [F(1+(i+2*j+j*j)%11, 2+j%4) for j in range(n)]
                    mass_check(g, q, w, radius)
                    count += 1
                broken = g + [g[0] | 1]
                mass_check(broken, q, [F(3, 5)]*n + [F(7, 3)], radius)
                count += 1
    assert mass_check([2, 4, 8, 16, 1, 2], 4, [1]*5+[3], 2) == 6
    print("weighted and higher-radius tests", count)


def fast(g, I, q):
    d = g[0].bit_count()
    s = 0
    for x, row in enumerate(g):
        H = row | union(g, row)
        back = I[x] | union(I, I[x])
        s += d*(2*H.bit_count() - q*d - (H & back).bit_count())
        gap = ~(H | back | (1 << x))
        s += sum((I[w] & gap).bit_count() for w in bits(row))
    return s


def compress(q):
    h = 2*q+1
    d = h+q+1
    g = circular(q, 1, 1, h)
    for n in range(q*d+1, len(g)+1):
        rows = g[:n]
        rows[-d:] = [mask((i+j) % n for j in range(1, d+1)) for i in range(n-d, n)]
        if n-d >= h+1+2*(q+1) and free(rows, q):
            return rows
    raise AssertionError


def walk(q, euler):
    """Keep the marked negative root while reducing the global integer objective."""
    g = cyclic(q, 1, 2, 1) if euler else compress(q)
    n, d = len(g), g[0].bit_count()
    I = transpose(g)
    stats, B = audit(g, q, euler)
    start = score = stats[-2]
    assert B[0] < 0 and score == fast(g, I, q)
    state = q + 100*int(euler)

    def draw(t):
        nonlocal state
        state = state*48271 % 2147483647
        return state % t

    def closes(x, y):
        a = 1 << y
        for _ in range(q-1):
            a |= union(g, a)
        return a >> x & 1

    valid = accepted = 0
    for _ in range(2400):
        x = d+1+draw(n-d-1)
        y = tuple(bits(g[x]))[draw(d)]
        z = draw(n)
        if z == x or g[x] >> z & 1:
            continue
        changes = [(x, y, z)]
        if euler:
            choices = I[z] & ~I[y] & ~((1 << (d+1))-1) & ~(1 << y)
            if not choices:
                continue
            u = tuple(bits(choices))[draw(choices.bit_count())]
            changes.append((u, z, y))
        for i, a, b in changes:
            g[i] ^= (1 << a) | (1 << b)
        if not any(closes(i, b) for i, a, b in changes) and strong(g):
            valid += 1
            new = transpose(g)
            trial = fast(g, new, q)
            assert trial >= 0
            if trial <= score:
                score, I = trial, new
                accepted += 1
                if valid == 160:
                    break
                continue
        for i, a, b in changes:
            g[i] ^= (1 << a) | (1 << b)
        if valid == 160:
            break
    stats, end = audit(g, q, euler)
    assert score == stats[-2] and end[0] <= B[0] and valid
    print("walk", q, euler, valid, accepted, start, stats, end[0])


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without Python optimization")
    cyclic_tests()
    for cutoff in (3, 4):
        for balanced_mode in (False, True):
            walk(cutoff, balanced_mode)
    finite_proof()
    local_tests()
    half_tests()
    mass_tests()
    print("All exact checks passed.")
