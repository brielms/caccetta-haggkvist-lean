"""Standalone exact checks for the accompanying report. Run with -u -B -W error."""
from collections import deque
from fractions import Fraction as F
from itertools import product
import sys

assert __debug__ and sys.flags.dont_write_bytecode


def solve(rows):
    """Gauss-Jordan, last column is the right hand side."""
    rows = [list(map(F, row)) for row in rows]
    for i in range(len(rows)):
        j = next(j for j in range(i, len(rows)) if rows[j][i])
        rows[i], rows[j] = rows[j], rows[i]
        rows[i] = [v / rows[i][i] for v in rows[i]]
        for j, row in enumerate(rows):
            if i != j and row[i]:
                rows[j] = [x - row[i]*y for x, y in zip(row, rows[i])]
    return [row[-1] for row in rows]


TAIL = {
    5: (55843, 226161,
        (1726777, 698706, 802000, 997425, 1012807, 4616, 430671, 519138, 577693, 685519),
        (1662387, 672329, 767647, 948481, 949888, 5367, 406566, 504570, 564514, 671073)),
    6: (41801, 241458,
        (1806249, 668300, 776343, 924374, 1081989, 929677, 2580, 357048, 464197,
         509120, 601045, 704984),
        (1738537, 639932, 739970, 877814, 1025663, 868383, 751, 343963, 449831,
         492949, 567292, 687318))
}


def stencil(q, a, b, i, sign=1):
    s = F(q-1)
    if sign == -1:
        a, b = b, a
    def val(x, j):
        return x[j] if 0 <= j < len(x) else 0
    v = (a[i]-b[i] + val(a, i+sign)-val(b, i+sign)
         + val(a, i-sign) + (s+1+1/s)*val(b, i-sign))
    for j, c in ((2, 1), (3, F(q-4, 2))):
        for z in (i-j, i+j):
            v -= c*(2*val(a, z)+(s+1/s)*val(b, z))/(s-1)
    return v


def paths():
    t, u = F(4, 5), 10**6
    for q, (alpha, beta, p, r) in TAIL.items():
        m = q
        assert len(p) == len(r) == 2*m and min(p+r) > 0 and u > alpha + beta > 0
        for n in range(1, 2*m+6):
            if n <= 3:
                a = [1]+[0]*(n-1)
            elif n == 4:
                a = [11 if q == 5 else 20, 1, 1, 1]
            else:
                basis = [[int(j == i) for j in range(n)] for i in range(n)]
                a = solve([[stencil(q, x, x[::-1], i) for x in basis]+[-1]
                           for i in range(n)])
                assert min(a) > 0
            assert min(a) >= 0 and sum(a) > 0
            assert all(stencil(q, a, a[::-1], i, sign) <= 0
                       for i in range(n) for sign in (1, -1))
        maxima = []
        for h, end in enumerate((p, r)):
            a, b = list(end[:m]), list(end[m:])
            for j in range(7):
                a.append(u-alpha*t**j-beta*h*t**(5-j))
                b.append(u-beta*t**j-alpha*h*t**(5-j))
            maxima.append(max(stencil(q, a, b, i, sign)
                              for i in range(m+3) for sign in (1, -1)))
            if h == 0:
                flat = [u]*7
                assert all(stencil(q, flat, flat, 3, sign) == 0 for sign in (1, -1))
                mode = [stencil(q, a, b, m+3, sign) for sign in (1, -1)]
        assert max(maxima+mode) < 0
        print("path", q, "boundary maxima", *maxima, "mode", *mode)


def bits(row):
    while row:
        low = row & -row
        yield low.bit_length()-1
        row -= low


def mask(vertices):
    v = 0
    for i in vertices:
        v |= 1 << i
    return v


def join(rows, indices):
    result = 0
    for i in bits(indices):
        result |= rows[i]
    return result


def transpose(rows):
    out = [0]*len(rows)
    for i, row in enumerate(rows):
        for j in bits(row):
            out[j] |= 1 << i
    return out


def reach(rows, depth):
    current = rows[:]
    for _ in range(1, depth):
        current = [row | join(rows, row) for row in current]
    return current


def check_free(rows, q):
    assert all(not (row >> i & 1) for i, row in enumerate(reach(rows, q)))


def prime(rows):
    # With anchor i, j points to every vertex distinguishing i from j.
    # All pair closures containing i are full iff this graph off i is strong.
    incoming = transpose(rows)
    n = len(rows)
    if n < 3:
        return True
    full = (1 << n)-1
    for i in range(n):
        other = full ^ (1 << i)
        for backward in (False, True):
            seen = pending = other & -other
            while pending and seen != other:
                low = pending & -pending
                j = low.bit_length()-1
                if backward:
                    adj = ((~incoming[j] if rows[i] & low else incoming[j]) |
                           (~rows[j] if incoming[i] & low else rows[j]))
                else:
                    adj = (rows[j] ^ rows[i]) | (incoming[j] ^ incoming[i])
                new = adj & other & ~seen
                seen |= new
                pending = (pending ^ low) | new
            if seen != other:
                return False
    return True


def profile(rows, weights, q, ordinary=False):
    """C and doubled row scores, from directed reaches."""
    n, s = len(rows), q-1
    def masses(a):
        return [sum(weights[j] for j in bits(row)) for row in a]
    out, inc = masses(rows), masses(transpose(rows))
    d = [2*s*x-2*y for x, y in zip(out, inc)]
    for radius in ((2, 2) if ordinary else (q//2, q-q//2)):
        gaps = [x & ~y for x, y in zip(reach(rows, radius), rows)]
        left, right = masses(gaps), masses(transpose(gaps))
        for i in range(n):
            d[i] -= (s-1 if ordinary else 1)*(left[i]+right[i])
    c = F(s*sum(x*y for x, y in zip(weights, d)), 2*(s-1))
    return c, d


def all_shifts(rows, weights, q, ordinary=False, check=True):
    """Maximum of 8E at doubled shift z, by sweeping derivative changes."""
    c, d = profile(rows, weights, q, ordinary)
    s, w = q-1, sum(weights)
    changes = {}
    a, b, f = 0, 0, 8*c
    for x, v, sign in [(w, 0, 1)]+[(x, v, -1) for x, v in zip(weights, d)]:
        lower, upper = -2*s*x, 2*x
        b += sign*2*lower
        f += sign*(2*lower*v-lower**2)
        for knot, delta in ((lower-v, sign), (upper-v, -sign)):
            changes[knot] = changes.get(knot, 0)+delta
    assert b == 0
    best = f
    prev = min(changes)
    for z in sorted(changes):
        best = max(best, a*z*z+b*z+f)
        if a < 0 and 2*a*prev >= -b >= 2*a*z:
            best = max(best, f-F(b*b, 4*a))
        delta = changes[z]
        a, b, f = a+delta, b-2*z*delta, f+delta*z*z
        prev = z
    assert a == b == 0
    if check:
        assert best <= 0
    return F(best, 8)


def profiles():
    tree = [2, 4, 8, 16, 0, 72, 0]
    assert prime(tree)
    for weights in product((1, 3, 8), repeat=7):
        for q in (3, 4):
            all_shifts(tree, weights, q)
    bad = [79, 100, 60, 69, 81, 87, 86, 87, 90, 93, 94, 94, 95, 96, 96, 96, 95,
           94, 93, 92, 90, 88, 86, 83, 79, 75, 71, 66, 60, 53, 46, 38, 30, 13]
    path = [1 << i for i in range(1, len(bad))]+[0]
    c, d = profile(path, bad, 7)
    v = [max(-12*x, min(2*x, y)) for x, y in zip(bad, d)]
    assert c-F(sum(u*(2*y-u) for u, y in zip(v, d)), 8) == F(5759, 40)
    for q in (5, 6):
        all_shifts(path, bad, q)
    count = 0
    for q in range(3, 7):
        for k in (7, 10, 14, 22):
            n, b = q*k+1, k//3+1
            for seed in range(5):
                rows = [mask((i+j) % n for j in range(1, k+1)
                             if j <= b or j > k-b or i == 0 or (i > 1 and (17*i+11*j+seed*i*j+seed) % 7 < 3))
                        for i in range(n)]
                assert len(set(row.bit_count() for row in rows)) > 1
                check_free(rows, q)
                assert prime(rows)
                for r in range(2, q-q//2+1):
                    assert reach(rows, r) == [mask((i+j) % n for j in range(1, r*k+1))
                                              for i in range(n)]
                for u in (1, 2, 3):
                    w = [1+((i+1)**u+47*seed*i+7*q) % 113 for i in range(n)]
                    all_shifts(rows, w, q)
                    size = (q//2)*k+1
                    dag = [row & ((1 << size)-1) for row in rows[:size]]
                    assert all(row >> (i+1) << (i+1) == row for i, row in enumerate(dag))
                    base_c, base_d = profile(rows, w[:size]+[0]*(n-size), q)
                    assert profile(dag, w[:size], q) == (base_c, base_d[:size])
                    all_shifts(dag, w[:size], q)
                    count += 1
    print("profiles: prime tree", 2*3**7, "dense prime", count, "DAG", count,
          "D87 control OK")


def nested(q, r, s, k, irregular):
    """Two copies. The irregular control aligns chunks, keeping all out-degrees."""
    c, h = q*r+1, q*s+1
    d, ell = c+k*h, c+k*h-s
    rows, pool, slots, copies = [], [], [], []

    def part(size, degree=0):
        block = list(range(len(rows), len(rows)+size))
        rows.extend(mask(block[(i+j) % size] for j in range(1, degree+1))
                    for i in range(size))
        return block

    for _ in range(2):
        x = part(1)[0]
        heads = part(k*h)
        core = part(c, r)
        blocks = [part(h, s) for _ in range(k)]
        z = part(ell)
        pool.extend(z)
        copies.append((x, heads, core, blocks))
        rows[x] = mask(heads+core)
        for j, block in enumerate(blocks):
            for i in range(1, h+1):
                pos = j*h+i
                off = 0 if irregular else i*(i-1)//2
                chunk = [block[(off+t) % h] for t in range(i)]
                rows[heads[pos-1]] = mask(heads[pos:]+core+sum(blocks[:j], [])+chunk)
            for v in block:
                rows[v] |= mask(sum(blocks[j+1:], [])+z[:ell-(k-j-1)*h])
        for v in core:
            rows[v] |= mask(sum(blocks, [])+z[:c-r])
        sources = transpose(rows)
        need = [v for v in range(x, len(rows))
                for _ in range(d-sources[v].bit_count())]
        assert len(need) >= d*ell
        slots.extend(need[:d*ell])
    for _ in range(q):
        layer = part(2*ell)
        for i, vertex in enumerate(pool):
            rows[vertex] = mask(layer[(i+j) % len(layer)] for j in range(d))
        pool = layer
    for j, vertex in enumerate(slots):
        rows[pool[j % (2*ell)]] |= 1 << vertex
    return rows, copies


def circular(q, r, s, heads):
    c, h = q*r+1, q*s+1
    d = c+heads
    sizes = [(1, 0)]*(heads+1)+[(c, r), (h, s)]+[(1, 0)]*(q*d+1)
    n = sum(x for x, _ in sizes)
    rows = []
    for size, degree in sizes:
        start = len(rows)
        for i in range(size):
            rows.append(mask(start+(i+j) % size for j in range(1, degree+1)) |
                        mask((start+size+j) % n for j in range(d-degree)))
    return rows


def scores(rows, q):
    n, d = len(rows), rows[0].bit_count()
    assert d and all(row.bit_count() == d for row in rows)
    check_free(rows, q)
    inc = transpose(rows)
    for adj in (rows, inc):
        seen = frontier = 1
        while frontier:
            frontier = join(adj, frontier) & ~seen
            seen |= frontier
        assert seen.bit_count() == n
    h = reach(rows, 2)
    back = transpose(h)
    b, l, deg, raw = [], [], [], 0
    for x, row in enumerate(rows):
        sec = h[x] & ~row
        extra = sec & ~back[x] if q == 3 else 0
        raw += d*((q-2)*(sec.bit_count()-d)+extra.bit_count())
        incomparable = ~(h[x] | back[x] | (1 << x))
        missing, total, leakage = d*(d-1)//2, 0, 0
        for v in bits(row):
            raw += (inc[v] & incomparable).bit_count()
            t = (rows[v] & row).bit_count()
            missing -= t
            total += t-(sec & ~(rows[v] | inc[v])).bit_count()
            leakage += (extra & ~inc[v]).bit_count()
        b.append(2*missing//(q-2)-total)
        l.append(leakage)
        deg.append(inc[x].bit_count()-d)
    assert raw == sum(x*x for x in deg)+(q-2)*sum(b)+sum(l)
    demand = [(q-2)*max(0, -u) for u in b]
    supply = [(q-2)*max(0, u)+v+z*z for u, v, z in zip(b, l, deg)]
    assert sum(supply)-sum(demand) == raw
    return b, demand, supply, deg, raw


def cyclic(rows, subset):
    while subset:
        new = mask(v for v in bits(subset) if rows[v] & subset)
        if new == subset:
            return True
        subset = new
    return False


def hall(demand, supply, allowed):
    """Integral augmenting paths. Return exact unmatched amount and a Hall cut."""
    bad = [x for x in allowed if demand[x]]
    total = sum(demand)
    assert total == sum(demand[x] for x in bad)
    n = len(demand)
    source, sink = 2*n, 2*n+1
    cap = [{} for _ in range(sink+1)]

    def add(i, j, amount):
        cap[i][j], cap[j][i] = amount, 0

    for x in bad:
        add(source, x, demand[x])
        for z in bits(allowed[x]):
            if supply[z]:
                add(x, n+z, total+1)
    for z, amount in enumerate(supply):
        if amount:
            add(n+z, sink, amount)
    flow = 0
    while True:
        pred = {source: source}
        todo = deque([source])
        while todo and sink not in pred:
            i = todo.popleft()
            for j, amount in cap[i].items():
                if amount and j not in pred:
                    pred[j] = i
                    todo.append(j)
        if sink not in pred:
            break
        cur, delta = sink, total
        while cur != source:
            delta = min(delta, cap[pred[cur]][cur])
            cur = pred[cur]
        cur = sink
        while cur != source:
            i = pred[cur]
            cap[i][cur] -= delta
            cap[cur][i] += delta
            cur = i
        flow += delta
    cut = [x for x in bad if x in pred]
    neighborhood = 0
    for x in cut:
        neighborhood |= allowed[x]
    gap = sum(demand[x] for x in cut)-sum(supply[z] for z in bits(neighborhood))
    assert gap == total-flow
    return gap, cut


def routings(rows, q, tag, copies=None):
    b, demand, supply, deg, raw = scores(rows, q)
    bad = [u for u, v in enumerate(b) if v < 0]
    excess = mask(i for i, z in enumerate(deg) if z > 0)
    single = {x: (1 << x) | mask(v for v in bits(rows[x])
                                 if cyclic(rows, rows[x] & rows[v])) for x in bad}
    multi = {}
    negative = mask(bad)
    for x in bad:
        reached = todo = 1 << x
        while todo:
            add = 0
            for y in bits(todo):
                add |= single[y]
            todo = (add & ~reached) & negative
            reached |= add
        multi[x] = reached
    tests = [single, multi, {x: single[x] | excess for x in bad},
             {x: (1 << x) | excess for x in bad}]
    gaps = [hall(demand, supply, a)[0] for a in tests]
    if copies:
        r, s, k, irregular = tag
        assert bool(excess) == irregular
        c, h = q*r+1, q*s+1
        d = c+k*h
        restricted = {x: single[x] for x in bad}
        load = [0]*len(rows)
        via_chain = [0]*len(rows)
        expected_gap = 0
        covered = set()
        for x, heads, core, blocks in copies:
            assert b[x] == -k*h*r
            chain = [x]+heads[h-1::h]
            for j, u in enumerate(chain[1:], 1):
                assert b[u] == c*r+j*h*s-d*s < 0
            for u, v in zip(chain, chain[1:]):
                assert single[u] >> v & 1
                restricted[u] = (1 << u) | (1 << v)
                expected_gap += demand[u]

            def pay(u, v, amount):
                assert single[u] >> v & 1
                load[v] += amount

            pay(x, heads[0], demand[x])
            covered.add(x)
            for i, u in enumerate(heads):
                if not demand[u]:
                    continue
                covered.add(u)
                j, p = divmod(i, h)
                if j < k-1:
                    pay(u, heads[(j+2)*h-1-p], demand[u])
                else:
                    left = demand[u]
                    for v in core:
                        amount = min(left, (q-2)*s*s-load[v])
                        assert amount >= 0
                        pay(u, v, amount)
                        left -= amount
                    assert left == 0
            # Move part of x's payment to C along the entire negative chain.
            extra = (q-2)*min(k*h*r, c*s*r)
            via_chain[heads[0]] -= extra
            for v in core:
                assert single[chain[-1]] >> v & 1 and multi[x] >> v & 1
                amount = min(extra, (q-2)*s*s-load[v])
                via_chain[v] += amount
                extra -= amount
            assert extra == 0
        assert covered == set(bad)
        assert all(v <= (q-2)*max(0, u) for v, u in zip(load, b))
        assert sum(load) == sum(demand)
        assert sum(via_chain) == 0
        assert all(0 <= v+t <= (q-2)*max(0, u) for v, t, u in zip(load, via_chain, b))
        gaps.append(hall(demand, supply, restricted)[0])
        if q == 3:
            assert all(demand[i] <= supply[i] for i in bad)
            assert gaps[-1] == 0
        elif not irregular:
            assert gaps[-1] == expected_gap
            assert gaps[3] == sum(demand)
    assert gaps[:3] == [0]*3
    assert raw >= 0
    print("Hall", q, tag, len(rows), len(bad), sum(demand), raw, gaps)
    return gaps


def packing():
    for q in (3, 4):
        for r, s, k in ((1, 2, 1), (1, 2, 6), (2, 4, 2), (1, 5, 1)):
            for irregular in (False, True):
                rows, copies = nested(q, r, s, k, irregular)
                routings(rows, q, (r, s, k, irregular), copies)
        for r, s, h in ((1, 1, 2*q+1), (1, 2, 3*q+1), (2, 1, 3*q+1)):
            routings(circular(q, r, s, h), q, ("circular", r, s, h))



def trees(limit):
    # Rooted potential subtrees with parent edge into root. Reverse as needed.
    from functools import lru_cache
    @lru_cache(None)
    def sub(n, side):
        if n == 1:
            return ((),)
        return tuple(t for t in choices(n-1, ()) if any(s == side for s, _ in t))

    @lru_cache(4096)
    def choices(n, prev):
        return tuple(generate(n, prev))

    def generate(n, prev):
        if n == 0:
            yield ()
            return
        for m in range(1, n+1):
            for s in (1, -1):
                for t in sub(m, s):
                    entry = (s, t)
                    if prev and (entry < prev or not t and not prev[1]):
                        continue
                    for rest in choices(n-m, entry):
                        yield (entry,)+rest

    def edges(t, i, out):
        for s, child in t:
            j = len(out)+1
            out.append((i, j) if s == 1 else (j, i))
            edges(child, j, out)
        return out

    for n in range(4, limit+1):
        found = {}
        for tree in sub(n-1, 1):
            e = edges(tree, 1, [(0, 1)])
            adj = [[] for _ in range(n)]
            for u, v in e:
                adj[u].append((1, v))
                adj[v].append((-1, u))
            if any(sum(len(adj[v])==1 for s, v in row) > 1 for row in adj):
                continue

            def canon(i, parent, sign):
                return tuple(sorted((sign*s, canon(v, i, sign)) for s, v in adj[i] if v != parent))
            key = min(canon(i, -1, sign) for i in range(n) for sign in (-1, 1)
                      if len(adj[i]) == 1 and sign*adj[i][0][0] == -1)
            if max(map(len, adj)) >= 3:
                found[key] = e
        yield n, list(found.values())


def check_direction(edges, data):
    n = len(edges)+1
    entries = data.split()
    support = int(entries[0], 16)
    values = list(map(int, entries[1:]))
    assert support.bit_length() <= 4*n and support.bit_count() == len(values)
    assert min(values) > 0
    z = [0]*(4*n)
    for i, x in zip(bits(support), values):
        z[i] = x
    a, b, u, v = (z[j:j+n] for j in range(0, 4*n, n))
    assert sum(a) == sum(b) > 0 and sum(u) == sum(v)
    incoming, outgoing, gaps = ([[] for _ in range(n)] for _ in range(3))
    for i, j in edges:
        outgoing[i].append(j)
        incoming[j].append(i)
    for j in range(n):
        for i in incoming[j]:
            for k in outgoing[j]:
                gaps[i].append(k)
                gaps[k].append(i)

    def first_block(a, b, u, v, pred, succ):
        for i in range(n):
            c0, c1, c2 = a[i]-b[i], u[i]-v[i], 0
            for j in succ[i]:
                c0 += a[j]-b[j]
                c1 += u[j]-v[j]
            for j in pred[i]:
                c0 += a[j]+3*b[j]
                c1 += u[j]+3*v[j]+2*b[j]
                c2 += 2*v[j]
            for j in gaps[i]:
                c0 -= a[j]+b[j]
                c1 -= u[j]+v[j]+b[j]
                c2 -= v[j]
            assert max(c0, c1, c2) <= 0

    first_block(a, b, u, v, incoming, outgoing)
    first_block(b, a, v, u, outgoing, incoming)


def mixed_trees():
    for n, cases in trees(13):
        rays = TREE_RAYS.get(n, "").strip().splitlines()
        assert len(rays) == len(cases)
        for edges, ray in zip(cases, rays):
            check_direction(edges, ray)
        print("mixed tree cores", n, len(cases))


# Per line: hexadecimal support mask, then positive entries in increasing
# index order in the vector (u_a, u_b, v_a, v_b) of the report.
TREE_RAYS = {
    6: """
811dff 249 68 96 68 199 72 89 152 116 55 340 40 40 80
808dfd 54 13 18 28 2 6 28 19 12 50 5 5
""",
    7: """
8083dff 2054 173 346 692 540 3001 608 230 1651 920 1452 477 2684 388 388
2b5f 248 31 66 132 16 33 135 78 292 21
89477ff 628 204 160 264 496 368 22 88 336 248 408 336 726 152 208 67 96 331
3bff 34 5 10 3 12 24 2 3 24 12 3 6 42
""",
    8: """
f5c7 5 1 2 10 4 2 2 4 4 2 8
8001ffff 1287 514 756 378 2940 189 3166 968 1127 458 1084 1438 40 2081 542 3428 272 272
8041feff 2644 493 713 1153 973 733 3294 687 803 1621 273 1333 1627 920 4113 273 493 766
f7dd 283 64 32 105 128 16 51 128 40 57 184 20 148
8008f5fd 42 31 30 8 118 84 8 12 45 84 12 24 144 3 3
f75d 115 26 70 52 35 15 44 60 30 58 15 76
8420fdfb 840 22 8391 1578 2100 4524 459 1176 3572 1209 2308 780 1198 7671 132 44 88
a809fedf 22 11 12 10 12 9 4 9 12 14 8 12 7 18 10 2 2 4 6
bffd 90 14 48 24 12 90 6 10 60 6 20 41 37 110
fbf9 14 4 39 10 20 1 6 8 20 3 10 4 37
4001f7ff 73 6 11 24 12 74 36 21 23 38 7 52 10 34 93 1 1
ffff 1865 281 562 475 2631 388 776 1124 732 366 486 606 1212 303 1469 2928
8821dff7 39 12 15 9 34 20 7 7 20 9 34 15 12 39 9 12 12 9
88a9ffff 11424 2428 3924 4593 3227 6299 5417 414 414 4762 5580 4083 6787 255 5007 10838 932 466 3686 487 1857 3714
fbff 94 1 70 140 50 657 348 38 78 83 176 352 39 88 582
a009ffef 1174 349 474 612 209 596 186 6 379 664 360 320 443 320 1108 224 112 168 168
""",
    9: """
3d7fd 626 131 262 131 722 131 949 524 146 611 322 269 644 408 1076
80243ffff 25844 4328 8656 17312 58045 28024 19476 78723 27592 12144 21516 12144 24288 21969 30888 19960 19327 105764 6600 10928 17528
80007dfff 31458 5186 6940 3470 1735 3679 1735 22557 7016 5458 14730 9516 870 2814 18878 2814 28696 3432 3432
80007bfbd 800 219 1280 640 2320 2341 334 1050 664 695 674 1522 516 337 2476 52 52
c0107ef7f 18243 4805 6285 5040 3903 3325 10263 3192 2653 7389 6721 2747 5475 1463 8618 19990 3325 2747 19 6053
80083ffff 142 25 50 39 66 152 29 22 36 22 29 66 39 50 36 25 142 152 64 64
840077fff 36814 14684 15658 14220 10036 8774 4387 26505 7224 1752 20378 13710 24104 21908 16116 6002 34332 13710 3386 10324
2f7ff 670 97 194 388 194 1358 448 328 97 78 495 312 624 228 912 1125
27fcf 533 82 164 328 82 123 82 1 194 256 4 619 2 318
3dfdd 178 112 224 168 1303 674 45 154 162 26 340 654 85 170 1113
2f7bf 75 8 16 32 320 92 176 16 45 22 180 18 62 66 342
2ad6f 170 21 42 84 30 39 36 69 80 138 129 6
2fbbf 391 180 360 180 846 731 225 90 74 296 455 74 148 762 1194
3dfd7 365 108 216 942 202 604 27 77 198 308 418 154 154 154 1001
3bffd 374 112 224 112 240 56 374 74 58 213 107 116 125 251 58 638
2fbbf 739 282 564 2202 1128 1517 550 536 570 1027 293 1140 62 1761 2665
881037fff 9696 1335 2670 6615 5764 3664 7620 5298 598 2232 3987 6606 1803 4040 7516 5590 11486 5496 1832 3664
24026fdff 110 47 63 66 54 69 32 14 27 55 39 60 78 39 116 95 31 14 15 30
80027fdff 79776 23745 31742 39862 31712 15856 7928 130309 8183 27943 43836 23622 48012 40906 69472 12003 103319 15748 7874 23622
a0043f77f 8660 1738 3476 6952 29896 11136 7305 7693 1780 5142 7120 10088 4252 28261 4252 15961 2768 1384 1384
37ff1 26 157 28 28 82 7 14 20 8 80 9 40 14 143
90027fddf 822 444 444 423 513 233 346 111 378 444 465 333 624 235 186 671 444 21 328 137
2fddf 1488 192 384 768 363 1773 107 48 641 655 427 199 1067 144 1990
3ffbf 75 8 16 32 16 95 30 34 8 61 14 16 18 36 9 30 114
3bfff 1895 304 608 1216 121 416 208 1056 832 91 408 1092 364 2077 404 444 1776
37fdf 797 107 214 428 59 100 173 132 22 442 226 88 839 44 10 339
2eced 5 1 2 5 2 3 2 2 4 1 2 7
3b9ff 6 2 4 20 10 69 37 5 8 8 16 43 8 49 37
3ffbf 1530 146 356 178 89 388 850 81 89 795 436 77 198 178 122 218 1505
801037bff 471 440 880 440 2199 1760 3712 2088 432 903 872 1728 903 1868 1650 4498 1432 1432
8c147dfef 622 154 230 150 210 590 266 70 70 266 210 590 230 150 154 622 78 39 154 154 39 78
9e5277fff 94148 33983 36665 30576 29442 32814 58884 49302 4955 2194 39443 49829 51530 36098 52302 42558 96815 29921 13523 19086 9543 1380 690 22126 2760 45117
3bbf7 25 19 38 150 19 25 106 12 12 48 106 12 12 24 180
3ffdd 2930 770 1540 1564 7227 4152 385 368 1310 1218 736 2252 3768 563 1126 7227
2fb9f 137 84 168 24 585 388 54 35 140 388 35 70 22 750
a4027ffdf 2365 1061 1093 806 925 406 1128 406 25 1065 1243 1480 737 541 715 541 1843 1029 6 345 345 345
82127ffff 2726 919 782 1008 782 643 1890 1234 70 252 1271 1340 1564 504 995 252 1286 2590 780 52 504 276 1060
84087ffff 5641 1163 2439 3654 3710 10145 5538 3656 165 1328 3489 226 5858 5671 1328 4426 3211 10574 226 2768 998 1996
""",
    10: """
d7757 6 6 47 250 180 180 94 112 77 154 84 56 56 224
a77bf 83 42 88 44 493 44 22 224 176 161 116 232 101 202 404
dd3ff 109 19 38 76 68 34 388 34 94 136 90 84 168 102 144 408
fefff 16 1 2 4 2 28 2 1 20 8 2 13 8 12 6 4 13 2 24
80001f7fff 1614 434 748 374 3276 187 915 187 2857 1256 1366 778 1084 1270 548 542 1942 542 3776 120 120
80001df75f 5761 1728 3016 1508 15727 13674 1628 5152 4521 3976 7512 2731 6892 3866 3756 14940 440 440
80011f7eff 18663 5040 7469 4480 20201 2240 1120 9283 8225 6817 7436 7425 3312 6475 5196 2967 8556 28537 2611 1491 4102
20020fffbf 115844 11103 22206 115744 61804 222112 78566 114988 44412 55610 27805 21326 22496 44992 74256 26428 51054 240372 222440 7864 7864
80120dffff 24748 2848 5696 11392 6648 27725 12680 9496 23219 12120 2304 11524 12680 4608 20744 13553 13836 9471 47852 616 6312 6928
80100fdbff 13252 1114 2228 4456 1487 23964 8912 6496 43101 9664 6222 5916 20107 3852 12444 20808 7433 37892 4080 4080
80100fbfff 64039 1661 3322 6644 102724 13288 24915 21754 81118 12644 16530 24795 21053 66120 33060 38586 25519 13852 92594 18593 18593
dffdf 1038 134 268 536 34 106 53 118 212 34 570 300 136 1002 104 30 72 251
80001df7ff 11738 2416 3260 9820 4910 2455 22065 2455 9595 3376 5010 5884 10196 12238 7154 3326 5098 23184 1572 1572
df7ff 76 76 166 212 612 174 2195 1012 87 332 164 150 332 500 1174 83 2211 328
c0040ffffd 220081 56970 113940 16235 49551 202329 72457 46295 11470 10733 126140 26238 42932 55955 34575 52001 20657 182221 237876 10410 6739 3671
80001ef77f 7784 4032 5354 12171 18788 9394 23825 25405 5288 10169 9127 15544 15499 10195 11263 6982 33262 2710 2710
c4091ff6ff 5673 2247 2674 2882 3766 3948 2654 7784 1758 1468 3778 5786 5590 1360 4562 568 812 9462 1820 680 1360 244 1846 1770
80040fdfef 105 9 18 48 28 113 43 25 23 25 43 28 48 18 23 9 105 113 13 13
80101fffff 39381 8931 14027 24219 12892 16853 19679 15027 70785 14773 1203 21495 11587 8647 37952 11337 26091 26635 13407 78213 3835 10375 14210
f7557 3 7 14 62 20 36 10 14 36 10 10 13 7 42
a3fbf 69 16 32 16 40 8 24 40 11 19 46 26 18 38 109
bffff 314 134 268 536 758 379 2495 636 880 269 190 126 244 380 694 1169 253 1012 2601
bf597 453 136 272 1187 68 544 237 152 544 219 800 76 40 592
f97ff 7 12 24 6 12 5 12 155 88 9 11 44 11 88 11 22 143
bdd1f 1610 126 252 443 935 260 18 808 658 36 1580 18 115 393
fb7e9 26 503 82 90 148 270 37 66 182 99 66 132 82 66 463
a2009fffbf 1402 567 702 540 756 29 378 916 378 22 411 834 952 368 673 292 454 292 1370 432 216 216 216 216
ffeff 42 7 14 28 14 7 42 14 14 8 33 10 16 22 9 4 50 8 22
f3dd1 11 99 64 44 24 14 20 23 52 13 26 13 81
b1f3f 630 16 132 66 33 33 352 41 44 343 127 49 88 652
f6f57 1720 337 674 3672 829 958 1348 922 461 868 1736 197 394 1272 3688
dcfff 2382 396 792 1572 786 4919 344 2008 393 1584 1266 720 3342 791 3164 829 5064
ef7b8 54 10 15 9 33 3 4 22 6 16 10 4 8 54
fdf5d 1182 192 144 96 153 621 60 62 615 313 11 128 132 1 124 1062
f5bb9 2 2 3 2 19 10 1 2 2 5 10 1 2 17
bf6f9 54 369 60 224 120 103 30 54 168 33 108 32 24 367 174
ddf7d 6683 1251 1294 3636 302 287 1080 909 305 3488 1787 610 6366 305 86 2495
d67bf 180 33 66 217 106 336 498 168 132 147 140 375 162 324 588
b6bff 1218 161 515 1030 842 5142 1684 502 2351 321 1250 386 3014 1286 2188 5642
af6ff 1 5 10 5 32 12 8 7 4 2 6 18 3 12 31 12
de7e1 32 257 44 44 134 11 32 24 128 21 64 18 235
8009bfbff 1717 730 920 1030 1240 291 379 29 931 620 545 982 810 820 2151 410 1069 1100 540 270 810
beeff 48 15 30 60 30 252 120 45 30 28 5 112 96 14 56 173 146
8009bfeff 18308 4379 6150 8388 5102 1771 3330 5498 3542 586 5703 10248 6256 5736 11895 3780 8696 3568 2608 1304 3912
f7fad 302 196 392 2081 790 1001 49 251 268 21 570 1119 285 285 285 1727
97fff 1406 310 620 508 2819 396 697 95 254 1240 753 9 334 659 1318 2260 3012
e77bf 182 30 60 347 140 60 15 234 98 20 192 155 40 229 20 510
bdfbd 2639 385 130 1352 692 2703 32 65 301 1004 949 622 295 1609 107 3111
80001fff7f 8780 1128 1587 2505 2442 1221 11430 11080 3087 713 2688 6346 2095 3994 5224 991 6632 1997 12580 669 669
fe6ff 51 33 66 132 1021 264 495 132 132 18 450 25 414 166 792 83 378
bfeef 488 70 140 280 72 149 158 36 14 265 139 56 384 132 23 172 208
bf777 321 36 121 479 242 66 96 71 61 175 122 61 244 122 334 313
f7fbd 773 177 140 70 144 294 439 35 61 328 244 160 142 162 80 122 773
9fbff 470 52 104 284 288 144 458 72 292 98 463 183 152 121 341 76 926
bdf7d 676 233 338 466 256 249 265 64 64 175 204 256 466 233 338 811
88080dffff 4906 892 1784 4553 3568 2812 1164 1504 3051 206 1510 2293 3231 297 3020 3088 3290 2227 5484 1746 582 1164
a902dffbff 2012 974 990 1070 1014 822 968 309 221 328 1006 990 910 1126 1206 676 1277 513 1004 934 18 36 9 6 175 466 350
9fbff 988 152 304 608 304 152 901 152 87 228 771 342 277 212 614 118 1542
80009effff 146480 49043 68624 93055 68439 73104 36552 3189 186591 18660 3080 70821 52998 56513 123831 84012 132225 21003 199254 29462 14731 44193
100a0fefff 92263 7676 15352 30704 18860 134952 20454 19906 27236 16752 8026 76561 32104 63500 27504 116766 14298 8903 36493 7016 3508 10524
89210fffff 162 26 40 92 240 40 26 162 144 22 44 92 12 164 72 12 92 44 128 294 116 15 12 12 107
90011fffff 38 15 17 21 62 29 4 13 19 4 4 19 13 29 4 21 62 17 15 38 13 13 13 13
efdd1 12 31 32 17 10 4 12 4 8 7 20 10 5 32
fe6ff 30 4 8 16 320 88 172 8 8 26 174 8 66 33 243 7 97
efffd 52 11 22 353 68 34 44 198 14 60 16 13 192 19 96 24 48 328
80120fefff 18327 366 3464 6928 4373 31682 2641 1775 11571 7536 3507 17186 8564 14401 6162 909 6423 3373 28138 1818 909 2727
88081dfdff 135 25 27 31 244 35 90 212 94 25 85 23 123 52 77 162 126 220 23 112 45 90
92009ffbff 1694 815 911 904 810 942 162 176 583 226 847 751 918 998 678 1330 404 267 1030 719 111 88 612 130
967b7 13 3 6 19 7 22 10 12 10 12 13 17 40
fbeb7 510 68 136 272 136 540 34 46 324 72 184 79 309 16 64 602
ff7f5 17 480 3823 610 956 1945 67 960 909 412 824 739 758 692 379 2293 1852
40089ffbff 94712 17702 23650 29669 27579 58538 33631 199704 54418 31579 18818 69946 17631 31759 40010 114371 20416 84984 173247 11754 5877 8724 26355
d677f 76 20 40 32 188 24 19 89 80 56 52 104 127 5 224
fdbbf 327 131 746 1143 5641 1540 6506 3080 1492 1360 680 2720 1098 2196 1672 6688 4192
80009ffbff 53800 7049 11678 19726 24754 16902 104841 9050 26359 37619 7954 41217 3630 14698 20926 41852 10463 62179 108859 2420 1210 3630
80129fffff 247140 45463 65946 94422 83300 96930 66858 45691 238856 34391 11964 76963 137730 85326 129472 74610 132638 75595 9456 285243 24980 12490 12262 24524 74256
dafbf 3191 230 460 1377 489 455 4269 2362 920 1273 1688 417 782 2937 1564 5092
fffff 9376 2273 4546 16048 8808 4404 28484 1568 2202 9092 4648 2324 2474 2624 5248 16996 1836 4720 29682 16249
80009fffff 43119 16049 18698 17296 26597 12699 17746 8873 71072 15392 1697 9893 28880 26888 11389 29279 25288 22607 14304 77316 13400 6700 20100
8011ff7bf 5869 1416 2410 1416 9621 3554 166 1738 644 2577 2298 3752 2577 10250 1324 350 662 3044 422 422 844
defed 124 4 8 316 60 88 143 22 60 68 80 152 28 76 25 276
88001dffdf 9027 4631 4333 3737 4780 1792 3568 3584 1639 81 3933 5311 5253 2856 7994 2324 2058 7281 4929 3137 1792
a2020ffeff 1468 201 402 723 733 3614 1346 983 983 104 553 818 289 921 1148 501 3482 501 2136 243 81 81 81
d7fff 53808 4443 8886 17772 2404 63160 14982 13780 42489 4046 6076 25684 24165 17744 45292 22646 11323 72840
90021f7dff 12573 3593 4352 5870 4919 8822 7751 7619 6087 865 6125 6554 4564 8551 6735 7243 7373 13576 2834 4917 248 7503
580b0 2 1 4 1 2 4
defff 1205 184 368 736 1928 888 6853 3120 444 415 197 824 788 1576 4040 197 7068 1451
dffbf 21166 3011 7708 15416 7708 32377 17152 1927 13680 3710 18155 2024 7420 12816 11525 6408 25487 32600
c0090fbeff 20280 1293 2586 5172 5559 5806 4415 8975 1398 1639 10423 7477 6004 3024 4531 29 6169 16188 1512 3024 1517 3019
fff9f 4923 704 1408 2816 709 640 1376 704 119 2640 1460 476 4601 560 644 140 280 2360
ffeef 830 121 242 484 138 277 191 121 28 457 224 112 830 56 27 355 28 287
ffddf 2218 311 622 1244 270 906 252 874 76 1223 608 304 1490 880 110 440 220 1346
dfddf 2642 355 710 1420 198 308 350 710 92 1459 736 368 2282 544 272 136 804
a81c0 4 1 2 2 1 4
20009ffbdf 12855 1909 3034 4892 2921 15655 4666 2007 1713 2624 9106 1176 4072 5400 3262 14224 784 9004 784 392 1176
20020fffff 23903 2027 4054 8108 2202 36110 6938 8724 20154 1564 4864 5327 19561 11580 3599 5984 2103 19360 5790 35616 607 607
a0041fff7f 8780 2855 3158 3764 4050 3412 9646 5446 861 672 3863 3942 5240 2774 5024 1210 3936 4502 10809 2552 2774 1562 3764
82080dffff 24778 3185 6370 6672 6370 35531 19412 46648 20620 4228 2554 17435 1800 16088 26092 13089 26248 19192 51316 18204 6068 12136
a0009fffff 115635 32797 44706 58080 24674 52526 49348 18872 31011 12123 173 35719 67834 32024 36258 5374 30466 98686 24563 108675 20888 10444 24674 6658
fff7d 319 78 60 30 9 44 182 15 22 149 88 27 11 35 23 19 44 319
ac480df7ff 603 141 294 141 1301 638 386 792 576 62 240 690 698 240 430 806 596 1234 603 12 12 86 107 386
82081dfff7 354 121 135 42 130 139 274 157 44 44 157 139 274 130 42 135 121 354 107 121 121 107
9f281dffff 31710 13325 12264 12264 9277 9647 10022 19294 13384 2345 1012 17373 14386 16312 17275 10931 15246 12634 28363 12586 7896 454 1880 1558 435 4115 1236 11712
fbfad 118 112 224 267 1309 758 28 174 106 50 372 19 694 19 38 1344
fbffd 1077 308 124 62 286 62 562 616 31 57 388 368 348 184 276 184 184 1139
80001fbfff 6436 486 692 1104 3912 7338 3220 36379 19458 1713 852 566 5308 3192 10050 19820 2391 4782 33777 280 280
fe6fe 31 141 282 141 1336 746 141 120 48 302 802 91 151 840 31 673
8009fffaf 19625 4104 6108 9066 2004 3579 8733 3579 381 5796 11444 4674 4437 3103 2862 6253 2862 14986 2100 1050 3150
bf7bf 3435 603 1206 603 3333 2412 603 1056 303 314 2518 774 606 1256 628 2431 5027
a4009ffaff 664 256 316 402 324 380 432 134 108 332 272 230 480 268 173 773 199 289 196 34 22 78 130
82089fffff 115214 28118 43318 56926 45026 40504 38243 96860 65808 8903 3086 47438 55662 35882 74998 52296 56939 17884 60012 134723 12918 6459 35982 10333 45026
12009fffff 1905 970 1250 1120 1320 1456 330 214 1070 330 14 826 785 1436 948 819 2575 474 237 1851 690 345 345 690
84040fffff 85160 10012 20024 40048 30038 29847 88729 57478 39629 1949 5864 37532 43480 11728 61786 45847 13593 42014 28421 112649 22242 7414 14828
efffd 215 48 48 24 60 48 6 126 13 15 92 60 28 56 8 130 30 169
82049ffdff 1771 468 672 728 672 468 1339 848 848 182 753 760 1216 328 753 182 972 706 1962 264 132 264 220 440
""",
    11: """
3744af 8 8 16 32 90 158 64 33 40 66 27 65 145
357fb9 5953 694 7446 1735 5716 89 67 3514 1241 1688 3024 4270 2135 1846 3670 7340
375fe7 2440 262 524 1048 524 5565 516 957 2096 328 1850 524 1312 2624 1105 1769 4420
37cfff 1347 181 362 181 949 1200 600 4018 300 2038 724 1166 432 336 1584 2530 396 792 4664
800047eedff 40007 8702 15031 8702 55265 11984 5992 2996 20921 22943 17835 15843 26940 21729 4824 9648 3453 13812 78459 2373 2373 4746
800083fefbf 11808 3066 6132 8062 10872 54112 12498 9562 12498 8144 2378 6364 8608 10718 17316 5359 28729 5359 38291 13632 4120 4120
8000277fff7 4070 840 720 2050 6146 3073 28169 3073 17159 10852 1606 1624 960 7864 1162 6806 11010 7280 7280 30560 960 480 1440
3bb7ff 82 5 10 20 32 16 186 16 8 111 64 4 73 8 112 50 101 2 200
377ffd 5390 388 776 388 2941 388 3105 162 162 1552 336 2586 2080 1344 1209 608 1581 672 4836
800803fdfdd 18000 2543 5086 59117 54650 10646 6092 14280 18216 8312 12231 28162 9245 29003 8075 16150 2600 20200 54652 1538 1538
8008037ffff 32524 391 782 1564 73284 8900 81841 17800 9572 50931 32912 23346 32133 23346 46692 1500 40920 10889 21132 21571 88972 1344 1344
3ab7bf 58260 1712 14480 28960 2052 4 6508 1615 8656 13016 30328 15164 60656 6496 5605 4714 12300
8000477efff 7825 2560 3800 2048 13039 1024 512 5050 512 610 4664 3021 3564 5512 2211 2560 4440 2658 2658 15020 1320 296 1616
377fe7 602 176 658 2742 254 10183 5484 127 1316 606 392 266 924 2026 5438 231 10379 1280
200103fffff 187041 26598 53196 106392 35196 49122 214304 60260 57860 21084 37860 9000 100962 50481 36000 21519 43038 80500 22913 164655 126921 192924 2788 2788
800007f6eff 12300 4635 6040 3020 10180 6460 3230 12910 9900 5620 4104 6791 10352 10140 7251 3222 4489 5070 22876 3230 3230
c004c7eefff 578346 205304 297061 167577 984983 87456 75210 37849 310246 50993 339442 220032 266557 391981 270913 141818 272397 141330 294631 1134808 113547 38093 244 488 11239 141133
600103fbd7f 105325 17999 35998 75310 98480 68898 239976 43018 71996 33746 35720 17860 37694 64660 61416 46624 129952 194344 134984 39316 28588 10728
8008035ffff 116290 8969 17938 35876 12904 16839 112348 49893 40022 92986 39484 7054 40005 60262 28216 72956 80519 55335 27780 171422 30151 30151
80000777fff 21630 3206 4536 2268 1134 2267 1134 16180 1134 2267 5320 4015 9927 6358 913 2046 13913 2046 2046 19812 1876 1876
800006fbeef 20953 3126 4252 2126 11424 1063 4461 4537 4504 3527 10200 6100 10962 2588 1911 1487 1563 18108 2000 2000
800803fffff 404026 42970 85940 171880 77246 38623 689304 154492 118970 524745 142088 11634 150708 198714 46536 289782 484259 123360 246720 120210 122293 656068 83448 83448
800907fffff 31032 7681 14220 27298 14220 7681 76552 30174 22768 113928 27340 7046 23351 8188 15234 53708 23351 7046 38514 44148 23860 128448 1142 1142 15362 17646
800007fbf7f 128172 18420 26256 13128 6564 83636 11808 50626 10488 31344 23316 61152 35868 68105 8967 9715 21657 7446 29784 114432 10584 10584
100083ffff7 104995 15973 31946 145408 454472 243152 89786 269244 36352 63892 35576 17788 35658 53528 107056 118784 77360 508042 26764 332360 142304 47664 47664
36ecaf 16 1 2 34 72 73 4 18 14 28 38 21 14 14 55
36eebd 4086 757 3420 1710 7316 6083 174 1514 1752 1577 3154 4556 2104 2631 2278 7008
800006ffdff 320754 87137 99495 53064 26532 435397 13266 6633 196092 49432 54256 101907 152233 127780 255560 40025 29734 95835 63890 366582 74779 74779
3fbfaf 4510 383 766 3741 5984 6716 2710 1679 1532 2455 3344 1672 4233 836 1154 2308 577 4966 6476
800803effff 188308 23873 47746 95492 5437 157588 52226 56706 43008 272351 54792 6883 103098 54454 27532 199313 5810 29310 158552 70791 341784 29310 29310
400503eeff7 1282 249 498 2702 1666 6717 1666 11237 3514 996 862 938 1876 2890 2791 4520 2791 11178 2681 630 630 1260
379f7d 1260 484 115 1204 602 4031 2293 301 968 187 589 991 2584 379 991 4789 748
3def79 382 28 2094 710 784 4059 101 408 234 148 296 358 1106 2064 179 3653 528
3f4eff 64 38 220 145 1160 580 210 2105 70 440 170 85 420 1210 105 420 2230 392
840007dffdf 105220 49239 46987 42483 48025 24420 32024 16012 120867 34948 1914 47087 58471 59147 40769 92246 37432 45764 21659 115736 51491 22391 29100
8008837dfff 23203 2317 4634 9268 5842 52432 16120 7244 5037 24456 6412 6672 14214 26688 17483 4835 21756 13501 8748 43068 2416 2830 5246
36efbd 1022 79 888 1696 1696 8301 3514 424 742 292 651 1302 2312 4624 651 7946 584
8000077ffff 252210 78211 85492 100054 20315 21373 59684 60414 30207 132546 49898 719 96598 147612 73806 36903 178645 84644 77787 24552 169138 70930 70930
a00127fffff 5943 2678 3604 4580 356 3571 13758 5034 2896 5556 283 410 2855 1752 4268 3956 2878 3328 1777 12348 4424 10263 1752 876 1752 676 3704
c00083befff 218974 66839 133678 228578 651748 3711667 751440 375720 1851599 1245636 201122 398014 424214 782194 1100140 822371 678692 797187 3445992 988197 323478 257244 66234
8000837ff7f 169181 15327 30654 51959 45949 220666 29905 123040 15380 51274 43697 64515 45642 16735 108769 12648 46599 14984 214924 184822 10034 10034
800007fefbf 36871 3996 7967 53430 26715 177655 53809 98893 20131 15884 33599 749 52470 71291 9559 36738 2185 18369 137393 132998 25 25
800203fb7ff 16992 2779 5558 11116 8940 3985 12909 40674 10098 7491 3366 6646 7567 13292 14849 10396 9057 5198 34671 22232 11735 11735
800843fffff 262362 24849 49698 99396 488936 165372 272475 222462 160929 917688 212712 100650 237513 100650 201300 2368 374376 1943 266162 397565 192428 1001924 33420 99396 132816
33ffef 1356 160 380 760 164 226 72 36 189 144 16 702 418 64 1050 338 134 153 612
8200077efff 3572 1246 1592 1962 4964 2632 1316 9621 1316 2449 1684 2006 2430 4260 4714 3340 3950 1133 2207 8314 900 300 600
3fefff 489 65 130 431 31 1464 732 5059 2897 366 260 158 266 532 906 1180 2900 247 82 5021 632
400203fdeff 615495 43129 86258 172516 375258 397987 234753 951028 277678 110279 57203 515163 228812 457624 400085 141425 139812 106472 244662 973123 71519 71519
800007fefff 33770 8032 11798 18408 35018 50036 25018 43225 12509 65054 15064 18362 17816 40320 53746 27420 37024 4497 29231 13710 75806 4266 4266
800487ffdff 1146704 243131 315687 265891 199921 345845 198826 116682 509038 238417 212006 461905 400237 116187 551221 93495 98060 299108 29726 77216 1240981 170575 17269 34538 222382
800203feeff 12 2 4 5 11 9 6 19 4 5 4 6 9 11 5 4 5 2 12 19 3 3
840007ff7ff 261365 116383 118337 122245 104211 53896 69511 73326 36663 341997 70366 127354 132057 114429 140279 188623 58658 127986 121028 56320 301566 114429 38143 76286
2f4aaf 2 1 2 4 6 16 8 1 4 2 10 2 4 16
3d7ffd 2788 195 390 2344 780 390 2018 1144 416 195 488 732 1373 1952 976 652 2120 488 1879
2f7eff 767 118 236 118 59 543 59 1185 472 59 103 134 412 690 206 366 114 412 1179
2eefaf 8111 1252 2504 6368 13416 10232 684 4324 1905 2395 4464 8928 2264 4144 3824 9580 13197
3fbf7d 5627 1238 1068 534 267 1070 511 1965 267 639 2500 1250 266 713 176 352 1931 625 4095
2f5fff 2556 408 816 1632 6128 11848 5924 43143 10872 12824 4693 1432 716 5728 8692 24104 4423 17692 38057
2bedef 466 71 142 284 923 128 440 71 71 58 337 232 333 74 296 679 587
3ffd5f 114 19 38 76 38 19 19 19 2 27 66 8 106 4 99 4 11 4 11
3b5fff 296 43 104 208 52 104 1371 104 51 778 91 112 159 412 824 103 103 206 1283
2b6dff 190 20 40 80 812 243 26 440 40 40 122 48 488 161 184 638 290
23fd6f 1877 309 618 1236 595 881 618 526 97 271 1200 388 1934 137 2129 504
2a217d 23 12 2 21 24 4 6 11 51 29 1
3b7fff 612 74 188 94 4 47 171 47 1 376 42 24 282 192 102 118 96 44 96 702
36fdbf 2733 372 744 1488 396 55 2733 59 243 174 924 1263 696 129 1860 348 348 3081
1be87d 19 8 22 16 13 4 2 9 3 8 4 37 17 2
88040377fed 961 290 1614 950 844 528 1140 723 100 426 11 1086 1090 426 588 1086 807 1630 792 264 528
90027ff5ff 380 130 192 268 204 258 106 110 102 102 190 128 116 332 150 278 75 309 75 199 68 34 14 88
200026ff7ff 8480 2095 2982 4152 3764 1882 941 17384 2299 718 3319 2572 5021 1812 4540 7872 7436 1135 11925 5703 1208 604 1812
3f49ff 457 208 416 832 276 416 3678 2220 554 249 996 2272 498 498 2716 498 1330
3f49ff 383 196 392 784 1158 392 3126 2090 858 187 1644 1756 374 748 2764 374 1532
367fd1 1092 2596 549 522 824 1099 206 546 630 672 1428 357 714 357 2184
110027ffedf 8936 3465 4400 3740 4950 6435 1870 4070 1870 126 2719 5156 5564 2782 4900 1302 10995 1391 63 4738 2530 1265 1265 2530
3efdbf 1048 177 354 708 58 400 1048 368 159 96 89 686 384 82 716 192 1048 192 835
3f7dfd 8074 1020 2040 1290 645 4260 540 900 1155 424 2936 3694 1696 3021 594 680 4600 848 1431
3ffdbd 10302 1349 2698 1349 7428 2257 3139 1002 635 3792 4526 2540 554 2708 277 3883 5679 1270 3660
3dfd9d 296 66 132 21 14 9 33 5 129 96 20 233 10 5 10 10 53
ffdef 150 25 50 100 16 25 34 50 50 8 19 98 32 134 16 111 16 66
3dfd9d 190 44 88 12 2 1 22 2 86 58 8 162 4 2 5 4 28
3cffbf 14953 730 1460 3705 1476 24440 21576 14077 5118 369 4288 10184 9112 8576 16080 4020 8040 4020 23584
b00d 4 1 2 2 1 4
3efe1d 20483 4934 2164 7462 9868 541 685 9384 5480 1576 3152 3134 788 430 2740 18083
36fbb1 122 211 271 790 435 80 30 45 47 120 193 435 60 919 60
377fff 3384 330 660 1320 924 462 3069 368 160 231 396 184 1398 1472 736 2178 429 980 1315 2612
397ff9 20362 2116 35980 5900 3026 2950 2759 20040 2023 6200 8466 6916 21464 10732 2683 5366 33329
3fff3d 12872 3328 1664 832 6315 121 6656 832 432 5656 3456 1256 2512 1715 2776 628 1581 1728 10880
3f6f6f 466 216 432 19 864 748 4926 2728 295 434 184 559 1368 200 2352 342 684 4571
b00d 4 1 2 2 1 4
3defff 3756 64 128 7862 256 6292 5860 608 33707 17758 1681 1400 5092 5442 2800 9484 16168 2371 4742 30473
3ffebd 303 56 60 40 20 73 152 25 20 147 80 4 9 27 54 28 47 40 273
3fff7f 4699 92 184 368 1749 4112 3683 23786 12756 1358 663 488 3456 2652 313 6424 891 11644 1606 3212 21438
3d79f9 8641 1245 13512 2490 3663 7031 2188 1920 3876 2845 6435 5832 2608 8721 1304 5229
b00d 4 1 2 2 1 4
2f0fff 1045 220 440 214 202 880 5304 1760 338 2748 428 825 3300 430 1234 1620 6170
3effb9 345 660 258 300 1253 67 24 165 27 150 168 186 372 660 93 1059 84 273
357d7d 678 161 322 2318 601 966 4314 64 16 373 128 64 1481 2232 4400 730
3f66e9 664 1356 354 2991 792 1584 177 664 692 1750 391 636 596 80 3109
37fa3d 5235 1068 1472 2836 437 884 367 2264 1536 336 768 3889 944 472 236 1120
200026df6ff 16196 1850 2576 3466 3346 4280 63248 19619 33524 2140 2074 13396 1686 3586 36100 11809 14666 66928 1124 562 1686
2bfdbd 172 25 50 25 175 100 25 25 18 45 84 72 60 18 72 225 3
3b7f59 87 36 36 193 29 101 9 27 28 46 58 70 29 29 29 175
2b7dbf 729 41 82 164 1376 388 735 179 194 202 273 213 808 344 448 1403 197
3fced 1350 360 720 90 109 71 45 13 544 433 52 1350 26 327
3f68bf 645 147 294 147 1127 948 124 8 490 866 16 1716 8 196 4 128
3eeb15 509 230 827 96 460 31 248 496 147 166 4 92 124 814
37fcbd 2336 395 1120 560 987 1758 482 236 1233 472 614 756 285 938 496 378 2230
ae839 10 17 2 7 2 8 1 6 15 4
8804036eff9 1860 6527 2182 4089 3533 1662 3061 2954 402 1765 3538 2525 3530 2454 3720 2691 6047 2493 831 1662
80026bf5bf 3842 1342 1960 2834 2188 2672 1936 1762 1336 1921 1303 1086 3480 1704 4700 5150 528 724 362 1086
3faddf 711 109 218 109 957 1670 436 34 82 164 766 82 850 164 328 1126 164 682
3f6dff 4467 1072 2144 1072 2172 536 2782 4288 1401 658 323 3072 2368 1414 1536 1292 4349 646 5592
2fddff 1322 233 466 932 696 348 2204 1742 814 348 202 887 808 1572 738 104 208 2988 1598
3fdfff 86 23 46 92 380 98 109 86 20 216 46 18 45 72 144 36 325 36 234 18 274
2f6dff 1318 310 620 128 660 64 2523 1240 219 219 112 896 1792 352 315 448 2089 1297
3b2fff 1056 226 452 226 202 24 1131 12 594 1260 119 166 664 1328 327 322 332 2163
8084037ebdf 1157 920 716 920 12257 6608 2556 6028 3168 2977 3864 5888 2729 1170 1370 5304 3776 7252 3372 1124 2248
90026ff5ff 65 29 38 36 40 3 6 48 38 20 26 30 40 32 26 43 16 66 44 20 10 10 20
810126fffff 11277 2725 3800 3750 3800 2725 7325 5300 1946 3754 1600 960 3640 5602 7690 1650 3640 960 4120 8166 11574 1650 825 1650 1375 2750
810007fffff 11370 4265 6266 6980 4184 10784 2092 5640 11002 6271 704 1900 7105 4164 9352 5498 4032 2032 3982 6758 4767 19968 4164 1388 2776
3dfdbd 1483 300 150 75 464 600 150 150 69 562 552 44 207 138 276 798 138 588
30fdbd 1664 15 1402 604 3024 1776 2064 1134 552 276 821 1366 2732 4832 1104
37ff7d 1500 500 1000 500 2966 1500 375 250 1000 246 270 484 698 1690 78 349 2318 2474 984
2ab5ef 6 1 2 3 1 1 1 1 1 3 2 2 5 4 1
3f7dff 1172 160 320 69 144 138 116 571 160 160 40 672 300 150 75 398 10 1224 5 136
3bffff 8330 1017 2034 4068 4358 1064 22949 532 10449 13399 1283 2020 4919 4414 4040 7818 11596 3909 3909 3909 22949
37dffd 19887 4800 9600 17168 73100 24736 12329 26367 4292 29976 2000 13087 8000 17434 21781 8717 62950 64112 24174
800043ffeff 592 82 164 328 1575 560 280 1837 2044 846 308 510 308 616 615 712 712 133 1408 356 2630 96 96
3feebd 14 4 8 49 12 15 17 4 2 8 16 9 8 28 4 23 4 21
376ef7 2783 1237 2474 8025 5992 2210 19075 6906 5078 1340 206 10705 4316 8426 6559 2158 20070
37fe9d 3649 728 1456 283 1248 48 988 153 1544 1224 612 2495 440 268 540 220 904
3f66ff 282 30 60 375 120 114 8 232 155 73 252 63 126 252 196 56 63 441
800483efdfd 20245 2797 15154 5594 4460 3811 3094 9378 4147 3193 11816 8825 1080 6386 2377 4754 1530 9282 19437 785 2377 3162
800027bfeff 45889 16535 18746 16006 24301 40158 20079 144330 168682 32922 8767 20587 14324 56554 25245 56994 67257 99802 25150 152968 14324 7162 21486
37ea39 18 24 11 10 1 4 15 4 8 4 24 2 1 2
35fdfd 7029 1875 7158 4636 2318 11282 1159 2114 5353 2072 1036 2046 3056 6112 5539 1528 14850 6685
2a95ff 248 53 106 212 176 1536 352 918 88 176 195 968 578 1936 188
40146fefdf 895 232 436 232 1451 732 450 80 328 352 371 320 556 371 1136 488 258 1004 684 28 28 28 84
35effd 2450 351 2066 1282 114 4398 1063 1006 2980 280 484 1715 1836 1256 3188 1594 797 5120
40027ff5df 15308 7809 8171 8375 10127 3958 7474 6053 1979 6775 8171 7967 6623 13654 4400 2200 11769 664 7031 7447 520 7967
880182fdfff 1025 138 276 552 328 2085 896 565 93 433 396 230 657 920 748 193 980 542 1373 1144 104 52 52 104
40026ff6ef 10660 3015 4778 7678 1763 6432 5582 5760 3216 4775 4122 1878 2191 3984 6733 2645 10342 12214 1252 626 1878
820447fff7f 11220 4125 3506 4644 5822 2583 7528 8212 5782 868 1188 5907 4744 7120 3640 5889 3352 1888 2148 5882 12532 4744 278 556 934 4644
37cd7d 962 538 916 3506 1294 1869 232 1795 424 440 456 1694 847 3326 2948 977
35ed7d 1416 389 1724 778 140 70 631 133 192 835 268 768 344 701 771 1402
3bfeff 3008 48 96 192 160 1984 992 3472 3808 272 452 790 2263 1263 1128 993 2249 762 396 3736
880042fdfff 526568 91218 182436 364872 1174699 453402 447130 317135 19468 342044 177508 106542 328808 426168 108927 551074 657792 374953 685592 856624 276342 92114 184228
2bfdef 28013 3862 7724 15448 2883 4218 8972 2496 2109 557 14842 8752 2228 28004 1123 2662 13356 4201
3feefd 19300 8130 4065 25013 16260 2016 6962 5794 504 2784 8386 9778 2784 11136 13988 6994 11940 3414 16840
3bff7d 9365 2492 2424 3797 1382 4644 6018 6884 606 967 1970 3936 5902 2827 3686 3436 970 1968 11950
3bdfff 525159 41176 82352 164704 265736 418184 209092 450976 104546 570632 120316 50966 433017 203864 407728 382439 239873 275882 144036 815068
3ff9bd 5491 1084 5002 3950 2409 1654 439 891 1258 2258 646 1782 2917 2612 1306 3399 653 2307
8804037bbff 602 33 170 860 340 338 98 206 412 339 192 289 368 384 386 362 436 303 678 255 85 170
ad8027ff7ff 2152 1080 1080 1076 1068 962 754 876 299 263 326 1072 1080 1084 1084 1182 1178 640 1163 443 1010 1006 86 74 66 148 144 414 246
3fffff 432 18 60 252 126 63 432 126 63 432 72 88 378 28 176 6 319 44 318 7 44 668
33ffff 208 32 64 128 64 32 248 32 16 31 48 24 164 36 48 60 180 24 15 352
31ffff 8360 1200 2400 4800 2560 1280 8020 640 320 1888 1240 507 5733 920 2028 3136 6272 1568 12544
37dfff 66310 4494 8988 17976 50964 25482 12741 111089 12741 47179 10470 6734 55082 26936 53872 52662 32218 13468 24032 103430
c00483fddff 4712 497 1097 2194 2287 2665 2776 1884 4938 1027 450 3662 1800 3511 2775 992 2820 234 1048 6785 496 992 1399 89
800027ff7ff 11630 3692 5234 7243 5549 6331 6776 3388 1694 21354 2009 5006 5082 3225 8937 6385 7656 5702 12044 1914 18949 2150 1075 3225
3f757f 64 4 8 16 52 32 15 30 15 12 48 24 12 75 5 5 12 43
100137ff7ff 3089564 308028 593176 1172624 1066364 694060 5068569 1132234 324950 1152451 429066 641730 2162686 13728 1278884 2181100 1236281 4981226 639442 319721 1576288 18304 4576 9152 321756 353788
27ff7f 290 40 80 160 80 40 220 100 120 80 42 173 119 84 49 173 42 304 224
3f5b91 39 256 113 64 128 6 33 136 32 47 34 60 12 240
3fdff1 277 1320 149 409 730 140 239 330 42 235 168 336 344 520 172 1040 84 653
3fddff 10446 1298 2596 5192 50452 10384 5192 30024 20768 15295 2996 6152 11984 23968 3316 7172 14344 57376 5992 18347
a00243f7eff 1057 199 398 796 1592 1098 1013 2795 1418 488 398 684 224 1144 928 1384 398 1848 970 2876 340 928 472 796
8110a7effff 1479774 262318 454236 603074 397444 770076 198722 99361 991002 697168 111947 69282 625774 731364 443962 947268 326490 479837 287318 672356 1481471 70400 35200 491642 2152 199798 399596
88044777fff 36396 13506 14099 15285 34270 22543 954 8778 12182 15897 6072 3036 15024 17743 25057 14099 49740 12268 10523 32492 12913 8027 1659 13821 8778
800043bdfff 19253 88 176 352 82169 23439 37027 8072 4036 59151 14453 12213 6952 48852 8539 1691 29071 34092 21023 85783 1691 1691
9000a7fffff 637948 163905 258218 412048 347710 858686 496719 75390 176907 302285 79953 6628 265533 284730 117644 489642 161356 338723 1070738 257815 217361 599599 69592 34796 260323 187804 176907
3d7df9 2654 388 3448 970 776 2134 238 582 694 944 1016 2388 1194 597 2775 597 985
35ffd1 12 7 40 11 16 22 4 4 12 4 8 7 20 10 5 42
1400265ff5f 43549 18410 22476 23436 29601 27766 16076 21742 13883 563 13066 25854 23768 18397 51668 59688 23935 14344 7172 5854 15662
3fdf6f 2917 227 2188 4376 21294 11064 2337 3571 2766 2232 2192 5460 10382 1076 2152 16420 1076 538 9212
140027fffff 79002 18814 26420 36028 12606 6553 24336 13933 12168 26900 12168 2146 23578 45672 25396 20862 54809 18544 32477 9272 4636 31536 11208 5604 10724 6088
3ddf2f 1196 254 1116 2232 13455 4060 6320 279 492 1058 3248 6496 1479 2436 1624 1624 10455
3fffd1 730 3256 516 5700 1832 1425 2239 284 598 152 832 1512 912 992 1984 496 4269 3667
800403fdfff 7150 495 990 1980 24796 3960 5952 3110 22093 7676 7157 2662 3993 10648 6844 5324 268 14720 4263 11996 24641 268 268
800107ff7ff 95316 17053 24556 39562 34004 22692 116508 11346 5673 49678 30025 27335 60478 9550 45120 59760 41972 3860 30995 16870 150473 9550 11380 20930
277f71 209 1526 407 814 154 308 209 71 224 86 754 377 22 1422 671
2a0380 4 1 2 2 1 4
a00043fddff 365236 49522 99044 198088 838302 271416 368550 261462 95558 104518 63580 252134 254320 69966 440688 251534 156957 646951 156957 358609 124760 62380 62380
3fef70 2166 1272 2544 12077 5926 383 668 668 1336 502 64 3004 5944 585 1502 10095
88054377fff 2323590 187680 375360 750720 2704532 1219002 1347428 958478 1865536 1504256 154992 437098 1065432 731964 1649808 1693766 1301392 1947194 1452836 3112084 282438 141219 1014060 479239 958478
9680b7ff7ff 739444 371694 371694 405888 401944 380801 463595 103636 55735 277729 101965 367750 371694 337500 409832 427031 301951 665252 178843 117289 496983 360104 18834 37668 9417 3770 18296 7540 340682 55735
3fdfff 1199 93 186 372 186 1939 384 192 2333 396 744 156 950 624 693 436 555 1110 476 1280 1744
3eff1f 5061 652 1304 2608 479 940 398 652 13 2712 1684 52 5411 228 456 256 626 656
3465fd 84 18 9 141 36 18 9 75 8 66 66 66 68 132
3feff7 295 180 360 3988 616 1024 2122 256 1022 45 139 556 1112 380 964 816 482 3476 278 1705
3bdfbf 7378 141 1948 3896 1948 21367 1176 11074 781 6608 1666 7237 3332 6664 6091 3332 1666 13521 12808
810447f77f7 6599 3429 4562 4213 4731 3503 1862 18086 2054 2687 3155 2311 4911 3695 4044 10101 2300 5726 15483 2296 1148 221 1467 2198
800027df7ff 12648 4357 6260 8839 6257 6930 4642 2321 19557 2354 2692 6324 4421 3681 11421 5584 14253 2983 6348 21842 2454 1227 3681
3fffa1 8286 12912 28184 9159 7046 11272 2432 8286 2432 4864 5246 7070 4046 8092 2023 18228 14140
3fefbd 1113 400 412 2087 580 130 1160 103 800 465 248 496 527 248 124 726 124 1967 1860
3bbdb5 69 37 196 109 330 263 74 62 69 25 76 56 238 28 400 124
3fff7f 65886 8741 17482 34964 36336 171321 37708 130343 75416 69928 18410 57145 18410 36820 55230 90135 34000 12770 45865 183460 95880
c40043bffdf 1398575 231284 462568 388108 2158453 89594 155564 218997 5906 787408 511127 205568 450596 557896 608405 467096 299518 193739 420276 2182236 269668 43980 87960 137728
800027fffff 300651 148943 194590 234236 287704 374817 207800 1311216 40783 327804 348452 14200 137508 103296 211744 209168 297226 230340 460680 115170 691557 1306107 103296 51648 154944
810006dffff 265214 103146 110891 117335 84301 74502 103364 51682 25841 192844 36808 13864 148204 95401 159903 178097 132226 100890 66113 271230 95401 9046 86355
3b97ff 158 13 26 52 26 229 54 50 25 148 100 145 156 47 290 93 30 120
3bdfd1 763 1824 4447 1808 1155 2461 475 309 454 1236 2062 410 993 3373 599 3497
3affff 3559 569 1138 2276 201 792 569 848 424 1116 1696 187 543 2260 748 3933 3977 480 212 848
34fffd 3130 880 3976 1558 779 1017 779 5171 884 2344 972 486 792 1098 2196 4154 7516 3304
3bdff7 76 28 56 260 130 826 520 65 93 168 28 20 120 252 504 60 967 215 56
3fffaf 5688 1032 2064 4128 5176 5672 2411 694 2584 528 3644 484 2112 3740 3380 1424 2848 712 3817 6760
a00243ffeff 169707 15326 30652 91233 43550 92404 69966 153317 58084 59978 46984 62253 45144 26709 105850 47528 67930 15421 97092 80044 189262 23764 47528 69966 1326
880027ff7ff 58000 16370 25694 40819 27161 34429 18649 13948 6974 73848 24371 29000 19676 10569 54477 19893 41385 22192 20966 23716 98389 7046 3523 7044 3525
80083fdf7f 164114 11269 22538 45076 30172 242181 59616 83748 42458 32206 13222 139623 52888 119334 55055 223848 26908 928 13454 88118 15268 15268
2effdf 6397 962 1924 3848 1299 573 1063 3104 2700 1552 303 1390 3742 1212 7003 5605 489 978 2700
37ef7d 2024 726 363 2698 2174 64 14 79 547 186 1112 2131 186 372 3704 186 93 719
3ebfb7 13327 1600 3200 2557 1018 4944 2036 7508 800 735 7328 3664 2181 2530 1396 5584 1832 11740
800482fddff 18327 366 3464 6928 4373 31682 2641 1775 11571 7536 3507 17186 8564 14401 6162 909 6423 3373 28138 1818 909 2727
8104477fff7 12050 5951 6793 2112 4456 1966 463 3814 2775 1788 404 5695 5109 10474 2616 576 10574 847 655 5218 5109 532 655 5833 463
8900277f7bf 19286 8885 11386 10301 7403 9279 1085 10708 6534 4774 9643 7142 12471 13199 5527 22848 3209 2050 13552 6384 3192 2895 5790 891
110083ffeff 196389 30017 60034 108090 120944 316770 223849 88248 251504 30236 11718 71184 106906 35414 118672 130062 71314 480399 59336 29668 311408 35934 11978 23956
2f03a0 16 60 19 25 8 32 4 16 60
3addff 194 35 70 140 86 560 172 340 43 43 10 149 40 428 160 715 80 101
3eefe0 224 80 40 267 225 10 18 18 36 36 108 180 27 54 369
800083bffff 210782 30144 60288 120576 57734 317365 98632 49316 8947 257178 103304 9322 105692 84268 18644 202062 103577 62844 248231 31422 448204 16836 16836
8804037ffff 12659 1595 3190 6380 3501 14927 5104 9294 19480 11225 361 721 5711 6074 1442 10701 5567 6740 14940 12117 23703 11570 2276 9294
90227ff7ff 4440 2080 2440 2562 2272 2912 542 598 2020 1638 234 2220 1860 2318 2852 1632 3226 2038 1084 542 3966 1720 365 130 233 1982
35fe9d 2201 494 988 99 233 21 374 53 1018 636 212 1877 106 127 127 254
3fff9f 19271 2125 4250 8500 2663 13284 6044 3321 8767 2071 10933 8284 4142 19555 240 2000 4000 1000 10365 5635
364f71 11 22 608 304 1140 54 152 11 44 350 486 1140 260
8000277f7ff 10168 2621 3598 4730 3412 1706 853 18923 853 4450 915 3435 5756 2466 6048 6342 10216 1512 2931 13523 1644 822 2466
3eff7d 10681 1456 2748 8392 4040 2098 4196 4698 687 893 4760 3572 2384 4768 11270 468 468 1786 8627
37b7ff 264 38 76 152 40 785 8 3094 1530 4 42 132 94 264 605 1646 66 2480 746
1587b0 1 4 1 2 1 2 1 2 3 5
3fb7ff 50728 3609 7218 14436 17542 23576 118682 29610 62829 6976 31475 5665 41454 11330 35780 30106 17890 8945 104032 111479
800487ffdff 952382 239562 278843 357405 344119 355866 260076 184800 530413 84109 41032 347034 525035 364409 452755 121772 137522 275044 42571 212798 1067603 200281 54762 109524 364567
3e7dfd 720 132 264 132 66 181 66 411 66 34 282 272 136 115 330 15 324 530
200243f5fff 14963 2788 5576 11152 59488 30614 15331 106230 1596 4882 16713 3 12172 12 23002 62013 5932 23872 117986 24341 24 48 72
810027ff7df 356712 129120 165600 145920 152880 176640 88320 44160 413306 95040 115800 204432 185280 138960 238560 93336 76733 269079 23334 422184 92640 46320 46320 92640
3f7fbd 24017 5923 3454 1727 3095 6330 985 11846 1727 802 10876 6416 1956 3324 5612 4692 2968 3208 19250
3ffff9 5689 3180 1736 868 4748 292 2196 4110 795 465 3364 1860 356 1140 3472 732 1108 4352 930 5835
840007f7fdf 10506 726 1094 1830 6024 10984 5000 54251 29406 2751 1182 770 8186 5086 1084 14856 29692 3719 7438 50559 358 338 20
a00103fedff 571 300 600 300 1687 1200 5642 2068 1436 1436 381 110 1116 381 1304 2000 735 5273 735 3205 332 166 166
35efff 525 10 20 10 633 40 1498 284 264 797 76 209 306 480 333 836 418 209 1366
40027ffddf 1339 520 654 729 804 316 828 367 367 15 446 744 639 684 1488 326 163 1042 163 214 386 193 579
b00d 4 1 2 2 1 4
3eff1f 19133 1504 4962 9924 715 8880 2328 2220 33 9804 5838 132 19951 1872 1872 3744 936 5484
2a0380 4 1 2 2 1 4
8c05477efbf 160899 33347 61755 33347 264077 93257 26674 53140 43384 7907 71816 60675 103178 71816 264209 53308 37410 20908 94467 4939 4939 4939 9964 18172 2203 4406
377ff7 612 57 114 228 72 1498 144 632 854 176 208 504 252 423 800 226 400 200 1374
8c0407dffbf 50114 22238 21255 19289 21121 5582 9835 45620 18634 8005 1118 22016 27963 27693 19693 48332 13001 12402 11418 38057 23221 1036 11693 2729 9835
a00027dfdff 1198 282 444 708 422 502 1788 1004 530 530 56 611 369 404 1106 598 344 2290 344 1286 120 60 90 90
37ffc1 21 80 16 16 42 4 2 3 16 8 4 40 4 20 10 72
b30107dfbff 4124087 1643664 1595364 1450023 1594851 1734940 3098156 2613280 2612776 2125117 131919 1745136 2295332 2268381 1569033 2748172 2241556 2427418 2520097 4645214 1691964 1212628 48741 48615 97482 48489 2661265
800243ffeff 766008 50654 101308 202616 254648 169306 112641 587074 98647 81992 62676 380986 271692 250704 117764 341950 180009 8450 72876 122455 615332 27988 55976 83964
37f7ff 1303 198 396 792 728 364 2267 664 364 364 281 1054 535 484 433 1444 207 163 720 2681
160160 2 1 4 1 2 4
37d7ef 60 17 80 160 646 60 2394 1292 30 260 89 92 184 496 1266 46 2394 432
37ffff 61061 9548 19096 38192 10880 27750 131741 44620 72808 13875 15323 10173 51436 10096 20500 30904 54558 5125 13404 144707 103991
3ff7b1 188 1440 720 2797 231 540 360 48 332 192 52 720 1344 13 2483 96 996
2b03a0 1 8 2 4 1 4 2 8
2a92e1 2 8 2 4 1 2 4 2 8 1
3eef6f 2176 725 1450 4068 5960 11195 53604 27978 1490 873 3492 1746 6258 13205 26410 2794 5588 48280
29fdef 308 17 81 162 16 40 89 8 8 4 160 80 16 300 16 137 16
2a0380 4 1 2 2 1 4
b00d 4 1 2 2 1 4
2a0380 4 1 2 2 1 4
326bb9 9 14 7 11 51 32 2 1 8 16 33 64 4
34ef3d 509 101 904 452 3066 1707 226 324 61 347 694 1920 614 3531 122
100123fbf7f 322316 34495 68990 127452 202494 157076 387188 149494 114802 137980 103104 114108 70609 152222 165676 23872 373024 13555 273701 412416 27110 111658 138768
210027fffff 38095 15924 20718 19176 22040 15594 7797 45902 20058 12562 4406 3380 18791 11130 35780 23072 21801 9400 6904 38746 11536 41732 11130 5565 5565 11130
810083fffff 255805 45031 90062 157939 165455 564195 84231 124410 315560 150274 22846 69263 115146 114469 211133 97972 129389 48986 423082 138844 91607 535917 66555 22185 44370
3fbfff 12492 1229 2458 2156 528 12408 1854 927 14304 3708 4916 1816 6298 3149 10780 2200 3451 6902 3024 12096 7264
801007fbfff 43798 6586 9926 6300 3150 36280 2674 18536 5348 7546 10114 9646 23104 7708 30070 3060 4532 9064 2266 12486 48322 3246 1623 4869
200103fffff 1520484 83664 167328 334656 383472 772808 3512956 1275175 787086 2165596 468602 306928 603312 526580 1227712 899696 571680 778748 376993 3029756 449848 2700574 182306 182306
3f7dff 10674 1502 3004 704 2252 1408 1314 5304 751 751 894 5894 2384 1192 596 4022 1192 7979 1192 2319
3ff9bd 1715 444 222 111 748 888 28 98 781 392 147 294 196 392 196 1190 196 274
8084037afff 23026 6196 7036 6196 6961 6196 38269 19428 47356 22788 5564 9438 19384 14793 31308 14793 25760 18236 55304 16068 5356 10712
88844777fff 16059 4983 4632 3930 8209 5267 1374 3168 7193 4759 1374 2562 8595 5415 6380 4774 12177 5872 4520 10653 3750 2593 1577 1584 3168 3168
810227ffeff 443958 159840 206330 207398 163474 96080 62383 294378 232824 12023 12550 190442 194476 255462 276422 41996 155773 62912 3912 219948 464795 113350 56675 28686 35237 163474
808403fbfff 87641 14350 15872 21178 10589 73960 13656 44572 119016 50660 14480 16771 56520 12828 43485 19886 79544 54256 18716 39956 124012 38484 12828 25656
8205037ffff 830282 76110 152220 304440 170594 182669 758721 383712 824016 487632 89729 21302 310413 422457 85208 480890 568921 293277 558292 397780 1121585 76110 279792 118634 237268
910127ffb7f 10585 2634 3752 4112 3970 2743 8312 4908 4799 954 4175 4618 6928 1516 4467 1102 1308 5520 3878 11349 1516 758 1516 1118 436 2236
8104037dfff 17146 3068 6136 9124 6136 3068 35622 7230 13900 12949 1034 2798 11280 14340 18476 11280 2798 16614 11455 26372 9444 3148 6296
a10027dffff 5246 2756 3542 3158 3782 42 292 3082 1008 4752 1008 98 2392 1970 4318 2730 1386 714 4804 2336 7920 1970 985 971 42 1942
a00247f7fff 133105 34940 40135 50525 16104 40490 28511 98609 29344 64273 1041 8308 45723 73879 62977 28687 46640 11303 80744 53393 125423 29745 8266 16532 10734 43809
8804037dfff 14557 1893 3786 7572 3786 31520 12668 7364 14664 11805 1310 3834 8830 15336 16232 3834 10144 16118 11741 24856 11046 3682 7364
8400277ffbf 466830 124989 173738 233116 195157 70068 85415 153782 170830 27786 6511 164364 247206 140404 125123 373486 158974 100806 71722 313115 76240 38120 71722 42638
200243fbeff 2127327 160028 416356 273600 72156 132768 98614 247964 1137830 108407 143923 1151384 575692 176176 96736 96782 64644 231428 287846 1950439 32230 64460 96690
8804037efff 30101 2594 5188 2594 48135 24728 5788 9637 16490 19210 696 8083 19424 20437 8884 17980 20658 20076 13287 36332 9747 3249 6498
8104077fff7 60 23 25 17 23 23 21 34 31 6 6 31 21 34 23 23 17 25 23 60 21 12 12 21
df95a77f7ff 8190444 3428814 3485383 3366299 2536394 2177440 2306984 2367711 4381640 3371587 488498 4095222 4038653 3604467 4196204 4001888 2601166 3667899 3017805 6877890 3288654 19752 4938 9876 1436104 722990 83591 379652 262095 167182 1210017 144538 72269 3162970
3baf4f 60 13 26 3 221 3 120 4 15 60 15 120 15 15 30 180
3eff7f 51610 5944 11888 23776 28836 14418 12619 158963 96608 14566 15400 32458 28608 30800 49516 12379 68232 12379 24758 144698
3fffed 57 38 76 394 38 19 185 216 19 50 57 12 128 158 32 86 48 32 64 375
3ff77d 124 202 404 202 2544 1428 5207 2856 101 638 312 1204 580 558 1612 2020 147 588 5409
3eff7d 5186 981 1180 260 130 23 2797 2802 295 389 2260 1556 852 979 426 1180 378 778 4856
3ffff7 18016 1712 5708 4388 2194 10747 8776 1097 11416 428 1060 8964 6116 3268 1856 8246 1915 928 8461 2120 21548
990027effff 131093 26503 43056 70192 39909 145560 242094 120052 1252508 681202 67997 20547 84043 9950 98108 141569 344190 694756 91520 177070 1158413 9950 4975 995 1990 3980 7960
3b2b5d 282 88 44 128 559 11 178 22 172 344 43 271 86 352
3ffdff 892 129 258 516 624 312 1562 1324 414 414 154 435 174 616 716 816 358 358 1892 358 568
a90027ffd7f 11824 6129 7044 5628 7944 10743 3732 3732 3732 376 5319 5214 9964 4064 2737 16282 2737 5539 2737 5539 5214 1131 2115 1410 1410 1410
a00127ffdff 14983 2137 3370 5384 3370 2137 7157 5930 1843 3031 950 4070 8730 5156 904 4070 950 3369 13634 3369 4140 904 452 904 1130 1130
810207f7fff 30082 3222 17592 25626 14842 36128 18179 65775 57034 29017 3363 16648 26860 5500 42854 15786 36321 12449 27514 17815 99113 5500 6674 4058 8116
a90187ffdff 38738 7917 12754 20660 12250 85671 39096 23868 10530 10282 10530 20291 3080 46968 25028 5265 23284 13362 62356 13610 37992 3080 2072 1036 1768 884 1520 2016
40027ffdff 11538 2874 4064 5602 3457 595 2378 4833 2380 2380 369 3659 6320 4002 3685 9971 2422 1210 6043 1210 1210 1684 842 2526
800007effff 22205 10100 10600 11600 5800 2900 4112 2900 21603 13600 1700 1002 11103 9600 13608 8016 6804 11629 4850 11604 28904 9600 9600
3fedff 4 1 2 1 6 4 2 2 1 1 1 2 2 1 4 2 1 6 1 4
a40007ff77f 18400 8566 8876 9496 9076 6834 7952 3246 9160 3246 9086 9004 8256 9916 11802 6072 4583 6195 4241 15697 8256 2752 3094 2410
820427fffff 160190 57923 71657 78018 61500 63774 37470 24318 99816 90078 5627 1972 68111 76373 73184 98480 93054 11166 55026 20472 78414 174119 44189 21107 11166 12688 63774
3fdfff 23 2 18 36 18 109 18 9 54 24 12 14 21 28 56 7 14 77 14 7 85
900027ff7ff 16988 6671 8243 10704 8840 10326 8092 2007 3634 7910 3346 8492 6924 5782 12568 7358 4753 21694 5496 2892 10802 5099 683 2148 3634
8404a7fffff 107083 34981 45874 55616 43200 58984 44426 29369 134867 69075 9450 8884 53364 51710 53900 85800 40900 66490 58836 5516 62100 145425 24088 12044 7156 14312 19200 38400
900307fffff 37739 9000 11643 16929 12182 11631 39946 19591 11872 9421 353 2097 17162 20031 10551 25870 20475 6950 18673 18426 15149 24923 6357 11080 371 5936 11872
3ff7ff 424 21 42 84 12444 6222 41616 24804 3111 5049 3855 1076 673 5687 10701 23139 1554 529 42572 2152 9589
3fffff 4039 411 822 1644 1096 548 5018 3468 1096 1027 367 547 1403 2772 1094 1712 2330 428 856 4324 547 3523
a50207dfbff 6487978 2253065 2471163 2866136 2333724 2290714 1541180 4073080 4037120 3000363 246752 3107497 2915631 3063198 3892052 3883478 1034240 3087096 2771351 7353228 2034967 626754 41223 164892 82446 2373160
820203fb7ff 169464 25756 51512 103024 66816 61590 58307 191753 109216 109953 2948 70286 73422 139232 119746 94924 36356 97128 75406 243839 55024 1340 53684
900027ff7ff 37 19 20 20 24 13 17 4 14 19 4 16 20 20 16 12 10 36 14 13 34 18 2 8 12
""",
    12: """
d758df 515 49 98 49 515 1144 24 268 176 290 176 580 176 316 316 632
addc5f 60 15 30 15 103 17 32 60 11 34 53 31 47 15 47 94
dd0f78 8 18 3 14 56 9 26 36 6 29 12 20 23 80
faafef 1433 119 238 476 2269 238 651 238 119 4131 952 1314 1136 657 1117 2272 1456 284 2628
85d81d 6 2 1 9 4 2 2 4 2 4 8
857845 5 1 3 2 1 2 1 2 1 4
f57ff5 18835 6536 17826 3268 6559 2092 1046 6932 916 13072 9091 11836 5808 5482 9099 3898 1988 7952 21928
ff2ebd 68 72 1016 508 1308 654 654 652 144 140 280 560 67 67 67 67 2456 1372
f60c60 3 1 5 2 1 1 2 2 1 4
f72f6f 865 129 258 516 3630 1032 757 516 6029 2064 736 2746 368 1472 2045 2944 1097 4388
f69df1 37 144 30 60 8 156 324 120 37 148 44 78 90 112 74 296
f5fdef 28888 4512 9024 18048 7208 9904 4952 13863 47321 19808 1028 15124 8224 4112 30944 8292 16515 16584 12541 50164
dc4dfd 252 122 61 231 284 144 72 958 72 288 170 212 424 250 428 1000
ffd6f5 1850 855 1570 10224 3140 2556 2869 1710 108 887 2174 1620 3240 810 8076 810 3997 432 2620
ffbdef 2163 50 694 1388 1520 8744 3040 2186 2506 613 175 1344 700 1400 1456 2912 728 7474 728 3474 2513
dd9d77 781 209 418 2287 398 276 1372 273 836 572 1123 746 928 56 112 329 2984
800251bfdbbf 26777 5199 9830 5199 44247 3486 576 672 5386 16804 11504 10642 17470 11504 1526 11176 768 2208 2506 48872 568 568 384 768 2288
ffd5e9 36 296 324 1580 648 395 605 152 116 232 312 248 496 124 1491 76 261 376
df6fff 598 94 188 376 154 214 240 120 1121 120 333 480 256 248 598 300 334 368 299 439 1196
dbbfef 583 56 112 224 1670 112 10 811 56 150 448 94 433 376 752 318 753 140 94 1272
eeeded 518 34 68 393 2822 151 6744 5576 136 736 184 1352 1813 2520 2859 1306 1260 4412
800089eeffff 286904 69040 72712 47372 363440 625156 365276 3343661 312578 156289 1961878 941468 134348 83516 65368 635444 893336 1583224 607221 1582255 223334 2737728 65368 32684 105396 203448
917905 5 1 3 2 1 2 1 2 1 4
be4df1 23 14 7 55 7 57 73 28 23 21 27 31 19 35 108
ffffdf 123494 6593 13186 26372 26392 137312 26044 13022 6511 97322 52784 9876 27990 79035 39504 46104 32296 32520 20408 72861 28154 10204 130080
cebcbd 626 131 262 131 305 1497 30 524 146 611 322 408 644 269 30 1076
800020fbbbff 273471 17266 34768 69536 41404 422208 74364 37182 18591 116374 112528 25822 230619 102816 192360 98900 28657 57314 11812 47248 422144 13272 13272
800020fbbdff 408482 28444 56888 113776 75472 620704 76104 38052 146069 38432 153216 40660 339378 162640 288112 131648 30862 61724 15431 84256 600928 37168 37168
f5ffdf 601 138 276 90 1517 290 45 245 45 1019 552 561 298 396 494 441 198 198 582 198 1452
fdfddf 1875 300 600 300 2775 1294 150 1348 16 1200 779 80 716 1352 1559 358 526 680 16 676 3116
800400dfffbf 504572 54716 109432 218864 74264 725657 693386 148528 81064 162103 269856 47424 252868 244412 94848 458312 212393 278788 117978 235956 303395 796068 13600 13600
800410ffffff 3476 435 870 1740 11694 870 435 3476 4004 2646 10034 5014 2202 3041 2202 4404 1146 2202 3041 2202 3880 1650 3146 15578 418 1288 1706
800001f7dbff 19774 8560 15662 2980 93794 1490 77693 1490 745 35024 28408 27256 21602 41746 17764 35556 10801 18627 15652 20862 75754 1458 1458
dfbfb9 666 1336 668 2212 1087 1229 356 291 667 444 222 218 436 872 18 37 3451 1705 1109
d7dd5f 30 5 10 5 50 44 12 2 20 13 12 24 16 19 18 12 12 52
800001dfd95f 36459 6580 13048 6524 67253 58554 12820 25872 17347 15172 30232 15325 27568 4806 13784 22008 13784 67084 112 112
800001ffdedf 472179 88188 166432 83216 799613 696268 8098 349132 16196 312976 202983 190952 371960 153485 367564 54496 145838 291676 211392 170132 831820 9944 9944
ff7f7f 3964 526 2331 4136 5360 2680 12568 3142 3442 1310 4662 704 970 485 1236 2472 4944 1236 7058 12718 9482 2816
800400dfffef 231116 13212 26424 52848 253674 34924 348065 69848 37936 174575 127648 41504 115104 144304 83008 188704 34026 173504 49873 89764 96383 354096 6024 6024
800001f9dfff 10402 2990 4952 2476 20080 2966 1483 7558 1483 15606 3456 7848 4878 3946 6864 6794 6075 8048 6075 17436 21184 1028 1028
de0ef5 12 21 21 79 30 280 158 15 42 56 161 14 56 308 63
f6def0 42 742 259 280 1435 49 196 30 42 84 138 383 724 69 1295 238
ff9df7 859 416 832 1293 9196 4598 1734 17109 1283 1664 443 308 153 20 3498 9870 877 3488 18555 1772
800080ffdeff 355 80 160 80 517 198 134 634 141 105 250 141 134 198 105 80 160 250 80 355 517 634 70 70
800401ffffdf 16240 3126 2684 1800 1816 506 25813 7448 4386 13307 8680 1332 4674 10676 8896 4448 8064 8614 3141 7116 726 4875 23244 3568 1324 4892
800480dffffd 6702 1000 2000 1000 9182 4000 26003 7468 5000 15485 9340 2500 6702 1500 5000 7956 5226 10904 4647 6984 6033 29728 532 2532 3064
fb9f74 357 1496 1360 796 6561 3658 398 714 288 913 226 1312 3420 469 25 6703 1984
d5bf75 76 72 395 80 354 124 160 124 144 123 25 132 191 142 204 364 348
200100f7ffff 27315 2113 4226 8452 3751 26371 7502 4613 14849 11556 1665 1217 1792 8432 14978 7168 11488 4526 6606 7834 32304 3584 14918 1724 1724
b00040ffbf7f 312388 106700 213400 426800 1283208 890108 3240164 611693 632179 804464 513848 72448 133240 289792 481312 860272 927152 578328 1783745 2530815 194032 1183816 497008 296384 102352 98272
ffdfff 380 380 28040 14020 194079 29861 274024 45702 22851 91592 91404 56080 71240 43960 87920 48179 56421 66720 33102 9783 65688 222920 142480
d7befd 19 8 4 32 8 44 12 24 4 16 10 1 16 12 12 8 32 40 40
ffdfff 8039 2984 5968 2984 35609 4096 46998 5208 10152 25280 3562 11936 11347 7612 15224 9789 9312 6718 11648 13984 5824 39874 31484
200080ff6eff 152408 7518 15036 30072 37508 216648 121384 418260 139137 204411 67498 11318 133572 22636 45272 90544 128848 58332 102205 442791 374362 26120 26120
800410d7ffff 136135 10587 21174 42348 196411 53932 66513 390703 133026 87687 273193 150592 70934 121783 68767 147800 63635 172632 191756 132434 95420 497140 30764 42348 73112
ddffef 325208 43043 86086 172172 19136 10731 114734 21462 4832 6226 42924 5762 171247 105156 23048 336732 39065 45524 19414 32606 68000
820001f6dfff 76534 26056 36724 18362 87264 44218 21290 10645 30017 10645 89339 44310 29686 36180 58610 56758 48570 29198 59322 29198 147882 15388 1638 13750
cfdfdf 2447 2084 4998 2499 24301 22644 11322 82416 45288 5661 9996 6457 5264 12563 3975 14694 23698 47396 85969 13640
600080fffaff 369170 37902 75804 151608 218610 244924 161803 608249 113874 141413 17365 195717 118186 69460 20734 82123 159635 166517 116853 318459 484239 374069 78682 74071 4611
820001feddff 214589 152968 201536 100768 365364 476271 713310 239184 1013336 967933 211856 308633 351412 616008 714583 463378 557760 314192 167736 231689 931724 104400 17584 86816
800001fefbff 94754 27213 34182 17091 46162 11076 20244 10122 5061 48160 27876 20400 31415 35970 20281 42504 9564 12028 24525 6546 16620 122088 20244 20244
a00090ffdaff 1196979 157196 314392 658514 1418427 1430206 869792 2863274 568399 617926 553219 486564 962270 1227619 353490 706980 673218 569172 1424935 913904 2223734 132844 309378 431364 10858
800401ffffff 114537 38805 46298 61284 44896 50987 55676 332542 111352 78124 143975 101600 8496 67236 31312 65296 94664 61350 134805 53322 124032 37051 107936 394576 31312 44896 76208
800400fbbfff 14758 1360 4392 8784 4392 66305 4392 9001 17568 12148 87000 21680 1672 13398 3344 57304 7953 7953 25124 40176 16280 78576 6728 6728
800400feffff 157380 10533 21066 42132 75112 84264 42132 503830 168528 124984 775320 174176 16490 24735 105622 65960 32980 419012 75666 236704 358988 136084 707216 81440 81440
800001f7ffff 3060 492 664 332 166 1626 166 83 675 83 1297 688 548 1364 976 268 1350 378 726 134 622 134 2832 320 320
800001eefdff 52812 12862 18108 9054 4527 40109 41829 10911 95010 74604 20984 16924 1106 29536 50350 14768 70756 36200 42864 35378 82928 7616 7616
800021fbfbff 219667 46408 66058 41528 29263 294744 67992 33996 16998 128452 61602 51323 44728 103966 119448 206515 43484 32986 65972 12496 49984 275806 26758 16998 43756
100040ffdfef 18500 1834 4625 24822 65772 204600 106768 38762 100400 16443 9250 7548 8161 16322 25096 50192 50832 37484 224010 12548 129391 30192 24776 24776
800480fbffff 109947 16219 32438 64876 19805 23391 13618 52662 42937 31509 178052 41867 6085 64101 23542 24340 122117 28389 14500 61845 71375 33404 177623 3845 20081 23926
800400dfffff 163562 19015 38030 76060 34352 17176 8588 229165 52264 42572 127596 38768 5136 66588 72823 20544 128040 132332 56235 32010 80460 37444 215536 32880 32880
800400f36faf 6834 1329 2658 5316 15261 7698 3798 2590 19434 4832 3417 2088 13014 3417 6834 12286 6706 21988 1382 1382
800440ff6f7f 231662 18824 37648 75296 42300 25802 140078 95114 69870 385296 91672 56787 156051 18569 75963 29048 125496 113574 173218 73260 391596 9304 44626 53930
800400ffffbf 339569 17647 35294 70588 35294 218543 59826 81350 59434 355104 87664 33670 80418 253310 89204 26870 53740 13435 87794 127166 127610 78412 388684 37518 37518
df6faf 17264 854 4345 8690 116 4813 232 116 376 464 8962 4811 16940 1644 2888 165 660 400 800
dfdfef 140 132 264 132 1450 972 486 3381 1812 243 528 300 308 852 620 154 784 2054 57 3811 600
100040fffdef 2865425 378792 757584 1515168 683836 2355888 1187328 498800 210273 283831 131309 1570216 785108 525236 265364 530728 700768 355536 2545156 93368 225013 3009123 180344 180344
debffd 420 104 208 368 104 1149 428 70 35 352 140 204 320 608 325 112 436 218 264 891
dbeff1 398 3214 218 3618 1642 70 35 342 140 795 397 794 532 1670 1318 659 966 2546
db6dbf 4088 310 1107 2214 160 180 570 33 60 66 2112 1179 4084 276 246 123 216 552
800001f57fff 16992 2824 3710 2120 1060 11784 530 265 3982 265 7790 3544 3408 9004 3694 10724 2002 3003 2842 2681 17508 1938 1938
fdffed 3096 774 1994 224 6428 3214 22111 12856 1607 1548 558 752 1012 1272 3490 4748 13128 1021 594 25045 2232
ef6aff 240 75 150 300 894 712 240 1488 530 360 110 55 394 788 76 152 214 1700 1500
800001edfdff 44558 9929 12130 15406 6114 31856 37364 18682 33052 68614 8804 16416 18213 7728 24366 53286 17724 27720 31074 8862 81120 7728 7728
800801fb7fff 873599 131293 197796 170248 60869 675872 265056 142700 71350 672975 20344 201222 236741 505565 64790 644809 18704 178062 356124 67439 269756 1141334 64790 32395 97185
200080ff7bdf 484016 76961 153922 178248 747360 380822 1178992 624164 226008 307844 198448 142712 71356 86976 173952 276548 278136 207014 1300528 834336 788331 137480 137480
800009fbffdf 153578 48325 53868 51879 30700 182804 61976 58998 29499 304413 62139 205 51690 96140 56677 73468 194707 30289 103334 120522 51058 260089 42782 13075 55857
40020ffbf7f 206219 16350 32700 65400 45972 321148 77712 26822 13411 122354 53644 22510 167359 90040 153536 58144 285280 384 28481 56578 23884 95536 26544 26544
f7ffef 161164 17364 34728 69456 7873 17364 21836 24690 12345 59702 49380 8291 67038 68471 33164 109203 16582 74404 11503 23006 12848 51392
a00090febfdf 21153 3844 7688 15376 28480 15944 64806 21041 12700 23064 3276 5386 11923 21544 20024 14889 15772 9024 55550 18460 44800 7688 10847 3159 15376
40011f7ffbf 45008 8664 16672 32688 107134 48704 24024 12986 6493 55184 25972 11072 25272 656 44944 7358 38816 87520 17154 34308 29800 86629 656 32032 32688
56fef 292 42 84 168 44 26 20 8 4 4 16 125 125 333 125
fbdff7 102 102 860 11136 5568 2784 7965 2784 20411 1716 1720 2026 1370 2740 3454 6908 1727 12446 1727 18698 4052
fe0afe 8 24 40 224 112 56 437 23 48 104 264 13 52 75 440 24
800020fdbfbf 585430 49016 98032 196064 137428 698880 86966 749679 173932 210436 147578 45062 491352 180248 459996 271056 111902 223804 55951 435220 858850 78792 78792
efdff7 191 76 152 4375 6628 2792 13683 1396 8881 355 304 647 762 1524 2401 4802 8842 2401 2401 13759 1294
e00120ff79ff 42405 5274 10548 14816 28881 19694 31068 24670 48961 17862 12021 15662 9448 16069 13862 18272 21510 2781 39704 43532 51318 9136 18272 15034 9140 3234
848001f7ffbf 57862 26636 27565 27565 24833 26684 10870 12824 6412 54734 18590 562 29774 26597 29813 31421 24106 47962 14380 21702 12240 56018 25707 1858 16791 7058
dddf7d 1514 498 5684 2470 1235 2805 10856 1235 2805 996 3302 1290 3744 4186 1872 3078 1122 1872 9632
800001fdddff 19874 2931 5564 45700 22850 11425 35610 11425 95127 38652 10532 27176 17468 34638 41504 17319 31241 10957 16738 20752 81897 298 298
dfffff 48498 6238 12476 24952 14402 7201 66722 28804 2724 1362 7390 5448 574 18612 23074 2296 36650 20741 8774 28452 14226 20254 52564
840010deff7f 249326 30553 61106 122212 358172 149696 61841 35084 17542 105834 52626 55282 130287 112250 142082 109634 366197 95658 56600 31692 144310 94728 77186 17542
f7d770 2708 1354 11485 2350 6912 677 88 88 1204 2320 6846 965 1182 1160 11457 176
7f8df7 60 60 120 1572 786 5382 3144 393 393 240 500 1000 3234 362 500 5609 448 497
fbdf77 32 32 64 2800 1400 11304 9106 5347 447 128 724 724 1948 3172 6732 2560 1586 1586 10180 1448
d00090ffdcff 10353 1365 2730 10994 10246 10950 8950 21160 3890 4574 5322 3666 6446 4998 6950 10882 1328 11968 5708 5770 22174 1686 6950 3018 4732 886
848009ffefbf 6318 2627 3046 2740 2434 407 2286 1196 598 5098 2232 2853 3046 3352 3046 2321 3566 466 1236 1846 1418 5832 2208 346 798 1596 160
808049dfffff 139416 25029 36006 42042 36006 25029 96026 36178 24164 12082 88474 22090 15634 55363 57442 92506 14052 55363 15634 79174 52706 23686 120982 14052 7026 14052 8892 26238
bffdef 161168 24664 49328 98656 34737 161168 69474 40292 36144 12887 4993 90839 40672 19972 49676 21930 43860 10965 155468 182216 67927
808049ffff7f 137026 46562 68392 79076 89994 57363 197548 43204 92200 96291 1220 16400 74064 24732 123308 65938 35346 45960 17673 118240 98752 69986 218477 24732 12366 24732 20610 41220
810001f7dfff 643776 148100 176716 464548 212360 126094 1542499 195018 97509 738842 137848 154292 256004 359156 638656 782340 504272 169621 439939 201394 63064 1223156 119484 39828 79656
d7dffd 430 297 3618 780 390 5791 1320 4682 1860 1662 594 1756 1029 2058 2360 2012 1029 1966 4842 4372
f7dffd 3901 2352 14368 8228 4114 26384 2088 1044 12590 4176 4704 4278 2544 5088 5898 15100 1272 4950 6596 26384 11839
d7ddf7 75 75 175 942 471 3527 1884 471 471 350 65 40 440 815 2131 110 4112 598 130
c10140ef7eff 891096 121457 242914 412312 323920 279724 683654 43984 221552 38852 235732 271312 410628 330362 277856 353692 7910 223184 133584 393988 1092681 213536 102536 21992 43984 250096
800089ffefdf 62336 19884 28552 40280 35936 26490 113273 38548 26728 46380 854 25116 28552 16824 44624 35560 22882 31332 11441 95136 37596 90198 11216 5608 14432 31256
c00020ffbfbf 1044779 101853 203706 407412 273809 1719002 196972 98486 1006509 295458 435926 95682 847244 382728 723736 418302 60633 298048 436977 172998 790478 1557086 140206 98486 41720
800110ffffff 77527 13060 26120 52240 208512 81681 24319 68502 177948 58925 31047 50944 32731 60496 28760 73404 17406 88261 26559 54402 55044 27201 185675 220886 22799 53760 76559
cfdffd 1657 936 9452 5831 28958 2210 1105 14084 22388 1734 1872 6353 3760 7520 8687 1354 7222 5757 33554 16020
800020d7fdbf 23933 1969 3938 13595 6908 38933 23031 3454 3454 7655 8359 6884 6721 6337 17862 1625 6422 31017 7986 33657 221 221
c56abf 2734 373 746 1492 118 132 33 66 264 1444 917 3042 66 99 390
c00020ffffff 4610 509 1018 301 1104 4320 983 626 313 3562 1138 1226 738 1845 1518 381 2904 312 543 654 1509 1086 4458 3762 924 114 810
800020d77dff 90011 7836 15672 23320 24553 122030 22182 71728 17822 11091 27740 22143 38820 21212 51893 4402 44786 120874 37679 92176 3604 3604
c00120ef7fbf 3069585 338474 676948 1186120 994073 2332906 893266 1675464 1244650 60079 903254 753253 1168358 809500 1132821 407354 1003368 1219258 1056262 2360991 3463654 802026 541882 893266 450642
808009fbefbf 33370 16277 19747 21017 19219 19637 6672 28204 13344 7051 1672 16549 13351 18477 22815 19073 6152 12304 3076 30143 44270 12807 4097 1573 15331
810001dfdf7f 5872 1336 2252 6480 10184 5022 8337 9929 2511 4099 3804 4952 3460 6640 7488 5402 3885 3319 3814 3814 17052 420 140 280
810001dbdd7f 167222 69376 99212 278233 441954 227567 500315 618855 129575 132524 233087 174781 323202 334237 236270 284579 232776 118135 727766 39540 13180 26360
800041f77fff 540136 94124 129109 187332 108466 59139 349264 39576 19788 246647 20013 130128 123466 231473 150212 211390 97644 35264 146083 80776 225460 621954 59139 9812 68951
800001dfdfff 348690 89638 151610 448220 698194 349097 511021 233809 948168 118521 237042 247888 343216 231004 434342 470136 305407 217171 162639 325278 752011 1140694 27666 27666
800420ffffff 346515 24966 49932 99864 96459 417944 167952 261006 211614 155760 864414 201897 48885 124962 245472 97770 201039 22936 365982 20906 256406 367034 185120 961811 24966 99906 124872
400290fbdfff 3829 496 992 2265 4263 3226 1691 7681 1691 12843 1409 1984 1814 1519 3038 4106 2815 3331 5162 3331 9998 7256 156 156 156 468
ffdefd 5972 2366 5680 3492 17988 8994 61775 32484 4497 4732 1384 2222 4444 7504 11776 36958 4047 7364 1320 65425 5536
f7deef 6464 404 808 6292 24929 11776 22856 59416 6554 1616 3036 3024 6048 9060 5976 18433 30818 2988 49588 12144
fdfbff 1227 199 398 1102 892 3120 1806 903 6332 492 796 440 258 330 402 880 1298 3745 386 1544 6224 1760
820009ffefdf 97215 50615 47178 37644 46004 25863 38501 36698 18349 110179 29554 40338 60314 56712 29284 39500 69456 42900 54222 21702 15906 107466 54052 2660 12870 43842
840460dffffd 1486448 618192 1236384 748436 4080249 1947862 957242 551786 281788 1890430 823434 715564 1486448 97372 1431128 1794171 367002 1992914 1665218 966783 792966 3312685 260488 130244 11790 134174 268348
fbd761 4 38 84 175 76 21 2 6 14 26 48 96 19 24 159 4
800009f7ffff 98263 19662 30788 48772 26110 17528 8031 26824 18592 9296 102293 24380 2231 37182 47724 21728 12998 66084 54867 28440 44076 20481 94728 8536 4268 12804
800080ffbeff 25500 3320 6640 19165 38733 34343 26754 62317 10788 31690 6552 7544 14636 24291 29417 19639 17550 15935 1604 53488 21728 59970 19165 19165
ffdefd 423 269 3480 653 1366 10249 2079 5975 4158 538 1673 981 1962 2251 2116 3251 1265 414 2217 8868 4192
ffdfff 6034 172 1748 9128 958 5712 24584 10466 2777 10943 2856 3496 2402 2056 4112 5822 4316 6576 2158 21113 1079 19632 9608
ffdfff 195186 27006 54012 243492 236910 138567 568958 40224 67017 310776 52594 108024 141094 79464 158928 176762 67719 55974 129936 192153 64968 463770 511998
800100ff6dff 826940 75557 151114 302228 186918 547445 557553 359518 1394677 406178 136796 208769 542614 417538 673593 643089 204296 247109 102148 476326 1429442 161483 161483
840410dfffff 3466707 505986 1011972 2023944 8363597 2558176 2774879 959847 1572309 975333 4447415 1243967 922546 2128675 90500 3509184 985377 3334804 4931792 4107004 2814649 1035790 6043811 1489712 378357 345775 1522294
1600d 4 1 2 2 1 4
800001f7ffff 43704 6456 9750 13466 15324 34758 17182 8591 21152 8591 50358 13176 12346 12042 16022 16840 39094 19318 22614 9659 29206 9659 55708 3162 3162
ff7fdd 1384 316 928 849 1540 770 4926 3080 385 632 447 414 207 381 609 1160 3181 458 580 5585 1788
400100ffbdff 1017873 122406 244812 489624 387755 849870 653340 366977 1343556 295582 325908 96313 799154 385252 770504 741854 315812 246372 331516 163493 745438 1501995 80614 80614
800001ffffff 337975 65132 88864 120892 124537 271746 256364 128182 354864 64091 241532 94928 99531 62204 152508 201412 344901 167478 182448 237126 97812 31539 91224 480924 41400 41400
c00241fffbff 308954 42790 72741 65780 64279 96166 77979 126996 108893 235593 75917 57576 122060 99367 19948 156875 82158 45789 90790 115517 11183 174956 299869 12839 19160 90790 66063 56726
800100ffffff 97 11 22 30 34 82 38 38 115 23 25 29 25 23 38 38 82 34 30 22 29 11 97 115 15 15
848009ffefff 17672 8456 9498 10021 9169 9267 5864 5825 5038 2519 20581 4604 8836 7794 8975 10873 9071 14374 8653 9362 4599 4101 21876 7414 1088 473 2557 5472
7652df 3 1 2 1 3 11 1 4 4 2 4 3 1 11 1
adca7f 207 71 142 71 618 16 8 284 79 136 284 127 238 16 508 187
fdef3d 64 137 274 740 370 2526 188 1292 297 224 23 320 448 78 1120 226 672 224 2553
3babef 683 80 160 320 2244 160 76 1223 640 160 603 312 1096 516 1073 82 2064
a1da17 21 4 8 41 16 2 9 8 16 9 36 14
a17c4f 135 4 28 14 8 72 9 9 74 28 2 20 137
f57d3f 1537 278 556 120 892 112 104 1370 199 213 1286 444 12 112 328 204 222 2347
f58eb8 93 32 108 74 54 58 8 15 30 60 4 4 198 116
be0be0 25 8 4 37 16 2 9 8 16 9 36 14
bf0d7f 197 197 394 788 394 3318 1576 8078 3152 394 2604 320 1280 4000 1222 4888 4174
be9df1 6 36 10 20 10 70 40 10 6 24 2 1 47 12 48 62
bddd6f 174 44 88 176 328 612 2365 1224 164 6 124 24 36 248 1259 246 984 2248
f5fd7f 7839 906 1812 2552 1276 638 1210 2082 5422 1729 2343 6034 1444 312 728 156 78 3964 722 9685
fbd7b5 296 132 232 1012 543 464 253 264 32 196 392 224 448 139 112 1061 64 528
7b9f61 28 680 1068 2841 1360 267 56 28 112 392 784 1568 325 392 2699
e27f7f 798 128 256 184 148 74 112 112 13 538 156 206 616 152 38 405 76 1026
bffcff 3422 705 1410 883 1424 712 356 1965 2820 794 518 931 1268 2231 476 294 1182 133 56 2072 5330
ffffff 29958 5442 10884 21768 13578 21714 32544 16272 118415 21852 43236 11343 730 8522 15264 2920 31418 22006 33928 53236 14979 42952 16964 104087
7f52df 18 10 20 10 3 92 40 7 24 16 5 40 16 48 8 35 8
a9c65f 150 68 136 66 599 336 67 272 82 356 263 544 285 164
ffbe7d 3118 1672 3344 4436 2218 11424 2781 8872 1867 640 2086 1280 3532 7690 2016 500 1766 1515 1766 16941
6f70df 57 12 24 12 27 48 12 17 20 8 7 60 4 60 12 4
ee56e6 1 2 3 1 14 1 8 1 4 1 8 1 1 2 12
2a62dd 56 6 82 50 44 3 3 30 58 70 33 53
fadfa9 48 148 4 4 22 39 81 14 20 46 40 20 20 40 34 20 120
a88009fffbbf 9068 3115 3920 3220 4900 3624 2380 3061 2380 2380 220 2255 5788 5500 1980 5744 1375 3125 1375 6186 1375 3125 2310 1155 1155 770 770 770
fdfe7f 412 79 158 316 158 79 412 158 220 124 40 266 27 160 293 40 332 80 238 80 560
f4f711 3 84 60 44 28 2 13 12 48 12 12 24 12 84
bd7b3d 652 132 66 16 28 356 11 33 46 362 112 46 4 40 52 355 277
f5fbdf 41123 4764 9528 5152 32525 20045 2576 17469 776 19056 12503 12344 11512 10680 33545 4213 4213 5340 8652 50012
d57dbf 9764 683 1366 2761 1164 7148 4156 582 582 2732 2439 4428 2214 6417 2606 1977 1101 9756
ebdef9 806 3550 448 176 224 51 275 1762 100 462 1716 462 924 132 231 231 462 2772
f87fdd 1841 285 142 142 144 72 344 3 1010 107 95 974 487 154 118 373 190 1699
f9eeb9 350 400 564 840 179 4283 2386 310 582 232 64 1164 291 2264 291 582 3842
ee60e9 205 589 270 380 285 242 397 27 54 430 434 27 118
a942f9 8 68 9 14 36 4 2 36 23 72 6 4
de7dff 3521 144 554 368 277 229 2032 180 154 531 508 138 1959 1014 138 276 3504 138 69 1262
edfbfd 84846 11424 44056 6546 20784 3273 107461 3273 26159 22848 25054 26480 21888 17296 62498 33042 8648 8648 26900 100216
fdbe79 143 98 54 446 138 27 276 27 9 134 18 276 86 66 43 50 43 484
ac05f 1 1 2 1 7 4 2 4 2 8
eb7c3d 687 112 316 56 84 284 93 39 344 192 40 144 96 96 96 585
bc059 26 66 19 12 26 8 13 32 44
dd7f81 108 303 52 52 158 13 40 36 32 24 160 11 80 26 277
20009fffbff 65580 21912 28336 33440 39776 2962 23702 654 39826 19888 19888 1576 19788 37792 29536 30256 75458 11314 35418 5657 41669 5657 1843 15488 7744 23232
ffbeff 499 82 164 328 164 1626 762 147 164 181 164 188 229 752 616 94 270 639 135 521 135 702
20009fffeff 9927 1909 2742 3870 2165 833 2204 2108 2204 1736 2204 475 2667 5952 3514 2833 5883 1488 4378 744 744 744 2480 1076 538 1614
f1feaf 122 17 76 152 712 16 212 374 19 84 91 28 196 364 98 98 98 643
d57d7f 502 54 108 88 362 68 191 44 44 216 142 204 102 266 347 24 24 568
f7fc39 1597 2180 446 108 493 545 227 454 916 440 462 8 576 116 378 231 1561
b5fbc9 527 254 200 100 50 324 76 66 197 264 22 68 132 241 33 508
800001dfff7f 68887 3730 7429 14827 17220 8610 111013 71969 4305 31727 30679 8833 19482 54539 17697 30100 42472 29831 35937 15050 15050 101405 31 31
ffbe7f 10341 861 1722 3444 26483 6888 12915 3444 5166 3444 2256 7224 9024 1823 12192 1790 14435 895 1754 895 22420
fffe6f 4760 196 1421 2842 924 1652 462 1883 462 110 2545 880 440 3182 1798 416 178 208 432 208 4205
bf7b7f 168 20 40 20 45 80 50 60 40 40 23 57 68 45 92 46 60 19 97 56
f9fe2d 2185 557 244 748 414 1123 61 161 1136 644 152 352 44 382 76 322 2063
d3af7d 1074 54 438 1136 568 450 1627 284 614 142 1128 486 972 816 243 486 2256
af7b7d 22553 3967 10570 13370 7322 6412 9658 3661 2285 2718 8501 7367 5436 14284 6233 3505 16824 14930
880200dedffd 25736 15047 41014 2676 26492 35088 21500 8554 8460 25729 2162 11622 27305 26900 11622 23244 27004 24158 15631 44972 10656 3552 7104
a20009ffebff 12456 5396 5812 6608 5704 4304 5406 1702 4138 2502 1802 6228 5812 5016 7512 7104 3202 5306 2087 8157 2787 2619 4980 36 1672 972 2372
f1fb7f 20601 1684 3368 12318 4992 2496 4105 16496 4035 3890 2791 14487 1639 5582 9525 1979 23392 2791 11799
fbfb7d 11450 2498 8106 10010 5005 11450 11914 4762 4519 2780 12096 928 5560 10192 307 4054 2548 18632 2780 9837
200009fbefff 69882 15166 26344 46706 26372 35584 17792 8896 64606 17476 19372 22082 34517 24187 5982 67040 18008 51208 4502 82928 9004 72902 3988 1994 5982
ff85be 172 516 1032 206 4518 2484 361 361 848 2418 426 436 424 4301 424 109 264
f6b67f 416 9 490 980 652 166 6235 1410 3122 308 571 1668 3336 417 748 662 834 4936
f7bdbf 888 111 222 444 4987 1486 2861 222 291 138 718 59 2872 235 838 684 5407 419 102 316
fe07d0 140 248 48 666 193 333 144 104 368 118 184 92 618
f8bef9 77 8 452 4 48 140 4 232 4 26 51 244 76 38 82 38 414
fe27ff 539 35 70 140 60 70 1138 776 388 3416 1808 504 692 376 1008 2016 252 504 3088
ebbfbd 2971 588 1176 588 5862 2598 294 147 1822 1539 629 2930 1340 2680 2430 670 1005 670 5231
fdbbff 1617 9 18 1268 6251 634 1136 2536 3927 951 634 252 1356 1732 791 1230 2460 1230 4139 615 5176
880200defffd 36230 10356 20712 37596 9543 94492 53068 23288 45716 37259 7230 20400 30600 4414 52060 51663 20400 29156 49510 36399 80888 34932 11644 23288
40009b7efbf 9942 3046 4696 7298 5352 6960 4824 2546 1608 4416 3480 4971 3321 2094 9244 3744 9508 14998 1872 4416 1396 698 2094
a5de5d 508 72 867 144 13 52 236 36 28 408 275 112 269 564 272
f7bfff 43692 6696 13392 26784 36496 18248 98565 9124 54174 5872 60424 11511 11384 25612 45536 39840 35156 33033 9982 36164 19920 128351
a47ced 1519 278 128 64 32 64 790 95 117 806 318 32 234 1463
a57dfd 13792 760 5502 2284 1902 755 3814 1520 3794 1331 902 3780 8350 2844 2667 6658 10253
fdff79 412 7001 670 2125 1340 1203 2372 3797 593 1385 967 1940 418 970 485 2495 1800 1660 900 6493
dddf3c 4759 170 37987 85 31646 23013 7954 9518 7044 2285 9822 12600 5488 8691 7560 39658 21984
100009fffbff 611520 53031 67490 77122 145140 300946 150473 927963 398894 217963 198677 43492 79433 474136 231826 96088 108866 586767 81857 289198 985775 48044 123737 38572 19286 57858
fdfd5f 1066 108 216 108 662 308 331 237 432 282 412 264 116 774 84 14 149 58 187 1128
fdf9df 72766 7784 15568 12644 51778 30156 9976 25889 31136 21370 25264 18348 11432 52022 6080 5716 28937 2858 190 85480
f12ffd 241 126 136 494 68 68 146 73 606 292 252 179 358 297 236 944 488
bf9fff 1068 928 1856 3712 6356 4146 19200 1936 4800 1146 10638 3929 140 560 1348 3916 7832 1958 12840 18488 12633
a20129ffffff 3322247 487247 749944 1163063 1097180 1169813 898444 604697 3553097 823242 450296 791588 192823 959845 1906882 1108117 1614592 1371367 2014882 1058395 186073 2327402 960092 1410388 224550 112275 155475 310950 160650 321300 321300
dd79cf 5860 379 758 1721 204 5368 2684 1516 1431 2700 1350 731 3238 613 1102 1601 5724
b5fdff 193930 12966 25932 89517 13526 66104 6763 208919 39815 6763 51864 57179 75348 48437 21526 136569 65587 71974 10763 228716
df7d7d 1760 7 2648 1324 662 3863 1426 662 1542 764 702 287 640 2554 7 28 6038 1346 1528
200009bfffff 150113 39816 48044 48706 81618 4267 59582 29791 158034 71782 43777 32250 9182 29567 103136 84110 34158 131275 61224 48663 18356 120806 127303 31588 15794 47382
2ac05d 17 10 5 41 20 8 28 1 38 18
f9dbf9 14954 36247 2776 2456 1388 1480 16980 1205 1388 5966 18144 3395 11932 412 824 32069 412 5720
d97ff1 6622 388 12588 194 4277 2318 2124 6705 628 2646 3198 3474 7500 1875 3750 1875 11526
88009fffbbf 6314 2184 2786 2408 3164 355 1134 3789 2786 1582 154 1848 3710 3780 1960 3211 1771 2219 590 5242 295 1722 1582 791 791 1582
a77d9f 1884 171 370 185 90 22 178 1106 178 129 1156 400 129 58 200 58 2054
a77f9d 17242 2351 11164 4702 628 1400 449 6836 1108 1014 3684 10193 4056 4326 2028 3877 16702
fcdfd9 90 809 28 93 56 148 188 442 47 106 344 105 121 84 212 80 106 743
a08009b7ffdf 37708 14144 16838 14443 22825 11001 31284 22002 10777 16838 9055 1324 8908 24782 24529 8709 34468 9855 10428 43207 40705 11450 5725 2058 11001 4116
f5eeb1 660 1136 4540 3300 1253 2844 1135 708 48 96 1416 2736 708 2625 708 5823
f52db1 288 124 1196 407 518 629 62 288 576 203 226 496 113 1322
fbffa9 120 60 3908 457 694 888 2095 222 28 74 134 56 1664 524 513 1026 388 513 3524
900181fdffff 214964 50446 60428 80392 59624 87444 34074 203949 132736 123470 58518 2212 18328 98304 125006 77120 137816 95581 54998 96508 110198 89443 204955 40464 41712 20856 34344 68688
bbafff 2298 250 500 1000 500 5465 250 125 1695 1852 23 500 2048 1256 2512 1197 942 628 4096 1779
3607ff 16 16 32 64 416 208 104 724 44 48 64 305 315 821 295
3f9dff 1027 212 424 848 8760 4380 31178 16672 2190 2900 1208 815 3260 6520 18648 1630 3260 30882 4784
fbbfbf 4444 321 642 1284 278 15101 3796 662 7620 139 2318 532 3591 2128 4256 4921 2128 2128 1064 9207 6650
100090befcff 389975 24837 49674 99348 102118 104732 70257 176452 110548 73636 26228 133606 205304 104912 53721 88244 12 107394 240984 241172 17891 35782 53673
5607f0 60 30 15 112 6 2 15 36 61 132 11
fa0760 1 30 8 11 14 16 4 4 8 4 28
bf23af 64 37 74 148 232 885 498 37 27 74 236 472 59 118 885 104
edfecd 506 156 316 39 126 151 213 119 10 268 72 36 508 391 18 7 9 307
fa0760 1 30 8 11 14 16 4 4 8 4 28
ad6fed 122 38 76 6 19 24 41 19 25 12 61 23 99 86 23 13 77
dfffef 10434 1639 3278 6556 2543 1639 135 2078 3705 4238 1920 667 2792 5336 2668 8058 1334 8794 2376 1030 515 4595
e3dfff 24178 1134 2268 4536 4665 8196 110680 4098 15472 36694 60728 2013 3512 26556 7024 11431 63352 31676 15838 115273
a57ddd 3213 312 492 67 246 806 672 1206 246 571 1614 716 291 560 1702 1806
b17d3f 5327 517 1034 517 124 304 62 2960 517 446 3050 1314 449 6 892 5205
a57cfd 7677 1299 1052 10 20 5 1286 3585 526 708 3853 1817 1042 239 1845 5956
b33f79 168 120 60 30 153 87 35 109 60 48 120 23 100 266 96 169
be0d7f 25 25 50 100 200 25 350 1200 700 100 277 80 662 108 432 1216
a17ddd 214 36 16 14 16 9 7 108 8 18 116 44 18 36 196
a17ddd 983 171 74 76 38 36 38 504 37 81 532 199 72 162 911
2f477f 308 88 176 352 1236 618 4283 2472 485 44 220 672 2582 411 1644 4533
fbd7b0 192 1452 729 842 363 592 4 300 304 308 616 229 154 1551 104 600
d78ab4 56 368 125 132 250 112 40 80 67 94 192 442 128
b17d3f 1481 54 300 152 64 4 40 824 103 99 826 310 16 36 198 1537
f3fdff 1504 584 1968 2118 9301 2268 1376 5524 1747 6078 1351 868 2688 1836 3686 1565 96 9635 2212 918 10315
fb0760 140 204 605 280 51 50 164 328 53 82 553 50
857de5 535 57 82 41 244 146 18 144 109 246 123 180 203 406
af78bd 217 22 72 64 2 110 18 10 95 90 20 4 93 11 2 180
f77fec 1074 5804 16337 1422 1048 6895 524 8894 1451 1008 2648 4032 5416 1685 2708 1354 9147 2016 13435
ff9f3c 550 620 13352 2634 10401 11954 155 3338 550 2506 4462 3820 2142 2992 955 1910 16653 7014
ff0eff 12 12 24 48 93 648 324 2256 1203 162 174 3 484 1320 128 456 53 1768 744
ff3e79 564 952 476 238 1406 119 379 520 309 255 230 903 35 25 115 29 2037 716
e57fe1 540 744 197 204 12 264 531 54 144 216 180 576 288 72 144 926
feff2d 1611 476 526 1311 900 344 1554 186 167 1236 668 318 167 224 448 228 568 334 2550
f64fe1 10 38 12 6 6 45 40 3 10 10 20 40 5 10 65
e67c5d 361 64 52 24 14 190 19 21 184 92 24 14 24 42 323
f77ef7 4179 462 924 91 346 1502 2444 4704 3004 842 1005 1808 904 1919 2636 1384 1864 246 692 6040
af9f7f 292 104 208 416 6164 3082 20731 11912 1541 2384 1582 188 1928 3856 12422 1371 3556 23473 1622
f79fec 26 52 236 236 208 4 1285 670 29 26 52 170 170 340 628 85 170 1105
bfd3bf 5465 860 1720 3440 7102 6460 41349 22772 2475 551 5156 1102 11540 2156 19822 2885 5770 38119 4542
e77f7d 98994 17844 16182 50334 3234 5010 566 5983 18276 12725 6492 48690 25968 12984 84396 6492 1623 3246 39257
f47ffd 11919 2312 2752 52 568 284 2108 1084 72 6594 701 739 5912 2956 1824 3760 692 1478 11085
f6dedf 843 32 64 128 378 724 706 4325 2362 271 61 750 244 712 1108 2216 277 554 3911
fedeef 1426 256 512 1024 3052 1526 10421 6104 763 726 114 1056 456 2112 6154 629 1708 808 11223 1550
f78ef0 4 4 8 6 46 24 2 5 4 1 12 23 3 6 40
efd777 534 492 984 4676 2338 16551 9352 1169 1968 14 56 1528 3360 9822 1031 2596 18557 28 1072
f4cff0 12 13 20 12 3 121 64 7 13 12 32 64 8 16 107
f5deef 1355 16 32 64 980 2516 2026 13748 7250 688 389 1728 778 638 3456 6912 864 1728 12182
f57ff8 1616 443 2852 4088 2336 652 24405 13154 1460 872 436 1308 2267 6452 12904 1613 3226 21928
200100ff7dfd 525953 88942 72966 53974 13744 22442 19006 65926 285716 31735 34917 262426 139668 16910 47528 25222 34874 21698 51100 69834 476227 15570 15570
f7feff 9522 1183 2366 4732 3450 9038 15710 13202 92258 50634 5560 2264 6403 328 8400 10542 5898 25368 44838 6342 12684 84588
bebfff 855 73 146 292 2188 146 73 1403 600 112 942 146 316 466 1264 548 466 316 616 1004 1980
b57dfd 22048 87 3375 174 3995 348 39772 12071 20060 174 1400 11673 8888 5600 21946 6103 8086 38408
ff7fbd 127466 7522 52713 84270 41074 3761 25674 73704 51348 18426 8719 76349 34876 17438 135260 8719 53012 16214 23709 8107 103555
fb2d79 70 392 646 323 533 900 251 179 70 140 306 236 35 437 1429 641
bf03e0 505 81 124 274 43 248 9 167 6 18 499 80
bd7ddf 4350 308 616 157 819 1232 7694 2464 4463 616 1155 2203 684 1648 4620 239 1603 1421 9146
bd7ddd 15858 960 5632 1920 1682 24159 7210 13460 841 464 7906 6528 1856 15348 2179 5150 5630 26661
deefb1 14 8 2 91 20 20 52 5 18 4 4 6 48 7 24 12 89
20009beeddf 12052 1886 2356 2588 5176 5634 62487 19268 35240 2817 354 11228 2124 464 33342 3295 12216 16940 69541 1416 708 2124
b78dff 45 45 90 180 90 1398 360 2492 720 1260 180 424 520 364 1456 676 932 2488
857bf5 1147 155 1 196 6 608 3 237 310 209 522 261 417 418 836
2f677f 326 59 118 236 72 1467 451 784 18 74 75 192 618 161 309 688 1562
fbff71 36 598 211 226 1153 43 6 149 18 24 6 60 114 305 580 57 1043 30 185
d38efc 32 61 211 90 192 180 149 45 64 16 32 102 372 374 128
877abf 8797 229 458 195 2829 2001 5552 1173 106 938 4104 3526 1876 226 3400 7270
f84ffd 453 189 453 378 75 228 234 117 1491 240 153 264 320 789 265 1060 1313
f707e0 1403 588 935 294 2229 577 249 498 1072 1156 249 1814 988
bfbdff 1313 136 272 544 7065 1088 2040 14678 4080 7616 1020 730 447 2920 2141 1460 8389 550 3699 4748 14768
b7fbef 16497 2400 4800 9600 2703 3006 6004 6012 2424 989 557 9084 4456 2228 12612 4999 3514 516 14440 2029
fe9df5 292 448 1193 896 322 1095 762 1076 161 156 745 312 1334 63 506 624 212 2293
fbd776 682 1716 9952 2878 3098 19375 529 4796 110 440 2698 1054 5470 10500 527 17775 220 4232
f7bfe1 1472 7048 2628 2696 648 13269 827 1572 196 1276 784 1568 1860 3720 6656 913 10831 2356
ff7df8 89178 28838 57676 26174 87975 53810 78782 11913 15564 6976 29212 31128 5364 87566 8741 33044 39202 16522 161027
880200df775d 73996 14392 24450 33411 5344 3962 8604 5540 3704 36588 22093 7408 62488 6984 6164 7384 5126 11760 4302 1434 2868
200009bfedff 7168 2928 3972 5118 4010 4150 3386 39239 13982 21128 1693 3584 2540 2826 6226 3870 18516 1443 8684 18132 40953 1884 942 2826
2dcd9d 99 48 24 210 37 59 16 24 51 102 33 13 160 158
a97d5d 275 82 41 20 41 168 41 41 12 135 46 22 44 236 214
2f03ff 26 26 52 104 342 171 1213 98 586 121 244 697 101 404 1293
3fffff 804 138 276 552 276 138 1152 148 152 144 180 96 62 217 387 248 109 843 62 1500 124 504
faa751 1 6 6 2 2 3 1 4 2 2 2 2 1 6
ff7b7d 33521 10232 6128 3064 9128 2024 20464 4343 2558 2341 17208 5824 4448 1616 640 4368 2912 26171 1456 24478
d5bff9 804 1792 7336 896 2403 448 910 3584 2058 2259 536 268 1848 3696 231 462 9282 6167
d1bebd 527 34 366 183 926 698 183 183 355 186 307 105 638 1169 593 457
adddf9 412 521 144 120 48 701 24 644 42 166 474 83 332 190 83 166 1162
ffdd39 92 854 149 344 209 470 86 116 357 116 232 42 65 130 144 65 116 821
ef6fff 234 4 8 16 110 154 22 767 11 164 417 48 115 115 230 126 334 115 115 115 690
ad7d7d 837 116 444 232 620 464 484 232 232 145 215 361 580 285 507 799 769
dfddf9 226 2436 708 1079 1416 248 148 531 354 348 1282 348 696 23 348 2720 174 87 1120
d5bebc 237 3792 1896 4482 5106 3973 2241 474 158 79 1096 2192 3425 548 9025 5678
2f23ff 130 33 66 132 134 812 278 8 482 36 97 408 56 204 356 990
af7d5f 9611 1260 2520 1260 1241 5666 2320 2120 1720 1067 4856 2428 1821 2428 1214 6824 920 6160
d7efa9 13 39 460 748 144 144 392 36 91 78 117 156 130 416 208 104 676
a80092fffdf 219026 77912 100066 113462 130864 84432 27434 84990 78876 7664 42216 3920 69366 123586 102350 103900 226752 50438 156334 130296 55758 27879 3033 74538 6066
3f956f 75 29 58 116 469 278 58 58 46 184 146 23 46 464 10 222
20009bfffef 10298 1995 2886 4116 891 4256 2312 1106 2294 1104 2128 470 2969 5968 3536 2872 3889 2044 6526 1022 2986 1104 1104 552 1656
ebb6ff 4778 903 1806 3612 960 25187 480 3558 2860 12016 1550 2325 6200 12400 3935 4770 3340 3100 18540
d7deb9 3 2 8 4 5 2 2 3 2 1 2 2 1 3 9 4 5
9f797f 3944 275 550 1776 1100 330 829 1480 720 220 2223 1666 440 300 1079 630 220 4226
f58bf8 263 92 320 184 92 46 475 105 19 152 76 310 119 400 501
df6fff 727 65 130 260 202 101 1224 2 1004 1 186 339 159 503 318 636 169 600 318 318 1220
2a9771 25 240 64 128 16 16 16 25 100 76 252 52
2ffbef 11914 1883 3766 7532 3150 4417 50 5018 2604 2058 388 6539 3104 1552 6966 5724 2659 5564 9896
ffdd7f 3199 780 1560 780 4467 3120 1627 1694 1828 536 634 1785 1268 634 2536 1268 2702 634 3955 317 3858
fffebd 4587 1248 540 270 2345 1013 296 2496 135 177 1746 1416 1086 900 777 315 607 161 450 708 4587
ebb57d 4808 1202 2404 4782 2391 12996 7160 11226 427 5583 3366 6732 7881 4008 4650 2568 11754
ff7b7d 38180 4933 32164 26450 14720 2560 17065 7680 640 6084 14342 12821 12168 22600 11300 5865 5650 30207 2825 20530
880200dddff9 1319 515464 151330 437380 348809 217384 84674 81672 255824 21919 127319 236638 174610 254638 221901 263436 237408 153934 445891 105690 35230 70460
2a0009bfefff 20634 8440 9781 11389 9779 9422 11944 4023 1717 2734 4652 5972 9512 9781 8173 12999 11746 8510 20329 4255 10530 4652 7099 1074 622 6307 1244
f4bbbd 6219 734 4488 2244 9208 9714 10486 2050 1122 2496 2989 6964 3254 3482 11990 1741 13349
ba93fd 2748 1320 2640 19292 5528 2764 7033 14498 1351 4068 13632 7888 177 354 28911 2144
f67bfd 1805 536 268 134 226 60 50 1100 201 134 53 848 368 92 138 184 1413 92 1326
f57bbd 9425 2328 3358 1679 3184 4388 6537 1970 582 903 6269 3612 1505 1204 1806 9227 903 8022
be73ff 90192 12326 24652 11174 8730 4365 34014 6286 55336 11750 2194 45792 29880 19843 9806 39224 4388 93730 13968
fe43ff 76 8 16 32 64 120 60 553 304 62 68 188 273 32 64 482 32 156
ffdfff 4173 1276 2552 1276 14641 638 11538 4172 932 2152 1864 1176 5113 3564 7128 2673 5554 1782 12840 1832 100 916 4888
d62ff9 4 4 2 7 2 18 1 32 8 4 4 5 16 15 30 12
bf6fff 188 49 98 196 204 956 298 288 110 299 131 51 30 109 188 376 94 884 94 707 386
3f84ef 48 48 96 192 976 560 48 48 222 474 88 65 831 111 225
800093ffbbf 89741 14004 22020 35058 30543 12507 8016 2970 20523 16032 3537 25104 53084 23130 13062 59332 17553 19807 13062 23743 5988 2994 8982
efb7ef 302 62 124 248 1304 124 131 62 62 749 96 144 384 576 96 192 192 192 192 1104
dfbb31 75 222 94 8 103 77 50 25 32 64 16 110 16 24 119 123
f13ffd 293 120 60 86 30 30 142 71 560 164 240 147 26 26 359 130 520 588
3a9cff 30 7 14 28 166 56 105 14 16 4 23 92 46 193 23 63
bff7ef 1134 168 336 672 210 353 168 67 85 251 38 624 304 152 1134 76 38 769 38 125 146
fddebf 3741 1164 2328 1164 7157 525 4794 1164 2037 582 905 3620 1696 677 1285 1810 905 4535 905 8318
effffd 4986 1424 568 284 2835 284 1951 142 142 2848 142 214 1636 1712 1788 470 569 894 1303 894 856 5270
f7f57f 1816 227 454 908 454 227 3021 2052 858 281 1390 238 804 1370 1826 402 228 402 456 2620
fdfdff 1312 360 720 360 2079 180 180 1440 630 540 360 453 275 880 440 399 440 1156 578 1432 289 1819
880200dedfff 8755 1992 3984 1992 9722 996 11881 6054 3828 7766 6112 584 1917 8680 9224 6001 4340 5748 8616 6222 12918 5742 1914 3828
80009bfefff 38208 10454 15864 24162 17394 21812 24825 4914 1832 8784 5366 10906 16726 16072 7566 30930 18148 12857 49214 9074 18568 5366 5044 2522 7566
218080ffefff 296728 43862 87724 161896 78408 66308 56870 363472 138302 8891 116343 42592 132856 120010 13552 245384 198188 108052 47794 114102 165707 57051 258700 47432 13552 6776 27104
fba1bf 106 7 46 92 46 337 142 78 131 64 128 109 32 326 32 16 16
f18ead 58 136 272 1118 74 68 622 58 250 596 125 233 125 1077
fbbdaf 459 36 72 144 544 143 72 919 145 59 364 236 48 216 95 424 364 59 669
f3bf3d 113 38 76 38 253 152 34 17 26 30 45 120 80 15 60 170 30 197
808200dfbfbf 20073 3345 6690 9812 6690 34806 22692 7136 13500 14064 476 3480 13248 17488 22548 14574 414 6960 19448 13292 27832 10704 3568 7136
800009f7efff 19 11 14 16 20 13 4 11 10 12 17 2 8 8 12 12 6 28 20 12 12 31 8 4 12
888049bfffff 11195 2413 3160 3536 4954 3310 9146 278 5954 2838 2799 2042 1392 3206 5850 8352 1666 4722 1114 2198 3902 8610 10613 1666 833 1666 285 3310 570
bf8bef 122 122 244 488 2524 550 631 1445 244 244 786 200 400 100 1281 319 2156 1372
80009ffebff 162713 19505 33022 57062 32294 16147 186769 55606 27012 31525 27034 28906 120290 8982 48830 76702 45090 189342 5988 118593 2983 2983 5988 2994 8982
888009ffffff 3076 666 952 1220 554 448 409 458 674 508 349 458 112 926 1752 1132 718 924 407 816 718 984 467 816 380 190 114 228 228
888009bdffff 329480 74611 105810 145656 62580 183756 125160 61070 95214 42705 52252 61552 6856 88319 203106 93388 89260 75920 262150 57970 318993 143884 43412 21706 846 62580 1692
810141f7ffff 323031 58601 93849 164345 134988 83087 211118 60154 83195 238696 143457 16542 8183 132272 147328 56085 210068 149703 140400 89441 139444 92662 445477 23353 8246 37221 22940 45880
bf65ef 2806 751 1502 3004 3202 1601 20025 11595 1663 1322 733 769 7210 11142 72 144 21479 3278
fbd3f9 1703 2394 596 14533 298 4190 5990 149 267 1698 3396 6792 2547 1698 1698 10231 806 720
fb9771 41 372 140 1216 786 204 70 41 164 328 656 246 164 164 670 396
d7bdff 119 23 46 92 320 160 1247 548 160 160 65 29 67 140 280 772 35 1308 108 201
ee97ff 1457 44 88 176 10856 3792 1896 3604 948 948 7748 1413 5652 3768 1884 1884 1884 1884 13188
ebd6fd 1861 388 2830 1415 12463 7370 1415 1415 1638 103 1370 2740 7623 685 14355 3215 206 498
ddffaf 9404 1538 3076 3780 769 2372 580 1538 1551 1186 192 4990 2684 260 9280 2009 508 254 254 5363
efffef 3272 273 546 1092 1272 636 7190 318 3465 4243 432 291 1779 1511 582 781 2486 4390 1243 1243 1243 7190
fdfdff 62631 10747 21494 28180 6603 4144 10747 14808 12598 14449 7404 3569 36669 11646 3528 64395 29695 10748 5374 3164 2687 22330
dd7fef 2956 406 812 1465 406 406 159 174 189 493 174 160 1574 816 2668 649 640 320 160 653
efdebf 2139 238 476 952 1928 3648 19116 1988 9504 482 485 2386 970 946 4772 8598 2098 1810 2386 16020
857845 5 1 3 2 1 2 1 2 1 4
fee97f 1564 91 182 997 364 84 608 304 424 791 682 133 112 664 56 276 28 28 1848
de6f75 42 1 30 15 64 65 42 20 18 48 19 13 24 12 11 74 96
d58ff8 21 97 42 14 80 7 192 46 38 7 69 80 105 210 66
ff6dff 2175 157 314 628 304 1140 7214 1976 1912 570 2648 476 1542 952 1904 2266 952 5980 476 1882 2608
f78f38 264 132 573 286 66 242 33 92 184 77 88 9 291 466 389
800040f5fffd 334712 40768 406877 81536 44216 115031 29668 14834 111592 15120 134446 49844 151308 192480 73941 99688 145919 65482 31276 125104 393758 6896 6896
800020e7fdff 111416 13439 26878 53756 25882 136017 47038 23519 50663 129205 57746 8666 53814 52829 17332 98962 58291 51844 112849 19669 201303 4726 4726
adfdc5 3080 203 1226 579 2464 1836 616 410 1824 643 308 410 820 997 1148 3444
bf856f 78 78 156 312 6378 2609 3189 2653 260 1508 935 754 3363 377 6175 2081
ef9def 983 868 1736 3472 21238 11848 2800 3276 34518 1590 115 460 14284 3022 7184 13908 14452 3358 25546
ffdbff 17822 1846 3692 7384 6636 3318 32969 1659 29830 9580 1846 1336 17312 2672 9468 16264 3919 16641 4734 36386 1336 6514
fdcdf9 164 3120 1442 4640 2320 370 7735 103 2720 164 1432 82 1180 4310 295 1180 8243 5728
800009feffdf 18098 3718 3408 774 9944 14156 7078 71135 3539 68018 16848 4198 3106 11104 22834 18760 19848 33654 10555 25863 4962 61832 4028 2014 6042
dfbfff 9626 281 2889 5778 784 3920 27502 7056 7596 2306 1960 1930 882 6136 3528 7056 7976 4562 3988 14720 11390 11390
ee95f1 16 284 71 142 39 50 344 16 174 71 32 107 182 16 348
fffffd 11534 3886 1670 3504 18508 5338 685 9445 1752 7772 506 554 2662 4432 6202 3148 4080 1574 11101 787 13818 2216 14026
ffddff 313 76 152 76 465 304 140 70 360 169 128 75 312 152 75 150 154 158 286 18 77 796
effdef 8735 1253 2506 5012 1315 2546 523 5332 7692 2586 695 5397 2780 1390 8908 1191 1500 1809 4610 750 8470
fffffd 6090 4006 18504 8012 9934 6004 3002 22495 1501 20862 8002 6050 2664 5470 408 12100 94 7868 15642 11719 7653 3934 34810
c00240ff7bfd 68324 8889 45304 17778 12464 13373 14070 10443 33407 12397 5488 39484 14463 21952 23760 27873 6816 18225 4739 5850 67799 3408 6816 4543 5681
efffff 629585 79360 158720 317440 125399 171438 255564 127782 585462 63891 880284 193688 11337 271746 267142 45348 532155 302938 270490 238042 549805 80648 1018962
2a01c0 4 1 2 2 1 4
2a01c0 4 1 2 2 1 4
ff9dff 2800 1168 2336 1168 10406 4672 25959 9344 16352 4409 4146 1632 7606 1632 6528 2811 11948 5974 20988 2987 20654
3bc778 702 592 60 1780 482 15 61 61 122 476 952 180 238 1663
ef97f1 41 704 768 384 1488 192 832 192 41 164 328 656 968 328 328 1444 344
ff7ffd 13092 3958 7866 7916 2740 4033 5480 7002 293 1762 1370 402 3216 5516 1608 6030 3079 7816 3908 9895 1954 12088
dfdf7f 21360 5230 10460 44088 23964 28592 7866 5272 5272 14955 1318 9332 28506 9332 18664 9332 36378 17644 8822 4411 25956
fb4bff 13 1 2 4 5 9 58 19 34 5 2 12 3 34 22 6 62 3 10
400a0ffbbbf 77648 7027 14054 28108 16678 120621 40472 29092 24828 18924 7850 62771 31400 54928 22863 82368 24828 13726 52824 3014 20880 5248 2624 7872
820010febfff 30454 1402 2804 14112 27728 27516 17286 33255 8643 47976 25420 3928 11060 17992 35736 29136 29448 5991 20925 11040 24924 54272 21168 7056 14112
40011bfffbf 94004 28362 38110 57606 190339 80852 46008 54767 40088 11840 23004 15662 49980 18614 81262 20147 65684 139036 72858 36429 85276 80032 18614 34360 52974
aff56f 864 135 270 540 216 297 324 108 24 375 330 96 864 48 209 160 376 272
fccdb5 806 941 3898 2644 584 1168 1395 146 627 2330 4212 448 224 808 112 2821
f6d7ff 17054 3538 7774 2208 9510 11136 5070 7272 2535 23785 18850 2158 10660 21320 8528 11726 12792 4264 5330 31954
800020edbdfd 136 29 58 33 134 94 47 123 155 53 29 136 58 120 88 70 82 44 235 8 8
880200dbf7fd 72961 20269 84170 40538 18534 55586 19766 36565 84046 43871 22970 27618 48044 12884 45940 58034 38284 71048 52826 98658 51906 17302 34604
48089ffefbf 1746 789 931 931 831 982 414 760 454 181 234 873 731 931 1031 680 1160 590 268 1014 134 841 647 108 54 176 633
ad7ddf 4629 429 858 429 387 3770 2884 976 1094 1330 790 1288 2122 996 790 1992 5852 2956
ff6dff 40166 7121 14242 28484 16802 8401 78975 35540 10023 10368 3934 9746 23299 40166 26711 11697 36852 18426 44408 9213 33538
bdc57f 498 1442 2884 5768 19512 11536 9427 12203 2010 944 1888 2832 13307 9064 3697 17308 16240
f57ebf 416 42 84 184 92 220 284 113 348 75 96 458 192 128 64 96 125 96 603
d5dffe 391 882 441 7053 1052 52 126 26 2070 3788 471 511 2044 4088 480 1022 1022 1022 6163
804200dddfbf 16404 3959 212 75685 3318 148366 158864 28244 51256 55888 1308 33971 74236 71444 63387 58832 35722 60236 37824 107852 23118 7706 15412
48009ffefdf 4104 1600 2130 2120 2274 164 2948 2532 1475 399 1474 1518 2056 2140 1966 712 3364 1956 978 4095 489 1946 1070 535 535 1070
208049bffdff 3608 891 1602 2784 1602 891 3608 2200 2678 1912 1100 88 1936 873 772 873 1936 88 3544 778 5732 6256 180 90 180 150 300
808001fbf77f 7812 481 2562 2196 11220 5610 13324 20976 5626 7257 4112 7015 2196 11784 7590 7598 7474 2432 6990 4227 15646 2196 732 1464
40081bb7dff 669493 71140 137680 113574 56787 332440 82568 268460 160320 133626 127272 78291 221706 302956 201639 74014 320064 161182 454036 339472 4600 2300 6900
fbfd7f 7428 1519 3038 2668 16876 8438 31416 31084 4219 6076 8852 4426 7369 10312 20624 10171 7817 5322 5156 12043 20670
ffbfff 18393 1700 3400 17614 8807 62158 31828 12020 5878 9355 15914 6800 12909 3784 18338 31335 3678 14712 7356 37302 1731 11086 51636
8c0091beffff 178346 63845 92068 68018 171454 102824 40573 56476 70962 987 65490 16866 25956 88545 35622 68426 68222 211619 95040 58892 97109 178478 35622 33212 17811 68018 6209 12418
808009ffeeff 434948 149310 163958 208280 181154 200956 100478 293670 220758 217038 34978 210150 210150 119636 285638 182316 199274 176234 12164 91158 210150 508658 134662 67331 67331 134662
ffbfe1 1693 9401 3708 5164 829 98 1854 2252 162 1531 648 1296 1061 2688 1344 8617 672 4080 2900
effdf1 47 17 7 78 39 128 149 14 23 12 58 46 17 39 32 81 24 9 138
aa877f 56 56 112 75 752 250 426 100 125 298 93 372 948 651 186
dc897d 171 177 4 547 360 104 718 2 374 304 234 76 152 943
efddef 28272 1644 3288 6576 2041 36810 6464 76970 74407 2438 6550 33178 13100 9410 18491 23882 40786 15216 11941 66356
ddd579 989 5282 1815 2641 831 5282 43 204 3008 51 408 2044 1896 511 1022 7739
800200fbfbff 217686 32011 64022 267273 128044 38402 38976 33698 31059 106946 17325 60168 63644 182199 3629 120336 74378 30053 60106 17414 94810 268705 28420 28420
800009effdff 1047166 166702 209880 234474 91742 334747 1827130 862838 3213956 3319513 212566 264392 616072 123524 1242854 905990 985719 880162 2082402 712900 440081 3266618 123524 61762 185286
890219ff7dfd 5660394 2472781 5047100 4482050 3455294 2171038 769519 185446 2343492 313116 1071362 1913690 2028207 2923314 2604430 1835174 7165107 1817660 881572 912078 3747636 155962 155962 77981 912078 229569 1065918 6496
f7bfff 170674 22357 44714 24288 187038 351056 175528 334630 87764 515074 111914 89428 98878 49439 165286 330572 265632 184052 202818 75064 347212 395512
a80029bfedff 2755936 554151 920420 1559017 1344071 5450229 2040050 2231664 1433471 1336888 819709 933952 1455715 281823 1773963 373573 2606714 3371079 1964514 3734812 3949461 187882 93941 648092 185983 371966 371966
fddfff 14697 7231 14462 7231 31635 6576 22348 14080 13698 87 12847 3520 4012 3454 16938 4012 16048 25852 12926 22179 6463 36528
f7dfff 41456 12732 25464 98135 50928 66910 22953 237156 48640 48751 160996 17926 36676 65400 46839 73352 57002 139433 81304 23175 40652 268214
20009ffefdf 22184 11650 13322 13292 18808 9240 15136 13606 4473 3931 7568 7190 13322 13352 7776 26640 9540 11148 5574 23125 2787 12756 9978 3374 13352
240060ffbdff 75322 14276 28552 57104 28599 205339 114020 60936 64721 72244 30468 18126 42920 72504 87472 16858 67620 115072 57536 109440 1509 162524 94 47 47 94
20009ffefef 473108 119872 188256 299280 68384 263592 235952 257904 31613 159171 117976 180356 224368 77232 90104 96632 244864 310836 155418 380781 77709 376808 51488 25744 77232
810081f7feff 22504 5358 2962 8142 5577 21180 6885 33334 39103 14676 97 4986 12160 7754 17726 19547 16098 17899 14958 8049 11580 29061 7754 397 2717 5434
dfdfff 8935 782 1564 6690 31617 11816 12886 5309 3674 254 3642 13874 5373 2780 5560 5747 10840 12242 6121 27990 13644 10746
ff7fff 54058 10276 20552 34986 41104 28150 16817 22448 11224 76710 28079 13082 10632 25484 7666 42528 40336 25761 11186 60516 14774 12345 106258
800001efedff 56120 8711 12078 18812 13250 28552 43046 21523 62400 57540 12445 14859 37894 5344 24374 38060 43570 27067 29760 21460 92089 5344 5344
240050bfbdff 55370 10009 20018 40036 137232 66330 95167 55394 70752 61432 27697 15396 29965 61584 4820 44534 36817 104606 36698 132622 172395 13742 6871 6871 13742
21608d 12 3 6 2 6 3 12 2
bfd3ff 5641 2656 5312 2656 10820 10624 4864 4416 5920 1216 757 2228 5179 757 3028 8844 7656 3828 15380 6468
efdefd 44482 16280 11364 31877 17666 7980 74420 24635 39600 2841 4902 23912 47824 20069 28182 32452 17080 14091 11956 70677
efffff 705338 35397 232890 465780 322102 477911 767040 383520 441960 191760 1056169 226222 186502 669941 24406 373004 721602 822075 415732 458460 302016 103933 1228418
bff5ff 17314 3793 7586 14551 15172 13030 7716 7846 8262 3494 1878 3819 7824 759 7512 7278 13832 14088 7044 20386 14344
880200df7ffd 253314 84099 224730 168198 83082 79212 87832 63088 125640 105720 6052 60828 105534 124509 121656 150240 143484 105296 147280 105184 216956 94632 31544 63088
ad8009ffebff 3416 1692 1700 1700 1700 1740 1590 1250 1440 908 530 1708 1700 1700 1700 1660 1890 1930 1060 2348 304 1666 1684 155 111 76 222 262 716 452
800009efefff 20840 3958 6060 9336 5584 2792 1396 40293 2792 1396 20613 3498 7008 11730 2784 13088 19680 15945 3272 15945 3272 25834 1856 928 2784
ddff3d 731 150 396 122 61 674 61 57 61 75 478 80 152 224 19 252 76 76 881
ebffdd 41488 9448 18896 9472 52916 18944 5411 337 31524 6364 992 15648 15400 3968 30304 28292 15152 28348 7576 49120
800490b7ffff 349832 20100 40200 80400 99364 62858 40213 174512 62858 40213 127112 27670 49914 203546 157600 118328 26352 88311 63556 40911 63556 313258 8784 17568 17568 43920
e7faff 10905 1500 3000 6000 1856 928 15613 464 1536 1095 909 7044 1452 3636 5820 7500 1365 1072 464 13635
c7f7df 8056 1007 2014 4028 2570 8208 712 1112 1424 278 554 4385 2110 2216 2322 5136 1108 2414 9164
fffffd 34890 6705 13410 5586 20115 11172 15639 6760 3380 26795 4483 1278 12534 14373 5112 23790 6951 16212 9753 3294 18546 1575 35517
800090efbfff 8153196 742576 1485152 2970304 5293908 3031740 1772394 14791205 1515870 757935 6926982 1626248 992268 6418352 3969072 6912048 6892696 5103544 1535619 4445873 1723174 11074864 256524 513048 769572
800080efffff 7312246 367334 734668 1469336 2622003 2033003 1545336 6259057 772668 386334 2740809 335667 657714 4225122 2062076 2630856 2141967 3125295 2111540 534555 1826590 527885 6734861 1057669 1057669
d8feff 12187 89 2530 5060 4663 1381 9385 4266 17259 130 735 886 7088 3544 1772 4331 8662 18112 13290
f7bffd 4348 976 1952 2200 4896 2448 1224 4777 1224 5739 1456 992 4332 2016 4032 3732 2620 933 3224 1687 7672
ffffdf 142750 13800 27600 55200 53475 103500 51750 334650 207000 25875 6900 6190 73521 49239 24760 281 38802 69580 194922 18398 34790 371165 140852
fffeff 534716 37044 74088 148176 347140 382788 191394 765052 418436 71820 104958 97992 484169 111495 195984 280473 299767 134250 72516 67125 9591 451904 870346
c00240fbfbff 3088632 256893 513786 1027572 1071576 954687 1087716 928908 651126 1617501 430824 220420 2072929 538390 881680 875038 1265643 474846 842424 22449 859896 3575506 186672 373344 210084 349932
800009ffefff 35714 17031 18500 20267 19211 20220 20769 20100 10050 5025 67599 4256 17857 16388 16733 21323 18202 21783 27084 15652 40151 6771 56798 15562 1171 16733
bbb5ff 83 13 26 52 26 274 26 114 104 39 12 58 48 118 82 96 304 24 15
100090fffdff 99092 15500 31000 62000 384065 117672 69750 355021 185360 80584 29418 49754 77795 43957 111102 111455 105836 72414 128849 512462 52918 26459 136461 6328 21828 28156
44010fffb7f 37094 9867 16994 36728 124506 68752 31265 85412 9182 9182 14102 24875 14490 30168 29406 17824 149089 15084 7542 102136 7542 16724 8220 2740 5480
840010deff7f 2087448 201079 402158 804316 2584692 986854 495343 271808 417430 543616 44838 250184 862923 847506 926492 655096 2557909 820566 529322 383700 1005884 621778 383700 238078
108081fbfeff 12479418 4642285 5251779 5438410 4152322 4694716 2561516 10017786 5532366 4178191 1642544 776924 7060209 4032791 8172844 8278346 5853548 2031038 9054444 2926774 1463387 10941028 4032791 428316 1032357 3428750
100009ffefff 90158 21923 31170 43326 35384 17692 8846 156600 5801 17692 42524 17692 28803 52108 19014 51268 58170 76767 12817 96069 25634 12817 55341 12676 6338 19014
a00010ffbbff 4129 780 1560 3120 15912 1560 780 3839 5808 4596 4596 926 2423 3704 5600 1160 2713 1506 1960 15268 1960 9460 432 216 216
defffd 1429 74 148 4032 74 37 2467 580 892 2220 260 742 971 210 2400 930 900 600 1200 600 3660
820009ffefdf 4920 2540 2860 2852 3796 934 2226 952 1794 2822 952 1740 2860 2868 1908 3800 954 477 4577 1550 1371 4543 2220 648 1676 1192
7ff6ff 50754 7427 14854 29708 18632 9316 65866 7556 8662 581 6522 25607 24242 13044 10572 40760 5218 7828 69780 6522 3261
ffeebf 1179 188 376 752 376 2072 526 978 564 376 915 512 436 360 720 180 1050 1612 218 109 1275
eeffff 6188 793 2076 4152 38560 3090 1545 17964 2028 12360 22382 1038 7898 1553 3566 23480 1744 8805 5870 11740 5870 41650
fbffff 46868 4525 9050 18100 6592 39058 3296 1648 20009 19036 27374 1648 3396 19898 19049 13584 36400 2058 12187 6174 18200 9100 57158
ffd7fe 1738 3476 6952 44184 9188 60587 32914 18168 2297 4716 2662 4400 8800 13200 38264 4783 19132 9566 62945 4400 16068
bf63f8 28 55 56 28 228 112 15 14 14 23 64 128 8 32 211 28
cbefff 47826 6880 13760 27520 14332 83966 7166 3583 12798 1144 22783 30962 39584 19792 18430 17068 34136 9215 55327 79168
ee9fff 296 58 116 232 472 2072 1036 7454 3912 518 700 781 238 952 1904 4276 238 7838 476 1725
800010fabfff 137 24 48 96 232 48 24 56 24 187 146 36 36 77 144 104 72 131 72 118 304 92 92
feffff 300 120 240 480 416 2832 1416 668 5107 77 1204 872 180 180 180 360 540 1468 2756 135 5017 180 2736
820131fcffdf 155080 19967 33467 60467 148054 50664 37730 158484 47473 87467 14632 22064 53063 66453 94723 38476 76952 30122 174343 77595 179694 6467 33467 12398 24796 16661 60467
890849f3ffff 121293 33055 42136 48311 36691 39947 73382 14476 7238 75511 65418 8853 3331 46759 62122 49285 66593 77865 46058 22215 58906 133177 23974 11987 26588 5257 11607 10995 45204
fbf9f1 259 1135 211 224 604 73 151 181 154 76 572 53 299 104 963 52 26 177
efbfff 6505 271 542 1084 25817 2935 363 5236 44456 12717 24350 1309 2647 3587 10588 8851 4527 7709 24650 12325 5928 44773
40011fffbbf 55845 17251 23691 36571 109690 51520 31734 35638 12880 21825 8951 29643 10811 46615 8602 39524 95182 19762 9881 90133 9881 27660 10811 21622 32433
fffebf 2258 330 660 1320 9391 2938 5546 24033 12873 393 950 1276 298 3204 2967 1602 5860 6286 10970 1231 3143 21955
e76fff 12668 1864 3728 7456 5248 2624 23100 1312 656 3664 2384 2244 7745 3059 6016 12032 2428 3008 11024 21636
8c0210ffbf7f 1213462 176698 353396 706792 3379687 1075676 643321 745098 1814180 973773 231416 347124 689640 1388496 590151 1032156 2782129 573564 855508 248936 551785 2254010 531486 516423 675816 124031 248062
900049fbffff 266260 109037 114849 118022 123430 129372 384324 194258 21395 95946 124948 24578 4930 111089 144429 131396 122474 186220 133218 398027 114582 105264 254790 103225 8451 64486 80216 95946
979abf 11 11 353 706 159 2801 1412 256 278 331 662 1396 196 784 2596 22
d3fefd 98 7 14 467 80 58 40 72 246 28 90 60 45 256 17 128 32 64 418
efeff9 100 4 300 208 2197 416 2400 1374 547 104 300 200 396 700 600 429 1500 750 375 2400
fe01d0 16 136 34 68 72 8 22 5 119 11 17
ef6ef8 56 450 112 527 272 500 544 13 28 28 138 608 159 304 76 152 981
d7bcfd 452 164 368 112 1080 56 1148 71 284 144 472 288 576 164 516 144 215 1216
880200dbfff1 1649 4367 1457 2561 2445 1046 1857 1920 291 1041 1593 1097 2082 220 2145 1510 2324 1685 3896 1569 523 1046
4800997efbf 2268 752 1118 1464 1046 1340 1176 300 588 964 588 1134 768 772 1882 752 2340 2992 964 386 193 193 386
ffbe3f 5572 292 584 1338 18438 5236 669 10180 669 2624 2656 10326 1526 2688 1344 292 1344 1405 1344 17429
fff9df 54736 8336 16672 33344 30136 121667 63808 5819 15952 2744 22392 21264 10976 42040 68070 5093 20136 121667 10068 5034 20986
fa93ff 1279 216 432 864 5282 2072 1036 1927 4144 647 1063 4252 1782 891 891 7754 891 375
fb0fff 12 12 24 48 5 96 48 41 48 541 322 33 41 164 41 328 41 82 533
820200deffff 114728 4043 8086 16172 45384 16860 16172 61846 49204 114572 51956 9632 14606 37393 58686 58424 44696 17888 28570 68800 49884 129708 46452 15484 30968
48009fffedf 150929 81194 102714 99560 117704 21298 140734 70822 88278 58852 2372 67363 59674 115356 86160 79657 102909 43080 209156 21540 10770 134048 59674 29837 16357 73154
900049fffeff 12091 4051 5296 6383 5296 4051 8867 8557 4803 6541 1087 804 4012 6030 7425 2806 4012 804 5817 12856 5013 4611 12833 2806 1403 2806 2806 4209
808021ffffff 91405 24599 43466 60196 49880 123926 24940 12470 91594 94878 55855 5104 19370 55180 13476 88728 80842 39762 8743 63285 24582 64254 45387 174704 13476 26304 13260 26520
f79ebf 2353 402 804 1608 13115 3862 1938 1450 7322 725 1951 7804 697 3256 1628 814 2264 1068 14097
ff9fff 3919 721 1442 2884 17185 5768 2774 1218 8212 5548 8041 112 3198 12792 3445 6396 3692 988 1976 7904 3198 14235
fed6bd 735 524 1048 9544 2938 7612 1903 5876 2097 838 5664 3352 1040 2080 459 2484 1676 10490
defdfd 2768 989 1978 29704 7020 3510 1755 5176 16752 1056 5776 206 2225 16676 8488 300 2655 1066 4244 29072
fbfe5f 25178 3923 7846 15692 13924 55824 29546 27848 3923 1012 10248 9995 4048 19484 34920 12504 15266 11048 9742 55437
fffabf 7283 729 1458 2916 1458 8933 3043 729 2789 997 5187 2364 1994 1624 3045 812 2397 406 203 932 9377
800090ffffff 252 45 90 180 636 294 180 828 90 45 252 345 116 207 116 232 248 298 232 184 116 207 116 1165 66 66 132
cfdffc 7 14 887 28 840 420 2598 1652 105 657 84 77 168 259 447 726 1452 3323 672
800010f7bfff 28502 3059 6118 12236 85957 18576 9288 4277 6935 4644 59920 22301 8998 16445 35992 19733 23892 5896 9288 52251 8921 80397 5896 5896
5802c0 2 1 4 1 2 4
c00210fafbff 116281 10610 21220 42440 189609 70171 52430 44339 39011 123367 41812 29545 51672 54555 88079 73799 33683 64801 19555 114468 221133 28401 33683 2565 59519
808081eeffff 41950 19473 16864 2844 15068 25580 14952 118116 7476 3738 40114 25494 4690 17787 22082 49644 34382 51160 21946 23586 12790 93602 22082 4324 8802 17604
dfdcff 1929 424 848 1696 11486 3392 6360 386 420 1478 1657 152 6324 94 3372 1680 11562 840 420 2318
ded4ff 78 20 40 80 520 160 300 40 5 66 8 282 166 56 528 28 33 76
fffafd 346498 72880 145760 63188 283654 132998 193116 9940 53249 10964 130612 132042 43856 250260 30446 133472 66736 392850 33368 16684 59993
a00090fefbff 10644 667 1334 2668 15988 5322 9963 42401 15830 10393 10393 2220 3337 4420 8880 4454 11271 11937 6663 40794 6663 24964 14 4096 2055 2055
dfdf91 44 54 205 30 52 109 13 12 32 48 10 24 108 13 54 27 179
920009ffefdf 52982 28561 28561 27413 33397 15000 24220 5457 9954 11711 5266 24421 28561 29709 21429 40562 15372 9920 32541 6538 4847 28622 28561 1148 22085 4468 3156
108060ffbdff 858028 160703 321406 564893 461223 1811470 893113 561660 146979 534243 140415 209020 488305 913999 689291 104510 654713 463172 1793293 231586 115793 790451 279634 34958 77919 236673
120009fffeff 1706043 542327 748534 992888 360669 144625 644090 816412 550144 441546 239002 8283 586963 904590 537312 521733 1513761 475850 320968 904756 160484 80242 1171338 336120 168060 338094 166086
810249ffffff 606282 231646 258624 311130 228317 189227 569272 114043 76451 397735 363636 33636 57486 317150 204668 436062 315059 368703 176264 38859 238823 82461 373596 770868 204668 1450 108870 38859 41267 312580
ffbdff 1452 72 144 288 3999 576 1080 540 3972 1043 1117 552 828 2208 399 1104 912 720 1440 360 1743 4017
fedaff 4663 1164 2328 4656 35454 9312 17460 8730 32592 2328 6935 3436 20868 13870 8696 3522 17486 2854 2720 38300
800089f7efff 2647608 475325 756154 1220564 756222 692138 586752 5160440 293376 146688 3108276 166761 891077 1475702 291744 1684906 2207710 2847344 789979 1459773 711836 3650233 194496 97248 481366 773110
100010ffbdff 2057 398 796 1592 4301 1907 2139 1572 275 1266 393 393 1266 1572 275 2139 1907 1592 4301 796 398 2057 1277 1277
feffff 89540 1676 3352 6704 140792 13408 58156 21612 143361 53888 103460 5403 17688 40512 29664 70752 63336 18816 111840 14153 55920 27960 190711
a40010ffbeff 192216 32868 65736 131472 440026 166878 172800 124844 54378 153828 54378 41440 117908 165760 44484 194376 253852 158948 95485 133929 95485 287757 96066 32022 32022 32022
fefef9 4697 916 9870 1832 5848 5595 24323 12516 1462 2102 3153 2184 4750 4204 1215 7316 13417 1829 3658 23231
880a10dfffff 4430976 647315 1294630 2589260 10062828 3078094 3408447 1729746 2247446 4335400 3522970 229063 1249372 2924271 389982 4217524 757300 4599170 4669931 3810126 4479510 3363478 7115511 2100426 1524234 506982 1377214 2754428
96d009ffefff 3728 1864 1866 1848 1902 1816 1688 2040 538 128 1172 478 1864 1862 1884 1794 1988 2020 1376 2998 752 440 2090 1937 128 25 50 50 100 50 1662 128
9578c5 10 2 5 1 4 2 4 2 4 1 1 8
f74fff 7316 1030 2060 4120 2677 178 11304 3952 1976 10454 5227 5354 6286 5563 11126 7884 8082 396 543 15768
f7faff 651 93 186 372 186 93 751 186 651 93 55 158 345 220 95 508 55 310 155 400 961
ffffe7 756 115 230 1654 288 328 164 996 498 460 332 37 272 426 852 376 714 81 747 166 158 1328
fffdf7 4152 870 1977 76304 16870 43472 43586 10868 19076 3954 6564 3282 6327 9372 18744 18328 27284 9164 80488 4686 23762 13128
800001b7fbff 22093 3110 5952 7676 3960 1980 24796 990 495 7150 7157 4263 14720 268 11996 5324 10648 6844 3993 2662 24641 268 268
ff9fef 2400 300 600 5718 53836 7838 15862 30253 6670 13309 1200 2100 5082 10164 11928 13106 16048 6553 40496 24109 8400
f76eff 43752 7032 14064 28128 12504 101005 25008 19423 113228 13838 35952 17188 19532 43752 22873 21876 64631 29174 94820 100088
f0cfff 962 562 1124 562 2738 576 1672 936 468 4417 200 796 400 1776 2959 990 3960 4928
c00009fbefdf 14938 9286 11036 10768 14000 14946 23590 11795 79503 24775 11243 5652 7536 11304 7536 16688 13874 48201 5633 29991 79465 7536 3768 7459 3845
ff9aff 310 141 475 950 475 4040 1900 950 3325 475 362 1062 2322 181 724 602 1204 569 1552 4463
fd9f7d 247 224 112 767 112 778 1056 535 292 448 471 540 115 494 172 344 5 994 1436
100009fffbff 3841966 501677 725914 1035668 932712 1441572 720786 4557418 1534272 792710 432317 147350 859697 2610682 1005560 861184 578088 2866610 391934 1122712 4925126 572140 575929 277440 138720 416160
f7ffef 742 55 1700 3400 19312 3338 9584 6676 2396 9046 425 2246 687 656 4492 8328 2164 4164 2082 14492 2246 15117
7b8ff8 556 3640 1627 1358 679 5418 1089 1964 1290 734 1468 367 3537 1202 4441 5872
ffbf57 10707 170 1746 3492 24618 9732 14742 4866 3183 4017 7926 9842 3414 6828 5730 5154 3480 144 14886 11835
ef4fff 410 44 88 176 180 166 1176 152 2 609 42 316 366 172 344 322 172 17 958 1010
1600d 4 1 2 2 1 4
ffdfff 9844 2312 4624 2312 13847 9248 3074 3872 1472 14904 4670 1524 1580 5952 4003 1580 6320 4846 3372 13432 4300 3754 22564
fffffd 66263 18332 8412 5518 28446 2624 17050 5248 5642 36942 2103 2899 25756 20396 15036 11110 12022 7296 3482 3648 17162 10198 67575
cfbeff 125212 11094 40292 80584 75216 60818 294967 46420 162688 30409 35956 23569 108653 58068 116136 123619 29034 23428 262945 218204
8011f7fff7 141639 52093 77760 76242 63697 62088 59406 29703 204421 56724 33203 3297 75765 36910 60632 31834 95381 11268 145715 29003 104744 262427 26426 13213 39639
400009ffefff 190952 38312 63932 108826 51018 57378 82461 96964 48482 319068 92429 49750 86490 78842 19038 166634 92450 65177 41692 201150 27744 64837 355518 12692 6346 19038
b5fd5d 1852 356 178 996 498 449 242 712 408 702 386 70 1136 746 201 2 1632
d74fff 5352 732 1464 2928 2086 1043 10157 2308 5272 2530 2636 6596 4620 3770 7540 4620 5840 7474 9240
efffbf 1820 423 846 1692 846 5588 1820 820 245 1820 1564 544 809 1132 1088 1044 2088 522 1496 1455 450 6856
ffd7f9 1421 7232 42128 7390 3695 16992 14780 7074 14148 574 1995 7376 14752 7085 6794 13588 40182 3688 17678 1148
fffe7f 213727 41719 83438 85561 453777 87684 175368 53741 21921 166876 140443 61863 76940 92017 167317 31942 181300 33434 34926 16717 92379 454534
ffd7f0 344 3247 688 344 2257 1376 867 10 10 304 608 1427 564 520 829 3316 1515 20
d7ffff 6439 838 1676 3352 1418 14940 2836 2614 7844 2392 3922 6534 573 3044 3130 1146 6432 3874 3216 7844 8928 16618
ffbdfd 1893 700 1400 700 8301 2800 1400 9104 2276 3324 1018 1575 2672 5344 849 2132 1592 3184 796 4472 8264
200009ffffef 3304761 206756 400424 781216 537722 2765172 1075444 960154 1171102 803759 203484 255493 765848 2089752 1041604 745585 423390 846780 211695 1709571 1697181 524074 1899021 13088 6544 19632
f7dfff 5572 1250 2500 5000 2500 23482 3705 386 386 7410 13016 1300 3016 7338 6032 4726 4156 2363 5296 10592 3016 19972
7f8fdf 173 173 346 173 1971 688 4444 1376 1111 1641 692 760 1520 802 844 1688 422 3597 3155
e74eff 1206 191 382 764 774 725 3717 676 1691 1352 1548 1015 754 1508 2001 1015 4261 2472
1600d 4 1 2 2 1 4
ffddf9 451 960 4689 1920 2234 1200 480 960 1606 831 380 760 689 1996 998 499 4413 499 1773 1662
ffdf7e 4224 15008 27144 91256 39280 70112 243484 140224 9820 38464 19904 17568 35136 50368 49929 72775 95621 4976 19904 273027 39808
effffd 9077 2550 5100 1212 2246 19191 3280 1640 7049 6560 1123 669 5542 316 2676 5036 5162 5831 916 4493 17972 10415
c40010effeff 1532088 224043 448086 583778 1713611 404378 461309 64710 263897 91061 678145 511878 246653 549514 634348 717005 400590 311423 204244 134477 489435 2265539 315092 32355 64710 218027
ffffff 5551 894 1788 3576 1601 2308 2938 1918 12312 898 3078 4594 11 2792 1854 44 5573 916 1700 2484 4968 1242 7136 12736
800500df6fff 272036 20641 41282 82564 37318 216796 113498 61849 366334 61849 370454 33595 63905 187490 127810 235220 262550 157256 110047 56255 477683 10200 10200 20400
800489bfefff 3860540 854347 1376956 2256305 1324233 1628250 1713675 2023323 1456116 1024361 4219044 720170 1677123 1660808 497607 3188377 2094214 2332971 888909 2472652 1314637 6330022 331738 165869 296303 592606 1386516
edffdf 1723 134 268 470 93 235 1473 93 93 672 536 457 712 420 128 319 904 206 412 404 1828
cf4cff 509 99 198 396 358 179 1340 716 286 176 410 434 868 358 933 286 968
1ff8ff 106 16 32 64 32 16 118 22 12 12 61 41 24 31 83 12 142 12
fedfdd 409 448 896 5464 4700 861 482 3032 1364 224 1279 422 3376 866 1732 433 1776 1688 844 5464
fbdfe8 1656 12583 2884 827 8224 4112 3312 1166 422 1328 2656 5312 2959 6821 1806 2108 10508 844
ff9fe7 20 20 794 43762 12642 74612 25284 18653 31121 1588 754 12522 10916 20324 14128 28256 7064 63643 49381 1508
ff17e9 788 3152 10914 5237 1088 544 8704 2176 788 6752 1010 1637 2382 4764 2776 9342 3152
ffbf7f 8810 701 1402 4332 2166 16225 7262 5684 2335 2504 2804 3952 4157 2412 9426 2221 7238 1646 880 823 5662 15808
ff6fbf 1028 150 300 600 172 686 3260 562 815 1972 384 414 464 1028 1628 428 856 214 1591 514 2792
800020dbbdff 59151 4036 8072 23439 352 82169 176 88 19253 37027 14453 21023 34092 1691 48852 8539 6952 12213 29071 85783 1691 1691
efd7e9 78 846 2522 319 1720 638 430 663 267 189 378 756 542 280 560 1667 1887 690
effdff 69658 11993 23986 47972 26286 194238 52572 71208 9950 53314 19900 151 23446 34370 302 90588 32070 45294 142788 21088 42176 148804
fd8d78 176 88 44 56 252 44 44 17 34 22 119 11 27 325 149
fe3fff 265 112 224 101 7646 4506 2253 15659 1366 2264 2253 448 102 51 3169 9274 963 3852 17585 1693 408
800009fbffdf 619971 200781 242700 247107 335352 390492 163269 295584 147792 820552 352875 30511 164913 382628 360337 219884 722912 544281 263688 289083 119989 718249 158862 79431 238293
df94ff 965 441 1316 2632 1316 9639 5698 1316 264 958 2964 4880 479 1482 8540 741 1005 2538
20009ffffef 1554760 257709 379674 555732 121965 574564 223773 274193 46830 608912 548386 81802 425089 925904 530824 401156 563435 299348 1007391 182799 66250 132500 530000 135744 67872 203616
efdcfd 107 1504 3008 1084 14609 542 7572 7796 647 1887 276 3988 7700 997 1510 3020 2052 1994 13445
800040df6fff 141948 12730 25460 50920 40128 20380 220945 22435 198448 24490 49612 66894 30856 98362 61712 122792 119701 26257 52514 122794 239402 632 632
cf64ef 816 69 222 444 72 187 152 20 437 226 892 40 15 272 20 80
fbbfff 1507 400 800 1100 2264 1132 566 1550 566 5158 566 1600 738 369 1312 2624 2296 1312 1640 656 3310 2952
efdfff 1111 1111 2732 7375 9817 12404 6202 43456 14991 1597 5816 5464 2622 2112 4224 8448 11652 23490 2112 40644 11528 5244
200120ff7dff 816589 68333 136666 304808 243474 337392 259068 152016 551806 183758 273332 230606 345100 172550 459594 26888 133496 297116 14142 210424 514902 922424 30124 60248 90372
800009ffefff 374164 119895 163354 212054 143976 129839 227672 71988 133084 66542 451743 151514 159175 171530 114654 280132 230279 95996 316672 167156 123662 94383 492186 76436 38218 114654
9d7dcf 29973 3494 6988 66 20123 14604 100 2820 2080 6763 13344 6372 13162 6763 23804 2520 7520
80040ff6eff 197742 17509 35018 70036 61134 39266 323858 87472 73274 71452 33602 39469 140764 78938 140478 82574 319448 45644 12350 22822 127876 17398 17398
5ff2ff 49 7 14 28 14 7 56 7 4 6 26 22 12 10 36 3 63 6 2
bfb7ef 9310 684 1368 3812 14838 6256 2312 424 2138 2248 3825 4801 1285 8347 1394 5576 14262 1038 2076 786
fffff7 79761 23299 46598 247824 19504 9752 118158 39008 38292 66832 93196 63976 31988 39502 47016 69544 24488 48976 34942 92752 23508 128632 176900
a00120fdbdf7 885 111 222 444 1768 730 657 1939 1000 496 332 442 668 660 584 950 332 1684 552 2048 292 584 432 444
a08029fffdff 6236892 934308 1720246 2453992 1527890 3229766 812716 406358 4478074 2811232 490908 190776 2395276 2864902 1749604 3761646 340450 900396 1971210 1200110 1136336 2644768 5946908 148370 74185 2166822 763945 97542 1527890
808201dffff7 250 101 107 50 228 106 16 95 170 121 28 28 121 95 170 106 16 50 228 107 101 250 95 69 69 95
888029dffdff 1499580 387137 599746 742157 538579 1370843 798300 201002 94104 404366 176049 16212 638589 664594 489759 978159 157567 582320 1933720 338212 216158 796573 174528 87264 418941 195543 391086 94104
fbdfff 2217 2217 5630 2815 21138 9024 2236 1357 1964 6668 3928 2226 5394 4198 11428 2697 10788 13421 1344 2688 672 8790
deb7fd 570 78 138 18 463 36 1576 304 286 797 204 444 660 393 684 282 342 171 1086
8a8009fbffdf 1877637 697059 849346 854947 1033300 913272 361768 526927 1803579 1053854 547481 45673 556293 1123384 1026437 767940 2146744 1491232 440033 353139 483480 2084815 544772 272386 26587 210470 53174 526927
df9cef 2 1 5 10 45 24 2 1 6 4 10 23 2 4 42 2 1 8
a0009dffeff 16133 3371 4730 6442 5027 960 1206 4111 7562 4820 2192 559 4667 9548 5254 4113 13500 3656 4589 1828 914 7926 2012 1006 1966 1052
d3bd2f 150 27 112 224 997 18 506 28 94 87 260 520 65 18 130 888
800041f7ebff 45883 7721 11658 19532 18074 6928 75256 3464 1732 31133 18654 12387 29559 3784 20990 28423 19093 16797 12604 21993 74405 3784 5989 9773
9608d 8 2 4 1 4 2 8 1
84211ffdcff 143301 41815 65992 41815 190065 130196 54369 17183 73525 12505 18092 101032 55770 21094 74156 45003 230901 47010 44668 23505 109535 9713 9713 4349 7925 15850
dffdff 31257 556 7860 4192 2096 9106 1048 524 3116 17270 1187 1553 13076 9324 5572 4764 4042 824 2996 420 4662 30979
98011ffff77 1051722 477601 642520 404964 510700 499057 170268 382063 365490 220280 56324 517797 312682 585168 520204 411876 234923 1082560 120504 6085 60252 816290 312682 156341 382068 28985 57970
88020ddfef7f 48140 23971 24284 28486 26392 23449 30284 12172 20164 23072 9251 23543 24284 20082 30580 30389 17668 47512 15556 13864 46187 21870 1788 3576 1272 16334 12172
ffeebd 48 50 100 232 1112 156 419 464 303 112 14 128 224 320 112 340 112 299 112 1111
980140ff6fff 879460 84486 168972 337944 316948 200717 1468637 342866 121518 363926 188921 53678 179470 615504 358940 640070 353396 1298830 284266 149214 78080 570303 84486 3743 77810 3473 6946
ffffff 15656 1570 3140 6280 4732 11872 6400 5529 972 3064 10259 2366 1012 5432 7642 4048 9852 2236 4926 2463 13420 4926 2463 13420
ffffaf 1586 79 158 316 4520 2952 2787 738 360 1209 132 514 1125 264 896 1528 1288 1680 644 4169 448 2017
fffbff 12832 2438 4876 9752 6672 60468 13344 6672 23140 26688 17555 666 1082 9978 1332 14164 26996 11792 9420 18840 51776 7082 31309
808020ffffff 61351 7894 15788 23785 15582 32221 22492 11246 5623 48388 33068 7938 4117 26065 30879 16655 40222 6223 10820 25359 22816 5410 27902 68908 23373 7791 15582
980029ffffff 4726 1168 1854 2985 2485 8215 3561 1093 875 2082 1920 38 38 1920 2082 875 3561 1093 2485 8215 2985 1854 1168 4726 482 241 1409 1409 241 482
ff03e0 26 6 6 14 2 12 2 6 2 3 25 3 1
d7dff9 633 108 50 1518 100 3130 590 540 1670 160 139 880 278 660 602 1760 880 440 2860
9000a0f5ffed 95968 8645 17290 143414 39154 114416 56721 60810 28791 1437 20900 48640 59583 41800 76380 70526 53403 52188 43085 100141 46377 4596 16991 33982
fffbff 394374 46816 93632 187264 87646 336879 175292 222066 30633 34886 61266 18506 171200 157852 74024 323894 37395 144504 72252 500243 72252 36126 62506
840100f7ffff 3192420 313655 627310 1254620 768772 2255178 1460912 1394344 2124921 2626458 1305665 116270 306938 1330641 1855062 613876 2354344 1197890 2142460 452629 1569146 1116517 4501022 995832 331944 663888
f7feff 245280 25686 51372 102744 33504 200831 67008 8832 89016 158688 13801 12696 105036 101862 50784 197376 24819 98688 43176 37008 49344 275973
800040ff6fff 723460 76673 153346 306692 237038 152534 816382 329424 164712 82356 713482 252173 188173 458614 376346 607462 364702 101148 352682 329018 50574 1179553 145230 145230
efffff 1044362 93897 187794 375588 64282 868392 300169 412544 3167610 926378 1788474 109169 80556 464281 405628 322224 848006 474684 346975 1798208 899104 449552 3249441
a00029ffeeff 3186744 517300 906588 1621158 1439354 6757536 2297402 3042904 855073 1772718 477685 933484 1863972 192018 1802962 280676 3815850 2101256 1243959 3245722 1243959 6150604 128012 64006 581306 386662 386662
fffeff 40081 3576 7152 14304 10095 23855 20190 33228 134474 74717 5953 2785 13434 20286 11140 24083 16815 27138 40422 53706 7118 20211 130487
880220dfffff 2455575 269609 539218 1078436 755731 1756413 1241853 1268175 813408 1511088 1375611 152162 111315 867543 1207108 445260 1623771 419611 1546673 1242101 1706358 1259883 2787656 269609 950503 406704 813408
8b402dffefff 147820 74538 74538 84851 83595 78153 103459 18342 25682 71574 60364 8413 73282 74538 64225 86107 90293 54103 115664 70368 39612 24234 138903 70325 5046 10092 2523 1054 4216 2108 71752 8856
db9aed 31 10 20 499 946 473 1872 40 41 144 288 47 529 870 1784 188
cd6aff 3426 487 974 1948 170 300 452 226 604 600 1632 1307 3906 189 378 793 982
f7ffef 22080 3220 6440 12880 3680 1840 920 8876 920 25821 4140 276 6839 11745 1104 16592 6040 10976 3020 12415 1510 20300
c169ff 2366 317 634 1268 38 132 66 33 33 231 1271 778 2718 66 285
5703a0 18 77 17 38 5 10 40 20 75
1600d 4 1 2 2 1 4
dbfedf 5257 532 1064 2128 266 31556 15778 60462 2650 8953 196 2289 2240 784 4382 2191 19431 25253 58271 13609
df7f75 2767 868 1356 2100 616 3561 308 562 77 434 2517 180 308 868 1556 955 434 434 4529
800009f3ffff 22460 7086 10168 14330 10210 11332 5666 2833 6173 2833 29059 4488 1132 11924 6322 10534 20714 13360 3340 22886 3340 33086 4004 2002 6006
cfdfec 622 1244 3758 2436 1218 6647 3628 609 2488 793 171 1586 2319 1597 682 4747 7355 3400
bb8477 181 181 362 2768 1056 1384 1452 864 54 432 2872 216 1272 1674
ff67f9 56 232 281 464 232 2299 1314 116 84 112 56 173 636 1272 159 318 2212 28 112
cfbfed 484 176 452 1881 528 264 1133 1540 66 420 126 534 252 504 474 619 734 2753 948
f7ffff 232128 35566 71132 54238 173499 37344 3154 736 15625 9520 213798 22451 26190 189526 104760 19994 33089 27596 13798 6899 35198 52380 359761
ff6fff 2129 285 570 1140 624 963 3144 1572 10434 5325 786 1356 828 1016 1656 1650 1644 6600 618 822 8469 5025
ffeaae 188 749 1498 10288 2572 5144 2996 370 185 1116 2052 4104 1026 3598 492 246 5390 4856
ffb8ef 411 54 108 216 1000 70 500 159 33 324 132 264 204 114 57 627 57 91 615
dfeee1 190 1056 264 132 266 264 264 193 3 122 241 295 134 27 241 794 386
800020efffbf 825002 87661 175322 350644 239407 1002264 67208 117700 134416 29425 377740 78812 717361 58832 197584 223379 268096 201968 100984 50492 281541 1227740 128170 128170
808009fefbb7 1791 742 742 904 2468 15292 2621 7646 3452 452 597 742 3292 2197 3652 2528 1826 913 11180 8279 742 371 371 742
c00240fbdbff 16597 3125 6250 3125 54343 12500 14180 13296 10022 21524 3772 8226 21698 32190 6374 16452 6748 11206 296 13596 41948 3374 6748 2290 7832
800251fffbf7 405 165 226 296 324 236 206 165 505 99 32 208 104 165 119 332 109 124 248 92 435 659 104 52 52 124 332
c08201fbfbff 6547124 2552328 2856106 2853621 2186261 2430235 2183972 2458181 1838237 6205791 1679528 322004 3672792 2248550 4146607 4164989 2753847 2230625 2947153 408069 4364666 6532082 2248550 1218293 610041 1514097 1342705
800409ffffff 65728 18438 23226 30366 29379 37884 32571 22470 25662 27258 58592 5166 1933 24183 34824 23818 35219 47901 15643 35402 35484 23067 1637 97629 13650 2436 28854 44940
d74eff 397 82 164 328 436 218 2072 218 968 544 259 315 283 1196 375 750 1500 1267
cf6eff 64428 8931 17862 35724 38298 19149 129204 40872 16968 14787 7020 23803 31694 20850 81285 11122 41286 31755 151448
ff2fff 1700 700 1400 2800 1988 7100 3550 1775 11450 762 925 3900 1000 1012 2024 6586 2583 506 11450 10589 2300
fb87f0 140 70 35 127 35 275 35 29 58 121 29 148 29 209 94
7e0fff 3 3 6 12 425 240 120 894 55 60 60 24 224 522 28 112 273 743
efcfff 10376 4604 9208 18416 72417 48308 235422 24199 125548 24154 49268 26456 15330 9558 25669 81998 58970 20477 105026 226322 105026
200120ff69ff 96524 10769 21538 43076 44776 30966 48684 35409 75801 26401 64548 21207 24900 38733 22134 36520 3872 43157 49777 129096 11067 22134 33201
848009ffefbf 89674 31071 45240 60152 44056 53565 48464 24232 12116 159894 22872 44837 30668 30328 76248 34547 36902 36336 52092 86602 9084 153692 16902 8451 4975 9950 10428
ff26ff 1057 73 146 292 146 1442 316 268 1342 817 984 804 492 1704 264 744 66 132 709
87f7ef 890 139 278 556 222 139 166 58 108 332 26 204 521 104 977 52 838 166
f7dff8 2334 878 439 3245 81 1299 124 72 320 24 96 192 1176 2304 96 96 4320 48 440
3fc6ff 12 4 8 396 788 394 2999 1252 289 200 192 384 768 1702 135 84 2164 913
cdffcd 1120 560 1120 2240 1120 7461 4480 379 1120 178 451 287 356 985 2093 4582 9192 1476
100090df7cff 341663 28084 67068 43248 11552 21758 18312 51362 184966 17833 23283 186264 93132 31696 17942 19902 10072 40556 46566 316433 1116 14866 15982
40009f9ffbf 10287 1974 3312 5670 3307 11860 19136 9344 99752 54180 5301 1655 6658 636 7574 11343 27680 55360 6920 13840 92457 636 318 954
400a0ffbbff 31864 2638 5276 10552 6104 50552 9618 6518 11794 5690 5690 3204 26022 12816 23148 10140 39534 5994 3411 15205 3411 3411 1656 828 2484
3ffbef 2366 373 746 1492 618 670 193 980 159 309 116 949 928 464 2366 232 1305 116 58 1372
fe3bff 1006 126 252 126 126 504 2861 1008 1764 252 163 352 528 1408 245 704 352 2872 352 1375
fad7fd 660 381 158 785 79 23 23 23 461 762 31 248 628 281 314 438 314 124 977
800020f7bfff 177172 15231 30462 60924 38848 274409 19424 9712 31786 9712 108270 68880 17824 144117 71296 125820 55217 18762 40836 76484 40836 253638 16772 16772
880240dbdfff 1247 245 490 245 2385 980 2830 904 1450 3262 1580 266 790 1336 1822 1018 2036 1242 2172 1680 3788 462 1320 594 1188
48009ffeebf 3600 1800 2252 2590 2480 2712 928 1142 2312 1002 1800 1348 1914 2700 2248 4276 1124 562 776 562 3508 1348 507 59 1796
efb7ff 35708 1893 3786 7572 3786 55637 8116 7028 34796 14378 21184 2102 31713 8408 28112 15331 42964 18360 9180 4590 33124
876bdf 268 7 68 136 4 5 16 1 55 4 138 69 277 7 14 59
fe63ef 328 44 88 176 24 3404 942 1796 12 196 88 1840 92 554 179 3125 277 463
ef66ef 3823 507 1014 2028 233 1806 919 2089 1838 1864 1452 3141 2080 986 1040 130 520 3044
5802c0 2 1 4 1 2 4
1600d 4 1 2 2 1 4
a80700 4 1 2 2 1 4
400a0ffbf7f 1241906 85407 170814 341628 216480 1827230 409260 135207 352734 270414 153534 111526 1044973 446104 875538 380440 1567616 228140 142999 12192 62336 332750 91332 45666 136998
560af 28 4 8 16 4 4 13 11 31 9
ded777 1187 657 1314 4931 3208 298 530 990 1442 370 1480 3457 740 5560 984 492 246 1228
edd5ff 151 92 184 92 685 136 68 34 180 486 59 236 472 97 76 166 96 118 788
800020fbbbff 23862 1054 4506 9012 5303 34358 9040 4520 1594 19831 10316 2398 22808 4796 17283 8570 4884 9768 2253 9012 41624 1594 1594
888241deffef 14849 3121 3710 3887 4232 15355 6580 9300 17918 10981 1678 2601 7439 4220 13937 8744 5305 4810 11298 10299 22958 2532 1017 7619 1001 867 9300
8c8009f7ff7f 1746111 858211 1084970 1079902 882415 966128 168836 364476 1817737 728952 342409 7965 879935 631452 1121898 1293319 824768 2290794 500570 553039 399652 1536755 631452 315726 142860 356217 149367 298734
110040fbfdff 616495 61145 122290 244580 114924 207272 1370058 779093 313292 845638 51818 76759 321541 157050 307036 527754 379784 228561 1450880 189892 94946 992402 115907 38569 77338
ebbfef 11290 819 1638 3276 1064 28148 5320 44582 21084 14020 1330 2878 7593 11512 12308 9430 26208 13104 6552 42986
fb4eff 732 40 80 160 136 232 3464 1038 116 1916 116 692 184 1996 770 195 1041 385 2767
fbf6df 929 18 36 72 9 1822 444 1025 986 95 210 606 380 325 1002 540 78 135 270 1700
800009ebfdff 227318 44997 65124 92943 60062 62692 422175 126958 63479 281582 111233 4413 75749 127029 54957 134650 226171 131738 280387 64674 458795 24870 12435 37305
8e8a01dbffff 60412795 21316822 22249059 21158701 14950546 10800394 31872628 15232671 21105785 47095610 23781562 2563659 1165509 27101400 31213649 28001453 29697874 35081310 20377193 36225419 28665602 55010823 20384585 18430008 3231211 2954832 738708 1477416 12537852 24336996
910141fbf7ff 8625 3184 3074 2854 3354 4013 6708 6221 5562 4122 4858 305 3526 4904 4514 2964 5793 4903 5562 5562 4826 9716 3294 1944 972 489 1599 4122
857dfd 90 14 1 1 12 6 38 4 10 28 16 40 20 32 32 64
f79f75 10 16 118 48 114 49 108 49 32 26 24 22 8 74 105 4 209 72
fa0fff 5 5 10 20 40 236 118 480 118 713 432 75 214 148 482 231 592 585
fdcd75 100 35 292 772 320 1366 143 356 65 130 62 198 782 66 132 1433 516
fcbfef 711 173 346 692 4488 2466 1233 8821 444 1043 853 109 429 436 1870 5195 523 2092 9867 749
ffbfd1 56 48 1069 208 220 562 55 26 28 28 32 92 512 81 268 24 134 959 86
200120fd6fff 37680 2858 5716 11432 22516 238240 135800 68596 467433 29184 47683 71106 174 34648 348 97660 275028 27541 114340 519383 69122 696 1392 2088
800009f7fff7 3533 308 264 3171 220 5638 2819 13527 2819 22812 10748 1889 1336 352 8084 607 5580 5210 5498 9285 5498 22520 352 176 528
c00009ffffbf 5521316 1357741 1613102 1572634 2666336 3423741 2278799 13377325 4557598 2981773 4479853 369152 1068789 3828014 3130178 1217236 5038973 2099456 2778339 4106445 2114286 10482223 7597127 1102380 551190 1450233 203337
c00240ff6fff 2226196 262388 524776 1049552 992680 2246844 1879996 1749706 1423339 3889042 454537 1204244 553212 1410596 1106424 1694120 1981360 2292622 1179567 90486 3922385 3672528 522444 1096972 1100688 518728
800009efefff 334196 86206 118940 157672 114680 57340 28670 640546 28670 14335 194983 36210 113700 187762 80208 200664 214176 347534 50166 127104 53544 437590 53472 26736 80208
857845 5 1 3 2 1 2 1 2 1 4
f90fb8 3 16 6 8 3 24 12 8 13 2 12 9 36 8
ffcde1 20 123 664 246 166 192 134 40 20 69 118 236 59 594 59 270 80
3747ff 312 32 64 128 178 89 903 89 457 356 16 280 62 446 306 306 1224
800120ffffff 1161965 98081 196162 392324 340303 753274 538160 376762 1728969 354642 322921 259479 75947 336093 651844 303788 596239 457962 1023606 510236 33729 282822 960135 1290641 107682 215364 323046
bb86f0 22 192 81 48 48 66 14 34 68 185 17 87 52
400089ffffff 759330 75318 100084 124340 182086 698748 401796 2005817 1110566 420753 259038 263578 9602 60338 664624 114236 85798 503924 1124128 80813 342298 261485 1353094 1801114 50552 25276 104844 180672
480009ffffff 9983 1230 1794 2589 3008 2984 15685 2627 7150 1862 407 4453 407 1862 7150 2627 2984 3008 4453 2589 1794 1230 9983 15685 666 333 333 666
fffeff 111680 7266 14532 29064 53260 14240 295876 147938 614375 201 99254 10288 17866 76260 41152 25444 9736 25516 161834 298224 6379 580333 134654
ffffdf 958 56 112 224 398 1458 435 5221 2916 213 740 90 160 652 360 230 100 1210 2837 151 504 5293 1144
800080df6fff 462454 36801 73602 147204 70274 331368 219748 1232565 67582 687080 101049 63201 112067 313586 224134 407722 461312 45897 138432 994143 795635 40546 40546
c0024dffebff 528368 159837 183241 231639 196757 197321 195327 229182 156238 440786 106424 199887 305077 134843 266521 271741 342371 83294 245344 39204 77482 659356 135638 795 1590 41647 83294 138096 124868
ff7bff 3490 483 966 437 752 998 934 4666 1868 1408 1408 739 1512 756 1163 1834 1122 1488 561 4771 561 2903
dcff81 18 101 20 20 53 5 6 14 2 2 52 11 26 13 91
a00009fffbff 96334 32385 38814 38694 58598 6402 65431 303105 130862 85559 85559 4142 22097 63666 55502 27074 52026 66187 85833 42827 305212 42827 174350 25956 12978 19467 19467
800140f7ffff 203252 22459 44918 89836 145290 87168 628087 87168 369195 171698 151894 48901 33696 65067 82030 134784 129446 258892 181627 181627 620770 96438 265489 29046 29046 58092
be0eff 2 2 4 8 80 40 20 144 8 16 13 32 84 8 32 160 21
820009ffefdf 1633120 852380 865504 785438 965722 586244 293122 146561 1119566 892956 188535 669048 950948 945570 605154 1050176 760936 357654 425117 190234 660000 1714311 839256 106314 386506 559064
a00080ffbbff 2117 321 778 1556 778 4830 3112 15080 5432 3862 3862 136 1796 272 3324 1000 3456 5452 1926 13936 1926 8504 792 396 396
dfefec 5 10 246 20 808 94 220 439 60 19 14 38 165 129 420 104 210 105 698
120009bfffdf 24302 9708 12240 13716 15192 6960 16503 6182 226 9336 3480 70 8019 13681 11044 12380 27572 6508 3572 22409 3254 9336 7176 3588 10128 636
280009fffeff 39168 3900 7328 13948 4112 58970 22218 18082 18082 10956 3782 1904 9388 24448 8324 12356 15798 6355 50413 6355 28195 4280 32730 472 236 354 354
f7f7ef 8294 1348 2696 5392 13801 3632 7916 7264 1979 2490 1146 812 7280 2292 9440 1353 4720 2360 15235 1146 9028
860001fff7ff 734318 273596 253411 213041 301527 6585 288782 158937 921740 606656 345531 34344 260684 459475 431157 193243 243643 448714 243721 99460 368748 314219 1006716 293781 4999 29092 259690
faf737 285 40 80 160 35 30 64 60 25 180 60 80 335 8 10 20 4 32
dfffb1 87 1 2 338 68 68 178 17 7 4 76 28 13 14 168 18 84 42 305
820081f7e7df 379 190 175 145 171 119 221 205 232 162 162 232 205 119 221 171 145 175 190 379 205 33 33 205
400290fbbbff 382404 39498 78996 157992 306190 189220 101835 395623 101835 645457 97864 29644 313262 118576 222702 146592 161646 249834 161646 496132 596880 14450 14450 14450 43350
ffbdfd 6468 2808 5900 1388 12936 6468 3234 22587 1897 5332 904 4848 1808 3616 2384 4768 13962 623 3576 23685 8844
820009fbefdf 362462 173428 208254 208605 247747 191043 253264 126632 63316 887379 82441 119382 208254 207903 169463 428149 252520 358859 402074 63130 594837 138602 69301 61722 146181
f7fff7 2687 416 972 1068 534 5578 534 3338 2136 1944 133 139 880 1112 1344 1120 2240 1684 1684 5392 556 3189
ffd4ff 9020 6342 12684 12552 56628 28314 14157 100704 29130 1500 9880 19760 10160 20320 59877 6350 15240 93644 4940 27860
fbfedf 6732 612 1224 2448 4896 9180 17136 77041 40964 3027 1400 2100 2620 5600 2800 10144 17760 38252 3893 8880 69811
a20080f7deff 1370 291 1194 597 5256 2318 1288 4548 1629 2366 1629 1477 1918 1996 745 3050 1700 885 3732 885 6098 210 70 70 70
d7dff7 77425 23712 47424 229791 115042 28784 221408 57568 43176 177220 17990 40533 114440 133496 35691 81066 190768 95384 47692 300470
20009ffeedf 11156 5946 6284 6234 8282 3558 6440 1779 5920 1779 4534 6284 6334 4186 8272 6822 2764 1382 4749 1382 10669 5608 726 6334
f7fbef 61092 9126 18252 36504 11916 14706 17844 29412 7440 14880 2040 33606 16320 8160 35512 29660 14830 7415 58973 7328 7328
1600d 4 1 2 2 1 4
a80700 4 1 2 2 1 4
880011dfdfdf 175402 47903 80191 47903 315800 144767 45818 28486 23800 82387 9597 72915 70199 140398 72915 246196 61079 93326 62278 41549 141199 15615 15615 10410 20820
840200ffffb7 25930 1796 3592 7184 3498 355197 80712 101556 198542 17589 12238 23792 11896 17284 7876 35346 169008 129 105348 10488 57874 344317 15600 5200 10400
820201dfffdf 2641894 1074613 1063269 1040581 1087441 198784 996316 952051 2141842 1136523 354632 39708 1099401 1514129 1244789 1073137 2021482 1021472 255496 987563 969807 2460962 1085957 767579 901485 952051
a00089fffeff 90010 29537 45518 70702 58172 80029 107762 477987 127891 191334 127891 4600 51905 17524 38734 92432 45515 117090 142213 69676 283067 69676 474401 13556 6778 24190 22262 22262
840009ffffaf 3404 562 956 1660 562 23825 4658 5680 12914 1357 456 2386 168 2076 4232 350 10594 2353 6220 1594 3194 21955 168 84 84 168
b2c081f7f7ff 11261831 4942491 4897518 4883976 3913219 4694656 4935280 9022230 7111908 7447581 5819850 354203 5965137 4987464 6327872 6563139 4234354 7591876 6263578 6687743 7067662 12887512 4936528 3168632 50936 25468 101872 407488 203744 7315652
f797f1 7 56 28 260 28 16 152 28 7 28 56 152 24 28 28 238 14
ff9df1 3 40 20 138 84 10 10 10 3 12 24 84 10 12 146 12 6 6
900090fffcff 4053401 281898 563796 1127592 1170995 929752 676764 1508232 570820 212893 282251 2131895 1357357 1129004 105944 423776 794707 36761 729609 158916 547203 3398720 211888 423776 52845 582819
a00009ffebff 88887 54310 62960 57430 91982 106824 53412 26706 364792 19286 40082 22854 57383 68490 22878 108832 126392 184486 27208 273370 11487 63291 45660 22830 68394 96
800090dffeff 538621 37089 74178 148356 179089 115220 74727 437202 102195 72053 51322 43897 284050 173585 175588 109123 247132 135134 14443 63120 111128 472852 17117 34234 51351
b7feff 1209 187 374 748 374 187 1422 200 432 26 287 214 732 486 446 406 1052 223 226 6 1655
c7fafd 905 252 504 160 80 905 126 92 103 73 367 267 238 209 585 119 218 1051
ffd6fd 39856 9964 19928 16318 8159 69354 12708 42673 25416 3382 26510 13528 546 56815 4926 5084 9924 14957 59828 48876
c7fffd 44371 11950 23900 13716 6858 53347 3532 3532 7064 7270 3429 5703 21630 14656 13244 11832 31346 3311 17866 59381
effddf 90407 13461 26922 53844 57052 228419 32042 103699 135573 23462 7016 35842 34088 28064 64668 101272 16167 50636 186377 32334 208417
800120ffbdff 3269040 150427 677727 1355454 1581460 2013556 1307036 853690 3908262 753604 603184 330728 2411012 1322912 2045308 878916 1958004 1427312 69600 539544 1599324 3890780 200172 400344 600516
800080fffeff 6206492 374578 749156 1498312 2282260 1716880 1434190 3286003 931705 429220 410934 499276 3366632 1966006 1997104 876702 1167284 1758818 77211 583642 291821 1652746 5082488 1151500 1151500
fa6fef 60 18 36 148 244 122 83 122 1491 854 98 6 112 436 109 872 109 218 1414
fe43ef 360 120 240 480 600 300 1943 1200 217 240 616 1320 303 308 2325 308 40
fffeaf 26 4 8 16 6 7 7 13 4 2 16 8 4 28 2 1 2 1 2 1 24
1600d 4 1 2 2 1 4
1600d 4 1 2 2 1 4
edfffd 14616 1587 3174 6348 80082 40041 12488 148804 5012 34404 27180 3900 5850 3279 15600 7800 40653 80598 165788 708 49560
1600d 4 1 2 2 1 4
fff1df 6411 834 1668 3336 261 570 1432 1140 291 3642 2088 720 6633 360 354 348 160 696 180 180
effffd 41410 3203 6406 4242 2121 40949 8484 64496 16968 35469 2200 3614 9706 24887 14456 15798 13013 10017 40068 20034 10017 64338
ffffff 22778 920 1840 3680 22094 10900 5450 37783 2725 7360 9912 1182 4164 6246 11448 16656 294 13074 19112 147 21421 8328 4164 21570
eeffdd 3037 376 752 376 1593 160 2016 985 1218 40 218 999 1444 872 999 218 1780 890 445 2688
df669f 1280 70 321 642 4 339 96 6 666 363 1264 120 204 15 60 30 36
eff7f1 592 68 64 2448 637 1274 32 72 44 32 516 176 20 1242 12 621 2500 10 14
feffff 5306 476 952 1904 864 7064 3532 894 12729 535 3808 908 460 690 3680 1840 946 3490 7074 473 13675 920 5724
eeffff 42450 1593 3186 6372 3186 28757 12744 5128 54136 19264 34081 1282 5646 9421 25790 22584 3403 13196 38756 19378 9689 64316
efffef 806 32 64 128 32 140 216 2076 633 1138 60 56 142 576 224 112 80 116 1106 553 264 2096
1600d 4 1 2 2 1 4
ff6aef 2353 321 642 1284 215 392 517 196 196 1264 768 2694 68 272 136 68 389 68 389
1600d 4 1 2 2 1 4
1600d 4 1 2 2 1 4
efffff 1956 255 510 1072 188 121 783 494 7350 2145 4169 247 26 1017 658 52 2008 1161 373 3964 1735 741 7555
e796ff 13 27 1260 2520 1260 8849 630 315 1260 4438 1192 2412 4852 705 1206 3383 1206 5616
80009fffbff 686060 57204 109132 210350 113530 19348 334436 219146 85806 55885 55885 43126 176690 414316 180418 124560 58150 57544 238090 91528 278319 91528 192513 5276 2638 7914
eff4ac 95 204 685 588 568 132 6 45 264 443 66 40 80 28 132 904
f7ffff 824 199 398 1536 768 384 3871 384 2004 576 384 796 896 448 764 1080 2160 1057 270 540 540 2268 2101
77cffe 180 360 4460 8544 4272 27605 12628 2136 4231 2320 2590 1690 3380 7496 14992 845 26532 917 13474
100090fffeff 169204 7702 57790 122922 92776 138848 100244 260014 100323 30978 115580 34900 17450 66766 116082 201344 61640 133044 26726 90480 58041 250308 139600 30820 61640 92460
200009ffefff 19786 3472 6772 13286 6872 10186 5110 2555 25711 9962 8404 3436 9893 6593 258 19700 3558 6778 9740 6638 26810 1779 23805 172 86 258
ffcbff 2410 554 1108 2216 2802 11968 3388 2992 8216 1955 1955 4988 3328 1668 3336 834 10016 1664 10141 1664 1925
808200dfffff 1965126 177033 354066 414796 483415 2560352 258698 640088 1000236 2265632 1120464 230103 330772 990778 1128087 954880 404398 808796 202199 1584400 1357448 972060 2736191 880008 293336 586672
108009ffffff 73015 31560 41232 38688 48192 26052 13026 106799 30216 38772 36312 12048 3796 31230 28317 58960 36776 42707 26750 24316 119152 18388 9194 96326 21888 10944 10944 21888
ff4fff 66464 6640 13280 26560 13214 6607 92432 26428 13394 6697 40296 26788 59824 20807 41614 23404 93616 5705 11410 16484 65936
880020ff6fff 211700 21600 43200 86400 20330 80903 54739 33675 44526 22263 257019 70389 53972 136128 44296 55989 25633 127407 63648 108633 62475 268563 25633 6970 18663
810040fffffd 2222642 377566 755132 448877 904902 3893609 1091859 922952 2023986 894535 61769 173108 823989 847979 692432 1407603 586278 970755 293139 3212852 804702 469618 3315374 201801 67267 134534
cfdffd 609 1470 10794 5397 27894 20118 1130 72094 40236 2981 2940 6153 4074 8148 10143 6762 20418 32688 83753 13524
ffbdff 2120 195 390 2000 1000 5720 3610 1500 1000 1000 780 1388 537 1650 2986 84 336 168 4646 168 1800 5552
800001effeff 1316526 173631 257912 421340 210670 1358562 584768 79024 283766 146192 337124 355396 521265 355584 244596 997626 212230 186776 93388 46694 555676 1600284 89350 89350
ebffff 465025 47599 95198 190396 53876 106539 97836 457170 141547 144124 352048 56530 24136 199662 193628 96544 375188 187594 119326 383507 93797 534506
dbddec 48 96 465 48 19 48 254 24 62 14 124 234 31 29 10 62 436
a00049f7fb7f 44824 6411 10110 16152 10110 6411 21596 17790 5529 9093 2850 12210 26065 15468 2837 12210 2850 10107 40902 10107 12420 2712 1356 2712 3390 3390
808200dbbfff 49930 6223 12446 14180 12446 101891 12446 12734 39072 97412 46008 11830 7842 35865 42080 70482 25431 31656 53176 37300 112786 32136 10712 21424
f7debc 252 504 252 1927 208 258 1020 113 256 4 512 1032 131 256 48 146 256 1893
a40091fefbef 151256 70722 84935 13658 52861 16645 98685 90988 30835 30835 4948 75586 56509 37432 25545 95051 39887 32594 166131 32594 75143 56509 4697 1018 13658 24283 24283
f7ffbf 145497 1168 38552 19276 9638 37152 9388 3850 7166 80638 6141 10821 79184 43284 7384 19462 15436 3692 1846 12862 21642 142853
8c0011deffff 978747 370740 424377 298629 477168 461106 116691 181480 103084 124566 256887 37855 96237 526692 332025 383403 341016 918813 340346 247486 175285 470027 317103 136152 298629 51542 103084
a10101dffdff 825351 311405 323775 348515 270713 275758 174296 102458 424498 377220 39392 18205 395825 398951 371855 462727 390394 30620 242650 79390 333076 749688 299035 30620 11683 42214 275758
fffeff 53951 2208 15612 5764 6024 3012 23480 6284 3012 31494 3013 3955 28952 15820 2688 5376 10752 4340 14672 1344 4096 7910 53949
804201dbffff 8126 6040 4160 3538 1769 25521 1769 13527 6232 13140 8720 1202 4054 268 11828 16214 11994 4456 4456 12160 8996 19318 5004 3744 2916 5832
804201df7f7f 240438 63371 88441 96644 48322 24161 167309 166861 314540 221578 30520 99720 177067 138021 42187 84374 16587 66348 209461 173926 454494 24161 128370 14140 138391
820281dbffff 1264769 386816 488550 692018 437797 449976 268472 312278 890588 2101440 1196634 262271 104917 773036 285082 704750 1156073 668900 538126 1085616 982302 2452807 285082 48166 584542 38802 878988
80009fdfbff 321674 49189 76994 121912 32076 163896 90261 60760 86838 43843 43843 11180 84571 198118 76796 59782 45929 196950 43744 231793 43744 98679 21384 10692 32076
888229ddefff 13880 4234 5892 6928 2204 3004 5099 1214 1984 2476 4835 1214 5974 6248 4856 4966 3475 10008 4702 3343 9392 2576 1288 812 284 992 1984 1984
910080fffeff 7309092 937377 1874754 3749508 2514348 3979540 3443791 10008252 4667448 4202027 489330 270852 2991450 3109413 1083408 5526372 3218948 4913329 1340226 5279264 3041700 1706526 10693979 2908042 185676 2351014 371352
808200dfff7f 843254 82122 164244 242064 164244 82122 579970 217092 430656 356364 38544 70926 300843 389363 370128 99493 309705 88650 70896 444336 308592 747744 259272 86424 172848
810280df6fff 43539 4709 9418 18836 8196 10912 9178 56226 17867 36768 25433 3826 17830 21000 29476 36856 25560 7924 29568 20968 55726 7444 11108 6184 12368
900009fbefff 1135 608 619 598 740 160 72 482 163 669 593 65 505 619 640 456 308 234 879 468 474 1321 597 43 160 480
cbfffd 12864 3916 1958 979 4942 1256 628 1810 554 7832 565 1120 5588 4480 3372 2831 2240 1182 2240 14251
400a1fbfbff 587899 69502 136908 109702 70931 287496 15032 270672 157082 64934 68978 40657 147244 332592 32160 150283 66282 165772 83410 453270 83410 284056 2096 32160 1048 35304
880200df7fbf 229482 29400 58800 29400 14700 112852 110860 56268 108688 92011 12686 32286 123172 109196 65866 32286 19948 71312 120058 88163 192860 84402 28134 56268
a00089f7efff 15116 5299 6861 9414 7226 8582 3573 7874 7047 3196 6159 1598 7384 6170 4308 11602 6218 4945 4259 14502 3526 19031 3737 571 99 3573 834
ffd5f7 38677 7572 16644 51535 12064 6032 3016 34954 48122 5921 23684 31962 5921 15406 7946 15892 8100 16994 11842 74948
fe73ff 5902 894 1788 570 518 259 1786 466 3576 732 348 3268 1392 973 554 2216 696 5812 696 536
880a00dd7fff 16846 1267 2534 1267 6407 1267 6407 7204 3794 7728 5923 768 3470 10439 8610 3470 3470 4804 8332 6063 12754 5930 478 2136 4272
808129ffffff 297485 91059 131654 145272 115872 103216 79470 56843 233933 4400 157793 19782 484 121848 134558 119972 175640 61948 57722 115444 38140 141936 130160 338927 50464 25232 17108 34216 42340 84680
880200dfffff 464066 52280 104560 209120 136926 68463 619974 336330 161398 324912 251992 44262 44584 207533 248837 89168 370482 316989 135960 209442 346818 254108 550362 242097 80699 161398
808081fefeff 19098 4637 5573 7089 8936 5874 4343 14201 10191 10227 144 2670 8027 10061 12141 3997 7994 679 5528 9327 7742 22147 3701 2812 356 6157
99ca49dfffff 150531 27815 32631 33075 32631 27815 98331 42250 45836 93796 59458 8731 14817 55699 75199 91455 22999 55699 14817 53534 77328 61582 129771 21458 10729 21458 38378 4931 1541 1541 1541 29236 6164 56931
848009dfffff 238346 123021 151692 153068 166972 141001 12528 31538 70428 225878 140856 54052 7104 108221 94350 178732 153372 112709 336108 106120 83404 72046 257214 94350 47175 8791 72046 60688
a00121fffdff 242577 96227 113347 147587 146446 97172 148221 131232 320778 187386 30831 21161 125189 79107 163751 111926 125140 114243 157532 32014 202186 150110 379445 79107 14073 114243 70954 136469
880220dfbfff 501400 73132 146264 292528 213526 1213280 450532 100120 189431 347278 345398 7896 131352 296916 525408 526881 81989 462480 448610 432212 307829 667108 134524 140645 91723 183446
8a0209dfefef 2038894 690050 818721 1019255 170443 921485 636362 492745 758618 821625 160705 810798 1099425 618187 434376 1373509 682649 641362 696761 594753 1577083 561379 56808 163865 193757 95550 492745
200120df7dff 802349 75848 155228 93316 26596 45000 29178 16815 86004 435618 42291 55613 444904 222452 89832 66212 4452 55975 13214 111226 744363 2226 4452 6678
880200dfdfff 2662 1291 2582 1291 8798 5164 2572 2396 3667 6734 5136 366 2097 3468 3958 1371 4194 4448 3144 5405 4536 10038 3833 166 3667
808201dffff7 588 234 258 165 218 202 146 220 385 299 45 45 299 220 385 146 202 218 165 258 234 588 210 141 141 210
dfc209dfffff 47748836 21895050 22751728 21553326 19849100 17568982 13044598 12941998 12768246 26917508 15889028 3051098 172284 22934442 23785432 24639266 23602120 24870590 24834738 15888570 21771842 17270044 36210170 19748096 4003161 10442956 1290276 1489149 3570120 2580552 1688022 7625880 1590984 795492 13563738
faef3d 40 18 190 95 527 95 1545 918 52 116 58 464 116 116 870 116 232 1392
fb9fb5 2 60 6 120 73 26 596 356 43 62 64 2 128 5 342 32 64 583
efd6ff 470 32 64 128 370 826 413 4112 923 2458 164 602 328 214 1204 2194 301 301 602 3886
fffe5f 4076 565 1130 2260 2192 10241 5331 5644 565 676 2178 2009 1352 3680 3594 775 2414 1695 1550 1840 10241
faff3d 3199 908 356 178 1290 178 1408 1822 89 279 1448 1116 784 328 172 808 558 558 3377
fffeff 101308 9112 18224 36448 9988 4994 61608 31824 83357 63648 2497 7468 42656 42072 29872 77844 11362 20744 41488 5132 4913 19652 119805
fefedf 14729 1017 2034 4068 2034 8778 4456 22032 13195 1017 2104 4996 6968 8060 4996 2104 7888 7716 1972 3944 22612
fefeff 14060 682 1364 2728 1364 6048 5456 7547 39491 20746 1364 1844 3319 8510 7081 2397 4794 11304 17814 2826 5652 35309
fffeff 16158 1508 3016 6032 1354 1508 2538 4768 11771 9536 1269 888 5418 8344 3552 1776 6414 8172 4856 1540 607 2428 15463
efffff 51648 5712 11424 22848 20596 69670 34835 241886 118744 13946 45696 16010 7104 10656 28176 28416 28656 59646 140241 7164 262006 14208 66742
efdefd 61978 25974 17696 59794 21116 10558 122205 33305 63098 4424 9714 38856 77712 32786 46144 53432 12759 16393 19428 112924
effefd 12121 2800 1644 1952 976 488 2138 122 6870 411 841 5528 3364 1200 852 692 1384 426 1790 1682 11763
ff6fff 1887 241 482 964 352 463 1335 2232 985 11213 6128 580 788 858 1576 1304 278 3152 6026 788 1576 10516
f5ae7f 440 51 102 674 337 2910 337 388 1818 287 389 778 1795 133 389 303 389 3168
f67eff 16128 2702 5404 2702 1351 2387 315 833 2702 11378 2260 2072 11924 4144 1036 2590 2072 1138 2072 21114
efd6ff 3246 716 1432 2864 2482 4248 1890 17106 2186 10631 348 2878 696 3942 5810 7678 1260 7872 2905 13412
f58ebc 30 68 34 232 5 32 147 25 54 144 27 27 27 27 267
2c009fffbaf 121112 19428 28956 49002 13983 16953 44610 16953 16953 3784 36333 71467 24046 17468 17232 14498 23172 14498 67782 14498 23172 6930 3465 2970 1485 5940
af7bbf 7136 906 1812 906 4771 4142 906 2265 906 906 430 816 4984 601 1202 601 1257 8515 6250
800009ffeaff 744 210 328 518 370 484 594 185 185 116 356 270 138 666 288 107 984 144 353 213 215 92 46 138
a00009ffeeff 51113 14375 21038 30508 26792 13396 6698 86776 17132 35353 10414 19040 25410 11568 34224 47240 24282 8556 20004 23880 20004 79387 7712 3856 5784 5784
148009fffd7f 4099 2148 2766 2472 3432 4716 1254 1254 2628 1254 172 1779 1530 3748 1856 946 7804 1675 2359 928 68 3158 1530 765 765 36 1494
810100f7ffff 645212 73904 147808 295616 242110 138882 678259 192363 259908 602830 348151 33787 86216 321712 335812 172432 521554 311389 174956 121475 314258 192783 1106243 106962 35654 71308
3bc778 2 1 10 1 6 1 1 1 2 6 1 1 1 10
7bd6fd 848 361 1304 652 6380 3530 326 326 750 14 473 1198 3994 536 6358 599 1277 28
ff6aff 912 152 304 624 336 168 1438 672 168 31 360 416 944 562 236 472 236 740 236 603
48009fffeff 795 305 410 420 440 367 10 208 220 530 220 12 318 360 448 424 312 909 212 100 100 100 630 200 100 100 200
a08049fffeff 3826 995 1390 1380 1390 995 2930 2210 840 2630 840 504 1431 1496 3416 600 1431 504 1558 1029 1899 1029 4529 600 300 600 500 500 500
808149f7ffff 208766 75428 102040 114488 83758 48005 250081 48005 99829 135268 115370 4166 21576 111762 48816 175896 125510 150252 61434 61434 136860 96954 294710 48816 12252 12252 12252 28524 57048
800289efefff 39781 14842 20232 26286 23750 12718 7202 39985 7202 13138 30547 4182 16774 17617 14178 28822 21190 26847 13568 13568 23186 64115 9452 4726 1686 1686 17550
a40060ffbeff 133964 19362 38724 77448 45544 265294 127616 83078 53578 86044 27422 24404 90198 97616 107006 28768 142352 81406 44113 66793 44113 231305 13640 6820 6820 6820 6820
20009fffeef 157954 38283 65126 113092 26843 87504 87002 43752 103158 43752 1122 73883 56106 21648 22264 61383 118660 15578 7789 138543 7789 241701 11440 5720 17160
810291efffff 156792 49121 50936 76422 132918 59018 36842 207647 36842 83375 101908 19471 23420 84251 47306 119130 84984 111132 124272 49933 49933 97776 219155 47306 14666 14666 14666 14882 76422
ffdbf7 307 144 288 685 576 160 188 348 40 80 51 112 234 51 204 592 296 148 724 148 256
a48009ffebff 11580 5662 5898 5898 5746 5934 4300 4988 6004 2150 2150 5790 5554 5898 6050 5558 7912 3956 1491 11307 2865 3929 5426 184 288 1774 1774 1774
800249ffffff 13036 4880 5708 6732 4314 2789 9841 4390 2903 9955 10244 1920 2488 7052 7644 9660 2358 5658 2488 2586 5734 2488 8196 20360 4052 632 1264 1416 7364
800041ffffff 29387 8820 11696 17448 14080 12396 27565 7040 3520 47516 23596 2280 4778 15789 5944 25056 27512 5541 7172 21886 16114 7172 20856 47524 5944 10712 16656
868209ffefff 1597314 766960 884419 963273 906677 680687 567772 362906 241854 1041182 772638 75854 775272 704583 805565 1019869 1179437 1020208 120802 583786 215542 793990 1642482 649501 137445 120802 18619 246881 37238 605010
fffbdf 13188 1288 2576 5152 5136 25845 10556 663 2568 2568 1280 4504 6116 5120 7728 10336 2645 3864 20219 3864 1932 1932
100049fffdff 2823 406 652 1064 652 406 1399 1212 246 886 388 198 795 1584 1032 160 795 198 756 2798 556 136 1126 160 80 160 400
808021fbffff 12727 2651 6645 9274 5954 26533 5302 1308 11384 18574 10276 1321 4844 9261 2686 15334 12723 4844 7918 4844 9662 6161 33672 2686 1304 1330 2660
908061ffffff 38 8 14 24 15 85 44 27 5 2 20 10 10 20 2 44 27 5 24 15 85 14 8 38 2 4 2 2 4 2
840100ffffff 46772 4415 8830 17660 8830 25534 29560 26300 74253 47600 26395 3070 8796 27750 23403 17592 16704 17592 40944 26476 4673 29112 20316 85861 17280 5760 11520
920009ffefff 10240 4672 4956 5448 5208 4332 4968 5234 1392 666 3652 1392 5000 4956 4464 5688 6324 3936 3410 9336 2090 1167 5789 4388 76 1336 2884 244
810249dfffff 1125976 340407 351375 367032 232982 238556 348572 185344 100044 594732 369696 54087 34338 523267 557403 473070 569758 478540 22116 266476 242956 358548 782331 329439 6279 7372 14744 119278 238556
880009ffefff 271174 104076 148016 205828 174354 214564 151454 67880 99590 159718 145082 23990 133685 93549 90204 237302 137948 84962 351124 152266 101938 76774 305974 60136 30068 38594 51610
efffff 11974 1983 3966 7932 6296 19848 9924 65522 33400 3261 10609 10342 146 5003 4842 584 9860 19136 41392 4930 75645 4681 18838
fffbff 992 70 140 280 560 1050 228 4231 2354 197 140 92 138 692 368 184 1154 2124 131 270 4485 92 512
900181fbf7ff 14905 5606 5752 6044 4531 4570 2693 7181 7092 5860 5007 425 7146 7188 7160 8407 7230 1926 5900 6496 6178 11185 5460 816 408 824 5860
800090ffffff 11833907 1192185 2384370 4768740 9284770 6707006 4729917 17703788 3667880 3294050 7472859 1540871 1845023 3799845 4996854 7380092 4257674 9891762 5802829 32108 2817044 12594550 5754667 15407895 1376414 2752828 4129242
a00041ffffff 1784 363 544 906 1206 1056 2535 600 747 256 1268 211 256 747 600 1206 906 1268 211 544 363 1784 1056 2535 182 906 182 906
210009ffffff 3822 395 774 1524 720 364 3059 2230 1039 174 788 391 174 1039 2230 720 1524 788 391 774 395 3822 364 3059 16 8 8 16
840109ffffff 6748367 2366875 3253134 4285344 2562629 5650003 5671584 4995290 17832924 10294132 6235967 191661 337261 3880075 1644772 3569968 6682581 149777 9934872 9457996 2869036 7419906 5344933 18796733 1480616 740308 2684016 1634980 3269960
f7ffff 13190 928 1856 3712 12448 6224 39064 21184 3112 7616 8080 1856 2730 3999 5533 10920 6483 23627 2730 39256 5268 2634 16090
820009fbf7ff 14544 5809 6705 7902 6874 5508 3672 1836 9655 7344 6191 202 6927 6519 6316 9334 9940 5793 2026 7724 5698 15561 4913 595 1836 3672
b68009ffefff 64776 32483 35610 37490 35786 41789 31873 31631 7517 12131 27307 7517 32293 29356 33730 39194 29973 25171 22975 64569 20847 16489 51313 29356 4169 205 410 205 20574 205 11926
810100ffffff 9732 1097 2194 4388 2614 4226 3004 2393 10866 4900 4952 208 424 3892 4319 1696 7010 4126 4805 4864 586 4396 2914 11542 1782 350 1432
900081fff7ff 16358 5421 6074 7380 5972 4602 3917 14117 8000 8007 5509 634 7729 8610 6036 10056 5334 7379 2035 8014 8007 7265 14258 4768 3232 1477 6523
""",
    13: """
35d5dbc 2 4 1 1 19 2 2 1 8 2 4 6 8 3 2 3 12
257beb0 455 152 367 30 76 212 304 128 144 272 63 136 79 258 516
31d3db4 68 228 136 735 68 68 109 272 68 296 156 312 131 197 524
22bbf94 69 296 68 34 84 17 67 138 124 55 110 62 124 50 248
3ebb5f7 56 56 311 1569 60 64 320 159 329 622 530 331 662 265 526 3 166 1 2 1060
35fbbb7 176 176 604 4656 15036 7518 9312 3759 6743 1208 1736 1484 2968 4200 8400 669 669 21927 3663 3472
35dbfbd 464 134 268 1748 3496 16418 1055 1055 1419 1783 6992 606 8 2140 3494 6988 2440 4880 4516 9760
3afbfff 5160 873 1746 3492 10816 5408 33794 5408 32064 5408 2704 33045 21632 8984 4697 26542 14136 1730 12520 12520 26807 3534 50080
25dd2b8 8 4 21 27 16 16 2 14 8 9 2 9 12 36
373be90 109 34 107 17 56 68 20 20 40 29 6 23 44 33 176
35e1ef0 398 35 555 122 50 61 172 244 26 337 287 52 224 163 548
35c1cc0 10 2 1 5 4 4 2 2 4 2 8
3679ef1 16 60 11 32 22 82 11 46 44 48 4 8 21 31 37 35 140
3dfffb7 560 88 176 1588 5556 2524 3176 1389 2263 1096 44 124 844 496 732 1464 2928 391 645 7617 1407 248 1564
3ffbd70 402 200 568 284 284 236 100 18 18 36 54 170 340 43 43 43 43 954 312
37bbbf7 117 117 1904 10803 952 1807 1368 578 2056 1784 3808 3974 2304 4608 1987 3159 96 1158 12 48 7948
3eeb5d7 60 60 1339 4038 4890 1352 676 2704 2678 2612 1393 1306 2912 1906 416 1508 104 416 5224
3ffbd75 2 108 862 220 1780 722 555 447 216 210 100 200 190 380 760 23 191 190 525 1719 424
3d93ef1 8 16 80 159 170 499 85 497 340 8 32 255 166 163 332 246 652
20b3ff7 15 1 16 64 8 4 46 4 4 4 4 32 28 27 21 42 84
3619ed6 2 4 56 56 22 109 11 47 44 12 72 51 36 36 144
37d3ef1 304 608 304 2600 1386 7762 693 1565 2772 304 1216 1840 456 1654 3308 1414 2146 5656
3dbbed8 4 2 16 12 37 6 49 24 4 8 8 18 4 12 13 18 13 52
3dfffed 17732 3728 2796 2080 1864 9104 4552 22363 4552 30013 18208 4876 18556 1972 1040 2080 3836 5700 9752 8059 17532 11353 32236
35fbfb7 13 13 644 3812 11456 5181 7624 2864 6559 1662 1288 1327 709 1418 2836 5672 1007 1554 17136 6803 2654
20f3ab5 3 2 10 3 14 2 2 4 5 4 4 3 8 16
22bbab6 11 130 811 344 802 558 100 260 397 300 600 345 458 100 816
2dfb4b7 1883 520 1040 6285 520 5340 1700 2080 1967 1628 2208 1409 1048 3136 636 916 784 5636
3afbd7d 733 1651 5322 6050 1810 8088 3389 3389 905 3302 3577 1193 2386 4772 924 1848 655 655 10009 8620
373feef 32200 4025 8050 16100 26592 11468 14886 93296 5008 8288 29772 2930 17691 7554 11720 38060 20770 41540 16100 28920 64400
3ebb7ff 414 120 272 136 1524 476 238 119 367 119 635 544 634 308 616 464 134 114 268 114 456 1856
37bb9f7 4900 1340 2680 14384 4312 2156 1078 5405 539 5360 5076 2548 5096 4060 1056 2946 325 1300 3507 16240
3dbb7f5 851 2646 14893 3636 5424 2436 3408 1218 7496 5292 6375 2878 5756 3613 1524 3048 3218 688 5748 14452
3fbbbf7 2427 1272 5040 19301 848 14352 7176 3588 24390 3466 10080 7039 3388 6776 4097 2416 4832 14460 1510 3624 27410 16388
8000007fdbbdf 24352 6144 9608 4804 36432 17808 127780 35616 31945 34483 13856 9452 11436 20192 25572 21100 42200 10550 95919 10550 52689 43168 2680 2680
800002777ffdf 59876 20116 24092 23974 31808 35430 54418 27209 232535 27209 98371 84626 2318 15582 38000 33482 20776 68488 56744 89278 59304 74266 261426 16140 8070 24210
3d93ee1 16 64 14 26 92 13 105 52 16 64 18 34 32 50 40 128
2dfbbbf 460 132 264 132 530 2804 1155 928 701 528 66 224 500 1000 418 836 20 267 2577 500 1358
3febaff 17 3 6 3 23 16 8 48 12 14 12 14 8 12 16 6 12 3 23 3 17 48
80000275fffef 620642 80561 140630 250522 74273 162874 160668 80334 476427 80334 476427 290598 29966 219157 311450 150602 80424 248757 317678 174208 221885 221885 918278 20492 10246 30738
a800103ff7f6f 42748 7208 14416 28832 84076 432364 143129 149944 103191 51824 684 13048 22492 52192 92704 73000 124528 38132 100449 38132 370207 31936 101596 18208 3264 3264 11680
4000043afbff9 1035 984 7293 1736 1216 608 4024 608 4024 2200 2024 1927 892 1784 1409 2872 1552 1864 1864 7688 3900 232 232
37bbdf7 21739 15488 36356 165557 27424 21696 145860 15968 50428 5424 72712 45991 34360 68720 26121 65328 26172 32664 70328 104484 104484
33bbff7 657 657 5934 37644 6858 1494 30418 4038 1102 15858 1298 11868 13020 8400 16800 6510 14070 2100 4846 26040 26040
8000203fedeff 115648 17724 35448 70896 62144 35668 134916 694720 186239 191400 162989 63800 39824 58100 79648 116532 132200 221636 66100 294255 66100 555405 141792 42764 42764
3d53ef9 50 61 622 122 244 210 724 26 600 420 50 139 422 278 236 556 454 944
3d4deef 7 1 2 4 1 4 6 21 3 26 12 4 2 10 7 8 14 10 32
35fbff7 140 140 608 3496 1216 292 870 435 2209 435 2209 1740 1016 688 1692 508 2032 1860 930 844 844 3376
3afbf79 380 1016 942 561 2456 614 180 614 788 254 76 304 608 326 523 1046 1698 1878 152 1194
3ff8ed0 72 4 196 49 85 49 4 4 4 16 32 64 16 69 16 154 76
2abbff7 3876 2029 5878 35893 4258 2150 5276 2638 4728 506 8402 11756 11455 7788 15576 6651 13046 2090 4180 26604
3ebb7f7 2136 1228 4002 23176 3196 1996 4780 2390 1195 7564 8004 7452 4998 9996 4180 8360 1592 4379 398 1592 16720
3ffbedf 2130 716 1432 1312 9326 6440 32868 8217 12880 8217 2864 2082 668 1336 590 1980 6112 12224 3056 17713 3056 30593 6992
81000077fdfdf 4389 1946 1534 710 1366 3703 7482 3741 36405 3741 19521 13392 1206 3595 2358 54 8831 335 8413 14919 9332 9987 38900 2358 786 1572
23f77ff 589 51 102 204 102 1180 102 51 649 102 34 408 82 456 328 492 258 164 598 164 1032
2bcdbff 2426 80 160 320 160 425 640 320 3948 320 1224 1280 530 1816 265 1060 2120 880 1544 3088
8004083df797f 118592 7381 14762 29524 15169 203908 14762 155484 88386 56606 15364 95847 61456 85032 43065 37066 103656 30982 31490 25914 174702 814 407 1221
37d5efd 2152 976 1952 976 11234 8764 4382 23987 2191 8553 3904 3128 4892 5366 9784 11074 6085 2446 4832 21464
3bd5ffd 5256 720 1440 37 37 6122 7626 569 18966 52 15414 2880 5976 4610 5976 9220 6488 5421 6232 3244 11952
8005282ff77ff 105198 8564 17128 34256 19601 167836 19125 4822 3932 2980 17529 49618 11254 85380 45016 76499 31666 5545 33094 2028 7036 7513 145558 4946 1014 2028 2980 10968
3577bff 6927 796 1592 3184 1592 20892 5076 3736 1868 7452 2396 6368 1143 4988 4572 9144 5584 7716 2132 4264 22336
3fedfff 826 126 252 504 182 238 296 148 928 148 74 910 592 408 292 826 216 230 137 413 107 865 78 1652
35e1bb0 119 16 215 8 42 2 98 55 48 96 55 82 10 154
263bed7 263 263 1336 8636 1484 668 3206 334 334 2672 2674 1864 3728 1708 3074 800 5348
263bad6 27 219 1497 233 461 938 703 492 590 452 904 515 703 226 1180
3efb7fd 21 124 4 893 2 598 152 76 38 180 248 341 196 392 185 226 98 32 102 8 32 724
37f3fb7 850 538 1076 3798 15528 5773 7596 4603 3740 1158 2152 312 1442 2572 5144 1286 3293 1286 17283 12946 1248
3bf3fb1 618 626 2148 11451 882 5292 441 6718 4296 618 2472 610 2812 3800 2691 1214 6085 1406 10764
8000226ddffff 327787 124503 128672 76843 384620 584570 292475 3741419 749364 374682 187341 2167762 987879 115467 87817 120334 642369 914158 1647435 887731 1523342 457079 3732185 120334 60167 380 180881
23e91df 692 92 184 368 319 1401 62 687 638 600 417 284 381 550 687 1524
3cfbfff 10022 717 1434 2868 2864 1432 16694 1432 716 2071 716 11622 5728 1274 8031 5096 5420 5744 4098 1355 9551 1355 16392
3bbbbf1 134 114 57 433 784 306 1232 1454 228 254 280 616 394 474 172 822 240 86 1404
8001103eed7ff 117753 10055 20110 40220 33144 20969 174428 34783 17457 8794 53748 48569 23648 84050 47296 85667 56349 13216 26432 5437 21879 216056 8794 131 8925
8000903fedbff 782848 72194 144388 288776 247798 159996 1235396 168107 96251 280479 64021 326813 164877 545777 329754 503872 313968 59047 97310 170225 48655 208927 1424655 72194 24395 96589
26fdef9 8 12 6 53 6 40 49 3 17 24 24 16 20 10 17 14 39 10 68
25df2dd 3890 749 1498 275 749 11221 4334 3546 1090 3726 177 2508 3181 4839 3125 1254 6362
3fd5fbd 2817 988 1976 988 2408 10536 258 129 4712 516 3952 3805 2312 2834 4624 1624 985 1970 1628 1888 7610
3fd5ebc 656 1312 12 12 10484 8200 1681 2050 2624 656 2028 3316 4056 3316 824 1648 412 4143 6632
2bd3bff 663 38 76 152 1554 6869 3108 1554 13753 1554 5288 6216 625 2500 1527 3788 7576 4283 6842 13684
3fd77ff 1370 412 1354 2708 660 660 1077 12016 6008 3004 22955 5416 530 958 1060 2448 3317 3228 6456 12688 807 21252 4896
37dbfff 255 255 825 1650 825 2417 1982 3928 1964 13571 5874 491 3300 657 342 1314 1006 2286 4250 8500 1143 14543 3296
3fff5ed 6625 1362 3849 4292 19828 9360 4957 9914 1073 733 4412 118 1807 3496 2816 5632 1408 20017 1408 704 10618 8091
36bff51 53 232 113 71 38 19 72 76 44 47 38 100 102 25 25 50 60 183
36ffff9 220 112 1500 224 2845 112 1054 448 224 515 896 292 276 348 584 104 1256 1009 314 628 919 2420
37fbedf 2359 912 1824 912 11777 10042 456 3930 228 978 3648 3747 2696 5392 2777 3064 674 1196 3408 2174 1946 9992
8000007ffbbdf 7421 1866 3660 1830 17945 16695 3482 1741 7422 5134 7176 6367 5206 10340 569 7128 2603 6472 5997 6156 632 3236 19666 72 72
3efb7ff 2572 688 1376 688 6960 344 6558 1132 566 283 2665 2752 2372 1748 3496 1028 3592 874 1114 2228 960 1920 7252
8001037fbf7f 139064 57362 114724 127062 409880 214180 850844 237231 86117 332390 107090 229448 48290 33412 66824 85358 170716 304472 94598 392489 795535 720538 193160 18480 18480
8002003ffff41 39372 113625 92562 20568 12484 24519 32336 4632 6948 27792 18528 9264 48636 16353 37392 14034 28068 3100 31663 89056 4400 4400
80020037fffff 71532 6325 12650 25300 11992 143447 5996 2998 40599 42744 29196 73321 54192 12964 38750 39421 25928 64536 8067 26584 34759 29426 40092 37197 162568 15648 15648
36fff51 81 354 284 28 66 33 174 132 72 75 66 156 54 110 76 74 78 82 309
8002043fbfeff 234 31 62 124 922 62 31 382 286 186 678 376 148 203 148 296 206 203 148 296 258 110 238 1120 24 86 110
37fffd1 784 4733 3686 805 930 680 340 707 1360 796 668 680 1824 1317 372 778 186 1921 912 1279 3292
37fff6f 1132074 119274 238548 489442 54866 857843 891978 266044 133022 781067 532088 122398 657952 489592 244796 551042 642464 638057 75262 119386 321232 326813 1307252
36fbfd7 306 306 2822 19080 16052 3190 1186 9345 6380 593 5644 6562 4352 8704 3202 7644 2176 6392 2585 10163 13124
37ffb7f 12037 2260 4520 9040 19652 9826 37476 15088 15176 4913 6043 575 8159 1043 2300 3557 7114 14228 2751 6401 48211 18296 23396
37dffdd 76 2 4 244 102 28 275 56 28 169 112 78 76 76 156 30 68 136 43 68 73 292
377fff9 31 2 37 4 108 11 125 22 11 47 44 18 32 19 36 25 46 56 30 28 36 116
377ffdf 79279 10372 20744 42074 4869 61320 9208 125361 18416 9208 21967 36832 6979 35896 40576 13958 87553 6856 45256 48269 22628 35387 96292
80000077fbfff 64780 11280 22352 11176 107200 5588 95654 2794 1397 52267 1397 1397 44288 28436 25272 50336 20416 51404 3570 25702 50870 25702 25702 114160 208 208
3f7bf9f 1117 1544 4944 2472 22907 35236 16066 130439 70472 8033 10742 4785 3356 12168 4911 14640 29532 75130 6607 11788 131485 9570
1000203fdfeff 3258772 800992 1601984 3203968 4364580 6232616 3190800 12634436 4098653 3704031 149834 3516804 61388 1905288 491104 245552 1227012 2454024 4610080 1301504 4383829 14354459 11974042 3749188 148984 148984
8000007f7bbff 474042 84809 161440 80720 728050 40360 552439 130114 46126 392727 219868 306524 201274 196137 384096 67097 483465 271494 346851 309106 500 135747 821452 8178 8178
8000007efbf7f 956704 190628 347936 173968 1539880 86984 1435812 82657 37178 574272 165314 629232 408240 391156 748992 225764 797340 313288 268547 537094 276848 553696 1699600 33320 33320
1000203fef6ff 951709 346526 693052 852528 2194599 1950240 1025352 4364384 1040864 464089 1386104 249653 237020 118510 224387 448774 897548 1594168 499006 2464758 3888455 3648556 998612 100464 100464
80020037fffc1 38048 102666 12708 115369 25416 14376 67943 44160 10600 15900 32748 21200 21200 59248 4282 56192 16705 29764 29759 123088 3336 3336
80000837f7f7f 331656 16354 32708 65416 39164 468350 117920 480105 101328 50664 226367 189744 3228 312074 12912 277184 152002 479072 141848 159549 77380 98323 406204 12912 12912
3dff7ff 5780 960 1920 3840 960 940 6765 1880 940 4435 3760 960 508 1376 3952 1016 3704 2584 1949 1292 2203 8812 508 5236
9000203fd7fff 144460 42276 84552 169104 406464 296280 333060 1392908 185632 278213 226907 338208 222264 32992 69192 131968 185120 370240 450880 237816 919785 1041367 105392 575576 184208 105392 78816
8002403efffbf 22826 1174 2348 4696 35516 14668 28162 91577 46622 30510 160939 54746 11344 14378 6482 34824 18684 17412 36776 28635 44482 64864 35481 180422 9702 14398 24100
3ebffef 10796 1617 3234 6468 2140 1617 1046 4940 2092 1046 5472 4184 466 2683 6030 1864 11728 9377 2854 1040 2080 1306 5224
34fbff5 15 392 1409 1712 856 428 996 428 2936 168 784 739 332 664 21 568 1136 1940 3216 1508
1bd9fd7 14 6 12 74 236 118 820 472 59 65 24 8 54 108 216 459 27 838 190
8000403ff7def 1063232 114696 229392 458784 1694720 469512 279988 1661716 412975 435585 547116 94540 853996 378160 665856 191920 195332 390664 690864 195332 807647 1380417 1522988 90464 90464
3dfb7ff 121 121 1997 273 13363 2492 9144 4572 19652 1325 15796 3994 4630 2875 5750 3014 3856 7712 12549 3856 3856 15492 9260
a000947fef3ff 19364453 4423932 6678572 3393576 12704709 3045774 1258808 2188328 1896068 5726574 7216404 5055497 8352280 6161864 3257849 2141894 3481884 1603808 2495480 1335026 4976068 5132648 23902900 2169292 108580 801904 1603808 712136 3971448
8000403feffbf 609414 56563 113126 110216 55108 428951 107306 478222 134450 99515 34115 146090 110002 268512 174337 346860 26983 66405 132810 185458 66405 407676 67458 520170 80162 80162
8002007efffbf 437314 148422 168654 209118 137082 195245 221836 923535 456390 296736 1325278 510426 33688 255204 128190 262942 348530 174265 506592 254863 434118 602964 374446 1654234 128190 137082 265272
80000475fbfff 48919 15928 23144 11584 78121 5792 2896 53068 2896 14220 2896 14220 28840 19003 22700 36664 7197 29656 38848 18332 18332 18332 93460 8712 24 8736
8000047ffbbff 27835 8960 13370 7168 46309 3584 1792 16060 1792 8754 6288 16674 10803 12622 19728 7757 9864 14268 9864 3140 6042 6288 4932 53278 4550 966 5516
80820035fffff 1742072 119521 239042 478084 96496 84112 1197005 264720 1896760 529440 372312 1238072 700240 150632 691648 901792 481007 1160936 579653 555968 1040208 591832 489112 2315088 215184 71728 143456
3dfdff9 2642 2674 22480 2538 23070 5076 2538 14864 10152 2810 5620 5790 3148 3622 4096 11600 13052 5800 6526 26104 1811 12915
34db7b7 5 5 53 249 152 492 76 149 322 106 107 64 132 157 333 66 536 214
34d3bf7 17 17 105 261 216 108 1038 616 54 35 210 71 156 241 689 1127 251 142
3ff5dff 2730 787 1574 3148 1574 17037 13504 6752 27312 10204 13656 6296 1943 3588 4606 7269 2570 5140 10280 2570 6022 31510 29076
34db6b6 1 66 249 249 750 107 408 134 118 55 128 138 425 69 795 236
8000487ffbdff 104480 37720 55500 27750 175350 32130 18390 10745 72968 8640 4985 66470 41004 45696 66802 35102 11418 24386 48772 22708 53521 6484 50689 208546 19940 1550 3100 24590
8000007fefdff 1747848 256896 375296 187648 93824 1157436 329720 164860 714524 220961 250831 473600 338600 814400 476448 944500 119112 68708 137416 274832 68708 285209 814119 1631392 138496 138496
2000806dfffff 891248 305784 301936 294240 433664 373796 2531513 747592 430420 1407175 959056 187748 73560 141296 444168 309632 874816 437408 1015176 423513 719028 633303 2807012 1132380 309632 113248 422880
80420037fffff 28480 3938 7876 13184 7876 3938 43900 10944 80255 21888 14796 45713 30936 10364 24542 10364 23296 25784 24542 10364 36152 12515 20644 21085 94072 7704 2568 5136
3ff7f7f 9482 2451 5684 11368 22944 11472 44700 16911 17609 5808 7446 12585 782 7031 1564 3128 8600 17200 4300 9739 57497 47368 782 10469
1800127ffff7f 334224 82280 144688 259568 679016 427084 1759812 345599 362817 499264 479228 124816 94816 157128 19872 409072 224200 445704 513992 323984 894403 1142541 209504 104752 958428 19872 9936 175152 202264 2696
8000047dfbfff 710711 240352 353632 177200 1265777 88600 44300 511062 82004 41002 542560 75408 452352 287643 309788 491736 287821 152328 419992 199098 331098 170460 529512 1405484 127072 768 127840
1800103fffd7f 178213 37372 74744 202458 206304 130824 506044 99462 116988 103152 149488 71176 35588 34077 32566 65132 127772 147348 90312 267746 399768 16283 232577 284704 55344 52852 2492
c004007beffff 782040 91894 144492 127040 63520 811836 109588 1011491 219176 109588 532293 410824 198624 224508 465638 39296 655704 92612 331152 391411 179340 243365 1000988 988392 39296 19648 27528 31416
35db3f7 36 36 2298 6428 6484 3242 24021 12968 1621 4596 3088 862 3268 5724 14238 817 26797 760 6176
8000247ffbcff 704585 317172 471208 266208 1665655 156688 101928 645064 70550 39172 507768 427017 487702 703892 269061 215850 434656 277162 114560 13270 57280 167002 1778546 163136 61208 47168 271512
b000203fedeff 230934 53240 106480 212960 262160 705392 482410 1895064 369729 315775 481746 318866 81880 95814 163760 271784 496596 577044 326658 1022077 1585459 109748 703936 259428 156720 46972 55736
3bfdffd 23000 2932 11972 13260 95776 14548 141799 29096 14548 77709 58192 23944 35296 9364 18484 27604 38640 54504 45495 27252 35909 143636 70592
2000403ff7dff 573388 63918 127836 255672 2592358 511344 2144624 1114886 4166264 1513861 2093747 958770 173746 335724 694984 1144000 497702 300420 846808 1523320 465978 950101 4815773 4368112 85148 85148
3fbbff6 116 2724 9972 12748 14862 25496 4059 117880 70436 8130 5680 6144 3768 7536 8928 8094 24840 65393 6210 12420 116482 12288
3ffb6ff 3531 932 1864 932 9645 1736 9570 2540 590 5080 3728 3099 2220 4440 2053 3728 1886 1552 776 3906 776 6036 9676
3fbffdf 10137 1572 3144 6288 2439 3946 3468 13980 2990 5229 8643 3306 5 1908 6652 20 10147 1314 2628 5256 1314 6065 14959 14874
8001003beffbf 193242 19379 38758 59752 29876 298016 351403 80746 54864 177743 132510 48534 84380 144781 55298 176200 67512 159452 31479 79726 82243 347846 255906 28982 28982
37fb5ff 12687 3068 6136 3068 30677 5724 30658 8380 16760 2862 12272 9575 6900 13800 6909 11116 4606 4624 2312 27452 13554 31444
8000007bfbf7f 185255 110024 158120 79060 668607 39530 337818 4328 4328 20306 1082 192384 190039 176736 291544 213359 55834 100018 46600 23300 11650 37366 654396 61928 61928
2000403fe5dff 454 227 454 908 1362 2497 13436 8172 28736 8362 10197 4540 227 454 227 3082 7072 8328 4990 8088 30813 16064 2908 2908
81000076dbeff 30316 10008 13368 6684 17776 27828 12806 16512 50980 6403 14801 15656 11432 15524 26616 28504 23758 29776 15360 15360 56808 6648 2216 4432
81000077dbfff 78699 27304 37460 18730 100945 40012 22864 63301 5646 64187 2823 11432 46340 31673 36870 62308 58647 49434 11384 44898 44540 24717 155272 17148 5716 11432
8000047fdbfff 548734 177248 260441 155580 782354 86672 43336 515023 35528 17764 409168 27720 282053 191452 274089 403404 325808 254952 210091 25724 230496 135184 285784 1004637 94055 50719 144774
1000243fffaff 808801 175701 351402 756042 879166 967078 578740 2618334 542982 516340 702804 260036 130018 243046 356074 646546 318550 637100 827794 446552 1312270 1864368 814892 1040144 65602 190402 256004
8002483dfffff 255544 21107 42214 84428 47138 157748 73169 83017 424498 157563 106586 348920 174330 29192 104647 158982 58384 180102 118890 213317 216673 161823 21786 114334 598132 21107 8471 55609 85187
8100007edbfdf 25208 7412 10426 5213 37676 16536 8268 54735 8268 93553 31606 13522 9701 12493 22054 25611 19409 27058 38818 27058 84087 46134 4398 1466 2932
37bbddf 671 408 816 288 4465 2652 1326 9657 5304 663 1632 963 700 1400 1837 2244 5430 657 2628 9571 2452
35fb7f7 1437 704 1408 8183 1644 10822 4188 5328 1712 20000 2816 2729 1996 3992 787 4468 3586 7172 10352 16236 6924
3f3bbff 1114 246 492 246 2354 112 2992 1496 748 5487 385 984 496 372 744 992 1228 3204 307 1228 6101 1984
8000403fbbddf 505 112 224 112 903 296 212 852 181 283 320 181 212 296 283 112 224 320 112 505 903 852 128 128
80020077fffbf 638547 161971 143116 105406 120399 78827 175874 1157901 351748 209346 711941 388782 44549 202443 410410 359022 179511 484143 134234 438186 200863 342978 226561 1220958 180826 66944 247770
82020035ffffd 111334 29197 58394 29197 281098 104120 43286 224984 86572 62288 186120 109804 64446 111334 35249 128892 123053 44310 145554 148292 86814 75022 363428 38004 12668 25336
36fbed7 224 224 932 7232 5816 4708 26477 13484 491 1864 2536 2052 4104 144 5528 6272 12544 1845 21355 5072
80020275fffef 6043597 515889 961414 1817282 498298 934726 820083 5038747 1640166 1096435 3514993 2069378 379456 1936694 3281922 1623370 829276 2113078 2629474 2593026 1625638 1345624 6593450 70364 35182 552704 658250
3000203fdfeff 46262 3758 7516 15032 5008 50108 34591 121415 21177 35883 30064 6262 4048 6072 32384 16192 17354 33267 29827 25450 63585 93871 8096 46930 19074 17633 1441
8100007bdbfff 110375 37365 49860 24930 164125 8320 33717 272206 50824 25412 134386 101648 58270 42055 55825 95070 98345 89718 115321 44859 64115 256460 209670 24870 8290 16580
80000077dbfff 224110 75555 105358 52679 343935 307 96670 619667 193033 48393 285608 48335 119212 81971 112336 178920 184365 128848 145360 64424 402520 494730 419388 45752 45752
8000047fdbfff 3163064 1076668 1515815 846648 4741138 42230 460040 8236929 877850 1993164 4425115 613301 1579107 1094926 1628991 2442980 2161030 1685576 1742161 2188122 2690668 1094061 7010327 5832227 637521 177481 815002
6000427ffddff 341016 85816 135088 215360 289120 285016 794944 535102 2227390 429073 270463 474152 79936 211808 54816 141600 210112 336320 578402 645706 407120 1135457 1842591 438672 36544 18272 275260 235838 94238
82024037fffff 123088 8402 16804 33608 246836 72960 117358 68668 485927 133496 95068 197803 170032 78372 114686 78372 156744 5084 151000 72386 209872 86131 125096 140267 552040 3840 56640 20160 40320
2c00d 4 1 2 2 1 4
8000007ddbfff 37204 9333 13524 6762 34866 5270 40799 20192 10096 32931 10096 70901 16764 12794 20219 35296 47514 28426 36633 14213 37970 14213 61460 5142 5142
80000077dbfff 17184 3068 6024 3012 22892 7444 18516 23752 11876 95805 35956 5695 11824 7564 6664 13216 18644 14604 22544 55992 5393 87947 30480 112 112
2000483ff75ff 2101828 282765 565530 1131060 997751 1727739 1407652 784134 2824408 605717 774160 184486 1634577 737944 1520555 1326225 310246 620492 839444 430708 1579635 933764 3084668 80308 160616 240924
8000007fdbfff 80688 23796 30920 15460 55564 11076 75856 52540 26270 186153 13135 98192 28496 24444 49120 81568 105348 62904 76688 77986 5209 45415 38344 131120 16672 16672
c001007fff7ff 106734 37947 56298 28149 156029 22453 19596 15936 16757 16739 61096 57540 49140 33717 56334 43491 28055 22165 35820 15306 16721 32585 11772 49360 200808 19596 16721 857 35460
a000403fff5ff 107029 10146 20292 51326 50411 101889 82360 49496 156428 31199 38952 37579 26440 32864 37656 88981 25663 18462 36924 42216 25962 91657 83176 151948 16632 15000 1632
80020077fffff 2823120 658520 883326 1332938 822962 987404 1091482 1058746 4455697 2117492 1552448 4167191 1826462 67844 1240080 1290390 705090 1978602 1340700 1565506 3252114 1264669 2336616 1265531 7470646 433714 987404 1421118
80000075dffff 28036 3674 5548 2774 1387 2689 1387 21741 1387 2689 1387 2689 7496 5508 12714 7940 1366 2668 19052 2668 2668 2668 25632 1800 1800
80000077dffff 69034 10156 14408 7204 3602 3602 3602 29945 3602 51172 1801 24156 17008 13486 28416 22880 11440 11440 26343 11440 28075 14300 5720 65752 5904 5904
8002003efffff 340010 34096 68192 136384 70978 35489 657065 35489 146159 141956 99410 587102 170184 12086 119024 174804 48344 225962 510906 115292 115292 230584 178342 135630 656248 56864 56864
8002003ff7fff 4844 455 1416 2832 1416 16573 1416 708 10648 5664 3824 29160 7360 506 4389 1012 13595 2574 6057 4389 506 8272 13548 5500 25968 1984 1984
80000076ffeff 33420 5684 7528 3764 1882 21082 1882 13890 13890 941 4165 7376 6136 13728 11712 5856 19200 5856 6152 8784 2928 2928 32224 3840 3840
80000076cfbef 289098 40396 56280 28140 6624 14070 197728 7035 205300 11685 63536 49398 141040 82776 34764 183658 61424 40072 80144 246616 24512 24512
8000007fff7ff 4563312 749764 1004480 502240 251120 3257313 251120 525611 125560 62780 273120 1018864 792592 2135840 1380164 129440 2725872 409761 22000 381931 48540 97080 64720 236880 4160464 495048 495048
800103bffdfd 458678 119491 758897 19286 334836 986524 555010 198943 148985 167418 238982 177926 88963 72298 55633 111266 222532 254312 158954 1152367 18433 962662 711704 95376 95376
8002003efffff 34556849 3800836 7601672 15203344 1598403 29098966 4782232 2391116 2391116 9564464 7298972 42325313 9061968 1663113 16898812 12194088 6652452 32134511 4440842 7489364 7489364 14978728 17434612 7646481 40652884 5033480 5033480
8002403fdffff 834419 36829 73658 147316 73658 429206 294632 213769 1397554 456358 282108 2243913 564094 118516 177774 501300 474064 118516 237032 1092497 195414 706310 934824 428529 2062738 132906 107858 240764
8002003f5ffff 1793006 66794 133588 267176 2855144 534352 1001910 500955 5522066 2003820 1438658 9754277 2260648 497672 1044704 522352 1652172 1591736 4325613 695498 2781992 4690488 1716635 8613532 873496 873496
2c00d 4 1 2 2 1 4
8000007ddffff 519750 105872 160512 80256 40128 321796 416826 187872 93936 600081 93936 751431 218560 166070 46264 252776 408056 126388 640106 335848 170297 418920 259487 766744 51232 51232
37dbfff 13616 2408 4816 2408 1204 17350 15024 32378 16189 120068 49732 7036 9632 4624 6584 14500 1646 24376 28610 69175 6094 117756 18496
1000203ff7fff 474096 42834 85668 171336 403324 271254 235468 680652 127970 134307 117393 117734 107204 29960 401302 119840 239680 78058 156116 168808 113914 539947 39029 309942 772644 71712 71712
8000007bdffff 1166146 174512 256416 128208 64104 105386 265430 681918 46742 840967 23371 1098406 327616 249132 447510 387600 235082 193800 930836 393520 399440 563798 196760 1181744 92608 92608
8000087fff7ff 1463022 238725 337997 192287 119432 591610 145073 391436 195718 97859 637799 350511 273038 606567 484145 175693 233670 109392 732329 172364 102878 389797 47265 16696 1417635 139453 46577 186030
5000203feffff 382025 27569 55138 164782 59079 177247 274426 853050 287825 185473 574434 109012 110276 109827 163086 81543 216345 119660 182918 254678 105148 825494 88031 674298 439308 83780 27378 56402
8002003fedfff 9150 1525 3050 6100 3050 4575 6501 2862 42572 13002 9501 60579 14004 4575 3050 9150 1525 2649 36848 6288 18300 27951 10827 55308 6000 6000
8002003ef7fff 96091 14128 28256 56512 28256 14128 239121 14128 145736 63318 50946 218588 49488 22844 59119 91376 177296 93385 45688 45688 95394 60838 49984 277084 38574 38574
8002003777f7f 704096 60790 121580 243160 814138 407069 1507972 1385116 388208 292216 992602 383968 237700 405606 950800 1186054 658663 743814 536828 573512 323098 1684840 196224 196224
8002003f7ffff 5847286 762516 1525032 3050064 1271334 1780152 890076 387721 2534508 2035272 1578440 7391118 1827328 134746 2616516 2333508 538984 5098286 2050500 1691479 569942 2813016 2453924 1667346 8912600 1121608 1121608
8000007bbfbbf 3772 929 1404 4736 2368 10079 8068 2368 10079 8068 1900 4854 1774 4239 6250 5143 3682 3125 5143 3682 3125 12754 454 454
80020036fffff 390710 44444 88888 177776 71724 35862 522044 17931 240663 99004 72498 302442 106024 13584 162290 170392 54336 310996 378230 166996 155498 178494 97442 481752 45992 45992
8000007dcffff 131018 17016 25616 12808 6404 15226 6404 97744 10606 5303 36807 8404 34400 24970 62160 35288 8822 82518 8822 22264 9240 36960 116712 8416 8416
8000007e6f7af 295026 36112 53766 48708 171825 131076 24354 12177 92358 70616 61330 144538 81498 179784 40749 11046 50211 18924 75696 272242 18458 18458
8001007fef77f 244336 62566 79950 65008 32504 16252 105613 40956 28930 114065 52632 43188 101814 81950 24473 48946 15942 63768 28699 57398 15942 80672 280020 45182 16904 62086
8000087fefff7 658759 216555 252196 100932 381871 181477 90371 80724 40362 393596 161448 122177 58087 309587 255444 91918 163449 45959 418739 86954 173908 92372 369488 614563 180914 20387 201301
8040007fffeff 2295515 908799 860982 751225 699152 349576 174788 2029290 921646 460823 3024047 900799 199879 1186837 956616 1770255 1203056 464628 929256 460618 639416 1397894 650239 515091 3002857 956616 14123 942493
400083fffbff 118252 16373 32746 23904 143716 453756 225048 94199 293999 47881 47881 65492 43708 21854 36317 50780 101560 126160 70020 494503 25390 343366 25390 49367 174832 38480 38480
8000803fbfbff 14387654 1365300 2730600 2489932 1244966 7662416 622483 11459069 1954568 4739444 830060 4041996 3120954 5207004 4694396 2762584 9180034 3037844 1381292 2218984 3018764 1109492 3894120 13903020 1419204 1419204
8000007ffbff7 809864 560560 575168 236691 1486384 473382 371596 279077 2164560 558154 541140 58432 70312 724944 903936 365214 730428 182607 1264276 280442 560884 140221 1518592 1373152 545952 545952
80020037f7fff 4753184 428840 857680 1715360 665752 1312366 10055275 1958980 2991840 2257624 1985168 4756994 1089824 1176744 3147600 4706976 5118456 1035558 2071116 517779 4868880 3415584 1068954 7701240 1712712 1712712
80024a77fffff 474557 63763 122066 235942 135700 207089 111574 61140 361768 204907 159005 452943 159359 34632 221405 160217 146718 405448 269999 10706 237143 63485 271400 135641 793019 5460 2730 5353 10706 113103 137352
8002003fbffff 1009317 48186 96372 192744 96372 816248 48186 24093 720543 361395 276264 1551618 340524 76634 317513 566984 306536 613072 313280 229902 153268 558392 619115 288980 1538186 191133 191133
2c00b0 2 1 4 1 2 4
37f37f1 144 1304 518 4669 2608 259 288 20 576 144 576 1056 2630 197 212 5015 48 96 412
8001037ffdff 402209 37274 109899 219798 24162 86783 340734 137361 79162 49432 12081 37387 18227 228445 82912 72908 62904 63187 102288 37615 328878 31452 68803 438663 12043 12043
80022437dfeff 1637727 67669 135338 270676 523267 266966 137038 832104 400759 335640 895901 249811 219617 399722 950719 878468 184207 466664 51305 215885 579827 250955 1555527 3555 7110 270521 281186
8002003fedfef 296320 67336 134672 269344 103214 574048 206428 143512 242368 186464 1020912 223616 148160 80824 375608 89482 178964 44741 497895 296320 462080 206608 1087552 130560 130560
8000007eeffff 838255 87692 147624 73812 7385 452738 168792 84396 417910 84396 710990 263772 239728 169447 396664 212212 421821 82574 146540 186974 293080 186974 747896 733308 27760 27760
3787dff 682 79 748 292 146 146 2164 1082 7367 4036 541 1496 620 573 1630 4216 439 1756 8245 1300
3ddbddd 280 2384 488 244 13852 5428 5816 25681 1535 4768 3440 776 1552 388 3384 6768 12760 725 23243 7440
3f33bef 140 140 660 252 2356 4632 2316 362 9465 259 1320 380 828 1276 1792 5182 537 2148 8999 760
8002027f7ffff 15821974 4870487 5967622 6275216 8777080 3927149 6869848 3434924 43527572 13739696 7897348 68395480 17709364 697318 3875991 10151530 8449300 5167988 18313745 35239928 4852720 19410880 31106732 12035520 57912108 3773352 1886676 2055000 7715028
36dbec5 1 20 79 79 412 233 34 40 37 16 32 4 107 214 16 396 76
8000007ffbbff 841748 139936 225824 112912 56456 1772452 584100 4214500 1055288 1053625 1056951 343552 283188 472672 891296 706532 118168 684776 1369552 342388 3035401 342388 1970135 1240848 54048 54048
2000803dfffff 1598438 134470 268940 537880 131010 65505 1758782 262020 190342 780791 286712 134470 134470 92928 544532 826508 371712 810280 766879 116118 464472 244641 1215892 185856 644012 118664 118664
800103ffffef 2500582 180384 360768 721536 2615568 8374132 4492392 1724161 5061599 1010322 1443072 90192 311512 467268 1541418 1246048 950678 1901356 2325224 1320050 9413427 118909 5477970 623024 2877824 738744 738744
8000007f7ffff 1468839 219552 314320 157160 78580 1212211 218437 1127839 279714 139857 1109873 559428 379072 294385 597898 481788 240894 1133631 240894 474476 206356 412712 350948 1403792 1427108 124784 124784
80002077cfdff 219435 24334 43052 21526 10763 24872 56834 284879 84246 160596 28417 66976 44921 99360 56436 14109 134671 35013 66257 91512 284839 198812 5616 7896 13512
8000007fdffff 1769737 274876 389464 194732 97366 97366 286881 3184032 379030 827711 1731340 278648 458352 355167 715874 584108 292054 292054 1340113 486640 778344 216575 389172 2778190 1741244 160288 160288
1000203ffffff 11189689 819000 1638000 3276000 3565639 460042 16139028 50594944 26487670 9983564 29685533 4264778 6312278 845477 2761396 6763816 3381908 4677315 5972722 11945444 13230200 8637894 55917812 2986361 36476630 10819190 5330344 5330344
35bbfbd 1058 454 6176 2574 2432 12918 1287 1305 1287 3543 908 3910 2398 4796 5682 3206 1456 160 2398 9936
25bb2bd 7 3 44 17 48 92 35 6 29 19 38 47 22 6 19 72
3fadbff 61636 2932 5864 40924 20212 112032 10106 176463 99378 16429 111220 32858 56334 31566 120028 42930 3399 6798 50895 94992 83552 199560
80020437d7fff 81456 6255 12510 25020 115876 12510 6255 135866 28078 21684 11106 79398 20350 25688 49513 102752 54410 49513 25688 73338 47914 20906 106642 21962 528 22490
3dbbffd 7728 4166 51200 25600 40456 12800 121279 16594 8297 58050 7588 8332 36348 24454 48908 61468 34784 12227 32887 16866 5996 88152
35bbffd 746 1150 9312 3854 3232 1927 15856 3076 5984 2298 2992 2300 4774 2878 5756 6738 5351 1840 5984 8366 11040
26bb2bd 652 346 4232 2116 9213 8947 3070 692 2968 1970 3940 4912 2584 3198 2456 7240
35bf8fd 73434 19549 117232 58616 150792 29308 221167 17486 39098 86862 58392 52271 46150 122222 40636 29001 69854 17486 203808
3fbbfbd 21601 11099 134382 67191 267570 230525 27140 13570 212235 54280 22198 91777 59077 118154 144531 62306 16507 49028 98056 51581 144018 226756
3fbaeb9 12 76 38 100 176 80 29 20 40 28 56 72 42 28 28 56 14 63 104
37bbbe9 754 10 19172 5003 19966 10006 830 1637 1660 1866 2630 3732 3772 10397 238 8576 4288 6755 16784
8000083ebbfff 20628 2266 4532 11586 7198 26292 15830 7915 49260 7915 83144 24462 6254 7476 10886 18962 27638 16942 24403 33884 24403 69974 32714 2810 2810
37bfded 9096 2274 5400 864 17052 8526 58545 34104 4263 4548 1284 3528 2010 492 6756 10684 35310 4025 9344 66103 5136
3dbbddd 183 78 1282 339 5666 2486 5008 13511 989 156 787 526 1052 1317 694 3910 6768 347 12357 1940
8000903f2fbdf 47808 4136 8272 31448 1526 109188 54612 27318 192073 24789 16508 13414 20160 10098 26870 42310 111896 10573 42328 186337 53692 12 24 36
8000027ffdf9f 89561 31658 34536 25902 23024 157938 38546 36800 18400 164890 30430 21585 65098 43170 28780 40292 113271 6322 38407 67264 52951 26275 148270 28780 14390 43170
8002003cfffff 48826 898 1796 3592 1796 61227 7184 79788 14368 25144 18944 117504 24800 4466 38535 4927 17864 23416 18151 72604 28841 60185 22278 114600 12744 12744
37fbedd 2004 1784 16888 5132 13395 31992 28694 21658 7998 3568 7308 3520 7040 6772 1760 10413 12554 8272 3386 53464 18624
3dfbedd 1268 1196 9812 3516 5149 18428 4607 6782 6177 2392 3616 1152 2304 992 576 3867 7734 13623 686 15009 9768
2000027f3ffff 1487062 247325 419222 725302 80717 860196 333585 210234 105117 1261729 307326 342829 228468 5890 541221 768054 136702 951630 60766 720206 375640 1615702 87208 1346093 75428 37714 113142
9000203ff7fff 217512 55351 110702 221404 860362 200042 469422 1186392 485436 225266 59562 332106 187415 42724 119437 170896 120388 240776 285402 285476 158682 1306844 968526 196150 715671 253366 31962 221404
3fbbffd 13574 19033 182494 72696 84224 119326 865589 165956 82978 462059 331912 38066 113844 81237 162474 211104 167372 253507 114280 61188 203613 814452 254836
37bfffd 21682 10349 63404 19714 14636 34814 134297 49914 14218 61634 17407 20698 30310 17550 15829 14108 33006 23516 31203 11758 110704 105899 68884
3fbbebd 2680 1406 17136 8568 20212 62974 35872 35971 8968 2812 11908 7822 15644 19380 9584 11346 14096 18608 7048 51987 29176
3bc9dff 1937 135 270 540 1080 4948 4062 2031 7868 3176 948 2025 1802 2338 4676 387 774 758 9320 8965
8002043ef7fff 3735414 368562 737124 1474248 10362870 1518071 1237155 9253744 2474310 3474372 2317706 15300306 3196239 845104 2521748 3380416 2740239 4198392 10606757 2590168 5552495 5923357 2667788 14423657 1430425 1161040 2591465
33bfbdf 87695 12589 25178 50356 13017 13445 70850 26890 3424 13947 6848 2977 48313 23816 11908 93649 33577 4518 25474 17371 62636
8000007dbffff 61812 17271 20402 33290 16564 44648 92356 46178 23089 70797 23089 144735 12524 26526 6249 25906 70554 98800 49076 72246 24538 73938 24538 134384 14140 14140
37b3fff 30212 4522 9044 43900 21950 43656 62700 78756 39378 273385 94812 19689 18088 25690 47396 69102 35444 74240 150906 8861 225693 102760
2000403fdf7ff 714798 39504 79008 158016 254558 715508 127279 351100 1054988 453451 203012 188753 48249 429399 260428 130214 91457 182914 235614 228288 178542 1064635 679686 810549 121470 121470
8000007fbffff 649138 108476 151162 330836 165418 443680 506902 510510 215518 879715 107759 514118 170744 216514 87730 302208 450896 729158 394890 487572 524248 113967 205371 243786 997636 65790 65790
c001207ebf7ef 1046410 171556 240803 208389 788196 90215 127170 165640 131625 270625 188268 176901 417307 382955 157574 679523 167075 97610 137525 1475 210010 1000942 102309 48805 97610 57695 191029
2000403ffb5ff 1405242 164889 329778 1197914 1232982 2568522 2066050 1268050 3434012 623478 659556 825778 414575 1365550 1905322 507532 1015064 664578 389056 567314 1988792 2003800 3303112 470050 470050
8000027efffff 14763907 6577815 8447724 9833589 8026982 7122196 3442715 23612712 6885430 5743878 2871939 21322732 4425897 475607 7710485 4707906 8964287 12591410 10652740 21124769 13864580 11669654 2412869 4368270 24534939 4707906 2353953 7061859
3ebb7fd 388 158 1752 876 438 635 438 1106 438 2483 316 904 358 716 528 725 568 1056 461 1128 2584
3ffbff7 244 244 512 3852 1926 18579 1926 14226 963 16162 7704 1024 1756 1732 3464 5172 5470 6011 4874 2254 10691 1846 20580 3512
400107ffdeff 1212444 149652 256322 469662 401196 275424 1941822 460106 124098 62049 591588 248196 290555 815219 42982 538128 840640 437282 1951882 139532 172457 205382 151700 606800 42982 149652 192634
36fbff5 4 216 1724 862 3337 862 2481 1112 2336 862 432 420 200 400 380 760 1335 1367 4940 3578 848
3dfbb77 27348 16708 33416 153020 76510 502154 306040 38255 38255 66832 24848 14208 55188 85528 309806 30310 23288 582843 42764 18779 70976
37fbbf5 240 3954 31392 15696 42110 7848 48841 13943 7848 7908 7188 2994 5988 4788 22380 8822 17416 1197 78623 15528 14856
37d32ff 284 284 1990 2131 9384 4664 2332 16607 30 3980 1422 711 3664 9688 923 3636 17742 1056 2844
8000027d7ff9f 197803 67493 80524 79355 104248 24815 113772 94974 47487 263667 108255 7459 52035 125278 111529 69380 225752 151307 87476 93259 35445 223473 54462 27231 81693
1fe0df 75 10 20 40 20 91 5 3 32 30 12 10 58 3 113
3fd7e9f 1552 82 316 632 5066 2940 735 1426 2770 158 788 834 2848 630 660 1320 330 1065 1424 712 5066
1ec1fff 9 9 18 45 108 54 674 242 121 752 376 171 36 381 239 529 102 408 956
3ffbfc1 464 19463 5180 28121 10360 9578 11142 232 696 1392 3016 5336 5173 8954 5499 10998 1108 19318 21658 1392
3ffbfff 4652 4652 30448 19184 191260 95630 597252 294666 68670 34335 453730 137340 60896 46364 25220 50440 54516 387714 59392 166130 20998 225693 172704 690816 92728
35f3b7f 66 66 264 134 990 239 3329 1846 367 495 528 132 328 524 1963 199 360 3727 827 264
8000107befe7f 45648 10547 14746 14648 11168 9428 29999 7688 7071 4714 9108 7644 17858 15947 7688 15376 5195 24624 3844 1922 13707 50960 6348 7688 14036
a000483fbffbf 32844 4668 9336 18672 16620 25224 20868 75820 25490 13820 28572 5652 1884 13188 16872 3768 24492 23928 19620 18700 11957 67841 20556 54780 4668 16246 4294 16620
3e7bff5 12 1090 8708 2762 1602 1381 1233 1381 14095 2088 2180 2144 1042 2084 2024 4048 1012 7654 1012 11200 4312
3dfbff7 1420 1420 42430 338020 104732 121452 52366 620560 26183 457222 29297 84860 89120 49530 99060 109000 218000 36276 350194 92831 76662 581049 178240
c000903fef3ff 115604 14715 29430 40472 53710 22130 117904 20838 20192 81980 36818 28244 43114 32578 35942 49754 628 19546 39092 22696 60576 89652 131971 24626 19546 22130 22042
3ffbf55 26 29 461 437 820 333 205 102 110 84 29 58 32 221 337 76 152 38 576 752 168
8400083dfff7f 72867 9805 19610 39220 32574 89294 55343 25859 14280 7140 58690 28491 2414 26554 34094 9656 50694 7823 41634 96977 18692 37315 32927 94393 32643 32574 69
3dd3bb5 160 1440 9760 2968 16265 1484 1875 1380 2880 1600 800 3102 9600 595 595 1190 17210 3520
3fd3cff 272 272 2902 2539 14964 6160 3080 25397 1540 452 5804 2358 1179 4936 15508 1873 2380 2468 1452 26512 4716
3dd3bf5 338 3042 20618 7190 1532 43209 766 15540 2287 6084 3380 1690 8424 23112 6015 4212 7818 38519 7436
8000483fafdfd 2274 1540 3080 3874 16304 8158 4083 28143 595 1771 3068 410 212 112 2 6154 16377 1537 6160 31211 9063 1652 4 8 12
8000027dfff5f 1491452 714576 841174 800381 1012784 1017003 898843 770792 385396 2503432 659617 9729 455577 899548 920883 607436 1333790 303718 1764106 849946 817925 450165 2682627 587978 293989 881967
37f32ff 916 420 840 1680 667 6979 3856 313 213 433 496 1984 3734 248 496 7337 468 234 440 880
3ff3df5 2 1462 8786 2878 6757 1439 11423 4098 2051 2924 1464 1454 1444 4392 4707 4077 1515 1586 1586 16663 2932
500027dfff6f 4326686 949231 1318542 1767204 251944 1663800 966585 737196 368598 1699277 1474392 137914 1287155 2532306 1421536 1156111 2284573 990325 3039004 331572 663144 335963 1343852 579920 289960 600726 269154
3fb7dfd 19420 13600 27200 13600 117192 14638 7319 31352 15676 68000 8826 15928 17092 36512 73024 14778 13853 27706 2748 2748 18256 114178
3ffbff0 11868 14228 63551 16588 8294 69153 33176 23736 90 180 270 540 900 1800 35263 11360 27054 22445 89780 50732 360
4000103fef7fd 313044 122293 323424 176128 232180 903355 260544 96152 398392 58045 244586 61088 86442 43221 111796 195904 293211 97952 686828 48976 765957 492416 244352 27688 27688
3ffbfd7 4359 1740 3480 23481 75088 6594 25380 41360 7632 18790 6960 4323 1704 3408 2493 8484 15264 18772 29060 9386 59824 48262 13884
800010376df7f 202384 21944 43888 87776 65128 58088 287264 31897 278000 63794 69500 57264 55212 125228 110424 169800 112276 50291 100582 215482 327632 51048 51048
152071 1 8 2 4 1 4 2 8
217f7ef 8560 693 2326 4652 744 1800 1118 156 288 96 576 156 4514 2257 624 8560 312 3974 612
4001403eef7fd 197553 60404 64668 285679 491054 282836 178727 324737 178727 714440 120808 162937 190040 95020 217143 285050 325844 105216 268146 64697 844640 340900 74618 74618 149236
3ffb7ff 17453 2578 5156 22230 20941 15842 39304 19652 127501 62766 8774 10312 10667 4208 9454 8241 16482 28756 72956 6137 8066 131534 13340 42668
21ff05f 53 6 12 28 14 73 3 5 34 8 16 24 34 1 4 63
c000007def5ff 115525 21228 49331 46981 76671 108635 131982 65991 140599 160537 31178 60802 94297 53927 60308 80246 66195 57103 53898 27550 205244 189088 53927 40370 13557
e000903fef3ff 1714345 286307 572614 393904 1271850 1170731 971058 1393932 1097961 2539809 910933 313257 665089 449692 782626 1210383 1215210 801990 1222349 219499 1479592 2476434 1487323 400995 801990 613821 354869 234295
8000107f7ff7f 28872378 5579117 7569347 8678471 5692123 3588887 19735706 1220124 5166436 2440248 1291609 6475269 6000372 11444529 9437247 2355427 12936115 6226543 1530188 2190600 4381200 1095300 6047281 32664913 3588887 1485651 5074538
8400027dfdf7f 652131 281138 304277 330979 278921 257128 302448 100768 176956 88478 610706 229910 310730 318262 277575 383037 359355 256464 662467 182100 240198 99930 523722 257999 19576 153573 124002
37d7ffd 1270 1652 3304 1652 6307 1652 12363 6608 652 326 1912 1304 2132 790 6052 2163 3386 1273 5092 2546 4132 11436
810200377ffff 1091336 27419 54838 459316 2719779 894228 459316 2684731 1812860 382900 228056 1827316 643780 576462 1238737 751282 1152924 398327 1876608 373211 1468440 758624 913848 3777412 73212 24404 48808
8000103cfbbff 218 26 52 158 96 65 472 48 20 75 197 70 86 106 178 236 169 36 63 162 83 378 34 34
3bfbfff 2262 436 872 9428 4714 2357 16291 12281 6075 10748 1006 19848 1744 7002 5176 10352 13702 5408 5176 4340 9144 7936 2170 17656
8000007eff7ff 211074 30597 45432 115620 57810 28905 253651 101820 50910 25455 196740 59340 70786 46012 79441 97108 183930 89370 48554 50745 101490 19050 76200 314668 15762 15762
8000203ffbfff 3852737 1150256 2300512 2683391 5463600 488144 3121150 12458885 4333691 2759605 88458 122036 3180559 869981 1832500 2244535 2198624 4397248 2223262 3026059 1111631 11326077 1099312 6773406 4900389 1420465 1420465
8000027fdffff 429552 122710 114536 56704 187672 211150 105575 1296352 422300 176752 88376 685762 181136 37132 63266 337328 320896 652874 415733 122170 488680 346916 32784 217686 1043112 130884 41484 172368
3dfb6bc 22 36 176 217 453 231 317 44 80 58 116 152 82 222 96 96 76 358 160
35bbeb6 48 193 1886 850 10066 2736 5342 425 482 632 583 1166 1700 5472 1008 850 9353 1264
4000087ffbdf7 965729 203637 318265 1313364 4369493 656682 328341 3123272 1688571 765213 547521 366303 484798 969596 1483880 285287 717150 1434300 643481 1090044 1255523 3995505 1554221 89009 938157 1027166
3ffbfb0 2932 5926 14156 1782 3539 8478 2800 380 760 1140 2280 3800 5988 1612 3224 806 6127 1900 10836 1520
4000a77ffeff 3671509 677019 1047640 1635683 1535287 3876941 2240356 809848 349992 174996 1264649 699984 153954 1175570 1971364 1075413 2043987 739329 1666901 4962577 1253456 626728 462925 1851700 306398 153199 830218 1289815
377a0ff 2772 1521 3042 6084 3042 21202 12196 1669 1602 351 5706 11653 801 25655 3176 646 646 1292
25bb7b6 152 324 3808 9372 19953 7260 2343 356 952 1560 1692 3384 5208 10416 521 18619 3120
80000277fffaf 211828 28639 45850 74558 25782 19801 58994 38052 17110 66222 58962 10162 63161 121294 57790 31752 74814 31752 92757 46942 32042 13238 70094 11428 5714 17142
3ff7def 1438 348 696 1392 5458 944 472 1586 496 2784 410 436 654 1744 2104 218 1384 646 1292 323 893 872 5458
3ffbff7 3044 3044 9632 74012 407856 238 119 127889 184452 147786 101964 19264 28396 24852 49704 71012 142024 35598 184 91988 183976 35506 359268 56792
3ffbfb7 132 132 613 4772 21444 14364 13114 4784 9544 5361 1226 1622 1273 2546 3470 6940 4704 5938 2352 20250 1735 21412 3244
27730ff 37 5 11 22 232 66 127 11 22 33 130 4 54 258 27 8 19
33ffeff 29579 4153 8306 16612 609 3036 7077 5102 746 160 160 1492 1013 16309 8104 4052 29579 2026 1013 12432 1226 426 852
4100007f7bff7 31328 31328 149134 972402 475682 248360 737258 248360 1495843 385017 103142 235154 266024 179546 359092 389046 714978 205042 451748 102763 215561 1634046 595162 63114 21038 42076
3ff3bff 1392 446 892 2597 2176 6428 3214 21508 10680 1607 1088 1784 946 1633 2320 4640 12494 1160 2320 21035 1160 2320 3784
31ff1df 4885 494 988 2700 1072 4679 536 268 515 491 2184 1716 1240 764 2394 449 764 268 5867
4100007efbff7 23772 23772 64002 329646 361514 189568 486728 16009 411888 174177 77162 75138 93588 77130 154260 162066 271266 211896 153255 126822 98655 644396 240042 52866 17622 35244
5100483fef1ff 122918 14496 28992 72076 72290 53652 76914 59332 126572 57984 39914 45672 22836 51430 49208 41750 59032 8208 83800 38252 85468 159656 20875 41750 7703 29848 25074
80000277fdfff 74730 28331 35973 46778 35036 40812 20764 8759 20408 22328 11164 49500 19488 37365 29723 25168 58520 29260 14630 84965 32072 28620 9716 64032 20689 4479 25168
8000203ffffff 552128 66019 132038 264076 113058 96778 88638 511683 160097 99518 49759 441592 118538 16424 232183 237502 65696 447942 200632 211050 91861 249741 201644 73049 117140 549058 80498 80498
3ffffdd 36566 8624 17248 6212 32872 6521 8218 1360 264 9640 4444 1704 22686 3552 6816 10080 2874 5748 1437 16176 40260 3408 1704 15524
a000127fff77f 133297 35298 57668 95944 110916 61922 290122 106496 107724 39722 39722 21074 76925 12928 103688 184752 21583 30238 4555 36656 63156 283922 63156 176198 12928 6464 12928 16160 16160
27d73df 119 17 34 68 34 156 34 17 119 17 13 89 52 109 13 104 10 20 205
800126ffff7f 280056 65352 91912 125636 238602 138697 528572 196400 212480 40437 161078 53120 74244 140460 38792 355164 259982 95231 54690 18764 18764 187280 381253 507718 38792 19396 38792 96980
80410037f7f7f 514434 100940 201880 307776 300440 150220 788480 197120 279608 515744 474080 61904 79012 334482 412032 445552 117670 235340 58835 406175 493968 342968 966592 287952 95984 191968
8000027ffffff 37366 19272 20605 21508 23314 5891 6880 3440 31726 13760 19702 21938 903 62 18032 17939 19950 19826 2883 7285 11687 9314 37256 19764 19733 42574 17939 1763 19702
80420037f7fff 309342 51721 103442 205686 103442 685378 51721 369942 303108 39934 21764 97014 73878 81156 176465 325822 265596 2106 214937 162312 270576 136486 208142 572774 3594 1198 2396
80401276fff7f 416018 75087 108018 126126 108018 75087 290308 108534 72492 36246 265422 66270 46902 166089 170096 277518 44386 166089 46902 237522 158118 71058 362946 42156 21078 42156 26676 78714
37fffff 11395 2337 4674 9348 5478 27944 1608 6986 14926 2060 1030 7132 4120 3094 6526 562 11252 3204 6408 1602 15674 9958 4979 8664 27115
3fbbfbd 403 919 5278 3273 2474 12111 1268 634 7670 2536 1838 2231 909 1818 1405 6882 551 386 3574 3076 12304 5268
4000277fffff 5053796 706013 965759 1484886 659318 329659 2968524 872004 618620 530862 265431 1128052 1061724 324638 1555825 2913587 1745184 1297842 403503 937520 4196712 1043268 521634 340987 1363948 446267 365 446632
24bb3b8 2 32 52 118 62 13 8 10 10 20 30 60 137 20
800002777ffdf 2762233 541662 777468 1096152 309236 701004 471612 670626 564130 282065 1205650 669476 125444 870851 1530132 960560 556744 1659656 1095372 906586 682685 240900 1422384 305856 152928 458784
3fbbffd 96512 44431 457034 258936 593176 129468 593176 60838 35584 398137 73630 88862 256360 115417 230834 205308 155040 103360 182606 159904 91303 623908 705744
84400277bffff 370224 118126 166692 208176 41736 31688 128980 35620 111156 55134 27567 163336 68532 680 160574 160404 127928 112656 77196 241796 152164 96950 79016 317603 69560 34780 20868 41736 41736
1000202dedaff 74652 7556 15112 30224 18740 42012 26199 119236 44512 29924 18537 20854 46242 41708 83416 13593 6414 4720 102760 106997 10386 10386
8000203fedeff 35147 5485 10970 21940 14732 17572 13932 50772 10120 23979 25457 1110 14574 15088 29148 21004 11914 13536 5957 30009 19720 15006 55260 10292 10292
37ffbff 169807 30228 60456 125260 19681 61032 30516 314406 135252 10154 20200 20308 5891 56808 93010 11782 26821 163464 84826 35600 129212 64606 94960 230320
37fb7df 1974 232 2874 19044 9522 28833 12762 6381 32004 16002 5748 8766 4614 9228 9690 7314 2307 8364 24435 2514 37128 21016
3fffaff 355467 50992 101984 203968 360280 269312 134656 713376 178344 113128 160152 33227 180832 90416 132908 175400 350800 65120 130240 32560 345560 87700 377908 638988
3bff9ff 32134 4797 9594 19188 15374 7687 55062 11560 192 384 6242 2332 16373 8632 9328 10024 33423 3928 6384 3192 2744 6128 59726
3f5bdf1 2958 28208 6392 3972 873 3104 1552 14140 993 4314 1356 14544 7272 1647 3294 484 484 2712 26085
3ffbefd 172 1480 740 11668 363 31494 22596 87104 45192 2917 2960 3184 1532 3064 2944 10347 6898 24528 46112 6132 12264 82969 6712
8000103fefeff 187020 20972 41944 38558 58838 44368 166694 49220 29419 44510 15233 53990 37150 75966 52932 84884 64204 3136 42442 21221 41022 21221 128090 178498 29898 29898
3fffdef 31302 4339 8678 17356 3410 2364 1182 2636 1318 7395 4930 888 16983 9092 3552 30676 2402 1252 516 1032 190 190 1201 16936
c081107eeffff 604087 102311 137786 116190 145948 97185 521637 187982 132658 99747 563063 137782 148038 121353 277940 169319 276644 202368 6138 180857 301016 167505 678328 612946 66836 18073 66836 30349 60698 60698
8000103fefdff 291382 40116 80232 75480 95966 77241 284842 57936 69854 62467 28968 101948 47318 116460 87488 127086 118471 20560 140756 70378 116396 19305 154426 247788 58516 58516
4400903f6ff7f 45191 3994 7988 22768 18713 14245 45887 9810 23701 14754 1048 15976 14875 17548 8774 20221 21198 14658 18964 3761 14363 30213 59500 9777 4866 4881 9762
8000427f7dfbf 173550 71327 81803 95590 82324 86156 31052 128800 59976 31668 103498 3045 81271 81803 68016 108856 89500 29144 56160 14572 137268 79822 202377 60851 7165 2128 70144
1ec0fc0 2 1 5 1 9 4 4 2 2 4 2 8
35c7dfd 12 24 12 132 126 252 126 753 504 129 48 24 12 178 209 418 393 836 48
80000834ffb3f 23933 1969 3938 13595 6908 38933 23031 3454 3454 7655 8359 6884 6721 6337 17862 1625 6422 31017 7986 33657 221 221
8000083ffbff7 136 20 40 124 986 228 114 561 57 738 396 60 56 102 184 292 342 244 196 7 607 122 1106 202 20 20
3e7bff7 316 316 632 4134 32892 8268 14210 7105 41158 20152 15904 1264 2500 2500 5894 9288 13576 28619 5434 21736 51804 5000
3bfafb9 1255 31718 15859 109234 25155 124548 50310 37184 63436 10839 9584 19168 27497 30806 22528 17559 59306 130208 107016 24188
c000103bedfff 12799572 1127589 2255178 4510356 4283654 3743526 28001983 1277455 1756556 878278 5958751 2063055 6963833 2368529 9303454 4737058 8998230 6291177 6157935 3803996 1867583 8329283 23762541 1925943 1450057 475886
8000083d7ffff 1073260 93790 187580 265769 259557 1115013 197404 543897 138928 69464 851867 277856 319219 258060 443646 277764 55941 685173 170283 459309 489192 293211 1172844 1088181 55941 55941
80000835efbff 1346195 118104 236208 305023 334342 1473698 293952 181497 710536 240659 146976 402707 312744 586995 328352 791537 122971 294557 233241 1529812 269003 1320685 69709 69709
c000083f7bfff 90013 18902 37804 32693 74446 217695 48018 22039 33398 148228 74278 40712 40825 19629 51482 68181 81950 61299 226453 35442 37486 34420 149410 113299 68181 33398 34783
8000083efffff 1092154 140073 280146 560292 423414 998393 706755 34730 225907 787492 417084 196873 217076 42600 412485 516371 151025 782370 272793 620257 224634 449268 112317 952181 1544088 458144 458144
3efbef7 125 125 447 3451 5257 6902 8789 41823 25070 3060 894 1269 1072 2144 3019 3500 11856 20693 2964 5928 40960 2538
3dfbbff 205 205 2144 1072 14774 51980 28476 109074 56952 30962 30962 4288 3802 2068 4136 4470 1336 27264 50058 143654 3276 83426 7604
2000083ffffff 699008 142543 285086 570172 723846 3659630 769610 490496 245248 2876392 873082 2081158 252233 393232 447643 284410 1004108 1723806 271082 44698 690184 1227760 713200 2960710 502054 3405617 107910 107910
8000803ff7f6f 163090 16407 40384 159896 812249 428132 168688 769472 317648 187436 47336 47134 107119 94268 489224 68861 167104 220212 120008 220288 60004 733776 782740 19728 19728
2000027ffd6ff 12420 2761 3938 5500 5178 3664 1832 8600 2150 2093 2334 3307 7936 2376 4238 2932 1096 2192 548 4530 13319 1584 6412 1584 792 2376
17c05a0 17 136 41 65 9 67 10 18 31 124
4200807feffb7 334764 23828 43880 4948 1034680 4039435 796424 867716 2141610 203029 83984 151692 310936 155468 466404 625648 2029280 127799 1085932 86984 552862 3674133 307160 3776 25912 9896 19792
c000027ffff5f 1187588 594423 695954 652570 812248 783627 382934 1843634 765868 365175 268450 2404 373275 710378 748954 497700 903824 390103 316840 381522 380110 382228 1513271 1751862 492892 246446 382934 356404
3bfffef 171688 23789 47578 95156 13459 171688 50480 5804 2902 31331 11608 18624 7930 97739 42230 31720 21210 60859 7938 44660 32 28461 113780 187548
8000803ff7ff1 232614 881416 221262 442524 40132 168178 789226 291307 189624 34362 123358 109256 493432 71568 95154 177016 228148 122442 214154 61221 710330 884566 30730 30730
3f736f7 147 28 56 301 954 602 1148 4291 2296 112 119 280 441 406 1150 2300 169 476 4118 476
d000083ffbeff 1582582 312670 625340 54182 1970166 8424942 2644762 3531160 1103747 2526098 1103747 883828 447504 822408 1452672 2090988 416868 3735636 2086452 1261860 3252005 1261860 5778103 2156868 1241388 437268 437268 366852
37bffdf 84501 11628 23256 46512 8523 19210 3944 6256 23256 8568 5814 15164 2985 46728 23640 11460 90471 3806 7612 3764 7528 24402 34236
8000107beffff 3209709 565093 755810 977142 157369 374376 2551803 447001 87216 43608 323352 174432 618486 619359 1426836 972797 1341179 577629 38079 441080 220540 304531 972797 3370570 374376 144382 518758
80000837fbdff 721193 256695 513390 280748 794924 3283390 771657 1053977 713674 632424 493191 489337 88089 376409 704712 783892 316608 1220697 1427466 713733 1848960 1634235 889799 537443 537443
c400883befff7 9533794 937938 1875876 4015802 12356872 5706404 5499818 3423828 6180806 5763399 812134 3265948 1877394 4317040 2401422 6270882 1735380 6130768 5106452 6769270 5096549 11672082 7995380 2325200 3296346 1711914 3423828 485804
8000027ffdbff 712014 279620 327432 394340 318232 328128 363899 238328 119164 423056 112757 44218 336770 327432 260524 470448 346810 330831 54328 71304 142608 35652 239601 1044880 231808 28716 260524
84020037dffdd 497440 211066 503638 839966 1368147 997123 636252 231625 131042 713735 412485 285420 538193 115107 570840 678999 385330 780813 654536 337421 467341 1728519 30459 10153 20306
840200377fff1 791222 2854919 1050410 2292556 2046817 1292718 445879 303944 764173 621743 585380 791222 585380 1170760 271413 997064 1469845 1430724 769365 1067585 3325643 162009 54003 108006
377ffff 535223 76400 152800 305600 19044 81893 105992 163786 174772 29320 14660 70774 58640 19823 284866 193780 39646 503618 46291 102694 105872 52936 109050 330328
8000107deffff 67910 11862 16288 21667 13419 7436 38525 3718 1859 1859 1859 22799 16251 14995 29363 19126 27406 14474 1132 7237 7237 20940 7237 76305 7436 1453 8889
377bfdf 4267 828 1656 10908 8981 13328 14108 7054 43924 28216 3527 3312 6387 2948 5896 5405 5952 8956 28070 2036 54807 19652
2000483fff5ff 1829471 187440 374880 749760 624690 932945 903380 475655 2232405 730025 572175 100767 1043486 497778 403068 714340 1404715 907420 280325 440825 176110 502375 1155412 1986205 23965 47930 71895
8000107b7fbff 331310 88228 111028 107608 114111 65428 105718 207738 103869 350813 350048 74455 78911 65500 164099 180525 265538 181609 182374 200968 136398 91187 463245 65428 16745 82173
8001307efff7f 1200364 224709 309377 364584 236490 140041 798805 57344 36132 236651 92308 272700 249880 485599 380217 68822 512908 241821 52373 86976 173952 98623 272760 1345574 140041 43592 7460 14920 206013
8002107d7ffff 789209 113845 89284 40162 55763 312975 1847480 536666 943886 792719 552847 3244166 731798 114933 253883 444954 598138 254427 654659 1279320 965607 1390549 648138 3446192 138406 89284 312975 540665
2002837f7fff 789398 83147 166294 332588 192376 1365649 67561 441123 244716 104680 52340 422399 209360 90290 615961 361160 644074 220203 564305 472999 347656 173828 196231 784924 52164 26082 78246
3dbffcf 31120 4948 9896 19792 4948 8464 7032 4168 2084 15121 8336 588 9059 16525 2352 23640 27092 8656 3099 6198 3740 14960
8100443fd7df9 69480 35134 54560 87440 75276 46386 137792 30074 71292 14536 27792 41688 76034 68212 48532 25938 34380 12969 89429 55584 141412 33180 17496 15542 35134
82000477fffbf 325923 108550 129164 170392 620632 251574 162998 118521 66650 33325 246688 98544 51520 165853 87936 294016 53184 192250 363916 307539 215312 125034 88329 388072 87936 89210 142390 34756
37ffbff 4719 732 1464 2928 523 614 411 1131 1620 312 117 624 155 2592 1240 620 4719 310 2523 219 432 216 645 1524
34bbfed 40 5 220 1416 474 237 581 237 2543 136 10 110 65 130 150 812 1494 2838 300
3fbb7ff 976 24 650 1276 1624 6392 3944 1972 15721 1496 107 1300 200 150 300 400 3848 9420 481 1924 3775 14184 800
8000883fb7bff 578315 6799 135110 270220 135114 571002 393645 283150 102734 632954 153433 238052 121512 571516 243024 466818 342882 165293 87562 155902 43781 299948 1002290 8 19222 19230
3bbb7fd 602 186 3311 886 12104 12024 1826 22409 913 19665 372 1877 1089 2178 2479 8372 14566 2093 4186 32500 4958
a000903fff3ff 606581 65163 130326 204096 195580 321484 208591 422389 333169 602115 180503 150821 207103 183494 79736 342708 109476 104733 243949 262057 6889 559010 336588 683433 114219 243949 278019 80149
82400277fdfbf 373814 167949 223080 231424 171994 218527 131014 147708 123422 61711 320319 100396 186907 131776 214736 290854 125461 132062 292838 249868 198158 60450 388248 131776 65888 17072 34144 146448
80000075fbfff 92506 17783 30072 55194 115106 53544 26772 130969 26772 34473 26772 34473 49156 43188 37029 68564 82952 57195 96496 41476 41476 41476 183740 5494 5494
8000007ffbbff 638832 158790 231976 291826 703352 351676 175838 899781 175838 662019 415828 292744 256834 308812 532020 635998 451352 590590 317999 49838 15009 415828 225676 1198544 85604 85604
84020037edfff 2604784 379856 759712 1519424 1314328 657164 3754443 2527854 1355478 635170 468788 1142278 766330 862260 1362668 1724520 2235313 982910 2186978 2024246 1112925 1256702 4137087 302406 100802 201604
200043ff7f7f 195102 28802 57604 115208 653908 224494 174917 233425 29254 14627 234032 58508 24874 141426 99496 187148 52709 561406 205269 115208 77126 39044 103235 412940 5922 5922
3e7aee8 23 306 46 184 1186 652 23 36 36 85 134 196 616 68 98 1079 72
3ffaee9 97 401 1604 802 5379 401 3291 401 27 70 140 519 930 3264 383 465 264 465 5741 108
3efaee8 175 886 350 2450 3102 1400 175 186 186 383 580 788 1926 614 254 394 2855 372
8000487fef9ff 3653887 671700 941668 821236 815485 1038508 628184 386712 1793295 350402 862012 690047 1589384 1104488 1467397 194060 460740 921480 169603 702212 133340 748826 3781512 401732 72620 145240 619592
8240027dbffff 279676 120309 148680 147619 179632 50586 33074 154234 170083 134744 67372 616503 167083 1873 89514 159918 157233 119352 316496 264457 174744 247083 127304 611621 91938 45969 11834 23668 102405
8002003fdffff 67192 6116 12232 24464 12232 6116 35656 16128 20024 17887 13753 69254 16536 5256 24284 31536 21024 24284 5256 43312 14504 24433 24743 15944 83014 9619 9619
2ff5eff 10668 2143 4286 8572 12516 11872 5936 33040 11228 1914 9294 8401 8525 10284 20568 15036 3448 6896 1724 7016 26624 19749
8040203ff7eff 831467 110729 265534 446840 1172789 901276 576980 1761000 377079 769300 785545 48539 264204 500610 1052892 764539 533618 330220 407756 165110 1119169 652788 410622 1845550 252684 84228 168456
8080247dfbfff 6234452 1425684 2088204 2892500 6564900 3582068 1877246 13793875 2073938 1036969 8038926 565808 2732044 2516960 3054972 5428744 6469352 4643628 5977896 1467529 4632707 2369250 4833372 11512204 763164 86212 172424 340600 681200
80000077fbfff 7831392 1662836 2711542 4253182 10176164 5088082 2544041 7817130 3250781 11307840 1413480 2826960 4194824 3552536 3230150 5846170 6911544 4077890 4650971 3455772 2605899 5211798 10097120 15438404 614130 614130
3ffbfff 19606 6835 13670 20513 89754 54712 27356 158995 19670 9835 62708 39340 27340 30045 17274 34548 39051 21584 97832 12223 9841 13593 39818 148893 85632
3ffbbff 14324 5173 10346 18118 27060 51780 25890 167855 76500 25890 25890 20692 6640 8063 16126 25612 30216 101569 10180 15108 169278 7554 58164 21008
8080243bfbeff 843014 141350 282700 338356 539480 443600 363838 1043941 254048 269125 174412 251150 217344 484320 654390 713542 284076 553138 126965 142038 71019 514556 1183626 46909 284076 16735 314250
8100403fffdff 1439828 215067 430134 860268 785960 1490639 1409357 1111320 2225503 353055 1356853 384406 72742 576401 721102 145484 1080060 1201353 901893 776246 739209 388123 1852498 865803 2741476 813283 161737 651546
3bffdff 36540 5760 11520 23040 13715 74894 4390 23461 1051 4018 2102 31399 4488 30780 4488 8976 13464 18488 20251 16880 8440 13509 35054 57072
8000043ffff7f 4083927 486856 973712 1947424 13013334 2807397 5573871 2284418 14255204 4568836 3563801 2953036 1285775 2472388 161092 4820916 3673444 3659001 1409635 6451664 1576892 3153784 788446 11205501 15853278 1087451 1087451
33fbffd 2959 1677 13188 10457 1957 32953 4846 2423 12904 23476 1095 3354 7665 3029 6058 4451 3029 3029 9098 15167 38515 21248
8080103ffbe7f 249234 72408 144816 632948 773184 441036 1415768 110259 858976 110259 235188 460986 291656 528868 515084 276880 153216 138440 69220 179479 69220 1038455 1322572 81666 27222 54444
3fffbef 129158 20059 40118 80236 31314 53294 45020 22510 118766 36746 42569 7798 14395 86906 31192 107612 37142 43092 61662 9884 19768 4942 35980 159417
3ffbdfd 10456 18675 107158 75656 59509 221161 43362 130878 40595 21681 37350 49852 20721 41442 33032 20947 21173 86500 43250 135906 21625 171417 120616
c400903bfff7f 5587896 563636 1127272 2669357 2172947 1924742 6149155 726964 1407452 1257426 30126 1835433 1714470 1809386 1500404 772311 3029813 1749134 684809 1806812 1546880 1136922 2424474 7276991 1313055 196502 363482 726964 419111
c000827f7ff7f 8089983 3273884 4433070 5694093 4430512 4529791 10063722 5490419 22274509 9316130 4568657 1067581 323435 4492664 2114698 4465787 7604544 5053063 7184370 4027635 4055389 3181404 20221437 20507925 2114698 1057349 1664708 2335173 2501582
8000007dfbeff 5490 1118 1672 2170 4502 5768 2668 8727 5546 1334 4565 2216 2084 2852 5140 7068 4108 5364 5235 2054 353 2054 9464 564 564
8000007ffb3ff 425241 80382 129156 205530 418359 563808 281904 626818 4370 787101 195096 194805 181662 413934 569847 265650 408144 66070 336284 98279 136582 204072 842436 31608 31608
8081203ffb7ff 4501013 716181 1432362 1278574 3306176 3000618 1737372 7804446 1640458 1592001 6064591 1443293 1162476 2622356 3823281 4450069 3245130 3255318 40752 1543544 3087088 1385502 3830234 6071335 490473 1543544 612586 1421431
80000077fbeff 2799872 526484 849292 1342544 2772408 3671592 1835796 4255068 4570776 571347 1142694 1291232 1268152 1208912 2679320 3683136 1682636 2577996 1523912 952760 1905520 2666801 5479960 203676 203676
84020a77fffff 90457760 11312286 21555300 41506692 31335722 160534953 50824522 61095859 16086800 33530433 26265966 79251429 22223365 7234066 36957248 50491564 16072040 66145794 10339843 64560516 99588505 86881820 56358911 22721307 128629473 1069272 534636 11846922 19001499 6616327 25836002
8000007efffff 188404 21286 40798 98490 127336 200960 156182 78091 377557 78091 646169 111404 78048 76480 19792 72620 123674 206904 102566 134306 165160 268612 165160 558074 309468 1774 1774
3ffbdd9 3962 11726 11726 23452 11726 76219 46904 5863 4809 5910 1948 3896 1882 3510 14306 45356 4831 9288 6526 83999 14935
3dfbffd 2599 1720 11616 11161 2098 26324 10706 18572 2759 58972 5568 3440 7259 2940 5880 4501 3926 4912 17690 30879 2456 55376 19716
3f7b3f9 15 51 50 38 104 52 26 170 22 27 12 24 21 6 38 102 4 38 194 62
8000027ffffdf 7784193 3836015 4132812 3770003 4813994 4835570 4581925 4437444 4060894 2030447 14418364 3626167 82373 2777973 4627050 4825113 2890758 5202708 2229822 7729327 3913558 6001898 3594617 2791402 15661229 3539218 956403 4495621
8002083ff7fff 470458 6882 242111 484222 243434 1859491 965798 434975 384405 285494 190121 1272551 378846 276240 415683 648266 832317 138120 555126 1108185 464215 461986 362363 352829 1603458 2646 94748 97394
3efaec0 304 524 1975 1012 131 16 16 48 80 144 492 984 195 246 1693 32
8100027ffffef 1923388 473214 668748 920976 313235 857088 718199 628810 475484 237742 2048177 605136 25220 599682 1102952 517400 363464 872107 671840 1226527 391790 687440 637258 485737 2288780 277680 138840 70688 345832
8000403ff7fff 949430 202490 404980 815744 893008 1858331 507688 1008296 3146348 1004080 660381 1381968 198291 248872 498068 989704 1474584 786861 826458 663212 821600 331606 3004363 747264 2638443 504824 504824
8000007bfbfff 730564 168236 267922 352430 1001512 500756 436938 1996778 373120 186560 988182 746240 398744 322512 308366 548182 636752 348924 703310 858438 351655 548182 2094513 1427148 68550 68550
8000007ffbfff 58630 12363 21126 32567 88778 45416 44008 163506 42600 6769 80485 11002 35052 28035 21832 40064 44893 15446 41176 42288 20588 113965 10294 144381 119340 3600 3600
8000007ffbeff 3278363 629078 998766 1461184 3155425 3847204 1923602 8189786 1629118 4538983 888180 1478752 1339657 1569018 2878646 3898855 1660912 2177662 1476678 1972526 1767390 986263 6413426 5877408 259390 259390
8000803fedbff 812776 91447 182894 365788 275066 347853 816017 650349 420640 1350985 293750 267754 228255 493074 456510 722089 760173 363749 270988 351045 135494 834938 1259004 190931 190931
8002043ffffff 7063824 984268 1968536 3937072 17257589 5693040 8220708 3515979 3094886 3012048 1705826 11639469 3043784 2372756 4649686 942886 7605252 969753 6926616 6207624 11116761 6247980 5488632 2148576 2696039 13764468 2181104 399604 2580708
2c00d 4 1 2 2 1 4
80000077fffff 462236 129088 156024 147232 173044 185950 397712 198856 99428 665549 99428 261585 107744 118348 77192 239760 300176 432084 261226 282692 265208 230240 70673 128581 677696 102152 102152
37fbfff 45072 5780 11560 31988 47408 37422 52416 62828 27436 202773 73240 11117 23120 22348 16944 33888 45428 26474 36004 47116 111264 9001 194301 89392
4000803ffffff 46387375 5521670 11043340 22086680 14822626 14198708 34313171 15045950 13574790 52464840 10140836 12134813 9860189 3891331 28774556 8199818 15565324 22930830 33486740 15240939 14916554 8251566 12577544 5107180 38994825 53657781 1962794 1962794
8080007bfbfff 5646705 3849680 4208152 6746450 11726207 11087051 15691386 18568318 9284159 18248334 2047387 21751906 2597624 7355887 9050070 15772668 17207033 11669991 13126176 9315948 10281033 8892075 4657974 24124504 3491208 1163736 2327472
c001207fff7ff 6578196 810734 1496207 1938980 1670137 2814275 3022195 2235233 3124474 2396176 5276660 1751973 1479110 2139446 2274167 1293708 4146757 2254591 2235015 2342383 1667878 2487112 393372 3244820 7156881 125261 833939 1667878 1511898 1115180
8000803ffbbff 353 56 112 153 216 205 346 279 194 521 103 115 103 194 279 346 205 216 153 112 115 56 353 521 109 109
8400027ffdfff 213908 97076 104253 112356 103404 103481 96458 52069 57238 68468 34234 261061 63026 102478 104253 96150 121308 112279 119456 174957 81010 114382 73844 38601 228314 89899 6251 22240 73910
29d7bbc 7 14 7 5 91 7 1 48 7 4 3 22 4 51 4 8 91
2c5aab1 45 374 113 198 86 298 85 40 288 85 40 80 496
2dd3bb4 318 166 636 3621 318 325 1916 290 318 286 778 2080 127 127 254 3620
39fbcb7 534 534 1196 3801 364 1148 1532 860 449 808 680 1980 557 614 978 340 1276 340 2845
2c3b8f7 225 960 1920 11427 960 480 160 6504 876 597 2526 6384 597 640 1194 11574
3ddbff1 62 188 536 268 1777 268 332 942 258 291 94 32 312 372 1184 349 436 686 186 1271
2efb7ff 364 184 368 736 1108 554 3236 554 277 3260 2216 551 46 226 92 456 820 1406 2869 114 5624 1755
2efbafe 139 278 1048 524 4673 214 2808 1200 4064 508 744 1097 1488 2409 252 486 624 744 504 7108
2f1aa90 66 28 46 56 8 8 37 9 17 8 16 93
3d5dbf8 20 1124 40 855 312 156 275 624 98 146 146 272 832 318 199 239 159 1193
3dc5fc1 26 186 60 30 39 27 93 15 26 120 28 34 27 39 17 185
2cbbabf 31 142 284 112 1730 56 222 306 972 127 91 384 1000 174 166 250 182 1735
35bafb0 1532 914 7890 4470 457 593 272 75 347 788 1576 4388 394 8035 150 375
3ffbdf0 10004 3988 11246 1994 7577 6620 5811 1994 500 500 1000 1500 4000 7470 530 1053 684 684 22303 9010
2abbabe 163 326 9 2168 146 438 283 1102 86 160 447 1175 229 292 137 320 1961
3d5bfd7 1340 1340 2680 8710 322 161 1762 644 1524 3836 670 1220 1220 5000 984 1601 2728 1830 610 7796
2f816ff 12 12 24 48 96 204 1005 408 2061 816 102 473 328 840 485 1940 722
3ddfdbf 4739 766 1532 766 383 383 3657 383 1226 1838 623 935 3042 1388 694 694 1850 347 311 1654 694 4687
2edfaff 1131 174 348 174 87 1154 87 2415 1213 696 87 184 37 736 1435 368 893 682 628 736 1867
2f53fff 900 154 308 616 2724 1362 3968 5448 58 24857 6666 4230 1391 746 2984 2606 4630 12042 2795 11180 15699
2f296ff 361 84 168 336 168 84 455 311 1984 622 168 277 371 361 868 444 1776 644
3fcffff 49359 7915 15830 7915 708 708 5338 2669 18959 2761 599 31061 7915 5882 29545 12998 6499 4184 8368 3738 14952 10048 6499 49024
25bbfb6 83 790 4461 2974 21367 12706 1487 1768 396 1746 1467 926 2297 4594 12162 150 23248 2934
3dbbfbd 1401 570 1172 586 140 3211 293 594 789 351 293 477 830 1660 1214 996 415 747 1017 415 1629
2ebbabe 150 300 4630 2315 18206 14302 11735 1755 1195 3974 4623 9246 6645 5342 6061 2876 7948 7873
3fdffff 39867 6202 12404 6648 3324 3019 1784 892 4300 244 1410 23398 6425 4851 22706 6108 2360 2055 824 1648 936 3744 16350 3054 45281
3fffd7d 92 126 343 412 72 524 314 167 36 252 184 92 58 117 234 100 196 4 138 50 145 652 368
2f3f6ff 37735 4464 10766 21532 5329 49012 13128 15490 112027 30980 6564 731 20468 10234 2924 41213 20070 53268 23199 92796 42124
2e9fbff 48 8 16 4 10 5 16 5 16 16 32 6 4 24 14 8 11 11 36 14 60
2cffbff 3617 978 1956 492 3472 1736 11064 1048 5404 868 3912 735 461 334 1844 3840 1396 6972 960 11140 1844 6491
2f7bbf7 3617 4078 8156 43152 21576 57600 10788 74770 11534 24404 2039 3437 11068 30408 12008 24016 36964 3002 88270 6874 45667
27d1ef7 64 304 848 4136 1710 98 7799 473 480 1696 152 1024 1270 4510 407 912 7589 2048
2f53edf 60 48 96 192 408 768 1440 5987 485 2395 384 12 48 168 1077 2922 548 2192 5296
2fd3eff 99 15 30 60 30 398 224 225 1175 389 61 56 84 336 32 64 282 500 168 672 624
2cbbbb8 18 135 304 464 252 76 72 9 12 60 138 123 246 586 24 141
2f3beef 3285 582 1164 2328 582 4656 8148 34850 2882 13414 2328 87 2616 348 174 6162 16980 3560 14240 30052
3bf0fee 4 12 24 164 234 82 553 328 79 84 56 132 160 42 278 33 731 28 104
36fbdff 1242 508 2436 2212 18286 1988 2508 520 7193 5016 627 6340 3706 1552 3300 2894 8328 4164 1041 4164 12315 7412
2c7bbff 45999 12360 24720 47520 35792 223112 24064 66208 52240 17896 49440 17089 39867 59040 118080 54480 14760 94200 94200 141813
3dfbbff 27532 27532 57604 223752 140063 818054 56374 608905 502648 187242 115208 62821 191140 188600 377200 233327 84374 131986 30645 878250 287980 94300 329933
3ef2ec1 44 648 1084 3805 2038 271 44 176 88 176 964 1928 329 482 3439 264
2f51eff 372 372 744 1488 6552 2976 5580 4980 26825 6236 3724 1395 2904 2904 5808 11616 4421 17684 15907
2f21eef 12 12 24 48 84 192 360 1507 109 611 96 24 273 738 136 544 1340
3dfbbff 1798 1870 3740 3477 16048 8024 4012 26437 4012 8602 9932 2018 4260 6640 16005 8740 8960 11280 2185 4370 5200 3320 19010
3ffbfe9 310 1296 1748 2570 874 7615 4886 861 124 324 62 248 496 1268 2412 1190 3634 695 122 9785 124 572
3efaec0 916 1596 5869 3010 399 60 60 120 180 480 1460 2920 605 730 5055 120
3dfbaff 710 710 1420 1187 4170 2780 1390 7153 3432 2840 800 1780 1780 4863 1142 1800 2942 1021 900 3524 36 6804
2fbfdff 11044 1880 3760 2610 1751 3568 1784 892 5385 2150 5370 2245 3094 3934 2136 338 5939 1108 3108 277 1108 12376 9021
2f41fff 13 13 26 52 104 195 429 806 403 2773 436 1176 256 26 736 1664 328 954 2974
27d3d9c 154 308 154 1724 49 151 939 154 154 329 111 976 111 60 162 1730
2e5a8b1 59 646 224 308 448 147 88 426 84 134 42 8 756
3fdfcff 1030 206 412 206 103 669 103 1603 206 824 206 334 518 448 790 224 598 112 412 224 18 224 1666
27bb5bf 1359 92 2552 6572 3286 11722 16322 5104 3332 2231 5271 4170 10600 6976 3410 2650 9412 1130 8953
2edfc7f 5770 1198 2396 1744 872 436 1430 1471 4792 1471 1254 2778 2208 2232 436 558 2244 1104 1435 7331
3ddbdfd 201 106 212 1466 2932 1420 14112 34 1443 8340 1443 521 214 1444 2806 8498 1296 1403 6 1271 14250
22f15bf 80 104 232 464 232 1075 928 232 232 213 48 484 351 1364 820 725
6ff56f 77 14 28 56 35 14 14 14 14 1 8 54 4 75 2 46 74 2
3e9bdfc 54 108 110 54 38 54 38 723 385 68 102 48 204 51 51 360 51 102 663
2ff3d3f 212 24 48 96 1288 382 48 48 740 48 188 752 64 186 118 93 47 93 47 1346
22ff5ff 643 114 228 456 135 134 96 328 228 228 164 47 106 376 188 643 94 780 328 192
2a985b7 149 83 166 403 332 112 58 83 66 171 364 502 183 100
32bfc17 343 100 200 1156 368 664 25 35 304 336 368 252 168 168 168 1057
31bffbd 1224 368 736 322 174 1684 161 13 161 176 248 163 637 382 326 270 1163 163 163 2000
6fb5bf 88 57 114 451 228 368 228 114 114 114 148 179 81 296 14 427 724 7
88010037dbfff 3831 413 826 2709 413 3831 413 9402 2820 2336 5396 2900 302 1992 5410 457 1992 5571 1992 2816 4912 3624 6826 3504 1168 2336
200026efd5ff 12018 3120 5044 8294 5668 7618 2852 4948 2834 2834 2834 5759 4335 1794 10920 4218 6536 11466 2109 4409 6518 1196 598 1794
800027ffdcff 37558 5995 10466 18646 14288 7144 3572 79981 13276 19533 13276 11883 21204 2286 23004 44484 26174 5751 21384 11502 12514 11425 32124 1524 762 2286
3fdbd3c 4 8 504 4 454 166 194 128 88 84 176 69 71 199 71 54 144 88 418
2e9af50 64 1 39 32 16 16 18 18 36 3 3 6 30 54
3e9ff50 1408 88 137 376 536 771 134 226 18 244 686 124 173 346 6 173 1454
1440026dfffbf 39491 12582 16092 14040 21276 11381 9288 15459 9288 3130 16200 9288 1406 10047 24528 23768 9616 27125 7076 14528 37063 4808 17550 9072 4536 4536 4536 4536
27b5dbc 120 240 120 721 996 75 120 405 119 112 232 700 292 116 352 116 996
27f9cff 11884 2230 4460 8920 7080 3540 19665 5240 5770 8655 5770 15190 5536 1800 12528 1797 1652 20491 2768 21452
2f79cbf 2430 646 1292 2584 1292 6712 2831 1292 4971 1292 4162 2378 1014 2028 525 3764 1189 2061 8221
2ff9daf 3956 704 1408 2816 1541 4756 3082 704 1022 704 4208 956 3420 1083 1476 656 2624 478 294 5498
25bf57f 989 172 344 688 3 384 172 172 258 172 11 180 626 44 967 1288 22 22 194
2e7fdef 17912 3274 6548 13096 3369 4872 6738 6928 3274 4911 3274 758 586 13320 3006 16422 1503 8794 1503 4017 24287
3dbfff9 6862 5489 4116 24332 2058 38086 2058 2017 24962 17483 1029 2206 5996 8561 4412 22252 8213 5563 5563 11126 5563 49037
26e9cef 4 2 4 20 36 6 144 13 87 13 14 2 26 88 24 13 162
2ebdffd 592 1076 2368 42496 1184 7635 1184 7635 8270 13830 23320 1184 11176 9508 7840 15680 5999 5999 2490 19362 32720
3e3f6b9 2097 1554 2640 4044 5160 9349 3726 1011 1099 2874 1876 2198 2520 5918 1729 1260 2704 7403
2ffbeff 15553 3212 6424 12848 34148 17074 109375 40309 8537 15139 8537 10143 4437 13176 12476 11776 70190 10335 22521 455 54006 5888 76039
3e5fef0 1989 840 8 420 420 3661 3034 418 34 454 488 976 1044 261 1936 261 522 4814
2efddb8 60 30 221 139 14 15 28 26 6 22 38 136 17 8 251 19 4 32
21fbde4 9 18 14 9 118 62 94 8 22 13 12 2 44 10 65 164
3e6ddef 214 16 32 762 1310 340 655 191 8411 4602 570 260 636 94 2024 506 4571 506 1012 7494
3bffdf1 42 1188 2334 2109 1167 14314 8122 11776 1116 886 484 1328 1632 1772 5518 1905 7359 270 270 540 20204
3f6beef 593 776 1552 1160 9873 8 612 896 1216 5782 486 209 2704 5408 209 292 896 904 1808 418 10106
3e5bdf0 8 16 12 8 2 107 58 7 4 4 8 28 2 56 7 14 95
2fba9d1 77 1758 249 564 82 797 115 38 908 96 95 190 308 95 131 1551
2a508f0 20 3 5 11 2 10 7 20 1 3
2fffcff 25034 4560 9120 18240 56 11390 43250 22780 5695 36440 5695 734 13600 7608 1468 5972 20530 9714 1616 53084 808 595 66531
27f3cf5 8 16 92 32 208 64 16 128 16 24 44 32 128 23 32 41 16 240
3dbfabd 360 91 168 84 174 507 219 243 42 36 198 144 90 180 288 45 45 342 72 448
3e7dff8 453 6692 1812 2402 906 2222 906 11286 2107 906 502 1354 1403 1452 5110 726 4544 726 6233 7642
2fc5dfd 7352 2944 2944 5888 4424 20112 9078 4041 2212 11171 2212 4408 17420 3928 5430 7565 2715 3021 27891
27fbeff 286 299 598 946 299 3820 2370 634 672 1272 1344 318 333 1494 694 1694 333 666 2910 1200 600 2934
800026b7dcff 8543 710 1124 1804 1526 2194 33348 10354 1097 18312 1097 1115 7014 444 2082 18951 6237 7920 9017 27329 296 148 444
22fbcff 19 25 50 100 50 296 24 176 8 79 50 36 42 84 138 24 96 336 121
21ff5cf 14576 2509 5018 10036 1925 5496 6558 5018 3080 704 3049 8314 2816 15448 270 14507 266 8842
3effc5f 188 40 80 184 260 1027 514 576 85 160 160 172 320 124 344 179 160 44 126 160 1005
2af39ff 372 52 104 208 2223 676 156 1144 265 8 338 320 1280 95 380 484 2465 88 434
28ffcef 836 133 266 532 228 59 264 114 380 114 36 329 410 72 872 36 491 114 566
23fb5f7 523 307 614 2493 1648 4 612 925 824 412 212 848 1663 212 424 2690 212 865 1236
2e79c17 332 252 504 3425 758 1824 63 896 1792 233 64 64 594 228 3287
26bf2bd 843 210 604 302 1460 2628 1057 365 163 1070 180 596 1012 1314 551 506 2077
37eb5bf 2246 618 1236 3260 2472 2698 1518 2290 1349 759 1014 2642 2028 1014 6184 338 2442 169 169 2446
88010036dbfe8 1116 412 346 614 582 220 374 430 74 257 554 490 257 514 356 508 364 868 330 110 220
2000262fdfbf 526 150 236 376 258 334 304 32 45 167 219 167 263 177 96 494 182 600 828 174 64 32 96
2f9a5f7 497 224 448 818 224 497 1074 336 224 1 452 98 1 2 2308 1 1299 180
2ffb197 549 170 340 1058 737 170 170 32 468 456 31 118 234 64 699 32 89 971
3ff75df 26600 2149 11884 23768 21392 73576 43956 22580 10696 10696 7586 24451 15172 41316 19268 7228 14456 47196 7228 28084 7228 28084
22f7dff 8 4 8 16 58 12 19 20 12 8 29 8 3 1 12 24 6 43 60 53
3cbdd17 76 48 96 426 148 24 275 24 111 104 148 78 52 52 73 52 447
32fbc37 4 3 10 56 5 6 32 4 3 12 31 3 1 6 6 6 52
2ef9b17 1308 620 1240 5687 2454 2860 478 336 2032 1636 779 620 1016 818 964 2480 4638
80210036faf57 220 166 122 2817 959 817 454 1138 503 540 696 1226 861 142 409 409 978 699 1236 630 210 420
240027dffdff 795 305 410 420 440 357 10 218 10 220 520 220 12 318 360 448 424 312 899 212 105 105 105 625 200 100 100 200
a040127fffdff 499 199 278 276 278 199 851 442 182 168 344 168 66 234 120 544 472 234 66 242 530 171 345 171 689 120 60 120 100 100 100
29bf7bf 1256 339 678 1356 678 1870 2371 339 79 1456 364 460 97 1380 1020 760 1443 510 2376 2740
8040007dfffff 10325 3829 6108 7448 3128 14781 1564 6722 1564 3322 12750 5698 968 2026 6496 3576 8820 6764 5301 3400 5006 5006 6198 4291 21323 3576 1192 2384
2f7fcbf 4919 634 1268 634 317 1690 3252 634 1268 634 294 1383 2608 101 620 652 588 4188 294 1480 3042
3cbf2bc 83 1328 664 1791 3676 2276 166 493 250 660 1070 2147 865 535 535 1192 2237
357baff 470 82 164 956 478 2991 1748 717 478 478 328 656 268 956 1490 67 825 2226 314 2088
2aff5df 2129 376 752 234 315 254 1270 564 376 376 63 922 768 252 1061 126 614 1068 126 1646
2adfcf7 6681 1212 2424 2304 1197 1182 4848 1212 1818 1212 283 4104 1476 738 369 2748 8234 2160 3978
3affd5d 1460 662 1324 1720 7351 336 3902 4172 331 664 1460 2 1328 2256 3184 1671 1128 1086 1128 7351
24fdffd 8287 2028 7373 3980 26040 587 6764 8139 1990 107 1990 6510 12456 2141 5021 7901 7628 1510 12226 24912
37fffff 2464 258 516 1032 7721 2272 1136 7771 568 7932 568 1796 4286 1540 2206 1540 3080 2713 2872 2664 1099 6136 1436 1436 11598
26f98b6 264 528 5186 1073 2539 2362 66 1042 2084 170 386 147 3998 193 3998
35f7ab4 32 121 76 300 75 2 75 26 6 134 19 52 104 68 11 26 235
26fbeef 18567 2809 5618 11236 5624 2812 26732 33136 1406 15124 8439 3343 19101 6686 13332 10202 13718 21707 5101 38313
35d9ff9 1080 1504 794 1248 14 3954 7 59 7 1445 992 1874 424 848 1696 1518 424 424 3896
8001003efb7ff 7971 1288 2576 16666 1288 15099 5152 4037 3243 2846 9408 5009 3044 9727 7347 7128 3044 6088 2530 5060 1583 8619 20413 2449 2449
8000027dffeff 129890 32784 35960 27508 53298 117780 58890 563799 201574 29445 428230 140384 35538 61568 29608 186564 72794 173260 229314 102335 86630 256101 86630 499200 29608 14804 44412
aeacef 927 324 648 644 2625 1296 700 648 432 607 1216 456 305 1220 3216 1224
27f3dfc 28 59 56 218 112 165 52 56 32 56 28 76 107 41 124 6 190 3 259
2edbee9 29 567 125 214 326 85 178 170 126 81 324 81 81 162 586 31 62 412
3e7f7fd 5692 3229 5496 20140 10070 15270 5035 6711 5035 28073 6458 10244 5122 6445 7768 15536 9444 7768 9710 3884 13660 21628
3fed5ff 898 285 570 1140 1382 6703 2764 4958 2073 1382 1382 449 164 898 139 4284 1532 5855 766 3122 766 5562
100146ffbcdf 979 272 541 272 1646 1067 677 535 807 535 372 338 667 372 344 1159 578 1254 264 456 1527 3 3 3 9
3befcfd 10344 1644 848 1592 110 1409 55 2092 5532 610 724 5080 2896 712 1626 1757 47 356 356 1448 9234
2fefcdd 32718 8947 9967 19480 6242 10904 3121 12861 3121 1048 17511 5212 2606 31033 12068 2836 1102 1418 2805 29722
25dbfe9 216 3145 3970 2366 808 9206 1616 1680 6097 622 694 3276 3623 694 1388 5858 2929 11264
100027ffd5df 52444 27150 27684 28270 34222 13714 26360 23968 6857 6857 24226 27684 27098 22318 45808 12914 5060 38880 2530 19239 2530 19239 26616 482 27098
a200183ff7dff 13627 1425 2850 5700 3098 28692 10408 7187 2784 5328 5642 5328 3220 8982 12880 9896 3314 14248 7000 9169 3624 5235 3624 10877 496 248 248 248 248
100027ffddef 9964 2142 3716 6580 1574 4896 4940 402 2448 5478 2448 4274 4116 852 994 1884 7270 3610 4006 1805 4247 1805 9725 568 284 852
8081447effdff 9400 2310 3108 4704 11620 4634 9463 3241 5887 16849 6300 1456 1912 5178 1512 9160 7904 9622 4087 5128 7721 5128 6932 14688 1512 1848 1848 1848 2352 4704
3ffbafd 327 1049 1162 8065 2092 4184 1591 974 1046 2098 2279 903 1806 1333 2044 120 2159 60 5218 60 1394 5212
21e7ffd 270 66 34 148 89 18 510 9 15 9 15 26 8 196 16 203 262 8 516
26d9cff 1606 1024 2048 11224 1024 14566 7261 7148 17132 1628 1024 10950 1296 2592 7203 3876 13256 26512
35dbef1 2199 154 2958 1232 6942 3189 616 2573 308 77 2276 154 2946 3924 1328 1473 1473 6520
a200043ff7dff 274128 41088 82176 164352 637450 208452 215480 178138 18366 107740 213642 107740 52084 180956 208336 75186 309828 362300 181150 162174 110617 140931 110617 354573 120252 40084 40084 40084
3fff5ef 88938 14274 28548 57096 25254 36234 43920 30744 18117 18117 2894 48810 28476 6060 53392 41334 43050 15852 60756 7926 22383 7926 22383
27fbcf7 4030 2914 5828 20046 11656 4456 6942 2228 8056 2228 3176 4292 8338 1588 6352 11912 246 14885 123 17472
3afbdfd 12988 5482 3896 13130 3792 12856 1896 5401 16963 13546 974 2084 8336 16672 7090 10012 11688 3545 3159 4168 24170
37ffefd 12614 1533 3066 10041 8176 4088 25488 16930 2044 4467 2044 2848 12614 1315 5696 10077 10170 7508 3722 5598 3478 5085 22380
27fbcff 25838 7465 14930 38465 29860 33882 21834 28859 10917 27858 10917 8907 27134 14361 17960 20082 39907 8786 32875 4393 76420
88010037deeff 873 179 358 1611 179 597 716 742 393 816 643 385 276 803 466 385 770 714 728 772 522 1286 408 136 272
a240127bfd6ff 76948 38788 38788 38474 39362 39882 27852 33462 40448 17326 10618 38160 38788 39102 37586 39470 52540 22870 21680 79454 19503 12795 38788 184 92 130 12978 6270 19686
2ed97ff 1149 225 450 900 450 225 1149 450 203 2156 651 649 1048 524 793 131 1778 131 3425 827
2fff7ff 33 6 12 24 12 6 30 6 3 48 15 12 3 16 8 12 16 5 3 33 8 4 75 24
2eff7ff 305349 49680 99360 198720 105984 52992 504109 26496 13248 178768 92091 102672 35665 67100 152904 142660 132416 264832 53869 99312 66208 475795 238708
3dffffd 28680 5464 10928 29900 14950 7475 69223 7475 23141 9813 6503 17682 9128 28680 3664 18256 32848 32090 21446 8212 16424 42481 5751 12254
3fffeff 134802 12397 24794 49588 117122 126762 11857 335702 136402 69714 17605 35479 46875 122405 46875 93750 140625 103048 71130 46619 1891 51524 151060 46875 149547
1000482ff7dff 434499 64267 128534 257068 203446 304134 215316 128741 489154 268243 9494 165990 21573 348659 86292 450726 108870 100622 279005 22952 109436 675745 465006 21083 42166 63249
2000027ffd7ff 365060 87216 141784 234596 148100 192660 227212 113606 56803 788526 154532 153133 168708 141784 48972 321092 131184 185752 249474 435811 46438 683336 92876 157801 32648 16324 48972
3bd35dc 8 16 988 537 478 291 447 249 8 380 760 173 156 841 51 190 455
2fbfdf8 696 8308 348 2385 4482 2164 485 3930 174 466 678 1144 1592 2040 445 94 8840 796 1977 4900
3ff7f7f 1988 827 1654 3308 4628 2314 11410 6942 1480 2314 3968 2314 1006 155 4024 4000 4274 1962 2708 2000 15050 2000 1000 4968
3fdfeff 121 25 50 100 50 21 132 29 37 50 75 50 30 6 120 60 100 19 121 30 119 30 15 90
3898ed8 4 652 145 2 2 236 327 50 348 63 174 87 646
3fdfbd1 1542 5828 3218 801 1786 2493 1103 1457 840 1542 840 1680 2520 1122 1404 1128 656 2256 840 3400
3ddbedc 96 192 1140 1003 262 70 524 240 405 208 112 416 720 207 206 398 796 208 661
36dfedd 12 7 14 18 87 3 12 2 40 7 12 12 5 24 43 6 5 10 12 73
3fa9cfe 26 52 158 316 208 58 1857 420 1002 95 28 524 944 131 104 262 262 262 1675
2a1b6d1 1 78 48 46 44 10 20 23 22 48 50 74 30
37dfbdd 6604 4615 9230 7496 55479 31104 4277 2452 8503 7776 6878 5733 1392 15498 28457 2294 4588 49377 2294 1147 19878
3fdbfdc 882 1764 27546 25339 21450 12541 5020 2510 18316 10040 10184 9302 20368 4770 1223 2446 19197 7724 13002 10528 26664
3dbff7f 8462 1537 3074 6148 3834 12744 7668 5894 1917 6368 3715 3596 1692 6339 2278 3384 11846 4244 4720 19247 2122 1061 8024
2f1bd90 616 148 206 3 336 53 40 40 308 160 18 80 19 697
25bdd90 422 162 88 734 600 44 91 91 182 5 101 202 370 1008
2d9fbdc 4 28 291 49 94 139 201 107 47 57 10 63 114 58 116 58 165 319
35dff51 1 6 6 32 8 12 16 3 3 1 3 6 5 7 16 8 4 31
100026ffffdf 1070402 350676 455344 541676 652838 462984 31421 455895 326419 229316 442165 231492 27486 317988 620260 478956 485486 1187984 226564 610181 113282 738100 57729 386612 246008 123004 369012
3ff3eff 690 248 496 992 496 3871 2040 250 496 880 772 552 442 1768 1483 124 828 2014 414 1846 414 207 2243
100026ffffff 20459 3701 5406 7818 239 1705 8816 4742 1106 4408 2864 6612 4408 1045 5357 12352 7174 5583 7943 3088 12984 1544 7058 1544 6612 1996 998 2994
3f3bcff 12 8 30 60 22 280 11 105 169 156 13 40 22 88 154 44 79 70 52 44 273
35dbbdc 65 130 2708 823 1074 537 2088 823 1325 588 523 1176 625 294 588 1204 1360 3215
3fbfbf8 556 7309 278 3328 2832 698 1757 3328 2336 1118 278 1396 2236 1169 814 1628 1020 3103 844 766 8050
3ddb7dc 48 96 443 544 396 198 99 544 248 204 156 408 265 102 204 395 50 92 740
3ffff7f 13382 899 1798 3596 3352 1676 20584 18388 838 385 6802 5805 1078 3537 10024 2156 5996 9836 3076 9874 2998 1010 4497 2998 20425
3ff9eff 1300 1840 3680 7360 57679 15044 28248 10829 7522 2444 11664 8284 540 23840 1559 24596 11536 34045 5768 24970 5768 2884 20388
3fdaed1 43 86 532 266 2956 752 1504 182 139 450 33 49 98 1456 20 728 190 2794
3fdfddd 352 144 288 612 756 604 452 151 148 301 176 352 32 352 408 264 528 264 132 735 132 433
3e3add8 31 1335 584 1366 2148 10075 4954 621 652 1242 590 2484 4968 475 1242 8219
3afdff9 5748 3931 18778 8456 27512 788 32344 4228 1281 14242 2114 11896 6148 8365 10582 21564 9940 3112 8403 6224 33188
3fdbbdc 9194 18388 101248 123520 89924 56328 29010 52003 14082 22716 13522 45432 37468 22232 44464 79748 39874 53272 19937 115032
88010037dffdd 54998 14725 41214 135586 200609 123690 56600 29067 30254 84988 6970 46498 60880 37655 92996 62768 37631 75262 92506 75740 47699 149066 29487 9829 19658
9100027dfdfff 45578 18500 21615 25137 21255 17246 24431 8795 10353 6595 5925 18240 9253 20848 21615 18093 29019 29146 13943 28663 36816 9934 3303 21543 15385 2708 4056 8112 5925
2c5baf1 11 174 55 6 43 8 110 3 25 14 105 28 14 28 196
29d3ab4 194 394 388 1527 208 708 97 138 200 332 928 131 262 1525
29ddab4 24 162 324 1461 194 776 81 57 33 57 285 803 107 214 1466
2f3bdf9 51 326 110 76 38 19 42 5 196 38 37 198 50 74 7 16 64 63 392
3ddfbf1 74 296 592 34 3537 17 1053 1787 165 148 74 148 296 666 1893 420 333 367 140 3070
3fff7ff 8100 841 1682 3364 1682 7799 3134 1567 17792 2904 6728 3249 1406 7259 1406 2812 27 3278 4191 8382 3652 11796 11706 1406 1521
3d7bbfd 858 164 328 9398 2438 1284 642 888 130 5505 806 1834 812 5384 18 1886 246 526 1100 943 9692
fff7ff 31699 3114 6228 12456 3593 2132 4216 2108 25248 6300 8336 8336 1603 11998 14984 6412 16189 6204 5996 11992 5152 14404 18832
2f7bdff 64 10 20 10 150 40 20 10 55 23 2 20 18 72 59 9 36 27 18 36 91 58
3ddffd6 2334 4668 52833 8921 6639 21810 13278 5659 22198 1167 2796 2140 11184 20228 10649 10649 10114 5057 29807 5592 31291
35bffff 52464 4067 8134 37624 26634 28184 13317 91802 15644 28344 31288 21075 22784 9100 59075 19778 18200 16622 59293 5210 12700 68007 113376
2f3b5ff 14844 4064 8128 40559 16256 17668 8834 4417 22791 12545 12545 10286 20292 5143 21346 12049 6325 25300 35441 26469
88010837faeff 91390 18958 37916 334519 61888 138578 206682 38869 27888 62646 36337 46510 70896 84641 100604 109294 50302 357741 54406 58526 43207 79544 21018 20814 13944 27888
2fedfff 1532 265 530 1060 588 911 1230 615 3628 1549 225 1067 909 766 501 1532 265 389 2300 324 1031 4276 2725
3dfbfff 4 4 8 16 8 18 20 80 24 20 5 55 18 12 12 24 24 10 12 24 76 9 11 66
35dbfd1 1749 11866 4423 17908 8846 4477 1118 12097 1490 2421 672 8340 4842 2881 5762 20627 2421 16008
2dbb7dd 82 242 348 1854 527 624 986 174 28 484 586 262 524 462 175 88 1872 44 1336
3dfb5fd 130 5256 2708 40564 1354 16067 7292 3646 20959 10512 12830 7444 14888 4142 12804 5847 4250 604 2125 17634 25920
3fbfdff 1403 1011 2022 4044 5398 9660 2699 35397 6752 41657 13504 6685 150 392 150 300 450 31295 953 3512 20596 10797 43188 18449
35bbbd5 3229 3824 57787 4870 21352 30228 2669 10676 15254 12025 4972 9944 7863 7402 9832 64081 9720 24050
3bdfddf 148064 1879 99638 140273 649040 730116 180908 20072 92750 45227 199276 284340 125903 168178 210453 388372 102432 130136 65068 32534 190583 609244
2ff3fff 2607 1804 3608 7216 13446 25088 18816 77152 12544 28696 18750 27818 8768 803 3212 2592 8426 14260 28520 7130 29554 84526 67290
2000026b7fbff 4574697 925017 1513520 2522269 1336152 1579030 1748044 874022 437011 3292802 2216278 1372779 62865 2032619 1890710 756231 3834116 1917058 1897262 958529 4364006 4678225 336514 168257 504771
2ee57ff 414 43 86 172 86 397 330 14 7 152 162 86 371 114 197 788 78 67 134 200
32df95d 18 88 176 232 659 561 650 80 154 18 66 308 550 77 77 154 1060
2ff3eff 211 39 78 156 1395 312 165 149 440 298 271 78 172 688 207 344 721 185 26 80 320 849
2eff7ef 18891 2922 5844 11688 4485 3660 2388 1194 3192 7440 5844 1135 11148 5484 2742 19790 1371 21204 666 1332 2664 12
342dbfc 1 44 22 11 37 11 37 13 11 11 2 1 26 105 7 57
27ffadd 392 2000 8980 17568 61390 26156 6882 8784 8980 2490 2882 2980 3078 9430 37087 3496 4715 30212 39782 4980
35bfffd 8915 1649 7576 3788 8332 1894 20043 2248 2832 708 1416 6237 1377 11307 2120 3260 4400 12934 815 3816 4372 21237
26fbffc 184 9196 8280 4140 12515 2070 7364 895 2728 4140 4140 288 104 208 8408 3192 1155 2102 26571 13624
8002437ffefd 257824 81275 170464 99460 146282 105325 276876 15442 106702 65822 162550 42072 55378 79099 102820 242140 64368 134369 37182 99692 152766 309848 168288 32184 64368 96552
3fedebf 2092 350 700 1400 708 1066 555 2908 1110 877 354 1046 696 2092 350 1224 685 1020 648 2592 175 1592
2eff4be 158 316 632 316 2576 1604 474 316 126 7 291 658 1355 247 328 2894 320 144 22
3cfffd9 1 12 30 78 6 38 3 23 64 9 16 7 22 32 16 26 8 12 8 16 101
2ef35bf 2538 152 304 608 23935 6600 13048 304 1553 2498 2386 13548 1003 3392 2620 23344 1696 2749 802
26fffaf 4048 690 1380 2760 1472 1605 1380 649 736 1012 736 281 559 2762 880 4436 174 4938 1339 87 1012
27f9577 1473 905 1810 11035 6664 820 905 1738 1666 3880 5211 134 268 12906 134 2549 134 1800
2d39c57 452 300 600 3861 472 1078 2120 75 1072 2144 45 376 842 612 3867
34bffbf 8376 726 1452 6328 3164 14812 20538 1582 1268 791 2367 4280 2672 9362 4384 5344 6304 12014 3460 1576 20568
37eb5bf 11718 3445 6890 21420 13780 15842 6819 6890 9320 4860 7072 15345 14144 4442 39324 2221 12732 422 211 5071
88010037fbfbf 671 671 1342 4960 2684 4481 9084 6628 2520 4684 4331 938 2896 2896 3728 5792 565 2888 2280 3300 5430 3975 9244 3780 1260 2520
200024efd7ff 11752 2766 4512 7494 4902 6528 1764 3888 2451 852 4083 3264 5298 4708 1530 10086 4824 7776 12351 2412 5271 1020 510 1530
2afffff 3726 409 818 1636 818 3987 1764 696 1060 1392 1148 812 756 70 3317 70 140 1598 1711 6564 364 1844 3344
28f3fbf 1575 242 484 968 9558 2816 404 46 1166 1364 4986 484 1333 5332 592 1786 2852 2126 10072
29ff7ff 2751 419 838 1676 145 456 268 515 618 1030 384 838 191 613 1528 764 2765 368 2796 103 796 14
2899eb7 691 233 466 3497 1848 94 282 98 280 233 1374 1657 3314 286 1091
3fdba57 1040 720 1440 8304 3136 1837 4276 180 572 2288 4576 1144 1144 396 792 1441 396 1144 7040
2dbffff 20800 1951 3902 14752 7338 7426 3669 37136 4362 1180 9610 1386 8704 3638 22323 7112 7276 7440 24189 1838 4568 1860 41972
29fbebf 119128 38680 77360 294839 154720 190312 24329 118646 82572 112354 77360 88548 153032 89933 193060 91318 170472 45659 131230 327048
88010037cff7f 118485 10786 21572 52695 10786 5393 70886 68920 27924 54876 43713 10006 22653 65553 61128 36933 28560 53112 31344 57558 42741 96460 41886 13962 27924
200026bfdf3f 14396 3620 5998 10133 6491 8741 8691 6002 5513 9000 3107 7198 4820 1863 13775 4241 13456 2310 379 9205 24445 1242 621 1863
3fa87b8 40 80 120 544 199 40 93 40 140 280 44 18 441 70 35 48
3fad3bf 2204 194 388 2833 3462 3384 23011 11240 1313 2810 2018 2049 6318 12191 1040 2080 20253 1040 520 3330
3abae20 21 96 30 39 4 4 8 8 5 44 22 11 80
3fad9ff 2008 120 240 1168 1136 1528 568 5251 3168 1916 568 1288 1288 2576 1561 546 1288 644 2676 644 5160
3f1adf0 374 130 187 270 760 3697 1868 176 187 363 83 912 1824 201 456 3084
3fb9f98 11 40 242 132 66 33 242 22 24 15 32 146 24 48 64 145 16 274
3fadbff 1700 14 28 1214 1660 1496 830 6595 3320 2600 1660 1660 1542 1302 3084 1869 812 3248 1624 5072 812 3412
88010037bffff 1007983 102296 204592 409184 256067 372686 119094 1204188 797594 372816 764442 556298 110897 138065 488248 555504 276130 838431 639216 311380 436352 777400 575108 1242303 559224 186408 372816
240027ffdfbf 46354 15758 23548 34870 27644 35820 21832 13822 10872 24136 20628 5436 23177 15387 12226 42096 19468 24484 6696 53442 22208 11104 5552 44880 7968 3984 274 11678
2efb7ff 19066 3264 6528 13056 17448 8724 69219 4362 2181 22066 32715 5639 5008 20810 10016 18680 28120 13695 12855 7030 46287 41767
2cc9ea8 6 14 54 15 14 16 3 6 10 30 11 22 43
2efdaa9 281 502 723 4167 2651 2142 251 564 283 64 411 1002 2442 611 501 721 4118
3dfbfdf 145596 33532 67064 134128 122660 106512 483248 213024 120812 186826 118410 60160 22249 134313 44498 188905 72890 101282 202564 541630 232181 36445 215015
2db37ff 339 183 366 732 1464 5404 2702 1351 8760 584 2745 2422 156 624 312 4892 2517 8448 9457 646
2000026dfdbff 62698 8746 15312 27354 13780 6890 3445 139744 3445 91173 14454 8886 21009 35123 3270 40928 77496 48571 10232 10232 73408 75658 2180 1090 3270
2abddbd 212 40 848 2956 424 2076 619 1605 2008 424 1176 924 672 1344 248 4215 85 2548
2fbda96 1952 3904 65016 26561 32508 28422 488 4756 13906 23056 8904 7192 478 16392 239 37208 46720
ff17ff 50 50 100 200 1443 6820 3410 24995 12197 1705 2836 2162 1762 719 5722 14968 895 2861 16649 12392
2cbdfb8 139 744 1112 3200 588 556 761 311 278 68 590 519 448 2008 2336 40 1680
24bd7b0 94 158 464 188 36 17 79 37 37 74 111 259 429 89
2ffb7ff 16630 5905 11810 23620 46079 49048 195354 52017 109939 24524 86253 18167 21315 32040 42630 43791 44952 35087 22476 11238 148670 129110 108037
3efbaf0 57 228 114 510 399 114 114 46 46 92 35 206 244 54 73 420 14 306
b1004a6bffdff 12634405 2505826 3614574 5133531 5173430 5100317 4764318 2860220 8499401 77257 6797406 4327750 488031 3628132 7409494 4047741 6069694 6513299 1042490 5031568 521245 13023961 13712780 1397078 698539 478061 956122 133916 2860220 267832 267832
36f1ffe 3 9 19 132 66 222 66 202 225 20 66 38 5 10 20 126 126 499 96 186
34d9ff9 16 29 184 92 402 46 226 65 48 46 42 90 45 180 130 521 6 224
37c1bf0 96 60 30 205 24 35 10 30 40 122 13 52 231 6 26
8040027fff7df 378222 125356 159026 134680 177674 229992 114996 57498 418908 141932 67340 11040 108246 225266 227532 113766 156760 82800 83008 257702 20700 494704 102726 121374 91686 45843 45843 91686
2e5bdf1 671 7038 1376 582 688 262 635 4282 629 1039 368 4190 1472 368 736 231 7759
2e5fbf0 11656 3312 3478 1656 2747 8308 2981 828 333 1184 1517 4644 3700 925 1850 6846 13967
3ee1f50 26 231 6 40 52 122 13 30 96 35 10 60 24 30 205
1440027ffff9f 28341 8848 11142 9176 13354 6144 17860 2950 8930 11142 8930 1074 7387 17586 17404 7146 23582 2883 11473 1320 24500 660 330 11472 6554 3277 3277 3442 3112
3ed9eb8 8 4 17 32 16 2 3 2 4 8 5 16 12 4 26 1 8
2eb9eb8 40 20 98 125 8 10 15 10 13 26 52 53 80 13 51 38
3fffdd9 40686 31608 31084 96647 30560 27689 15542 39836 7902 4114 30144 16456 2768 5744 59236 7275 19640 93357 1384 17242 8228 55966
2f9b7df 110 8 16 32 148 288 56 1277 698 87 16 42 112 116 328 656 61 122 1135 164
3fdbdf4 271 1052 542 1154 271 2248 848 1760 424 476 205 576 952 1012 687 338 323 323 353 3325
2cfbbf4 486 3719 972 2898 486 2856 2517 2178 486 1446 960 1550 723 2892 538 931 1446 6112
26fbff4 2 24 4 63 2 16 18 32 38 9 16 14 24 16 32 1 8 16 81
440027fffddf 27007 8883 11286 11772 15984 17041 3726 3884 7992 16038 7992 868 7242 16494 14272 9296 23072 186 38409 4648 270 270 270 16308 6480 3240 1080 8640
3effdef 12696 2272 4544 10338 7980 19483 3990 17248 13081 21982 9091 1916 5926 7664 3832 9626 9402 17525 3856 4701 9802 4701 43754
2effbef 107372 18922 37844 75688 44004 87661 22002 62764 99392 98176 11001 10516 56902 42064 21032 58876 69528 20277 17382 34764 90152 243333
3ccdf49 704 352 3969 200 836 876 2270 219 452 604 2152 581 1116 80 558 3883
a80380 4 1 2 2 1 4
21fb7ff 393 113 226 113 1014 175 45 113 232 72 160 94 306 122 510 269 1015 61 445 22
2effbf1 35956 35395 34834 122527 17417 152192 119872 96378 17417 58 47606 23803 11708 116 118570 51737 16205 32410 63698 266077
367fff9 10236 31512 8041 5846 101300 2923 27268 29674 46586 62686 13108 13412 118 31571 34806 26824 56436 14109 28218 7968 125718
540027f7d79f 2943784 1173520 1510302 1487492 1866366 401684 1997756 1808244 1432622 998878 902496 1704506 1533112 1108618 2171616 2573300 1090560 545280 2636514 272640 1082006 836738 418369 278005 421092 556010
277bfff 32 20 40 20 186 66 9 20 5 14 27 28 16 56 44 88 34 110 73 26 13 39
27ffebf 198362 15639 31278 111183 133464 68566 15639 37727 69776 75454 17444 14810 53459 114454 65979 29620 145158 14810 77421 64098 32049 162674
37dbef9 459 2907 640 50 25 1860 906 1244 1929 311 455 1820 715 520 1045 270 540 910 455 3601
8400027dffedf 116577 42192 50010 48459 63536 67693 16628 31454 93106 62908 30826 3937 31190 73632 67309 41256 112078 21183 134674 26512 21570 13570 76478 34374 17187 20107 31454
3edbdf1 36 104 208 1032 12 682 391 680 287 52 16 176 336 672 150 168 351 168 1343
3ed3ff1 5 10 20 368 10 298 244 26 164 10 5 20 250 162 38 76 228 38 338
3efbf41 197 950 200 196 312 514 78 37 160 148 74 382 124 124 248 114 124 912
9000407e7ff7f 13637021 5106138 5043024 4916796 3229483 2849842 8209074 7590610 5980497 6011024 2399482 133131 948321 7309162 7339294 7065894 8500751 7369426 2628658 4976503 5212238 4422110 9333765 5169252 278721 1815991 3631982
2ebfabc 590 1226 613 6930 6632 2418 3696 462 756 288 454 2042 4275 1744 2068 2094 1420 7426
3fffbff 88608 12895 25790 51580 25790 140491 13572 6786 86674 1354 96374 25790 25310 45989 55034 50620 55468 8613 18644 37288 23956 40356 41358 25310 147758
3dff7ff 51774 11176 22352 44704 5102 32539 17826 106400 30550 26600 37634 13727 10980 40598 10980 21960 47030 36867 13848 27696 88824 62754 10980 27867
2efffff 1552 341 682 1364 1176 5504 2352 1176 588 5517 3453 569 588 196 780 235 784 1944 1412 972 4686 243 9129 4481
2ee9fff 3234 646 1292 3830 5040 2520 8429 2520 7305 6250 1818 2608 3166 3834 562 1124 4223 4223 16892 10132 7668
25fff7e 98 196 392 23908 11954 78347 47424 5977 4112 7196 10564 1644 822 2564 8684 14804 47102 4487 9264 92113 8684
2dd97f1 228 796 398 1443 199 1156 436 330 262 456 228 674 371 283 2304 694 238
3fdb6f1 24 1976 794 278 3491 461 644 494 8 32 16 682 2074 219 488 3913 220 8 502
2040027fff7df 960952 269500 350000 322000 360500 451500 225750 112875 1165474 364000 293125 34612 288168 557672 516448 352724 580224 246952 317154 673707 61738 1016924 79752 149601 189000 94500 94500 189000
2cbb7b0 32 48 100 64 12 16 8 9 9 18 27 54 135 2 26
247bfb1 36 142 460 230 284 115 22 210 4 4 152 120 88 176 629 334
8000025ffd6ff 111181 19229 32218 55076 43952 21976 10988 204137 43206 40086 12989 34660 63532 9360 55280 104320 75009 13820 125785 10413 91939 10920 6240 3120 9360
3bbfff8 706 7580 17929 3790 7002 14454 11807 1895 11511 1895 1113 1873 2986 5266 7546 2446 2259 3773 31929 2633 16745
3ffbfff 462 462 924 1848 1510 5713 1172 586 3663 2344 1598 2098 1217 642 642 1284 2460 3367 1272 84 1721 6884 1762 642 2837
2dffbfe 7004 14008 29086 97666 516811 166246 223826 58996 48833 279368 34921 10372 14488 98408 129202 188006 85763 16174 152922 290249 18604 472577
3cffbfd 47201 10043 47460 63873 271663 80286 134051 160572 49481 139066 34761 37058 60888 40702 74116 107530 42359 53765 344104 47660 37058 193217
3ee9ff9 52460 16466 24158 58616 132074 29308 139683 117514 95345 29308 48316 68926 41706 83412 97898 26963 41706 20853 204404 157380
2fdb5ff 3406 769 1538 3076 2113 6812 3406 1150 11511 2746 1085 293 2344 1172 44 3472 5772 11 11533 8327 4644
2df97ff 474 226 452 904 1078 2804 474 10075 4530 237 1334 765 248 386 524 2380 5234 131 9951 3974 525
3efe759 2368 1184 3552 15062 6423 4017 7531 906 2960 1498 1812 2126 4288 2028 2135 2144 1072 12620 6548
2dfbeaf 174 24 48 96 33 208 132 170 76 24 34 184 68 104 47 76 52 52 104 264
2ffbebf 6675 1032 2064 4128 834 4220 12752 8440 2064 198 1032 1193 6836 2386 3682 1708 5342 1482 5074 854 7138 7744
2efbeaf 3993 654 1308 2616 1550 4412 3968 2860 534 654 677 4016 1354 3178 1324 1538 1768 662 2874 5158
1fff7df 312083 48960 97920 195840 79597 49256 24628 325230 98512 61274 48960 903 106310 155910 3612 270371 41712 79812 159624 61166 202952 258082 1806
3ffbfdf 2070 424 848 1696 465 678 3680 1592 920 2264 857 424 422 2068 844 1777 715 586 1172 293 3483 1205 422 2931
1593df1 1 2 480 240 120 780 178 120 120 1 4 374 286 914 462
3fbffcf 21698 3726 7452 14904 3322 8110 3726 5446 2723 6880 10892 2262 5350 14884 4524 23960 22750 2262 1746 1538 873 1746 6984
2abfacf 2376 405 810 1620 405 864 918 1026 432 160 799 1332 320 2696 843 1140 54 1512
3ffff5f 47492 7993 15986 31972 16452 6092 7993 10826 22664 21652 11332 5262 15331 29430 10524 47492 5262 43326 5262 2849 4958 4654 2226 23878
3ebaea1 15 50 808 712 424 258 59 44 148 118 504 82 126 252 126 808
28fffef 4658 821 1642 3284 984 1260 492 736 2178 1978 926 821 438 881 3394 876 5080 454 32 2718 5907
2a7fdef 307 54 108 216 63 76 142 57 119 62 54 29 58 224 58 336 29 107 27 390
2ac1eff 7 7 14 28 152 76 38 238 38 38 56 29 81 119 238 226 57
3cdae80 16 10 7 4 1 2 3 2 8 2 4 2 13
a20320 4 1 2 2 1 4
2affeef 19466 3554 7108 14216 4530 12599 10824 14540 2265 4436 3554 1866 3206 14572 3732 14032 9166 667 9980 13933 25938
3ddbfcf 3836 612 1224 2448 6521 1736 2126 5016 1063 1480 612 400 3624 800 4616 1589 2308 1154 6843 400 4940
3ef2e81 1 54 34 24 22 1 4 2 2 32 8 8 16 8 54
3fc9dff 294 116 232 464 162 1276 638 319 2001 389 319 634 178 356 1172 421 89 2001 178 1923 526
3efae91 11 72 1680 1154 762 370 141 130 304 50 282 856 84 214 428 214 1346
3e9bfcf 2189 130 260 520 130 2014 3768 944 16369 8841 793 275 2546 762 1412 4230 8460 855 2115 15303
3fffdcf 37688 6565 13130 26260 6261 14832 16838 7416 20546 7416 1248 7977 21898 4992 24520 2496 35017 13168 2082 1041 1459 1041 40013
3ebae81 18 92 90 49 29 6 24 12 12 56 20 14 28 14 92
3fff7cf 154062 26628 53256 106512 26628 58962 64668 76080 45648 32334 10093 38184 99343 20186 136610 10093 143233 27545 22984 11492 69777 5746 49492
37adfcf 2118 319 638 1276 319 434 230 144 204 288 142 771 1028 2108 1595 10 80 40 20 460
3df7eef 2880 360 720 1440 538 356 26113 3828 7192 10556 89 432 2088 1728 3744 326 11520 1997 2880 5760 2880 20717
2efbfff 660 660 1320 2640 1132 3268 1964 3316 1658 8663 3148 3484 2149 224 224 448 672 2288 7504 5318 1687 6748 8949
3efff50 14480 17388 1217 1594 4347 10504 3620 754 1508 2262 4524 3566 3220 6440 3067 1610 7551 2262 16386
2ef3fff 7684 1676 3352 6704 51556 13408 11664 13476 6738 37127 19168 7784 10073 6008 24032 8804 12016 38568 20574 9815 39260 31333
3fadfef 32 14 28 56 80 14 132 66 399 69 195 73 16 2 32 150 46 236 51 181 23 421
2c7f7f8 3504 1752 876 3390 876 3008 610 1471 1190 283 500 783 1066 2132 1448 6932 2816 717
3efbc57 2115 2180 4360 23635 5888 1472 12730 1090 1315 5260 12700 1315 1960 3920 128 980 2452 2630 20810
3fffec9 301 602 1974 3112 7668 4524 778 903 199 602 500 398 296 704 1924 366 3482 288 280 8920 1903
2efdbfd 971 1549 28716 32612 16306 42271 8153 36508 5459 20381 7179 12724 10204 7684 15368 24513 5763 3842 74471 6223 39313
3f8feff 21425 3350 6700 3800 1800 900 450 600 450 1882 11518 3575 2481 12534 3060 50 100 400 5314 8394 1530 22587
2f2d6ff 2276 167 736 1472 668 1336 736 1200 7016 2400 668 1138 569 2276 992 3320 1504 6016 2860
3fffe98 456 4416 5072 3297 228 991 1733 468 228 696 936 1176 1702 2468 902 1246 737 4034 67 1533
2c9b7b9 42 496 248 388 2320 1156 62 207 124 55 304 608 1216 2322 110 428
2dbf7b8 1000 500 3311 250 2000 250 479 458 130 190 416 642 2169 321 186 3892 260 42
35dfee8 44 19 332 1344 506 620 336 486 98 22 120 196 259 272 544 98 1560 518
2cbf7b8 1376 688 2533 3638 774 172 688 688 555 181 736 1291 2582 368 3613 1183 48
3dcfbff 169771 27928 55856 41728 28672 7904 51296 15616 7536 7168 111712 24981 30919 110400 55200 28576 1952 7808 56432 41400 27600 189881
2ad26bf 67 25 50 100 284 543 1974 1108 142 42 168 302 1129 541 2095 16
3ebafb0 312 448 815 624 224 209 27 7 64 304 232 516 116 880 152 76 312
378fdfd 64 46 240 120 120 434 217 1427 868 189 92 88 44 22 345 690 175 700 1537 216
2ffbaff 18889 4622 9244 15776 7888 61017 22308 7093 6298 18488 10199 2787 11480 22960 25606 4563 6772 32115 3386 31992 11148 29013
3dafbff 13787 2166 4332 2458 1229 4062 584 1970 1168 1107 8664 2312 2697 9710 4336 2833 462 924 3321 3498 2168 13890
3afaff1 1283 790 18408 59356 9204 24178 36026 17140 32314 4023 2740 18020 14664 11308 22616 3666 82882 5480 33300
37c5dfe 8 37 116 579 1044 1042 521 2574 2084 550 526 13 1067 602 1204 247 2744 3178 26
37fbfd0 1382 564 1404 282 1012 1311 843 767 174 174 348 522 512 676 859 493 256 1708 1843
3fefeff 5317 396 2736 5076 27143 7860 3930 25284 15720 4503 17598 2736 1373 10984 5492 6895 9236 18472 6354 8090 4618 23695 2746 20344
2cfbbbe 2296 4592 2660 74847 21408 1330 28935 1330 32383 2478 3648 12616 30188 4659 4044 2022 55717 7296 52069
35c1ec0 8 36 14 16 9 9 4 8 16 2 41 21
2fffafe 699 1398 10350 67158 27832 36348 8654 6958 31548 3054 1186 11305 13190 16242 4718 14128 7064 24234 3532 46838 2372 49190
3cfffff 232371 47769 112202 60587 302740 8972 17944 35784 35888 11189 86705 137699 54178 123684 184602 107020 33151 66302 35680 17840 82861 193858 53510 245520
3e80ec0 2 4 15 8 1 4 8 1 2 13 2
37c1de0 14 52 26 175 104 13 20 14 39 99 11 44 161 36
3efbf50 10232 5124 2459 7202 1713 1996 2558 824 824 1648 2472 3292 4936 607 1214 9265 824 5378
35fbdf0 3648 425 2872 1436 8228 5319 718 2542 576 576 1152 558 1513 1874 4918 2140 9613 2268
37e9ddf 2088 400 800 1600 1112 5696 2848 19536 11392 1424 1824 1688 224 1864 4317 10607 1764 5192 18800 4264
27fb9f7 3393 762 1524 10483 3648 1824 912 6003 456 837 300 3531 5128 300 600 566 3066 1459 5236 9656
3eefe57 21098 3788 7576 25786 11096 14280 2774 21925 1894 2050 17933 8200 3642 6368 12736 1592 3184 20238 4100 30174
3fffefd 17124 344 14182 18346 22480 22746 27146 89410 67318 22746 11240 4296 23871 10699 8592 6485 32977 26500 12976 33539 6625 13250 80568 52704
27bbbff 6576 1683 3366 9126 6732 6888 5136 2568 16293 3384 1284 2967 1020 5913 510 2040 1364 7944 4417 17668 25127
3defeff 129118 696 34424 21572 25008 74999 15592 1630 8287 3898 107968 11819 13134 95108 52536 9964 16531 13588 6794 3397 17212 26268 180479
3feddff 12 3 6 12 12 21 120 60 414 219 30 36 6 3 12 3 82 246 26 60 41 316 150
3fc5df1 140 1132 632 316 2244 227 158 316 316 140 396 1368 164 363 198 96 2476 280
3da1dd0 42 53 72 92 308 172 23 42 45 96 192 24 48 315
35fcf74 29 332 102 1144 664 51 104 164 54 25 96 192 662 60 144 1239 2 116
3d99df0 272 144 27 288 216 1855 986 90 144 248 59 496 992 79 158 1702
3dbbdc1 18 191 160 152 627 430 42 6 24 12 12 51 204 424 51 102 734
3dbbde9 90 19 336 150 672 384 3746 2068 240 142 232 71 284 50 872 1984 218 436 3416
3fafaff 93787 8828 17656 8828 8828 13448 2324 1162 6452 58090 6621 6975 50084 27900 5716 8308 2666 5332 4948 3828 13950 96317
3db3fe1 8 48 31 96 58 6 571 304 28 8 32 16 37 148 296 37 74 502
3fffef1 456 2608 2248 1124 7261 4496 562 1169 1214 456 456 456 912 71 1297 4496 577 519 644 7959 456 2839
2e7fdd7 2538 442 884 1636 856 964 630 221 1972 221 422 2106 616 536 136 320 2130 308 97 3693
32fddb8 540 270 1767 1080 20 242 373 234 153 242 331 1053 113 210 1971 22 431
3dbbd94 20 30 40 64 186 80 21 24 4 42 12 24 48 92 6 24 165
3dc9dbe 7 14 94 47 135 188 112 1013 570 66 59 88 214 236 530 59 118 942
2fdfbdf 12562 3120 6240 10100 12292 45395 26574 4633 2380 2340 1560 7022 8556 6136 12748 19360 3187 6374 47681 3068 3716 9348
37dffdd 6636 4222 8124 6013 45544 24415 3286 320 898 640 1280 6354 6448 1944 12112 22280 3028 6056 38972 972 486 2726
3effedd 3319 1128 6688 1193 12248 8904 67769 36430 3898 2256 3157 2894 1604 314 3259 164 17180 34046 4295 8590 61166 7164
2bedeff 2648 752 1504 3008 3368 104148 44858 356555 204928 22429 37608 28854 1264 632 33400 66800 209590 20875 50100 398305 29694
25f7f75 70 1502 8942 3450 30157 17884 1725 2384 410 3912 1048 524 2794 5588 18065 1991 4191 34139 2096
3d3bdd4 51 128 44 102 52 614 326 38 56 5 100 72 144 332 36 72 538
3dfbded 32 36 43 38 50 134 152 644 331 47 80 12 19 38 62 112 162 312 36 81 593
3d9bdf1 118 598 60 237 1196 897 6604 3523 382 299 181 834 655 1664 3328 416 832 5406
3dfbf7f 27308 3460 6920 13840 46540 23270 146065 79240 11635 28460 30190 6920 9312 14536 37248 23460 88814 10521 4836 149263 17844 8922 59092
3dfffdf 46 26 52 104 52 46 162 100 20 868 514 56 1 26 99 106 1 46 53 256 406 64 128 860
22f9fbf 259 73 146 2180 1090 6919 4214 545 1256 40 1123 73 1150 1237 4139 453 662 7825 2452
3efffbf 59994 1051 2102 81132 40566 274001 160162 20283 30244 92582 60488 38793 11222 31505 16216 53674 147914 31847 111172 315251 22444 28672 11222 80259
2f5b7ff 7 7 14 28 278 549 515 43 2703 1470 209 14 111 111 222 676 1352 169 338 2566 292
3781ddf 102 102 204 408 136 1326 663 4570 2516 326 714 1018 2613 276 1104 5122 934
3dfbdf1 20 2118 624 120 1128 816 6295 3390 485 400 380 840 478 176 1408 1644 3112 411 822 5325
3dfba97 4957 4160 8320 52495 25400 4760 25890 1040 3349 13396 26792 3987 4300 12900 8200 1248 4204 6698 41948
3d99cb7 173 143 286 2168 1212 324 1520 1100 394 670 1212 2168 256 876 64 128 1946
3dbbdbf 99 24 48 96 27 90 210 282 1315 752 93 25 100 50 125 236 340 680 85 170 1225
3dbbdb9 4 882 238 1280 1678 832 9955 5412 631 484 726 242 968 74 2420 5252 605 1210 8931
1000403fef9fd 5206 839 787 501 86 206 163 535 2807 322 340 2667 1360 53 452 224 285 191 430 122 680 4648 163 163
3d37faf 472 59 118 236 696 1274 950 142 7697 4072 447 150 263 600 772 2020 4040 505 1010 6803
37bbdff 2496 388 776 3516 1968 1824 2280 1140 9615 2736 285 2796 564 2256 2028 1128 2484 4968 1023 4092 7785 3492
3dcffdf 10267 496 1624 844 1064 2202 398 796 1300 398 5434 601 703 5624 2812 1480 1554 740 370 1670 1406 9065
3efbedf 336 336 4472 2236 29142 7740 7740 38569 21370 1935 8944 7420 3620 7240 8590 7456 11780 16104 2945 5890 36935 14840
3fd3dff 2027 654 1308 2616 7978 1666 29660 14830 103247 57654 7415 15302 1373 5492 3960 21676 60694 6047 19164 1064 115341 9546
3bf7eff 4192 1062 2252 5308 4816 8692 4346 27287 12568 2173 4018 4504 2172 1086 3228 6456 4480 16534 1927 1252 27913 7738 8432
3d7bde8 946 3464 2354 3762 2104 22469 11912 1355 1320 1320 660 2640 1230 5460 11882 1365 2730 19759
3eeffdd 298859 53756 43728 28564 42290 6744 3372 30708 13488 158466 18073 20463 142788 81852 20916 44232 47538 16084 11252 776 40926 271221
3df7def 17840 2230 4460 8920 31910 22992 41524 30028 241885 127570 13255 7240 8370 28960 32320 2654 14308 66052 117796 16513 33026 215375
3fdbeef 5820 7824 15648 48416 66028 33014 250705 132056 16507 49984 28120 1404 18088 36176 55340 143802 18549 55232 18964 250967 2808 52792
3d7bdb6 123 710 2676 1666 1580 1580 9195 5150 395 831 490 2061 831 1662 2460 4920 235 470 9115
3bf2eef 282 268 536 1072 5068 2534 17933 10136 1267 2144 14 56 1656 3640 10642 1117 2812 20111 28 1164
3dbbde1 1 185 110 155 100 938 487 36 60 59 122 63 10 244 478 61 122 793
3df9dd1 572 82 608 1476 1172 8111 4278 445 1016 444 190 208 8 2044 4080 511 1022 7221
3d7bdbf 81 4 8 318 194 307 520 400 2502 1428 160 57 312 290 114 523 536 1312 134 268 2376
3fcfdef 14866 3262 6524 6374 11936 5968 2984 28581 3683 15810 4818 1306 10448 5224 2424 7460 14920 3217 10444 26623 2612 20128
3d7bdff 2542 172 344 688 2156 1398 11824 26100 20188 141605 75882 8003 3150 780 11040 5520 9382 35540 71080 8885 17770 127755
3fffdff 2734 491 982 1964 3269 1897 9148 4574 31036 16399 2287 1194 218 1694 331 872 1413 4517 5864 18566 2032 3600 11 33687 3170
3ddbdf8 84 1676 440 880 884 444 5153 2962 331 316 316 912 724 632 1508 2384 377 754 4931
3bfbefd 8010 4550 12208 4132 39732 19866 136787 75332 9933 9100 6058 222 3238 6476 12704 24520 82798 9603 25708 149517 888 10034
3d7bdf1 173 623 83 253 644 368 3647 1980 230 224 480 128 32 448 832 1963 208 416 3270
3d7ffef 68407 6088 12176 37614 6821 59516 106856 72552 9092 612213 327162 35290 6871 54968 27484 13742 63532 45141 158292 316584 39573 79146 548454
3d7fdfd 2838 1112 2539 2224 1610 8204 15296 9376 87078 46996 5304 2580 2838 1468 2363 5160 7822 20968 45572 5242 10484 78080
3edfbfd 8809 1510 1250 826 184 284 142 71 808 4756 519 585 4374 2340 306 820 470 519 218 402 1170 7955
3fffdff 4318 671 1342 2684 1050 1429 6502 10320 7562 59915 32430 3516 514 763 3398 1028 5346 6033 1718 16092 986 29480 4023 8046 54312
2efffff 3764 621 1242 2484 1204 8345 602 301 1309 2458 1613 1760 301 184 1284 1675 736 4132 893 50 1058 2066 7341 6585
2c1aa51 2 80 14 27 40 8 6 42 11 18 78
2dfbbff 50629 6502 13004 26008 377552 18400 9200 140799 10792 113341 210980 13004 65711 21584 219676 446 14172 62508 54919 70097 77948 403150
3edabd1 3 1584 832 460 325 595 792 395 392 796 44 468 741 195 384 20 1156
3d7dfd0 2128 1620 583 1510 1166 865 15 250 290 290 580 360 1188 1437 510 1541 255 1686
3dc97d9 1761 1761 1761 27486 7368 13150 17506 8417 3684 3522 14864 4755 14540 5988 21979 2994 14252
2dfbbf0 16179 3296 15743 6592 15223 13184 10625 2731 3122 6418 9587 3122 6244 453 12930 4299 6559 30839
2cc4f75 244 366 3172 1334 6497 4370 1974 1033 1464 610 3036 2631 9516 3441 1220
3dc1ab0 112 52 211 46 13 26 28 112 19 14 24 205 58
2d7bbff 14429 2663 5326 23524 10794 8396 33176 16792 29604 33584 23198 8396 8240 20148 14672 16480 21104 25624 12812 29604 61198
3defedf 283190 30167 60334 119394 179318 75446 43243 26152 58324 52304 29162 21366 172597 160442 42732 302462 21366 148287 9622 19244 3306 55610
2ff27c1 11 770 238 364 476 182 11 44 22 344 16 172 40 86 982 324
3fc5bff 33518 2396 4792 9584 1712 14193 7234 11934 66913 23868 41232 5967 31122 18641 23322 38922 2617 13440 13332 6720 75227
3edfee1 100 1176 546 904 2687 281 420 294 100 100 100 200 300 742 1384 123 2445 100 814
3ff7bbf 21388 230 460 920 102366 12844 25458 241651 67266 133612 12729 10664 10494 42656 37462 10324 240 139574 12419 47850 45784 5052 256405
2ffbb9f 7042 1126 2252 4504 1966 2806 20541 7738 10972 1403 326 6242 652 7368 326 4830 10340 1439 3830 6082 18915
2998af7 299 212 424 2917 1592 53 40 544 664 831 1662 2900 424 80 848
3dfba9f 1465 2124 4248 1326 23214 10020 4744 13118 1557 1321 5284 13346 1662 2144 5816 6348 1072 616 2642 21565
3dbfdcd 37 148 342 9024 3169 3386 17310 738 2256 217 60 92 434 776 1676 4579 8724 838 15834 3180
28fbabf 1515 94 188 15870 5150 8813 1662 4986 4822 831 2065 8260 1360 4130 655 15160 3324 8977
88012036eefbd 40372 6913 10678 18660 1808 776 928 1932 4792 1894 1476 20432 11551 2952 35980 3408 1704 3712 2822 4716 76 2822 966 1932
200026f7dbbf 9068 2705 4376 6124 4056 6044 4208 48924 16296 28536 2104 4534 2863 2628 8192 2068 22516 4068 10252 20328 54992 1752 876 2628
2f9bbf7 744 241 482 3130 241 744 964 5784 1928 3374 482 1269 766 1882 1269 3544 50 1226 1098 7010
2d3bbfd 44 168 84 1767 42 422 336 2184 672 1260 168 644 432 812 439 1376 541 583 2320
2dfbfff 4828 384 768 1536 1222 611 5702 2444 12814 4888 3041 4588 1222 580 3864 2320 3010 2249 2632 7728 2642 5683 13340
3ffd9d0 9921 5758 6232 2879 1718 2768 466 466 932 2549 4256 4074 612 6691 306 3506 466 4952
3fbfdbd 1624 42 7200 3600 13812 22203 3099 1821 4964 2883 1336 4064 3734 3404 6808 10944 851 17303 1867 3646 805 6486
2af7dbf 8 2 4 4 50 15 28 2 1 4 1 4 2 28 2 9 10 54 1 9
35dd5e0 188 1719 844 1452 3450 516 213 213 426 614 639 1278 1328 2230 1228
2fb8bb9 24 560 280 988 1579 285 292 280 492 236 472 768 59 1009 176 328 748
3fbffb9 692 10094 3400 2024 18619 1569 2216 8680 6132 2170 1096 1096 2908 1918 3836 10424 959 16981 2192 1476 1096 11614
800026bfdeff 21628 1778 3052 5348 10192 7778 102483 32130 57904 3889 10576 1274 378 19976 756 504 56750 2827 18554 23264 112477 22546 504 252 756
2fdffdf 578 101 202 404 202 578 230 1326 460 313 203 115 70 88 319 280 306 70 718 134 244 1461 1022
3ffaf70 1170 486 991 1808 532 489 585 216 216 792 198 630 271 593 99 1180 396 198 1272
3ffbfff 5560 1856 3712 5084 2542 12912 6456 7424 38088 14848 3611 19145 3712 7728 4024 1798 3596 4976 15880 22864 198 7602 10977 3801 41506
377b77d 808 5290 1116 32240 10194 10665 59409 3955 5097 10580 7040 942 1884 3768 16091 31240 1884 58712 2097 15696
37c7dff 4 1 2 8 4 19 14 129 38 72 7 4 2 1 15 74 5 26 28 143 8
22f7dbf 163 24 48 96 896 260 496 48 16 2 12 123 16 512 40 180 192 984 14
3fffbf7 21230 1558 3116 7220 2071 2584 6232 62480 17957 34356 3116 9968 11170 1466 1890 2314 945 5600 35050 4278 11427 10956 2500 64356
3ef9ee0 512 179 200 974 50 48 127 12 12 48 84 259 494 42 916 24 199
35c1df0 94 499 188 1886 739 979 94 156 125 1049 286 1113 1812 250
35fb5d0 834 1286 528 694 2572 681 106 106 212 318 304 396 792 1252 2200 909
3fefdf7 22556 3682 7364 67546 9882 38607 44660 21774 4941 36922 1841 3699 29971 14796 6779 28725 31056 6160 52253 3080 26394 7398 49464
3dfb7f0 1000 338 416 208 520 104 617 52 120 458 660 120 240 56 368 131 14 8 1080
35c15c0 32 16 28 69 8 6 12 24 29 52 30
2dfb5ff 282554 22932 45864 307988 94827 170498 281814 126839 273694 393130 67302 142568 405289 145070 285136 147572 10008 184999 76288 5004 665508
3fef7ff 308862 46234 92468 139520 214550 88633 31605 33952 16976 8488 36299 54722 38333 177243 153332 76666 287381 39689 2712 5424 20692 1695 4068 265074
3d80fc0 131 52 62 26 218 44 37 74 102 16 188 116
2dbbbfe 357 714 27707 9368 39068 18736 9408 33088 18816 28264 4704 7622 15205 11039 15244 14456 35290 15283 19967 56124
37efddf 230419 13760 45898 42874 128874 27329 41150 36402 14254 20590 13851 14833 119728 63720 29666 208826 15797 7712 112966 3856 1928 36369
3effaff 1181 125 318 946 1336 1984 582 3862 4930 992 636 996 498 370 982 1964 820 1640 2298 410 2222 1584 3108
2dfffff 43003 7332 14664 29328 15653 135786 31306 47948 303004 95896 13635 162504 17968 9763 21588 4320 39052 62529 8962 48642 178012 77044 114703 353412
2f7bbf7 2838 2838 10091 56808 14294 5888 9518 45315 19036 27981 4759 17132 12717 25434 8566 34264 25170 3294 7333 6347 59109
2f7bbff 83913 5068 10136 70678 57118 17139 13184 32362 115527 64724 72330 15949 15769 63076 65850 31538 115931 60302 8429 14434 15362 167437
35fff5f 63 6 12 52 46 29 212 44 92 100 23 15 34 60 32 30 88 29 112 56 28 195
2000026f7dbdf 5880 3708 4520 4696 6496 7836 9704 72028 25513 40186 4852 2172 2896 4344 2896 6692 33649 5798 16772 32476 77724 2896 1448 4344
2ffbfff 16824 8352 16704 33408 16704 116700 66816 27834 181913 55668 28862 49066 13917 13980 5508 44904 48102 6990 27960 100230 17651 36198 176396 154849
100026dbdbef 52497 5186 9484 17636 4298 17202 23144 180594 61382 104684 11572 9257 38942 1332 1554 16516 99861 42495 65862 211860 888 444 1332
3ef8ee8 82 4402 1721 2458 8269 535 1051 564 482 400 554 2251 4020 277 8355 241 1374
36fbdff 495 495 2799 1559 14239 319 2624 16243 5248 8937 1312 5598 2759 950 3675 4591 3464 10860 2759 7036 18256 5518
3dff7f1 14290 11314 14679 33352 14290 16566 1478 52025 8338 3694 7199 3397 15305 7388 11379 7048 14096 22162 2955 29990 41719
3ceffdd 2820 649 649 1632 444 573 800 356 2703 1027 497 167 1336 668 334 1390 1115 1896 363 1452 3429
3dfbdde 376 752 1504 5286 40032 13879 14866 75138 4926 10196 820 1196 3500 1974 448 6700 19961 37948 3350 72098 18960
2f51bf0 62 20 40 18 107 36 52 9 31 11 62 20 7 109 104
2dbffef 6225 981 1962 3924 1623 2265 2568 14139 5136 925 7724 894 133 3312 1799 532 6491 1247 8050 3521 6006 17275
2dfbff7 37491 13500 27000 108251 54000 17391 21282 53438 47027 17614 22440 10641 17913 41904 36097 3250 35826 51031 66367 29748 66236 81703
3efbafd 359 152 60 234 1231 468 792 2508 304 15 23 184 368 150 208 827 1286 104 2318 92 563
3df4dd9 94 47 292 1254 537 1066 3092 262 94 101 202 310 180 889 1576 90 2762 440
3defbff 18441 4236 8472 17924 16944 15447 8734 8996 27842 17992 20537 4498 5875 9071 11009 11750 12267 15986 28410 12784 18938 3139 40834
88010037effbd 1469535 269970 529640 601726 140333 159052 29204 50992 112600 120914 7056 57267 759056 435990 114534 1333485 127360 112924 128932 121256 79558 220660 56790 18930 37860
3fffbff 14974 2456 4912 9824 4674 6892 8872 7920 60772 21847 36802 3960 14 7508 4996 56 15002 2484 4940 40220 1784 14117 16058 3010 73716
2f7f6be 2 4 18 9 53 43 42 11 9 8 3 13 16 19 9 9 22 8 43 41
3fed6f9 242 628 2271 1400 700 4491 3888 1014 700 556 314 387 1112 3118 423 290 556 4834 278 3466
3fdf6ff 15 2 4 2 1 17 1 25 8 3 2 3 2 8 14 2 8 2 8 4 19 2 8
2ebb6bd 424 704 4582 2291 11528 9212 1408 2395 352 4196 3068 6136 5387 1534 8354 886 2689 646
3edf77f 9684 1846 3692 3600 1800 67 3508 2074 5310 3646 1846 2854 7100 3592 84 1817 42 3912 1796 10616 898 4362
2ad87bf 3 23 46 92 264 505 1796 32 978 132 20 40 309 982 432 1924 164
800026ffd6ff 43596 8759 13842 22170 16736 8368 4184 84717 17361 20372 8368 14721 23792 5514 27604 42342 31290 6901 45790 4375 36954 9190 3676 1838 5514
2effcf8 144 1956 48 958 24 569 1026 501 126 180 306 468 372 258 234 234 234 675 2139
34bfe51 6 39 7 8 12 17 3 8 4 6 20 1 5 10 5 33
8440027fffedf 287450 102400 127764 132840 181680 135424 127532 90840 94152 158204 43764 8176 77090 176820 155392 100352 194504 16178 265657 8089 76696 97252 73820 232024 77036 38518 7134 14268 94152
3ebd7bd 1974 652 2144 1072 8014 9841 1242 1072 1398 1072 3736 1110 2684 4258 4511 7680 1342 1818 671 671
3fff6df 46049 5217 10434 30316 22306 74641 14296 14583 23949 15158 9759 23740 36299 19518 2737 44687 4911 126 74704 9759 21525 4592 4592
3fff6bf 51 6 12 24 12 40 16 32 18 12 10 23 32 20 8 16 4 8 26 10 36 5 25
3fff7bf 2665 250 500 1000 219 133 1408 954 500 500 500 298 1021 1692 596 937 509 422 344 688 298 1526 149 149
2eff5bf 843 148 296 592 107 234 296 296 238 180 64 207 552 128 844 63 891 295 64 6 116
3fff78f 1692 216 432 864 324 216 486 432 432 94 762 808 188 1134 202 216 101 641 94 706 47 101
3ebeef9 348 247 146 1253 73 1451 515 851 251 47 272 370 94 936 442 468 468 468 234 1336
3fcd6ff 1012 280 560 1950 12 2876 1438 11315 7144 2413 1438 160 1402 2672 6196 1009 1308 1336 9313 668 6374
3cdef55 336 6 3218 2271 748 1218 341 1332 218 996 872 748 1496 623 374 1933 436 1774
35bbeb1 5 408 144 2280 684 1212 72 72 117 112 244 376 1280 216 188 2068 276
35fbbff 116 116 232 464 6764 3382 21925 4616 8448 3382 3382 1749 1116 1116 2232 3348 13502 1693 4540 21942 1718 3369
34dfff1 183 922 172 318 86 462 43 137 764 101 186 182 185 374 376 378 94 188 1225
32efdff 4735 396 932 976 488 2530 532 488 488 488 2950 677 323 2584 1292 976 1066 2972 1952 646 3869
3b7bd7e 11 22 11 1307 432 486 2179 763 1164 127 354 731 531 354 708 685 354 354 354 2077
3bffd69 1928 1389 1621 1659 12100 5052 6431 762 195 1754 1758 390 801 3524 1465 5193 1762 1762 1762 10576
3b7bd7f 2970 886 1772 7233 3620 6518 4992 36821 18043 20373 2153 4868 7028 8245 9736 11622 13508 5173 4535 5811 34855
3fbbfff 8672 819 1638 78947 15158 11588 5502 6170 3085 21112 6838 45309 4682 11423 31158 11423 22846 14534 3389 14754 6662 5336 11423 76572
3bfbd71 57 90 180 198 1196 396 634 72 55 112 110 20 332 126 518 166 166 166 1052
3ffd3f1 588 19121 3576 11166 12020 1421 3498 4754 3622 3034 6068 917 8560 4050 4280 14145 2140 5932 1070 2326
3fcd6df 4952 652 1304 2608 264 28159 8900 16496 2225 4450 1848 2452 15124 1079 3056 2944 1528 28405 764 12810
3f7b6ff 2159 880 1760 880 12945 3520 19360 7040 12320 3520 3520 4595 3316 5812 2937 11748 4092 4048 1848 19256 924 9328
3dbfeb9 588 1140 463 676 3274 640 247 668 285 89 285 356 427 854 1530 427 427 2277 178 1131
3dfbdf0 14041 3750 13926 1875 20520 14381 7562 1875 1584 1584 3168 4752 13624 7845 5021 4079 3406 18485 14382
2f7faff 12226 1361 2722 5637 9289 6352 30154 12704 22686 5929 5506 1166 8187 7689 1403 2332 18014 5788 5702 2894 33696 27695
37fbcf9 159 5371 846 1710 2859 347 2676 1764 669 911 1916 787 1822 1120 911 4069 1216 608 304 2737
800026b7d7ff 162032 15532 30178 59027 47345 78715 521346 194218 7359 320278 87912 97109 35576 111810 1329 70709 270119 135724 259915 648424 87445 886 443 1329
fff7ff 5430 631 1262 2524 1262 7186 1960 3088 917 1362 2034 1544 742 4799 742 1484 2226 2214 8492 364 6113 182 1842
3cdfc5d 68 28 56 160 497 98 272 47 68 68 40 136 232 73 78 20 68 443
2aff6bf 4101 686 1372 2744 32078 8071 15456 4978 7212 6353 5339 46 1970 17416 1240 8095 12196 31622 3752 1375
aff7ef 108 17 34 68 28 15 24 32 12 20 12 4 21 66 16 108 8 119 20 8
2982b7 30 11 22 154 82 11 11 57 75 150 39
34dbc57 128 92 184 1108 520 308 563 23 77 308 616 231 308 308 154 924
35bfbff 70999 8009 16018 41272 20636 4763 10318 96920 5159 44805 13416 11545 10805 45548 37483 21610 5737 63982 16883 12156 18575 111081
2bfbabf 13709 2852 5704 21608 11408 16363 8266 10828 10248 4133 6986 17843 5803 13972 4620 27573 2310 11127 252 14633
88010036fbfe8 52768 150983 47574 82507 80167 29962 50351 58828 10158 35044 35044 51103 70088 21603 67162 47210 68548 49255 118241 44943 14981 29962
200024afd7bf 922 275 424 659 459 580 484 193 242 411 242 461 312 189 859 338 1076 1403 253 126 63 189
2fbb9f7 1673 1903 3806 25794 1903 1673 13608 3226 3604 3402 1922 7688 12378 1922 1922 3844 17068 1922 2998 8928
2f3a6d7 161 73 146 968 29 520 47 73 5 321 496 5 10 977 5 146 52
2bf66ff 4912 1135 2270 4540 4168 2084 12432 9528 4354 2084 718 3059 2872 6348 3404 596 1192 11956 17158 204
3fff7df 144 42 84 168 644 182 336 89 359 168 168 68 102 68 136 204 68 418 68 550 34 443 17 208
2e39d17 2 8 16 82 7 4 46 4 16 46 4 7 8 6 82
34bbcb7 149 144 288 1914 144 36 230 1073 72 30 532 1064 30 163 266 60 1905
2c3b617 660 235 470 2479 1206 235 235 227 918 911 180 454 1415 1415
80210037daf5f 1717 1648 1260 1648 20196 23059 10874 4556 10956 5720 5993 7960 12624 10139 2755 5399 6312 10088 7080 13284 6108 2036 4072
240026bfd6df 1283 488 654 664 684 10 880 774 562 440 483 634 644 644 483 835 322 518 1645 231 322 161 161 322
800126ffffff 7590 2815 4030 5660 4030 2815 12966 7720 1508 3502 2032 3128 3860 1030 3745 1600 6520 6976 3745 1030 5660 14028 2830 8892 5600 1600 800 1600 4000
8040087fffeff 376305 58317 217836 302544 246588 1116431 74980 458814 255384 610974 278124 27072 169578 317988 68376 472284 465912 122279 206290 81298 303698 232956 333270 231387 1018053 68376 125880 64752 129504
3fcfabf 5525 800 1600 800 400 1177 3800 1675 1750 1900 477 3462 1908 777 1200 954 5970 477 2200 126 1876
3dbf6fd 5200 3357 17658 8228 13192 4114 27434 4442 8653 6714 9312 4656 5411 6166 12332 6494 4494 6166 3083 21166 19712
35f7f7f 1922 292 584 2100 1050 5412 3616 1502 153 1801 1808 1486 982 648 1472 3258 368 736 2538 6007 2107 3610
22ff6d7 2122 300 600 300 300 1413 404 508 416 185 1480 740 370 600 35 35 2349 569
3fdfbf7 1980 340 680 680 340 340 1360 388 12 513 346 260 1380 520 260 130 810 260 2240 130 12 65 912
3cfffff 1784 467 934 1868 1952 976 11258 488 1095 244 4014 6568 456 880 874 1323 1760 3544 5328 2105 2438 1332 1772 10748
35f7bff 5780 243 1702 3404 4492 18411 5580 3386 7640 3641 2790 6942 1216 5537 2432 4864 4191 2432 6906 19293 7282 9858
80000437e5aff 532 90 180 360 1311 704 352 3685 3068 308 1286 442 1239 884 1752 697 1536 880 876 3570 16 16
32bfdf6 14298 31854 246937 60788 42738 30394 15197 30394 112152 7149 6988 9924 27952 77574 48769 181100 106379 13976 119239
22992f6 2 4 216 106 53 94 188 24 84 156 41 94 312
37e9aaf 8952 649 1298 5087 4334 30778 22470 106 8019 10794 4651 6171 12342 7931 5959 4169 6065 23611
26fbab9 1228 2133 792 1534 3740 2133 384 935 400 2420 701 800 1002 1204 1588 501 4263
8001003efb7f9 160710 855143 97703 709348 195406 153492 124720 110334 361018 184530 181152 439565 205139 362304 93133 229126 95962 191924 58774 331016 764309 95948 95948
8000027fffaf7 34929 10675 9150 16972 41076 20538 218808 210817 59875 48602 11876 12378 12200 65804 6780 62421 99762 36087 86793 12650 43501 49881 171309 12200 6100 18300
22bb6e9 176 7 1973 521 1035 127 363 205 308 132 396 968 484 1804 315
3ffbffc 1685 8939 3370 25102 12766 16605 1685 4738 8139 9476 6186 7616 5931 7883 15232 48 8150 4075 24887 2136 197 1068 21468
3cff5fd 604 1364 1947 4852 2426 9977 1213 7757 6296 2728 1986 604 622 2629 5258 6544 3038 3447 1636 9428 3972
aa96ff 115 23 46 164 213 1164 426 806 284 355 284 164 259 692 1338 1427
100146bfb6df 62131 14799 28356 14799 101541 50502 31240 31640 33682 15620 27006 21568 39410 27006 75796 38438 19840 68700 56550 9996 1242 1242 1242 3726
35fbf7e 80 160 4356 480 1662 2218 13099 2011 6484 8469 1621 1785 1865 2247 3570 1579 2709 7392 3696 1848 13949
100024ffd7df 28938 12890 15974 17239 19621 6740 17940 7127 6611 7855 8970 9880 15974 14709 14857 32244 9436 4718 26673 2359 19055 9806 4903 14709
2a00182bf76ff 3268688 383921 767842 1535684 876424 6914747 2731116 1821408 1622246 1867948 910704 768490 2116277 3073960 2431346 750181 3340976 1873146 4398108 3448852 499392 217164 108582 14506 282228 29012
100026bfd6ef 46342 11648 19432 33068 7784 25654 24148 26932 18864 12074 21207 17351 5796 6762 14695 33720 8609 47981 63576 6249 3864 1932 5796
8080107bffd7f 166896 44173 27738 57708 119508 87158 183005 218127 83662 87678 15171 31420 91303 60608 123448 99726 128376 12389 98977 96384 64188 90578 193427 60608 25954 28854 57708
35f3f7f 1751 1751 9900 8170 43641 6440 19896 8182 883 7311 9948 19800 6398 6983 7568 20920 10460 24050 39421 9077 12796
36fe2b1 260 130 503 1419 876 129 244 122 266 258 394 522 153 201 8 891
3cf3dff 94 94 5215 16863 10430 39096 20860 24763 20260 75825 15757 5215 5027 10904 10054 5452 29279 48504 7061 28244 89947
3efbaf1 91 11 246 88 380 481 90 22 53 144 106 95 84 236 98 59 42 118 374
800142ff76ff 1284960 206163 412326 824652 3083843 1192950 1495206 1352802 968244 1199892 676401 225468 853329 901872 332483 1481190 1573460 1243084 2581430 391786 1972452 1140885 456354 228177 684531
bbf6ef 23146 3692 7384 14768 6390 9088 10792 6816 7242 5396 565 10374 8515 2260 24276 8915 1420 20528 17861
3ffb7f7 27573 14330 28660 110585 57320 22720 33600 12624 25916 19760 16800 20367 33610 42436 5879 40734 58626 24784 39230 12392 70322 6196 15312
3ffbffd 32170 11692 9320 25804 9404 23882 4702 39937 2351 12460 30152 2330 4570 18280 36560 15236 21332 15378 9006 4897 7311 9180 9140 53314
3afdafd 50946 7821 30180 58309 80480 40240 86738 102651 19790 20120 73876 15109 31322 47535 51412 36236 41150 34765 18118 147752
3fff7ff 652842 141033 282066 451535 564132 475422 358276 445088 86104 296812 290410 222544 147054 217701 441162 22415 294108 517830 642208 321104 581000 160552 686310 80276 154544
88010037baff9 93884 700811 184902 948580 369804 364666 28937 205311 414109 330015 191198 325869 286240 382396 381282 365498 365082 404064 275873 663517 221523 73841 147682
2a40006bfdfff 2170 1085 1090 1090 1100 1125 1056 1176 523 115 664 101 588 1085 1080 1090 1080 1075 1204 946 2277 1472 574 1080 10 114 728 228
2e187ff 67 33 66 33 251 33 67 33 269 206 66 216 184 54 108 314 248
2efb7b7 20513 7932 15864 90663 7932 3966 12518 48230 11258 6652 6113 35196 33490 6113 494 10636 9046 12226 45106 67108
3ced7dd 16 1 38 60 209 30 118 168 49 30 34 17 88 131 22 44 201 22 160
2a327ff 68 33 66 132 36 860 66 33 68 484 42 35 290 474 35 948 106
3ddb797 2189 684 1368 8020 3706 1216 3730 607 684 833 3332 3320 339 2233 1134 1666 4635 833 3879
3eff95d 603 880 3239 3281 8290 3323 91 1942 1388 694 599 504 1008 4757 756 504 504 1044 7115 2776
28b87f9 216 181 146 4046 1232 616 1576 3092 381 794 397 1372 1588 5531 1804
2fd17ff 2 2 4 8 4 39 16 6 50 32 6 8 28 7 28 10 2 8 74 20
2fb87ff 616 1976 3952 7904 84054 40636 79296 39648 380269 204122 20071 1360 22108 29214 124888 208912 6821 13642 414735 40864
2fa87ef 12 4 8 16 20 36 18 129 82 19 8 12 36 70 5 10 163 40
3edffff 6284 1476 2952 4048 2024 6 4081 1012 2018 5904 2740 760 1476 1140 816 5132 4024 4075 2012 1006 2280 7400 1140 5756
3afbff6 4720 9440 405768 202884 539341 101442 461064 350472 50721 89816 1180 22072 88288 176576 186500 373000 121601 66626 993461 44144 144580
3efdee8 54 704 195 2092 2071 1117 88 176 122 122 190 258 638 1433 448 319 319 2228 420
3efb75f 18514 4934 9868 11595 12690 17388 13785 19736 9792 4934 4324 17904 18367 386 13592 9280 193 8648 27700 4324 18518
800243edf6fd 73700 18504 10314 6606 3708 1989 3708 45112 9783 9252 3800 36196 15200 2898 270 1719 810 7600 70723 3800 39660 135 270 405
8200027fbd77f 16510 4862 9700 19364 22230 44460 79196 337590 200920 42032 39592 8255 3417 36 16498 65860 176060 16474 32936 302656 16480 177784 24 12 12 24
3fdb7f0 10896 3058 5130 6826 2565 1512 3215 1529 1922 1922 3844 3994 4144 1864 9449 1980 3615 990 1007
2fcdf7f 1504 288 576 1152 132 1156 3860 1253 2312 1923 872 578 508 708 1016 2032 508 2917 508 4295 3114
3ffbdff 559 236 1368 684 8967 342 6402 2052 684 684 1144 684 3227 2008 4016 2259 1542 502 6096 1004 502 502 502 1646
3fdfeff 120557 20662 41324 53432 1696 1696 26716 318324 211798 65540 93008 37047 14885 44880 59540 74200 124240 148400 69008 73782 37100 188940 29770 127055
3cfbfff 52 52 522 1044 4020 2010 17940 2010 5218 1005 12772 6996 2036 930 512 1860 3208 7440 5282 10965 802 19268 5410
2fbbbff 13523 6176 12352 6176 62207 3088 29944 21168 3536 9706 7060 1768 18547 11936 23872 20223 2984 33104 17948 8974 15144 23972
37fbeff 2796 866 1732 420 12033 210 8877 3464 557 992 1114 496 3924 2740 5480 2501 3665 1370 9222 1740 870 435 1610
2ffff7f 6803 1718 3436 6872 6941 12164 38483 17438 24328 15458 8888 3268 351 910 3824 1404 7505 8456 9407 4228 9502 4228 56178 39804
3dbdc56 10 20 94 16 5 52 5 6 16 44 14 8 8 8 5 4 89
2e3b4d7 115 146 292 2029 266 1008 146 146 131 524 1082 131 1644 262 258 116
2bf677f 836 344 688 1376 1916 958 7050 1167 5036 1167 60 432 1180 1896 3722 474 948 587 10015 1224
2efbdd8 308 2352 861 1351 588 365 888 154 268 576 536 496 149 464 2783 268 325 1002
34fbdb7 14 514 1028 4912 448 224 40 481 3056 481 500 1000 2882 67 184 500 500 500 5065
34bbdf7 29 153 306 1395 153 29 153 705 252 1150 142 138 552 1213 138 138 138 276 1874
80210037fbf7f 3493 2527 2846 2527 13275 2527 19857 11587 7900 18158 9176 1939 6946 10120 9782 6946 6755 2663 6261 3956 11684 8050 22649 6624 2208 4416
840026ffff7f 229 116 150 136 188 220 66 66 40 70 86 94 12 101 82 212 108 54 396 95 135 54 126 86 82 41 41 82
800127fff7ff 8339 951 1594 2726 1594 951 3695 654 1286 2559 2314 1286 619 2125 4952 2938 308 2125 619 1931 3101 1546 4866 773 2046 308 154 308 770
8040007dffcff 12753 2677 8140 11960 6520 26957 6520 14838 26166 12220 2180 6026 10076 3240 16372 11558 5443 1126 9266 7646 9806 5983 44389 3240 1080 2160
3fcf5ff 9153 1529 3058 1760 880 2441 462 7020 1598 2409 1529 1571 6957 3142 1561 3102 1571 10817 1571 1505 21 21
3097eb9 346 192 96 12 1706 368 945 48 221 203 143 477 1037 1483 591
35ffbbf 8942 1146 2292 7740 3870 18749 1935 13188 3870 3870 6406 2414 2320 3062 3804 9834 1241 1902 5481 28602 5514 7834
3d3bcd7 84 66 132 805 57 66 73 461 33 18 233 422 18 44 73 110 36 823
3fdbed7 5316 9205 18410 144858 65274 13499 25474 8588 72782 5676 10691 42764 83684 21382 21382 1844 20733 20084 6886 21382 118250
3dfffff 3308 863 1726 3452 3596 1798 18449 1798 15304 899 5401 17762 1762 2848 1238 1641 8110 9004 5396 2251 4502 4502 4502 4502 27622
37fbfb0 64 168 78 131 40 60 32 84 8 8 16 44 104 22 36 3 276 124 16
37bfbfd 1566 1056 4968 23040 9520 5760 4658 6987 4533 13188 1770 1494 7104 5976 4848 9696 25096 250 2579 125 2988 16890
35c9fb9 1860 780 1160 208 7439 104 3453 52 490 2736 2640 1752 3504 1975 2393 438 5580
37df9d7 2624 1257 2514 14840 4990 8020 222 369 2005 738 649 4448 7878 1850 2224 1476 13728 738 369 2743
3cffddf 2116 196 986 5448 2724 14926 1362 8266 5677 905 2420 3392 1696 2574 3452 6904 7024 1726 2589 1726 7159 6784
2aac67f 764 98 196 392 20 4298 1273 2350 10 213 453 2352 693 980 4326 384
a020403ffbddf 979 979 1612 979 11565 5478 3570 17842 4431 6102 4431 2632 2978 5766 3241 49 1316 4918 5128 2632 10287 2632 16389 1038 346 346 346
37dbf50 336 304 441 52 124 236 31 128 128 208 160 64 256 5 128 64 383
100027ffd7df 15420 6720 8472 9492 11104 5552 3045 5552 9189 6940 2776 5182 8486 7452 7880 17800 3940 1970 5015 1970 16184 985 7398 4968 2484 7452
840187fff7ff 50939 6953 13642 26140 14302 125898 50784 3883 12146 30200 26404 24996 16908 27078 264 68776 36830 8454 35312 18932 58901 18052 73524 9026 14230 264 1584 792 880 1760
100026ffffff 24483 5748 8236 11582 7453 1244 4976 9435 4976 1911 4315 3535 2488 885 7510 13600 8430 7475 21234 5030 2515 11950 2515 3765 5473 3260 1630 4890
8080103db6dff 349 42 84 168 168 252 384 126 860 823 252 106 201 424 596 128 571 382 256 296 548 252 84 168
35fbfbf 222 84 168 142 1092 168 71 638 47 66 84 336 286 148 296 306 148 74 171 369 472 848
3f3bbd6 384 768 5304 2340 2304 19 2896 3788 820 220 604 3712 220 440 2909 2674 640 220 6984
37db7de 2293 4586 2293 30620 31426 17500 8348 4174 32910 4380 4341 10376 27386 6935 5188 8682 6988 21748 3390 43496
8000007ffdfff 19124 4846 5840 7828 4904 2452 1226 15828 1226 33245 613 13212 1110 7302 10828 3852 10752 13800 6178 5376 14446 3773 5053 6900 23194 3852 3852
800143ff777f 32364 3476 6952 13904 79807 22604 33926 8700 26723 20434 15662 5136 23752 20544 8195 42368 23786 17097 31915 13194 54310 6473 17782 5204 2602 7806
2aff76f 18998 3068 6136 12272 5546 8024 2773 9912 4779 4012 306 9958 5666 1224 9054 10556 3680 5735 24687 4654
3ffbdff 202 134 268 134 1001 67 528 536 208 154 278 134 252 320 418 129 203 160 504 252 126 408 126 746
3dbfd7d 6391 1354 1564 782 391 1083 2436 3592 3782 391 537 2352 2148 1944 1664 972 2254 1388 832 1074 6601
3bfdffd 173032 32934 65868 290582 129944 64972 362777 34278 452712 17139 141004 32486 228832 22866 111600 200334 217568 22480 57757 139478 154559 108784 533470
3fdbbdf 33368 18039 36078 18039 157900 111915 87692 39981 43884 51690 15688 29615 60480 79381 44735 30240 59230 84412 42206 53278 21103 109594
88010037bfeff 43389 5108 10216 5108 63905 2554 12740 35782 12688 22168 24612 802 11455 6762 27624 23998 18361 13812 22910 28544 23752 15036 46818 9480 3160 6320
900026ffdfff 1294 588 625 691 661 623 716 758 116 78 48 494 358 632 625 559 721 729 560 508 1410 280 532 494 551 8 103 456
8040527effbff 27491 7361 10642 11764 9622 5831 57423 5831 39517 16048 14433 3162 5468 14662 4080 31392 29748 17906 5978 5978 18416 29762 3966 41769 4080 2040 2040 2040 3400 6800
2ffbb7f 72241 9564 19128 38256 128420 64210 107813 218584 77881 81988 16428 37161 25516 148644 47240 76590 14253 65974 11810 72953 109840 224532
8100426ffdfff 97484 31831 44404 59921 48457 42343 32950 21698 72321 66352 39457 15110 14616 40507 44404 28887 71385 71041 10446 38752 11871 42076 118653 108922 19258 9629 10446 13111 26222
37bfddf 48466 7387 14774 31318 13314 6657 50236 14170 24858 21066 14044 8604 25621 25832 17208 8584 38909 8604 60610 8604 4302 39412
3fbffdf 100803 18770 37540 75080 16608 8304 213548 13537 35820 17910 89132 71640 30370 76919 35484 60740 85996 93597 25651 125337 36206 11672 23344 93376
3ebaf7f 34 34 68 136 238 1778 201 999 119 694 723 100 100 200 788 275 103 1491 394 197 1376
3fba3bf 50 50 100 200 100 700 641 400 50 126 126 252 378 169 86 126 776 126 63 63
3ff7fff 145 6 12 108 54 485 27 136 2 1 345 268 17 62 77 184 178 69 23 92 190 82 72 92 485
2fbffff 1334 437 874 1748 874 2680 437 5606 1540 770 5598 1332 2162 730 776 851 1460 1205 4694 730 864 4694 730 8658
3afbfff 20152 2281 4562 9124 16392 8196 94878 4098 39489 8196 4098 56590 30503 12486 30357 24972 26828 28684 31170 6707 45785 6707 84863
3fbbbff 3175 2153 4306 8612 3588 40412 1794 22987 23744 3129 7274 5936 5912 4890 13868 21520 6119 6934 5304 44049 2652 1326 14536
3ab9f9f 732 104 208 416 208 2790 100 7937 2154 3892 50 1340 829 621 1961 3922 1961 942 7015
3ff7dff 391 56 112 224 112 1008 56 533 448 112 224 112 134 201 536 356 4 239 218 268 134 470 134 694
3e9bfff 22 9 18 36 18 6 9 45 50 14 224 136 12 23 36 46 36 72 98 18 36 234
3efffff 47898 5004 10008 26928 18828 9414 38484 4707 24972 9414 4707 25252 5958 8452 30626 27632 16904 6176 23353 9996 3088 13637 9996 3088 78626
3fbfbff 326158 61613 123226 246452 123226 393288 61613 370924 368444 220374 194296 142140 120782 243403 99640 283848 19856 218493 70962 366024 183012 486028 91506 448200
8801003777fff 104979 16099 32198 64396 32198 190386 16099 97115 109892 48080 87540 86927 13298 26964 61916 107856 134944 75398 53928 72828 108534 78307 178532 72120 24040 48080
8000027dfdfff 25646 7533 10785 16086 12032 15328 13694 9220 628 7664 5484 11219 4922 11609 10785 5484 20140 11164 5582 34808 12240 8324 4443 15662 4281 1203 5484
2ef77fd 8732 9132 23361 18264 9132 18916 4566 35734 27796 11761 5258 10894 6970 4113 25312 24840 8800 6328 11272 29797 44326
3eff7ff 324 81 162 420 516 34 1500 17 44 988 356 258 22 291 70 44 560 755 280 280 280 1108 140 870
2dbb6b7 4045 1468 2936 19721 1468 3782 9518 2202 1468 1525 7748 7512 1525 1788 526 3050 10186 12748
2dfbabf 751 489 978 5868 1956 978 2824 3912 1467 978 1448 1710 958 2896 36 1086 724 1448 4046 5849
888110377ffff 29944 4399 8798 16849 18614 4856 7652 10262 3228 4856 7652 10262 3228 5380 13783 17142 1669 9742 11548 8202 21692 11548 8202 21692 6070 6070 2428 4856 4856
37bfefd 32062 8285 44840 22420 56348 10584 81395 3384 17238 12056 16570 34024 26866 20543 14220 48148 17856 3555 11614 9008 40908 78440
800226dfdaff 60261 12945 21634 36884 22728 20892 13614 47896 35928 34480 9056 26584 24988 6384 51040 6336 26286 7996 25520 49696 91488 4256 2128 6336 12720
2cbb3bc 56 448 224 2446 2323 1279 112 112 363 307 614 1825 274 2453 241 923
243ebb8 260 130 556 594 130 65 130 80 30 131 232 464 687 241
3fbfffd 10400 4292 18432 7814 17720 3907 28046 4612 2306 29082 9224 8584 10894 10400 6602 2804 15514 7223 1402 6442 10080 10254 41016 21788
2ff77df 27512 5338 10676 21352 15192 160796 51394 40199 92973 14474 7596 11586 10588 46344 50684 12436 24872 6218 97811 1677 142698 42588
3ff7fff 159674 28163 56326 112652 75222 128428 64214 32107 222778 127764 57456 77532 28896 22588 108923 90352 195258 27248 82824 101035 6812 77448 147084 38724 272916
3f7f7fe 2747 5494 16936 108652 752 376 38030 46700 45432 42921 8468 15056 227 18030 30112 19596 15056 22598 45196 14640 85225 7320 43452
249fbb8 16 8 32 88 32 4 8 4 9 2 13 24 48 76 20
3797fff 412 305 740 1480 740 480 305 3780 982 4006 484 1380 2548 130 107 260 3475 130 590 2694 3436 6820
84001237fff7f 1446742 201915 403830 780421 736630 532830 1007482 650947 276689 327860 307953 513409 397502 403875 443450 24259 329030 458766 15886 732124 94387 1637929 765241 1884259 164515 329030 199294 294251
840026f7ffff 211743 80193 111088 128750 144628 84466 24304 198774 114464 119427 22371 100225 72314 21220 110330 49298 178306 155312 104890 33722 189356 77656 267663 224994 49298 24649 19479 54468
2edaab0 168 47 84 29 84 16 16 72 5 30 128 15 2 128
2699777 200 188 376 1334 790 188 188 145 148 108 334 844 1688 268 139 392
36bdabd 3256 2079 4928 2464 20240 22638 1469 3256 6600 6933 1598 6584 11192 8982 378 10421 2878 17964
808100377ff7f 2476 443 886 2207 1416 886 1712 2476 712 1168 1654 112 838 1144 1727 495 2032 789 1639 838 2084 1398 3164 1068 356 712
240027efdbff 326 126 176 200 212 130 47 106 106 168 191 106 132 144 152 188 94 283 224 94 236 47 300 76 38 38 76
3edfffc 2644 12512 94656 9000 9192 54076 10852 30854 12349 33819 6256 16924 3612 17892 33848 23372 12896 75596 10094 27125 5047 49804
2e7b79f 8303 6240 12480 6240 45409 7800 3120 30158 9360 6240 6379 13640 21040 4489 6820 17740 5938 31212 28092
80810037bfeff 181720 15518 31036 293689 37756 31036 15518 170998 63918 144084 84161 8986 36508 52146 150564 39073 97332 100470 55010 147024 121614 85123 193556 72948 24316 48632
2840027f7d7bf 10887 6074 7810 7688 9344 2232 7646 1778 10569 6552 4672 4813 4338 7932 6032 4132 3182 12606 3016 20288 63 8850 4338 2169 1425 2232 2850
3ee9fff 530 60 120 240 196 98 1105 49 688 330 2 194 50 470 284 568 595 71 1148 142 71 313
3cf7dff 3884 405 3476 6952 10020 1768 29080 884 624 4360 21080 4360 2666 3479 5332 9216 15440 4608 4608 7928 4608 29008
80810037fef7f 182754 12300 24600 49200 18700 18832 220989 124532 44064 95084 71944 10858 65619 93977 43432 101416 91368 28337 55558 41226 107600 72764 150844 56892 18964 37928
9000007ffefff 43858 17455 18740 21310 17244 8622 26295 4311 23708 16170 16779 11317 680 21793 21460 17530 26736 15622 3231 17143 13368 21990 19080 14930 32246 16170 5390 10780
2a3272f 61 24 48 96 496 4 266 12 37 148 252 4 522 44
2ada7b9 1 1 34 17 60 7 16 15 6 8 12 13 30 48 18 16
2afa7f1 29 628 314 2041 1256 157 314 314 85 56 372 474 1160 93 2227 372 214
3effffd 9563 3104 7530 43976 21988 93834 10994 48656 55878 16491 10994 5497 7555 10224 5112 15110 25108 50216 18938 12554 12554 6277 89640 75217
28c0006fdfeff 213940 41383 46330 54126 95064 60505 21750 159850 92796 41890 39716 28112 26536 66799 115658 144678 30325 86432 4338 43298 68528 141466 167404 36436 2098 4196 21750 8392
80002437ffaff 1955086 135890 271780 543560 659757 415428 264747 1808635 375615 278769 218626 165472 1013399 640325 661888 455319 1063823 523076 71055 256176 364540 22593 1690227 57033 114066 171099
1000027ffffff 38841 7708 11280 16356 9612 9768 478 7144 8096 3657 5533 11236 4048 1818 11263 22188 13476 7772 17540 3886 6832 10868 14525 5434 2717 15438 4136 2068 6204
bfb7ff 114 18 36 72 31 12 246 162 42 70 22 8 20 116 40 83 126 18 36 198 196
a440027fffdff 35863 7289 10618 14108 14244 6616 3012 5470 1188 6262 13155 6262 1640 10436 20458 13688 8428 23308 5402 14812 7636 1281 1281 1281 14436 3960 1980 1188 2376 1188 1188
abb6ef 1572 252 504 1008 2544 1140 1776 861 330 156 220 1540 440 1595 597 3112 2639
500026e7fbbf 122114 25067 42238 72632 19598 43096 33106 41400 47413 48640 20700 2188 47389 55366 20596 13508 52896 75134 16867 98440 133620 7896 3948 2472 9372
85000277ffebf 1272263 276684 379916 499654 473628 333976 201310 239562 768786 479124 132306 49732 380801 738498 459106 278070 815912 144189 406199 347074 293318 266440 877870 173452 86726 10308 10308 239562
8100007fffeff 952075 334750 382472 477916 413693 396960 246318 442387 363679 608106 391585 27483 23027 449124 432202 379136 588193 599388 5538 31691 363679 251856 443208 317280 1153102 287028 95676 191352
2f7fbbf 13204 2975 5950 8280 4140 31264 23188 10610 11900 6456 1657 188 2531 14342 6108 12216 8800 8800 20858 6832 12104 26845
3fff7df 16577 2990 5980 3612 3415 8326 3218 217 12394 4796 2990 2368 6917 9472 255 510 5740 1339 2423 669 4736 15946 2368 11772
3fc97df 215 22 44 88 176 330 165 1471 906 253 165 193 88 447 800 59 118 1482 59 589
2ebe3d0 7052 1695 3112 2137 2392 268 964 1696 748 1496 947 4501 536 2304 2928
3bbb6ff 1440 297 594 1188 936 468 2088 1872 1062 468 43 127 1016 508 1440 180 720 1713 3186 254 1312
3afbff0 27040 12874 37314 6437 29927 29424 5280 9817 6760 3612 3800 7412 11024 30294 6462 5512 72768 3706 20283
34c31b5 5 20 130 33 198 66 40 25 77 88 176 66 60
2ebb6b7 18 16 32 646 173 323 211 16 16 44 193 186 62 36 310 88 266 266
3efb7f7 48 36 72 420 11 168 252 84 252 36 36 40 160 64 40 73 82 252 80 328 40 256
3efa6a1 12 191 866 729 433 54 42 132 108 130 545 119 65 65 689 282
27ddbbf 3948 802 1932 3256 1628 9215 15251 6512 2370 792 782 6186 2712 3560 4027 4408 4027 16108 758 4702
26bfdbf 11608 2256 4512 9546 4773 20912 29531 5792 1504 188 1128 715 13536 6016 7385 8754 16004 32008 3008 4324
3fff7f7 116624 18865 37730 23994 11997 80545 47988 15431 75460 18865 18865 13552 73313 37998 19832 4358 54623 9567 18436 99679 7272 40413 3636 83685
34fb6b4 25 180 4 132 40 124 50 40 15 40 40 56 72 28 184 80
3fe9bff 2083 413 826 1652 1221 6464 3232 21082 11707 3232 3232 2029 1670 2174 4348 12415 1087 2174 18563 1087 9562 4093
3fffdfd 324 161 1068 712 44 2367 356 200 356 120 518 452 226 193 160 320 1308 83 160 200 80 80 2060 904
3fef7d7 112 19 38 21 16 23 8 76 19 19 6 65 34 37 14 28 3 26 12 67 6 53
3dbad70 49 2435 958 1743 2390 1916 38 487 525 925 1126 1327 542 521 563 3437
3fff7d7 3784 602 1204 4156 1340 1641 1340 2408 602 602 757 2422 1517 1008 499 504 1844 504 3485 506 2826 253 1554
2ff1eff 105 105 210 420 5154 2577 15497 9888 2577 2577 2542 2402 1702 3404 8930 586 642 17558 321 8089 2822
3bdffff 10 1 40 80 40 395 188 48 752 24 216 444 32 142 9 104 284 71 256 228 128 128 128 792
2efb75f 22 14 28 90 158 633 81 353 45 7 14 56 28 118 298 59 59 59 615 125
3f7f7f5 68744 6880 204247 44808 44808 115162 19197 13760 1720 3440 44240 56856 25472 102184 6163 51092 25546 172733 10072 13344 5036 10028
3bdffdf 8422 40 80 160 5064 10088 2140 62667 1070 18713 30269 1801 2372 1186 9568 4744 2316 15634 31268 7817 7817 7817 49975
3ff1bff 30 30 60 310 542 1150 441 3782 1758 508 575 590 177 354 732 2161 180 366 3782 183 1366 475
3bfbff0 278 174 348 174 1774 87 931 974 87 139 139 278 139 104 556 1008 259 240 278 1687
3af8ef7 1446 878 1756 5578 2789 17767 11156 2789 2789 3512 568 2948 4252 9989 737 18673 10147 284 2862
3fafddf 2662 461 922 696 461 461 1148 748 574 1035 574 331 1736 666 2745 901 792 396 198 372 198 1407
3fbbfff 2289 394 788 1916 265 1278 4500 2250 18093 1125 11076 11008 882 745 2980 1490 4459 5960 11920 1969 1011 2980 2980 19370
3fafbd7 275379 50160 100320 45645 41130 200640 80256 110352 120384 40128 24479 174408 64200 202465 41130 60048 121872 56976 79152 28488 211176
88010037ffedf 17631 2540 5080 6614 2540 2540 3546 1478 3457 2509 876 941 10227 3923 1274 16883 637 3336 2490 2142 1518 908 4532 447 149 298
3bb7fff 657 57 114 228 31 604 1094 36 7164 18 1702 3384 199 155 445 620 735 1700 3556 850 850 850 5527
37d759f 70537 3272 21076 42152 3739 319392 67355 106464 112550 14532 67265 29064 59999 97081 66898 16842 147594 127264 119998
3dffe99 46 16 361 367 132 182 32 111 16 68 38 60 165 90 120 157 26 288 30 189
35e1dd0 31 16 81 32 32 5 32 19 12 24 29 72 29 44
37c9ddf 10304 332 664 5109 9308 12778 60573 25556 31082 6389 20030 13753 8472 16944 20135 2244 53034 40037 27506
37fb6b6 3156 6312 60339 21436 80064 18303 2284 22285 7080 12736 35548 5743 14160 15584 21092 7792 26095 10076 58273
3fefef7 593 118 236 1036 28 14 200 474 316 844 59 77 616 308 316 148 296 38 238 74 478 154 1175
3dffff1 22774 25630 86808 54316 27158 94970 13579 163148 65228 43404 9258 22774 9258 18516 27774 86838 31862 35950 106165 8136 204194 36290
37fb6b9 2821 3705 1656 3527 11704 589 3116 3349 637 5114 1303 1274 1969 2664 2878 666 2587 2450 8925
8000103bfff7f 969636 67805 135610 854249 271220 148916 917402 42658 86864 85316 21716 446558 158940 699787 360984 39775 317880 248164 425510 176824 88412 44206 193896 1293572 26612 26612
8040203fd7df7 12072 401 802 14492 41502 55464 214684 64614 123614 27732 80598 7246 4425 30588 26934 50660 61108 25330 145408 8594 177232 98450 4812 1604 3208
3dfffff 2784 1696 3392 6784 32782 19872 93946 6962 30724 21217 9936 20763 10784 4186 1088 4186 8372 12558 32400 24254 4862 2431 40546 86213 40546
3ddbbf0 700 90 659 264 132 341 278 250 84 84 168 442 379 168 233 104 42 1010
35eff77 47946 7377 14754 7424 22752 14848 12304 1856 2638 29508 3646 3688 29505 14752 7244 7112 3622 11046 32630 7376 48078
8000103ffbbff 187 187 374 187 2249 748 5955 1440 720 3359 4720 2394 1278 1278 2062 1278 2556 1139 1568 524 547 3084 392 6814 56 56
37fffef 950880 119980 239960 479920 128304 451333 346368 173184 793259 86592 239960 452776 85536 544072 372364 171072 704500 298108 315337 200656 103204 316215 50164 1301288
8000103b7fbff 235320 36437 72874 239883 145748 56176 171504 105128 52564 188932 341602 122934 113720 162761 149842 11075 227440 233952 125848 10520 247056 31462 455426 7224 7224
8000103ee7ffd 299033 50111 147853 100222 54422 437017 45326 29962 14981 139948 14598 153238 30675 243205 97742 186862 113275 61895 123790 60718 121436 447113 8622 8622
3ffffbf 5478 799 1598 3196 914 1774 3548 1774 13799 887 13520 3900 412 3357 910 1648 6302 878 1148 3984 7090 951 7535 1992 14980
3fdfbd1 24 192 192 58 57 3 120 48 24 24 24 48 72 72 22 109 11 72 24 192
26bd5bf 10911 1752 3713 7822 3911 19216 25153 2981 876 876 13722 4354 6553 8752 12490 24980 2177 4183
2ebb8b6 92 184 6710 1929 3355 2601 46 288 1152 2580 865 1154 4295 576 392 3615
37fbfb4 2392 12524 342 6152 3076 11401 1538 7252 5052 1340 316 11344 1340 342 1340 2680 5044 5961 670 19352
26e1fff 129 129 258 516 258 1381 500 532 266 1156 133 510 554 592 531 2124 377 513 2185
37bffff 627034 80411 248679 51770 257997 103540 126669 445588 107604 563955 53802 607540 283636 161902 546623 74045 93424 112803 375403 230380 438548 478563 115190 931344
3dffff9 31288 83664 41832 198385 167328 83664 343544 13468 533649 99711 36560 48388 32572 49672 66772 150300 73025 108884 150996 285236 27221 543251 96776
2bd0ad8 7 36 236 82 118 118 15 60 28 30 112 230 122
35f7f75 3408 2360 6032 18950 12064 10785 2620 10983 3016 4720 2360 3408 2072 10200 2230 2876 4460 28345 14267 4720
378fbff 6384 582 2471 1252 626 626 33 4942 989 5662 7010 2874 1348 5124 719 1911 2696 4673 5660 1348 9972
3bf3af1 92 104 52 475 418 1364 1159 361 92 368 80 316 171 342 604 684 171 1197
3ff7ffd 4864 2184 4368 10044 38182 15720 5965 15637 5022 18574 6660 1092 3256 3792 8656 7268 8580 3634 28175 1817 28152 4328 2164 28490
8000107ffffff 35686 2603 4990 9764 4990 2603 12774 10760 5380 51290 2690 47018 15882 3786 10171 26914 7788 4002 10171 3786 16340 24460 5110 28038 8170 57694 216 216 432
80200436fbfbb 110481 1013 112625 403700 173916 253268 53528 47282 170244 94564 30234 28374 83120 113070 89684 56535 339804 435760 66214 56748 181546 49308 2026 47282
2000027fff7ff 237123 71001 84598 83090 137478 221956 110978 730669 55489 921670 188610 55896 54968 111154 57404 305978 138638 273336 321928 24427 475919 68334 846252 69319 150901 57404 28702 86106
35bfdff 11819 2472 4944 9888 4944 6464 6978 33846 9012 18024 3489 7957 1396 9347 1396 2792 4188 17735 4945 16988 30525 30525
26f3ff1 626 4644 891 518 1264 632 2575 316 1308 1220 626 2504 888 361 3552 992 951 4120
32dbbd7 1059 698 1396 7144 3692 1172 848 100 3868 349 479 1916 3832 1312 2624 3332 958 5873
2699fb1 42 375 156 72 36 270 18 146 144 198 177 354 128 106 296
37bffef 71774 12191 24382 48764 25754 997 38320 19160 50160 9580 28085 54252 12656 21615 50624 25312 97086 100827 3188 17708 10104 797 43502
26bbfbe 1731 3462 31621 11092 22184 11016 918 25589 459 17952 18570 9314 11751 4657 18628 33352 17493 16358 33041
a000903fbf3ff 1436731 85155 170310 1600954 340620 265936 1966 153788 134073 426202 432809 98775 500065 752736 282808 395100 627956 114358 161127 131002 201662 353448 1429507 57179 114358 134073 37464
3fb7abf 13125 1830 3660 7320 1515 6816 9972 45157 34734 12624 1893 9402 7572 16911 14608 9140 18280 7765 11884 4570 34728
37ff5bf 51592 3907 7814 41757 37212 28386 120060 10230 40020 22832 10380 939 36366 39921 20760 5154 42180 13020 21090 31320 71340 71340
36c55f7 15418 1027 3368 10104 13332 9741 57720 6150 28860 4790 15705 18204 20703 9072 1338 44082 41406
3dfbdf5 115 3084 21613 4768 9536 3776 32 19064 8 6168 4351 1152 3776 3201 5632 3872 2112 11712 1464 21960 8932
80002033eddff 462454 36801 73602 147204 70274 331368 219748 1232565 67582 687080 101049 63201 112067 313586 224134 407722 461312 45897 138432 994143 795635 40546 40546
3fff6fd 5258 5611 21738 17186 2738 39829 1926 16486 1369 11222 10516 5258 4905 4552 9104 13506 4539 5384 1834 2692 22473 17568 21032
2fef7ff 34399 4434 8868 8538 19470 10384 5192 75149 2596 1298 29228 4541 867 25960 3138 1734 29844 40004 109 5388 17462 5080 74511
3bb1ae0 14 4 8 8 14 2 2 7 5 4 3 9 2 18
8000047bfbbdf 23427 6089 11191 6089 40205 21395 11500 5750 26175 44897 8848 9936 8389 16778 9936 31758 8973 11710 12473 32529 5855 57229 987 987 1974
8000103ff7fff 1966 354 708 1416 844 2752 9492 3472 513 5515 1376 2238 182 526 1086 2104 3020 2212 1590 1106 4891 553 8164 1646 3930 1188 1188
3bfffff 29904 3254 6508 13016 6508 84117 26032 15978 7989 59003 3741 70479 18940 12998 15169 1517 48958 22152 6499 25996 25670 25344 53722 12835 94609
8000027bffbef 2394364 483093 705534 1020090 208965 866536 910688 455344 1879366 3409498 594538 57872 738793 1375258 622466 376396 1475125 912992 989416 674862 2031938 247354 3425544 260652 130326 390978
3fe7bd7 2434 344 1300 3712 12784 6392 3196 23321 2247 4990 94 2608 188 2492 2376 4752 13888 1485 3564 23799 5474
8000027b7ffdf 546841 196831 231832 220919 280008 282270 429628 214814 1142573 78872 1585643 314677 18663 149367 343810 317397 199156 619168 476334 709923 977945 238167 1474978 161830 80915 242745
3ff5fff 2426 450 900 1800 5059 1898 2942 11947 3986 636 6073 1471 1174 1976 1243 2486 2996 2072 2901 1036 8600 518 9106 7828
8000043fffff9 696692 161080 1606224 315574 624562 503908 251954 2925635 125977 2428408 840150 282772 777232 363312 565544 22194 1271692 366 738996 1471040 463645 1200889 369498 2952984 6586 6586
3bffefd 5132 1476 2516 2127 1584 6848 1041 3820 792 3944 629 496 1176 1984 2792 1439 1886 1788 151 4360 5804 992 7041
3dfbbff 54195 32700 65400 32700 280125 130800 47184 64192 32096 121136 133600 62984 72459 91652 118968 36805 147220 128672 64336 24704 85420 16084 270792
3bfffef 82815 11398 22796 50774 18733 34206 48556 24278 154480 12139 179316 46338 1331 42402 35528 2662 436 95405 28654 52952 77250 116403 26476 206330
3defbff 1399187 276084 552168 822558 1104336 809485 520328 756696 378348 191039 1104336 409056 323967 693738 753332 647934 1224563 1085072 542536 355227 590354 135634 1971264
3fff7fd 3922 582 4175 1164 874 465 1168 584 292 1871 1160 614 1532 2422 1279 1228 34 2101 208 356 1108 115 252 5008
8000007ffdfdf 1589964 537392 550408 576440 268696 327580 792820 396410 3496443 198205 3623694 792568 704280 872668 524376 884184 1363316 176084 1243992 1787524 68517 1971007 525678 3028994 524376 524376
a10310 4 1 2 2 1 4
3efbf7f 60645 19405 38810 143251 77620 94595 26534 33717 33609 79682 67218 39841 41303 82543 41303 82606 41303 240052 68615 14054 28108 3911 71129
3df7ef7 792 263 1584 6608 3170 1327 20060 6708 2248 1585 3168 1058 529 1844 3688 7376 7353 3488 3288 9374 7399 2116
a80380 4 1 2 2 1 4
2eb37fd 29 1876 938 5719 2876 876 10496 2748 4558 944 1012 1905 3814 967 3868 4756 2378 7736 6648
3febf3f 7650 1366 2732 9386 5464 5376 17208 4266 6272 12573 3136 3834 10118 7668 3834 14674 6998 726 5218 3438 2609 16312
a80380 4 1 2 2 1 4
a80380 4 1 2 2 1 4
2cbbff5 247 4926 30365 6712 4640 2320 6744 1160 4292 1160 9852 11667 6494 12988 5957 8352 1044 2088 23828
be8eff 1505 430 860 1842 1964 10186 3928 6996 1964 1964 215 1197 2779 25 5418 745 10021 11669
3ef8eb0 276 300 568 550 7 84 56 56 56 200 372 78 100 727 28 112
35e31d5 51 204 1002 736 422 102 408 255 324 474 162 262 786 50 612
36effbf 6754 1858 3716 10192 7432 8110 4170 3632 1816 9904 3094 4624 3438 3438 4896 6876 3438 18980 1575 6513 3122 13026
3db2fe1 19 209 236 118 339 59 263 20 19 76 38 152 147 19 38 617 157
a80380 4 1 2 2 1 4
a80380 4 1 2 2 1 4
3edb7f7 1407 1407 2814 25127 5628 10588 76450 24800 46786 11494 12400 908 908 21405 1816 41902 20336 10168 76904 5084 39470
3edaab0 111 43 222 107 39 3 12 24 56 124 14 28 210 6 45
3ffffe8 34 1510 1416 582 2615 291 1322 114 68 42 34 76 118 160 438 876 1634 351 87 438 3478 220
3eef7ff 4999 1369 2738 1770 6394 7789 12439 91568 24878 43362 12439 12439 459 2303 868 918 4147 39707 39422 19312 65611 9656 39781
20bb1b9 84 922 274 464 6 12 3 104 462 42 208 946 3
3fe57ff 6 3 6 12 18 33 60 424 120 222 60 60 3 6 3 174 10 180 76 348 38 186
2fbb7f7 1624 1033 2066 9202 759 1076 2444 1688 870 1244 422 2461 1870 3740 1526 2735 4588 1516 758 1184 2050
400102fedb7f 44170 5355 10710 21420 23220 13803 79176 37668 28125 21027 18834 9810 29005 19620 34854 15285 36620 33292 16646 61412 46964 4386 4386
2fff77f 2040 365 730 1460 730 365 2040 880 1030 600 440 122 927 626 488 350 1203 122 1272 1012 66 2956 1536
3edaef0 4024 2590 935 1928 5180 2106 3277 1018 1138 3972 312 2025 2064 156 1986 875 6494
29e77ff 1053 122 244 348 174 1236 452 200 288 332 194 144 348 583 818 244 976 1392 238 188
3edfeff 86960 1884 77907 8686 421416 114880 57440 296544 221074 95757 134074 155814 170152 85076 96013 106950 213900 124284 99080 91210 53475 291992 340304
34e7fbf 1920 238 476 1162 581 2900 1848 796 32 979 860 952 902 780 1965 354 1416 2676 1043 3608
a080103e6fbff 35580 984 11514 26106 19536 6984 11264 4656 2328 22818 16591 3044 7404 15843 16611 18300 20790 12235 8255 14558 13887 33522 12804 3492 2328 6984
8240083fbffff 1805927 240613 481226 753493 454956 766356 708779 345130 909438 172565 981121 976104 215940 79055 749077 895292 367069 1210140 688343 821056 450114 340931 353431 832548 2024592 682434 208959 18519 454956
888010377fbff 175132 33549 67098 137309 138080 120318 270712 138888 45762 21056 85416 29458 47764 68241 121106 44633 91644 158694 110048 353614 65552 43304 158178 101748 19290 61402 21056
3dbbdfd 5702 2739 13170 5652 17036 27408 13704 32904 49164 9897 5478 10558 2117 13250 26500 20480 14530 15810 5120 41969 32520
4000a6ffdb7f 98973 23281 38670 65502 55424 183133 83621 58334 55909 56394 29167 39763 43821 11838 75580 22380 56976 123545 93408 46704 104553 129840 7892 3946 27227 39065
2ffbbff 19031 19031 39632 6825 159900 10692 68572 13505 19096 39346 39060 9548 37658 36088 72176 18829 60556 14760 50637 37228 9066 10220 97020
37ebf59 20 10 10 83 307 60 60 161 15 10 40 20 50 41 164 1 82 41 277
540026f7df5f 24360 10482 13270 12556 14798 17356 11648 13194 6390 5200 5824 8302 13270 13984 10314 19996 22440 8380 4190 17442 16760 7694 3847 2443 354 8744
2ff3f7f 604 316 632 1264 632 3568 2528 1172 1080 769 127 293 288 1152 1640 144 576 1840 1384 692 3077 2192
500026ffff6f 2462548 575495 825822 1163892 273433 1261872 1024480 1106766 815572 71484 512240 85850 743023 1383348 831152 717638 1003973 519974 921806 790656 395328 1639518 1061338 325168 162584 441540 46212
3fbfffd 108 288 576 288 2062 988 494 892 247 1688 1597 144 445 108 157 890 1623 690 935 153 827 337 445 2762
37ff37f 3150 675 1350 446 7245 952 1904 461 476 2700 1749 852 1052 1252 2459 626 3928 90 45 982 506 5818
3ccdfff 21663 1008 2016 1512 11820 1977 47596 11427 22036 11018 67306 32645 20838 14568 7284 29136 23956 47234 9054 36216 85414
8000103b6dfff 129072 13341 26682 53364 38218 30870 99380 79274 39637 112656 19028 127678 39573 34255 81476 68510 113498 98476 74939 81368 49238 207013 23522 23522
2bf26ff 348 4 8 16 7851 2170 4336 813 1956 1742 344 4178 167 1352 676 6873 1316 2382 1956
2ffff6f 437690 39905 126042 252084 66478 135175 144308 76052 39569 46057 36077 5740 227455 118358 22960 430648 18522 9261 77958 28168 14084 274013 172270
4000c6ffbb7f 48389 14328 26984 14328 63459 50624 27652 19960 35556 18816 9980 5863 29870 15070 5863 26796 16742 46890 40756 20378 57078 64770 1672 1672 1672 5016
3dbfdfd 1319 318 212 106 159 212 106 281 551 739 53 78 505 418 331 275 341 264 197 119 209 1319
3bfffff 311355 15208 30416 163938 101752 50876 266301 79132 39566 192452 19783 263003 16521 50917 150838 94392 101834 109276 256498 68203 30332 122554 135832 15166 414461
400022fefbfd 393718 167895 395686 335790 253736 135912 29931 49872 167080 80424 24936 47268 80482 98073 189072 158950 91538 486991 209404 104702 241230 327270 24126 24126
888100376fffd 4203013 1273144 3281246 2358588 701863 1106812 1403726 1416038 889660 1663730 1713259 55772 828887 1704214 2054542 1845474 2391841 2217170 1754676 2305678 1597669 3366700 1522190 187700 444830 889660
4000b6ffdf7f 1019730 481058 497431 545293 513187 518863 632560 217352 446630 309486 61132 108676 505926 497431 449569 577399 515389 413044 837440 418720 148010 564074 424396 457127 7558 15116 3779 483580
3fd79bd 10309 3899 7798 3899 9598 36742 16282 6010 4222 5162 9046 12850 6465 12690 3404 12930 6465 13656 3081 13010
2f597fe 331 662 1948 11664 3896 1948 9870 7792 2686 1476 2008 2003 3379 6337 1585 6340 3170 15124 6343
8800406fcfbff 318384 39759 73168 36584 18292 52616 18292 163789 133636 73406 70469 61420 33662 114017 137296 34324 111173 34324 147348 76849 207072 163750 6350 3175 3175 6350
3fbffbf 51074 8684 17368 39620 19810 19154 61872 34736 32836 4643 12725 17368 22138 15238 49290 13144 12488 26288 3286 44276 22138 61273 11069 39262
2feff5f 72156 9167 18334 28760 14380 39186 36668 26988 6863 9186 13764 8238 13961 40790 3208 20796 802 3208 32952 16476 86995 48026
8800427fdfbff 6503918 2701226 2899720 2045342 5434568 6916544 3458272 27032642 11747478 7487570 6916544 4830934 671942 961654 4671828 6441866 11892912 9131492 2549966 12285474 7185542 15423360 1995076 14763646 2502732 1251366 625683 1459927 2919854
3fbbdfd 2829 1841 13936 6968 26031 3484 35007 3682 19391 9622 5308 13822 9152 18304 20083 6864 4576 27896 5406 1660 2703 17633
3ddbddd 83 7108 3840 1426 37548 18774 74472 71256 3424 14216 17807 10616 21232 20794 42464 28354 15120 9008 30972 35780
2f697bf 7310 1183 2366 4732 8196 26832 12623 16392 17795 4026 5011 6127 1268 2536 3159 14832 5590 44558 28396
2f757ff 1928 866 1732 3464 1732 8635 1784 1665 5144 2690 1916 1286 1062 2124 4248 531 5841 2124 1062 10812 5038
400026fffbaf 691502 129865 223290 391920 120755 93425 341448 265971 290432 170724 13022 249839 335216 106748 62484 211929 89814 157269 316138 158069 475056 543748 36440 18220 54660
3df7fe9 153 174 1055 268 134 318 67 398 628 67 40 113 372 416 93 328 227 268 164 186 1055
35bb1d5 22 138 872 218 323 436 276 210 50 100 200 318 71 830 42 464
37efffd 20614 10215 12588 6294 36005 14961 27904 13952 45880 6976 45593 20430 28202 18058 15431 13914 15797 47757 12804 35416 9316 3201 61516
2ff37ff 187 46 92 184 1043 368 494 46 196 199 214 60 141 564 13 282 98 1092 46 23 632 238
2aff7bf 33887 5763 11526 23052 385 11832 11526 18671 14290 5528 6994 459 16167 11498 1836 34193 612 306 9305 47794 21284
3fbfdbf 125165 20614 41228 79346 39673 14972 117464 82456 20614 70594 20614 28819 15110 118260 31536 6835 63072 7884 57638 28819 87677 28819 158271
3ddbfff 10149 102 4986 1374 687 8979 8739 3826 9552 1913 16104 9972 369 1755 7020 14040 3510 7488 7956 8892 3744 3510 18837
3bb5aff 42550 3585 7170 25436 12718 6359 45644 23344 116638 72822 8322 38965 25074 50148 11979 61331 31963 38852 27556 78720
88010037bbfff 130566 16752 60566 83452 41726 118600 20863 139043 97808 46648 87776 82636 11410 25950 112702 124964 93070 87592 62482 75224 107584 77116 171162 69972 23324 46648
400027ffdfff 10170 4049 5571 7627 6623 8209 4497 1554 5362 6034 3853 1592 2681 5085 3563 3515 8631 5037 2863 15398 5704 2852 7377 1426 6371 2527 988 3515
8800027ffd7ff 95942 20572 33616 55940 38248 19124 9562 110123 48396 53614 32164 22316 38698 44200 11292 73632 37160 44993 18408 67814 35789 100544 1327 65760 7528 3764 3764 7528
3efffff 64384 5117 10234 50460 75846 36664 126660 18332 101232 11306 25230 55655 25230 21522 62253 48528 43044 37560 99162 30912 18780 145890 21522 10761 66416
3fffd7f 497 74 148 296 772 386 1371 1248 230 460 230 194 357 128 520 912 447 187 187 228 260 786 260 1246
3bddadf 7453 188 376 3750 1875 7453 22669 53119 41588 47 14333 7068 11138 5606 3722 15208 24613 9371 7604 39855
804100377ff7d 197825 31018 39696 302830 42607 489732 588304 89732 136904 216924 10640 112142 174213 57512 293848 217616 224391 212498 108808 213944 129312 401928 67020 22340 44680
400027ffdfff 22288 10272 12520 13364 16060 11676 15272 1852 6520 13338 6775 2885 3260 7520 12520 11676 10668 9660 10668 27792 11512 4362 15167 2181 12356 8024 3652 11676
400126fffb7f 42776 9273 16266 29112 19116 10698 40032 25032 28953 21384 12516 1944 20082 13757 11196 6738 22932 1944 5700 37080 10797 58884 64104 2280 1140 2280 5700
2f777ff 2106 682 1364 2728 1531 6828 334 2774 3350 1946 997 1260 872 552 3488 603 1206 974 3850 1154 8989 4212
400026fffbdf 1375781 166887 330714 656838 289981 823090 575372 257616 346815 361386 64404 57651 470281 684022 235194 210535 179756 142818 575862 670846 335423 578468 1108028 3060 1530 4590
400026fffbff 529550 125646 212404 366476 58332 303116 219067 147954 239102 230711 229574 73228 342 227994 214456 59700 71626 5776 64979 432000 364576 155383 449432 688896 38888 19444 58332
8080203feceff 2505 285 570 1140 180 1452 726 2328 2604 1234 1326 1080 1140 2100 1608 1386 96 1296 804 1140 630 3070 180 60 120
2fcc7ff 4144 848 1696 3646 424 2724 1362 9633 5448 3096 1184 1092 2458 4652 2663 956 3824 1912 11640 5008
3afff79 29337 106220 116120 58060 170268 126020 86548 29030 86006 26555 13229 52788 52916 53044 106088 46796 40676 28308 274842 26458 139019
3ef1ef0 1592 2220 1110 2848 3660 1148 555 631 600 1200 2400 1050 900 600 600 3895 2519
3fedfff 53242 7709 15418 30836 52022 26011 164702 73208 34956 3823 40078 35780 8430 18287 27246 30750 97705 10236 40944 20472 74499 10236 51138 164702
3ddbef1 14 7612 1616 1464 358 179 2588 4168 366 558 544 3820 2176 532 922 1221 266 1088 7238
3bffeff 479713 2880 125744 81232 40616 281328 36720 45206 49796 18360 279722 39115 24525 192592 139732 86872 92304 61536 106412 53206 81440 129848 69866 442099
500027ffffbf 1712328 530360 765616 714800 906204 345920 345920 373776 503306 148553 327699 186888 153406 687706 635960 354868 361874 1268078 361874 361874 701412 350706 628789 175353 819470 295104 147552 221328 221328
3dffdef 35088 4901 9802 19604 4120 3484 1742 2012 4475 8658 5772 960 18984 10243 3840 34004 3004 2168 1773 2044 1084 1502 20052
8800027ffffff 332 150 200 26 172 62 82 38 174 128 7 149 62 20 130 132 122 36 194 18 234 158 104 115 85 234 100 50 50 100
440426fefbf7 428180 146689 206186 88605 448516 177210 71030 237988 157839 159001 101828 21542 190675 156466 137346 110296 112269 361922 260552 135270 362108 374626 87192 33608 9988 43596 87192
828000777fdff 569683 193749 205953 230361 145553 121030 45208 22604 323694 279478 157892 2304 13481 272663 271335 235469 342131 261838 200436 100654 56438 191434 351630 181545 8169 52346 121030
24bbdf1 311 1911 356 1029 712 576 123 13 848 752 441 882 588 424 1288 1504
37c9fbf 3609 431 862 4040 5216 9292 45158 1475 9864 23812 2466 14113 6670 4084 8168 9666 12473 16778 40226 22273
35fbdd5 67 990 6623 1118 559 1920 3296 1882 1980 1779 722 1444 2339 1128 812 2173 564 3782 3692
3fdbdff 263099 43266 86532 198422 572402 655507 2411544 738612 1415812 420080 184653 1206216 62421 307612 124842 184623 311318 1260096 630048 2049368 315024 2335569 615224
3fe7dff 16862 1713 4736 6992 8644 26392 10296 16644 6896 5148 13196 9472 5922 10537 15152 9236 11832 5616 18260 2808 13704 12856 21068
3dff7ff 37381 4483 8966 35875 22074 6767 960 43730 480 240 21109 13294 1289 6119 32210 1419 2578 13787 24996 22938 11552 9317 12272 56882
3bffbef 696 87 174 348 1872 530 4996 1324 9742 9462 886 676 609 676 1352 2048 2682 2328 2608 5278 1816 1304 8740
27fbad6 20 40 304 142 146 274 150 10 49 91 241 49 52 46 1 150 23 384
2bf8ef8 3116 8251 29268 13386 18370 7472 6693 14634 1878 1762 3151 302 15802 1208 33588 33743 9756
3bfbaff 114 114 228 456 228 3422 1825 1832 5129 2495 114 1046 1046 2092 639 463 1179 266 3031 656 133 5406
3efb6ff 4125 24 48 96 531 4738 2369 8986 8945 1014 24 1259 5360 2518 965 2012 5339 734 503 9944 1214 1052
3fcdfdf 5440 680 1360 5750 2720 20048 10654 5327 36949 1260 5667 6007 370 4390 1790 3580 7160 22067 2395 6000 39949 14161
8000027bffbdf 1131240 65327 86150 105544 166584 245589 2495088 1247544 4617186 4744587 316020 413014 652899 44504 1718812 870532 1120408 857683 1349270 2631784 611412 365141 4585400 44504 22252 66756
3fffdef 71716 13033 26066 52132 53660 271356 107320 162508 53660 53660 32548 3368 40910 14405 13472 30272 48444 18436 120544 60272 246304 30136 192644 78452
3bdaaf1 1611 14954 3562 7124 5401 20472 3678 2971 1360 9164 2380 3928 5476 9595 2222 2738 16968
3bffefd 7610 2700 1244 2879 15064 4514 8816 2568 2257 5400 311 364 1634 2912 4190 1417 1378 5200 2600 10618 11727 1456 9867
26dbfff 11345 1451 2902 449 32135 6824 1872 11288 4474 22636 1008 20704 1844 9384 20298 9384 18768 9384 17238 3264 31212
3bbffdf 10272 1309 2618 5236 1000 2290 5224 2612 10272 1306 8158 1962 802 5939 3826 1604 11076 2114 4228 6852 2114 2114 11590
37effff 30402 2557 11265 36506 22530 14658 12456 33988 12990 54755 6478 55520 13647 20598 27845 14447 41196 35092 21550 8008 45004 12777 4004 77231
8001202fef7fd 3319513 862838 3213956 1827130 334747 91742 234474 209880 166702 1047166 212566 440081 712900 2082402 880162 985719 905990 1242854 123524 616072 264392 3266618 61762 123524 185286
3bfffff 1066232 169110 338220 676440 286648 404186 470152 1044356 522178 2040956 261089 1618560 263864 32832 582364 281926 131328 1131896 234774 657170 1079566 1496784 400470 539783 2593098
2f797f0 2499 942 1807 1884 1269 731 520 196 235 865 111 581 1149 1384 692 3212 1619
2ffffff 562098 91042 182084 364168 45521 120717 402934 241434 300784 139516 33535 124780 75196 6842 241078 223136 27368 501781 74001 3022 205194 235224 117612 591447 457104
ac00102f7bbff 16454 3037 6074 3037 32420 12148 44036 15756 15386 11194 10928 5730 4407 9010 15966 4407 17628 22800 27190 15558 27284 31950 8222 318 2148 1778 3978
3effeff 895987 80278 160556 243294 362444 495734 247867 616732 629024 78165 669662 80893 92767 594706 371068 147430 294860 404186 182751 218072 141284 831333 185534 1096645
3df9dfe 2088 4176 13619 68718 109616 180184 90092 177356 250752 33725 27926 35532 32353 29174 129412 112032 53942 78710 28008 312297 146792
8c014677efefd 10837200 4633847 9831244 8812114 6635168 4064450 1041613 1523458 2826108 3134686 55202 2203196 3807772 3870333 5590416 5564208 3781034 13524405 3867540 3236420 1846000 6103766 303720 303720 151860 75930 1846000 1997860 227790 455580
ac40126f7dbff 5541828 2820636 3354966 3057880 4176442 4611688 16510168 6954906 6728162 4256822 4836696 2228932 1652532 3354966 3652052 1939318 5977960 8188990 10466114 6368206 10246196 13232792 2286306 1143153 1823284 222593 445186 1379926 890372 2314666
200282f77fbf 167510 40275 80550 161100 81684 444949 315396 172596 181824 89356 112058 86298 20058 107177 80232 239562 45739 189760 321672 74538 400140 454718 2268 1134 3402
8100043ddfffd 31551 7554 15108 15108 33666 71667 15994 105810 7997 116538 51462 3777 28116 31551 20562 56232 50682 46824 51792 40482 23412 34986 91593 20610 6870 13740
200246fdfbbf 245589 82191 103361 145701 492484 263762 301392 201128 242735 207888 100564 47627 115771 61021 251529 122894 235214 79380 325736 89883 471828 585912 61021 27640 13820 102481
2abf7af 48824 7783 15566 31132 13440 19097 22628 14124 14808 10519 2387 8766 29888 9548 53598 51010 5195 27139 10390
3ffb377 7129 12502 25004 154883 88044 14076 33730 42456 16865 2803 35466 91610 2803 5606 156984 20630 10024 5012 33148 2506 28097
3dbbfff 164965 308804 617608 79520 4404342 361208 205616 102808 609320 51404 1624424 2191782 97081 270909 1083636 2167272 615346 1118592 1153548 139824 279648 541818 3448289
3bbfafd 92316 27729 63699 29353 82525 57803 160359 264822 262915 35082 12993 118000 10948 69113 127278 158452 91928 114743 102208 45964 224976
88010036ffffd 64507 19756 58289 39512 14517 10633 33456 12492 17548 40300 22883 37 16753 27874 33630 729 33506 40453 38657 24608 38626 28087 51007 26322 8774 17548
200227ffdfbf 58882 26243 31316 37850 34376 42599 21876 34296 32410 7207 13208 17148 29441 24368 24782 41324 26153 45358 24912 29472 14736 53659 7368 35838 21170 3612 1806 26588
2fbbbf7 293 426 852 2929 426 293 1970 598 830 808 166 367 500 1327 250 367 734 1670 802 968 2606
3fedbdf 19248 3820 8907 17814 16380 65564 32760 8952 6376 12033 2238 1434 12727 19248 23931 6005 24020 29130 14565 27820 972 34240
2ff7fdf 13513 2610 5220 10440 47168 13097 20880 26053 12424 9326 5082 7936 1658 9245 6632 13264 3316 26853 13516 22178 11089 35158 30840
3ffbd7f 4270 2746 5492 7588 12956 1870 19150 18324 5167 13780 5167 4320 8640 17280 9216 9792 8890 2054 4608 4320 4645 4320 18425
3debdf7 1797 1586 3172 10887 2175 7714 3182 3688 18413 10762 1126 1543 6172 1543 13087 4942 6798 7424 1761 3086 18146
802100377bf7f 41560 10708 8592 88077 91136 45568 244804 175031 38684 72860 75604 1127 51648 104000 111469 100406 98830 80836 50203 90472 58060 147827 38472 12824 25648
240027ffffdf 125526 56983 72124 77132 104138 21998 134725 100350 98294 8085 84365 50175 66 37799 72520 67380 50258 51858 80540 71951 116820 58410 135399 29205 161689 41842 20921 4353 58410
a800126f7dbff 52550 17008 27784 46220 27784 17008 57464 43006 44720 39837 31398 18730 26275 15499 9348 20413 26275 49434 62462 34861 91576 87366 6232 3116 6232 4160 3100 8320
8040007fffeff 29072 2089 12450 13812 39930 41488 20744 74040 52364 34534 28263 1374 16588 26983 8316 44264 30580 32120 35178 10818 12502 16060 26290 15917 74544 8316 2772 5544
2feffff 114387 22359 44718 33578 16789 56532 22438 89436 47696 39455 16345 17847 23848 14680 56066 21282 32821 6922 6406 58720 77348 14826 160381 95976
3effef8 2378 2896 7614 3613 5968 12332 4893 724 1448 1524 762 2286 3810 7620 2124 3967 4124 628 1905 9900 3216
3ff3ff9 28 220 110 635 440 176 242 15 249 88 69 28 140 358 27 108 292 146 227 73 476 397
2200206fdfbff 528249 183408 293656 83068 299916 197051 127626 394504 266424 312860 268812 133212 17765 290772 109464 96266 89667 414344 84534 437532 85554 662450 800438 73160 36580 83068 26672
8100027dfddff 72880 18158 17180 24792 29163 18852 78957 32146 114538 148630 58308 1343 38125 35733 9568 66682 85524 61000 69523 62796 30500 42909 112587 19136 9568 9568 19136
3ff7dff 651092 89426 178852 357704 465401 2523912 573098 886143 437713 410025 246952 975461 62060 499606 248240 496480 493354 820437 1036264 518132 1172897 259066 1252091 937152
8000043bffbff 250984 42657 85314 170628 394796 254838 554874 869458 434729 1135244 1184042 294183 368 208327 368 736 553300 416286 745418 765804 481575 546864 348310 1604391 86418 86418
2bf8ef8 1282 5676 2564 2413 1538 1794 1024 2715 573 1146 764 1911 3056 1528 3685 4201 2142
3ffbbf4 14205 112591 28410 47461 73466 36733 99344 99471 20087 18754 4549 84460 9377 37508 70467 65572 40469 37554 5876 16393 140789
3be9bef 27220 324 648 14420 7018 30575 51074 10665 66435 71573 13712 40020 30629 17441 34882 29744 21159 24877 14872 80040
c001003eef7fd 1671420 666427 1745000 1332854 994288 686252 487444 710614 656974 1709864 442646 542328 776702 709341 1145934 1011076 641980 603334 876218 176672 1640472 2979726 603334 330450 272884
8040027bffbf7 130755 44044 44044 21977 69452 197011 291352 145676 336456 385693 50816 30271 56440 44044 209172 38565 143732 204855 189580 142532 141332 77809 438944 44044 22022 22022 44044
8901003fefbfd 16824977 5564954 10894504 11129908 5739883 5887060 6514210 1085841 507627 4481701 1145956 2047669 6036740 6323346 5042944 9720767 6304908 3457498 16334521 3440207 1492530 1973917 7601574 1422759 305044 610088 507627
3dfadf8 3256 3086 3686 5832 2916 4286 8731 680 966 966 1932 3864 4816 2248 2564 2689 562 8954 2912
3fedbff 3821 564 1128 2256 1474 7053 2948 4768 2208 2942 2936 1104 1519 1738 3038 538 2003 2670 5538 1665 5846 241 8406
3ffb7df 85909 24602 49204 24602 191026 98408 54241 59278 70174 41940 29639 51599 40872 81744 43808 139280 35952 68081 62064 31032 103024 15516 56051
35fbf7f 20025 3529 7058 32321 14116 8207 3529 82073 16805 33192 46950 8298 9950 17786 17554 28560 25158 18018 43512 21756 10878 82931
160026ffdfdf 193588 109820 109820 113596 147538 108702 140262 119276 104326 26150 73800 59638 83768 109820 106044 79654 166860 45566 103194 147788 73894 197546 192382 84106 34795 25714 12857 80330
8a40183ff7fff 3589066 692791 1385582 2736548 1472122 9450221 5230784 2824616 2687680 3683468 989584 1111952 1309224 903670 1992605 3649296 3861308 675191 2943076 4916356 4473712 2271472 5719284 1204968 4552700 173080 86540 34616 17308 69232 138464
100027ffffef 4232099 1038486 1511228 2173840 289028 2132525 1806048 1817996 1745024 872226 485297 908998 117543 1425328 2216486 1318788 1225138 2490544 1225103 1648588 1697092 848546 2629770 424273 1745596 565744 282872 848616
8081107ffedff 98120 23454 36391 50487 21805 106830 94051 53009 256637 181537 79751 25874 60570 22295 102235 123979 101694 103961 103165 8469 71360 45997 72971 159502 22295 11967 23934 14489 43707
3ffbdf9 38837 58231 245284 116462 155250 65216 72201 92235 29220 77674 70493 31656 63312 56131 35954 83538 111672 55836 103204 27918 169910 140986
3cfbfff 571873 88818 177636 1132917 677356 782839 343943 510250 325374 162687 1749598 140498 343144 67089 415966 83053 134178 353941 748879 1143817 443094 1772376 1844540
8000007ffdfff 2344386 300410 468586 804938 476138 858122 1742176 2480212 1240106 2195599 620053 3218248 519632 632986 1543224 132234 1133738 2003008 2595026 1397484 1824946 174893 1471991 698742 3660334 132234 132234
8800143ff7bff 100253 20705 41410 82820 228582 127949 182570 117907 120521 136715 93469 51490 24281 55267 97124 76 86253 39070 171413 176237 96889 282198 18949 256634 37691 14932 17541 35082
3fff7ef 1051804 163421 326842 653684 255564 387728 448614 280720 305876 262788 76962 34522 577685 276176 138088 858000 262848 192444 302258 387608 180240 441056 90120 472958
ad000c6ffbbff 38323761 14402685 27140596 14402685 57716759 50434990 27615288 24588214 20543276 21692342 16113832 7983886 5358774 20227076 19392998 5358774 25281298 25887020 41917202 42767216 22589134 57602948 54575874 1664774 1664774 1664774 516654 688872 1033308 1377744 1377744
3bffdfd 499069 120832 96028 82924 110024 139640 69820 208444 169256 303000 24007 36869 169088 172280 175472 118272 150404 128528 108176 98080 45756 86140 533979
3ff7fff 534650 12005 24010 270928 236758 227351 447512 435888 217944 558701 108972 424264 94344 111454 411191 222908 445816 480441 254852 286796 335328 66853 123362 143398 710928
2fff7fd 19027 8438 18936 16876 14725 10514 12590 8304 7239 3964 2076 1747 1442 7400 4104 6988 11001 9254 14396 15014 7507 27014 16822
88010037fffff 11579148 2635927 5271854 11184495 10543708 9508268 5782502 6293150 5568400 3768544 7004680 7073550 316862 3285180 4663483 7564918 923227 6570360 7888240 9543126 8984270 7321848 9313740 6541142 13931554 5652816 1884272 3768544
ac805f7ffd7ff 28520 14260 14260 14260 14260 14260 14652 13422 10570 12192 7932 4474 14260 14260 14260 14260 14260 13868 15882 16274 8948 20124 2032 14634 14196 264 856 89 242 220 121 1095 2190 2437 6086 4180
36dfeff 1729 131 262 976 488 244 1729 488 2310 71 83 223 95 23 1480 740 1300 185 1637 185 358 2731
8000027b7ffff 11693 2376 4172 7474 3545 4424 2212 1106 12292 2212 1106 12292 3516 263 6241 3393 1922 11929 3192 10388 798 10388 798 19108 580 290 870
8002426ffdfff 174448 19969 35806 65414 30768 15384 7692 347727 65414 35806 19969 174448 27105 51063 107548 6198 100060 171196 143824 25015 6198 107548 51063 250237 4132 2066 2066 4132 12396
3efffdf 18466 1076 2152 9992 4996 19364 2498 5819 2498 1249 4606 1518 2748 6086 8556 5496 2436 14680 2748 1537 1218 3357 1218 24154
31ff3dd 3330 546 1718 848 3209 424 424 212 106 369 1257 1158 850 542 1601 218 542 212 4068
3dbffff 1195 172 344 688 344 172 1264 172 9 1793 86 1677 181 235 1100 312 624 936 156 1396 234 663 468 1973
31ff5df 1222 122 244 668 260 1169 106 53 53 114 122 542 436 308 180 615 114 175 53 1466
3e6dfff 211403 30984 61968 123936 36469 41954 20977 148754 131176 65588 32794 239792 22560 87878 92541 211403 127777 18952 52703 149557 4738 422806
8000203bedfff 361058 50597 101194 202388 85320 61708 49902 557041 132544 66272 33136 347357 75896 159728 150733 319456 331289 143606 70340 178776 269527 44694 456264 38096 38096
237615d 60 7 30 49 177 68 15 52 30 60 68 20 30 116
377f5df 151508 7992 15984 76753 50902 271876 50102 25051 100204 1998 25328 113746 4442 56527 108612 112362 22560 61255 13898 31476 202164
3d7ffff 757412 53256 106512 407036 232592 116296 819468 58148 29074 302253 29074 346707 56660 102856 320180 281120 217412 153704 549468 135812 137367 248172 205273 963124
27ff7df 15288 1260 2520 7959 4166 26670 746 373 6362 1492 630 2096 10788 1144 5465 9786 11072 1646 1018 4919 52 19480
377615d 12 1 6 11 37 16 3 10 6 12 14 4 6 2 2 24
377f5df 9026 804 1608 4714 2572 10762 860 430 1720 402 1016 4379 2827 2566 2305 5885 712 430 860 860 11058
3f69fdf 16371 1160 2320 4640 580 63295 19240 33840 16920 8460 63875 3805 15211 8700 43313 10022 17400 24778 26287 4350 84445
35fffbd 30920 3362 6724 37566 15160 74250 7580 14897 7580 14897 7580 7256 30920 3894 14512 25130 27128 23868 8094 12565 12565 54584
3fedfff 620938 110886 221772 443544 266150 133075 929564 532300 248232 124116 47834 417968 78496 206668 303384 620938 375601 200050 400100 247768 95436 370134 123884 1230912
8002483ff7fff 308770 21650 68980 137960 124710 139778 83746 51111 230758 83746 51111 371086 53000 34890 226550 139560 232930 183882 18476 140605 39042 158804 140605 39042 372020 9238 18476 18476 46190
4000242df7fff 1775909 134090 268180 536360 1148789 596944 313505 3342166 494664 247332 1629325 347285 249518 192547 1449272 770188 1525343 1616447 1072219 370061 989156 392837 2705997 15033 30066 45099
35f73ff 20649 1609 3218 6436 16988 8494 4247 35140 4247 14375 4378 2067 16973 8268 16536 16099 10660 4134 8918 4247 31879
8000242dfffff 3247100 225849 451698 903396 1479648 1195352 783862 4432568 704996 352498 1916324 626130 278186 406456 2479511 135284 1625824 2371620 2225840 1202416 592822 1263222 300604 3994008 186186 372372 558558
37f7efd 18963 2868 5736 12652 15296 7648 32538 17940 423 846 3824 3474 18357 8160 16320 14283 7341 3266 3256 6512 4525 33240
80000a7ffdfff 18134796 3013749 5222800 9238553 7253197 38441660 11090296 13139345 6964196 3482098 1741049 28185265 2052050 5813129 10112616 1207047 11223909 3676384 19704268 21271061 13745940 1597674 21410057 3436485 34760484 804698 402349 3416098 4623145
3ef7fff 2889 406 812 1624 1834 2002 2044 1022 5593 1022 9433 2086 1204 237 2246 1189 2378 2510 1920 2651 3840 2651 8094 4255
3f7f3ff 68250 8593 17186 49912 67033 54555 168308 84154 42077 282061 31574 7770 47036 4851 15540 26229 44407 69654 181385 26903 69654 291460 88814
8100027ffdfdf 300348 147855 172320 177109 226341 155914 200139 179028 89514 44757 413777 68956 103563 172320 167531 127877 265332 124658 204911 151940 36210 294825 37985 488906 123390 44141 104772 62759
8100483bf7fff 3634431 315980 631960 1263920 1457853 2981096 1598040 852766 5647794 799020 399510 2427519 822308 381143 2937308 1524572 2941652 2731012 1623352 2650161 629007 1622171 405838 5385981 53746 107492 53746 107492
4000903fffbff 19196702 2054165 4108330 8216660 7500514 7942619 10901476 6250916 3658910 19168045 2592006 4998392 1067290 15080173 995074 4269160 7543246 11993251 2834216 8607984 7659590 308465 2484012 4653218 29093056 533452 1066904 1600356
80004833f7dff 4891458 214672 1027516 2055032 1838395 2887238 1934500 1294504 4064795 1011344 728184 866548 519918 3558696 2079672 3581191 2294670 978236 2118336 328227 1739528 5615712 327254 654508 981762
3bf7fff 288407 2448 75111 150222 432224 216112 191164 1080395 166216 83108 249333 332432 109280 70215 285959 140430 280860 275761 215400 290370 107700 140430 880620 688707
37f77ff 92724 8294 16588 33176 70463 71927 37100 161284 2273 1068 77937 29252 8024 76406 32096 64192 51978 24072 16048 32086 40100 112296 144788
8000403feddff 2346480 188663 377326 754652 477750 1619009 2073237 1139416 4153291 2321870 284854 561242 515777 1642040 1031554 1857513 1867391 943832 650515 471916 235958 2842682 4238612 205595 205595
8000403bf7fff 781102 56124 141321 282642 258785 464436 331008 234928 914830 117464 58732 376351 95428 87662 608243 350648 562448 377805 340302 393248 85200 219307 98312 989976 138848 138848
36655ff 14180 1440 2880 5760 14151 14880 7440 32998 15609 64946 4080 12740 10455 8170 19169 30168 60336 37326
37fffff 81216 12981 25962 51924 41562 41085 81216 40608 20304 81951 20304 39396 22632 14126 68235 14126 28252 42378 81235 33466 38680 39700 16733 13878 170332
37ffbff 110472 15703 31406 62812 59024 39216 110472 55236 19408 172024 9704 15152 2952 53930 37887 11808 30812 83468 23616 35424 94868 5904 100364 219596
37e55ff 13691 1701 3402 6804 5964 11739 10248 5124 17514 8757 3360 11990 11296 10602 583 6458 2714 3229 10606 30826
c001203fff7ff 8621362 644612 1289224 2578448 2889919 3532119 3455078 2340805 3313734 2517452 4964967 824971 689966 5516196 1770588 2759864 2872293 2892719 1667734 1436189 1721170 2226914 220601 3732878 9465579 860585 1721170 1704908 876847
8000027ffdfff 4236 2016 2199 2418 2286 2409 2472 2379 2472 1236 618 6901 555 2118 1935 1980 2550 2163 2610 3267 2988 1021 4515 747 6303 1833 147 1980
20bb57c 1 2 11 8 2 6 6 3 2 1 4 7 16 9
3fbbfff 1628 64 128 256 972 486 2058 486 2138 1458 486 793 358 500 2064 1000 540 1032 80 1032 3858 270 135 800
3ff7dff 1103 112 224 448 224 1884 224 112 1181 896 448 224 142 849 568 703 389 433 920 284 1328 228 114 1122
a00043ff7d7f 1540568 280668 561336 1122672 5896036 1966584 1482289 1612691 1443392 741760 360848 340060 919840 1360240 2192264 804848 5126937 694772 3400831 440304 185836 220152 1322760 278760 249456 29304
3ef7fdf 876 234 468 936 4632 1275 1872 1537 698 349 2079 1396 264 378 1056 2112 528 2739 5401 398 796 536 2144
1000403effbff 208278 24751 49502 99004 53238 443989 106476 63559 164207 171668 71708 26619 19198 101182 101543 38396 183166 105681 101904 155495 476203 50952 25476 123803 20642 20642
1001403fedfff 55050 3704 7408 14816 7408 73177 29632 17220 151456 29446 15394 24472 14504 18364 32982 56587 9182 36728 70428 31888 124814 17162 9783 35769 4808 2404 7212
1001403fdffff 26129888 702212 1404424 2808848 46157168 5617696 10533180 7077158 33673899 3278554 6924398 10074137 5642852 7224720 10837080 7365876 28898880 14449440 12664972 9471354 8081551 37762410 5427202 3618885 14222044 3621136 1810568 5431704
3bfffdf 14804 2245 4490 8980 54402 14723 17960 18952 129190 38762 75944 4738 8290 12435 8166 16828 25490 8414 32117 8166 72920 36460 18230 137674
3ffd7df 112 50 100 200 876 244 400 506 250 100 200 90 28 88 148 44 488 396 198 99 955 99 405
3fffdff 43636 5838 11676 23352 126572 22180 34562 24524 53008 182549 106016 6131 13556 37798 13556 27112 40668 13556 93650 48484 56968 65452 7121 28484 193639
3fffffd 233 38 122 80 48 208 24 12 64 16 58 12 23 156 16 46 76 28 42 14 52 14 14 136 298
8a010437dfbdf 1105516 173401 346802 693604 1601960 320373 1027074 840246 180164 720602 106800 315404 653173 594346 630808 468972 1175813 521970 667722 540384 360274 1187676 360134 180024 307136 52858 180164
1001403ffffff 1167953 185544 371088 742176 316399 447254 523420 352286 2292980 414762 265166 532353 262862 3217 588802 390390 12868 1174387 191978 652068 928702 541076 2206334 324882 163593 695946 181152 2304 183456
3fbffff 3780 603 1206 2684 1342 671 671 671 4176 382 1206 1911 1274 732 1985 2196 1464 732 732 3505 732 5056 732 366 2345
1000027f7ffff 2951585 910317 1345452 1978131 1445986 1744064 872032 436016 3793431 320280 872032 1595025 872032 190489 1659667 666294 1474729 2891254 1732604 2924264 433151 3836302 866302 433151 2028176 475182 237591 712773
201283ff7fff 61924 5066 10132 20264 11260 97184 11804 10978 16185 10414 10978 16185 10414 5612 51246 22448 44332 21400 70484 10942 5753 21938 10942 5753 21938 2256 564 564 3384
8100043ffffff 6989 1003 2006 4012 11816 1508 1252 8234 2006 1003 6989 6556 1830 2316 4208 538 8188 4248 1036 4706 2316 538 4208 2316 6100 14486 5008 996 4012
9200047ffffbf 25661 10983 12317 14985 42276 23318 13358 10654 5665 658 10654 5665 2611 12067 9649 20093 1976 11874 46206 6266 3462 32481 6266 3462 19781 9649 6652 14985 658 658
3bd7f99 15371 1952 24800 28189 3904 29976 16208 7616 976 3346 12025 11432 17688 12999 5294 20704 10352 5176 29976
3bb37ff 448 44 88 176 4440 88 44 1021 1242 2396 88 88 404 2440 192 573 404 742 4468 371 569
3bd3f99 6849 2788 41636 23632 7512 3756 5148 22908 1636 6849 24608 7884 9712 7120 12304 3028 6056 38304
8000083b7fffd 82856 16274 32548 18724 158576 9362 4681 48776 9362 4681 48776 40522 18788 82536 2194 38216 66632 39904 27437 16658 27437 16658 138678 7606 7606
88012077fefff 4500 445 592 886 7507 592 445 7902 1180 2940 7044 3085 1150 2905 298 4898 79 3700 2905 1150 2892 5558 4249 7334 298 298 3814 1470 2940
240027ffdfff 1518 673 868 868 740 880 18 96 504 268 388 504 268 759 564 868 996 600 962 300 150 826 300 150 1118 478 173 217 434
3afbdd0 888 196 469 98 255 207 222 76 76 152 228 225 298 596 103 76 505
3fddff0 22352 3143 944 11412 472 4244 9344 8488 2336 3216 3216 7960 1781 1750 604 16204 5224 2488 2612 17680
37f9ff0 2197 371 742 1284 371 275 1 1 550 348 556 213 504 452 252 1536 278 551 1102
1800027fffbff 5313590 581259 841466 1201354 1509328 2331402 1165701 7619385 3022640 1926129 2035307 377332 273618 937380 3842385 1576050 1440616 793914 4919739 740031 1650344 7897561 720308 360154 2772793 321052 160526 130836 350742
3fffd98 216 1660 360 296 649 734 523 160 108 268 320 372 256 192 384 768 34 215 160 1201
3ff9fb8 129 1919 405 1321 810 343 54 311 686 550 421 269 308 195 413 1652 302 257 537 1074
3ffbfff 150528 11511 23022 46044 65104 48156 295708 31208 73927 78871 39826 63376 32552 15840 123177 63360 58664 53968 107936 26984 180275 229411 22058 11029 67131
10004a7ffffff 131696 19186 29724 46476 47076 46476 29724 19186 131696 21160 23538 62569 23538 7804 36806 76548 44188 61484 44188 76548 36806 7804 115816 30742 15371 77940 8648 4324 4324 8648 25944
a000043fb7dff 21576 4274 8548 17096 90760 8840 4420 27428 584 26389 32464 26389 4820 12482 19280 35968 14384 8624 15216 10072 52693 10072 85157 1728 864 864
35bbe91 10 371 62 74 76 193 19 38 28 188 15 52 10 94 47 333
1100027efdfdf 42822 21688 24288 23850 31520 12532 13444 25064 8108 10988 18798 8108 14815 25407 24726 16180 32504 14356 13444 46616 8090 4045 41027 19088 5638 12194 12532
a040083fff7ff 11839 1667 3334 6636 6792 33760 3396 1698 7934 13488 10908 10908 896 4600 6468 1824 8272 10488 4072 6204 4104 4152 35308 4152 21820 96 32 32 32
37fffff 9224 1339 2678 5356 1488 11822 744 372 8769 2976 2232 9426 930 848 4002 4731 1696 10920 2510 1572 4095 2730 5460 2730 16062
90000a7fbefff 101185 15738 27430 48791 31072 64930 15536 7768 96149 52182 53575 33828 6177 43532 52138 18423 78864 34391 42635 22503 54968 53575 48979 91999 4046 2023 46113 7799 44383
1001483ff7fff 463552 36084 72168 144336 79696 741842 41730 22747 231772 161789 55204 110598 61804 43687 383781 174748 323148 179306 3764 129179 79846 606389 83610 45569 170295 15056 3764 7528 26348
2c00b0 2 1 4 1 2 4
7f3dff 307 52 104 208 2972 924 10726 5736 462 700 424 104 255 1020 2040 6128 510 1020 10190 1556
37f75ff 2833 226 452 2144 1072 3786 536 268 1813 2161 1859 515 2092 1030 2060 998 1030 1545 1030 1030 2151 3669
1000247fdfcff 2564763 218780 357732 635636 676064 504544 363280 827500 384132 699886 254968 169260 1266675 989876 756868 222016 444032 20188 413776 1492976 378434 189217 1143967 79828 111008 222016 412852
2fd3d9f 1543 49 98 420 10790 5184 774 2582 5115 105 1494 5752 826 2576 1782 182 494 2876 10678
3e30e10 17 5 4 8 8 1 3 2 4 1 15
3fd3dff 17629 1701 3402 13846 38660 80560 40280 20140 147274 42296 42611 6923 15928 56670 12884 50276 83300 6442 103488 17252 8626 100456
2fd3df9 6025 4352 33256 8348 4174 2087 15768 10880 17586 1088 6025 19748 68 5658 11725 3702 7336 9874 39428
3e7beff 53763 5208 10416 20832 13576 21944 210254 10972 76562 70488 120144 5486 929 47626 3716 29946 126888 50326 37208 63444 31722 227840
3ffddd0 313 172 227 86 55 52 87 20 20 40 95 106 172 10 237 41 72 20 159
2fecfd8 130 697 3078 520 760 1699 190 260 30 100 529 1196 524 838 480 419 2828 390
1000027ffffff 7059682 1933664 2355072 2441760 3646294 1555600 3047196 1523598 10286159 2302410 1523598 3346745 1523598 386650 1576652 4674972 3814984 2010526 4976728 3552692 2972162 2237707 9442866 1776346 888173 4234918 1512256 756128 2268384
2dfbe90 408 337 47 198 104 142 40 40 80 120 104 128 105 151 302 166
400027ffdfff 215512 22941 41442 76224 57236 28618 284948 79194 28618 67840 28618 23496 21831 36968 160043 6660 67276 119012 70042 253190 33638 16819 84659 4440 123771 4440 2220 6660
3ffffff 1907329 75162 150324 514990 465364 2199174 232682 116341 668338 415738 607964 1137151 153922 250141 321626 1260400 786222 312044 479522 144566 546269 150294 156022 1645088 393111 2199174
3fbb6f0 6510 2878 1439 7382 2565 3473 2283 268 1571 1839 2107 1698 3396 849 1975 11327 264 1236
3fbb7f0 2740 800 1228 614 3713 1656 1199 401 140 580 720 860 472 2386 353 1300 4419 360 761
3ffbfff 178680 14340 28680 57360 76578 64652 382190 32326 16163 57234 52726 103629 138816 18260 146080 73040 74662 76284 128450 24118 59331 5858 38142 259149 300000
8000a03ddffff 10378 1634 3268 6536 20886 16686 9977 72937 9977 43089 23568 18350 8576 6720 8484 6460 13960 14924 29848 21456 21456 75132 10248 37174 3268 3268 6536
8400127ffff7f 2691854 758751 1050268 1489436 1548608 1259728 3534864 256688 887612 515496 1928604 349293 253702 1067371 1079264 1625908 970848 1712960 562176 1488464 485424 242712 1389132 1557672 3835569 467234 143866 970848 236378 1345570
8000283cfffff 4900 657 1314 2628 1810 7178 4264 9820 2132 1066 5805 6535 1900 2498 4243 2498 4996 3862 2498 5988 3242 1497 4987 13700 992 2994 3986
2000027fbffff 3672860 896228 1253984 1700260 807708 1998778 403854 201927 1152751 1644671 756487 787762 380805 37458 1093330 2184316 957540 1266578 498672 785171 533199 1037143 3438301 613388 3212979 538472 269236 807708
2f81ff0 116 504 278 139 993 52 119 172 66 210 585 59 236 1111 238
8100027cfffdf 624087 271725 276147 263669 290836 125568 199088 62784 31392 181944 274368 106785 9621 255673 354371 327109 255744 467290 190656 102888 47664 158112 539265 267303 21322 163057 125568
8800243fdfcff 3333195 201663 403326 806652 1093119 905440 657524 1435370 441942 226360 239913 239800 1689199 1202533 959200 409608 715867 61979 760873 204804 102402 770704 2627535 204804 409608 103349 511063
8101243efffff 122613 5347 10694 21388 166845 16041 51596 116020 33462 24395 110160 69730 6750 23227 61107 42306 83534 15469 73189 113520 15328 61217 24548 82558 159038 937 61129 15328 25798 51596
3bd3fff 1797 323 646 1292 10136 3706 16744 8372 61498 29782 4186 2584 4245 1474 5896 11792 15007 35171 2948 61498 2948 8577
8100043ed7fff 21844 247 494 9732 18068 26646 14226 7113 20946 7113 46002 18970 4003 8540 13057 25416 21636 23748 9915 25056 9915 17574 40547 14598 4866 9732
2fd3fdd 436 520 1040 5736 12508 6254 3127 23603 1413 3992 1564 956 2784 5568 1756 7667 12550 499 19033 9380
a000843fd7bff 756972 139576 279152 560227 940560 561011 385735 615486 561795 1607538 841302 207810 191128 426268 762589 575695 615431 569454 801775 182618 960278 661408 1710520 389256 508104 337133 560227
8b60207efffff 8966057 3838514 3686984 3934114 3407817 2878668 2620542 5100760 1170582 852397 5320900 4109696 941708 290269 4837274 3990044 4600930 5040949 4679820 5318202 573406 3088705 1418992 3969372 9020776 3538306 1834616 451738 353286 903476 254834 534212 2875376
22f3bbf 93 14 28 56 552 161 308 32 4 16 23 79 316 22 109 116 610 35
3ef3bb1 84 1202 328 656 65 45 360 220 84 664 42 168 168 1217 69 138 108 302
3fbf3ef 28592 2367 4734 14296 96506 19519 27556 58236 5670 14559 4818 26351 9520 9636 47884 29103 7884 9752 102776 4876 2438 16997
a000447fffdff 21266 4852 6652 10252 59644 18978 6120 25458 113908 30145 44238 30145 5650 10764 3052 25652 12440 12826 27672 28658 32184 17143 67118 17143 111356 3052 1526 6678 5628 5628
3ff3f71 413 3798 204 408 7519 1472 1668 4070 417 413 1652 1320 622 1642 3638 425 1984 330 992 6951
9100207efdfff 447572 223959 212638 189996 218066 397 123204 401252 223522 64568 105434 129080 29522 198603 260290 235280 161926 278965 179236 121698 442044 113566 109500 268102 235280 22886 88572 64160 105434
9000203ef7fff 176066 19785 39570 79140 39570 382053 158280 387868 187110 36180 43150 118710 35990 33990 122291 135960 163256 55775 210592 148446 443716 95798 69474 224174 129450 86300 43150
35fbef1 101 1818 426 484 368 828 184 644 736 393 292 988 44 360 1002 50 410 410 1640
24000a7ffdfff 676280 184542 256060 342584 170672 611222 327451 145008 81007 156645 61611 152652 78143 209178 395584 169536 248820 57488 148135 743816 114571 97789 316045 113024 629891 113024 56512 13893 102422 81007
a000907f7ffff 710936 158994 226532 361608 528648 374373 1208608 309749 277437 938783 3082 496684 98393 102816 313218 227364 502720 416468 637865 428397 379889 98185 1127500 432164 1027241 91456 220098 245125 195071 361608
3efbef1 96 949 264 400 128 900 142 225 315 180 84 552 37 96 400 180 360 90 457 983
3ef37f1 16 200 53 10 96 48 24 214 12 16 112 8 27 32 55 117 18 72 216
4001027ffdfff 1050640 148149 216822 314430 247578 715956 357978 2685297 253002 200514 1029042 716580 307269 210510 771457 119214 381282 603612 1355250 368457 148026 526722 301806 1530144 1926777 79476 39738 148026 267240
9000243edffff 3092739 321052 642104 1284208 4772346 1793197 2490123 6097270 3083741 315045 1148981 2061397 483690 640415 1348232 1137392 2207308 2056049 3481267 2502005 6868171 1825493 1487237 4032324 775219 1896505 1522743 1148981
3bfbfbf 4817 820 1640 3280 38081 8337 15854 8268 48485 16536 33203 2067 5774 1777 19542 3711 9771 14828 6987 33596 16798 8399 60205
200247fff7bf 154586 52154 65538 92306 305474 140448 92116 109058 121046 48440 48440 24386 78046 38770 136314 28082 92936 190636 162120 78678 39339 221003 39339 99957 38770 44164 4764 87698
3ff7dff 13111 1431 2862 5724 43192 11448 697 20768 25423 94367 50846 5192 4672 7008 18688 9436 9344 25707 7891 27940 47989 6985 13970 95431
4001203fdf7ff 6353133 377468 754936 1509872 2087736 3080784 2155181 5992638 1384985 999887 3203913 864563 748247 3730924 2992988 1496494 2255052 2665737 146246 614789 1691289 512737 5196992 6713601 1229578 614789 1844367
8a010477fffbf 2540180 873349 1016503 1302811 4545263 1774925 914605 848769 789454 1639020 1025550 187280 354554 1312277 730195 2148411 384933 1539805 3686342 1510097 1025071 1381870 1085662 2298492 730195 830697 554488 931199 394727 789454
9000227efffff 59739 30576 35596 38799 38506 39599 36765 100496 55702 4849 27538 35672 7041 103 29060 25556 32805 39298 39547 55225 38954 113587 33246 30392 73105 25556 6837 17828 22683 27538
2e5b4f1 51 650 146 118 384 59 59 83 32 376 128 420 64 31 333
5e95df 597 135 270 540 483 2756 602 364 180 180 462 597 1194 482 1928 1444
23fe4ff 175 28 56 112 56 28 260 49 42 10 112 45 20 47 180 5 345 10 32
3f60e50 64 99 11 44 24 13 52 23 20 14 26 13 81
3fdbff0 1772 472 3180 883 2112 1913 646 417 795 628 628 1256 784 312 864 944 432 3874 392 2076
3edaef0 6464 1241 3192 826 3416 1652 1656 330 330 3232 1991 950 930 1660 6640 990 1394
3b7aff1 2565 19736 934 5226 4266 7196 7598 3598 13466 3507 942 12144 578 6080 16 7228 15478 3040 15572
3e73ff1 39 500 58 110 48 24 178 38 284 44 39 272 34 136 74 80 184 68 436
3dbffff 28144 7172 14344 28688 29232 10140 14616 181103 7308 3654 52704 105498 13361 13870 13914 20928 27740 55884 84028 26575 34978 14072 27942 176033
3f73bf1 36 1067 190 202 568 47 22 100 142 36 548 43 286 86 1005 48 10 24 288
3e509f8 70 3520 575 1020 2030 540 939 1690 1325 2936 444 888 451 960
25ed3ff 558 90 180 360 162 1139 324 176 292 81 73 246 222 558 221 198 1022 895 73
3d7bdd0 23 18 6 6 3 12 3 3 3 6 1 16 8 4 7 4 19
37fbff0 732 209 1050 418 4838 1196 1458 2758 469 416 416 832 732 623 370 2512 292 1256 628 5051
540027ffff5f 3625246 1223360 1574090 1836890 2147850 1336460 1962080 718924 934376 1158750 981040 84486 1109024 2081006 1649234 1694902 3939072 849796 2428380 112088 2326904 56044 4690 1163440 872630 436315 2345 1301910 4690
5f20ff 520 204 408 816 408 3791 2114 233 316 1264 2044 75 150 4161 484
100027ffff6f 6004615 1243928 1767024 2452800 523096 2728668 2248648 1125527 1244329 1926496 1124324 263922 1664557 3553040 2136936 1789300 2277340 915476 4350593 457738 2956334 108864 54432 1860923 720832 360416 1081248
37bfcfd 266 156 312 156 1624 78 1259 280 890 78 266 266 110 532 954 316 169 197 477 266 1546
3ed1ff0 560 50 514 100 54 984 217 246 388 280 230 234 206 412 103 620 1028
3c537f1 3 454 104 224 208 104 52 486 138 3 230 120 316 118 472 514
3fed97f 11262 1006 2012 4024 3188 1594 19468 15914 2499 5370 2430 7826 4860 9720 3294 8320 32 4160 3996 2663 19036
152071 1 8 2 4 1 4 2 8
3b5fff1 92 404 74 224 210 16 216 133 215 4 88 92 88 176 154 110 264 132 66 418
3f5b7f0 3384 1366 3832 2732 2080 1444 683 839 224 896 1120 898 2688 1344 4 5547 672 2967
3f7fdf9 8158 286 16098 3730 26323 7460 13611 48849 27222 1865 6396 8301 6539 12792 3805 10206 12387 15240 18093 1905 7620 50318
880100377fff1 428400 1215142 336948 987250 807547 474780 189066 176160 578676 50493 278460 428400 278460 556920 159656 578340 495231 600896 524932 337294 1005873 224484 74828 149656
11000267fdf7f 29138 11540 13653 16401 14007 11361 13775 13306 1554 7416 10214 6653 13372 13653 10905 18795 19047 11341 23002 1526 27926 9451 9427 1478 3635 7270
3fd33f9 110 186 93 275 83 669 496 48 124 110 254 48 484 48 96 824 48 24 148
3f5b3fd 1947 792 1584 21094 5136 2568 8394 11020 646 2755 4307 1568 12508 6646 1568 3136 20312 1568 784 3539
1fdb7ff 3190 767 1534 3068 18954 6473 6609 767 5570 3103 1937 1201 2760 337 10366 5183 591 18441 1954 977 11587 977
3772eff 4742 774 1548 3096 27454 8142 15510 1548 470 1304 1043 3968 15872 550 5986 31186 3748 1874 937 1510
3fffbff 51422 6474 12948 25896 12670 18866 386 55005 43224 5547 14836 10806 1206 21370 22372 4824 41534 25562 6738 4225 11408 81791 5704 2852 28494
800243fff9ff 934864 115792 231584 463168 3486193 894864 521064 2376533 1463728 603974 223716 380648 586708 148284 1226024 1035705 792768 180776 1029189 3956856 485900 179032 242950 1070640 31472 147264 178736
3f9bff1 41 2902 1410 705 2170 2417 403 152 2519 806 705 664 1492 967 498 1007 985 1970 1481 3756
400083fffbbf 36885 5533 11066 22132 22224 113404 32760 42200 36078 16387 10550 1440 13180 19612 2880 24920 42464 13584 66320 12460 112962 6230 3115 30052 2248 2248
77a4ff 690 554 1108 2216 1108 7951 5170 825 1010 874 738 2020 4386 437 10231 1010 936
100026ffffbf 194059 27186 44040 72582 3471 16854 24603 67416 32808 19659 55728 33708 8883 53046 115276 51030 35847 50834 28098 62861 28098 88364 14049 55728 10332 5166 15498
3dd3cbd 9 32 64 32 29 403 46 206 16 41 100 25 200 39 28 18 50 336
3ffbf90 3307 4885 2424 12872 4848 3218 6478 1248 1248 2496 2027 2496 224 2165 2272 4544 1136 11626 6550
3dbbff0 806 336 168 703 288 144 1084 240 672 168 168 336 134 275 260 660 280 1120 1040
3b7bff1 161 1849 192 96 425 384 2902 796 1595 96 305 144 932 307 418 583 1660 830 415 2902
3b5b7f8 870 4821 1740 870 4809 3480 1530 450 870 516 771 1032 3508 431 1724 7184 862 3412
3f7bdff 157 157 314 628 5675 1256 628 3050 3064 10686 6128 314 1349 1349 2698 431 3678 1808 3616 3554 452 1808 11314
880100375ffff 189964 13669 27338 54676 288080 109352 54676 193952 175604 86200 160892 150613 19474 90218 135327 115658 195964 180436 41160 125420 192010 139105 309192 129300 43100 86200
400027ffdfff 25020 6700 10296 15936 11168 14084 3504 3256 14084 2734 7042 10563 7042 11128 10296 4656 20704 11016 7836 20840 5508 23374 2754 1377 11940 3104 1552 4656
9000227ffdfff 52732 13546 21370 34157 27007 22685 20524 74264 37607 3513 12495 22890 6278 22084 22824 8583 41307 40378 25989 5736 27879 72251 20187 16341 45509 5722 2861 18363 14451 12495
3efb7fe 56 112 224 112 943 56 28 148 630 112 93 72 128 256 496 79 8 128 58 1052 128 109
2ff7bff 43543 3764 7528 15056 7528 82842 3764 1882 25792 6218 19695 28230 5364 34415 21456 37092 16766 2910 16092 10728 5820 31733 63466
80410837bffff 55673 5722 11444 13564 14504 33276 7252 3626 73468 26706 60244 31560 5996 7018 29181 16932 34216 37544 33993 26463 9386 42020 30334 75948 6120 21852 9324 18648
8240027ffffbf 647684 351564 458050 436862 543314 691392 340374 358081 172848 32754 415708 127640 5534 290586 245078 501374 341478 269548 831488 134774 67387 938690 187116 109935 653283 245078 122539 111621 223242 32754
9400127effd7f 975869 402993 400912 367912 322176 189926 548480 503860 227313 314987 90212 13908 364330 599712 489544 57676 305278 53276 338516 1008360 240764 191888 681388 405074 28838 57676 189926 158650 143012
3fff3ff 198444 13339 26678 53356 8470 234416 38922 58604 125952 4149 31488 22630 29867 139300 83828 19080 38160 9540 115536 37104 230181 18552 9276 40764
400026ffdfff 47444 5659 9674 16882 9316 2922 56634 16166 8616 7265 3486 11006 4308 8327 35102 2466 14188 22622 13430 56186 1644 33585 822 11006 1644 822 2466
1400027fbffff 997120 227843 317734 428540 182240 462716 364480 160010 249052 52071 124526 311021 124526 23210 282197 601822 299768 275492 228866 753356 196716 832715 98358 49179 360200 137952 68976 182240 24688
8080107fffeff 967098 145197 273362 529692 403760 304004 871579 152002 540324 783464 474233 59450 15972 387946 435015 80920 687568 579420 371107 41608 492274 241660 426764 268702 1475209 17032 148928 55320 110640
2ffbfff 153 1 2 4 1197 202 356 2549 712 1420 89 47 2 178 26 660 177 162 1408 81 704 352 2573 413
2fd3fff 222 32 64 128 1268 383 46 23 496 92 52 688 64 190 760 253 264 275 66 132 230 1388
36f77ff 4465 686 1372 2744 22804 1360 88833 680 340 15700 42524 1023 2085 1694 8340 16680 46124 4585 10680 4680 67884 19779
32f3dff 5 1 2 4 42 5 158 80 7 9 3 3 4 16 32 85 4 126 12 40
37df8f1 292 2616 664 332 819 1328 83 456 36 200 1424 728 32 91 182 182 364 2439
3b5bdf9 12236 7224 90104 22232 11116 3180 19219 1590 44464 4585 16408 4172 50064 25032 12159 8636 3166 12516 83797
3ed8ef0 2968 836 390 181 195 744 1672 216 1484 864 258 105 448 359 432 2820
335fbf9 785 164 3900 960 972 432 216 1128 1920 284 889 392 496 2400 1200 540 480 600 3764
3f5bbf1 1113 9824 2346 1904 952 476 2262 4692 476 1513 400 5252 2626 764 1604 582 1164 800 9340
3fedcbf 488 104 208 416 344 584 2548 736 1525 86 40 344 488 784 1080 100 244 588 392 187 2792
35fbbd0 460 284 972 568 243 393 500 52 52 104 156 200 296 592 1391 161 416
3fd9ea9 2324 556 1490 14542 9504 8459 2376 2980 3486 606 1946 3286 4298 3522 3758 1761 12596 6972
3ffbff0 3573 620 1093 6566 1566 783 5962 3132 1240 812 812 1624 325 1004 384 2879 1206 2028 1945 7780 3736
800103fedfff 1021180 84284 168568 337136 432092 366452 2217055 290796 500446 145398 255925 145398 779900 121090 815806 242180 484360 886891 247188 1286242 123594 61797 317722 2157760 10016 10016
8000043fedfff 1141580 148970 297940 899592 2071769 1728248 864124 9473559 961220 8466528 1058316 2116632 3165654 1144466 151856 3390173 2288932 4506928 4473275 856680 1713360 428340 4564508 8875614 70936 70936
8000243dff7ff 3670 558 1116 2232 12023 3714 2232 7225 1116 558 4358 4620 1370 2430 688 4104 2947 3490 1376 4325 2430 1370 4104 14788 750 750 1500
8000483ffffff 11049288 1300444 2600888 5201776 2968112 14360907 5571120 3794272 6480117 1897136 948568 3928220 5793720 970128 5172912 5546060 1940256 9375696 5658931 5919208 80192 6507437 40096 2979652 40096 21663904 365104 2017424 2382528
3efbff0 1196 196 466 139 60 233 1412 736 392 260 260 520 156 324 154 263 932 197 360 1404
8000083fffeff 16533 1059 2118 4236 2420 22201 4840 5831 1815 1210 12255 1118 2097 2855 11750 7160 2504 4629 1252 14343 626 313 3338 3613 21156 66 66
8000403bfffff 30133 4415 8830 17660 7890 113126 35320 22808 169852 11404 5702 55840 44346 5148 25718 5148 10296 99752 17660 46288 71984 39068 32142 17996 156126 10296 10296
2000027efdfff 4655094 560625 947866 1635656 1113280 556640 5984536 278320 139160 1751506 1827324 512718 517279 866003 3401850 260076 1471930 2337016 1618950 1028092 584254 5986104 173384 2752345 173384 86692 260076
3f73ff1 103 1274 96 2164 1350 675 4727 536 577 671 103 604 272 302 936 2815 301 1204 5027 609
8000027bdffff 29122438 9612971 10257782 7063324 18387396 6350477 16327264 8163632 69914928 4081816 2040908 22356688 17161380 2130374 3307227 23040026 21973736 26968609 20288296 27124352 14338648 13534692 6781088 61353956 8968160 4484080 13452240
800103fffffd 4757327 1261012 2522024 344599 1051861 4655464 1657260 1156600 121368 763430 474999 286721 218997 2707159 570159 875988 1181817 796793 1277528 449328 4213186 224664 112332 1229393 5195321 101863 101863
8000403bdfff1 1068966 1558086 227880 455760 339948 1791342 169974 84987 643410 378261 306098 345207 417661 1224392 384316 629274 650096 396160 395899 162524 1806987 224136 224136
337bfff 385 170 340 680 34277 8460 14862 21369 2256 76452 27876 564 16750 7315 7100 15060 3907 7530 19113 38226 68922 37268
8000043dfffff 50 7 14 28 182 44 112 56 28 128 28 206 57 18 43 18 36 62 68 88 144 44 78 44 297 12 12
3ffb7f8 181 894 535 250 2628 1314 657 5006 1070 32 213 64 223 253 442 576 1486 2719 144 4852 1531
c401242ff77ff 403503 81441 162882 325764 1068996 409371 311598 344895 317574 207801 690757 249156 50587 271475 202348 290678 492363 536390 606649 98028 403857 79099 1542264 242157 49014 98028 42990 100221 245988
8000403ffffff 348191 48308 96616 193232 87351 126394 156172 114888 548069 57444 28722 189770 136414 9333 163556 126994 37332 317779 116052 189980 190304 126501 21224 124084 58188 650244 73604 73604
152071 1 8 2 4 1 4 2 8
1ff26f1 12 278 76 152 26 57 38 12 148 6 48 24 278 12 3 104 4
152071 1 8 2 4 1 4 2 8
10c00b0 2 1 4 1 2 4
152071 1 8 2 4 1 4 2 8
3f69dff 8123 535 1070 2140 2520 4505 37728 12218 22296 4344 8896 5574 7588 1760 21694 11433 4688 39284 2344 1172 19986
200283ff7dff 2862264 245033 490066 980132 592453 4235701 554699 791243 1017840 850774 619029 344428 255132 2362099 1020528 1966195 861299 3563017 496501 299444 1005644 149722 74861 1529220 204774 102387 307161
3bf7ff1 953 1626 14 28 4085 56 3848 2156 1071 14 401 552 1604 780 788 1008 621 2428 1214 607 3848
3bf37f1 392 3708 417 834 9261 2628 5256 417 417 392 1568 1356 367 5452 235 1780 10081 890 1209
3bf3df1 928 6556 546 1092 17114 3076 3431 9286 273 928 3712 2772 1310 9304 1174 4652 1163 2326 14961
8000083ff7fff 1012466 84133 168266 336532 237570 1396363 126704 63352 865058 31676 15838 304970 332496 111686 816647 446744 754880 95777 320120 364388 117198 164834 240090 160060 1383000 138608 138608
88012436fffff 4871 360 720 1440 13472 2117 3111 13126 2554 5366 12288 6109 123 2243 3746 1478 6016 1530 5249 8291 5578 9964 7665 13897 763 985 6301 2683 5366
9240027ffdfbf 76284 35414 38548 37558 33808 38438 15660 26384 14740 1168 11566 6304 38142 35008 39538 41308 29178 50856 17860 10456 42864 5812 3490 21360 32280 2281 4977 25364 3052 1168
b00143ff7d7f 4976074 455508 911016 1822032 12016265 2986264 4925000 1460242 1657582 3463169 1657582 796172 3724394 3184688 1212069 6455276 2626918 1675249 3149207 1477909 3543887 1477909 7007056 460460 230230 197340 98670 394680
1080103fffbff 20032499 2710323 5420646 10841292 8298166 5582825 22944092 15296602 10105088 3069188 8911437 2526272 1232135 8898847 9655464 2464270 15848688 8644809 4130734 9695210 5564476 32601612 2782238 1391119 12828828 2150613 716871 1433742
3fba7f0 104 68 136 68 552 310 68 34 34 68 24 142 313 29 7 542 71 42
3e9bdf1 21 576 898 1796 898 790 11234 5878 566 449 428 940 2904 726 5808 726 1452 9224
82014036dffff 18291155 417184 834368 1668736 17179199 3337472 3685988 5059041 8618352 6083426 15086070 8311858 1800437 2531263 8031250 7311458 10125052 13531237 9163438 2750119 10366874 7755209 18807386 3860322 3854994 2571772 5143544
1240027ffdfdf 105944 53446 69830 70226 75708 5086 93280 79272 2240 39636 66458 39636 48558 41002 69434 64744 23996 111370 42968 28488 175256 14244 7122 73580 37062 18531 13841 27682 14070
1040127ffffff 6550 2009 2992 3590 2992 2009 9970 4026 4376 760 640 2592 1158 912 3629 1026 6042 4446 3629 912 4978 3344 7268 1672 836 4970 1026 513 1026 855 1710
8040127f7ffff 909512 300495 438984 499954 479050 320528 1004174 160264 80132 869728 567892 568763 3484 114002 495015 162006 834022 594972 612956 349884 391632 188292 660020 465015 1335144 162006 81003 162006 135005 270010
a100143fdffff 31460180 4870471 9740942 19481884 70832808 29002609 39668866 12285195 18248957 28400180 10236805 18283336 7979247 8723008 24279415 6412714 22066604 39245479 18165550 20428921 5721689 16357058 54994043 12015822 72081177 9370816 4685408 590343 12285195 1180686
2000143ff7fff 6053552 428655 857310 1714620 14403454 3234424 5747969 2527440 1263720 16011016 4762656 1738972 1665916 617495 5007402 2469980 1016361 9397309 207576 3673699 6750190 4323407 17585852 152492 9207941 194816 97408 292224
3ffff7f 4388 206 412 824 9904 1648 3090 11952 1701 2988 6594 412 1194 4182 1194 2388 1566 7170 4032 894 1788 447 5136 2016 12112
a000847fdfbff 226209 29481 48524 86610 163618 104983 108171 102960 82272 244921 150998 24943 33285 89265 84616 143578 134807 152281 61584 130208 32441 75232 130226 306167 10438 72314 61584 36165 108171
8100227ffdfff 29461 6761 9344 15833 13795 12234 12580 28850 6290 3145 34973 18740 2371 12498 14380 2855 22907 24376 22900 4820 9703 16400 5725 18351 39462 4178 2089 10227 2699 13795
37f79fd 20152 2216 4432 9720 48600 15008 26730 4860 5861 12150 2950 19418 7368 14736 10054 7368 3684 38720 1842 7703 35886
33d33ff 603 97 194 388 3424 1064 2031 1000 500 3618 444 506 2024 724 721 1210 2660 1470 4048
3ffb6f1 782 9590 2434 4868 1438 9590 673 146 938 156 5440 274 1442 1564 1686 5684 782 323 782 10450
3fd37ff 1043 134 268 536 5990 1072 2010 7504 3752 1876 12998 2144 909 3636 1818 268 1048 5864 4996 262 13254 7272
8001243edf7ff 352164 13323 26646 53292 556454 79732 119289 144466 112484 83076 196477 21314 81132 155245 102464 324528 229358 181773 53668 107336 6065 104762 412386 26852 26834 53668 107354
8000027dfd97f 5721 2182 2872 3506 3054 3180 1590 9852 5181 504 2352 2679 2238 3958 3945 1694 6568 1871 1668 1642 9027 1492 746 2238
8000437ffdff 4860281 941354 1882708 3765416 10150301 4505591 5044587 3722684 654711 316008 3027130 1009673 1001845 3045446 128364 3750652 570427 5089047 4529303 3777272 10174013 1888636 944318 4981121 3025241 3025241
8200043ff7fff 306648 40256 80512 161024 730237 205558 215540 163469 83364 121380 60690 501145 165100 57504 208888 230016 95415 360272 408604 209297 250580 201118 115279 124058 573892 116490 38830 77660
90000a7fbffff 61461408 15733609 23385788 34649431 34067537 74859974 48360750 49520673 36207718 6451430 319770 29406215 8971987 2002618 22639947 33171900 16127381 39236561 49520208 45484705 38530702 99133824 19425236 9872503 48250705 8081430 4040715 19774324 31576699 319770
a200403fdf7ff 273546 26508 53016 106032 729840 212064 371324 335318 1492652 591748 433124 433124 129732 241980 124674 269580 354228 211354 388190 433546 207243 1541137 207243 949389 78888 26296 26296 26296
37dfff9 12113 4308 47312 8616 21984 6144 49192 12288 9216 37508 3840 8977 7888 4752 22096 20908 1616 39440 13768 19720 9860 63496
1100027fffddf 1134210 551683 564870 541850 680374 339505 578072 564900 281702 391623 205174 12934 465615 642474 639626 429194 786480 502413 368588 268156 827624 134078 67039 689742 538496 49394 420166 167724
1000183ff7bff 803561 138154 390067 780134 523015 1472544 1161424 906861 767692 223458 549392 191923 205308 573858 593714 827019 205308 809460 741924 570384 2069551 285192 142596 883911 265896 132948 398844
100027fffdff 826751 159441 243806 374998 237721 84365 98304 278092 274840 137144 207756 137420 31351 272781 438254 238018 194085 609581 282588 150640 75320 485220 37660 18692 226448 75076 37538 112614
8080207efffff 18213866 5578545 6730818 9035364 11857246 12740876 9989800 25233560 4994900 2497450 23626708 11969260 1730767 2915290 9636805 4509498 16087432 16000370 16525044 17229708 7244928 10584102 4643160 11932048 26890775 4426272 7238724 3888332 7776664
3ff7fff 644416 35172 70344 140688 1624341 281376 527580 481159 354730 2389160 228301 597290 821630 72508 536736 290032 192657 1000964 304236 387407 470578 941156 235289 1415610 2349014
8000043ff7fff 2124225 197786 395572 791144 5224104 1063587 1410687 887549 1122254 561127 4542464 1356959 465253 362465 1563974 1449860 736318 2765483 2295571 1644701 475130 3012217 493990 331259 5011743 518701 518701
8000403bedfff 6349028 696181 1392362 2784724 1692338 3263289 2867621 2373144 11911131 1186572 593286 5049145 809828 1938555 3714292 3877110 5875553 6158147 3671428 1587079 3538002 917857 9690626 1878667 1878667
9200147ffffff 2208 534 950 1782 4838 2614 2794 1862 1942 202 118 1218 456 456 1218 118 1942 202 1862 2794 2614 1782 4838 950 534 2208 118 950 475 475 950 118
2a40e10 2 12 3 6 2 6 3 12
a000143ff77ff 47818 8100 16200 32400 118592 54474 88156 49480 64194 71548 22046 17836 13822 25896 55288 3260 37970 16036 99356 38746 22067 157627 23025 97751 10326 2366 5388 7304
3ef7fff 13502 466 932 1864 36000 3728 6990 15710 29556 11054 158107 85894 6691 896 12140 3584 7168 23384 17464 44112 88224 7269 14538 151715
9b010437f7fff 67655245 8594792 17189584 34379168 127589688 49383438 54031438 34241944 35891508 35753193 76509266 43894632 7843640 17940009 41120444 71760036 21727268 55254916 62962056 67560232 43057448 62041831 48897512 100635784 40448298 28042413 9045963 4738311 18091926 430659 36183852
9ec86ffffdfff 2456876 1174150 1201294 1201294 1189337 1218217 1158583 1059527 1265063 371342 15912 712430 304592 1228438 1201294 1201294 1213251 1160457 1277851 1305467 877905 1905126 462300 239106 1256128 1234341 18728 37456 74912 18728 18728 14046 9364 14319 57276 50057 120126 42838 21419 1104356 15912
25d3dfd 23 94 188 10 10 94 1158 190 638 192 376 117 280 448 560 224 448 896
2487ffd 217 72 36 18 18 18 248 70 35 232 68 144 151 138 230 197 460
3eff7ff 114597 9758 19516 36226 18113 169750 52936 22296 11148 5574 36224 39032 39798 32677 32364 32051 92926 26660 74276 9002 18004 3644 14576 159192
3df7ff1 1665 1455 2910 1455 21271 4018 2009 14722 5126 5820 957 708 3828 459 5034 9609 5173 11135 1578 1278 20692
3fedfff 4752 382 764 1528 636 318 159 8926 1714 857 5966 2792 890 1210 3160 2420 4639 4162 818 201 4138 770 660 7506
3efdfff 29132 5510 11020 22040 24818 12409 84324 27596 23954 11977 137514 25868 14948 6898 16724 27144 6281 58848 6786 31283 72726 21528 58968 123924
3e7ffff 67240 19178 38356 76712 40883 242728 5054 77348 63706 31853 424040 50700 86184 19322 19160 9580 77288 41519 83038 103477 206954 81756 249736 332152
3dc9fff 10544 1176 2352 4704 588 7404 3702 27915 6104 3052 28036 4804 14808 9368 1416 16359 6438 16912 8072 30872 25752
2afced8 35 112 1 56 70 28 56 18 18 19 38 2 19 54 152 38
3ff1fb0 966 2892 3402 1992 1092 1932 723 1149 527 1054 2108 704 354 352 3436 527 4148 938
3fedfff 6388 626 2114 4228 109 1959 15092 3918 7136 3568 31134 10354 5722 3194 1706 517 5871 7044 218 6310 17318 3938 15534 30698
3cfbffd 7713 1980 990 19917 3960 64135 8946 23458 1493 76930 37970 16902 10719 1026 10224 9729 36864 24337 48365 6600 26400 90130
3ffffb9 11517 81204 40602 185606 95094 109765 33924 52643 36210 20301 2811 7164 11244 15324 30648 55674 43358 56068 21679 165368 189773 5622 62133
3bf0fd0 6936 21712 1835 5080 12126 2540 5416 48 96 3728 4008 5109 6592 16632 15984 3448
3edfff7 18747 2868 5736 11472 4197 59416 13452 26612 13306 100064 39772 21168 3207 8448 4224 12828 25161 25000 16658 59116 10984 43936 107248
3d6dfff 24290 2635 5270 10540 3762 4889 44646 12096 12400 6200 48884 12704 13652 8659 12996 17318 25059 12380 32800 9884 27156 55716
3eb97ff 472 800 1600 3200 1600 9764 1312 5088 2544 1272 12698 2236 328 2612 5552 3268 2681 6835 1910 7640 11760
24db7f7 977 374 748 1624 1496 119 272 136 68 1091 408 201 804 72 402 2765 1023 2046
40047efffb7 35775 16342 22220 13048 21513 21452 25248 12624 85540 29044 15452 2671 16762 10464 20508 21568 9925 16672 12966 53078 6872 27488 99284 10464 5232 15696
4000027efdfbf 2446588 458317 837258 1555452 763366 1028727 1180508 1536772 768386 5262148 1773972 765876 1193613 874034 119064 2347538 630919 973084 828018 3251876 413868 1774536 5970820 79376 39688 119064
3e195f7 24 94 188 1734 94 24 938 306 1782 94 492 1054 311 1091 74 148 2108
3ff75df 656 199 398 796 936 3914 1872 936 3346 398 150 307 600 956 1824 198 792 628 1256 526 1564 4650
36ff9fe 1108 2556 2474 20175 2392 1864 11172 2169 9654 1744 1931 1163 3862 7466 1931 4442 1418 15837 1931 1931 13396
3fffdf7 31875 5126 10252 5984 2992 19877 11968 4059 2563 20530 2563 5730 25253 7252 4208 1164 13408 2313 5044 24503 3626 566 3626 21096
3fd1eb8 403 16 16 3826 2640 2243 660 806 483 854 966 1078 896 826 448 3351 1708
80210437fbfff 572898 192234 128156 1047309 4776042 1123206 1469643 2996112 629238 512624 993336 860244 42641 700176 1337152 1520043 668322 1046472 572901 523236 5271792 1144040 828332 1731217 586944 181992 256312 512624
8040027ffd7ff 2734 1616 2030 1992 2614 3276 2894 1447 9588 2512 1988 660 1118 1202 2068 1370 996 622 6429 1090 3364 11768 1454 1870 1202 601 265 1538
c000127f7dfff 51668 19348 30062 47173 30062 19348 96720 46995 41154 20577 245236 30664 34041 25834 15120 12951 60172 25834 47351 60498 127069 37092 105666 195461 8634 4317 8634 4649 16936
8040203ff7fff 1470441 173602 1315344 2415602 1883700 10163779 1131856 2042666 5820120 816635 5361888 1928965 438944 968140 1296839 2151366 1981576 1523631 2843448 3045494 1421724 9190335 1405596 922740 8212653 659826 219942 439884
3feffbf 83189 12508 25016 12508 6254 17974 55162 33492 16746 164699 11822 20881 2857 45216 22608 6006 5714 248 6298 42842 85684 19427 71410 151941
3cfaff8 44 40 256 36 88 72 32 133 10 2 26 52 104 16 52 192 26 213 28
1f78ff9 932 2522 1261 8347 5044 4442 2221 17043 3840 1741 932 1864 4989 233 3256 10145 1421 5684 18869
3e9fff7 41723 7196 14392 11808 7860 8524 28784 17548 8774 86067 6312 7985 987 25644 7896 3948 12436 22622 45244 9427 37708 81061
3dffbdd 4538 3500 7000 9462 67062 8590 11828 18697 32005 1750 4972 4538 1472 9944 14482 19020 5998 9510 4755 32042 7241 50458
1e79ff0 3457 15348 6914 7608 3804 26592 8302 9576 4252 654 1016 3189 7686 17844 4944 19776 30744
39baff8 10957 79455 21914 17858 8929 49336 13802 22096 21732 2726 13664 27328 27506 4419 35988 104572 5452 24424
37d35be 2 24 2 78 52 244 31 122 62 18 96 36 72 48 5 24 144 174
3fd9ea9 2324 556 1490 14542 9504 8459 2376 2980 3486 606 1946 3286 4298 3522 3758 1761 12596 6972
8000007fdfeb7 175052 47742 85426 160794 221904 1468664 727976 825329 181994 386008 16942 80284 40142 77826 133568 257078 463956 392158 527238 196079 1203402 892216 10058 10058
8000027fdfeb7 32502 2765 2370 38596 101318 782104 477912 450791 119478 193946 19298 10439 3160 81932 83988 163236 238220 195342 227448 97671 667940 413108 3160 1580 4740
2fd7ff7 337131 48570 97140 194280 108576 54288 518394 45744 22872 245510 37200 51429 74783 213778 299132 203108 257416 3582 24553 133731 64354 486697
39fa7d8 11 7 40 7 4 21 2 2 2 4 8 12 2 4 34 20 4
27b75ff 6488 1608 3216 6432 6376 34956 12752 22288 11144 41388 3188 1442 3438 5768 21421 18871 12024 5177 26675 55020
100147ffbfdf 51943 12483 23632 12483 86397 40594 17888 25876 12938 94028 33864 9476 21566 19228 34454 21566 63824 29110 20440 10436 61198 9456 17384 112940 1334 1334 1334 4002
3f57bf7 6 2 4 8 3 44 22 8 80 5 10 2 2 8 1 16 46 4 16 87 10
8100027ffdfdf 161344 69568 87168 96384 105600 45248 100143 85368 42684 306440 70593 70366 56576 87168 77952 87168 192768 21376 38545 48162 185088 30506 83479 332118 51968 25984 70400 7552
8000183ff7fff 4188058 357117 714234 1428468 761666 9590265 2714640 1281890 2096780 1048390 7631264 2911670 898152 1266650 2564291 5066600 2938812 918051 3814500 2347850 691472 5061094 830308 973382 9149584 94864 47432 142296
8000027cfffef 1633227 383547 619102 1016216 346549 759321 714550 650812 325406 2311222 587074 514014 19633 703003 675036 300520 187258 782929 1125119 1653734 332082 1328328 2753398 147992 73996 221988
8080103ff7fff 537162 77262 154524 309048 249074 653383 2368304 556084 718033 1556576 342854 466906 401 153722 306178 614888 827782 619543 278844 490360 361177 245180 2700694 458634 932609 401994 99614 302380
3e7bef9 2995 7042 30789 14084 17155 14209 55384 11263 3521 11013 4792 1797 3594 2396 15960 35368 5807 23228 64929 9584
3fd4ebd 3256 814 1418 210 7721 27336 12512 15232 3128 4070 6302 5855 7640 680 5440 3240 2720 21080 14600
3fedeff 20610 1424 2848 5696 2267 19184 9592 66098 14824 36101 6104 3110 3832 15354 9125 18250 21146 2910 14200 7254 2515 53890 39382
37ff7ff 228599 35677 71354 142708 25133 31684 77957 84560 42280 21140 142708 26412 8223 118915 65784 32892 135009 110036 67561 48270 28979 103233 4844 206466
3cfbfff 11648 5173 10346 5173 21828 20692 10098 9850 7244 3622 38748 4638 9354 1965 4510 10180 1965 7860 16430 25000 10126 40504 39874
3ffffdd 19125 4752 6336 7415 30484 3910 8576 16314 2144 13270 1584 1883 4958 7532 10106 4873 5980 4428 7656 9332 3828 26196 3766 23372
40047fdfff7 132768 41314 65248 78356 58704 67404 67209 72080 36040 319696 76951 47372 2520 70164 36150 62220 103048 28828 28421 65012 179376 39268 128651 319484 17380 8690 26070
c000007ffdfff 10876 5423 5432 5450 5444 5465 5498 5546 7166 3583 26476 5620 3400 5435 5432 5414 5456 5429 5438 5498 3310 16619 2964 9524 24860 5414 3166 2248
35d7f9d 1197 316 632 152 3852 324 324 233 162 1568 358 1155 800 976 1856 564 1017 82 1952
35fb4f5 59 371 2344 191 586 688 1172 742 565 135 270 540 135 912 14 702 1632 1248
3bbbf79 20423 15624 85448 31248 21362 5403 13146 10806 5988 35731 22802 8500 17000 34000 85234 10324 5162 2581 13972 45604
35d7fff 13004 998 1996 3992 23992 48064 24032 225387 28984 155133 9904 19808 96128 8004 4002 32016 44940 89880 66535 81209 58696 266140
2bfbfdf 13119 963 1926 3852 5272 29948 3262 7487 2636 247 963 9581 979 11177 3916 4390 4864 9728 2432 13181 2858 25731
3efdfa0 856 76 92 1624 513 406 620 136 136 272 142 420 22 266 532 133 1144 984
1ef9f98 392 996 754 912 196 784 249 407 91 288 576 160 594 80 1188 144 1569
3efdf30 1079 3534 751 1935 2158 958 1423 298 298 596 894 2086 308 443 886 447 4642 940
3fc9f5f 1480 72 144 758 36 13839 3336 25552 8444 6388 10500 1878 2744 7339 3756 4768 9536 2384 20552 17592
3fffbff 25664 6838 13791 3112 84664 11768 17652 5884 7440 5884 5884 27582 22072 9114 12245 15376 26908 7688 40220 3844 1922 9362 1922 1922 63568
3fbaeb8 29 80 95 190 833 453 44 22 22 44 66 22 174 429 40 87 774 44
3f80ff0 474 554 2348 634 317 2724 1268 948 1354 440 1107 860 3440 1976 90
3efff79 50534 21356 129330 42712 34182 7398 47960 27351 11990 51242 34714 804 15016 29228 50454 13276 114202 8002 16004 4001 50740 87614
37f3fc1 1 41 10 8 39 6 12 20 1 4 2 12 11 8 4 19 30 46
2efb7ff 796 243 486 444 3092 402 41 222 1464 222 263 972 836 458 916 996 278 139 139 2143 139 2603
37e9bdf 240 68 136 272 304 1905 608 304 1861 484 732 172 240 1275 86 344 448 896 1161 2292
34c33bd 1 50 46 256 57 688 437 23 100 51 195 436 712 160 104
c100843beffff 1412586 161538 323076 290342 1263148 26006 39009 782754 104024 203688 202114 16931 616664 406036 553512 291500 491910 420998 546507 171748 291484 197754 416799 1653632 179590 5934 52012 104024 29488
2000027ffffdf 84491 49204 62552 71320 106784 71446 400352 142892 100088 131912 146436 26696 3358 31929 35856 67216 42572 83269 70182 140364 35091 349517 265723 21286 247810 35856 17928 53784
3ff7fff 873 229 458 916 458 229 3425 1259 874 5744 489 1436 2060 143 501 572 2552 501 143 859 1146 2292 573 3372 5796
3ffffff 748 189 378 756 701 3339 646 323 1829 1292 1892 634 189 380 380 559 760 260 1068 550 840 1132 3512 380 190 2905
3efbfbf 7921 2832 8310 6644 58559 4978 9872 5811 4978 33846 3322 16620 16493 8758 17516 18539 7102 3551 510 8768 3551 35741 43164
3efbff8 102 172 1417 242 121 335 484 785 86 67 32 99 198 396 453 198 339 1033 99 900 64
3fbbdff 688 102 204 1168 584 7136 2132 1066 7032 2291 1973 408 460 1046 2092 4460 1661 1230 2460 615 1840 8000 920
3ffbfff 87812 26692 122106 116396 889036 110686 104976 52488 160202 99266 526105 110686 244212 257324 127482 254964 252604 137590 20216 40432 87498 171970 68795 594900 636888
3df7fdf 5308 1261 2522 5044 4780 52499 8548 4020 7845 17096 23164 1261 3174 873 12696 11656 10616 11591 5308 9641 26932 5828 35033
3be9fb8 146 73 694 195 1156 390 289 491 292 55 109 328 184 259 518 1133 939 201
3bfbfd0 614 520 260 1513 1040 130 437 30 60 90 180 300 44 394 848 11 1884 613 120
36fbef7 100 100 3289 22200 2944 1472 616 736 9132 5888 6578 4772 1683 5272 5772 3240 1208 832 7188 13544 9544
3fc9fe8 674 1348 2227 15379 3106 1553 9469 6212 2696 674 1628 3256 5838 2430 1604 3882 15528 7824
3f7fbff 983351 286089 572178 498172 2966176 424166 284768 142384 71192 430138 777140 1215548 768784 337384 467858 598332 1102648 299166 94016 188032 76898 307592 2283412 2127180
3fd7ff1 10392 13856 35924 38691 250517 41458 20729 81147 82916 71848 6928 3464 27712 29892 59784 91856 30294 804 29320 214088 153336
3bfbdff 36959 11876 25808 37644 169505 49480 98960 17045 11370 37110 24740 51616 49639 22500 45000 40361 24000 12000 143949 6000 3000 76220 149444
3fb8ef8 2208 1104 1056 4021 1008 4043 2016 395 260 520 1040 1305 620 1240 1175 4700 2911 2080
3fbfbff 48332 7424 14848 29696 11060 49055 22120 29392 14696 98112 24528 34256 4807 21697 14404 19228 57946 28973 24052 19131 38262 1971 56384 96664
5100203effeff 984364 197706 395412 257026 2178932 104252 222892 949012 245331 402620 245331 790824 478316 36046 272296 508546 610868 682956 377448 195918 649753 195918 1052373 1913264 43164 14388 14388 14388
3bfbfb0 216 27 2574 524 524 1366 131 54 64 74 148 232 63 1272 142 636 318 2339 128
8000027ffdfdf 81984 42808 48464 47034 62750 69950 101381 55894 322360 10407 80590 93092 27864 48464 49894 31318 59776 22030 64775 57626 115252 28813 175704 335198 37152 12742 49894
37d7fff 3790 495 990 1980 990 6921 3960 3091 1826 12408 561 3102 4202 1318 1977 5272 659 2636 2685 2734 5468 8223 13344
80000275fffef 851936 200977 306150 468594 173795 413226 403778 203088 962206 2398 358848 309798 11954 303863 430946 191522 119712 373071 428158 285932 473186 564334 1472116 95804 47902 143706
8000103ff7fff 8708 1358 2716 5432 4302 9743 56194 10114 5057 29788 20228 8329 487 2433 4917 9732 14394 13744 15017 8366 2988 13377 53508 7401 16579 5070 5070
4000043ffbdff 2347 448 896 960 5037 808 1400 700 4796 1199 1385 1792 1199 700 1400 1385 808 960 896 1792 448 2347 5037 4796 216 216
8001203bedfdf 3008 384 768 1536 880 1472 14377 2840 1912 5495 4696 288 1096 1528 2192 3296 3976 3749 1988 3115 12908 3808 104 984 1088
37ffbef 417968 65298 130596 261192 104416 143534 156472 78236 455644 113911 199033 15240 215510 121920 60960 191556 256892 128446 111621 94796 189592 286943 452824
3ffbef9 7677 9353 44261 18706 23560 13591 11062 17829 5890 13852 13060 5383 10766 11942 6817 19180 9590 4795 8760 4795 42105 28588
3ff3efd 112 100 132 688 164 328 136 634 378 82 200 212 216 220 161 191 212 233 53 106 702 648
4400043bfff7f 2691022 606589 1213178 704521 7053822 156444 2594981 494618 514328 1363424 118727 2426356 1606774 2451 975830 1949209 2257126 1206556 819937 1588732 814076 420178 2370667 5926474 39420 13140 26280
8000007ffdfff 6745030 2964591 3167587 3573579 3341691 3718791 4663473 5918275 3497206 21975860 1076137 5493965 5733264 3283531 3258503 2761595 3805467 3324391 3042993 4849339 3894090 7788180 1947045 12014353 21899962 2761595 2761595
80024a7ffffff 421171 71414 100662 138075 123238 135035 75844 43473 187342 75844 43473 424540 62975 24031 123044 244848 159373 200974 124937 11102 116798 27071 248300 116798 27071 478739 42166 21083 5551 11102 11102 91004
8000483bedfff 10023664 955024 1910048 3820096 2112544 6561844 4118588 2617738 20428877 2059294 1029647 9552630 1594732 2763824 6304816 5527648 8821520 10221336 6920144 1786547 5967649 2555334 15915908 558444 1116888 1675332
82029037edfff 826424 73642 147284 294568 181268 344590 848606 476824 259845 1531193 259845 429735 214940 203934 548848 407868 741782 798586 559528 699410 212756 346772 1369280 25199 42866 42866 36977 73954
8001227ffd7ff 1988454 591206 783420 968352 930228 710218 502429 815296 457184 261616 1161187 372194 602986 1193254 598488 1006476 517408 1241465 65484 243398 665570 56651 260192 3090412 398992 199496 33024 66048 697560
8000027ffffff 1367818 634099 671399 707074 655586 638148 565972 463795 581308 290654 145327 1412415 146539 106 658377 672035 636148 758774 724618 761918 842475 287308 738110 457151 71827 1671287 596799 38925 635724
37d7fdd 7203 2968 6084 2014 3042 32024 12614 3582 1791 6304 7164 2894 7277 5788 5830 19272 3922 8766 2894 6632 21515
34cffff 1276 196 392 292 146 814 146 73 2169 73 3505 192 784 556 542 18 668 2096 1336 2654 2188
3ff3aff 1450 304 608 1764 882 7059 1386 693 2801 2920 1216 1146 1840 3273 1064 407 564 1128 416 1257 4256 5732
33d7fff 2766 306 612 1224 5728 11150 5575 44672 18296 4004 2002 9194 8008 1640 820 6560 9632 23607 5858 23432 7192 34796
800027ffdfff 3365728 503012 887592 1597536 1003280 501640 250820 7025988 509990 756694 378347 3117789 1513388 1125504 1855644 177648 2191792 3969072 2258148 547948 2485390 1305310 418828 1015304 4061216 118432 59216 177648
3efbdd0 848 288 234 115 212 356 212 87 87 174 144 117 234 294 87 299 87 655
36bbff1 122 9073 780 2328 1560 1164 1956 3056 3912 171 1266 1144 4400 517 2852 3504 2200 1100 7139
1040027ffffff 72767 20472 25710 20952 32388 9756 18354 9177 89932 21474 16194 26190 16194 3464 17571 46494 44324 16444 36096 31099 30520 19136 91778 8222 4111 30301 15234 7617 7617 15234
3ef9fff 71004 13205 26410 52820 33230 16615 98284 13640 14910 19726 9863 37173 39452 66575 37008 9397 63020 9252 88730 28058 19108 36260 88924
3f7bfbf 31087 5990 11980 29114 14557 49436 22815 27713 7700 3850 35063 15400 7907 38158 15814 6355 12710 1903 33545 15392 19830 26775 76316
3fe9fbf 131574 16418 32836 74618 8209 31288 217468 62576 34764 17382 106220 69528 124102 5953 44326 88652 53202 212808 42588 85176 46250 99824
3e7bfdf 7882 1420 2840 5680 2108 3640 2796 2752 1370 685 7291 2740 422 6040 1688 6116 844 4704 2434 3180 3696 12080
3fbbfff 165390 29771 59542 140215 115040 1182792 539671 3156368 964302 789092 1369592 93306 28760 156750 313500 313500 1254000 389342 778684 194671 2487736 627000 313500 1805158
3f99fa9 400 354 1440 4844 2422 458 229 3310 916 766 12 2938 466 1286 578 2203 1456 4668
1991fe0 26 56 28 184 112 7 33 12 26 52 104 227 49
3ff1fb0 112 224 436 13 109 302 56 112 61 122 190 54 108 27 149 61 531 61
3ef9ff9 29544 8150 91480 45740 262174 134372 40438 20219 277764 80876 22870 79174 41480 3786 191470 21178 43232 132737 81576 326304 92690
3ffaeb8 816 408 622 1632 6833 3800 359 64 64 128 256 86 536 1464 3420 317 732 6523 880
24e7bff 2748 206 412 1096 548 3247 1232 548 822 548 548 824 1016 1526 2036 663 2652 822 4064
3fe9fd1 860 1351 4486 918 13008 5225 3252 7198 1388 860 491 3514 5546 1482 2964 741 10136 1720 10232
3ef7fff 41590 3273 6546 21556 10778 74668 26400 10166 7224 19194 14448 7340 13092 19012 19305 12276 44150 7464 29856 4788 9576 2394 31406 76048
3f7ffcf 32444 2759 5518 11036 60636 660 77376 11022 19344 51868 15324 6810 21251 15244 13620 35692 23992 12292 24584 6146 37172 11996 79188
3aedfef 35460 5604 11208 22416 9372 75980 23092 24440 10536 5268 51633 21072 19904 9952 1256 42900 19360 89904 29755 16610 66440
3eb7fff 5184 490 980 2728 1364 6906 682 341 633 341 6251 3794 1960 2156 2538 1220 5360 2096 2388 2474 1340 3458 8624
3bbafe9 37 126 82 256 128 834 512 64 124 21 16 32 64 218 472 16 958 282 84
3ad8fd9 298 149 3742 7936 1310 4635 2620 1498 2700 894 447 1968 2226 1357 5428 8410 4158
3f77eff 10138 1384 2768 10126 5063 33584 6128 4069 21361 2010 13415 5536 7052 1702 6692 16679 5150 4853 9706 2733 10932 21875 28208
8000027b7dfdf 83633 8552 12840 19284 5342 253712 79538 113216 24444 12222 176364 42492 17679 61666 6396 33226 156611 17563 100756 97341 66801 273600 4264 2132 6396
3ef89ff 570 1487 2974 5948 2974 19331 1606 10290 2974 3588 917 5174 9431 1752 7008 19192 1586 3172 1170 2340
3bdbfd9 198 1984 3572 11853 810 2512 1620 1256 7086 1509 1530 1332 3060 4788 2021 574 3660 4260 1530 9645
3efffef 8967 1422 2844 5688 2409 1379 2017 2844 1104 552 2007 2208 445 1586 5514 1780 8967 890 9442 1562 335 670 450 1800
3df3fb5 16 676 3476 1126 7301 563 1175 820 401 1352 692 612 1224 2448 3115 612 612 4394 1781 1416
3fc1ef0 128 64 32 205 16 35 38 12 40 128 5 20 20 267 38 12
3fbfe9f 40424 4960 9920 20832 10416 50712 42232 10487 10558 1240 6396 17470 25382 12792 202 33698 6396 5800 11600 2900 23945 55200
1000483fef9ff 1571145 328651 657302 1260312 1142376 804904 1108064 789236 2017300 520054 1314604 330032 608308 304154 886584 1537964 470408 1018488 209576 711564 1459260 2657482 1320128 235204 470408 705612
8000027efdfbf 20454 4458 7448 12694 7704 10216 12250 3852 7220 3610 18972 12238 9209 8255 2202 17684 8842 14512 29184 4716 7230 3416 15866 1468 734 2202
3e3fffc 4 44 16 8 8 8 14 8 69 2 8 8 4 8 12 24 6 31 6 42 48
23e41df 130 89 178 356 582 2298 1327 178 41 490 1124 102 245 2146 990
3cffddd 7516 5190 27176 13244 36606 6622 5934 3311 3311 10380 11504 5752 4550 3348 6696 20702 3348 3348 5971 27535 26536
3ffbdff 212 212 1853 3070 7200 3600 24663 12888 1800 1800 1800 3706 2430 1001 2002 4004 15168 1891 2002 13130 2002 242 14072 4860
800243fffcff 554979 94097 188194 755648 434416 634400 456264 1177464 341042 386732 376388 221816 110908 128158 145408 151752 442568 467944 88816 1037896 145408 191098 1380588 887264 139064 278128 417192
240027ffdfdf 40586 20492 27588 28384 29976 796 39460 20890 16250 8125 54051 32500 20094 13396 26792 26792 20094 35878 796 68466 10502 20208 15216 60864 13396 6698 6698 13396
8040127ffffff 90420 28873 38726 33072 38726 28873 166716 63690 35556 40418 20209 197453 49136 19056 42491 19020 120604 95316 42491 19056 40566 67268 70082 67898 39264 188756 19020 9510 19020 15850 31700
8040227ffffff 821348 301172 487966 709050 430777 1058031 349818 892714 154481 194584 1113092 581363 91479 116568 403608 114378 733154 616145 288135 366790 619202 183395 882278 538144 364387 1959691 114378 57189 114378 95315 190630
3efbbf9 444 3220 1308 586 5223 654 159 2198 1058 876 944 500 1000 2000 2100 401 901 802 1208 3970 1900
3fbafc9 794 6134 3425 2321 8434 4642 3150 409 1479 685 1370 2740 685 934 1972 467 6518 7913 4546
3fc2ef9 524 9220 6076 3038 16921 2932 20418 5864 1519 524 13122 761 3044 9188 5254 21016 11507 2096
39fbff9 3050 20648 11756 5878 35585 2864 2980 5728 5578 5711 5544 4446 1952 3904 7808 20894 1005 116 14286 42019 8892
3bfffdf 16764 3587 7174 14348 11932 65842 4598 25840 9196 6460 20398 3587 40 6004 7213 80 16844 33608 3458 12366 24732 32620 8422 44339
3ff5ff1 84495 58751 272192 117502 136096 30860 15430 188129 61720 68048 84495 42191 84382 84269 5671 127478 37536 69401 65762 263048 168990
39faff8 5768 8126 32219 10484 5242 14229 24895 3342 7609 1783 1783 3566 7132 6713 6682 6232 45403 25069 7551
3effdff 40917 2167 18930 69714 35320 104690 926 70005 17660 17660 52345 37860 38872 38750 24276 9802 58232 38720 29116 82387 6191 6191 57913 77744
3ff9ea9 4092 1768 2043 16344 12820 2624 3205 4086 6138 278 3284 2301 6402 6138 1084 2168 542 6371 12276
6000083deffbf 599136 53541 107082 396484 257520 789152 108396 379068 216792 67668 448774 214164 231982 235135 78478 238288 231664 180236 144316 126356 410816 832578 927928 118556 108396 10160
8000027ffffb7 594388 213479 182982 379140 866091 4270354 462590 4048460 939103 1012115 1061248 203794 177115 243976 1181140 28448 1151317 1908222 1728898 475350 950700 237675 2651483 3091832 243976 121988 365964
3efbfd9 2033 7642 4015 12996 776 388 6085 1552 1512 3024 1107 926 1852 4011 3892 1078 3236 2461 5952 11378 4130
3afa7d8 1235 1456 1946 524 1677 1048 640 12 12 269 538 1052 576 883 2212 2948 24
23b71ff 148 42 84 168 188 980 376 668 188 188 7 99 28 288 504 252 1120 732
2000a43dffbff 288788 49698 99396 172954 294816 157568 80816 614857 80816 372441 80816 198792 98964 49482 90644 131806 259548 127304 242416 168385 168385 434312 324656 395856 4064 4064 4064 12192
3f82df9 6 92 56 320 160 80 563 21 114 6 124 328 31 124 625 150 24
100027ffdfdf 328289 130128 159524 167950 176376 21160 187627 88188 68750 34375 259622 137500 104945 193948 151098 159524 335900 182939 7516 179952 59386 111256 54605 218420 100732 50366 151098
8200183ff7fff 321298 30947 61894 123788 66258 685415 230120 141018 61894 91990 45995 307615 175252 77062 213289 308248 238804 80833 340788 174758 266026 117258 51030 93332 382056 8728 4364 4364 8728
800027efdfef 249627 49953 92330 173296 48059 113662 125524 80916 62650 31325 387538 125300 118359 88891 11364 7576 66650 225354 237893 83081 166162 106970 427880 7576 3788 11364
8080447ffffff 409440 114245 145018 206564 542238 167747 251732 350040 1056652 381417 226434 268110 75488 72380 222815 83472 372992 277208 367529 200408 217048 283180 108524 1066415 289778 633376 83472 75458 150916 103282 206564
37fbef1 1666 96 1436 718 2764 2776 347 694 192 238 1428 952 380 560 1646 52 384 768 1425 2856
33ffbff 4779 753 1506 3012 441 804 1737 1968 662 262 351 1044 62 2086 1878 248 2971 1932 1670 835 3616 613 1408
3efbffe 2500 5000 30292 28300 79164 39582 19791 66339 19791 107641 16002 10000 11700 14200 28400 56800 51608 33646 12902 41302 12902 98950 61992
3bf3dff 20880 4392 8784 23510 18322 52536 26268 13134 80183 6567 11968 17568 16488 13942 40222 14492 17900 45526 3623 47207 18760 65952
2000903f6fbff 1802563 202364 404728 805108 471809 603212 747376 843206 578109 1517564 301606 809456 413447 791168 395584 1168889 898976 484390 764359 3718 953908 1558874 1653788 156506 313012 469518
8240027ffdfff 1588750 827225 995227 981976 945014 907692 470902 896707 356774 685770 342885 3071830 751350 761525 659223 1008478 1018938 1048036 1746186 485999 494390 1090862 1075535 562548 2870382 659223 252183 97072 194144 620190
37dfdfd 497 121 242 55 55 121 1203 484 390 192 158 146 497 25 292 424 578 212 702 146 73 423
800007fcfdff 22911 2679 4196 2098 1049 1912 1049 16400 6068 9376 4085 3393 5941 12001 3452 863 14488 863 23590 2498 1544 1249 8727 1162 1162
800107feff7f 8066848 1833728 2555718 2368249 1530575 1111738 3018454 1289331 905728 1119974 2560450 918923 1786807 3103821 2454230 820964 1641928 136725 1239801 8696617 1366988 279746 683494 5068595 1111738 692901 1804639
84020777fdff 2406249 682829 914133 1070782 634683 892496 679424 1828929 706722 1728484 984676 655245 236495 1486925 451525 1703464 1979871 991744 624113 3078850 495872 247936 1887857 451525 466352 305959 611918
8000277fddff 558550 124303 169478 220264 177596 88798 44399 1076186 72633 449956 252757 156888 151248 362127 118692 262932 411886 554168 65733 792445 131466 65733 475378 79128 39564 118692
3ffdfff 972352 152740 305480 637812 479332 239666 1614056 320852 22952 280320 708060 560640 336468 609533 676729 439798 202867 1025725 145798 143394 1657784 247868 55938 123934 1301362
37fdfbf 208313 20184 40368 106112 53056 290996 117814 59376 35034 80736 70068 46712 187419 103370 77284 51198 102396 7062 34746 336196 38642 19321 171135
3ffffbf 93482 14420 28840 57680 6062 3975 21630 14420 11841 16416 23682 18524 3954 52672 29512 8740 88686 7378 6016 3689 43714 5326 1912 2663 56710
3b3ffff 13756 2272 4544 9088 4420 24400 2822 1411 14126 1224 11288 16621 1105 3294 8803 5975 6588 20344 7629 5086 10172 5086 34100
3fa9fff 152087 19370 38740 117293 9685 72814 36407 259156 85103 60525 159736 121050 88400 172530 246064 136484 86265 316714 28346 56692 14173 163098
3cbfff9 396 788 3044 464 232 619 140 1576 877 2043 182 178 930 712 494 988 387 62 3673 356 2581
3b7dfff 132370 6504 13008 26016 58218 380286 47494 23747 102016 36770 96182 106945 113704 129096 64548 67778 71008 142016 60517 17752 35504 296849 258192
3dfffff 461151 42124 89052 59192 29596 183458 16212 13120 32344 26240 22884 258038 25329 33835 245048 135340 25632 67436 60794 95020 12816 6408 68652 67670 440089
3e7ffdf 229271 31235 62470 124940 20609 28284 8360 4180 29051 16720 53523 40396 7847 124177 66012 31388 229271 15694 10906 13965 40166 7847 101766
80c0947fdfbef 4151930 940150 1343282 1136426 1406894 5017848 1123830 982298 3336192 2308576 814404 713510 2009804 1025484 4404178 2292978 861128 840766 1681532 672362 1237236 1849936 4972916 537018 268509 505212 840766 41164 703447 1406894
a000107e7fbff 200321 50007 60100 80286 66717 83427 130862 55618 27809 159039 143728 24612 7743 78499 103986 70886 109341 132045 88925 42305 64984 107736 276076 39914 71322 27809 83427
37ffbef 132421 17288 36483 72966 13511 21493 31612 23425 3316 10707 7903 3813 71930 37483 15252 131680 8367 723 3036 73879 1518 759 22685
880010377bfff 6696 3637 7274 3637 34194 14548 33784 16814 1790 6386 8012 12772 4610 9537 12434 13314 4809 19236 12282 40106 9334 7860 25242 12282 5896 6386
3bffdff 206615 16672 43264 25872 12936 88610 6468 3234 25424 5246 115918 12285 14875 104928 60220 15512 31024 29138 2800 11634 7756 59566 30110 194981
36ffbff 531173 75718 151436 302872 184606 73424 862801 36712 18356 271822 47984 74571 42853 249896 162706 171412 180118 435752 135749 144528 108938 263768 735755
88c01477dffff 1432981 370924 541808 304731 144153 554376 1699585 741092 173164 266016 499612 532032 243672 162448 632714 466935 1284524 668288 476921 367660 1769260 316838 291427 1067131 200040 100020 367660 301156 33516 67032 266016
880110777feff 5604235 2164721 2255335 2436563 2038258 1911795 4353068 3179075 1523743 2839454 2489036 984084 62029 2547531 2904061 2322223 2958926 3537143 1740385 6887628 1911289 1717516 5190636 2074107 644515 558450 1753329 1523743
3ef85bf 238 939 1878 3756 1878 13832 7512 1655 14 701 3786 6871 1297 5188 13843 4 8 2 2
3edbed8 640 1280 4507 40 1780 80 2472 397 108 108 1104 2100 663 948 792 1068 552 3753
3efff6f 84621 13272 26544 53088 21555 29838 26544 6588 19188 13176 4797 4997 26376 39976 19988 92176 2439 70126 4172 3600 7200 1800 26361
3ffbc77 14556 10752 21504 134374 68468 5376 58056 18221 14514 7100 36364 69406 7100 14200 117512 7100 7764 13410 19720 6705 39440
3e3be9f 366 300 600 300 2838 290 1655 580 1692 180 186 744 1608 186 991 374 1496 372 2844
3fbdfbd 41003 13036 34828 17414 114612 153040 4952 2476 100777 9904 28653 63089 9050 35416 61782 78575 4934 22869 45738 29694 40201 129347
40047effdb7 186787 78644 108698 71626 99606 96273 59553 130647 78168 56730 15092 93051 48590 82773 123365 73830 126105 209052 14994 29988 7497 142395 48590 24295 72885
200026efddbf 20202 6146 9368 14350 9960 12312 9408 7390 14352 9528 6744 10101 6879 4386 18740 7608 23996 28562 1608 3216 14664 2924 1462 4386
27bbff7 2062 2987 5974 39829 2987 2062 22322 1428 1565 262 5810 5646 1377 10826 21652 1377 1377 2754 37796 1377 14398
37f79df 524 91 400 800 1076 4856 2736 216 126 684 218 433 436 1300 2228 252 504 4824 252 126 936
3ddbc9f 586 756 1512 378 6600 2796 215 3916 567 722 1444 4022 424 1272 1100 722 181 722 6717
36ebed7 194 190 380 1112 1306 76 756 152 1221 95 155 620 112 1240 397 484 348 310 1816
80210037ffeff 232455 51860 54216 51860 193900 25930 12965 208381 157936 374744 167360 32984 102292 152863 124064 57513 61468 52712 105424 37280 91607 210544 154776 414048 148512 49504 99008
82400277fffff 8105 4040 5138 5008 5272 820 394 5068 2070 1664 7140 4786 2636 212 3853 2942 6116 5168 3531 7335 2584 7066 2124 1894 9316 2942 1471 855 1894 1664
88001077fffff 50961 20005 21801 25393 21801 20005 63629 39658 2888 12022 15056 24044 10673 6515 24441 18209 44269 30877 24441 6515 24158 65592 18090 15056 49773 18209 18209 24396 12022
8040087f7fdff 242856 90005 121830 151828 114128 354755 57064 28532 249672 266000 141164 12718 58738 152851 116918 209308 91176 75691 154700 66440 174584 155132 111218 463796 58180 42776 33652 67304
37fffbf 666041 46366 132996 66498 33249 212592 386448 10102 63504 97632 127008 121020 22752 356607 200052 32121 64242 82980 131868 45504 670294 22752 11376 322908
3f7bdf9 412 3354 1656 10849 828 414 2192 6294 828 83 932 1427 2854 5708 589 330 1448 84 1427 10247 1864
3fbfefe 26453 53130 425040 212520 1297920 796950 295980 538410 379440 333840 106260 200713 2964 229906 456848 886920 28462 1300844 53552 78642 26776 740056 460260
3e9ffff 166619 27216 54432 11196 31168 24308 21400 97668 4229 22572 45756 45144 35856 9799 103136 43776 21888 78792 200105 6624 13248 3312 106884
33ffedf 1392 184 930 1860 2328 9593 12 888 24 5480 465 636 1208 74 1272 2664 4056 545 432 1332 1332 9605
3ffdebf 1621028 181515 363030 815916 407958 2612869 933236 602512 279293 150628 698596 1436933 680802 588366 495930 916531 204084 641600 150658 97232 75329 505250 2873866
3fbfff9 48809 31998 121046 63996 26318 13362 21804 26724 21450 88312 6769 7151 36658 28604 20550 39894 142862 2412 4824 1206 62742 14302 109383
8000203dfb7ff 14971 9288 18576 9288 119473 37152 24472 171180 12236 6118 57004 44602 18209 12526 104502 18209 47784 71250 39466 32890 17996 734 160794 11792 11792
3fedfbf 170676 29462 58924 117848 12949 52071 259898 7128 3564 107487 14256 100578 12342 128872 189357 51267 102534 54026 22170 44340 37413 47118 245402
8001007fdfff7 136923 41964 50098 66366 96005 10492 278612 40900 41964 181595 28280 73188 23345 70296 35148 127210 83417 89976 24918 43028 88692 50939 156808 252610 33830 43028 76858
8040007d7ffbf 5565166 2039805 2205135 2097032 1446720 1704524 5501055 723244 361622 2582228 1446488 1611714 398028 3127333 1874475 3905350 3543400 2489556 1306975 1570054 650552 2602208 5816802 1874475 438763 1435712
3eb3eec 244 488 41572 11243 22486 3156 5294 9094 6945 244 732 20054 10519 41906 1968 3936 984 20179
37bf5ff 27432 5945 11890 23780 20128 153480 50738 89586 1912 6240 22544 2252 19977 742 7524 93600 49920 24960 167196 12480 6240 28784
1000477fbbff 8058 2150 3624 2150 13186 3864 1356 2712 857 267 1017 678 3344 3240 5128 3344 13676 1728 864 5769 432 216 2178 676 676 1352
37f3f7f 4412 40 80 150 10 22664 20 79189 17536 20428 42158 5107 4372 270 17218 14480 9044 39912 1785 19956 9978 74779
81000277fdfdf 826794 419037 413079 399686 449884 134427 292467 102126 81645 231210 163290 110508 386503 446249 426472 349488 672190 213279 63345 566194 72495 77070 350868 424995 1477 344827 81645
840083ff7dff 643640 113850 227700 415705 339900 1398216 646705 404401 96192 241523 404093 161481 167036 362754 707839 531054 83518 518777 351741 1314334 210630 69519 105315 670889 224400 39695 184705
9000277fffff 7120843 2225425 3074430 4084230 1982424 457430 2093410 2847683 1032451 768565 1075717 1537130 980850 94940 2532828 3644070 2444390 2532760 6435714 1749746 940728 4678139 470364 235182 3521727 1376420 688210 1932920 131710
a000907fffbff 456234 180477 204553 252705 196968 131328 356426 100721 75543 322074 300857 37204 38112 237645 156401 308849 208592 254944 113058 50365 175079 71452 100978 280777 618838 156401 65688 50365 19749 252705
8000203fedfff 2277180 257459 514918 1029836 550210 729152 720626 5043215 391988 195994 2970612 63350 130861 754731 1264990 1509462 2306824 2636558 91307 520188 1520418 734012 299490 3237421 712100 712100
23ffddf 1163 146 354 708 253 360 366 24 48 48 79 31 628 296 124 809 416 208 104 806 127
88000c7ffbbff 134183 108361 182286 108361 315811 295700 215270 179382 38734 25398 139582 38496 58240 118498 161114 51402 185352 178150 128030 483506 91806 30184 58602 236680 34436 34436 34436 77910 25398
3fffafd 77322 15542 17512 8756 2846 39511 1423 10002 45228 4378 6087 31345 24348 17351 13983 15792 3826 3410 9606 5229 2047 12174 77322
88410477ffef7 1486825 704741 910154 769887 885594 816783 777950 347504 914216 783521 313969 71779 710305 499328 993092 344445 797738 689607 439226 1845114 437758 392631 1490121 499328 249664 88786 301429 188845 347504
8f610277fdfff 731260 378266 378266 363076 379358 359060 320782 403633 25636 169274 226568 312752 108493 352994 378266 393456 346794 424928 432826 268311 503790 232270 200772 622017 375948 21390 25796 2318 2318 4636 2318 1159 241111 169274
3ffafbf 1080 54 108 216 1168 15196 4437 7760 4437 584 7706 1912 886 5876 3088 300 1544 4813 1544 12573 1544 772 7894
440083fff6ff 93467 15405 30810 57228 66608 179012 122203 52472 143556 16652 16652 4696 33164 49594 13784 57240 74344 33012 265511 28620 14310 174518 14310 30962 13176 4392 8784
84000a77ffeff 3692123 703600 1066810 1623035 1625812 5239401 2377829 1245302 562318 852414 1124636 76318 160809 1136440 2031664 1153821 1941876 848703 1389557 5801262 1707526 1127334 837238 2053368 340390 170195 873795 837238 547142
9840207f7ffff 12013577 4133460 4969654 5487853 3861232 4743193 2882538 9173027 3736436 1764921 4623844 2604825 365550 838861 7041256 3297266 7806899 8792196 5104641 2207731 8257586 4558367 2430544 1316179 8708584 3297266 1021883 1154189 2862239 100907 201814
800027ffdfff 1694044 452341 632218 855740 772972 386486 193243 3045040 352755 195920 770730 435466 97960 537370 976797 408696 938508 1142643 1474527 234627 1547951 757780 378890 189445 1297681 272464 136232 408696
3fbafef 907 101 202 404 8324 2296 4568 4935 1142 384 2239 806 1612 1612 2420 2014 1608 1007 9380 1210 605 3228
3ffffff 238108 49441 98882 197764 296348 1057433 205776 102888 391011 411552 386920 674958 94719 92718 188667 92718 185436 284616 152105 182056 79496 390683 1198620 142308 71154 1145223
2a6ceff 1311 176 352 704 97 7316 96 48 95 2229 4058 47 1088 4258 497 47 2129 8416
2fd3ff1 467 934 3721 1032 12347 2064 6079 369 836 1742 467 1868 1379 5964 2369 2982 1491 9559 3512
2f9b7f1 1036 3400 5444 8020 4010 26879 16040 3305 2722 1700 664 5472 8316 16632 2079 4158 25713 6122
3bfb7ff 149695 39752 79504 159008 186314 977536 372628 142348 71174 500198 381616 284136 35203 74740 140812 202108 263404 224656 247204 494408 988816 101054 571504
3ff7fff 2684 351 702 1404 124 6844 35796 17898 1624 70656 812 248 11073 554 1779 2216 3792 4824 544 18714 35532 136 67136 1896 13093
8240983f7ffbf 16391651 2138747 4277494 7361999 5191166 14979999 3378944 1915030 15774758 4886384 9436574 2116550 542647 6176881 7533376 3363577 10618126 3996877 3764194 7528388 3018262 13944552 7696882 19665534 6486783 225558 451116 1192989 1194830 4775638
840412777ffff 2925534 487663 717592 1048583 801409 986288 1602818 1259152 904736 452368 3775770 2070528 244191 148906 935671 1611028 982225 1593569 2415252 550320 1840616 1482786 1700770 4015489 257734 128867 1150007 114352 550320 1100640
3beceff 4248 634 1268 2536 824 9901 1648 2028 15588 4721 8618 2124 1490 4248 3973 856 7892 9046 4523 626 17236
4000a7fff77f 1251566 321427 507120 810639 762753 2086337 1136212 715248 667300 284053 287794 11242 480059 574572 248569 881009 94917 736952 2043022 368476 184238 1850839 184238 1172316 135734 67867 389294 592895
3f6dfff 7672 920 2838 5676 3680 19454 7360 2970 8912 4456 49161 27970 3099 3836 1918 7672 8102 21682 14484 28968 3621 7242 46643
2dedfff 3198 508 1016 2032 866 6034 1732 1480 968 484 242 1382 554 1599 1091 3198 1387 583 6489 688 452 5009
8c000837ffeff 31222076 4217665 8435330 16870660 12433898 53116388 20650131 8624100 5874628 9743144 11749256 1198001 931220 12050541 14022650 3724880 23169862 7336220 15994759 48883232 17124444 11037792 7169276 22690401 13770796 8819656 1650380 3300760
9800127f7ffff 10336124 3998608 5034030 5623281 5753473 6026745 18596574 9894582 2959601 1346722 5535162 5235893 384890 91686 3624870 5584146 4811523 5676461 9025015 5703722 20416631 7414262 3995602 2190115 12191652 2963186 1481593 2158908 6026745 192314 384628
3ffbbef 80 10 20 40 3760 1768 4068 3536 1017 2255 442 206 276 412 492 104 1396 2300 698 7019 698 349 3046
3dbfcef 132655 9233 18466 36932 204552 53524 104544 63114 133810 26136 26872 77240 73054 53744 127608 68868 10128 32516 30598 34434 247904
3bfbfd1 19 15 32 320 64 396 218 101 16 15 4 60 15 64 92 108 244 122 61 396
3a927f1 1 2 24 4 78 18 41 2 1 4 46 18 79 9 13
3bdbdf1 455 74 756 148 2663 364 288 1302 37 37 492 74 504 1328 455 664 166 332 2035
3bbbbf1 62 615 2908 1230 7433 2460 994 2908 2012 402 340 928 189 3032 2101 1516 3774 128 8212
88010036bffef 6750 229 458 916 10900 3883 6744 6584 2704 4732 5046 801 1862 3709 4674 3724 5556 5639 3960 6036 4370 10217 4056 1352 2704
240027efdebf 3196 1021 1536 2156 1526 1935 1636 1308 1540 1145 654 1598 1083 916 2786 1117 3494 4300 164 82 41 2072 506 253 157 602
3fbf5ff 540 97 194 388 236 760 472 750 116 118 118 110 443 110 220 792 268 134 980 134 232 134 232
2f77edd 62633 31586 63172 63711 222034 149010 44400 71883 80055 11100 4600 26447 18400 88092 119229 27410 198148 77110 38555 201593
39b87f8 5 10 256 104 52 196 244 31 40 37 82 80 140 459 40 20
3ebadf1 32 171 124 342 171 167 1985 1072 96 128 192 21 512 128 1003 128 256 1600
82010036fffff 6818164 662616 1325232 2650464 717108 5401501 1472520 1086720 1407587 3645960 8065424 3921244 699148 298636 2739864 3117048 1194544 5181092 2334917 2793312 2413259 4767332 3718544 9315140 3370676 700920 2669756
a40027ffdfdf 377595 218074 274036 301130 368048 39824 440740 136584 114360 308504 248960 57180 159521 162112 246942 234212 225345 337091 128564 436020 227472 113736 56868 557152 162112 81056 3774 216478 22916
9200087ffffff 121428 36708 44249 59331 48171 102292 71939 24610 34616 8756 54966 34616 8756 4402 56432 61857 37971 79295 5400 54977 45946 35278 78650 45946 35278 109006 29167 32358 12305 24610 24610
82008a7ffffff 7108756 915304 1767936 3441864 3123156 6182851 4331600 3581620 2177550 6974827 6885360 4014847 356846 576052 2760032 4072144 1246112 4912676 2615971 6383664 1863568 4454315 1433050 4643940 3290042 12610951 62672 31336 946640 1863568 968072 1936144
3dbffff 163492 27474 54948 109896 56300 172540 112600 12221 11982 46778 37256 158031 28150 15748 76922 43348 62992 194988 88388 44194 22097 93910 44194 304887
3fbfeff 107954 17023 34046 68092 28230 113764 56460 24597 70158 49194 54277 14115 8010 54782 28139 32040 123974 38440 39973 41506 35918 71836 19220 144072
3bbfdff 82352 15331 30662 65968 49584 150052 99168 49584 94536 30662 167674 24792 14054 66901 18818 28108 119748 74796 29844 59688 81978 37398 329032
37bfbff 331528 49867 99734 199468 67408 576772 218784 109392 54696 220424 437568 44200 73302 184395 170568 146604 478132 245280 12428 91980 61320 122640 823192
36edcdf 363 82 164 328 293 997 278 834 592 82 151 130 417 834 263 417 417 109 1275
3fdb7ff 724 180 360 720 2948 11464 5896 7051 33544 8206 16772 11432 754 1298 1508 7951 4494 8988 8517 4494 2247 27225 31821
33f37ff 20955 5238 10476 20952 36340 175544 72680 146544 73272 462724 226124 134884 15717 62868 36998 2666 99540 162082 332626 453016 220220
8000083dff8ff 300805 39640 79280 158560 70821 509056 131042 65521 350878 161604 6599 133048 134716 13198 259497 139060 136384 2671 68192 350878 68192 554772 10600 10600
3fb37ff 16133 508 1016 2032 4124 129572 58173 198112 99056 1016 338051 115330 15625 62500 31190 44333 57476 114952 110690 14369 322456 189532
c001083eff7ff 3192690 400797 801594 1603188 1138652 3769620 1876507 1331408 1412852 1266088 3612013 1278080 112522 1202645 1476726 450088 2292768 1342784 1750807 1119324 1863676 482249 3423292 6166608 464494 1119324 374972 1208846
8040227fdfff7 5146695 2327060 2332040 1826948 4590612 2325186 18287696 4504720 2252360 1126180 10148793 4507184 913474 1627737 2600504 8317976 5521875 8681830 2284428 1997576 5181092 4840309 998788 16409885 2322080 1161040 59760 1180960 2361920
2eedeff 98886 16108 32216 64432 29978 158528 59956 87696 24720 53447 46938 6180 35025 47753 130531 15261 60481 208133 37668 18834 125399
a000403fff7ff 1338450 164872 329744 659488 373686 1293524 747372 1165000 4996300 1894776 1272709 1272709 63066 567244 543268 252264 1071422 367708 519292 1305260 1438392 761436 4876309 761436 2981533 435224 217612 217612
37f7fff 99102 11928 23856 47712 12786 107132 25572 27288 498019 96696 83052 275588 27585 18342 68832 73368 119322 28172 53148 274208 26847 137104 68552 468421
9000483dfefff 2298119 286506 573012 1146024 679155 2552100 1308424 1932601 3896854 2407351 2423177 2053584 193061 1096038 1108636 386122 1999015 945278 1121234 2945405 2439003 2423177 2357068 4542870 111235 2296116 116392 2290959
10002a7fbfbff 75787372 11479232 19264216 32987060 30593716 93241880 47861076 59635576 46005428 7248337 32003315 14496674 3428496 23756508 40817384 19255356 42237396 60707576 39787652 30976570 121700423 20718266 10359133 56859122 3694248 1847124 13326356 1648880 20516608
8400883ffffff 22423745 2217930 4435860 8871720 5408009 14390344 9512346 10389920 10333604 25871723 16293032 11583620 426050 1237235 8023568 10945012 4948940 14809901 6735218 13866456 18787744 4715182 2312481 13736732 9763606 32275828 1303672 7382048 2895240 5790480
8201083ffffff 78880 9183 18366 36732 22912 71622 40672 49850 43286 40004 100308 56414 6834 5790 33961 41526 11580 62132 26486 45060 69202 36722 52184 8120 59526 122774 19900 36722 6772 49850
8000227ffdfff 10038712 1532639 2532750 4266708 2443490 3532114 2536180 14517653 6160984 3080492 1540246 15591268 749039 3178095 5860506 798792 6089926 8775758 11215820 1216317 2860064 7370588 5965418 715016 14475975 532528 266264 1540246 2339038
2eeceff 22079 3211 6422 14545 7011 32525 14022 23315 52494 22678 31334 5833 14736 25481 7368 23639 43594 11379 21797 75809
a4000a7ffd7ff 151500 31163 52412 89953 76281 289576 116442 122398 70829 98182 40824 22101 54291 75960 14871 103625 19656 126134 195304 114649 65823 183769 65823 141756 9914 4957 36120 16997 16997 16997
3eeddff 8152 1197 2394 4788 1424 8905 2848 12436 17241 99347 52652 3109 2669 4286 14442 2143 9104 26741 53482 1883 3766 95977
88050a77fffff 12917810 2016967 3399020 5845669 4682185 19744286 7029946 8008991 3314887 4782758 9099844 8089645 116418 994096 5154449 7375404 2940563 8997345 585760 9913816 10186479 8981317 10465188 7623973 15830036 634914 317457 2334424 4331132 887580 2835169 5670338
8b68127ffdfff 21368 10830 10968 10822 11356 10934 9686 12702 1154 4966 9254 8172 1324 10538 10692 11114 10288 12070 12750 7238 13134 8646 5482 3900 17684 11187 1224 320 165 330 330 660 330 8598 2318
25f9ea9 148 176 448 1717 1239 224 628 896 648 324 500 404 484 381 587 2148
3bfb5df 17331 4806 9612 19224 21117 89942 52580 26290 84043 42234 3367 15892 6734 24065 15728 29032 25668 51336 6417 72812 116128
3ffb7ff 455 130 260 520 260 130 1659 1820 910 455 3120 585 119 206 476 330 1080 119 416 1534 1027 104 2852 2041
3fd9e99 1852 221 998 3144 7064 2159 1766 2552 2500 427 740 1350 1054 1190 2380 595 4520 5000
3fd75d1 426 568 1421 11368 5684 21315 2842 284 142 1136 1241 36 72 6293 9320 18 21816 3266
37d37ff 101 56 112 224 112 336 448 1568 784 392 2688 504 45 180 44 176 252 1288 1008 2764 1568
1581bc0 1 4 2 1 1 2 1 2 5 3
fdb7ff 6548 812 1624 3248 7816 60656 30328 15164 121133 1431 14008 812 660 6396 1320 1370 40526 66128 685 131571 14924
3fdbff1 588 132 1851 264 8062 1754 3737 66 100 33 132 656 328 1015 3732 974 1866 933 6490 164 297
37bbfdc 18 36 822 6558 300 5429 3053 610 75 1644 584 566 1168 584 1770 3082 885 1541 5279 3086
3fed7df 1270 235 470 940 610 985 4120 2060 470 7255 1500 635 400 680 590 629 668 3062 2436 167 6960 3688
3de9fef 13770 428 856 5944 1560 19824 9912 4956 28557 4956 37707 2692 17574 9642 9150 18300 19026 4575 9150 4575 39170
37c9fff 16808 3996 7992 15984 4820 11654 19804 49912 24956 180945 80020 7049 28952 12812 15494 30988 52704 108648 12117 189685 30444
3dff771 2226 2768 1384 8907 11378 5536 4175 346 446 2226 446 892 1338 1342 2209 7052 3526 475 12762 4006
2fed7ff 26212 3888 7776 15552 940 3952 2478 4016 2008 1004 5554 5896 10231 12093 23041 3171 6342 1576 788 3368 394 18272
36ed7ff 35256 5388 10776 21552 7848 10308 20826 75456 37728 18864 141668 22788 14724 15144 35256 19932 9966 57761 65043 120120 70512
3dbbeff 156 83 166 332 166 1668 936 468 685 152 1525 121 156 83 926 576 508 90 127 1373 254 2365
36fbfff 9599 2973 5946 2973 27827 11892 4564 2282 1141 16571 1141 2821 3182 6648 13130 8364 3360 13440 6720 13750 1680 1680 24140
c001203ff37ff 4945 2481 4962 2481 23933 9924 9076 11782 9168 6406 18820 4480 2464 18988 2464 9856 17460 9732 3644 10928 1486 2766 28670 1822 3644 1088 4378
80000277fdfff 1035840 256832 394476 610170 384958 453490 480048 240024 120012 1899923 120012 692697 111550 447488 450708 178782 835382 569754 624028 499520 1124384 156007 183621 1730358 119188 59594 178782
2a3dd9d 1468 32 2560 8940 5088 547 4125 5568 728 4220 2720 1220 2440 9415 345 8696
33bb7df 5010 1352 2704 5408 7035 21188 10348 5174 33656 15308 14070 2806 6464 5612 9393 4760 13174 26348 33656 19040
33ff3df 336 48 96 192 96 420 96 48 356 48 30 213 45 120 81 213 30 140 288 180 396
33fb7ff 153 144 288 576 288 1648 1152 896 448 3072 640 512 105 96 228 972 160 640 1088 2176 2176 2176
fe87ff 9 3 6 12 15 156 78 558 297 39 27 6 36 136 318 26 68 436 174
3fdaff1 6 22 50 44 22 153 100 11 2 2 8 4 14 52 104 13 26 181 2 4
33c17d0 68 529 100 50 319 424 136 59 118 184 309 708 248
3bbf7df 10869 1728 3456 6912 2955 4182 5808 2904 18324 7434 4908 353 5964 2824 1412 11575 3044 6088 12564 528 18802 6326
3ffef78 10224 40044 20448 20874 10224 12780 5112 20022 1234 3428 4936 6444 3782 18212 9106 4553 15203 4553 43319 2468 22490
3fdbff7 254 104 208 1136 2601 2272 1136 7941 5208 568 416 26 50 200 400 779 2716 5432 679 1358 9406 100 750
33fefdd 2152 538 1076 3694 18975 3176 1588 8325 12664 397 712 2152 174 1424 2674 3544 356 5531 7518 21768 6732
3dffeff 19388 2982 5964 4490 14560 3882 1784 363 1635 446 17908 1868 2236 15678 8944 2210 3328 1378 2184 1092 546 2990 4472 30212
3fedfff 34492 5452 10904 21808 9124 12796 14688 34026 6012 125530 53364 3006 7568 16165 12875 34492 11556 15037 18518 72924 6074 9259 57755 84115
2cfffb1 124 720 2148 1074 953 598 487 671 537 184 124 184 368 552 1348 66 2823 38 1625
37e97df 532 78 156 312 299 1154 137 539 13 26 598 454 325 248 282 402 564 201 240 1128
37f75fd 2669 653 1306 2294 6497 3282 3822 1147 2897 2457 653 2669 1306 2612 2555 1306 653 6610 1306 2669 4685
37f75ff 509 18 141 282 282 1162 282 722 141 141 406 105 491 210 420 349 210 105 968 105 246 877
3fff7ff 17799 6324 13413 26826 3999 137088 27064 13532 6766 72351 71927 35853 4793 11475 4028 9586 15144 26869 35598 65585 17799 17799 17799 116790 89677
37e9ddf 3371 397 794 1588 1109 19376 4048 1036 3252 4844 5470 2974 2067 4134 5294 2724 1314 5602 12652 8524
3f77ff1 171 122 752 244 228 2387 456 1344 57 260 35 136 140 302 468 1336 155 668 8 2517 256
3ff5ef1 1240 1210 6423 2420 2940 1210 1537 654 1900 1240 547 1094 948 2624 1312 656 2386 656 5591 2480
337befc 538 1076 2584 8608 5113 10226 40194 21702 626 2152 723 185 1446 2707 5784 10406 20812 42960 7796
35ffdef 46647 7210 14420 28840 14856 110667 29712 11601 28840 30584 11033 3383 28398 7656 13532 19408 33384 26327 16692 40441 91776 53413
c400283aeddbf 213296 16120 32240 64480 39877 131726 42808 2242 8355 7952 42572 143684 53492 35159 56060 15904 5500 3871 20178 267820 15274 7637 1121 2242 19548
3fff7ff 1664624 259205 518410 1036820 409016 558827 948344 593774 3030456 239204 1515228 859868 28331 666221 710867 113324 1721286 777984 665618 553252 941186 276626 138313 1414337 3626431
8001203ef77ff 11274 846 1692 3384 1692 846 21186 4628 3298 2305 6528 1839 1567 8861 6268 9912 8861 1567 1776 3561 198 2760 14187 656 1312 1968
8001283ef77ff 275892 23989 47978 95956 60686 895257 166496 201844 157208 116128 274716 41352 83210 168693 332840 490168 63927 254176 75048 150096 8492 146540 584312 25416 37524 75048 137988
3eff7df 35507 3320 9166 18332 1157 3044 1720 860 430 1494 5658 799 18952 9910 3196 35369 1736 868 276 552 236 944 7850
8001047efb7ff 35347 13117 23292 13117 82304 43642 16133 14512 12360 11284 37611 4890 15196 40368 27202 8611 33334 24713 10208 20416 5911 33852 87798 2942 2942 10208 16092
3dfffbf 231874 1046 61880 33286 16643 57506 4692 8500 9384 2125 128550 8583 9282 97082 64676 32270 18071 32334 15232 7616 3808 20009 32338 231351
c400103bfff7d 15745037 3534533 7069066 4602893 3126770 11573130 935495 1410214 1870990 115194 662568 834476 10020720 1355308 3337904 4844002 1901402 952711 2398892 1674165 1199446 3396398 18730466 1425936 224711 724727 476498
c0c1047eff7f7 6714426 2426495 3283930 3460468 3066986 3587702 2925722 4202705 3403705 9611708 2442189 636716 3651215 1569060 1913400 3740856 5127382 3228446 3735113 4595243 482352 7409096 9037157 1569060 784530 2604705 89047 664755 2874983 1329510
8001207efd7ff 2949674 1075092 1198284 1444668 1009040 942988 852891 1019820 568656 323492 1401029 273734 1416098 1410384 951900 1880296 1616770 1362663 323016 744892 87957 469320 2796072 951900 39164 78328 1069392
8002427ffdfff 460750 132540 208722 332907 233243 305767 374633 333847 347112 286074 218049 519263 78607 230375 154193 84537 432571 160719 436229 419671 343624 159426 262165 29647 1118357 56358 28179 75012 150024 309573
3ebdff9 908 674 2428 651 651 767 883 342 7738 4182 440 778 2090 1286 482 1608 1492 4366 804 1930 4828
21e97df 3819 693 1386 2772 2479 14076 4606 352 132 44 704 3126 3065 6130 2402 9608 6732
36c15ff 28 28 56 112 364 182 91 908 182 616 196 217 600 304 130 1200 312
2c00b0 2 1 4 1 2 4
3ed9ff8 95 728 364 1738 1048 524 3442 1368 1361 650 190 95 380 994 2298 620 2480 3881 380
3bbbff8 312 6964 3482 11860 5256 20309 3548 7096 13616 4369 270 582 540 498 7880 2160 12395 18060 30980 3447
3fffeff 1914178 214600 429200 1061398 827220 413610 2642113 593042 1183532 458149 502688 208618 351834 1102258 1152152 703668 255184 1712414 260905 59790 280162 305140 140081 1100918 3023842
3fbfbff 75126 20844 41688 83376 91626 52768 90240 593070 88854 187125 297727 56596 38054 37652 21424 109368 151234 193100 61946 96550 48275 324254 75617 521566
3cc1ff0 340 164 58 678 82 63 86 111 82 152 420 73 146 767 106
3f81fff 52 52 104 208 98 6260 3682 1841 12796 1104 1834 1815 364 2592 7577 786 3144 14368 1373 370
8100026d7df7f 52874 22611 28806 32988 38438 1679 22134 32856 16428 8214 89794 22136 17873 28806 24624 27538 70191 31898 37166 44414 86448 16416 8208 22244 2380
39f2ff9 22 11 6930 2464 446 12841 1232 616 1489 392 22 77 154 3902 6844 77 873 13534 960
2000483fff7ff 184342 35000 70000 140000 52792 184626 131250 91583 451779 134749 39667 122792 14800 107000 27542 59200 90858 155758 259600 133041 19471 129795 305671 136644 199200 25958 51916 77874
3fc5dff 718 213 426 852 5352 2968 1484 11118 584 1034 450 1120 505 2896 6376 362 1448 724 1174 11666 1168
3fff7ff 169533 13504 27008 54016 52544 26272 301322 38006 292298 49740 99480 91584 11549 31632 135946 23098 78586 134074 62390 116008 53794 58004 29002 178222 303002
3fff3fd 30335 9862 19724 23157 18226 53180 26590 13295 88134 9113 2106 15798 2569 8424 14279 36124 1968 29542 44805 492 52994 12235 70280
3ef1ff0 70 220 110 55 270 55 363 30 53 43 86 172 178 45 87 43 406 166
3bff7ff 64012 6318 12636 45980 38993 49578 64012 32006 207681 78446 16003 27948 10354 31560 15780 20708 25636 51272 44643 121292 13844 203104 15051 90369
2000903fed3ff 17050 1171 2342 4684 5306 4717 5648 5152 3352 9683 2944 8603 7276 542 7033 1524 2474 5182 227 4040 7942 17206 776 1552 2328
8100027ffdf7f 59924 25524 27914 32266 27998 22190 23892 22944 11472 5736 60042 10036 29620 27914 23562 36534 34490 21172 30728 18520 12961 36715 4630 53092 23134 428 7854 15708
2f59fb9 16 40 20 278 278 20 336 239 38 20 54 116 142 122 232 200 355 64
37e9fff 16418 1611 3222 6444 5740 2870 34211 9610 1870 935 17115 14393 2357 14807 7148 14296 9897 31812 7776 8404 3888 18768
3fe8ff 124 18 36 72 36 18 176 20 4 2 71 33 8 39 117 2 228 4
3ffaff8 2964 1482 15101 5342 2671 15440 7720 5928 3412 424 1696 3392 5026 5201 1758 11743 2682 3922 19108 848 4260
3cdbff8 944 4060 3176 1588 10052 5408 794 1888 1809 379 436 779 1558 3116 6232 10906 779 5420 872
3fbffff 13372 2075 4150 8300 3228 9224 34824 17412 121742 66420 8706 8848 14701 1702 5551 4044 6808 16776 26744 70900 6686 9968 126726 8388 28709
3effff8 2588 6134 3067 28053 3067 16140 9680 4924 3714 1294 200 1767 2147 2633 5266 11913 7807 7807 28595 6065 400 4061
2ff8ef1 8 880 440 220 1429 331 442 444 8 32 64 292 836 81 260 1559 626 436
3f77f5f 604 84 168 336 672 1260 2352 150 10447 5858 597 208 312 832 416 1104 368 2236 5450 559 1118 9925
33f34ff 1116 459 1653 3306 851 15097 8004 452 348 1518 1392 4098 7848 696 1392 14468 696 348 1866
3ffbf6f 2828 236 472 944 236 1312 2152 648 8901 5346 847 288 2304 1152 576 1284 576 960 2468 4360 569 1234 8151
3fb3fff 914 308 616 1232 616 4720 7300 3650 26143 13984 1825 2464 616 606 2424 4848 5404 15482 1607 1580 26933 1212 4292
377b7df 1995 286 572 1144 1399 4790 2754 1377 9617 5508 2512 181 1890 362 1251 2140 3114 6631 635 11376 4374
3bff4ff 11179 1471 3068 6136 7 1086 2485 1902 162 633 317 6065 3200 1268 11143 670 335 4192 144 18 72 705
3dfffff 15065 1706 3412 5282 12980 6490 3245 19272 3245 15594 662 14798 1747 2101 13130 8404 3678 7356 10510 3678 1839 1839 22602 4202 24159
3fbfffd 26305 8344 9428 4714 3792 21024 10512 69412 37334 5256 16688 2357 1237 6828 9896 12964 12042 19136 42608 5268 918 66984 4948 32337
10004833ef9ff 802349 75848 155228 93316 26596 45000 29178 16815 86004 435618 42291 55613 444904 222452 89832 66212 4452 55975 13214 111226 744363 2226 4452 6678
3f7fd7f 19700 2946 5892 11784 3868 4790 18164 26220 149289 79310 4541 564 7702 9616 1128 20828 12998 376 40152 80304 2613 5226 144997
3ff3d7f 3 3 580 3 673 1160 3516 1604 2006 2320 1024 574 1046 198 1148 2296 574 1018 172 214 574 5078
400103fed7ff 51732 4674 9348 18696 16916 10120 86450 19726 7458 22366 7958 7958 10238 36820 20476 37628 21550 82610 10238 5119 27985 5119 5619 3324 3324
3bff77f 714 136 272 544 272 136 714 374 476 136 272 98 339 301 232 163 531 116 830 116 1102 58 160
21e7dff 67 8 16 22 11 79 28 24 8 8 23 8 22 37 52 16 64 88 23
3ddffff 2059 179 358 992 5232 496 248 6278 248 3008 1626 1432 2040 2240 1120 1480 1840 3680 1890 460 920 920 4970 4676
8000903f7bbff 121 119 238 119 717 476 1102 360 302 966 748 248 318 320 596 318 636 244 488 176 312 556 1552 232 244 476
82000a7ebffff 547022 112348 189302 325513 265971 506756 106409 79781 79781 79781 481299 401897 125814 9340 215386 245342 90451 403735 281597 228444 401518 228444 292995 904422 35394 17697 182317 53153 182255
2d7bdf6 76 231 1919 614 2512 1228 1830 1222 2456 947 1028 1025 1539 1028 2056 1022 511 505 4321
37dbf50 196 112 471 96 148 202 37 48 48 148 96 88 248 3 124 62 397
50002497f75f 3504 1335 1612 1637 2154 2320 1160 2237 1160 1160 93 964 2170 1959 1306 4029 5521 2237 1058 529 124 1463
3ffb77f 1060 696 1392 2784 1392 10598 6572 1988 3532 1643 2637 1368 1004 3464 5058 684 1732 10574 866 433 7596 433 1082
500027fff76f 706190 156846 225068 317200 50861 340516 296077 351014 170258 170258 25084 206724 406160 233272 191140 371433 152912 365543 76456 38228 515061 38228 164047 88624 44312 104696 28240
3eb5fff 100 98 196 392 196 1846 98 49 115 49 1457 1070 98 2 572 1144 440 506 682 286 286 1846
80001037edfff 59568 6038 12076 24152 20436 15164 99894 7582 3791 40647 3791 9553 24942 13934 39596 27868 45844 20910 11398 31094 17160 17160 102670 9892 9892
3fff76f 4222 362 1181 2362 502 1224 1267 710 306 612 154 2342 1215 308 4354 176 88 1041 44 22 2305 22 677
400047ffbd7f 62813 28161 47362 28161 129275 85764 48464 22686 12116 54998 12116 18650 60914 39498 9662 47608 32764 149072 16382 8191 42993 8191 97991 8960 8960 17920
3ebfffd 716 182 104 52 221 26 13 106 13 258 397 26 36 276 222 168 136 161 68 152 68 111 716
880110377bfff 14217 14007 28014 14007 152506 56028 133065 80361 76799 48428 88070 79171 12820 49487 49697 84208 31460 98974 87469 71095 92342 70385 162376 31695 40947 24214 48428
400027ffd77f 29172 12050 13838 16082 14002 14622 17796 6584 15052 7741 7741 13546 13838 11594 18162 15462 13528 30892 6764 3382 19591 3382 4539 10262 1332 11594
2affd6f 2301 468 936 2272 2243 7888 3146 5080 6154 3146 203 1624 812 406 1742 1765 5548 7154 1072 13308
3beceff 103890 7631 15262 30524 23424 11712 172243 46848 77440 40391 38546 18812 77447 37624 75248 47659 130624 60012 25390 12695 82400
23fe4ff 275 44 88 176 88 44 412 77 66 18 180 69 36 71 288 9 533 34 32
3ff9fd9 244 475 706 6805 1215 3296 4052 824 1605 1820 1070 351 1164 732 1113 1774 2816 887 6978 366 3791
2fa9fef 320 148 296 604 1108 4434 1306 653 5410 2612 910 1999 184 124 2958 368 2449 1940 7760 4017
3fc1dc0 34 10 14 7 24 7 22 6 12 2 6 9 6 33
3fbbf41 339 544 2455 520 852 1334 213 113 452 226 226 306 904 419 612 320 306 2373
2a00e00 4 1 2 2 1 4
3b32cff 2550 1044 2088 4176 901 20501 11364 1183 2379 582 1506 6024 11202 21691 1692 846 423 3384
3bfffef 5454 176 352 704 176 764 192 984 14028 4173 7642 492 392 910 3976 1568 784 472 644 616 7226 3613 1128 13808
3ff3fef 414 178 356 712 1133 3072 1536 768 5405 739 1424 89 236 944 1888 901 178 1890 2836 89 3695 472 2697
3ffb7ff 39965 4030 8060 16120 22102 276 74432 78204 39102 6292 156132 40174 3645 39580 7290 17428 27566 7612 22520 45040 72652 5630 139826 96100
3b6ccef 1156 31 320 640 124 248 176 88 52 578 289 1136 20 512 80 40 20 160
3f7f7ff 37898 6320 12640 25280 3160 9502 41456 19004 25368 10748 4751 7243 1034 13496 19116 2068 35088 7218 24736 12368 6184 47051 6184 28827
3fffdef 9574 1930 3860 7720 5866 17826 11732 19604 77437 43118 2933 978 154 8468 1956 1260 12896 12054 16782 23564 30346 3923 11782 77437
2c00d 4 1 2 2 1 4
2aece7f 3172 432 864 1728 284 136 240 16694 4251 8366 1644 1096 3404 548 148 8448 4131 16748
27bbef7 1368 751 2482 11664 1241 2348 4964 724 1656 1448 414 3671 2074 4964 2144 3181 6712 1864 932 3518
8c011037edeff 3617676 327664 655328 1310656 1073496 700580 6059521 1373353 516048 1322872 831227 346810 773908 2516104 1547816 2690936 1447853 5601205 963846 644276 363417 1585870 327664 200869 404696 41279 82558
1fe0df 75 10 20 40 20 91 5 3 32 30 12 10 58 3 113
37ffeff 5329 342 684 1426 713 5278 2168 1368 222 816 444 204 1480 2199 1308 417 3356 792 1860 5128 792 396 198 1068
3fbbff9 30902 26016 126608 19346 11260 5630 19024 3174 52032 37721 55083 43476 12574 25148 50296 3444 6888 3062 12248 12574 123413 93673
37fbed7 736 736 1846 9870 3692 892 1048 2276 2415 1138 2630 2256 4512 1256 4132 1128 3866 1272 636 273 2688
84010037fff61 1705 5 4453 14867 2950 2980 7821 730 975 1460 730 730 1710 1945 621 7784 211 3922 1971 13452 30 10 20
8400027d7ff5f 3287577 1461143 1724828 1653469 2109480 2159088 1165258 966826 2767128 1933652 741390 47173 968853 2007866 1984879 1291804 3645608 4738654 652490 338154 809658 3484700 1197458 598729 829361 966826
37f2aff 462 204 408 816 316 3551 1938 121 60 255 258 1032 1914 105 210 3697 300 150 75 390
8d00027fffeef 3965720 979355 1360182 1822572 496027 1795852 923234 569582 1927920 1139164 480492 103158 1229015 2252720 1310424 1138540 1498429 917068 3063620 181054 440960 694914 222464 2407734 598528 299264 667392 224448 1984 3968
3f77bff 1720 335 900 1800 900 5539 2260 1130 565 3620 3830 450 692 923 2308 4616 1075 996 2557 498 996 1154 7234
8001303eedfff 978020 102491 204982 409964 371850 251042 1657150 259132 168916 107346 589386 10036 442311 224039 651490 448078 697258 391006 231282 462564 204982 517580 1724347 130234 22888 45776 198898
377feef 4844 339 1316 2632 420 984 652 120 240 252 120 72 2530 1265 288 4808 180 2236 144 72 36 288
8c010477fbeff 3835218 1102475 2031810 1102475 6086528 3890480 1568334 20696 569652 1068448 1205250 17714 776137 2867074 1698314 591805 2540360 1682406 6337464 1607656 1302624 737882 2357358 173140 173140 737882 824452 86570 173140
3f7fbff 162936 2854 39836 23710 11855 31294 15168 7584 3792 19597 90716 6641 8840 68482 48632 28782 24179 24042 5140 13514 2849 5698 24316 161509
8c41047dffef7 17563185 7780754 10143068 7042106 8602095 8860796 2478068 3014486 11650841 5956996 2635205 1251431 8531000 5418440 10086634 8163120 7984979 5015100 17954702 2706382 4302743 1699206 12613863 5418440 2709220 71976 5116370 2045221 346015 692030
8401027ffdeff 335718 137776 159251 179817 147391 134622 162123 38405 91593 326357 162152 65068 153080 161163 138685 212243 193542 138591 387493 4332 91201 80957 83640 295346 116301 22384 21034 83640 76079
3fd3d71 1 2 4 22 8 8 11 8 1 4 6 12 3 7 3 7 3 18
800103f7edff 156552 21762 43524 87048 63704 105646 321060 186978 84034 154246 52823 11588 72578 50624 46352 133568 91098 57706 410050 98372 49186 24593 231662 24314 24314
3f7bfff 8390 1064 2128 4256 5152 9240 26184 758 15881 2452 17722 16823 2310 854 6472 3416 5068 13724 6578 3289 22380 6862 3431 40286
3ff7fe1 1380 372 17132 1221 5946 9661 2190 5751 4283 552 828 2208 1104 2112 3120 4244 6376 2122 12752 1056 11462
3ff37f1 95 46 92 2918 594 297 1605 1188 741 95 380 144 600 1056 460 320 640 2448 300 1133
3ff37c1 20 567 168 276 340 69 44 20 80 40 208 31 160 112 80 657 80 16
35f7fef 1870 129 258 516 74 3914 148 9126 1750 1676 4828 456 490 1251 1960 2012 1744 222 5016 2508 1254 8288
9000d07d7ffdf 194958 69394 66200 59812 29836 136230 60670 156488 87158 86026 45496 442 7116 91862 99174 101052 104020 106486 102930 81358 83374 69442 145896 72588 4250 4302 2125 27755 55510
3f6dfff 5632 252 504 1008 1336 2420 26184 8276 11419 1210 4125 2358 2296 340 5040 680 14276 6052 350 26359 3026 1513 9384
8400807d7ffff 81081 16506 19626 25866 18847 22496 74702 34982 30818 41012 63330 32281 1238 4295 29578 44088 30566 41475 58598 54718 17870 42374 31197 108026 13386 16644 10010 20020
3f7bfff 45133 2412 4824 9648 6140 9868 167406 42984 14148 7074 59592 93312 6004 3579 39142 14316 20314 91128 52624 14120 21570 16828 26312 168612
8000006d7ffff 805029 185288 213736 270632 139936 103393 645360 206786 265648 132824 66412 586019 190320 34420 330714 411447 294520 470168 492180 324510 357352 162255 933817 156840 156840
2a6ceff 573 78 156 312 51 24 15 156 3204 848 1672 297 198 615 99 1680 840 3360
a000127f7f7ff 869320 292232 357702 375261 660209 914805 3703322 1358527 1757329 1317786 476457 433084 40506 162606 600738 502167 171325 1152251 2107349 1256481 831047 3024092 831047 1836425 226762 113381 471083 405613 405613
3e7fdff 218758 31845 63690 127380 36002 44951 67212 248820 372240 2082884 1095020 62205 1622 65297 123238 3244 279854 181179 556464 1112928 41252 82504 2003425
880150777ffff 2174196 238794 340682 544458 681022 1123250 3910488 1905818 2080482 1462860 2765612 2307802 261654 175028 534942 1362338 837018 757950 2218246 2348646 1865578 2832528 2147694 4717150 136906 340682 170341 1490604 675673 1462860
8480cb7ffdf7f 3201568 1600784 1600784 1769780 1719286 1550906 1867322 1035819 1541209 1551211 1176003 101787 1600784 1600784 1431788 1820274 1887666 1234490 2132220 1106573 969409 1082055 1118679 2731737 1589380 157592 315184 78796 19699 39398 264690 780056 1155303
3edbfef 166 166 332 664 559 1952 976 1114 976 6494 3240 1328 356 356 712 1935 1068 1206 3548 902 2896 4988
3ea9fef 120 80 160 320 520 2838 1419 2503 1419 11441 5156 960 40 120 2502 2758 5806 1714 6856 7140
2499df7 331 133 266 5946 2664 918 459 416 4682 33 296 2330 3350 818 2946 6700
3efbdf7 5 6 12 48 4 16 30 4 8 28 3 1 4 8 4 16 24 54 6 6 2 39
35c1bf0 204 696 408 1608 816 453 483 248 156 400 800 2077 1171 312
3efb7ff 6027 1532 3064 1532 15147 5032 1096 1320 660 330 1544 1862 4335 3360 6720 3535 12460 1680 272 874 68 272 5570
3e91df0 1 4 40 20 104 204 76 8 1 40 44 80 44 176 72
3f41fe0 14 156 90 38 319 24 45 52 14 62 186 19 76 353 28
3f09fd1 112 112 1138 656 314 2325 174 321 328 112 474 1366 143 572 2589 224
3f7b7ff 8087 932 1864 932 16543 3728 10952 6524 3262 22368 2096 4194 795 6360 8456 795 3180 4472 13254 1380 5520 21948 15322
3ffcfd0 2392 17815 3746 4724 9498 1181 1196 792 808 824 2424 8126 1499 4444 762 2222 16647 404 1600
3bf9fb8 368 184 3152 26629 5340 5340 14074 1335 788 1024 656 288 2624 13576 2721 6788 3394 24143 1996
2040903f55fff 610 313 626 297 642 1597 47630 31266 16195 104389 11843 14895 16227 297 313 281 21156 61775 6387 28607 114947 12767 562 1124 313 1373
2000903f49fff 107 69 138 276 552 1035 29266 19430 10067 64680 7482 9189 10029 38 176 13107 38262 3948 17904 70992 7893 352 704 1056
8000027bdffff 2674860 749988 722904 280200 2867872 555720 4041500 2020750 21601629 2020750 1010375 11744742 6917392 1153736 771136 777072 5780552 2364376 5675416 10185224 3720239 9315513 1418854 16046564 777072 388536 1165608
8000027dfffdf 517730 156026 186384 184266 242864 266868 133434 66717 429862 66717 985712 96016 24322 130734 332316 285790 174312 381520 215212 309342 53803 555850 53803 815592 125668 62834 188502
3f93fdf 6 2 4 8 24 46 336 168 1172 626 84 88 4 16 143 286 678 40 17 1041 339
8000027fdffdf 5252521 1661873 1583858 557884 5323336 8114855 9015912 40067524 9916969 22287740 4507956 11166076 2103784 1486864 1739888 11024968 8493184 6836346 11062860 7620976 5531430 2765715 30462468 30328021 1739888 869944 2609832
c141027eff7ff 6868206 2390425 2506386 2244468 2484992 178799 1887028 1712568 1741888 1171032 3309316 1877172 234194 2606501 3911550 3705080 2472332 4131239 1599092 1007572 1700396 30492 1893176 5080656 2274464 130914 600176 362926 745744 1171032 725852
80012277fffff 156849 23272 39648 68952 49437 72154 89368 51874 68647 68647 101774 21162 5448 6455 55640 78378 36164 101377 104564 14380 85420 68647 33127 16376 216704 6896 3448 16773 68647 95764
8000026b7ffff 3683320 1119783 1618224 2304435 1601875 1773296 886648 218669 5042997 443324 221662 1293112 685684 173396 1918927 1092556 1625597 3353787 2142900 3839293 535725 1071450 5139398 621342 310671 932013
1581ec0 1 4 1 2 1 2 1 2 3 5
27dbab6 184 368 4337 2460 7532 1883 1108 1929 597 1756 3512 1194 1108 2216 554 2437 6427
de0690 9 17 6 8 5 4 8 5 6 12
3edbff1 738 1084 2260 2524 1262 1903 1262 9617 5048 1130 246 984 492 4228 2204 2845 4408 1743 6972 2706
20bb054 1 5 3 2 2 1 2 1 1 4
3f81e80 12 3 4 3 2 2 4 1 4 1 8 4
3bfb6df 12129 1296 2592 5184 3992 24292 1996 7052 7984 1296 689 10144 2756 6376 8804 5120 1192 10240 20480 1378 634
2000027f7f7ff 909968 120649 190410 304488 222116 111058 55529 541894 55529 1054452 113880 107927 22866 240451 576890 167796 335972 402372 83993 512558 83993 780798 96620 483591 50888 25444 76332
3fdffff 254266 27238 54476 108952 66304 180966 23656 11828 187623 161114 42023 5914 104102 13358 186954 53432 26716 128114 74492 82680 18623 37246 18623 227674 360550
2000027bffdff 778381 171670 242168 332578 156435 181228 90614 45307 235949 115805 155930 134911 14485 223416 469982 209698 251619 91196 30634 137209 22799 603711 130142 456085 101172 50586 151758
8000927bfffff 3480125 874543 1282054 1863560 1648260 2188461 2830704 1827096 1188044 6351456 498883 1050796 1337316 74632 1268136 1729846 999076 2228124 2425072 823488 4088124 1624280 548992 4654879 5956649 467032 233516 274496 548992 1524036
3b7aaf1 356 1158 4212 2316 1053 2106 1473 344 700 688 676 1352 5203 338 1768 205 1400
3af1e78 1164 2252 8641 3340 4696 751 4312 59 1640 3280 205 1264 1600 10051 820 6355
8000083dfffbf 1291802 158363 316726 633452 414730 1704290 66808 67080 215750 16770 1276736 110299 251090 371719 820554 694436 278058 183450 329624 164812 82406 381734 492348 2222575 290260 290260
8000027ffffff 239272 102468 137944 175400 145024 154084 207088 103544 789056 260092 103544 103544 36240 6482 129359 67955 126416 218740 148928 150784 478648 56080 75392 37696 297788 763032 66992 33496 100488
3f9bfd8 1342 671 2288 15605 3234 1617 10267 6468 2684 37 37 1543 3049 6172 2553 2057 4040 16160 8528
3fdb5d1 78 52 972 376 243 486 127 26 104 52 136 272 68 687 68 34 520 367
3fe9eff 27340 788 1576 8500 13984 22026 99822 30068 11013 60924 11013 27180 31900 13712 27424 22948 13712 6856 25911 6856 86835 78080
8000127bfff7f 24385171 3229891 4814696 7161763 7768244 5129457 27404420 1561764 4470396 3123528 1117599 6525755 1603055 6093495 15103816 8879849 9761392 4862093 6263972 3878176 1939088 969544 6772435 30565769 1645086 822543 2490670 4958299
8000027ffffff 5911581 2244187 2747138 2882422 3033209 5235046 3742321 17561978 2249596 8116948 2152360 562399 4240482 746507 2920887 1741236 5597882 4224649 4633714 2430925 4230794 2524224 1262112 631056 11462763 18272918 1741236 870618 2611854
3dfffff 4047 585 1170 2340 60 573 936 468 234 1390 234 2805 702 137 2229 1096 548 4118 203 604 1005 151 1868 302 3283
3f775ff 660 382 764 1528 2396 5844 1948 42168 21084 84219 10924 213 65 852 1086 543 1320 21116 41689 330 83048 21655
80400277ffff7 295360 94710 88440 39820 134678 642128 321064 160532 1048047 160532 755799 29776 73044 127606 100980 469056 106268 350330 468332 478184 292248 117083 117083 1070672 100980 50490 25410 126060
3ffff7d 135077 40816 18668 23520 88888 28372 11760 53264 5880 81632 4667 5537 44428 44296 44164 22384 22620 11192 5596 22208 5596 93112 22148 149263
3ffbfbf 1040 258 516 1032 1024 1790 8484 1074 31609 16968 537 3064 38 744 152 1116 1488 2206 6492 16946 761 838 31643 4972
3fddeff 25916 3883 7766 16011 14454 12774 57396 11094 6387 35085 6387 6106 12816 19392 9696 25968 5670 12984 6492 11199 6492 46284 46266
80000277fffff 19617411 6196605 9056986 13109636 9680484 11496251 13697639 8815952 45331126 3934265 23767557 2203988 7263068 1654806 11585659 3516565 11623560 19848400 12584840 316944 22034680 3146210 11017340 40923150 35918814 3336224 1668112 5004336
c001027ffd7ff 6552 3539 3539 3311 3907 4047 3456 2706 3767 2865 8012 1462 3013 3539 3767 2715 4293 3360 5290 1963 4445 702 2346 11730 3539 228 1963 2865 2865
34e1fff 184 184 368 736 368 1596 890 582 173 721 291 957 1164 510 718 2872 784 666 2664
3efbdd0 1824 1628 511 511 407 1042 456 212 212 424 146 490 980 1096 245 652 212 1710
36bffef 406 73 146 292 178 73 210 105 354 105 194 420 70 63 320 160 546 703 160 89 89 356
2699ef7 1934 180 360 6022 2650 90 1070 3385 535 535 2140 3684 1978 3956 573 1742 6968
3edbdd7 2531 1882 3764 22376 16832 7328 6684 4208 11532 941 1551 6204 12408 5808 11616 9916 2904 7112 3102 17457
3dffbef 6132 1170 2340 4680 994 4292 19804 8584 4951 7537 3228 1304 4962 1304 2608 3912 4370 3440 6880 21267 1280 3645 8740
80009037fbbb7 13527 2819 5638 25631 3171 264 308 3533 220 10748 5498 5210 9285 5498 607 8084 352 1336 1889 5580 22520 176 352 528
3db7eff 186 30 60 120 54 164 60 208 593 104 825 416 26 130 104 238 516 168 217 336 217 868
3fdbfce 2904 5808 40914 445264 106039 218488 249943 54622 177959 1452 37535 63929 75070 86211 42420 94610 103009 47305 457909 37535 257860
3efffff 112829 17501 35002 70004 20129 7050 14547 22310 14840 7420 27938 7370 38712 4819 26593 63916 19276 112829 9638 101239 3454 14368 2696 10784 26040
3fbbfff 1829 2000 4000 2000 24061 1936 28536 1872 8112 15524 2512 13448 1000 1759 7036 14072 4419 5320 7208 14416 3604 23512 3518 21966
3fbdfbd 122188 39931 104278 52139 345472 1022020 148126 271136 544902 67784 86368 190244 28125 111696 195267 256540 118668 251280 246020 125640 886452 394412
3eb9f7e 755 1510 4484 2242 10445 8968 1520 18560 5688 4640 6736 2849 2140 6063 7208 4112 8224 2056 13904 18992
3ff8ff8 484 2829 1915 14532 3346 1673 12236 6692 7266 3776 3292 1885 923 5916 2486 4049 4028 16112 1254 7252
3fbfe6f 29800 4973 9946 19892 9984 14995 34000 14272 8500 20044 2002 867 21958 8008 33804 40583 2466 4932 9864 2466 25238 14218
3de32f5 690 2760 15094 2406 8217 6276 1203 5520 3450 2846 7082 1833 1640 9119 820 7096 8280
3fb8ef0 16 124 109 280 1265 718 62 28 56 112 61 244 680 61 122 1182 28
3bf7ffd 206685 7868 132910 29688 148264 88276 826965 146864 73432 347947 293728 59135 54997 159556 109994 219988 82116 198304 221245 99152 175363 701452 339595
4400803bfbfff 5220711 909492 1818984 1821712 9331161 1824440 2757002 4710134 1259246 2018844 2540371 737810 3637968 2499875 1811344 3622688 4745501 3384504 475974 1866662 2822200 2040723 5318904 9999500 1888869 629623 1259246
3fffbff 85618 14609 29218 58436 31254 47899 7782 58798 29399 171488 42872 74724 2324 46295 22390 9296 90266 33729 35348 33762 33795 67590 6942 99124 171236
35c9fff 267 16 32 64 128 448 224 2267 224 112 808 768 240 251 565 1130 348 696 1392 1216
800203fffeff 5137082 191301 382602 765204 693488 3234656 2008748 8364231 4210144 1813038 1617328 1195675 356174 952721 3636886 1424696 1549268 1673840 4951536 512947 1295892 772308 386154 4662784 7438291 782840 782840
3fdbbff 22 4 8 16 36 43 128 64 32 213 18 68 2 16 8 1 2 110 72 1 214 190 36
34b2fe1 1 2382 690 345 673 345 3963 172 1 4 2 1330 2288 4574 372
3f89fff 2608 378 756 1512 3024 18298 10584 5292 40341 2870 2646 2457 5670 2230 9000 24924 1125 4500 8384 40339 5934
3bc1fff 1209 1209 2418 4836 9672 62272 33852 172889 5432 85234 7795 40502 18135 21562 55308 42593 19574 68023 170372 68023
2000903fedbff 1730862 119936 239872 479744 571708 2144412 1232380 2340314 1744865 3623470 1397543 1023480 193890 1417036 387780 775560 1965974 1149416 1650999 227606 2392698 2670281 3817346 574708 1149416 1724124
200026dfdfff 142140 48072 69564 99258 76152 90942 32556 26604 30264 15132 7566 94652 45642 67827 52821 39870 122364 67848 128526 33924 70124 16962 178278 26580 13290 39870
3fffdff 5662 387 774 1548 774 7633 1052 2044 8456 3523 4088 3105 330 5275 330 660 4634 2885 8452 1768 2876 884 2363 884 7705
3fbfdaf 7852 1282 2564 5128 2404 3526 9496 4738 7302 4738 1344 2378 5536 2688 10540 9668 1430 2860 715 1927 715 9229
2dfbcf7 735 658 1316 7929 4088 157 477 1486 1912 1022 511 2044 4058 511 1022 6583 511 30 588 3922
3dfbe9f 1005 1280 2560 1280 17799 10561 2711 2394 8986 640 1197 4788 9576 2155 1220 6020 3321 3931 34 2394 14580
3ef7fff 3420 74 910 1820 910 4884 1682 841 5185 841 8589 2454 1958 762 3346 1524 3048 1048 1702 2642 3404 2642 7520 5930
89010477fbf3f 68746 15155 25824 15155 114590 39130 17218 8252 19286 9368 3172 31139 26938 45844 31139 114170 22904 2594 8280 16048 12150 24690 4486 4486 11438 8032 4126 8252
a000427fff7ff 93530 33760 47744 65824 48006 79220 3277 97531 460199 179628 125359 125359 5202 54568 19776 50472 94046 27196 22033 105183 145187 63866 443835 63866 264207 19776 9888 15434 22549 22549
2000103efffff 57355 10564 21128 42256 93212 62141 457800 46606 23303 296736 82028 84512 49713 16118 24177 6496 64472 122448 213826 90455 242821 30612 359488 32236 124205 31070 31070
3ff25f1 7 294 1716 858 429 3160 159 7 28 56 112 1070 1633 28 3182 479 14 14
3df9ff0 300 110 55 413 3 171 16 18 44 12 12 12 150 294 6 6 564 6 68
2ff3ff1 18 600 372 186 1348 176 93 111 36 186 18 72 144 288 794 80 144 721 715 150
8000403ff7fff 1259409 24333 248483 496966 248483 2067713 308764 250121 1163778 177567 163656 77191 552333 246165 1188728 585026 978574 255630 321312 546885 236938 160656 80328 498742 1939813 191478 191478
9000483fffdff 56693934 12986671 25973342 51946684 103479342 60538680 119643048 95882932 184319878 23067660 85082852 22957913 10407790 25016943 8282530 41631160 37358758 38656108 73747528 76931864 9880370 179612788 139428488 39626096 161992513 36061408 72122816 70563192 37621032
8241027ffdfbf 175656 87889 110277 110216 91170 110010 64906 34094 18688 140891 96969 21676 87767 65501 110338 129262 72452 106934 93078 51300 51736 22449 77741 193884 65501 32033 3282 12804 25608 62404
1040203fffbff 37536 6776 13552 23984 13552 57929 51088 160152 92816 41354 104694 12772 16076 30760 16076 35272 34947 22722 42324 30656 24282 203300 21162 10581 128047 9360 3120 6240
3bdae81 10 35 32 18 9 2 12 4 4 8 7 20 10 5 32
3bc17ff 7 7 14 28 14 93 56 760 225 422 28 28 79 436 11 144 819 72 121
3bfbff8 380 190 2008 760 13383 2488 1244 1544 7364 501 196 576 392 222 1988 7168 903 3584 896 1792 12145
8000083bf7fff 1395172 119034 238068 476136 299080 2210210 149540 74770 961080 74770 1919 536549 558684 140044 1136094 560176 998328 474650 141864 707660 320514 534630 70932 2010120 122024 122024
88012036f7fff 1142600 26527 178039 356078 178039 2271427 712156 2076492 658944 1065826 2403556 1158252 196256 321512 919546 1036078 1455764 638678 1517580 918612 1598044 1233714 2784664 330676 973400 434692 869384
240027ffdfbf 3616 1808 2272 2614 2516 2784 1072 1975 1222 657 1526 268 1808 1344 1930 2712 2248 4300 1124 562 2727 562 281 2732 1344 513 73 1784
3fffeff 38294 3021 6042 12084 5080 45744 25024 14457 29549 1270 9796 1707 2842 8909 23522 11368 9292 7216 4646 49207 4646 2323 33142 5684 29271
3fda3f1 63 21 176 56 504 112 233 21 84 42 61 244 82 122 61 406 21 21
aad77f 126 16 32 64 2 1066 299 1 566 1 16 46 64 586 183 261 1049
3fdb7ff 4208 296 592 1184 3672 5283 7492 3746 25185 14984 2140 148 1304 5216 2608 1949 7796 15592 1949 3898 24678 1304 2636
3ff7fff 15166 181 3192 6384 3192 26555 8112 4056 2028 18408 2028 2028 8712 2830 14985 5660 11320 6383 1272 10320 6216 476 636 12804 27140
2000427dfffff 8694281 1114146 1850268 3133500 624977 2493694 2830804 3622328 8151340 4189364 1076131 1696914 509820 435049 2719634 4803476 2307232 3567085 902382 1019900 3848760 3735544 9001039 1248122 6399344 378024 189012 3055292 3622328
8440027ffffff 7154483 2912525 3682182 3690876 2151526 4385277 77728 3480024 2199198 13134735 7878420 3842037 181227 344614 3897344 2142868 5051944 5919454 1000640 3981837 5920828 4618995 1314086 4337972 3087358 13152298 2142868 1071434 459186 918372 1836744
3dfdf79 6212 1950 975 19360 3900 25288 7572 12200 15144 3050 9386 3174 4398 7803 6184 13404 11332 6384 1436 3192 28958
3fbbf6f 162392 24026 48052 96104 29816 35606 244793 80982 197276 161964 49319 15374 122992 61496 193140 191786 71502 38653 53656 35810 26828 319093
3dfbe77 1843 3550 7100 39235 21798 2518 1486 15040 6787 3760 1841 7732 22562 1841 3682 35466 5976 4490 3004 2245 14278
3dbaff6 637 1274 7956 2692 2272 1136 8439 1852 649 4499 376 1876 3752 1054 1747 5556 2673 7360 938 6074
3f25bff 42 18 36 72 26 58 668 334 167 1231 79 102 24 12 276 719 69 276 1357 100
8401007ffff27 10550 1956 1304 2310 144041 31542 44124 81043 7687 3378 5216 2608 5868 10252 4446 5396 60504 9161 42834 11788 24081 139025 2608 5384 2664 5328
8400027f7ff2f 3404 562 956 1660 562 23825 4658 5680 12914 1357 456 2386 168 2076 4232 350 10594 2353 6220 1594 3194 21955 168 84 84 168
1000203fffbff 419450 12753 25506 51012 102024 60399 130896 1186896 610624 275434 707618 32724 44846 67269 294582 179384 89692 287583 234312 191748 163952 1087314 117156 58578 798920 93592 93592
3ff7fd1 94 2 4 599 36 627 338 173 9 38 56 152 74 72 100 95 372 31 186 93 613
3fc97df 104 2 4 8 16 30 538 150 292 15 15 102 8 294 12 112 8 461 56 121
3bfad81 50 267 54 71 142 4 46 16 8 8 136 17 68 17 34 230
8000027bfffdf 2636033 514906 577438 476315 500256 259419 5998689 1463824 731912 365956 3778712 1546585 162413 582900 1828188 1328213 777200 1027328 2548607 632093 1613584 3009360 403396 4936763 452374 226187 678561
81010077fffdf 587157 182131 178571 171451 171012 1804 294329 242842 314233 682030 341835 81002 24843 216055 349819 285063 221576 379226 284636 24809 62218 331541 322887 745724 185691 286631 158089 314233
9240427dfcfbf 395062 198196 245106 241751 189505 223083 103885 181372 167349 190840 79834 196866 151286 248461 293997 157257 270174 178017 140951 154150 132858 291966 151286 74363 10136 22812 45624 55783 111566
4000243dfffff 3325620 472286 944572 1889144 599858 2042500 1212608 10724863 1021250 510625 6926630 2336994 1353072 287980 1664522 900832 1151920 1211650 2751800 4929526 2213645 5728055 687950 8791078 3041064 191358 382716 574074
3fdf3ff 35896 5769 11538 23076 20512 14743 35896 17948 8974 57049 10256 1349 17986 10792 5396 3598 7196 28742 17534 1799 57049 39950 50266
3efdfe0 448 144 72 110 72 762 30 95 8 8 16 24 56 226 28 436 28 792 111
3f811ff 1 1 2 4 6 32 16 8 64 7 16 38 2 8 10 64 3
4000203bf76ff 1693741 197945 395890 791780 985967 1705634 944266 3483069 2059505 453043 639294 118894 1376902 475576 951152 525402 867906 894440 433953 2078595 2992404 2634910 182898 182898
a000903fdf3ff 14528292 977679 1955358 3910716 4477160 4974499 2982954 5032620 3994074 7834515 1576416 908172 7161363 5481078 3632688 2016495 2555226 2955528 3327898 512543 6577232 5485804 11630256 1477764 2955528 2648994 1784298
8240027efdfbf 70576 34944 42574 45752 38294 46612 33960 40992 20496 10248 159442 13170 35288 27658 39396 53210 29976 74180 48200 65880 71264 12050 99958 27314 11015 1067 6742 30520
3fffdff 10072 1092 2184 4368 2184 19252 2572 6164 7144 25875 14288 1541 2648 8980 2648 5296 7944 3828 7868 7444 8376 9308 1047 4188 27161
3fffdef 20666 3665 7330 14660 8654 2559 11084 19956 66304 39912 4866 1766 1107 14128 7064 20666 3532 21845 9102 17744 26386 2218 8872 65226
3cfaef0 4516 1573 592 5336 3400 296 864 88 352 704 280 1687 4318 140 7792 176 1040
3ffbaff 22884 12438 24876 25714 115936 57740 28870 215581 14435 49752 19076 3482 13928 66008 27866 55732 116932 14047 27866 65703 88106 6964 100668
37f7fff 12278 454 5222 10444 2172 6624 13192 12278 6139 45312 11364 1628 8610 2742 10252 5484 10968 5068 6616 12382 25137 1654 37652 17762
3bef9ff 186347 12955 43344 23220 12384 6192 3096 1548 12336 104352 9973 10329 98325 47304 7536 15072 1368 5652 3768 21420 23652 181321
3eeddff 12000 2047 4094 8188 4376 6705 360 8956 17992 98088 53516 2239 4519 5434 13340 6349 8396 26680 53360 56 112 100315
200283ff77bf 177656 14864 29728 59456 34052 280300 92968 72158 76212 44322 44322 16560 146232 66240 130490 58166 184360 74248 39286 19643 123691 19643 47479 8648 4324 12972
3bbf7af 152064 24102 48204 96408 40752 57402 66950 37492 28701 5531 6646 33236 88080 26584 165356 140284 2640 1320 77061 660 15739
3ed3df7 43 43 260 2225 520 568 6208 1788 284 3648 284 174 1965 348 3756 1232 616 828 616 6336
3edbfff 2896 3948 7896 3948 38067 19516 5072 2536 5562 2536 48770 28721 1974 3959 15836 31672 12876 18836 6438 21836 5562 7918 46509
8000083db7eff 54845 247 11943 23886 12624 70757 37304 18652 33323 9326 61987 26396 11449 54598 22898 44434 31546 30444 15773 37990 15773 96385 1362 1362
88010036fbfff 9619 3543 7086 3543 26554 14172 3923 12396 5352 11494 24324 13668 425 6282 12358 13170 5027 12564 15031 9052 18514 15004 29097 13988 2494 11494
240227ffddbf 74824 34304 41014 41014 35858 48784 24900 39440 13995 39932 13995 37412 30702 41014 46170 22932 35552 47428 20672 10336 32787 10336 72719 27594 6180 3090 7240 29624
3bfffbf 4415 941 1882 3764 1882 13363 7528 752 14622 7404 11044 188 1761 3474 1761 3522 6948 1392 1857 3330 12552 6276 3138 21774
3bbee81 36 208 332 147 137 8 12 32 16 16 52 56 192 96 48 332
3ba97ef 792 130 260 520 248 366 11570 3306 6092 183 183 662 792 6154 220 2256 9829 1128 2609
3bbbf9f 716 40 80 160 20 11850 2200 1100 1471 6116 275 212 888 424 724 5808 938 2904 635 1452 10043
3f5f5fd 46150 13608 27216 13608 25238 6426 46150 23075 85874 8282 4908 17818 19632 9816 21446 1512 18917 43504 378 86630 71066
2c00d 4 1 2 2 1 4
2afeebf 1756 264 528 1056 356 448 528 7372 2082 3716 41 665 786 164 1838 919 1011 3696 1594 7392
2002837f7fbf 4719842 435793 871586 1743172 1135872 7000791 2339036 1286324 520108 421508 1405538 426958 268918 4015131 1075672 3818994 1498825 6493952 648656 1066888 533444 266722 2619326 528572 45082 573654
20ffbff 5699 861 1722 3444 115 1074 861 656 1312 164 492 328 283 2233 2322 1132 5699 566 3509 984
88010037faebf 11748 5123 10246 1032 43238 28142 1298 1560 3522 1823 461 14736 27399 461 922 52202 1674 1486 2504 1839 4048 1761 587 1174
3f5fbf7 19149 7648 15296 53951 156 1248 624 312 3357 35640 1912 4404 3337 17616 31895 4404 1359 2718 1032 2064 8808 61656
8005283fbf7ff 831204 46043 177312 354624 177789 1071370 181964 229987 185162 139360 342957 289283 190120 785161 104894 380240 514295 310972 66901 93558 187116 16481 139360 1237957 954 46779 93558 477 141768
80412076ffff7 11828053 3646237 4149329 2234548 3185575 2724913 6212382 4695453 6401985 11866516 7867984 1183638 1339617 5683241 4302103 7726160 3696418 3962755 5823829 3090733 7459075 6930530 15982152 3143145 754373 5425432 2920965 6401985
8a410277fffbf 16310396 7030616 7666939 7043536 5612406 5962265 2361542 3709770 2603821 5040652 3422504 891194 21008 8186710 7466355 8374374 8516682 5304563 7746866 4678382 2628768 3907207 3255514 7569212 6394293 227306 1785138 1668743 3337486 796687 2603821
1100203ff7bff 169899 25948 51896 103792 58547 62073 179160 1012673 508915 225077 617914 44790 27773 116178 111092 204583 131429 239928 173989 149037 1004043 119964 59982 722686 87219 29073 58146
2aecebf 1156 156 312 624 92 28 208 5790 1515 2794 600 400 1244 200 100 2928 1447 5756
a200027ffc3bf 566 185 262 362 212 185 4057 1153 2148 283 206 162 512 239 2077 73 754 404 3082 224 1114 108 54 54 54 54
266dfff 5302 721 1442 2884 466 539 4442 3904 8884 546 49486 27588 1247 1911 2670 6858 3429 13716 27432 51435
8000027ffffff 3081478 1224362 1647292 2092436 1684486 1743894 1439780 10291651 2879560 1439780 656547 7609244 2872486 162626 1694490 801432 1852652 2825638 2130706 4375252 1078711 3397908 1218416 6775771 1522028 10827366 801432 400716 1202148
db610077fffff 342995192 148899774 150237628 155826603 125355547 104039015 60753669 215445338 91456363 134992634 309744784 137430042 21251722 9392520 184702898 147561920 182218733 205082699 167224075 226907185 20312214 122578705 219386482 177189558 335871322 142420958 144208294 5140962 7368657 10281924 9596352 78121027 20563848 8910780 146645702
9160a07efefff 157546 66919 69540 74380 62344 78266 88198 142030 140488 123305 88445 105875 5706 84921 64298 87524 97828 62656 124046 106122 123305 123305 105875 211750 65102 43340 18206 804 402 1608 35389 88445
80000275fdfff 115168 26003 36974 51400 33960 16980 8490 224564 8490 59138 8490 59138 11853 38178 66019 22548 68840 85068 134181 24005 34420 34420 152969 15032 7516 22548
8000207ffdfff 529216 69389 118096 215510 125344 94220 78658 961412 277108 138554 69277 643318 97521 163179 317330 20682 305676 506892 560248 121290 93792 285423 265170 23448 754493 20682 63096 83778
26bdddd 6 2 16 56 26 30 3 3 35 5 24 16 8 16 2 57 5 54
3cfa6a1 5 105 322 182 252 7 2 24 14 56 245 21 28 385 84
269fda7 1867 308 616 388 728 541 154 1358 154 303 1552 436 388 340 313 218 2564
30e36b5 9 36 197 39 193 23 179 72 45 37 85 170 303 108
3fe1ee0 20 10 69 5 42 5 5 6 12 42 5 6 3 6 73 3
80200437fff7b 162180 3516 95956 544324 163784 130807 154025 28672 53832 57344 8184 23264 34760 107672 97480 173864 48740 439287 48740 205849 64384 39224 119360 21096 7032 14064
9000483fffdff 9353316 518098 1036196 2072392 2159048 5158110 6117036 4458246 11129061 4549129 3758382 2477592 800724 2193954 5840540 3202896 3587184 1249338 3898404 4920030 651837 8433972 1324533 5873662 10809532 1399728 2799456 2876778 1322406
2000027dfffff 9269 2437 3550 5114 9566 12644 6322 54599 6322 36143 23302 3550 2888 2468 4364 1324 11858 5598 13020 18456 16801 16801 69190 2799 13027 1324 662 1986
8200903ffffff 256277 32222 64444 128888 123947 178894 165116 183450 142171 322557 91670 32112 114780 5357 74950 143748 21428 144543 166766 232640 135878 137686 7714 83383 321835 360600 50446 100892 50446 100892
3dfefb0 2278 7189 3165 4556 2805 3142 1139 366 732 1098 2196 1016 2947 508 1395 7539 1098 549 4830
8000483ffffff 2194184 122611 245222 490444 432726 1129304 777670 530847 2246616 628456 706664 493646 316805 182620 548011 1340942 730480 913402 528276 1266174 708059 25560 335144 167572 1009046 2559909 142012 284024 426036
8000026dfddff 268532 65137 90818 122452 85976 42988 21494 496996 38756 185630 34524 27903 89328 153523 59184 158928 179760 284909 49365 101934 44940 359335 39456 19728 59184
8000027ffdfff 2546736 601049 844110 1151238 798476 399238 199619 3730276 433967 3749568 468696 937392 279927 841497 1462178 536982 1504000 1755042 2318008 682131 445874 891748 222937 2062992 3416903 357988 178994 536982
3eafdfd 2596 776 2162 508 3944 3548 1774 9659 18217 7096 1552 2074 2596 1298 4582 3392 4493 6784 4493 17972 4148
4000027fbffff 1416074 253290 296364 277404 344592 520200 260100 2878938 695808 347904 3254832 1076292 330786 101118 309339 962543 719796 412452 2285244 333594 921924 1528524 456480 2141244 1780326 210216 105108 315324
3dbffff 13948 1486 2972 822 4236 1644 1802 5122 2561 8840 2561 21668 10244 4344 12462 4344 2586 828 6854 6102 6801 7860 5145 20580
8000027bfffff 15777063 3852077 5099978 6293692 5572273 3344864 1672432 22943933 1117455 4535620 2234910 2797388 2084117 468221 4860931 9200010 5779148 7951553 4915606 13753556 2602339 2457803 960362 4338126 20038147 2604176 1302088 3906264
3af2f61 49 203 656 265 406 219 328 49 214 116 39 298 323 867 2 218
c800227ffffff 22160633 3159797 4122946 4950920 5099013 9850421 5132259 29820978 13460136 5551670 6698677 2819337 4413624 1399977 5050541 14746966 8894880 7602781 3686077 18814239 2602500 3948912 3065850 2260521 15875013 29292154 2196648 1098324 414097 727596 1455192 1526281
4001403eedfdf 49884 4789 9578 19156 12334 66342 40580 168919 40580 282895 88230 19879 12989 32106 25978 51956 71806 71351 113976 71351 277902 73751 14818 14818 29636
3f5bbff 458 52 104 208 676 340 3464 1732 866 6243 345 1300 130 536 260 8 1388 3642 347 1388 6929 1160
8001227fff7ff 3449580 795727 1166924 1697053 1619113 1373006 1263479 943191 1062098 1089151 2411472 412434 107980 1155599 1814804 1068715 1990953 883126 749791 1434781 1442762 932319 63444 1134880 4504074 424530 212265 64801 1116204 1817800
8000803fedbff 215858 30193 60386 120772 102214 136924 181028 144042 125549 433076 46085 67179 69665 116000 139330 171604 120152 240304 171005 3274 60076 246891 325005 107056 107056
8000427fffdff 26795678 5139406 7153080 9617562 9374754 13306856 8903800 6702272 18525891 4464111 2225950 2857894 1402036 7814672 15565296 10296742 12664442 4279934 5961580 9672788 689995 2980790 1490395 8180456 34068128 3125732 1562866 4500744 9189342
8000203fed6ff 1516 177 354 708 518 1068 898 2595 890 449 131 449 890 898 1068 518 131 708 354 177 1516 2595 728 728
36e95ff 10618 1062 2124 4248 2789 16816 8408 64570 30843 129262 4516 9556 5707 11414 13272 36611 61808 110344 26544
37e9fff 408 68 136 272 218 436 600 1374 654 4733 2148 327 368 340 326 652 964 1044 2728 241 4563 884
2ebfdd7 14270 2602 5204 14712 6851 7216 4979 1301 12044 1301 2806 12374 3736 3744 3752 3107 15939 1868 869 22285
37ffdf7 16538 2786 5572 13686 2964 5724 11060 2862 1393 11144 1393 3566 13618 3432 3968 2010 4744 5520 2372 13534 1716 1716 18926
3e9addf 1386 34 68 136 1664 3294 1647 1830 19219 10080 696 1912 1528 4900 1225 9800 1225 2450 15622
3f7fdbf 26096 3624 7248 10872 5436 38793 22611 14496 7248 22772 6764 7660 23088 15320 7552 15104 10701 4187 27484 7660 7660 7660 31884
3fffddf 3570 607 1214 1425 890 2315 355 409 1016 3246 1016 784 2997 1568 139 278 1504 357 575 1083 784 982 784 4228
3f9b7df 156 52 104 208 1264 2476 1238 11383 6934 1168 1109 424 320 1056 2328 6826 991 818 12088 1164 77
a000403fbbdff 5338 3086 6172 3086 19832 3086 5338 12344 61792 16283 22800 16283 4708 2456 14494 4708 4708 13920 22552 7432 35115 7432 57915 1888 944 944
37bbf51 200 1532 200 3511 972 1508 1944 377 616 416 1332 616 616 1632 91 816 280 3829
100027fffd5f 123616 43530 55620 64080 73140 39870 36570 36570 92559 32178 2416 38994 70116 56824 59852 134192 29926 14963 18263 14963 18263 14963 123998 31440 15720 47160
a000403ff7dff 89900 18646 37292 9412 37972 18824 19002 65172 293444 73837 106752 73837 19256 51998 8160 16320 4080 50574 68864 102340 40330 167543 40330 274295 23592 11796 11796
3f7fdf1 160 1087 196 196 568 49 24 3 6 82 116 38 548 69 274 98 989 26 14 13 22
a1000276fdfdf 770348 341311 395714 401089 433457 172501 122816 61408 253957 69012 412692 122907 276099 439846 390339 368721 748192 252635 130420 62129 194592 694239 286908 103431 249671 4119 136549
8000203fe7bff 56669 4061 8122 12606 6303 60098 17090 89834 33512 26065 33988 15576 18461 34147 49165 4630 18520 36372 9260 83439 9260 26158 74512 668 668
3bf0fa0 4 40 8 8 21 2 2 4 2 20 2 10 5 36 2
2800403ffffbf 600372 16184 32368 64736 129472 242760 113936 1864970 856756 385156 1100484 60852 64920 97380 421888 259680 129840 515900 230496 331152 337958 222544 1464456 115248 1276584 162173 48237 113936
a000a03f7ffff 1714406 158152 316304 632608 449858 1479966 863253 3746732 863253 6239350 2046188 1432408 546272 179190 676464 700600 716760 1173738 1354982 1775037 2492618 1775037 6390296 724736 2529292 246540 246540 217346 275734
2f81dff 12 12 24 48 96 992 496 248 1783 105 204 158 396 1040 99 396 1981 266
a000903bffbff 422266 58063 116126 232252 199504 423998 388228 385946 327240 752084 463842 130658 14618 154427 195158 58472 294236 352458 383664 440447 252931 709480 235889 808427 115130 268534 206122 177542
1000503efffff 28344 4207 8414 19484 38968 21388 148448 21388 90256 47028 31130 19484 16828 20624 10312 13382 16452 32904 58192 39772 39772 154060 8226 39356 62315 3808 3808 7616
1ff1ef0 64 32 4 113 15 26 16 4 4 8 16 64 5 12 119 2 44
2100026f7dfdf 51608 22764 28448 31276 36140 22312 16340 8170 65913 25724 28943 18070 17476 28448 25620 26412 66624 15997 25038 16708 73788 59597 17080 8540 18664 6956
a020403fefdff 2602 398 704 682 341 1789 568 1500 7756 2000 2724 2000 460 1744 92 1096 352 1408 1748 2944 920 4328 920 7052 276 92 92 92
3ffbf78 664 332 5504 1328 17611 4828 6804 9656 1701 192 192 2572 5144 2544 4896 7744 1151 3888 32 1944 18129
100027ffff5f 379112 148988 181586 203318 225050 97794 285910 160488 95926 238005 68740 4432 133904 208178 177582 190450 415500 70270 55912 41554 27956 284370 35135 439674 116390 43464 159854
3fff7ff 448 67 134 268 88 44 671 180 728 360 204 204 42 192 231 84 532 234 135 270 8 135 879 135 519
37fbfff 285 11 22 44 396 198 3062 792 8529 1584 1188 4710 495 340 614 680 372 1346 1146 4584 861 2292 1146 7935
9000403dfefff 415516 37532 75064 150128 133280 66640 416555 266560 617996 231606 296131 171881 21400 115588 240996 85600 209776 323341 183202 366404 316482 274044 214224 527832 231606 77202 154404
1000527efffff 315288 64034 99392 155770 354812 184575 1479731 184575 914013 453488 349736 251950 35358 83294 146448 50188 376190 318704 565718 425072 425072 1424464 195264 97632 734676 28676 14338 14338 14338 71690
3fd7eff 12378 3740 7480 14960 90808 45404 22702 187715 6761 39864 30584 7480 5444 3194 21776 46998 102788 15227 60908 168573 944 472 43552
8300027ffdfdf 89464 48776 55304 51206 72242 45144 29070 14535 114245 64296 58693 3078 27632 55304 59402 30170 52144 81396 37466 45144 17100 60192 43092 137011 42248 17154 20414 12996 25992
a040403fff7ff 13830 1731 3462 6686 3462 1731 7290 7856 38744 14998 11060 11060 1788 5559 8328 3814 1788 5559 1788 9092 13180 4665 38341 4665 23343 714 238 238 238
37f7fdf 18160 602 1204 10904 5452 42480 3648 33441 7420 5596 23328 2311 4248 13310 8496 20514 14390 2124 26656 5093 13328 6664 39723
9300027ffffdf 96648 43172 46870 49245 62135 35838 13183 38444 13689 46841 38444 13689 1256 37288 54406 49519 38867 79972 36812 20002 11065 52143 20002 11065 85801 39474 5021 39175 1064 2128 2128
80210037dfffb 58454 2079 30028 15014 91275 15014 153811 55898 19572 43352 26670 4601 15506 19643 36908 31268 44993 62536 44993 147222 30928 19622 62149 12474 4158 8316
3ffbf79 154 12320 6160 3080 21439 3201 3776 11136 7552 2784 606 452 2176 4352 12872 1435 3264 23857 2232 4012 1116 15228
8201027ffffff 1498190 518761 605882 564304 696968 180297 159686 239529 1306938 638744 2577642 966832 367139 56642 408693 945734 874028 544924 1698595 319372 736257 331152 1005236 422328 821990 2155961 431640 215820 310656 319372 638744
2800027ffff7f 3394 1687 2178 2562 3928 3387 16597 4907 7384 4907 2184 982 324 1383 1196 3090 1844 3611 4481 2254 9651 2254 17035 922 6052 1196 598 897 897
2dfbfdf 333 1 2 4 10 2203 444 444 1162 111 19 2 44 288 176 86 1096 115 548 274 1991 117
2440027f7fbff 44246 23515 23610 20204 25102 13508 23252 25744 28960 18354 17119 8304 1012 19719 23420 31064 17330 20780 17144 21444 22958 45800 8665 42582 23420 2960 636 1272 24472
100403f7bdbf 51 10 20 10 85 38 18 94 23 34 23 23 18 34 23 94 20 38 10 51 10 85 2 2
35fbff7 1456 1456 6136 42440 1319 10953 1688 31604 3376 18548 19018 5059 13136 9912 19824 6568 18823 7449 19944 9972 4986 32439
a100427f7f7df 239798 101520 128960 146800 174146 118984 162716 800852 324964 227237 227237 606 79156 132596 113544 120666 313824 159768 308648 85094 789591 85094 464627 74080 37040 468 90748 10420 10420
a080a47f7ffef 1145220 467451 536276 673926 1488205 773783 4049188 773783 6628992 2339117 1119470 194854 145706 532063 398626 981450 1417706 1534653 1800113 2579804 1800113 6420039 519794 2060198 398626 59361 59361 59361 29069 489502 58138
3ff39ff 117 63 126 252 258 1084 542 271 1910 504 192 54 216 432 192 384 1135 120 288 1718 108 672
8101027f7dfff 117498 62275 64119 60211 70187 2554 43102 44444 22854 12059 138522 66034 5378 51535 64119 68027 50235 109146 61296 78148 34571 15008 52870 124282 60431 7596 1264 24847 44444
a200403ff77ff 19258 1207 4438 8876 4438 44979 17050 10656 39916 19206 13364 13364 5234 14841 16888 17892 5761 23746 14480 1704 7591 50115 7591 30909 2106 702 702 702
37fffff 1482 196 392 784 392 5751 2520 640 5382 1280 960 4151 400 952 952 618 2572 2311 476 952 4430 806 2215 944 7102
1300027ffdfdf 348600 180410 193152 195190 256134 118166 209980 161979 58432 39779 88516 58432 139234 196624 191114 134246 272568 198610 99956 50412 363071 49978 24989 187968 167668 23446 189812 434 868
a000027dff7ef 203312 26826 47668 86360 25330 55368 55588 175932 111176 56703 67321 8780 73342 100348 44096 23544 72418 111368 57928 31208 250187 31208 107157 5984 2992 4488 4488
377bfef 7459 44 88 176 44 540 992 30119 5940 5444 16134 1609 711 6704 2844 1234 726 15032 2623 7516 3758 27441
8000807f7efdf 94469 43641 40636 34626 45929 48217 55798 32475 139272 102444 68245 2571 38841 56062 56930 28465 73283 70278 59864 22693 63038 59418 174309 46646 9152 55798
840004775ff37 2423 338 660 1296 177 2685 552 564 1414 135 135 1414 552 564 2685 1296 177 660 338 2423 16 8 8 16
84000277fff3f 3290 495 570 510 600 495 55504 11510 11990 29277 2840 992 1803 420 4598 2404 3799 1550 27158 2942 13894 7157 50364 420 210 210 420
8100407f7ffbf 4592 1663 1574 1396 1526 609 1642 4393 2504 2702 1791 188 188 1791 2702 2504 1642 4393 1526 609 1396 1574 1663 4592 1752 780 780 1752
3f7bffd 4578 1128 2360 4568 3592 1796 8339 1796 15853 2616 4868 590 690 2760 5520 2384 3388 4139 6776 3893 13188 1380 7966
3fbfdfd 2837 1172 1572 1458 6112 3056 1528 10674 92 2344 393 121 576 968 1360 242 2344 6216 586 2344 11604 484 4393
100027ffffdf 102798 30235 38186 42946 47706 20609 103986 153884 49898 759432 409256 38471 2842 28927 63078 44794 43870 91576 58061 4226 202976 401726 50744 101488 703099 22284 11142 33426
3dfbdf7 17311 8832 17664 67785 36390 9424 10016 8040 8732 22008 4366 9471 19012 26108 5001 18942 37744 18872 9436 10720 9436 45826
3dfbf7f 3281 498 996 498 18475 4398 498 25592 6166 8872 14154 2218 4011 9200 6170 2607 8022 5722 12582 6844 1106 3422 25960
a100027ffdddf 2304 1138 1314 1348 1712 1344 1680 1694 676 1676 676 814 1314 1280 984 2080 676 1684 1006 667 1357 385 3315 962 318 624 328 328
3fff7ef 11550 1700 3400 6800 2050 2400 1400 4700 2800 1775 1775 290 5776 3784 1160 10744 1386 3148 1612 76 806 6781 806 3981
377ff6f 2309 270 592 1184 59 296 8805 1804 1804 4776 451 89 1288 644 322 1158 1329 4672 1145 2336 1168 8199
2a00e00 4 1 2 2 1 4
89010477fbfff 73033 17740 29846 17740 122315 37311 10529 23360 9546 3388 1488 13283 1480 33177 27750 49282 33177 124169 20391 14724 17562 11338 7363 22126 5634 5634 32 6218 1694 3388
8400047ffff57 11914 1967 3346 5810 1967 86506 16600 20078 46783 4799 1596 8351 588 792 6474 14812 433 38168 9176 22562 6074 11575 79169 588 294 294 588
81010277fffdf 1807246 775778 771302 726099 840683 360144 736038 709726 578769 884092 886081 185898 42666 741758 1027298 987169 696847 1217956 640326 521310 442776 646501 612635 1684614 780254 36251 271457 509193 578769
a000427ffd7ff 50276 12340 19988 32938 25326 35966 49598 71716 277022 118106 71278 71278 21448 21180 7038 40550 24450 30906 71716 71018 43949 288867 43949 170761 4692 2346 25326 16182 16182
37fff5f 1890 252 504 1008 126 504 7239 1730 2012 4123 503 70 644 924 280 2030 1204 448 3780 375 1890 945 7301
b300407dfefff 15317547 6316132 6525800 6945136 5739768 5007896 6198379 6503660 11655736 9545178 9866206 7868911 141710 7341049 7625120 6673304 8433924 8313759 5410472 9883528 8193594 8869386 9362790 17241713 6106464 4371762 155508 155508 311016 155508 9700686
3df35dd 99 147 294 1956 7833 978 166 3950 489 246 690 1380 4069 428 44 524 690 4265 3576
8000243fffaff 2409363 159420 318840 637680 816018 479190 287049 2027768 263322 263322 271851 177671 1170794 901478 710684 330074 1197402 591297 46928 188764 204206 188764 204206 2021555 47454 94908 142362
3ff3df1 49 696 298 2315 1392 149 171 44 149 49 196 392 1378 147 196 2433 196 27 100 149
37f37ff 96 96 300 600 182 3356 1678 839 6214 316 612 1104 108 216 432 864 1728 3431 216 6214 746 1438
3df1ff0 494 244 122 682 11 770 158 61 122 119 238 476 209 119 61 119 832 491
2fff3ff 97020 25872 51744 103488 69056 194040 97020 743457 319024 24255 109956 20168 56088 17200 58364 99528 199056 398112 49269 97548 638827 49764 151008
37fa5d0 1298 6031 973 2510 2032 135 135 270 405 2104 199 1052 526 4009 2441 1568
1000483fff9ff 956815 110359 220718 441436 422360 264306 421188 306939 679920 129834 235505 54777 561447 230232 219108 207984 411330 192690 322115 50866 370204 103992 396518 1068117 96345 192690 289035
2000027ffd7ff 3026 762 1236 2040 1290 1674 1968 984 492 6537 675 645 1467 1085 432 2790 998 1124 2330 3434 281 6155 499 734 288 144 432
3efdffd 370 408 1316 9048 4524 18163 4524 10112 16780 5655 2262 2262 2334 1556 3428 5300 11378 3039 1930 2650 1325 26022 16462
80002437ffcff 10806847 797340 1594680 3189360 3251392 2421560 1741356 4174320 1975623 999110 539437 769975 5947084 3292448 3079900 745048 1066756 2225216 202144 1655256 637812 2336921 9532465 530576 1061152 1591728
1040026fffbff 77670 31360 40880 38080 47040 62720 31360 15680 150244 26880 35840 11760 3786 31159 33205 58824 36692 47296 36060 86680 11824 139696 18346 65946 21840 10920 10920 21840
8001243fff7ff 672031 37988 75976 151952 176808 114642 74813 411078 114642 74813 219156 49326 75480 370763 260244 229476 93756 232285 128644 10320 34984 130437 13906 14344 578586 17492 34984 34984 87460
27ff7df 177132 23544 47088 94176 17732 182136 52123 45534 6948 3474 11220 10652 104544 38392 42608 46824 18702 37404 9351 107008 47186 198436
3fffcff 1252285 79862 159724 319448 406440 203220 101610 1190980 768154 395745 141541 82897 579278 510248 331588 152928 747074 304064 38232 238308 323688 206158 428887 1075659
8000243effeff 22080052 1230574 2461148 4922296 6526482 4073430 2576841 14603956 7969892 4051309 3489062 1055938 1984304 11401914 9006690 6393786 1620378 8771970 4335397 1736882 1313260 868441 8408812 19199146 540126 1080252 1620378
8080103fecfff 318391 25943 51886 137744 51036 227592 684846 336100 396390 56898 343858 191174 154704 171716 292396 219456 96278 109728 54864 844252 171716 102870 603878 51036 17012 34024
32ff5df 16206 1174 2348 8555 4152 18442 2442 737 732 904 2053 6199 6780 4353 1926 11213 1151 963 742 20312
32ff3dd 2454 363 1306 653 2793 316 69 6 158 290 976 825 580 335 1660 145 115 132 3060
3ff35df 285 38 76 152 8444 33757 16736 8368 33472 19 247 988 1976 21110 2227 7920 13864 11042 198 40996 779
2bff6df 246347 18282 36564 127744 67700 299711 7656 30624 15312 9141 29907 111910 86248 65012 43776 166420 21815 22248 720 4864 306161
3fedeff 70210 10331 20662 41324 78842 39421 246538 116360 39421 56392 33942 12438 49173 10706 77438 127115 2564 10256 5128 25141 5128 211822 241410
37c0fd0 6 64 12 167 38 82 3 36 22 88 9 44 167 6
33ff5ff 172047 25402 50804 101608 73872 36936 288291 46136 4960 36936 31169 13447 86110 47088 53788 60488 166392 24475 44112 22056 63952 286253
3fffeff 48702 6064 12128 24256 14544 23024 2192 78238 16121 548 53339 4184 2956 21418 24176 5912 39880 27158 14436 8594 7218 3609 20278 13579 94126
3e7aee0 128 64 39 515 293 32 12 12 24 36 96 281 37 48 501 24
1ff1eef 14 34 88 176 2448 1202 8414 601 4896 601 432 40 640 1576 5038 554 788 749 788 8733
1000483ff79fd 2143356 386694 773388 1188600 1107988 1126622 754187 2254408 658749 229278 108822 1647840 435288 1044186 249656 690188 1073247 118538 1369752 220266 478629 3186858 190876 381752 572628
240027ffdfdf 35011 13257 17712 17820 18036 108 22815 19008 9504 4752 46047 11394 13203 17353 17604 17604 11186 24346 10676 11132 11588 26924 2783 51065 8802 4401 4401 8802
8000483ff7dff 3438268 108834 585444 1170888 1585854 1982270 1267090 817515 2905340 999335 547610 338806 320332 2641326 1281328 2010746 644286 1116702 1315969 23094 414128 109029 1459904 4410410 183970 367940 551910
3dfffff 21212 1396 2792 24004 92130 52196 26098 160256 12262 6131 71998 24524 26796 6388 12404 1024 12776 24528 38700 89326 6132 25931 39936 159744 104906
8000203bffcff 6206492 374578 749156 1498312 2282260 1716880 1434190 3286003 931705 429220 410934 499276 3366632 1966006 1997104 876702 1167284 1758818 77211 583642 291821 1652746 5082488 1151500 1151500
8100203ffffdf 205696 28241 56482 112964 88400 172812 474165 236270 305646 43203 148559 4760 11602 86167 102890 23204 160732 204336 132416 35865 66208 33104 618223 119613 282838 93924 15430 78494
b002c0 2 1 4 1 2 4
3ffb7b9 664 1336 12192 6096 20907 2141 6954 3048 4764 1220 3220 2440 1660 3320 11076 415 19297 658 13120 172 1504
3a90ea0 1 24 135 33 66 7 17 68 34 4 129
2fdb7ff 122 14 28 56 28 136 112 1020 304 552 28 19 28 136 56 164 544 12 272 136 1020 51
b002c0 2 1 4 1 2 4
3efffef 29920 3865 8442 16884 3848 1924 962 2776 962 5011 7534 4702 664 15956 8723 2656 28268 2980 3304 1490 2235 1490 1490 17574
3bcdfdf 1928 260 520 1040 152 5584 2692 20967 11168 1325 44 1942 996 672 2892 5784 11568 723 21253 1160 2574
37ffbef 446366 60900 121800 243600 44880 36500 18250 9125 30836 105864 71678 14060 242250 129156 56240 438316 32124 8008 2646 17063 2002 16062 231872
3b7faff 101756 16623 33246 66492 31228 56278 285308 142654 573239 144140 79134 3756 36040 45337 15024 109268 54634 152634 277951 501268 27317 306869
2fbf7ff 10672 2100 4200 8400 5976 152 13860 6930 44209 27720 2831 2075 1696 1996 7776 3888 14064 13556 27112 3389 6778 46947 1923
3fff7ef 176 27 54 108 40 4 37 76 69 10 20 4 94 51 16 176 8 4 45 4 2 157 2 58
2fbb7df 338 56 112 224 158 260 2847 840 1456 65 98 74 336 168 438 1424 131 712 356 2717 98
27ffeef 3896 562 1124 2248 600 986 763 85 172 170 86 132 2146 1056 528 3896 264 132 1677 346 87 428
2f7ee9f 2280 304 608 1216 152 748 17568 4468 8784 82 1263 631 328 2444 468 280 8560 260 4280 17532
3ab96ef 1107 263 526 1052 2716 1205 1884 997 263 263 1078 234 1458 729 3818 2546 117 296
3f7ffff 97564 12546 25092 50184 10666 20104 21332 17572 16884 88895 34614 71650 4221 8202 48712 44508 16404 8614 824 58184 80608 14175 40304 20152 130637
37be1fd 2092 779 1558 1024 9292 3166 5553 256 259 795 777 518 5420 2710 1355 10330 259 259 1038
2fffdff 703248 134028 268056 536112 368976 888448 409802 204901 1407920 718130 758402 92244 27690 271502 325408 55380 758628 221804 443608 939157 110902 1008784 379314 1948090
3bf7fdf 14912 4095 8190 16380 14433 98764 12486 17848 121760 35696 70715 4462 4382 6435 17528 22529 45058 16744 49448 73372 36686 18343 129216
3ae9fff 5148 752 1504 3008 868 434 217 12180 984 45570 13392 23342 246 4396 5148 10785 6120 22108 11054 5527 42507
3b7bfff 3846 430 860 1720 1817 15248 1914 3812 3456 25500 6912 14042 864 1386 3674 3900 3177 6354 10720 14696 7348 3674 25492
2c00b0 2 1 4 1 2 4
3fffddf 2351 71 142 284 568 11320 3101 5918 1065 213 142 44 66 2170 176 88 5994 116 2997 232 11784 44 22 1442
3bffdff 146621 19540 39080 83010 4623 14776 7388 170960 47952 97716 95904 3694 11225 73320 69836 22450 46067 132704 45644 33176 66352 16588 33176 180726
3bec7ff 10628 2004 4008 8334 912 5128 2564 15763 10256 6090 1282 4160 4782 456 10808 5093 2702 5404 23032 2702 7830
2c00d 4 1 2 2 1 4
2effbbf 186002 31118 62236 124472 62942 94766 232756 101382 153149 127296 28738 1954 78970 73960 7816 189910 68950 151372 52254 26127 233794 319750
3eb8fe1 14 14 34 17 21 11 179 100 24 10 6 48 12 96 12 24 158
3fbb7e8 804 2508 5016 2508 20471 12798 2102 2219 236 1040 472 1180 4396 12184 1383 568 23744 2198 1025
2fffd6f 1120 182 364 728 336 490 168 168 616 168 16 584 338 64 472 680 214 107 177 107 177 1404
37ffbff 141951 20166 40332 80664 15057 4320 23664 11832 5916 22520 47328 8076 4839 78234 38712 19356 103217 48412 24768 1124 9288 6192 12384 75300
3ffffff 626251 95774 191548 383096 94275 45666 184108 93630 256344 3152 114062 260458 34824 42515 376898 187416 93708 379531 331750 180804 29858 59716 11768 29030 90402 569792
3fededf 1624 330 660 1320 1346 3760 1880 6847 673 2375 330 647 647 1294 2588 769 1538 3359 233 4725 647 4698
3ffffff 216312 34684 69368 138736 36834 24326 87636 36708 18354 122506 73416 69196 12163 2248 96524 82856 8992 58106 162702 69188 48006 26824 29322 117288 34594 203589
3dfffef 101684 14827 29654 59308 16932 26828 7685 11534 15370 13808 16317 6904 3430 55987 27440 13720 70068 38476 13896 6948 3099 23842 3812 60133
2e76efd 14888 4946 9892 4896 2448 26136 15541 48939 18568 32240 1535 8407 6140 17958 11479 36594 8979 18297 69105
3ff7dff 1256 536 1232 2464 1108 8946 4473 2184 16784 5088 1478 616 384 496 1216 1324 1848 5353 9490 732 16924 608 304 7486
2a20e40 2 12 3 6 2 6 3 12
2c00d 4 1 2 2 1 4
2a00e00 4 1 2 2 1 4
b002c0 2 1 4 1 2 4
2a00e00 4 1 2 2 1 4
2a00e00 4 1 2 2 1 4
26edddf 1632 149 426 852 72 237 48 100 688 427 12 887 468 1818 98 49 196 392 735
3fffdef 93620 13471 26942 53884 14148 27825 28708 9986 9516 5824 7177 2446 50479 27224 9784 87204 11308 5363 25664 12832 6416 16562 6416 29403
2c00d 4 1 2 2 1 4
2c00d 4 1 2 2 1 4
2a00e00 4 1 2 2 1 4
361f6bc 7 98 49 219 268 557 189 14 75 34 102 170 340 51 408 221
3ff7ddf 1056 390 780 1560 2064 7878 390 195 780 3738 780 308 358 1232 1672 3672 470 1044 416 265 1920 836 7418
2c9f7fc 369 1476 738 1172 738 5200 1062 738 1521 738 496 544 671 798 3664 4074 251 3254
247dfbf 566 117 234 740 370 3003 185 947 185 299 134 468 153 296 439 2120 74 2311 1855
400123fffe7f 645558 76512 153024 429380 487648 334810 1015076 263083 489098 289317 306048 262368 131184 175494 128818 348622 424286 89330 774418 109902 237681 109902 648077 1049472 90986 181972 272958
840027fff7ff 38272 15086 18944 15432 25250 18584 9292 64156 25940 22802 13330 13330 5906 17280 11228 46080 17426 24930 21206 8728 46140 8713 43435 8713 20633 11228 5614 5614 11228
2000127ffffff 45665 9920 19472 38392 19472 9920 146241 23744 11872 105658 46568 19794 19564 7612 28133 368 31000 100944 28133 7612 32878 33652 27256 109944 15592 93158 368 184 368 920
400026ffffdf 51917 4032 8000 15904 7773 31380 15450 6230 4016 1802 7984 7936 3035 12570 32344 12236 9805 7246 6556 26320 6134 32060 6134 7984 64 32 96
3e38df8 24 12 82 12 6 9 48 8 12 24 48 3 6 12 84 12
3dbaff8 2940 1470 4943 400 9554 65 3202 7716 935 535 1634 3268 5309 1227 2454 1640 1634 11355 2169
3efaf38 656 328 2102 388 358 1312 164 99 249 498 1126 150 249 139 278 249 1923 348
3cb9fb8 132 66 460 60 8 74 264 33 27 16 104 290 52 30 52 481 99
3bf7fdf 4460 764 3296 6592 8724 33801 5154 9152 1584 1258 19358 4723 1768 3696 3536 7996 15604 1477 3998 7996 11994 3998 36803
3ff7fff 564 74 148 296 148 1457 592 180 17 424 360 222 148 196 294 784 427 98 392 266 140 280 695 196 862
100027ffffff 145075 33496 47880 67092 42178 7192 28768 19878 9939 56846 39756 43102 28768 5340 44407 80944 50028 44126 122364 29792 19469 9146 18292 73168 14896 57998 19112 9556 28668
8000407ffffff 53455 12920 19008 31184 15592 7796 95063 33966 150848 27988 31624 43360 854 11046 29489 6832 51016 64016 30213 19326 29020 33688 14510 108088 41100 85314 6832 24352 31184
3f7bff9 60 164 376 188 94 394 3 685 231 94 180 160 100 200 400 200 100 200 100 100 589 320
37fb7fd 536 446 1063 1248 2672 1336 8957 4096 668 344 892 360 450 913 1826 1860 5248 513 226 9070 1072 720
8000483fffdff 6288723 631293 1262586 2267692 1574328 2637476 1439608 800384 3781204 1752610 787164 2283432 1505004 2581516 1570910 318564 4053416 32132 810388 2155196 176396 915192 159282 4966748 6261756 80580 161160 241740
2100007ffdfff 2263642 980412 1042587 1166937 1038607 790723 1064608 653744 326872 2908834 695330 614614 496700 1106752 1094715 918237 1295267 1440885 619104 1056666 882070 643226 3185062 309552 1492074 918237 306079 612158
3fffbff 3099 278 556 1112 1676 7080 2240 1770 4934 1116 1394 556 938 1015 2744 1876 1008 2016 504 6190 936 5870 938 191 1585
37f7fff 3130 410 820 1640 1812 12808 3595 3202 820 410 6952 7268 908 1088 1632 4352 1438 2876 719 9328 7266 1088 2176 11812
3ff37ff 2755 863 1726 3452 3013 14512 2574 5148 6904 3587 863 1572 1892 7568 1127 2254 550 5232 3784 1892 13246 1892 7532
3f7fdff 22664 1068 2136 4272 5705 43488 7138 10872 11948 38883 23896 1068 6576 10964 9320 21040 5581 11162 29296 15352 9664 1919 7676 44588
880100377ffff 17505 1388 2776 5552 3977 17504 2402 4376 9496 4072 7392 7432 1168 2376 5386 8355 9504 2764 5528 13519 6360 9288 6680 15280 6108 2036 4072
8000027ffffff 12602121 3028034 4848256 7884794 5380949 7129958 2122348 1061174 11597835 4244696 6685406 4882112 2571557 71721 5603854 5106324 2098602 10532081 5384958 3779100 2173242 4584319 18337276 3598338 2705028 10064397 1207812 603906 1811718
3c87dff 464 75 150 136 68 68 68 816 122 589 244 300 210 179 748 405 62 656 840
400103feff7f 99012 12505 25010 38720 60984 51304 133672 21366 10683 109944 42732 50020 26540 39978 19989 53416 65208 5368 104720 21811 43622 33828 135312 106160 41624 41624
840007fdffff 112760 44600 35920 800 45120 50754 25377 264678 65988 38366 19183 195282 76732 21760 46400 53280 158080 79603 123686 36012 179568 50277 100554 25268 101072 53280 17760 35520
8000007fcffff 17126 2346 3401 2336 1168 2472 1168 14072 1271 8656 2542 2748 4220 3916 9049 3106 1304 11600 1304 2110 4220 1055 7616 18246 1291 1291
400923feff7f 1347356 149701 299402 590480 869440 613140 1854296 409302 1088652 740724 355708 598804 482060 502724 340572 701808 790476 105712 1571248 343108 429916 171554 1677288 1800539 178420 356840 77880 613140
8040007f7ffff 365222 151851 151889 108623 140724 56833 160744 113666 75367 116106 58053 486714 123741 31013 182358 151813 319207 138548 69274 34637 280503 194806 142593 91262 473519 151813 43342 108471
3ff37ff 714 164 328 656 934 1212 5552 1706 1426 3854 894 934 550 2200 1478 756 1512 378 4570 739 4713 739 739
88801037fffef 1207272 71716 143432 286864 518342 1820297 592752 495584 257384 407720 514768 26762 112592 481528 541436 450368 798912 395774 307460 243741 1112584 549792 399456 949250 392380 51552 91708 249120
9000903efffff 1718712 129250 258500 517000 387152 1081413 3024034 1239560 621980 1665508 642406 642085 148320 188020 605454 795988 752080 1022888 671553 806992 3614506 556700 814464 728435 1518840 536114 268057 161765 642406
37edfdf 244614 23025 46050 92100 40926 281358 81852 23532 10364 116164 99798 37382 59871 161718 57450 114900 68082 272328 62292 124584 31146 144794
400027fff7ff 2687647 370249 590562 956220 409784 204892 1938030 594664 609304 773391 440626 440626 142096 697304 1627934 793288 743416 393672 596050 2609104 434128 217064 1159133 217064 385742 149936 74968 224904
4000077fffff 2129550 334379 480733 773441 355200 177600 1796792 522375 283582 232785 347214 465570 157699 67341 649074 1266781 457389 585066 524718 509408 2225657 457716 228858 114429 970483 188025 188025
8100227ffffff 427154599 113984669 159661476 216861159 235166968 270115447 305034252 1251311622 234095294 299383437 707340060 310375027 28468945 37218659 172182629 172076504 251336429 272992668 469101125 181946252 310114630 90973126 929486109 312670396 208415087 1150439341 68307862 34153931 53777874 52079889 104159778
2001927ffffff 94252594 11012666 14455376 17555818 36370666 19747541 186189608 48276120 28583600 234112569 55399650 27541680 20538175 5882094 14500608 70427182 34883310 3124416 142918731 23523336 66119428 105744010 42556611 211379034 19334144 53643159 7569956 3784978 3124416 8891080 4445540 27815970
3fffd7f 6596 836 1672 3344 1672 16336 6688 20212 5053 12196 836 3794 2814 848 13480 4228 3544 7588 1696 3392 848 5901 3794 23514
a00103ffffef 184645 14638 29276 58552 1702 211046 93121 51485 131353 18980 76655 7319 14265 41622 114120 57060 40449 23838 42570 12770 157376 16308 158808 28530 171056 2553 851 1702
3fb3efd 7236 3186 17324 8662 42132 31462 20792 86929 41584 6339 6372 10422 18024 25626 10180 27176 44172 5211 10422 85469 35316
3ff3eff 11953 2200 4400 16588 8294 54410 28776 13536 13774 18778 7194 8800 9753 12028 29256 4832 19328 9664 4832 5822 4832 44340 44016
3bfffff 69604 7325 14650 36560 18280 145712 80432 15152 12024 4448 42666 4900 29300 31428 22181 8670 24366 90982 12084 17704 44168 22084 11042 70632 125712
2000427ffdfff 2930320 463031 695132 1043869 906915 1235334 1660071 4053838 15098645 5667556 3298038 9450723 2115837 648144 2050075 346395 1180823 4922414 3799572 2676730 3446967 1901587 13794575 1899786 11952241 230930 115465 780049 1126444
26bfd77 16584 2784 5568 5852 3326 3868 1392 1392 12043 1392 1901 13056 3552 2026 500 5168 10512 1776 15710
37ffadf 16216 4381 8762 17524 18832 92935 9416 14530 48678 6735 5874 10295 4334 14828 27964 39890 6249 1210 13046 12110 13982 88227
26bbcb6 30 60 402 30 52 12 221 29 22 88 232 22 22 8 44 398
2fff4bf 12722 2280 4560 2280 1140 7112 9211 2280 2280 2040 8493 4080 1436 2872 1664 2576 2040 9482 2040 2551 4591
80210036bbfff 1253 701 862 701 5945 701 1253 701 2591 2264 5786 2908 852 1804 2896 4692 1804 1804 1358 3068 2074 7018 1620 540 1080
882114777bfff 13903 9543 13786 9543 51493 15556 42476 20942 8208 15556 42476 20942 8208 19190 20130 37590 19190 21780 15310 51176 21780 15310 51176 880 880 10170 10170 4420 8840 8840
a800227fff6ff 107524 30129 40650 51888 52488 53662 36166 184078 94162 44894 44894 7326 41535 48142 58716 65940 57402 78638 30542 111064 35949 131747 35949 37585 19608 9804 18670 36166 5958 5958
80210037bbfff 108918 46944 54260 46944 472101 57326 28663 292892 20764 148148 363900 177412 45098 96758 155576 250134 59075 166843 97386 273596 196672 137964 429366 118884 39628 79256
80810036fffff 327932 28441 56882 113764 53836 42796 325078 42796 95458 139428 299884 183588 40796 11774 120385 167332 47096 197240 229620 112822 112822 193888 128700 429000 95268 31756 63512
a000907fffbff 7115 1320 2450 4710 3598 3042 12179 4162 3493 11000 6970 1375 1790 4005 190 7350 6976 5153 1790 2824 5717 1790 3424 6030 14375 190 2486 2824 790 4710
1000127effb7f 2800 406 652 1064 652 406 1422 1212 246 886 388 198 795 1561 1032 183 795 198 756 2798 556 136 1126 160 80 160 400
80410037f7fff 101921 12260 24520 28024 24520 78152 24520 12260 200647 77064 196216 91080 24536 16950 72711 88816 50068 64236 103076 73581 18690 107456 74744 225392 63048 21016 42032
3ffffff 157431 10786 21572 19616 9808 65296 17660 17338 8669 73944 13104 95436 14964 13062 81335 52248 10104 23836 21548 33944 13057 26114 26104 52168 26124 145980
3bfffff 562423 111906 223812 112542 56271 405812 1272 82534 198940 165068 105688 365090 111486 108236 345549 213204 80859 161718 106964 214652 109870 6536 463160 106602 585494
3ff7d5f 20208 6221 12442 24884 29560 110015 10828 10330 59120 6221 5806 8181 23224 31820 40416 8219 16966 2112 8250 18114 15910 110811
8040883ff7bff 3762 495 990 1880 1812 7399 2216 1444 1058 3978 3114 252 978 2289 4012 3862 833 3500 672 2150 770 252 2858 6224 1644 672 100 2216
a000027ffffff 38606596 10961391 15306934 20690096 1177788 2371260 1185630 11958370 3564732 13252764 5527252 19423462 4934437 743632 13158881 20358540 12898300 9790102 2196192 4392384 4184164 6946554 4600604 21613938 12476104 35601317 6615848 3307924 1177788 8745984
a080107dfffff 14816752 4553314 5363620 6984232 5840842 4743837 13895988 1253424 1528568 3305770 1766301 8604844 1029707 1280992 6474802 6250652 8866976 4397666 7584097 2318888 2350936 1276870 7399561 7925604 17560155 3743008 3545430 101402 202804 6984232
8600247fdf7ff 81038 34400 46732 19148 30712 35216 13804 35536 44058 48360 16638 16638 9294 37344 22068 22148 20648 69668 53808 28034 14017 89797 19695 35759 22068 3080 11034 19148 5678 11356
3dffefd 406714 98186 85680 43904 21952 130466 2128 16464 10976 229291 21420 22950 167816 117762 67708 40320 80640 33438 20160 10080 39648 58881 407778
8a010477dffff 1431485 545822 589154 228915 284442 476183 155684 446903 363520 362436 737152 476738 77221 115137 770526 502490 376675 302795 934662 586363 439412 615600 489018 1042977 502490 21945 248134 228915 181218 362436
a1008077ffbff 2723369 1232162 1210893 1168355 1122258 956803 928674 623274 323804 1415188 1234074 148963 35291 1286878 1422469 1394595 1285034 1613781 1311170 24334 843060 248324 1119922 2502959 1253431 24334 55551 293540 928674
800243fffeff 17135286 1540617 3081234 6162468 12217332 16649424 11838298 36227031 12492777 9633670 12324936 2946245 2217542 3326313 10050814 8870168 4175936 12829636 15118514 3467755 30776600 3844761 17267462 4435084 25868733 3513586 7027172 10540758
82014036dffff 1587061 48431 96862 193724 96862 1144688 226868 325156 448596 351452 752628 484028 69720 240592 536038 762000 962368 141622 670904 235832 685760 503460 1087500 262864 218876 160580 321160
2080027dfffef 4898131 1011604 1360962 1860968 140909 3303104 637410 1067888 1274820 51733 1172871 779836 93423 1787344 2668006 1234648 2019232 905405 519376 1440094 1009616 2394441 716679 2771972 662246 198710 281818 579138
2000243fffcfd 246175 61754 47732 46364 26560 15532 73868 9170 153362 11933 14927 95764 73730 51696 11320 18136 36272 8432 29164 10164 42066 29854 270925 2252 4504 6756
80210076fbfff 14334 3330 3212 22829 2176 1088 50114 1088 29106 6152 8380 15816 981 7192 21644 19091 18626 21008 9392 9392 14656 8916 28689 1860 2904 1588 3176
88012077fbeff 24493 19596 36103 32693 47444 35792 29283 98603 69117 162442 93614 21202 38515 46501 83117 50012 22774 58859 10461 15972 80119 74618 189434 3089 22774 44620 1366 69117
82010277fffff 1274866 182307 354690 694494 383170 579071 429858 399245 1861884 1228348 2940704 1365686 293414 28518 548167 525798 128958 1062854 508391 1049406 1198933 802952 1623156 1180210 3330394 9924 4962 1091010 368632 737264
400026fbfbff 62003 10088 15816 25092 6540 24620 17392 10248 17934 5166 14122 10248 2340 17455 36480 15900 12310 9425 37065 9040 54884 9040 15330 4360 2180 6540
8000127ffff7f 33639 9238 15020 24856 15020 9238 70647 19640 21230 10692 27928 5782 5058 19343 3456 25416 40464 19343 5058 14008 872 7004 38926 17892 66090 3456 1728 3456 8640
a440027fbf7ff 1089791 373559 530038 669332 130248 93132 409170 114638 540286 558199 197424 215272 3018 425424 504870 402816 353364 241806 765614 320802 192963 1064596 192963 452853 217080 108540 65124 130248 65124 65124
3fbfdff 29329 4725 9450 18900 1894 244 7118 4786 17182 69253 36304 4725 3360 14402 13562 6720 3360 1680 15478 22084 37448 5521 11042 69253
4000a77bffff 145321 31212 45679 72121 41366 64674 64684 17702 9196 10942 6344 39249 3885 4637 60922 65295 37785 51886 46626 129012 51068 25534 12767 66843 16745 2492 22129 41366
8100027b7edff 14544 5809 6705 7902 6874 5508 3672 1836 9655 7344 6191 202 6927 6519 6316 9334 9940 5793 2026 7724 5698 15561 4913 595 1836 3672
37f2ff1 38 312 146 1139 624 73 36 124 72 38 152 256 658 59 84 1181 76 12 48
80410036f7fff 116700 19830 39660 59020 39660 19830 226035 19830 118926 46990 92676 83997 7474 20478 76392 102212 140052 107109 40956 40956 112006 76303 174164 60900 20300 40600
80412077dfeff 653916 76331 138153 227039 257902 195658 164536 456937 324300 577820 460456 70162 145322 313325 424091 339911 133414 266828 25573 235706 432061 366685 920294 14509 133414 188144 34758 301309
810100777ffff 1400231 522692 595107 739937 557402 391809 296056 101573 811218 400606 746800 650580 96767 40721 747456 539639 613161 1003914 831919 598196 204359 791730 596168 1343515 450277 150632 200303 400606
8081247fdffef 1969953 366605 577230 616087 610154 383067 1871181 681935 876788 2984850 1230317 367598 371075 925502 462751 2022673 446289 892578 305227 1759281 1097536 680614 853171 2719068 155980 77990 155980 523259 304403 608806
88812037fffff 1821881 161765 323530 647060 495068 778498 530498 2883697 97425 1012060 2116422 1321599 363612 128649 668253 863214 514596 1056350 899770 1269042 466885 1775693 1106696 704855 3099112 282498 702521 151507 530498 303014
a040027f7f7df 46691 21852 26764 21736 31028 26252 25454 14320 47855 14320 14320 3850 20989 16940 47192 20144 10072 5036 44810 14046 70661 14046 22806 16940 6904 7948 7948 7948
888012777ffff 8407 3371 3805 3544 4325 3269 5500 4918 1042 1649 2260 3298 1042 281 3091 4601 5190 3325 4491 3880 9840 2871 2260 6600 2937 1129 1620 768 3269 1649
9000207fffeff 267409 92748 101321 118467 97655 76965 66620 220832 155390 154257 117001 3735 8512 124495 125829 118223 156303 56275 112550 41662 66620 123244 131847 134189 272651 84175 56275 3919 136531
80804077fffff 653625 126144 161867 233313 110784 224223 158837 126144 620295 139648 203648 292800 32640 24799 282442 310661 189617 405440 229007 265211 288502 33889 294656 217152 542592 90421 93451 44224 139648
3ff7fdf 1378 152 304 608 509 2884 410 1556 340 5678 3364 237 244 982 976 585 1170 620 1504 1720 2464 278 860 6017
a440127eff7ff 279324 80840 94340 97820 106920 64796 210702 5032 155878 166968 54578 54578 35766 107624 122434 233924 22672 115172 30734 111294 61739 317823 61739 150855 67340 11336 22672 12184 64796 12184 12184
8c011077fff7f 501931 104553 103065 100089 107571 77913 332111 124890 134628 302604 154812 27777 45855 193104 264460 289461 58988 197610 45855 9012 166998 241692 188160 370749 106041 48255 114444 66798 67314 134628
b140027efdf7f 78806 39403 43169 45079 42131 49282 7137 28809 10099 44385 38927 7391 39403 35637 41259 48027 34980 21933 14535 53443 32641 32125 80635 35637 5240 382 1749 7137 764 30845
8080007ffffff 129861 40044 40272 40728 13728 13500 74542 26190 13095 94118 25380 48276 3546 6342 46011 77280 65184 13272 41428 19614 21023 46152 13848 55392 45864 111870 39816 13272 26544
8240587dffe7f 14822 2971 5414 9340 5874 33893 17224 7581 3958 11144 1979 3958 7893 528 17320 11128 1979 9372 5382 2691 14230 6130 33589 528 1448 724 424 960 244 1920
100027ffff3f 203679 40522 58668 83772 87850 9073 107728 60946 26932 81353 31904 9080 59061 117392 69884 57318 193261 40536 24948 9360 12474 100352 6510 92251 22376 11188 33564
3fffadd 39764 9279 11692 5846 24404 2923 7813 21157 2923 2251 15424 12810 10196 9225 10036 3633 2009 7647 5098 1303 6405 39764
200207fef7ff 142590 21771 41944 38922 19461 80913 33503 81491 51610 41728 20173 20540 21782 59567 41068 51391 10061 1573 89525 45162 22581 136092 22581 93263 1598 799 2397
88010837fffff 1113887 133355 266710 269576 237826 811810 66366 533420 103738 182922 307296 355137 17086 114099 341691 524742 206076 412152 161832 328662 456396 477822 410256 296589 668812 206076 68307 91461 182922
a100007dfdfff 217732 99860 104630 114170 109070 91782 105432 15596 27172 81564 29252 107596 29252 107180 105782 95090 119270 132034 82656 49126 32361 143177 67826 198606 95090 26498 15596 52996
3ff7bff 13912 3100 6200 12772 3980 54073 9992 4996 2498 14072 25730 5043 4362 6450 17076 32288 4269 1864 5502 11004 4932 8000 8538 52083
a800243fdf6ff 252014 20084 40168 80336 82648 65668 46048 107220 101410 26106 47152 21982 62604 147344 87928 30280 55836 1484 54624 51613 234047 51613 69499 13214 26428 9046 15298 15298
88010037d7fff 10556 419 2161 4322 2161 11674 2161 27019 8788 5598 11934 8250 982 4053 7407 13566 4053 15345 4053 7962 12378 8988 18220 8397 2799 5598
377a8ff 3922 2238 4476 8952 4476 31605 18172 2501 646 2598 914 8564 17266 1299 38189 4928 1292 646 1292
440487fff7f7 2603676 676676 1028056 680820 1860920 937310 169888 1471058 859778 517734 517734 81228 1107716 1063352 381996 1028592 493820 766642 2049968 527970 267691 2073381 267691 1213603 325296 424330 7412 252346 504692
3dffeff 449605 40056 93176 61420 30710 156230 29664 8044 34418 7416 252842 25369 33245 230260 132980 35700 69098 51134 41144 20572 10286 60164 66490 437877
8c410877bffff 693756 213465 260288 128973 151604 297586 219795 55479 139085 90932 145906 174291 35255 49056 346633 265216 207273 205958 143389 489447 227497 185734 138333 347879 166642 83413 7573 40410 80820 45466 90932
a200927f7dfff 2513880 847941 1109228 1457419 1040379 1058434 351970 990306 614688 2848141 487031 1550963 191965 1143365 1109228 761037 1874459 1249474 924086 1233484 314953 2401423 793055 3257781 586654 174383 119535 239070 168318 614688 336636
3bffcfd 6641 1582 832 328 164 82 600 164 3674 379 313 3262 1484 224 448 106 212 200 352 892 742 6211
88014077dffff 188034 55632 92332 46166 23083 97103 23083 242717 124436 63660 118508 109222 17724 21022 24696 147660 147850 73830 145614 73830 102272 137160 100410 227356 18932 9466 67092 31830 63660
88010037effff 428742 70668 141336 99814 58594 29297 227602 17374 230848 103648 186320 187594 26556 48204 198038 208240 66460 132920 57600 171725 148232 229588 166618 380768 155472 51824 103648
8b414a777ffff 3072948128 685025843 1007569190 1243550595 647961913 611610516 328160440 1531883920 1263390605 910856216 1949253888 1164787277 209711517 66068188 1223224565 1461112028 1035860537 1971275653 1755420668 506986824 973804075 1673801250 1292328733 2666827527 362482496 181241248 45310312 90620624 916593503 227864041 599948 1199896 455728082 910856216
5000277fffbf 387927 55799 88618 142766 104761 35193 47680 14034 52958 101118 105916 57576 18125 116301 220682 106970 74091 220239 61604 140452 67292 33646 14514 120430 22980 11490 29722 4748
8080407fffdff 932763 200400 295777 486531 355264 391485 264095 200400 865285 510992 573200 28384 21149 393566 422671 189619 660096 309325 228465 456930 116195 292160 450912 345888 1217600 105023 136705 864 240864
88612037fffff 6166890 832052 1435084 2984678 1544078 1381376 1300025 8388523 2000148 2301354 5202242 2782505 293368 205220 2692234 2666404 706370 4835718 4317840 3085071 904261 2896530 4462724 3382039 6457912 1218674 2576887 229020 114510 1150677 2301354
9100027efffdf 60837 28842 28974 28348 32121 11695 40451 23390 6344 31130 24081 4399 651 27174 32880 32204 25877 22655 18865 15280 45014 20201 17363 62448 28710 890 3380 11695 14525
37ffbfd 7515 2488 1244 622 3532 1920 960 418 2844 5184 311 415 1708 2904 4100 262 1452 1504 628 2426 752 1452 9435
3afb75f 146 20 40 72 36 104 80 61 10 20 14 112 16 7 57 4 56 207 28 88
84000277fdeff 112054 38600 53336 73486 56696 65470 68282 9164 24552 71526 49104 19592 52409 44909 33186 90276 55158 37599 160475 40722 26934 20040 80154 23864 9322 20040 13146
3fbbbff 409 588 1176 588 7153 608 160 80 40 264 4046 446 505 2020 4040 505 392 36 72 144 156 1010 6678
3fdb6ff 5237 1386 2772 1876 3920 1960 980 5964 5908 1028 1631 843 3008 6580 1232 3444 308 1232 1504 10926 1504 2081
88010037ebfff 194559 78722 157444 78722 194559 78722 512530 369238 17956 111553 177530 240286 11394 109433 279620 109433 317971 109433 218866 282658 216284 133127 446390 74955 24985 49970
a000927ffdbff 162970 41895 56140 98455 93999 97405 84950 106171 95318 251511 138208 22009 67797 80928 13825 121769 121889 93428 84465 131496 24697 132752 107884 268101 27650 13825 5493 84465 37434 93999
88010037fffff 1399207 186669 373338 746676 544292 272146 1894784 1088584 380340 364340 567128 826458 40388 51484 551756 712266 102968 1052028 1006998 436388 872776 940292 863104 562538 1531752 392958 130986 261972
90414a7fffdff 4299515 1115456 1832892 2329840 2853694 2609384 2410896 1822536 4220114 2893366 2999816 66578 653172 2530887 398020 3948632 2945814 1190208 1234176 2107208 290370 2183680 3072658 2474253 6425009 398020 154272 617088 1234176 308544 783652 361144 1567304
88011277fffff 40006 10275 14197 21514 14197 10275 53132 22347 18915 17818 36418 24264 3778 6591 23140 6353 33244 19479 23140 6591 33863 24327 32274 25046 53088 6353 527 6353 13494 8909 17818
8a410277fffdf 3975126 1652427 1786030 1543880 1715284 413554 1965111 1221282 977820 2309272 1613348 430383 60748 1630257 2150518 2271172 1493972 850694 1945008 1633115 1368730 1588876 1283348 3327079 1518824 161193 342292 348163 207416 488910 977820
a000907fffbff 2051053 551100 731652 1092756 1143434 1199966 1013584 1169272 920567 2138062 1507859 203478 257693 929744 683064 1401320 1058402 1209078 850978 671862 1026557 190938 1237734 1231247 2974166 370548 335931 671862 317167 1061174
88011837f7fff 217838 39383 80095 160190 100552 430874 259009 144160 32595 109242 235268 150825 377 42074 137710 165638 220757 55559 212889 227788 185597 225976 167609 318811 40914 20457 102492 54621 109242
89004277fffff 10336042 2760322 3763764 4892208 3956548 927755 477990 3371375 1352390 1226146 3762124 2452292 785053 95290 3257094 5980216 3016480 2413052 10379939 3127406 1777735 1789502 1881902 1554024 4791369 1756880 878440 135083 931184 613073 1226146
3f7fbff 6734 124 1640 1052 440 278 464 232 116 734 3734 294 459 3387 1836 285 299 918 226 526 134 268 918 6586
88010037fbfff 255683 101629 203258 101629 716627 406516 128342 167180 187076 136320 273628 226378 12936 134092 276274 268710 70014 280056 333314 314420 227864 318412 227366 466680 204480 68160 136320
80410077ffff7 2241 887 946 539 838 789 686 833 828 1412 1131 223 223 1131 828 1412 833 686 789 838 539 946 887 2241 828 525 525 828
9f610277fffff 79022543 38870622 40956590 42045120 39987687 39235912 34431828 25750641 25966371 25364458 53071924 32304550 5750954 55579 39594640 37286356 40090376 44213711 40850620 48154862 49404941 31826837 43930658 34647558 72703062 34423549 4835140 20861850 2361105 2970476 4722210 3579847 1564336 14683139 2437484 27801942
3eaadf7 2 30 60 32 30 2 30 2 408 223 25 100 25 25 25 223 25 50 321
3ebfed8 8 18 25 9 3 105 70 10 4 4 8 8 24 6 6 60 6 12 110
3dd3cbc 208 648 324 229 4106 908 2060 133 208 1064 137 2128 266 480 428 532 3373
3ed8ff8 168 84 198 336 168 199 100 1785 1034 202 154 142 524 131 894 131 262 1632
3e9ddf4 1 64 322 580 290 328 3566 2024 153 160 159 224 972 70 1944 70 140 3589
2af0f77 12 17 39 232 116 773 58 464 58 88 100 151 481 25 146 905 49
3bb7def 340 10 20 40 492 964 482 4527 806 2822 311 116 214 464 312 1228 2726 307 122 614 4711
3ef3fef 75 13 26 128 501 54 27 95 27 264 294 20 62 172 170 31 174 86 129 86 86 528
3fffdbf 4140 724 1448 2896 1652 2580 10201 664 2634 6838 579 204 1000 2212 816 4548 3884 2832 905 388 1876 1810 1942 11939
36fffdf 4719 1562 3124 6248 7777 41482 3384 1692 846 14734 24353 2408 861 364 3654 1722 13888 26054 3472 6944 6944 6944 41482
3fddff8 146 73 45 73 651 432 46 1534 864 48 61 61 352 240 215 11 480 608 60 240 1584
3edfffd 27505 7784 3892 1946 10013 1946 973 4623 973 23369 16185 973 1423 8148 10150 12152 4745 9726 6076 9632 3038 5075 30017
3f37dff 336 73 146 292 248 572 60 206 1144 6137 3294 143 38 225 152 412 598 1652 3304 37 74 6159
3efbdff 15136 2720 5440 10880 11276 5638 958 2720 19832 97971 58654 2819 1624 14040 3248 13732 7318 4454 30184 46636 1319 2638 108851
3bfa7f1 117 856 428 2936 1712 214 274 206 37 154 320 640 1708 160 320 3102 160 74 68
3ebffdd 2502 576 976 382 488 191 297 191 1273 1564 244 206 896 824 752 694 376 376 976 376 412 2796
3e7fdff 2200 1462 3807 7614 13028 6514 91968 89820 117775 674461 354972 22455 1252 738 369 2504 61484 87734 180107 360214 16365 32730 642579
3bbafd6 948 1896 27784 49276 13892 56491 55568 3473 11772 2344 9376 18752 16804 4688 33608 8855 103629 4688 18356
200027effddf 3512 603 838 1124 1604 194 6292 10816 49239 26760 2677 998 1911 368 4544 2640 1596 2454 10472 25360 2591 5236 45489 368 184 552
3efffff 33 16 32 64 32 16 203 236 440 120 2067 1110 89 54 17 54 108 214 27 54 544 1088 115 230 1953
3dfffff 25977 3860 7720 15440 44708 30688 15344 102006 16668 5306 31346 28144 3860 8188 12049 2812 31820 16120 25584 57048 4030 78246 15910 7955 71305
3bedfff 4159 809 1618 3236 3008 2036 7296 3648 24352 12556 1824 5207 1500 1732 1618 3464 6928 6324 12648 1732 24352 1504 10947
3ef7dff 28620 587 4451 8902 4451 56489 17804 32540 56178 314941 169402 8135 12524 18786 43542 14582 10378 25048 85162 170324 3277 6554 312323
3efffff 3007 428 856 1712 782 214 799 2520 4184 1816 20841 11362 1084 211 680 1688 844 422 3130 1843 5684 11368 1421 2842 19472
8000007ffffff 19916 8210 9714 12722 16556 17519 40780 20390 136369 64041 10195 18738 5041 2000 9706 6706 14706 16000 20059 29412 79214 7353 9353 135075 10706 39901 6706 6706
3bffffd 35413 10564 8012 6920 11656 5828 2914 18060 2914 11488 22168 2003 1793 10792 12264 13736 8936 11740 11216 9800 5870 4794 6132 40867
3bffdff 20451 1878 4868 3114 1897 2720 1360 680 3203 340 11798 1248 1267 10182 6012 1842 2929 2852 108 1864 767 1808 3006 20920
9800027efffff 241396 94094 108668 98056 116592 99330 50232 337240 540848 106474 2780093 1499866 152367 6884 69966 149972 146816 93288 269738 284312 665480 1496714 183525 315930 2542631 79520 39760 17040 34080 68160
3e9bdbf 1 2 4 2 10 2 2 7 4 12 2 3 6 12 2 3 3 3 3 13
3cffddd 4 68 136 268 772 134 394 135 744 119 72 4 4 144 260 582 130 130 57 130 1261
3af96fe 2 4 8 4 36 4 2 26 6 6 2 12 17 3 6 4 41 6 7
3bd37fd 88 166 332 166 1159 664 332 1798 1328 194 332 254 896 97 720 656 90 2906 360 580
3effddf 2894 524 1048 1572 786 2963 393 2729 1048 2888 1048 858 720 1716 2712 1658 1875 1356 678 858 858 858 3746
3fa5dff 108 54 108 216 324 648 1188 594 4170 621 2484 481 54 108 1112 2906 554 556 441 556 4709
1e1b5ff 89 86 172 86 436 86 10 426 89 129 99 79 164 426 851 79 30 79
3deddfc 19 150 300 124 1090 47 89 137 689 137 56 37 224 722 168 112 112 1 112 1238
aa40027fff5df 1922 1064 1308 1144 1786 806 2592 806 806 806 62 796 820 1720 626 405 1201 405 3793 405 1201 405 1201 820 284 368 184 184 184 184
8e0127fffd7f 58974 11643 22602 44448 22602 11643 150578 22458 22818 45906 22818 10212 37119 684 41604 92288 37119 10212 21378 32164 21018 32884 21018 78790 504 252 504 180 180 180 720
8040087ddfffd 38474 21792 38122 24215 37106 20638 100059 20638 44260 100794 48801 7165 32012 38474 10220 69486 17737 55799 21314 21314 39474 22891 173343 2308 7154 3154 6308
840007fffd7f 4998 1155 1656 2440 1329 11463 5276 1111 1329 3486 1329 1442 2401 654 6640 2991 721 2488 1462 3309 1244 3745 1244 7231 654 218 436
100027fffd7f 22331 4704 6868 9926 6633 1577 4328 4328 4328 10561 4328 953 6510 12704 7622 6351 17427 4446 2223 2223 2223 2223 2223 12784 2540 1270 3810
8000007ebffff 9727 4180 4488 5104 2552 1276 3360 1276 3360 1276 12665 6336 792 670 4877 3872 6552 5360 3276 3276 7163 2562 5212 13572 3872 3872
3ffb5f7 31 14 28 146 56 30 54 24 28 28 37 52 47 19 76 38 19 71 19 21 19 21
a900027ffd77f 28764 13001 13923 15300 14374 11098 15116 6831 18647 6831 5076 13919 13923 12546 16226 18576 8006 4812 11479 4812 30126 6567 7969 12079 467 4182 1618 1618 5128
a000527effdff 6778 1526 2292 3692 1978 1055 16866 1055 12296 956 3418 956 1182 4070 760 5620 10034 4570 1339 1339 3165 7103 3165 10521 760 132 132 132 578 578
a000027f7f7ff 1784336 352116 589304 1006216 599404 789228 394614 197307 919230 1104360 453911 321430 26188 774528 746432 277144 1465404 775800 527973 193950 430998 1784479 430998 1077562 114928 57464 86196 86196
3d917fe 57 171 342 171 29 142 2001 933 121 171 100 556 1112 133 1952 278 139 68
3fd75ff 460 14 164 328 164 604 164 1576 792 5 164 260 322 768 192 514 130 384 192 661 192 820
8000026ffdeff 6424 1452 2460 4254 2714 3754 4028 1357 1357 798 2462 1544 3008 2408 666 5794 2082 1041 9096 1041 4260 1060 2148 444 222 666
a100483fff7ff 4410 508 1016 2032 1882 2160 1968 1428 5810 3366 1430 1430 442 1754 1706 1768 3066 3032 2822 2134 314 1755 5129 1755 1763 444 888 444 444 444
9000d07fbffff 36616 4872 8184 14808 10276 7574 17444 7574 45699 25944 14028 10882 1224 3260 15340 21224 8080 25860 11118 28255 11118 16844 18946 14865 30215 1560 4872 4872 4872 5392 10784
1afb7fe 56 112 224 6500 3250 20101 12776 1625 4274 1936 3306 1404 1904 3364 5012 10998 841 21689 8854 94
3bfb7df 2796 424 848 1696 1493 5684 3690 848 988 424 424 508 2880 1016 1419 2420 352 704 4452 4124 508 932
5000263ffdbf 6241 825 1366 2306 1929 722 573 404 1224 1978 1224 339 1719 3642 1782 994 4301 1143 2074 820 1978 284 142 64 362
8100007d7ffff 6264 1932 2286 2994 2570 2682 1604 3867 1604 3867 6132 3290 276 596 3392 3114 2770 4610 4918 1887 1887 3248 2150 10796 1578 526 1052
de8778 1 2 1 10 1 6 1 1 2 6 1 1 1 10
39baff0 186 55 178 93 430 378 74 74 17 55 72 89 36 326 727 36 110
3af1f70 1676 838 5320 419 3352 419 546 254 512 1024 3330 128 999 6471 18 342
3fbb7fe 140 280 5944 11960 568 26947 5980 46811 40142 6246 70 1748 6992 3496 12444 3111 33884 3111 6222 64570 1748 7762
a000407fcfdff 22253 2732 5192 2596 1298 4207 1298 10110 9976 2562 5387 2340 1361 6796 11636 2909 5903 2909 5852 3096 10170 3096 16223 272 136 204 204
a900427ffddff 5742 1822 2328 2682 3418 3698 2178 15516 7396 1849 4976 1849 1302 3934 1974 1946 9488 3322 1186 4744 3030 7261 3030 12237 1316 658 329 658 329 658 658
1bfb7ff 241 241 482 964 482 2583 1354 330 574 702 241 199 382 382 764 1146 191 382 2674 382 1899 191
400027ffddff 9522 2901 4141 5998 4752 5980 4904 617 2390 2690 5066 2690 4141 4141 2284 7244 4764 3524 12741 2382 1191 1491 1191 6557 1661 623 2284
2080203fed7ff 5540 780 1560 3120 1464 1220 976 6398 2658 3024 610 854 2510 2250 4776 3156 2048 950 2170 1329 5233 1085 2697 732 244 488
400027ffddff 202 95 107 118 140 96 119 11 76 68 117 35 83 107 96 96 96 96 226 48 24 36 24 252 83 13 96
8080a03dedfff 5046 758 1516 3032 1952 1406 1081 6545 1081 2705 3250 2926 110 2108 2180 4112 4006 3840 1626 1626 2812 2110 6988 756 756 104 1408
3abfff9 32885 41404 20456 10228 35578 10228 35578 28708 5114 31846 10351 4473 18556 17892 17228 34456 8614 8614 92454 8946 51143
3ffff7f 88231 548 19760 16416 8208 53716 13072 8208 10260 4104 50480 4521 6179 35328 27512 19696 16472 9340 9848 4924 9788 4924 32360 13756 87397
a500407fffdbf 7624 2010 2704 1648 2653 1056 1056 2440 1320 2395 1320 572 3078 3280 1936 1264 3917 1264 1264 1672 872 1920 872 4315 1316 4 592 592 68 68
8000007bfffff 344054 131376 141756 162516 138930 146484 73242 36621 199890 36621 61664 189774 22794 4514 160320 168840 139052 195130 177360 38594 138226 63637 63637 149178 387234 120996 120996
3feddff 7102 945 1890 3780 3370 1685 12441 6740 3748 1897 2363 1685 2095 4062 4190 4752 1814 7256 3628 1814 6611 1814 9610
a200027fff7df 1339996 559586 705052 788924 1005022 132226 1243398 1094214 1192444 553465 553465 11710 407508 775312 668020 596246 245652 1223390 1104524 620496 378482 1975207 378482 782763 414120 207060 348244 136468 136468
8000127fffdff 1818 403 758 1444 758 403 1818 1094 1358 382 1176 382 34 960 469 208 469 960 34 1862 714 357 2097 417 3213 48 24 48 120
8040007dfeffd 4524 1008 864 8548 3310 1655 13877 1655 8293 3604 4922 3108 4300 1876 7816 4200 5106 5584 1532 1532 4340 2458 10408 864 288 576
81004a7bfdfff 20151 5514 7092 11961 10176 16959 7580 5660 29403 3790 12064 12870 3392 9065 9508 2223 16162 14749 16548 19209 8274 8274 11919 30681 3936 1968 1870 3740 3838 7676
3ff77ff 21796 4952 9904 19808 9904 55058 39616 19222 18636 17464 9611 6217 5152 11692 20608 19988 4558 18232 42578 21228 10614 36981 10614 29943
100027fffdef 82042 18311 27374 40876 9063 40122 34374 36750 17187 37248 17187 2932 27525 42522 25600 22048 35935 25446 42524 20668 10334 28709 10334 65957 9248 4624 13872
8081007bfffff 46378 9848 11543 24516 7796 71813 23696 11848 132187 16437 79526 43970 502 11969 24561 8153 46446 67408 45904 57031 61839 22952 18363 29000 86434 8153 9178 5777 11554
a4000c7ffb7ff 379 122 238 122 555 464 240 224 210 176 53 53 53 210 176 53 224 240 464 238 122 555 122 379 6 6 6 6 6 6
a400027ffddff 197580 97518 99210 101646 100590 102714 105270 75688 88532 36754 106608 38934 98790 97098 96774 102702 98466 102270 141836 69828 52133 65113 38651 187383 95826 948 32258 34438 30078
8041227ffffff 252036 41452 75672 133596 108332 92266 84233 222564 68258 48221 204640 178496 43818 12768 103840 126744 43284 184396 130298 138331 54098 76362 114323 54098 146364 368678 7232 3616 76200 28184 6900 108332
8080103dfffff 1427606 136802 273604 547208 201892 287547 1480191 335104 167552 83776 556743 551729 16091 63162 575066 652576 252648 1018848 591223 212503 661964 307476 165491 449461 1115427 305080 68122 236958
8081247ffffff 2441160 847947 962376 1191234 1165176 880926 515928 2227760 880926 515928 3887340 1645428 235311 315920 1209159 801652 1997198 2006436 304130 1435992 429040 1963710 1435992 429040 1368880 3700291 733518 75465 150930 150930 370281 740562
8080243df7fff 383616 35738 71476 197594 515480 366150 281872 1003490 183075 67691 574150 323712 47942 124856 223022 444782 494376 459726 598264 138778 415374 138778 321188 692842 98797 197594 98797 197594
8641007ffdfff 264126 111199 118928 124255 104589 108110 91465 94645 66472 49597 164465 122818 13546 128761 127636 113601 143921 125088 140067 138271 32722 89875 24993 116458 252822 103470 32722 10131 20262 5577 100222
3f7ffbf 11360 1888 3776 7552 3744 5600 12506 8313 936 3470 2572 1400 216 4216 5040 864 11792 5896 1010 509 20236 2948 1474 8916
1000027ffdbff 52060 13706 20876 31948 28688 14344 7172 81055 40402 8305 31379 13198 19238 25652 9804 35208 47540 25839 11568 22506 90097 17604 2776 35301 6536 3268 9804
240027fffb7f 7405 3596 4732 4544 6338 9080 1982 4493 1982 4493 1982 436 3259 2574 6664 3622 3041 14017 1811 508 6188 1811 508 6188 2460 1230 1230 2460
8080803ffffff 46671 6463 12926 25852 16464 9040 52282 11464 466 21906 42652 25438 2904 992 19916 21284 1984 37224 27068 11326 4848 21440 15380 21036 12134 79896 4848 1616 3232
2fda7ff 5875 924 1848 3696 1848 3240 7392 3384 28262 14784 1770 171 5122 342 1734 8944 17546 2236 4472 28418 4038
3fd3fe1 20 72 156 78 577 312 39 8 11 20 80 16 160 320 21 2 587 32 35
3fffbff 360 52 104 208 136 68 467 272 104 34 102 68 16 164 160 32 312 165 78 156 78 488 78 39 209
240026fffbff 28055 10841 14610 15076 16008 5001 233 16174 20435 7777 10945 5882 282 11031 12973 15272 14708 10890 25060 7354 3677 32963 3677 13150 7072 3536 3536 7072
1040127ffffff 9130 3080 4450 4910 4450 3080 13873 7160 6050 1790 2680 4490 1790 1432 4618 1710 9718 6453 4618 1432 5524 4187 12757 2762 1381 10341 1710 855 1710 1425 2850
8040127effeff 51927 16796 25024 30056 25024 16796 84309 12512 56094 37264 31280 1088 7198 27933 8568 48784 41128 49349 14396 35634 11060 37244 25762 81114 8568 4284 8568 7140 14280
8100227ffdfff 246915 73205 107762 157552 125236 68950 75793 247319 51968 25984 270225 157943 25389 104596 107762 57972 189868 196818 145946 88602 71127 132656 40458 130252 368184 38648 19324 47650 34986 70636
1200183ff7bff 2254 350 700 1400 817 4500 2332 1656 1795 466 1490 414 414 1490 1656 1795 466 2332 1400 817 4500 700 350 2254 234 117 117 234
8400887dffffd 2697248 1165191 1964055 998615 8914431 3894935 1889966 1361932 3507018 3562734 2903223 241229 1531518 2697248 366327 3429363 3653759 865869 3496651 4135530 1156546 2530290 1573495 7663981 366327 33175 525548 308350 616700
9240027ffdfff 14544 6996 7522 7522 7134 7436 5942 6986 6890 2150 1520 5592 2150 7272 6746 7522 7910 6832 9706 5674 2741 14659 3597 1775 7950 6470 444 608 1572 3214 1520
8161227ffffff 10722426 4976139 5582201 6063195 5608163 4050677 3576046 4932336 2673444 1474906 9262298 5539002 870190 176066 5570221 4370077 5805471 6870359 7627963 7256142 1382068 4608476 3939042 483758 5416094 11825286 4521767 655285 138184 276368 151690 75845 1788023 3576046
2e6deff 118 4 61 122 126 63 316 204 48 127 69 12 4 57 118 236 427 110 55 263
9080103ffffff 31100 4130 8260 16520 15870 9441 32348 1004 15027 3591 28728 15027 3591 1076 10450 15890 3858 19322 16007 9410 10414 5709 24327 10414 5709 52051 2510 502 1004 1004
8400803dfffff 576776 59589 119178 238356 130316 65158 655023 204656 214280 379897 332192 204877 9182 49958 248135 319010 99916 446312 308701 165148 386272 65577 277100 194526 628825 167928 55976 111952
8900027ffdfff 765738 335639 368212 412183 376351 296210 388274 336647 98266 106221 311441 226994 40507 364953 368212 324241 448015 492324 239978 219667 534920 273619 149413 87310 560031 303066 21175 99678 199356 25207
fe07f8 242 72 410 484 130 2047 1066 93 242 194 580 1160 145 290 1933
3fedfff 7851 995 1990 3980 2544 4093 16152 8076 51664 28211 4038 8906 5756 2708 4148 5416 7746 10076 30440 3072 4542 53935 3873 18300
cde1227ffffff 402539 156414 172343 143398 160580 178591 160580 159534 134061 106373 325496 262787 21700 8335 155922 222353 234628 142886 274939 172632 136876 176493 114243 7072 226765 511252 134192 67096 36196 72392 6293 6293 80941 12586 6293 6293 6293 184884
3fedfff 40160 6984 13968 27936 15712 24440 4139 556 47710 37960 12498 30773 3928 16370 16806 40160 20080 20399 20718 3010 6020 43980 3827 75394
9000207fdefff 147442 68744 56634 32414 85024 114548 66419 377083 210806 99144 127855 149481 10098 45476 103978 121246 162480 182564 45438 138514 174660 136902 115276 298962 80854 18290 5494 93650
80404a7ffffff 1227953 174241 308006 423262 264072 892762 614078 418837 1815321 528496 362938 691563 196970 93454 507544 493190 566566 769360 444010 999818 593108 27154 277904 1224426 516716 1405249 40476 20238 111798 223596 132036 264072
a040227ffffff 423829 86821 141044 172456 121470 180776 159762 411573 101334 104518 43834 208261 38682 14424 171874 183308 167328 252290 138748 205402 46409 72094 38767 283013 186880 433823 32598 16299 138748 60735 5440 121470
a040027f7ffff 3333991 1648800 2108586 2122196 2432468 1489768 744884 372442 1488506 2554958 860160 1443316 296662 115500 1532193 1226512 2556976 2042924 1446040 754554 361510 1147598 4090884 1332917 4289129 1189014 594507 311455 849156 622910
2000027ffffff 2923342 1329528 1675884 1877010 2770848 2344946 1172473 6217777 4689892 2817813 217547 1375636 583802 342574 1251240 983172 2845054 1668320 3212002 1247457 585845 2343380 1909069 8159563 742844 4705978 983172 491586 1474758
9000c07ffefff 548504 246779 244588 240206 202784 195605 189720 100795 414788 272710 177850 142290 16416 287923 276312 284678 310460 264701 293044 100145 67326 241382 257046 217448 359738 248970 11870 5935 88925 177850
a080243efffff 192757 27648 55296 110592 280982 215032 152689 423727 148724 161274 48780 207399 45678 63109 101556 67704 185176 149082 180692 180692 117472 72299 403951 140003 408842 45173 90346 13563 27126 94830
8000483ff7fff 205282 42203 84406 168812 110658 311608 221102 154083 611070 138714 132317 272326 16713 52172 110907 208688 286780 142268 328068 213065 2918 92900 367373 169642 494513 43532 87064 130596
a000207ffffff 132 21 32 54 34 74 64 143 60 45 16 76 3 16 45 60 74 34 54 76 3 32 21 132 64 143 10 54 10 54
2000027ffffff 20485788 4141482 6498972 10321956 4941460 2470730 1235365 12839896 8544926 8463519 566368 3695484 3695484 390960 7035922 10701416 4239828 10222976 4546174 4502613 2555744 6449482 4562735 19461560 2565912 10666108 1783992 891996 2675988
8400803ffffff 91809 9922 19844 39688 19844 9922 54599 44500 35842 102707 79694 44177 6028 15894 44677 53104 31788 15894 44677 15894 66664 38066 14967 43526 28559 144866 20388 6796 13592
8100807dfffef 1080 180 247 381 38 329 345 220 544 595 360 58 58 360 595 345 220 544 329 381 38 247 180 1080 113 95 95 113
8000807ffcfff 86518 36005 38010 42020 33570 31135 42864 43708 26708 99733 77708 56640 42235 42278 34000 50470 46589 25722 66940 38586 22803 55324 49516 140156 34000 9708 43708
3ffffff 295 19 38 76 152 264 92 1221 679 61 21 57 38 28 42 206 112 56 342 628 81 171 1175 28 14 130
2dedfff 12992 2400 4800 9600 6208 9656 4828 34801 13104 1475 10016 10404 1552 5120 5472 12992 9832 19984 157 33315 6496 28468
8040927ffffff 124440 30475 47924 61112 47924 30475 202146 47924 30475 124440 83304 83867 2252 27260 71205 17526 134776 95232 71205 27260 17526 71205 27260 93440 61917 200946 13026 6513 13026 13026 15197 30394
8200927ffcfff 1443508 631738 735966 850710 781174 836898 608442 436360 232481 1511432 780524 754467 677022 662258 621222 920246 814914 1228526 368880 697611 241062 918484 680617 1772858 527510 93712 14301 28602 221375 442750
9040127ffffff 112 31 52 84 52 31 188 10 65 16 86 65 16 16 65 10 84 86 65 16 52 31 112 52 31 188 10 5 10 5 10 10
90001b7ffdfff 57710 28200 28745 31355 30485 30007 36322 16476 23869 6358 23428 28117 6358 28420 28745 26135 32225 31833 24562 17726 14205 50224 21974 20577 50804 26895 760 1520 483 206 10684 19180
8100007b7ffff 65112 18574 21405 27067 20699 17807 31384 15692 7846 58406 33448 29154 516 2718 28666 30897 26615 38871 44961 25571 24989 30352 20539 72931 15743 5017 10726
9840027ffdfff 250182 120247 146840 163137 148095 177035 103833 130834 43982 66508 117096 101335 10397 125091 98498 130543 178179 119155 94373 81982 222556 137698 91706 61091 238649 93654 29270 7619 69591 15238 30476
9000407ffffff 1485192 617624 632104 661064 533044 448464 240442 136431 723383 663460 627911 527105 6974 16764 721260 732688 670200 822612 744116 32420 409028 177924 589316 612440 614804 1159626 603144 32420 18396 617168
9000407ffefff 52209 15050 17079 21137 15300 20883 15981 13530 49251 24100 23830 12670 2423 23632 27111 19727 31820 16433 26689 22788 2677 23560 23830 20450 39880 13021 11079 7030 17070
""",
}


def constants():
    # Lower bounds after scaling out d^2. Extra linear terms have positive sign.
    for q, cutoff in ((3, F(14, 27)), (4, F(19, 36))):
        a = 1-cutoff
        margin = (a*a/6 - (2*cutoff-1)*a if q == 3 else a*a/8) - (cutoff-F(1, 2))
        assert margin > 0
        print("packing threshold", q, cutoff, "margin", margin)
    for q in (3, 4):
        for s in range(2, 18):
            for r in range(1, s):
                c, h = q*r+1, q*s+1
                for k in range(1, 10):
                    d = c+k*h
                    assert (d-s)*(h-1) >= 2*d*s
                    assert c*r+(k-1)*h*s+h*s-d*s == -c*(s-r)
                    assert d-3*s >= c
                    for z in range(d+1):
                        assert (d-z)*(d-z+1)//2 + z*(z-1)//(q-2) >= s*s


if __name__ == "__main__":
    paths()
    profiles()
    constants()
    packing()
    mixed_trees()
    print("All exact checks passed.")
