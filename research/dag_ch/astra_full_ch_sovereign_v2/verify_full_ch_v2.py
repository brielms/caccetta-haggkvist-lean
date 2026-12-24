"""Deterministic finite checks for report.md. No external dependencies."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, permutations, product
from math import factorial


def check(condition, *context):
    if not condition:
        raise AssertionError(context)


def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m -= b


def union(values):
    total = 0
    for value in values:
        total |= value
    return total


def interval(n, start, size):
    return sum(1 << ((start + i) % n) for i in range(size))


def rot(n, a, t):
    t %= n
    return ((a << t) | (a >> (n - t))) & ((1 << n) - 1)


def window(n, a):
    return rot(n, a, -1) | rot(n, a, -2)


@lru_cache(None)
def blocks(n, a):
    """Represent a cyclic component by (start, length, mask)."""
    check(0 < a < (1 << n) - 1, n, a)
    result = []
    for s in bits(a & ~rot(n, a, 1)):
        length = 1
        while a >> ((s + length) % n) & 1:
            length += 1
        result.append((s, length, interval(n, s, length)))
    check(union(c[2] for c in result) == a)
    return tuple(result)


def pull(n, source, ordered, step):
    """Pull back an order along inclusion (0) or one expansion (1)."""
    out, assignment = [], {}
    for s, length, target in ordered:
        a, size = s - 2 * step, length + step
        bucket = []
        for c in blocks(n, source):
            offset = (c[0] - a) % n
            if offset + c[1] <= size:
                check(c not in assignment)
                assignment[c] = target
                bucket.append((offset, c))
        out.extend(c for _, c in sorted(bucket))
    check(len(out) == len(blocks(n, source)), source, ordered, step)
    return tuple(out), assignment


@lru_cache(None)
def factor(n, x, h, y, step):
    count = 0
    for order in permutations(blocks(n, y)):
        direct, f = pull(n, x, order, 1)
        middle, g = pull(n, h, order, 1 - step)
        indirect, b = pull(n, x, middle, step)
        lookup = {c[2]: g[c] for c in middle}
        check(direct == indirect and f == {c: lookup[b[c]] for c in b})
        count += 1
    return count


def active_adjoint(rows):
    rights = {(1 << len(rows)) - 1}
    for row in rows:
        rights.update([a & row for a in rights])
    pairs = []
    for u in sorted(rights - {0}):
        t = sum(1 << i for i, row in enumerate(rows) if u & ~row == 0)
        if t:
            pairs.append((t, u))
    by_member = [0] * len(rows)
    for j, (t, _) in enumerate(pairs):
        for h in bits(t):
            by_member[h] |= 1 << j
    return pairs, [union(by_member[h] for h in bits(u)) for _, u in pairs]


def hosts():
    total = edges = factors = collisions = nonconstant = 0
    for q in range(3, 9):
        n = 2*q + 1
        full = (1 << n) - 1
        labels = [1 << i for i in range(n)]
        rows = [interval(n, i+1, 2) for i in range(n)]
        for k in range(1, {3: 5, 4: 7, 5: 8, 6: 9, 7: 10, 8: 11}[q]+1):
            old = labels
            pairs, rows = active_adjoint(rows)
            labels = [union(old[h] for h in bits(t)) for t, _ in pairs]
            total += len(rows)
            collisions += len(labels) - len(set(labels))
            check({interval(n, s, r) for s in range(n) for r in range(1, k+2)}
                  <= set(labels))
            by_label = {}
            for i, a in enumerate(labels):
                by_label[a] = by_label.get(a, 0) | (1 << i)
            contained = {}
            for a in sorted(by_label):
                check(min(c[1] for c in blocks(n, full ^ a)) >= 2*q-k)
                contained[a] = sum(1 << j for j, b in enumerate(old)
                                   if any(not b & ~c[2] for c in blocks(n, a)))
            separated = {}
            for i, (t, u) in enumerate(pairs):
                a = labels[i]
                inter = full
                for h in bits(u):
                    inter &= window(n, old[h])
                check(inter == a and contained[a] & ~t == 0)
                for j in bits(rows[i]):
                    edges += 1
                    b = labels[j]
                    check(not a & ~window(n, b))
                    if k == 2*q-1 and len(blocks(n, a)) == 1:
                        pull(n, a, blocks(n, b), 1)
                    if len(blocks(n, a)) > 1:
                        _, mapping = pull(n, a, blocks(n, b), 1)
                        if len(set(mapping.values())) > 1:
                            nonconstant += 1
                            check(k >= q+2)
                            for c, d in combinations(blocks(n, a), 2):
                                if mapping[c] != mapping[d]:
                                    dst = (j, *sorted((mapping[c], mapping[d])))
                                    src = (i, *sorted((c[2], d[2])))
                                    separated.setdefault(src, set()).add(dst)
                        for h in sorted({old[v] for v in bits(u & pairs[j][0])}):
                            factors += factor(n, a, h, b, 1)
                for h in bits(t):
                    x = old[h]
                    if len(blocks(n, x)) > 1:
                        for b in sorted({old[v] for v in bits(u)}):
                            factors += factor(n, x, a, b, 0)
            # A surviving pair witnesses a nonconstant path. Iterate on pairs
            # with the actual vertex index, even when two masks coincide.
            live = set(separated)
            for _ in range(1, k-q):
                live = {src for src in live if not separated[src].isdisjoint(live)}
            check(not live)
            if k == 2*q-1:
                # The single-component sufficient arc test ends one level earlier.
                continue
            incoming = [0] * len(rows)
            for i, row in enumerate(rows):
                for j in bits(row):
                    incoming[j] |= 1 << i
            for b, ids in by_label.items():
                windows = [window(n, c[2]) for c in blocks(n, b)]
                required = union(ii for a, ii in by_label.items()
                                 if any(not a & ~w for w in windows))
                for j in bits(ids):
                    check(not required & ~incoming[j])
        print(f"q={q} through k={k}, final active order {len(rows)}")
    check(nonconstant and collisions and factors)
    print("Vertices, arcs, repeated masks, nonconstant arcs, orders:",
          total, edges, collisions, nonconstant, factors)


def lift_bounds():
    # Check every pair of merge lengths, including one or both zero-length
    # predecessor walks. The start c cancels before comparison.
    cases = cuts = 0
    for q in range(3, 201):
        p = 2*q+1
        for l1, l2 in product(range(1, q), repeat=2):
            r1, r2 = q-1-l2, q-1-l1
            check(min(r1, r2) >= 0 and r1+1+l2 == r2+1+l1 == q)
            check(-2-2*r1 == 1-p+2*l2 and -2-2*r2 == 1-p+2*l1)
            check((r1+1)+(r2+1-p)+(l1+1)+(l2+1) == 1)
            cases += 1
    # All masks and ordered pairs of cuts, all nonempty subsets of hit blocks.
    for q in range(3, 7):
        p = 2*q+1
        for mask in range(1, (1 << p)-1):
            cc = blocks(p, mask)
            n = len(cc)
            for a in range(n):
                order = cc[a:]+cc[:a]
                for cut in range(1, n):
                    x, y = order[:cut], order[cut:]
                    for hits in range(1, 1 << n):
                        used = {order[i] for i in bits(hits)}
                        agree = ([i for i in x+y if i in used] ==
                                 [i for i in y+x if i in used])
                        check(agree == (used <= set(x) or used <= set(y)))
                        cuts += 1
    print("Opposite merger length pairs and cut restrictions:", cases, cuts)


def mul(z, w):
    a, b = z
    c, d = w
    return a*c-b*d, a*d+b*c


def norm2(z):
    return sum(t*t for t in z)


def spectral():
    disk = moments = 0
    for i, j in product(range(-9, 10), repeat=2):
        if i*i + j*j > 81:
            continue
        z = Q(i, 9), Q(j, 9)
        a, b = z
        h = norm2(z)
        check(h*(1-a)*norm2((1-a, b)) + (1-h)*(a*a-b*b-h*a)
              == 2*(a-h)**2)
        powers = [z]
        for r in range(1, 14):
            mu = tuple(sum(coordinates)/r for coordinates in zip(*powers))
            H = sum((1-Q(jj, r))*powers[jj-1][0] for jj in range(2, r))
            check(r*norm2(mu) <= 3*h + 2*H)
            check(norm2(mu)*norm2((1-a, b))*r*r <= 4)
            sq = mul(mu, mu)
            check(abs(mul(sq, sq)[1]) <= 2*(r+1)*abs(b))
            powers.append(mul(z, powers[-1]))
            disk += 1
    # Cyclic convolution computes traces of the eighth powers independently
    # of eigenvalue approximation. Remove one constant eigenvector.
    for q in (8, 9, 16, 24, 40, 65, 96):
        p = 2*q+1
        row = [0]*p
        row[0] = 1
        powers = []
        for r in range(1, q//8+1):
            row = [row[j-1]+row[j-2] for j in range(p)]
            powers.append(row)
            base = [sum(powers[t-1][j]*2**(r-t) for t in range(1, r+1))
                    for j in range(p)]
            scale = r*2**r
            check(sum(base) == scale)
            steps = [(i, x) for i, x in enumerate(base) if x]
            v = [1]+[0]*(p-1)
            traces, coeff = [], [Q(1)]
            for k in range(1, q//(8*r)+1):
                for _ in range(8):
                    v = [sum(x*v[(j-i) % p] for i, x in steps) for j in range(p)]
                tr = Q(p*v[0], scale**(8*k))
                check(tr == 0)
                traces.append(tr-1)
                coeff.append(-sum(t*coeff[k-1-j] for j, t in enumerate(traces))/k)
                check(coeff[k] == 1)
                moments += 1
    for n in range(1, 301):
        check(factorial(n)*3**n > n**n)
        check(Q(1, 2)+Q(n, 6)-Q(24*(n+1), 216) == Q(n+7, 18))
    print("Rational disk tests and Perron-deleted coefficients:", disk, moments)


def selector_check(rows, x, p, assignment, allowed, f):
    # Recompute both marginals from the selected individual arcs.
    n = len(rows)
    colors = sorted(set(assignment.values()))
    c, d, r, g, var = {}, {}, {}, {}, {}
    for v in colors:
        edges = [(i, j) for (i, j), w in assignment.items() if w == v]
        d[v] = [sum(p[i] for i, j in edges if j == k) for k in range(n)]
        r[v] = [sum(x[j] for i, j in edges if i == k) for k in range(n)]
        c[v] = sum(x[j]*d[v][j] for j in range(n))
        check(0 < c[v] <= 1 and c[v] == sum(p[i]*r[v][i] for i in range(n)))
        g[v] = sum(x[j]*d[v][j]*f[j] for j in range(n))/c[v]
        var[v] = sum(x[j]*d[v][j]*(f[j]-g[v])**2 for j in range(n))/c[v]
    check(sum(c.values()) == sum(x) == sum(p))
    for j in range(n):
        check(sum(d[v][j] for v in colors) == 1)
        check(sum(r[v][j] for v in colors) == 1)
    for i, row in enumerate(rows):
        energy = sum(x[j]*(f[i]-f[j])**2 for j in bits(row))
        seen = [v for v in colors if i in allowed[v]]
        loss = 0
        for j in range(n):
            share = sum(d[v][j] for v in seen)
            check(0 <= share <= ((row >> j) & 1))
            if row >> j & 1:
                loss += x[j]*(1-share)*(f[i]-f[j])**2
        check(energy == loss+sum(c[v]*((f[i]-g[v])**2+var[v]) for v in seen))
        check(sum(x[j]*c[assignment[i, j]]*(f[j]-g[assignment[i, j]])**2
                  for j in bits(row)) <= 4*energy)
    return c


def selectors():
    trials = 0
    # Heterogeneous independent fibers have explicit positive left and right weights.
    for q in range(3, 10):
        p0 = 2*q+1
        for sizes in ([1]*p0, [1+i % 3 for i in range(p0)]):
            fibers = [[(a, h) for h in range(sizes[a])] for a in range(p0)]
            labels = sum(fibers, [])
            n = len(labels)
            x = [Q(1, 2*sizes[a]) for a, _ in labels]
            p = [Q(h+1, sizes[a]*(sizes[a]+1)) for a, h in labels]
            f = [Q((i*i+3*i) % 17-6, (i % 4)+1) for i in range(n)]
            rows = [sum(1 << j for j, (b, _) in enumerate(labels)
                        if (b-a) % p0 in (1, 2)) for a, _ in labels]
            rev = [sum(1 << i for i, row in enumerate(rows) if row >> j & 1)
                   for j in range(n)]
            # Rectangles are stars on the base, with whole fibers at both ends.
            left, right = {}, {}
            for a in range(p0):
                for v in (2*a, 2*a+1):
                    left[v] = {i for i, (b, _) in enumerate(labels)
                               if ((a-b) % p0 in (1, 2) if v % 2 else a == b)}
                    right[v] = {j for j, (b, _) in enumerate(labels)
                                if (a == b if v % 2 else (b-a) % p0 in (1, 2))}
            for seed in range(5):
                use = {(i, j): (2*labels[i][0] if (i+3*j+seed) % 5 <= seed
                                else 2*labels[j][0]+1)
                       for i in range(n) for j in bits(rows[i])}
                a = selector_check(rows, x, p, use, left, f)
                b = selector_check(rev, p, x, {(j, i): v for (i, j), v in use.items()},
                                   right, f[::-1])
                check(a == b)
                trials += 1
    print("Paired forward/reverse selector tests:", trials)


def mm(a, b):
    return [[sum(x*y for x, y in zip(row, col)) for col in zip(*b)] for row in a]


def minus(a, b):
    return [[x-y for x, y in zip(r, s)] for r, s in zip(a, b)]


def tied_tests():
    trials = 0
    for n in range(6, 16):
        # The old block is a permutation; its inverse is its transpose.
        A = [[int((i+1) % n == j) for j in range(n)] for i in range(n)]
        inv = list(zip(*A))
        for h in range(2, min(6, n-1)):
            C = [A[i][:] for i in range(h)] + [[int(j in (0, 1)) for j in range(n)]]
            B = [[int(i in (j, (j+1) % n)) for j in range(h)] + [0]
                 for i in range(n)]
            D = [[int(i == j+1 and i < h) for j in range(h+1)] for i in range(h+1)]
            lam = [[1]*h+[0]]
            p = [[1]*n]
            M = mm(C, inv)
            a = minus(p, mm(lam, M))
            H = minus(D, mm(M, B))
            check(min(a[0]) >= 0 and minus(mm(a, A), minus(p, mm(lam, C))) == [[0]*n])
            dual = [v+w-1 for v, w in zip(mm(a, B)[0], mm(lam, D)[0])]
            check(dual == [v+w-1 for v, w in zip(mm(p, B)[0], mm(lam, H)[0])])
            check(max(dual) <= 0 and sum(C[-1]) > 1 and min(map(sum, C)) == 1)
            for mode in range(3):
                z = [[Q((2*i+mode) % 5, 3)] for i in range(h+1)]
                r = [[Q((i+mode) % 3, 4)] for i in range(n)]
                y = mm(inv, minus(r, mm(B, z)))
                check(mm(A, y) == minus(r, mm(B, z)))
                check(minus(mm(C, y), mm(M, r)) == minus(mm(H, z), mm(D, z)))
                gain = mm(p, mm(B, z))[0][0]-sum(row[0] for row in z)-mm(p, r)[0][0]
                tie = mm(lam, mm(H, z))[0][0]+mm(lam, mm(M, r))[0][0]
                check(gain+tie == mm([dual], z)[0][0]-mm(a, r)[0][0] <= 0)
                trials += 1
    print("Schur dual controls with old-row slack:", trials)


def circle_equality():
    supports = cycles = 0
    for q in range(3, 9):
        p = 2*q+1
        for mask in range(1, 1 << p):
            supports += 1
            start = next(bits(mask))
            seen, path = {}, []
            i = start
            while i not in seen:
                seen[i] = len(path)
                step = next((d for d in (2, 1) if mask >> ((i+d) % p) & 1), 0)
                if not step:
                    break
                path.append(step)
                i = (i+step) % p
            else:
                cycle = path[seen[i]:]
                cycles += 1
                check(sum(cycle) % p == 0)
                check((2*len(cycle) == sum(cycle)) == (mask == (1 << p)-1))
        # Exact two-coordinate transfer in the stronger coefficient bound.
        for t in (Q(1, 13), Q(1), Q(17, 3)):
            for a, b in product(range(13), repeat=2):
                x, y = Q(a, 12), Q(b, 12)
                u = min(x+y, 1)
                check((1+t*x)*(1+t*y) >= (1+t*u)*(1+t*(x+y-u)))
    print("Circle supports and completed farthest cycles:", supports, cycles)


def marker_steps(word, n, q, radius, length):
    # Round 1 scan on the union of the windows. Every inspected walk here
    # uses steps 1..3 on 3q+1 points, hence repeats no label within q steps.
    p = 2*q+1
    check(len(word) == 2*radius+length+1)
    positions = [[] for _ in range(n)]
    for j, v in enumerate(word):
        positions[v].append(j)
    blocked, marks = [False]*len(word), []
    for bucket in positions:
        for j in bucket:
            if not blocked[j]:
                marks.append(j)
                for h in range(max(0, j-q), min(len(word), j+q+1)):
                    blocked[h] = True
    marks.sort()
    steps = []
    for a, b in zip(marks, marks[1:]):
        gap = b-a
        check(q+1 <= gap <= p)
        for j in range(max(a, radius), min(b, radius+length)):
            steps.append(2 if j-a < p-gap else 1)
    check(len(steps) == length)
    return steps


def winding():
    rectangles = marked = 0
    for q in range(3, 11):
        n, p = 3*q+1, 2*q+1
        radius = (n+3)*q
        k = 2*radius
        bad = set()
        for v, d in product(range(n), (1, 2, 3)):
            ref = [(v+j) % n for j in range(1, k+1)]
            follow = [(v+d+j) % n for j in range(k+1)]
            values = []
            for jump in (1, 2, 3):
                history = [(v-jump*j) % n for j in range(k, -1, -1)]
                one = marker_steps(history+ref, n, q, radius, k)
                two = marker_steps(history+follow, n, q, radius, k+1)
                shifted = marker_steps(history[1:]+follow, n, q, radius, k)
                check(shifted == two[1:])
                values.append(sum(two[:-1])-sum(one))
            for a, b in combinations(values, 2):
                check((a-b) % p == 0)
                rectangles += 1
            if len(set(values)) > 1:
                bad.add((v, (v+d) % n))
        # These are lower bounds from explicit nonzero witnesses. The
        # all-history mark set may be larger. Here x=p_vector=1/3.
        b = Q(2, p)
        delta = 1-b*Q(n, 3)
        check(delta > 0 and bad and Q(len(bad), 9) >= delta**2/(2*(1-b)))
        check(Q(1, 3) >= delta/(1-b))
        marked += len(bad)
    print("Marker rectangle comparisons and witnessed marked arcs:", rectangles, marked)


if __name__ == "__main__":
    hosts()
    lift_bounds()
    circle_equality()
    spectral()
    selectors()
    tied_tests()
    winding()
    print("PASS")

