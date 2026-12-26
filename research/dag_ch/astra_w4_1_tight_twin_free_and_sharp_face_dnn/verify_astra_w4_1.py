"""Finite exact checks. Run with -u -B -W error, no external data or solvers."""
import sys
from fractions import Fraction as F
from itertools import combinations, product
from math import isqrt

if not __debug__ or not sys.dont_write_bytecode:
    raise RuntimeError("Run with assertions and -B")


def reverse(g):
    h = [set() for _ in g]
    for i, row in enumerate(g):
        for j in row:
            h[j].add(i)
    return h


def circle(m, d):
    return [{(i+j) % m for j in range(1, d+1)} for i in range(m)]


def step(g, s):
    return set().union(*(g[i] for i in s))


def ball(g, s, r):
    for _ in range(r):
        s = s | step(g, s)
    return s


def free(g, q):
    return all(i not in ball(g, row, q-1) for i, row in enumerate(g))


def strong(g, deleted=()):
    left = set(range(len(g))) - set(deleted)
    for h in (g, reverse(g)):
        s = {min(left)}
        while True:
            t = s | (step(h, s) & left)
            if t == s:
                break
            s = t
        if s != left:
            return False
    return True


def mask2(g, q, bare=False):
    h = reverse(g)
    rows = []
    for i in range(len(g)):
        row = ball(g, {i}, (q+1)//2) | ball(h, {i}, q//2)
        if not bare:
            row |= step(g, h[i]) | step(h, g[i])
        rows.append(row)
    return [[int(j in rows[i]) + int(i in rows[j]) for j in range(len(g))]
            for i in range(len(g))]


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True) if a and b)


def mv(a, x):
    return tuple(dot(row, x) for row in a)


def mat(g, q):
    return [[int(i == j) + q*int(j in row) for j in range(len(g))]
            for i, row in enumerate(g)]


def uniform(n, indices):
    return tuple(F(int(i in indices), len(indices)) for i in range(n))


def solve(a, b):
    n = len(b)
    t = [list(map(F, row)) + [F(y)] for row, y in zip(a, b, strict=True)]
    for j in range(n):
        p = next((i for i in range(j, n) if t[i][j]), None)
        if p is None:
            return None
        t[j], t[p] = t[p], t[j]
        t[j] = [v/t[j][j] for v in t[j]]
        for i in range(n):
            if i != j and t[i][j]:
                t[i] = [x-t[i][j]*y for x, y in zip(t[i], t[j])]
    return tuple(row[-1] for row in t)


def extremes(m):
    """Enumerate by positive support and a basis of active score rows."""
    n = len(m)
    found = set()
    for k in range(1, n+1):
        for s in combinations(range(n), k):
            for rows in combinations(range(n), k-1):
                a = [[1]*k] + [[m[i][j] for j in s] for i in rows]
                x = solve(a, [1]*k)
                if x is None or min(x) <= 0:
                    continue
                w = [F(0)]*n
                for i, y in zip(s, x):
                    w[i] = y
                if min(mv(m, w)) >= 1:
                    found.add(tuple(w))
    return sorted(found)


def phase_one(a, b):
    """Bland phase I for A x <= b, x >= 0. Returns (primal, Farkas)."""
    n, r = len(a[0]), len(b)
    rows = []
    for i, (row, rhs) in enumerate(zip(a, b, strict=True)):
        sign = 1 if rhs >= 0 else -1
        rows.append([sign*F(v) for v in row] +
                    [F(sign*int(j == i)) for j in range(r)] +
                    [F(int(j == i)) for j in range(r)] + [abs(F(rhs))])
    basis = list(range(n+r, n+2*r))
    while True:
        paid = [rows[i] for i, k in enumerate(basis) if k >= n+r]
        rc = [int(j >= n+r)-sum((row[j] for row in paid), F(0))
              for j in range(n+2*r)]
        col = next((j for j, cost in enumerate(rc) if cost < 0), None)
        if col is None:
            break
        _, _, p = min((row[-1]/row[col], basis[i], i)
                      for i, row in enumerate(rows) if row[col] > 0)
        rows[p] = [v/rows[p][col] for v in rows[p]]
        basis[p] = col
        for i, row in enumerate(rows):
            if i != p and row[col]:
                rows[i] = [x-row[col]*y for x, y in zip(row, rows[p])]
    value = sum(row[-1] for row in paid)
    if value:
        y = tuple(rc[n:n+r])
        assert min(y) >= 0 and dot(y, b) == -value < 0
        assert min(mv(zip(*a), y)) >= 0
        return None, y
    x = [F(0)]*n
    for j, row in zip(basis, rows):
        if j < n:
            x[j] = row[-1]
    assert min(x) >= 0 and all(z <= t for z, t in zip(mv(a, x), b))
    return x, None


def check_joint(m, om, laws, Q):
    n = len(m)
    for row in Q:
        assert len(row) == n and min(row) >= 0 and sum(row) == 1
    for w in laws:
        score = mv(m, w)
        assert min(w) >= 0 and sum(w) == 1 and min(score) >= 1
        u = mv(zip(*Q), w)
        load = mv(zip(*m), u)
        assert all(a+1 <= b for a, b in zip(load, mv(om, w)))
        assert all(not u[i] or score[i] == 1 for i in range(n))
        assert all(om[i][j] == 2 for i in range(n) if w[i]
                   for j in range(n) if w[j])


def joint(m, om, laws):
    """One flattened stochastic Q for all laws, without support restrictions."""
    n = len(m)
    a, b = [], []
    for i in range(n):
        row = [int(j//n == i) for j in range(n*n)]
        a.extend([row, [-x for x in row]])
        b.extend([1, -1])
    for w in laws:
        for j, v in enumerate(mv(om, w)):
            a.append([w[i]*m[t][j] for i in range(n) for t in range(n)])
            b.append(v-1)
    x, y = phase_one(a, b)
    if y is not None:
        return None, y
    Q = [x[i:i+n] for i in range(0, n*n, n)]
    check_joint(m, om, laws, Q)
    return Q, None


def certify_face(g, q, core):
    m = mat(g, q)
    n = len(m)
    w = uniform(n, core)
    score, load = mv(m, w), mv(zip(*m), w)
    for i in range(n):
        if i in core:
            assert score[i] == load[i] == 1
        else:
            assert score[i] > 1 > load[i]
    # Strict loads confine every law to the invertible principal block.
    check_joint(m, mask2(g, q, True), [w], [w]*n)
    return w


def audit_lp():
    counts = [0, 0]
    for pattern in product(range(3), repeat=6):
        g = [set() for _ in range(4)]
        for (i, j), way in zip(combinations(range(4), 2), pattern):
            if way == 1:
                g[i].add(j)
            if way == 2:
                g[j].add(i)
        if not free(g, 3):
            continue
        m, om = mat(g, 3), mask2(g, 3)
        laws = extremes(m)
        assert len(laws) <= 1
        counts[len(laws)] += 1
        if laws:
            assert joint(m, om, laws)[0] is not None
    bad = circle(3, 1)  # deliberately violates the girth hypothesis
    m = mat(bad, 3)
    laws = extremes(m)
    assert not free(bad, 3) and len(laws) > 1
    assert joint(m, mask2(bad, 3), laws)[1] is not None
    print("q=3, order 4, empty / singleton", counts, "nonfree dual laws", len(laws))


def attach(q, k, patterns, extra=()):
    m = q*k+1
    g = circle(m, k) + [set(a) for a, _ in patterns]
    for i, (_, e) in enumerate(patterns):
        for j in e:
            g[j].add(m+i)
    for i, j in extra:
        g[m+i].add(m+j)
    return g


def pure(g, q, Q):
    mt = list(zip(*mat(g, q)))
    hits = [mv(mt, row) for row in Q]
    om = mask2(g, q)
    assert all(min(row) >= 0 and sum(row) == 1 for row in Q)
    for i in range(len(g)):
        for j in range(len(g)):
            assert hits[i][j]+hits[j][i] <= om[i][j], (q, i, j)


def audit_completion():
    g = attach(4, 2, [({0, 1, 2}, {8})])
    assert free(g, 4) and strong(g)
    w = certify_face(g, 4, range(9))
    m, om = mat(g, 4), mask2(g, 4)
    assert joint(m, om, [w])[0] is not None
    assert om[5][9] == 0 and dot(w, [row[9] for row in m]) == F(4, 9)
    assert all(dot(w, [row[i] for row in m]) == 1 for i in range(9))
    Q = []
    for i in list(range(9))+[0]:
        Q.append([F(2*(j == i)+3*(j == (i+2) % 9)+(j == (i-2) % 9), 6)
                  if j < 9 else F(0) for j in range(10)])
    pure(g, 4, Q)
    # Artificial negative control: a deliberately incorrect exterior budget.
    # The true graph mask tested above is unchanged.
    fake = [row[:] for row in om]
    for j in range(9):
        fake[j][9] = fake[9][j] = 2*int(j < 6)
    assert joint(m, fake, [w])[1] is not None
    v = solve([row[:9] for row in m[:9]], [row[9] for row in m[:9]])
    z = [90*w[i]-v[i] for i in range(9)]+[F(1)]
    rhs = tuple(x-1 for x in mv(fake, w))
    assert min(z) >= 0 and min(mv(m, z)) == 90
    assert 90-dot(rhs, z) == F(1, 9)
    print("constant core rows fail PSD completion, alternate pure rows pass")


def audit_hybrids():
    count = 0
    for q in range(3, 10):
        for k in range(1, 5):
            m = q*k+1
            for mode in range(3):
                size = q+3
                pats = []
                for i in range(size):
                    e = {m-1} if mode != 2 or i % 2 else set()
                    if k >= 3 and i % 3:
                        e.add(m-2)
                    width = max(k+1, 2*k-1)
                    a = {(i+j) % width for j in range(k+1)}
                    if i % 2:
                        a |= set(range(k+1))
                    pats.append((a, e))
                if mode == 0:
                    extra = list(combinations(range(size), 2))
                elif mode == 1:
                    extra = [(i, (i+1) % (q+1)) for i in range(q+1)]
                    extra += [(q+1, 0), (q+2, 0)]
                else:
                    extra = [(i, size-1) for i in range(size-1)]
                g = attach(q, k, pats, extra)
                assert free(g, q)
                certify_face(g, q, range(m))
                count += 1
            g = circle(m, k) + [{m+j for j in row} for row in circle(q+1, 1)]
            g.append({0, m})
            assert free(g, q)
            u = tuple(F(1, 2*m) if i < m else F(1, 2*(q+1))
                      if i < m+q+1 else F(0) for i in range(len(g)))
            assert max(mv(zip(*mat(g, q)), u)) == F(1, 2)
    print("sharp hybrids", count, "empty two-terminal-core controls", count//3)


def audit_weighted():
    for q in range(3, 10):
        h = q+1
        g, blocks, w = [], [], []
        for i in range(h):
            k = i % 3
            start = len(g)
            size = q*k+1
            blocks.append(set(range(start, start+size)))
            g.extend({start+j for j in row} for row in circle(size, k))
            w.extend([F(1, h*size)]*size)
        x = len(g)
        g.append(blocks[0] | blocks[1])
        w.append(F(0))
        for i, block in enumerate(blocks):
            for j in block:
                g[j] |= blocks[(i+1) % h]
                if i == h-1:
                    g[j].add(x)
        assert strong(g) and free(g, q)
        m = mat(g, q)
        score, load = mv(m, w), mv(zip(*m), w)
        assert score[:-1] == load[:-1] == (1,)*x
        assert score[x] == F(2*q, h) and load[x] == F(q, h)
        check_joint(m, mask2(g, q), [w], [w]*len(g))
        pure(g, q, [w]*len(g))
    print("nonuniform sharp cores", 7)


def d83(group, second):
    r = 7*group+1
    g = [set() for _ in range(r)]
    def new():
        g.append(set())
        return len(g)-1
    c = [[new() for _ in range(7)] for i in range(r)]
    z = [new() for i in range(r)]
    e = [new() for i in range(r)]
    cycle = [new() for i in range(4)]
    for i in range(4):
        g[cycle[i]].add(cycle[(i+1) % 4])
    g[cycle[2]].add(c[0][0])
    for i in range(r):
        g[e[i]].add(cycle[0])
        other = set(range(r))-{i}
        g[i].update(c[i])
        g[z[i]].update(other)
        if second:
            g[i].add(z[i])
        else:
            g[z[i]].update([c[i][1], c[i][2], c[(i+1) % r][0]])
        for p in range(7):
            block = {(i+p*group+j+1) % r for j in range(group)}
            row = g[c[i][p]]
            row.update((other-block) | {e[j] for j in block})
            if second or p == 0:
                row.add(z[i])
            if not second:
                row.update([c[i][(p+1) % 7], c[i][(p+2) % 7]])
            for j in sorted(block):
                t = new()
                g[i].add(t)
                g[t].update((other-{j}) | {c[i][p]})
    return g, r


def audit_d83():
    for group, second in [(4, False), (7, True)]:
        g, r = d83(group, second)
        assert len(g) == r*(r+9)+4 and strong(g)
        h = reverse(g)
        for i, row in enumerate(g):
            assert i not in row and not row & h[i]
            assert all(not g[j] & h[i] for j in row)
        roots = set(range(r))
        loads = [int(i < r)+3*len(row & roots) for i, row in enumerate(h)]
        assert max(loads) == 3 < r
        print("D83", len(g), "strict dual maximum", F(3, r))


def audit_modules():
    for q in range(3, 9):
        for t in range(1, 5):
            h, r = q+1, q*t+1
            blocks = [set(range(h*i, h*i+h)) for i in range(r)]
            target = [set().union(*(blocks[j] for j in row)) for row in circle(r, t)]
            g = [target[i] | {i*h+(j+1) % h} for i in range(r) for j in range(h)]
            d = t*h+1
            assert len(g) == q*d+1 and free(g, q) and strong(g)
            assert not strong(g, target[0]) and strong(g, sorted(target[0])[1:])
            for a in (g, reverse(g)):
                assert all(len(row) == d for row in a)
                assert len(set(map(frozenset, a))) == len(g)
            for i in range(r):
                j = (i+t) % r
                assert step(g, target[i])-target[i] == target[j]
                assert target[(i+q*t) % r] == (target[i]-blocks[j]) | blocks[i]
                assert len(ball(g, target[i], q-1)) == len(g)-h
    print("module classification controls", 24)


def audit_cuts():
    # Actual long corridors with room above tight order. No hypothetical CH input.
    for q in range(3, 7):
        h = q+1
        k, t, r = 3, 4*q+1, 11
        d = t+4
        g = [{i*t+(j+s) % t for s in range(1, 5)} |
             set(range(((i+1) % h)*t, ((i+1) % h+1)*t))
             for i in range(h) for j in range(t)]
        core = set(range(len(g)))
        def add(b):
            start = len(g)
            g.extend(set() for _ in range(b))
            return set(range(start, start+b))
        chain = [add(k) for _ in range(r-1)]
        ends = [add(k), add(k)]
        leaves = [add(q+2), add(q+2)]
        for i in range(k):
            g[i] -= set(range(t, t+k))
            g[i] |= chain[0]
        for part, nxt in zip(chain+ends, chain[1:]+[set.union(*ends)]+leaves):
            for v in part:
                g[v] = nxt | set(range(t, t+d-len(nxt)))
        for i, part in enumerate(leaves):
            for v in part:
                g[v] = set(range(i*d, (i+1)*d))
        assert len(core) == q*d+1 and free(g, q) and strong(g)
        assert all(len(row) == d for row in g)
        assert not strong(g, chain[1]) and strong(g, sorted(chain[1])[1:])
        rev = reverse(g)
        for a, b in (leaves, leaves[::-1]):
            assert not ball(g, a, r) & b
            assert not step(g, a) & step(g, b) and not step(rev, a) & step(rev, b)
            assert len({frozenset(rev[v]) for v in a}) == 1
            assert len({frozenset(g[v]) for v in a}) == 1
    # Arithmetic only: illustrative parameters for the conditional construction.
    for q in range(3, 12):
        d, m = 10, 10*q
        for j in (10**6, 10**9, 10**12):
            t = q*j+1
            n, D = t*(q*d+1), t*d+j
            r = isqrt(n)
            b = (n+4*(q*d+1)-1)//(4*(q*d+1))
            k, rem = divmod(n-m*t-2*b, r-1+2*q)
            assert n == q*D+1 and r > q and 0 < k <= k+rem <= t//4
            assert 2*q*k < D and (b+q-1)//q+k <= D and m*t >= 2*D
            assert 0 <= n-m*t-2*b-r*k == rem+(2*q-1)*k
    print("off-boundary corridor controls 4, square-root arithmetic 27")


def row_patterns(q, k):
    """Normalized exterior rows, with masses in sixths."""
    m = q*k+1
    masses = (1, 3, 2) if q == 3 else (1, 2, 3)
    for bits in range(1, 1 << k, 2):
        e = {i for i in range(k) if bits >> i & 1}
        r = max(e)
        for s in range(k+1, 2*k-r+1):
            for data in combinations(range(r+1, 2*k+1), s):
                a = set(data)
                p = 0 if r == k-1 else m-1
                row = dict(zip((p, min(a), max(a)), masses))
                yield a, e, row
                if bits == 1 and q == 3:
                    yield a, set(), {0: 1, min(a): 3, max(a): 2}
    if q == 4:
        yield set(range(k+1)), set(), {m-k: 1, 0: 2, k: 3}
        # Only the two chosen separated points are needed in the mask.
        for i in range(k+1, m-k):
            yield {0, i}, set(), {0: 3, i: 3}


def audit_rows():
    count = 0
    for q in (3, 4):
        for k in range(1, 4):
            m = q*k+1
            patterns = list(row_patterns(q, k))
            for a, e, row in patterns:
                g = attach(q, k, [(a, e)])
                assert free(g, q) and sum(row.values()) == 6
                Q = []
                for i in range(m):
                    z = {(i-k) % m: 1, i: 3 if q == 3 else 2,
                         (i+k) % m: 2 if q == 3 else 3}
                    Q.append([F(z.get(j, 0), 6) for j in range(m+1)])
                Q.append([F(row.get(j, 0), 6) for j in range(m+1)])
                pure(g, q, Q)
            for a, e, row in patterns:
                for b, f, col in patterns:
                    for offset in range(m):
                        v = {(i+offset) % m for i in b}
                        w = {(i+offset) % m for i in f}
                        cost = q*(sum(row.get(j, 0) for j in w) +
                                  sum(col.get((j-offset) % m, 0) for j in e))
                        full = bool(a & v or e & w)
                        budget = 2 if full else (
                            int(bool(a & w))+int(bool(v & e)))
                        if q == 4 and budget:
                            budget = 2
                        assert cost <= 6*budget, (q, k, a, e, row, b, f, col, offset)
                        count += 1
    print("ordered exterior pattern checks", count)


if __name__ == "__main__":
    audit_modules()
    audit_cuts()
    audit_lp()
    audit_completion()
    audit_hybrids()
    audit_weighted()
    audit_d83()
    audit_rows()
    print("All exact checks passed.")

