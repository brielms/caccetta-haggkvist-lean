"""Exact checks for Pillar 89. Run with -B -W error. No project dependencies."""
import sys
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import comb, gcd


def interval(n, d):
    return [{(i+j) % n for j in range(1, d+1)} for i in range(n)]


def cycle(n):
    return interval(n, 1)


def transpose(G):
    R = [set() for _ in G]
    for i, row in enumerate(G):
        for j in row:
            R[j].add(i)
    return R


def substitute(base, children):
    assert len(base) == len(children) and all(children)
    slots, n = [], 0
    for child in children:
        slots.append(range(n, n+len(child)))
        n += len(child)
    G = []
    for i, child in enumerate(children):
        targets = {k for j in base[i] for k in slots[j]}
        G.extend(targets | {slots[i][x] for x in row} for row in child)
    return G


def strong_free(G, q):
    n = len(G)
    def connected(D):
        seen, pending = {0}, [0]
        while pending:
            i = pending.pop()
            if len(seen) == n:
                return True
            fresh = D[i] - seen
            seen.update(fresh)
            pending.extend(fresh)
        return len(seen) == n

    if not (connected(G) and connected(transpose(G))):
        return False
    bits = [1 << i for i in range(n)]
    for _ in range(q):
        following = []
        for i, row in enumerate(G):
            hits = 0
            for j in row:
                hits |= bits[j]
            if hits & (1 << i):
                return False
            following.append(hits)
        bits = following
    return True


def score(G, q, w):
    return [w[i]+q*sum(w[j] for j in row) for i, row in enumerate(G)]


def saddle(G, q, w, p, v):
    assert len(G) == len(w) == len(p)
    assert sum(w) == sum(p) == 1 and min(w) >= 0 and min(p) >= 0
    assert min(score(G, q, w)) == max(score(transpose(G), q, p)) == v


def total_walks(G, steps):
    w, counts = [1]*len(G), [len(G)]
    for _ in range(steps):
        w = [sum(w[j] for j in row) for row in G]
        counts.append(sum(w))
    return counts


def walk_sections(G, k, closed=False):
    n = len(G)
    def visit(s, v, left, a):
        if not left:
            if not closed or v == s:
                b = a.copy()
                if not closed:
                    b[v] += 1
                yield tuple(b)
            return
        a[v] += 1
        for j in G[v]:
            yield from visit(s, j, left-1, a)
        a[v] -= 1
    return {u for s in range(n) for u in visit(s, s, k, [0]*n)}


def det2(a, b):
    return a[0]*b[1]-a[1]*b[0]


def difference(a, b):
    return a[0]-b[0], a[1]-b[1]


def hull(points):
    points = sorted(set(points))
    if len(points) < 2:
        return points
    sides = []
    for traversal in (points, reversed(points)):
        stack = []
        for a in traversal:
            while len(stack) >= 2 and det2(difference(stack[-1], stack[-2]),
                                            difference(a, stack[-1])) <= 0:
                stack.pop()
            stack.append(a)
        sides.extend(stack[:-1])
    return sides


def twice_area(vertices):
    return abs(sum(det2(x, y) for x, y in zip(vertices, vertices[1:]+vertices[:1])))


def plane_multiplicity(points):
    # Lower boundary of the Newton polygon, with axes from its intercepts.
    s = min(y for x, y in points if not x)
    r = min(x for x, y in points if not y)
    if not r or not s:
        return 0
    # Subtract the upper hull inside the intercept rectangle from the rectangle.
    upper = [(r, s), (r, 0), (0, s)]
    upper.extend((x, y) for x, y in points if x <= r and y <= s)
    return 2*r*s-twice_area(hull(upper))


def zonotope_area(vectors):
    # Aggregate identical generators before summing determinants.
    mult = Counter(vectors)
    return sum(mult[u]*mult[v]*abs(det2(u, v)) for u, v in combinations(mult, 2))


def cert(G, q, X, U, kind):
    W = X-U
    assert U and W and U < X
    R = transpose(G)
    J = R if kind == 'IN' else G
    marks = [max(0, len(G)-2-len(row)) for row in J]
    if {marks[i] for i in U} & {marks[i] for i in W}:
        return False
    z = [(F(int(j in U)+q*len(R[j] & U), len(U)),
          F(int(j in W)+q*len(R[j] & W), len(W))) for j in range(len(G))]
    points = [z[i] for i in X]
    if kind == 'IN':
        A, B = map(max, zip(*points))
        if A <= 1 or B <= 1:
            return False
        scale = len(U)*len(W)
        deficits = [((A-a)*scale, (B-b)*scale) for a, b in points]
        assert all(x.denominator == y.denominator == 1 for x, y in deficits)
        integer = [(int(x), int(y)) for x, y in deficits]
        r = min(x for x, y in integer if y == 0)
        s = min(y for x, y in integer if x == 0)
        if min(r, s) <= 0:
            return False
        e = plane_multiplicity(integer)
        if e < scale*(s*(A-1)+r*(B-1)):
            return False
        normal = (s, r)
    else:
        assert kind == 'OUT'
        mean = tuple(sum(c)/len(points) for c in zip(*points))
        vectors = [difference(x, mean) for x in points]
        high = [v for v in vectors if v[0] > 0]
        if not high:
            return False
        dx, dy = (sum(c) for c in zip(*high))
        normal = (-dy, dx)
        if min(normal) <= 0:
            return False
        area = zonotope_area(vectors)
        if area > 2*(normal[0]*(1-mean[0])+normal[1]*(1-mean[1])):
            return False
    values = [normal[0]*x+normal[1]*y for x, y in z]
    assert all(values[i] <= sum(normal) for i in X)
    return all(value < sum(normal) for i, value in enumerate(values) if i not in X)

# Section 3. The binary supports of the nonzero leading coefficients are bitsets.
def _dyn_supports(G, steps):
    n = len(G)
    full = (1 << n) - 1
    rows = [sum(1 << j for j in (set(out) | {i})) for i, out in enumerate(G)]
    starts = [1 << r for r in range(n)]
    C = [starts]
    for _ in range(steps):
        C.append([sum(1 << i for i, row in enumerate(rows) if not row & z)
                  for z in starts])
        starts = [z or full for z in C[-1]]
    return C


def degrees(G, q, steps):
    """d_0,...,d_steps. Nonzero score coefficients are positive for every q."""
    n = len(G)
    assert q >= 2 and n >= 1 and steps >= 0
    if n == 1:
        return [1] * (steps + 1)
    C = _dyn_supports(G, steps)
    d, births = [1], []
    for t in range(steps):
        b, cancelled = [d[t]] * n, 0
        for s, previous in enumerate(births):
            for mask, wt in zip(C[t - s], previous):
                if not wt or not mask:
                    continue
                cancelled += (mask.bit_count() - 1) * wt
                while mask:
                    bit = mask & -mask
                    b[bit.bit_length() - 1] -= wt
                    mask ^= bit
        assert min(b) >= 0
        births.append(b)
        d.append((n - 1) * d[t] - cancelled)
        assert d[-1] >= 1 and d[-1] == sum(b) - d[t] + sum(
            wt for s, previous in enumerate(births[:-1])
            for mask, wt in zip(C[t - s], previous) if mask)
    return d


def _dyn_walk_degrees(G, steps):
    # Count walks with allowed stays and arbitrary endpoints.
    walks = list(total_walks(G, steps))
    d = [1]
    # (I+A)^t is obtained by the binomial transform.
    for _ in range(steps):
        d.append(walks[0] - d[-1])
        walks = [u + v for u, v in zip(walks, walks[1:])]
    return d


def _dyn_cycle_transfer(children, steps):
    # Scalar recurrence (3.9)-(3.10), using child walk totals only.
    m = len(children)
    single = [len(H) == 1 for H in children]
    W = []
    for H in children:
        row, terms = list(total_walks(H, steps)), []
        while row:
            terms.append(row[0])
            row = [u + v for u, v in zip(row, row[1:])]
        W.append(terms)
    d, c, s = [1], [], []
    for t in range(steps):
        previous = s[-1] if t else [0] * m
        row = [d[t] - sum(previous) + previous[(j + 1) % m] for j in range(m)]
        for a in range(2, t + 1):
            for k in range(m):
                if single[k]:
                    r = (k - a // 2) % m
                    for j in range(m):
                        hits = j not in (r, (r - 1) % m) if a % 2 else j == r
                        if hits:
                            row[j] -= s[t - a][k]
        c.append(row)
        s.append([sum(c[t - a][j] * W[j][a] for a in range(t + 1))
                  for j in range(m)])
        mass = sum(s[-1]) + sum(previous)
        mass += sum(s[b][j] for b in range(t - 1) for j in range(m) if single[j])
        d.append(mass - d[t])
    return d


def _dyn_order_two(G, q):
    # On the score chart L_r=T, L_i=1 (i != r), f_1 has entries 1 and T.
    # Evaluate the two coefficient vectors of Mf_1, then the omitted products.
    n = len(G)
    C = _dyn_supports(G, 2)
    for r in range(n):
        const = [int(i == r) for i in range(n)]
        linear = [1 - a for a in const]
        a, b = score(G, q, const), score(G, q, linear)
        assert all(x > 0 or y > 0 for x, y in zip(a, b))
        raw = [sum(x == 0 for x in a) - int(x == 0) for x in a]
        orders = [v - min(raw) for v in raw]
        assert orders == [int(bool(C[1][r]) and not (C[1][r] >> i & 1))
                          for i in range(n)]
        decoded = orders if orders[r] else [1] * n
        assert decoded == [int(i == r or r in G[i]) for i in range(n)]
    return C


# Independent line specialization. Coefficients are stored low order first.
_DYN_PRIME = 65537


def _dyn_trim(f):
    while f and f[-1] == 0:
        f.pop()
    return f


def _dyn_mul(f, g):
    h = [0] * (len(f) + len(g) - 1)
    for i, a in enumerate(f):
        for j, b in enumerate(g):
            h[i + j] += a * b
    return _dyn_trim([a % _DYN_PRIME for a in h])


def _dyn_divmod(f, g):
    assert g
    p, r = _DYN_PRIME, list(f)
    inv = pow(g[-1], -1, p)
    quotient = [0] * max(0, len(f) - len(g) + 1)
    while len(r) >= len(g):
        i = len(r) - len(g)
        quotient[i] = scale = r[-1] * inv % p
        for j, a in enumerate(g):
            r[i + j] = (r[i + j] - a * scale) % p
        _dyn_trim(r)
    return quotient, r


def _dyn_exact(f, g):
    h, r = _dyn_divmod(f, g)
    assert not r
    return h


def _dyn_line(G, q, steps):
    # Generic numerical line over a finite field. A specialization that
    # attains the predicted degree gives an independent lower bound.
    p, seed = _DYN_PRIME, 1771
    f = []
    for _ in G:
        row = []
        for _ in range(2):
            seed = (1664525 * seed + 1013904223) % (1 << 32)
            row.append(1 + seed % (p - 1))
        f.append(row)
    d = [1]
    for _ in range(steps):
        g = []
        for i, out in enumerate(G):
            row = [0] * (1 + d[-1])
            for j in (set(out) | {i}):
                for k, a in enumerate(f[j]):
                    row[k] += (1 if i == j else q) * a
            g.append(_dyn_trim([a % p for a in row]))
            assert g[-1]
        common = [1]
        for h in g:
            a, b = common, h
            while b:
                a, b = b, _dyn_divmod(a, b)[1]
            common = _dyn_mul(_dyn_exact(common, a), h)
        f = [_dyn_exact(common, h) for h in g]
        d.append(max(map(len, f)) - 1)
    return d


def check_dynamics():
    assert all(_DYN_PRIME % i for i in range(2, 257))
    for q in range(2, 9):
        g = q + 1
        cases = [(interval(q * d + 1, d), d, True) for d in range(1, 5)]
        H = cycle(g)
        for h in range(2, 4):
            if g ** h > 90:
                break
            H = substitute(cycle(g), [H] * g)
            cases.append((H, (len(H) - 1) // q, False))
        for G, d, window in cases:
            n = len(G)
            assert strong_free(G, q)
            C = _dyn_order_two(G, q)
            assert C[2] == [1 << ((r - d) % n) if window else 0 for r in range(n)]
            expected = [n * (d + 1) ** t + (d + 2 - n) * (-1) ** t for t in range(11)]
            seq = degrees(G, q, 10)
            assert [a * (d + 2) for a in seq] == expected
            assert seq == _dyn_walk_degrees(G, 10)
            if not window and n <= 25:
                assert _dyn_line(G, q, 2) == seq[:3]
        # Numerical control outside the free class (steps +/-1).
        n = 2*q+1
        digons = [{(i+1) % n, (i-1) % n} for i in range(n)]
        assert not strong_free(digons, q)
        assert _dyn_supports(digons, 2)[2] == [1 << i for i in range(n)]
        assert degrees(digons, q, 10) == degrees(interval(n, 2), q, 10)
        # A nonregular graph with singleton-or-empty second transitions.
        layers = [{3 * ((i // 3 + 1) % g) + c for c in (i % 3, (i + 1) % 3)}
                  for i in range(3 * g)]
        layers[1] = {3, 5}
        for T in (layers, transpose(layers)):
            assert strong_free(T, q)
            C = _dyn_order_two(T, q)
            assert all(mask.bit_count() <= 1 for mask in C[2])
            assert _dyn_walk_degrees(T, 10) == degrees(T, q, 10)
        # The scalar transfer includes reducible acyclic children.
        children = [[{1}, set(), set()], [set()], [{1}, {2}, set()]]
        children += [[set()] for _ in range(max(4, g) - len(children))]
        G = substitute(cycle(len(children)), children)
        assert strong_free(G, q)
        C = _dyn_order_two(G, q)
        assert max(mask.bit_count() for mask in C[2]) >= 2
        seq = degrees(G, q, 12)
        assert seq == _dyn_cycle_transfer(children, 12)
        # Independent edge count readout at the second iterate.
        assert seq[2] == 1+sum(map(len, G))
        for mask in range(4):
            changed = [transpose(H) if j in (0, 2) and (mask >> (j // 2)) & 1 else H
                       for j, H in enumerate(children)]
            assert seq == degrees(substitute(cycle(len(changed)), changed), q, 12)
        if q <= 5:
            for T in (cycle(g), interval(2 * q + 1, 2), G):
                assert _dyn_line(T, q, 3) == degrees(T, q, 3)
    # The all-zero column exception in (3.4) and an acyclic test with deaths.
    dag = [{1, 2}, {2}, set(), {0, 2}]
    _dyn_order_two(dag, 2)
    assert _dyn_line(dag, 2, 5) == degrees(dag, 2, 5)
def separation_graph(q, d, a, family):
    """Return the graph, its slots, personal count, z_star, and collided pair."""
    m = q*d+1
    steps = [a]+[a+1]*(m-1)
    sizes = [q*t+1 for t in steps]
    children = [interval(s, t) for s, t in zip(sizes, steps)]
    G = substitute(interval(m, d), children)
    H, b, pos = [], [], 0
    for size in sizes:
        b.append(pos)
        H.append(set(range(pos, pos+size)))
        pos += size
    assert len(G) == pos

    def slots(i, j):
        return set().union(*(H[h % m] for h in range(i, j+1)))

    def extra(tails, heads):
        z = len(G)
        G.append(set(heads))
        for i in tails:
            G[i].add(z)

    if family == 'IN':
        for i in range(m):
            extra([b[i]], slots(i+1, i+d+1))
        star = len(G)
        u = b[1]+1
        tails = slots(1, d)-{u}
        heads = slots(d+1, 2*d+1)
        extra(tails, heads)
        for t in range(q+1):
            extra(tails-{b[1]+2+t}, heads)
        pair = (b[0], u)
    else:
        assert family == 'OUT'
        for i in range(m):
            heads = slots(i+1, i+d+2)
            for t in range(q+2):
                extra([b[i]], heads-{b[(i+1) % m]+t})
        star = len(G)
        v = b[0]+q+2
        tails = slots(-d, -1)
        heads = slots(0, d)
        extra(tails, heads)
        for t in range(q+1):
            extra(tails, heads-{v, b[1]+t})
        pair = (v, b[d+2]+q+2)
    return G, H, star-pos, star, pair


def separation_prime(rows, cols):
    """Exact directed module test with the vertex 0 as an anchor."""
    n = len(rows)
    all_bits = (1 << n)-1
    rest = all_bits ^ 1

    # On the nonanchors join b to each c distinguishing b from the anchor.
    # A module containing the anchor, with anchor removed, is exactly a
    # successor-closed set. Strong connectivity excludes proper nonempty ones.
    for reverse in (False, True):
        pending = seen = 2
        while pending and seen != rest:
            bit = pending & -pending
            pending ^= bit
            i = bit.bit_length()-1
            if reverse:
                first = cols[i] ^ (all_bits if rows[0] & bit else 0)
                second = rows[i] ^ (all_bits if cols[0] & bit else 0)
                edges = first | second
            else:
                edges = (rows[i] ^ rows[0]) | (cols[i] ^ cols[0])
            fresh = edges & rest & ~seen
            seen |= fresh
            pending |= fresh
        if seen != rest:
            return False

    # For modules missing the anchor, refine the other cell repeatedly.
    # No module inside a cell can be split by its external signatures.
    # At termination every surviving cell is itself a module.
    cells = [rest]
    while cells:
        cell = cells.pop()
        if not cell & (cell-1):
            continue
        outside = all_bits ^ cell
        remaining, groups = cell, {}
        while remaining:
            bit = remaining & -remaining
            remaining ^= bit
            i = bit.bit_length()-1
            signature = rows[i] & outside, cols[i] & outside
            groups[signature] = groups.get(signature, 0) | bit
        if len(groups) == 1:
            return False
        cells.extend(groups.values())
    return True


def check_separation(q, d, a, family):

    G, H, personal, star, pair = separation_graph(q, d, a, family)
    m, g = q*d+1, q+1
    n = len(G)
    X = set().union(*H)
    U = H[0]
    size = len(X)
    E = set(range(size, n))
    assert X == set(range(size)) and len(H) == m
    assert personal == (m if family == 'IN' else m*(q+2))
    assert len(E) == personal+q+2 and star == size+personal
    assert strong_free(G, q)
    R = transpose(G)
    rows = [sum(1 << j for j in row) for row in G]
    cols = [sum(1 << j for j in col) for col in R]
    assert separation_prime(rows, cols)
    assert all(G[z] <= X and R[z] <= X for z in E)
    assert min(map(len, G)) > 2 and min(map(len, R)) == 1
    assert len(set(map(len, G))) > 1 and len(set(map(len, R))) > 1
    assert len(G[size]) != len(R[size])  # unequal normality diagonals
    lap = [min(H[i*d]) for i in range(g)]
    assert all(lap[(i+1) % g] in G[lap[i]] for i in range(g))

    # Integer scores for the exact saddle and both ordinary cover slopes.
    s0, s1 = len(U), len(H[1])
    assert (s0, s1) == (q*a+1, q*(a+1)+1) and gcd(s0, s1) == 1
    B = m*s0*s1
    p = [s1 if i in U else s0 if i in X else 0 for i in range(n)]
    assert sum(p) == B and gcd(*p) == 1 and s0 != s1
    assert len(X) > q and B > q+1
    assert B > 2*q  # independent-copy tight covers cannot occur in grades 1,2
    for i in range(n):
        out = sum(p[j] for j in G[i])
        inc = sum(p[j] for j in R[i])
        if i in X:
            assert p[i]+q*out == p[i]+q*inc == B
        else:
            assert q*out > B > q*inc
            assert out*m*(3*q+1) >= B*((d+1)*(3*q+1)-2)
        assert (q+1)*out > B and q*(out+p[i]) > B

    C = a+1+d+q*d*(a+1)
    for h, slot in enumerate(H):
        for i in slot:
            assert len(R[i] & X) == C-(1 if h == 0 else q if h <= d else 0)
            assert len(G[i] & X) == C-(1 if h == 0 else q if h >= m-d else 0)
            if family == 'IN':
                assert len(R[i])-C-d-1 in ({-1, q+1} if i in U else {-q, 0, 2, q+2})
            else:
                assert len(G[i])-C in ({-1, q+1} if i in U else {0, 2, q+2, q+4})
    x, y = pair
    assert x in U and y in X-U and p[x] != p[y]
    if family == 'IN':
        assert len(G[x]) == len(G[y]) == C
    else:
        assert len(R[x]) == len(R[y]) == C+(q+2)*(d+2)
    for kind, J in [('IN', R), ('OUT', G)]:
        disjoint = {len(J[i]) for i in U}.isdisjoint(len(J[i]) for i in X-U)
        assert disjoint == (family == kind)
        assert bool(cert(G, q, X, U, kind)) == disjoint

    # Pillar 19. A first edge with disjoint stars can only leave an extra.
    assert all(rows[i] & rows[j] for i in X for j in G[i])
    # Pillar 27. The same integral cover works globally and in both root systems.
    gap = set().union(*H[1:d+1])
    c = [1 if i in U else a if i in X and i not in gap else 0 for i in range(n)]
    root = min(H[-1])
    assert U <= G[root] and not R[root] & U
    for i in range(n):
        cost = sum(c[j] for j in G[i])
        assert cost >= a
        if i in U:
            assert cost == a and G[i] & U == {(i+h) % s0 for h in range(1, a+1)}
    assert a >= 3 and len({(i*a) % s0 for i in range(s0)}) == s0
    # Pillar 75. Internal maximum cycle, failed balance and period obstruction.
    j = min(H[1])
    assert U <= R[j] and len(R[j] & X) != len(G[j] & X)
    assert all((i+1) % s0 in G[i] for i in U)
    bound = F(g, m)*(d-F(1, s1))
    assert F(g*sum(p[i] for i in R[star]), B) >= bound
    assert F(g, m)*(1+F(q, s1)) < F(1, 6)
    assert bound > 1+F(5, 6*q) and (2*bound)**q > 2**g
    # The entire Pillar 75 arc exponent list and its incidence lists negate.
    assert all(i in R[j] for i, row in enumerate(G) for j in row)
    assert sum(map(len, R)) == sum(map(len, G))
    if family == 'OUT' or d >= q+3:
        cap = 2*(q+2) if family == 'OUT' else q+3
        assert max(len(G[i] & E) for i in X) <= cap
        assert q*cap < len(E) and len(E) > 1
    return n


def check_separations():
    samples = [(q, 12, 3) for q in range(2, 6)]+[(2, 13, 4), (3, 14, 4)]
    orders = [check_separation(q, d, a, family)
              for q, d, a in samples for family in ('IN', 'OUT')]
    print('Prime separations and earlier tests:', len(orders), 'graphs, orders',
          min(orders), 'through', max(orders))

def blind_cyclic_game(children, q):
    """Exact (8.2), with full lifted certificates for the sink blocks."""
    size = len(children)
    G = substitute(cycle(size), children)
    assert strong_free(G, q)
    a = [F(1, sum(not row for row in C)) for C in children]

    def blind_solve(direction):
        values = []
        for j in range(size):
            prod = F(1)
            numerator = F(0)
            for h in range(1, size + 1):
                numerator += prod
                prod *= -a[(j - direction * h) % size] / q
            values.append(numerator / (q * (1 - prod)))
        assert all(0 < z <= F(1, q) for z in values)
        assert all(a[j] * z + q * values[(j + direction) % size] == 1
                   for j, z in enumerate(values))
        return values

    x, y = blind_solve(1), blind_solve(-1)
    assert sum(x) == sum(y)
    v = 1 / sum(x)

    def blind_lift(z):
        return [v * z[j] * a[j] if not row else F(0)
                for j, C in enumerate(children) for row in C]

    saddle(G, q, blind_lift(x), blind_lift(y), v)
    return G, v


def blind_orders(G):
    """Compute normalized second orders by propagating the time-one orders."""
    n = len(G)
    rows = [set() for _ in G]
    for i in range(n):
        first = [int(k != i) for k in range(n)]
        linear = [min(first[k] for k in nbrs | {j}) for j, nbrs in enumerate(G)]
        assert 0 in linear and 1 in linear
        raw = [sum(linear) - z for z in linear]
        low = min(raw)
        for j, z in enumerate(raw):
            assert z - low == int(i == j or i in G[j])
            if z != low and i != j:
                rows[j].add(i)
    assert rows == G
    return rows


def blind_arc_involution(G, H):
    n = len(G)

    def blind_points(D):
        return {tuple(int(k == j) - int(k == i) for k in range(n))
                for i, row in enumerate(D) for j in row}

    def blind_flip(z):
        # Block 0 has labels 0..3, its singleton neighbors have labels n-1,4.
        s = sum(z[:4])
        return tuple(-a if i < 4 else a + s if i in (4, n - 1) else a
                     for i, a in enumerate(z))

    points = blind_points(G)
    assert {blind_flip(z) for z in points} == blind_points(H)
    assert all(blind_flip(blind_flip(z)) == z for z in points)


def blind_color(q, size):
    n = 3 * size
    D = [{3 * ((j + 1) % size) + c for c in (a, (a + 1) % 3)}
         for j in range(size) for a in range(3)]
    E = [row.copy() for row in D]
    E[1] = {3, 5}
    u = [F(1, n)] * n
    t = F(1 + 2 * q, n)
    saddle(D, q, u, u, t)
    saddle(transpose(D), q, u, u, t)
    assert score(E, q, u) == [t] * n
    assert [i for i in range(n) if D[i] != E[i]] == [1]
    assert [i for i, (a, b) in enumerate(zip(transpose(D), transpose(E))) if a != b] == [3, 4]
    walks = [n * 2**k for k in range(13)]
    seq = degrees(D, q, 12)
    for G in (D, E, transpose(D), transpose(E)):
        assert strong_free(G, q)
        blind_orders(G)
        incoming = transpose(G)
        assert all(sum((row | {i}) <= (inc | {j}) for i, row in enumerate(G)) <= 1
                   for j, inc in enumerate(incoming))
        assert total_walks(G, 12) == walks
        assert degrees(G, q, 12) == seq

    # Independent strict witnesses. Solve M z = e_hub by rational elimination.
    mat = [[F(int(i == j) + q * int(j in E[i])) for j in range(n)]
           + [F(int(i == 3))] for i in range(n)]
    for j in range(n):
        i = next(i for i in range(j, n) if mat[i][j])
        mat[i], mat[j] = mat[j], mat[i]
        pivot = mat[j][j]
        mat[j] = [z / pivot for z in mat[j]]
        for r in range(n):
            c = mat[r][j]
            if r != j and c:
                mat[r] = [s - c * z for s, z in zip(mat[r], mat[j])]
    z = [row[-1] for row in mat]
    assert score(E, q, z) == [int(i == 3) for i in range(n)]
    assert t * sum(z) == F(1 - q, n)
    delta = [zi - sum(z) / n for zi in z]
    step = F(1, 2 * n) / max(map(abs, delta))
    for sign in (-1, 1):
        w = [ui + sign * step * d for ui, d in zip(u, delta)]
        assert min(w) > 0 and sum(w) == 1
        assert min(sign * (v - t) for v in score(E, q, w)) > 0


def check_blindness():
    for q in range(2, 9):
        size = q + 2
        stars = [[set()] for _ in range(size)]
        stars[0] = [set(), {0}, {0}, set()]
        stars[2] = [set(), {0}, {0}, set()]
        D, hi = blind_cyclic_game(stars, q)
        stars[0] = transpose(stars[0])
        E, lo = blind_cyclic_game(stars, q)
        assert hi > lo
        assert [sum(len(row) == 3 for row in G) for G in (D, E, transpose(D))] == [0, 1, 2]
        blind_arc_involution(D, E)
        assert total_walks(D, 12) == total_walks(E, 12)
        assert degrees(D, q, 2 * size + 3) == degrees(E, q, 2 * size + 3)
        assert blind_orders(D) != blind_orders(E)
        for k in range(1, size + 3):
            for closed in (False, True):
                assert walk_sections(D, k, closed) == walk_sections(E, k, closed)

        blind_color(q, q + 1)
        for length in (q + 1, q + 3):
            blocks = [[set()] for _ in range(length)]
            blocks[0] = [set(), {0}, {3}, set()]
            G, high = blind_cyclic_game(blocks, q)
            blocks[0] = [set(), set(), {0, 3}, set()]
            H, low = blind_cyclic_game(blocks, q)
            assert high > low
            assert degrees(G, q, 2 * length + 3) == degrees(H, q, 2 * length + 3)
            assert total_walks(G, 12) == total_walks(H, 12)
            assert list(map(len, transpose(G))) == list(map(len, transpose(H)))
            assert [(j, i) for j, (a, b) in enumerate(zip(blind_orders(G), blind_orders(H)))
                    for i in a ^ b] == [(1, 0), (2, 0)]
            for T in (transpose(G), transpose(H)):
                n = len(T)
                assert sum(n - 2 for _ in T) == n * (n - 2)
                for i, inc in enumerate(T):
                    for missing in range(n):
                        if missing != i:
                            known = sum(j in inc for j in range(n) if j not in (i, missing))
                            assert len(inc) - known == int(missing in inc)
    print("Section 8 stars, walk sections, arc lattice, color switch and column recovery passed")

def compositions(total, n):
    if n == 1:
        yield (total,)
        return
    for first in range(total+1):
        for tail in compositions(total-first, n-1):
            yield (first,)+tail


def top_difference(values):
    while len(values) > 1:
        values = [b-a for a, b in zip(values, values[1:])]
    return values[0]


def matmul(A, B):
    cols = list(zip(*B))
    return [[sum(x*y for x, y in zip(row, col)) for col in cols] for row in A]


def matrix_det(M):
    A = [list(map(F, row)) for row in M]
    d = F(1)
    for j in range(len(A)):
        k = next((i for i in range(j, len(A)) if A[i][j]), None)
        if k is None:
            return 0
        if k != j:
            A[j], A[k] = A[k], A[j]
            d = -d
        pivot = A[j][j]
        d *= pivot
        for i in range(j+1, len(A)):
            if A[i][j]:
                v = A[i][j]/pivot
                for k in range(j, len(A)):
                    A[i][k] -= v*A[j][k]
    assert d.denominator == 1
    return int(d)


def check_classes(n):
    N = n-1
    # Compute the coefficients by truncated formal series division, then
    # invert the exceptional-class triangular system using the graph degrees.
    den = [comb(N+1, i)*N**i for i in range(N+1)]
    numerator = [comb(N, i)*(N+1)**i for i in range(N+1)]
    ratio = []
    for k in range(N+1):
        ratio.append(numerator[k]-sum(den[j]*ratio[k-j] for j in range(1, k+1)))
    s = [0]+[-c for c in ratio[1:]]
    assert s[1] == 0 and (n == 2 or s[2] == comb(n, 2))
    for k in range(1, N+1):
        assert s[k] == -sum((-1)**(k-j)*comb(k, j)*N**(k-j)*comb(N, j)
                            for j in range(k+1))
        assert N**k-sum(comb(k, j)*N**(k-j)*s[j] for j in range(1, k+1)) == comb(N, k)
    chern = [sum(s[j]*comb(n, k-j) for j in range(k+1)) for k in range(N+1)]
    for k in range(N+1):
        assert sum(den[j]*chern[k-j] for j in range(k+1)) == sum(
            comb(n, j)*(den[k-j]-numerator[k-j]) for j in range(k+1))


def check_base():
    for n in range(2, 34):
        check_classes(n)
    for n in range(2, 10):
        N = n-1
        for mask in range(1 << n):
            omitted = [i for i in range(n) if not (mask >> i) & 1]
            members = [all(j == i or (mask >> j) & 1 for j in range(n)) for i in range(n)]
            intersection = all((mask >> i) & 1 or (mask >> j) & 1
                               for i, j in combinations(range(n), 2))
            assert any(members) == bool(intersection) == (len(omitted) <= 1)
            if mask:
                orders = [sum(j != i for j in omitted) for i in range(n)]
                assert min(orders) == max(0, len(omitted)-1)
        for r in range(2, n):
            # Local Hilbert-Samuel length in each truncation by exact support.
            lengths = []
            for t in range(1, N+1):
                count = sum(comb(r, h)*comb(N-r, k)*comb(t-1, h+k)
                            for h in range(r-1) for k in range(N-r+1))
                if n <= 7:
                    assert count == sum(1 for a in compositions(t-1, N+1)
                                        if a[:r].count(0) >= 2)
                lengths.append(count)
            assert top_difference(lengths[:N-1]) == comb(r, 2)
            # Binary forms prod_{j!=i}(x-jy) as coefficient rows.
            rows = []
            for i in range(r):
                poly = [1]
                for j in range(r):
                    if i != j:
                        poly = [a-j*b for a, b in zip(poly+[0], [0]+poly)]
                rows.append(poly)
            assert matrix_det(rows)
            plane_lengths = [sum(d+1 for d in range(k*(r-1))) for k in range(1, 4)]
            assert plane_lengths[0] == comb(r, 2)
            assert top_difference(plane_lengths) == (r-1)**2
    print("Base strata, plane slices, Segre and Chern identities passed")


def powers_and_cycles(G, g):
    n = len(G)
    A = [[int(j in row) for j in range(n)] for row in G]
    B = [[int(i == j) for j in range(n)] for i in range(n)]
    for k in range(1, g+1):
        if k == g:
            arc = [[A[i][j]*B[j][i] for j in range(n)] for i in range(n)]
        B = matmul(B, A)
        if k < g:
            assert all(B[i][i] == 0 for i in range(n))
    counts = [B[i][i] for i in range(n)]
    assert list(map(sum, arc)) == counts == list(map(sum, zip(*arc)))
    assert sum(counts) % g == 0
    return counts, arc


def cycle_words(G, g):
    def extend(word):
        if len(word) == g:
            if word[0] in G[word[-1]]:
                yield word
        else:
            for j in G[word[-1]]:
                if j > word[0] and j not in word:
                    yield from extend(word+(j,))
    return {w for i in range(len(G)) for w in extend((i,))}


def check_systems():
    for q in range(2, 8):
        g = q+1
        for d in range(1, 5):
            n = q*d+1
            G = interval(n, d)
            count, T = powers_and_cycles(G, g)
            assert count == [comb(d+q-1, q)]*n
            for i in range(n):
                for j in range(1, d+1):
                    assert T[i][(i+j) % n] == comb(j+q-2, q-1)
            words = cycle_words(G, g)
            assert len(words)*g == sum(count)
            edge = Counter((i, j) for w in words for i, j in zip(w, w[1:]+w[:1]))
            assert all(edge[i, j] == T[i][j] for i, row in enumerate(G) for j in row)
            for word in words:
                boundary = Counter(word)
                boundary.subtract(word[1:]+word[:1])
                assert not any(boundary.values())
            RR = [[sum(i in w and j in w for w in words) for j in range(n)] for i in range(n)]
            assert [RR[i][i] for i in range(n)] == count
            for target in (T, RR, list(zip(*T))):
                M = [[int(i == j)+q*b for j, b in enumerate(row)]
                     for i, row in enumerate(target)]
                assert matrix_det(M) % q == 1
            assert set(map(len, G)) == set(map(len, transpose(G))) == {d}
            assert n-1-d == (q-1)*d
            assert score(G, q, [1]*n) == [n]*n
        H = substitute(cycle(g), [cycle(g)]*g)
        counts, arc = powers_and_cycles(H, g)
        assert counts == [1+g**(g-1)]*(g*g)
        assert arc[0][g] == g**(g-2)
        assert {len(row) for row in H} == {(len(H)-1)//(g-1)}
        assert score(H, q, [1]*len(H)) == [len(H)]*len(H)
    print("Walk traces, cycle incidence, adjoints, intervals and towers passed")


def check_graph_series():
    for n in range(2, 9):
        N = n-1
        for a, b in ((0, 1), (1, 0), (1, 1), (1, 2), (3, 2)):
            hilbert = []
            for l in range(N+2):
                count = sum((-1)**j*comb(N, j)*comb(l*a-j+N, N)*comb(l*b-j+N, N)
                            for j in range(min(N, l*a, l*b)+1))
                hilbert.append(count)
                if n <= 5 and l <= 2:
                    exps = {difference_vector(x, y)
                            for x in compositions(l*a, n) for y in compositions(l*b, n)}
                    assert len(exps) == count
                    assert all(sum(max(z, 0) for z in u) <= l*a and
                               sum(max(-z, 0) for z in u) <= l*b for u in exps)
            volume = sum(comb(N, j)**2*a**(N-j)*b**j for j in range(N+1))
            assert top_difference(hilbert[:-1]) == top_difference(hilbert[1:]) == volume
        vectors = [tuple(int(i == j) for i in range(n)) for j in range(n)]
        reciprocal = [tuple(1-t for t in u) for u in vectors]
        assert monomial_power(reciprocal, 3) == {
            tuple(3-x for x in c) for c in compositions(3, n)}
    print("Graph bidegrees, mixed volume by finite differences and score flags passed")


def difference_vector(a, b):
    return tuple(x-y for x, y in zip(a, b))


def monomial_power(vectors, k):
    vectors = list(vectors)
    vals = {(0,)*len(vectors[0])}
    for _ in range(k):
        vals = {tuple(x+y for x, y in zip(a, b)) for a in vals for b in vectors}
    return vals


def assembled_runs(base, children, k, closed):
    sizes = list(map(len, children))
    n = sum(sizes)

    def embed(j, u):
        return (0,)*sum(sizes[:j])+u+(0,)*sum(sizes[j+1:])

    def outer_words(s):
        words = [(i,) for i in range(len(base))]
        for _ in range(s):
            words = [w+(j,) for w in words for j in base[w[-1]]]
        for w in words:
            if closed:
                if w[-1] == w[0]:
                    yield w[:-1]
            else:
                yield w

    runs = [[walk_sections(H, h) for h in range(k+1)] for H in children]
    answer = set()
    if closed:
        answer = {embed(j, u) for j, H in enumerate(children)
                  for u in walk_sections(H, k, True)}
    for s in range(int(closed), k+1):
        for w in outer_words(s):
            for h in compositions(k-s, len(w)):
                terms = [[embed(j, u) for u in runs[j][a]] for j, a in zip(w, h)]
                for choice in product(*terms):
                    answer.add(tuple(map(sum, zip(*choice))))
    return answer


def check_substitution():
    for q in range(2, 8):
        g = q+1
        base = cycle(g)
        children = [[{1}, set()], cycle(g), [set(), set()]]+[[set()] for _ in range(g-3)]
        G = substitute(base, children)
        assert strong_free(G, q)
        n = len(G)
        for k in range(1, g+3):
            for closed in (False, True):
                assert assembled_runs(base, children, k, closed) == walk_sections(G, k, closed)
        x = [j*j+2 for j in range(n)]
        blocks, offset = [], 0
        for H in children:
            blocks.append(x[offset:offset+len(H)])
            offset += len(H)
        assert score(G, q, x) == [
            y+q*sum(sum(blocks[j]) for j in base[i])
            for i, H in enumerate(children) for y in score(H, q, blocks[i])]
        # Boolean substitution with a zero, singleton, and multiblock input.
        tests = [set(), set(range(n)), set(range(0, n, 2))]+[{i} for i in range(n)]
        for Z in tests:
            out, offset, pieces = set(), 0, []
            for H in children:
                pieces.append({j for j in range(len(H)) if offset+j in Z})
                offset += len(H)
            offset = 0
            for i, H in enumerate(children):
                if not any(pieces[j] for j in base[i]):
                    out.update(offset+j for j, row in enumerate(H)
                               if not (row | {j}) & pieces[i])
                offset += len(H)
            assert out == {j for j, row in enumerate(G) if not (row | {j}) & Z}
        inner = [[cycle(g) if j == 0 and i == 0 else [set()] for j in range(len(H))]
                 for i, H in enumerate(children)]
        left = substitute(G, [H for group in inner for H in group])
        right = substitute(base, [substitute(H, group) for H, group in zip(children, inner)])
        assert left == right and degrees(left, q, 5) == degrees(right, q, 5)
    # Closed cycles through two nontrivial slots and singleton slots form
    # the four vertices of a primitive square in visit coordinates.
    for g in range(3, 10):
        D = substitute(cycle(g), [[set(), set()], [set(), set()]]+[[set()]]*(g-2))
        U = walk_sections(D, g, True)
        chart = {(a[0], a[2]) for a in U}
        assert chart == set(product(range(2), repeat=2))
        assert twice_area(hull(chart)) == 2
        for k in range(1, 9):
            assert len(monomial_power(U, k)) == (k+1)**2
    # Sparse sublattice and a persistent boundary hole.
    sample = [(0, 0), (2, 0), (0, 2), (2, 2)]
    assert twice_area(hull(sample)) == 8
    for k in range(1, 8):
        assert len(monomial_power(sample, k)) == (k+1)**2
        U = [(0,), (2,), (3,)]
        vals = monomial_power(U, k)
        assert len(vals) == 3*k and (1,) not in vals
    print("Run gluing, nested substitution, walk volumes and lattice corrections passed")


def check_arbitrary_omissions():
    # (common edges, changed positions, sink counts and middle costs,
    #  common one-step and two-step walk totals)
    patterns = [
        ([(2, 3)], [(0, 1), (2, 1)], [(3, 0), (4, 0)], [2, 0]),
        ([(1, 3), (2, 3), (4, 2)], [(0, 1), (0, 2)], [(1, 2), (1, 1)], [4, 2]),
        ([(2, 1)], [(0, 1), (2, 3)], [(3, 0), (4, 0)], [2, 0]),
        ([(1, 3), (4, 1)], [(0, 1), (1, 2)], [(2, 1), (3, 1)], [3, 2]),
        ([(1, 3), (4, 1)], [(0, 1), (1, 0)], [(2, 1), (3, 1)], [3, 2]),
    ]
    all_pairs = {frozenset(t) for t in combinations(permutations(range(5), 2), 2)}
    assert all_pairs == {frozenset((p[i], p[j]) for i, j in arcs)
                         for _, arcs, _, _ in patterns for p in permutations(range(5))}
    for q in range(2, 9):
        t = q+1
        for fixed, arcs, costs, walks in patterns:
            pair = []
            for new, (s, b) in zip(arcs, costs):
                H = [set() for _ in range(5)]
                for i, j in fixed+[new]:
                    H[i].add(j)
                assert total_walks(H, 3) == [5]+walks+[0]
                assert max(map(len, H)) < 4 and max(map(len, transpose(H))) < 4
                sinks = {i for i, row in enumerate(H) if not row}
                middle = {}
                for i, row in enumerate(H):
                    if row and not row & sinks:
                        assert len(row) == 1
                        middle[next(iter(row))] = i
                assert (len(sinks), len(middle)) == (s, b)
                cost = s+F(b, q)
                x = [F(int(i in sinks))+F(int(i in middle), q) for i in range(5)]
                y = [F(int(i in sinks))+F(int(i in middle.values()), q) for i in range(5)]
                saddle(H, q, [a/cost for a in x], [a/cost for a in y], 1/cost)
                children = [H]+[[set()]]*(t-1)
                D = substitute(cycle(t), children)
                assert strong_free(D, q)
                seq = degrees(D, q, 2*t+3)
                assert seq == _dyn_cycle_transfer(children, 2*t+3)
                assert seq[2] == 1+sum(map(len, D))
                # Solve the forward and reverse cyclic equations by composition.
                coeff = [1/cost]+[F(1)]*(t-1)

                def solve_cycle(sign):
                    intercept, slope = F(0), F(1)
                    for h in range(t):
                        a = coeff[(sign*h) % t]
                        intercept = (1-a*intercept)/q
                        slope = -a*slope/q
                    w = [intercept/(1-slope)]+[F(0)]*(t-1)
                    for h in range(t-1):
                        j = (sign*h) % t
                        w[(j+sign) % t] = (1-coeff[j]*w[j])/q
                    return w
                left, right = solve_cycle(1), solve_cycle(-1)
                assert min(left+right) > 0 and sum(left) == sum(right)
                v = 1/sum(left)
                def lift(weights, local):
                    return [v*weights[0]*a/cost for a in local]+[v*a for a in weights[1:]]
                saddle(D, q, lift(left, x), lift(right, y), v)
                pair.append((blind_orders(D), v, seq))
            (D, a, seq), (G, b, other) = pair
            assert a != b and seq == other
            assert {(i, j) for i in range(len(D)) for j in D[i] ^ G[i]} == set(arcs)
            count = seq[2]-1
            for i, row in enumerate(D):
                for j in range(len(D)):
                    if i != j:
                        assert count-sum(len(s-{j}) if h == i else len(s)
                                         for h, s in enumerate(D)) == int(j in row)
    print("All five two-position switches and exact readout bound without marginals passed")


def check_geometric_bounds():
    # Independently count colengths of powers and enumerate segment sums.
    for r in range(2, 8):
        for s in range(2, 8):
            for x, y in product(range(1, r), range(1, s)):
                points = [(r, 0), (0, s), (x, y)]
                e = plane_multiplicity(points)
                assert e == min(r*s, s*x+r*y)
                # Colength = sum of minimum ordinate at each allowed abscissa.
                lengths = []
                for k in range(3, 8):
                    gens = monomial_power(points, k)
                    lengths.append(sum(min(j for i, j in gens if i <= a)
                                       for a in range(k*r)))
                # Compare second differences for the smaller intercepts.
                if max(r, s) <= 4:
                    assert top_difference(lengths[-3:]) == e
                assert all(2*L >= k*k*e for k, L in zip(range(3, 8), lengths))
    for n in range(3, 9):
        for s in range(1, 7):
            points = [(i, (i*i+s*i) % (s+1)) for i in range(n)]
            # Center and clear denominators.
            sx, sy = map(sum, zip(*points))
            vectors = [(n*x-sx, n*y-sy) for x, y in points]
            corners = {(0, 0)}
            for x, y in vectors:
                corners |= {(a+x, b+y) for a, b in corners}
            area = zonotope_area(vectors)
            assert twice_area(hull(corners)) == 2*area
            w = tuple(map(sum, zip(*(u for u in vectors if u[0] > 0))))
            assert all(2*abs(det2(w, u)) <= area for u in vectors)
    print("Plane colengths and independent zonotope hull areas passed")


def check_positivity():
    for q in range(2, 10):
        g = q+1
        G = cycle(g)
        for l in range(1, 5):
            for b in compositions(l, g):
                u = score(G, q, b)
                assert min(u) <= l and sum(u) == g*l
                assert (min(u) == l) == (len(set(b)) == 1)
                # Axis monomials give the first missing jet. The count
                # via bounded monomials includes all jets up to this threshold.
                if g <= 6:
                    t = min(u)
                    for h in (t, t+1):
                        count = sum(all(x <= y for x, y in zip(a, u))
                                    for a in compositions(h, g))
                        assert (count == comb(h+g-1, g-1)) == (h == t)
        # Two distinct slot sizes with positive tight attainment.
        s0, s1 = q+1, 2*q+1
        D = substitute(G, [cycle(s0)]+[interval(s1, 2)]*(g-1))
        X, U = set(range(len(D))), set(range(s0))
        w = [F(1, g*(s0 if i in U else s1)) for i in range(len(D))]
        assert strong_free(D, q)
        for J in (D, transpose(D)):
            assert {len(J[i]) for i in U} == {2*q+2}
            assert {len(J[i]) for i in X-U} == {q+3, 2*q+3}
        saddle(D, q, w, w, F(1))
        assert all(cert(D, q, X, U, kind) for kind in ('IN', 'OUT'))
        # Integral score-box threshold and optimal independent-copy cover.
        denom = g*s0*s1
        b = [int(denom*x) for x in w]
        assert sum(b) == denom and score(D, q, b) == [denom]*len(D)
        assert all(b[i]+sum(q*b[j] for j in row) == denom for i, row in enumerate(D))
        # Noncollinear strict examples of Section 6.4.
        h, k, ell = q+2, q+1, q*q-q+2
        sizes = [1, h]+[1]*(ell-3)+[k]
        D = substitute(cycle(ell), [[set() for _ in range(v)] for v in sizes])
        m, r, s = len(D)-1, (len(D)-1)*q, q*h
        assert m == q*(q+1)+2 and strong_free(D, q)
        assert cert(D, q, set(range(m+1)), {0}, 'IN')
        proj = {(int(i == 0)+q*int(0 in col),
                 int(i != 0)+q*len(col-{0})) for i, col in enumerate(transpose(D))}
        assert proj == {(1, q*k), (q, 1), (0, 1+q*h), (0, q+1)}
        e = plane_multiplicity([(m*(q-a), 1+q*h-b) for a, b in proj])
        assert s*m*(q-1)+r*(q-1) < e == s*m*(q-1)+r*(q+1) < r*s
        p = [F(s, r+s)]+[F(r, (r+s)*m)]*m
        assert sum(p) == 1 and max(score(transpose(D), q, p)) < 1
        n = 8*(q+1)+1
        D = cycle(n)
        D[0].add(2)
        m = n-1
        assert strong_free(D, q) and cert(D, q, set(range(n)), {0}, 'OUT')
        normal = (F(q+1, m), 2*q+1)
        alpha = normal[0]/sum(normal)
        p = [alpha]+[(1-alpha)/m]*m
        assert sum(p) == 1 and max(score(transpose(D), q, p)) < 1
        points = [(int(i == 0)+q*int(0 in col), F(int(i != 0)+q*len(col-{0}), m))
                  for i, col in enumerate(transpose(D))]
        mean = (F(2*q+1, n), F(q+1, n))
        assert tuple(map(sum, zip(*points))) == tuple(n*x for x in mean)
        area = zonotope_area([difference(z, mean) for z in points])
        assert 0 < area <= 4*(2*q+1)*F(q+1, m) < 2*F(n-3, n)*(2*q+1)*(1-F(q+1, m))
    print("Jet thresholds, positive tight examples and both strict volume tests passed")


def main():
    assert sys.dont_write_bytecode, "Run with -B"
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    check_base()
    check_systems()
    check_dynamics()
    print("Cremona recurrence, independent modular lines and scalar transfers passed")
    check_graph_series()
    check_substitution()
    check_geometric_bounds()
    check_positivity()
    check_separations()
    check_blindness()
    check_arbitrary_omissions()
    print("PASS: exact Pillar 89 checks complete")


if __name__ == "__main__":
    main()

