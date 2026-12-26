"""Exact finite checks for the DATG chapter. Standard library, no file I/O or RNG."""
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import comb, gcd, lcm


def eye(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def transpose(a):
    return [list(row) for row in zip(*a)]


def multiply(a, b):
    bt = transpose(b)
    return [[sum(x*y for x, y in zip(row, col)) for col in bt] for row in a]


def plus(a, b, c=1):
    return [[x+c*y for x, y in zip(u, v)] for u, v in zip(a, b)]


def matrix(a, q):
    return plus(eye(len(a)), a, q)


def sub(a, rows, cols):
    return [[a[i][j] for j in cols] for i in rows]


def congruent(a, b, mod):
    return all((x-y) % mod == 0 for u, v in zip(a, b) for x, y in zip(u, v))


def det(a):
    """Signed Bareiss elimination over Z, including singular and empty minors."""
    b = [row[:] for row in a]
    sign = prev = 1
    for k in range(len(b) - 1):
        p = next((i for i in range(k, len(b)) if b[i][k]), None)
        if p is None:
            return 0
        if p != k:
            b[p], b[k] = b[k], b[p]
            sign *= -1
        pivot = b[k][k]
        for i in range(k+1, len(b)):
            for j in range(k+1, len(b)):
                val = b[i][j] * pivot - b[i][k] * b[k][j]
                b[i][j], rem = divmod(val, prev)
                assert rem == 0
        prev = pivot
    return sign * b[-1][-1] if b else 1


def solve(a, rhs):
    n = len(a)
    b = [list(map(F, row)) + [F(r)] for row, r in zip(a, rhs)]
    for j in range(n):
        p = next(i for i in range(j, n) if b[i][j])
        b[j], b[p] = b[p], b[j]
        v = b[j][j]
        b[j] = [x/v for x in b[j]]
        for i in range(n):
            t = b[i][j]
            if i != j and t:
                b[i] = [x-t*y for x, y in zip(b[i], b[j])]
    x = [row[-1] for row in b]
    assert all(sum(u*v for u, v in zip(row, x)) == r for row, r in zip(a, rhs))
    return x


def denominator(x):
    return lcm(*(v.denominator for v in x))


def adj(a):
    sets = [[j for j in range(len(a)) if i != j] for i in range(len(a))]
    return [[(-1)**(i+j) * det(sub(a, col, row)) for j, col in enumerate(sets)]
            for i, row in enumerate(sets)]


def graph(rows):
    return [[int(j in row) for j in range(len(rows))] for row in rows]


def arcs(a):
    return [tuple(j for j, v in enumerate(row) if v) for row in a]


def cayley(n, steps):
    return graph([{(i+d) % n for d in steps} for i in range(n)])


def girth(a):
    out = arcs(a)
    n = len(a)
    ans = n + 1
    for i in range(n):
        dist = {i: 0}
        fifo = [i]
        for j in fifo:
            for k in out[j]:
                if k == i:
                    ans = min(ans, dist[j]+1)
                if k not in dist:
                    dist[k] = dist[j]+1
                    fifo.append(k)
    return ans if ans <= n else None


def powers(a, length):
    b = eye(len(a))
    yield b
    for _ in range(length):
        b = multiply(b, a)
        yield b


def sign(order):
    return (-1)**sum(x > y for i, x in enumerate(order) for y in order[i+1:])


def poly_minor(a, rows, cols):
    """Minor of I-tA, from the Leibniz formula for loopless graphs."""
    c = [0] * (len(rows) + 1)
    for perm in permutations(cols):
        edges = [(i, j) for i, j in zip(rows, perm) if i != j]
        if all(a[i][j] for i, j in edges):
            c[len(edges)] += sign(perm) * (-1)**len(edges)
    return c


def paths_minor(a, rows, cols):
    """Enumerate path systems, closing unused vertices by principal minors."""
    common = tuple(sorted(set(rows) & set(cols)))
    src = tuple(i for i in rows if i not in common)
    dst = tuple(i for i in cols if i not in common)
    pref = sign(src+common) * sign(dst+common) * (-1)**len(src)
    result = [0] * (len(rows) + 1)

    def extend(i, tail, free, ends):
        if i == len(src):
            degree = len(rows) - len(free)
            for j, val in enumerate(poly_minor(a, free, free)):
                result[degree+j] += pref * sign(ends) * val
            return
        for target in dst:
            if target not in ends and a[tail][target]:
                extend(i+1, src[i+1] if i+1 < len(src) else None, free, ends+(target,))
        for v in free:
            if a[tail][v]:
                extend(i, v, tuple(u for u in free if u != v), ends)

    extend(0, src[0] if src else None, common, ())
    return result


def check_minors(a, q):
    n = len(a)
    vs = tuple(range(n))
    g = girth(a)
    assert not g or g > q
    m = matrix(a, q)
    d = det(m)
    c = poly_minor(a, vs, vs)
    assert d == sum(v*(-q)**j for j, v in enumerate(c))
    assert c[0] == 1 and not any(c[1:q+1])
    pw = list(powers(a, max(n, q+1)))
    for j in range(1, min(2*q+1, n)+1):
        assert j*c[j] == -sum(pw[j][i][i] for i in vs)
    assert (d-1) % q**(q+1) == 0
    ad = adj(m)
    assert multiply(m, ad) == [[d*x for x in row] for row in eye(n)]
    geo = eye(n)
    for j in range(1, q+2):
        geo = plus(geo, pw[j], (-q)**j)
        mod = q**(j+1)
        assert congruent(multiply(m, geo), eye(n), mod)
        assert congruent(ad, [[d*x for x in r] for r in geo], mod)
        if j <= q:
            assert congruent(ad, geo, mod)
    b = [[u-1 for u in row] for row in m]
    assert det(b) == d - sum(map(sum, ad))
    x, y = [solve(z, [1]*n) for z in [m, transpose(m)]]
    h, k, h0 = denominator(x), denominator(y), sum(x).denominator
    assert d*h0 % (h*k) == 0 and sum(x) == sum(y)
    count = 0
    for r in range(n+1):
        sets = list(combinations(vs, r))
        comp = []
        for rows in sets:
            line = []
            for cols in sets:
                p = poly_minor(a, rows, cols)
                assert p == paths_minor(a, rows, cols)
                value = det(sub(m, rows, cols))
                assert value == sum(v*(-q)**j for j, v in enumerate(p))
                if rows == cols:
                    assert (value-1) % q**(q+1) == 0
                    if r <= q:
                        assert value == 1
                else:
                    assert value % q**len(set(rows)-set(cols)) == 0
                if r:
                    u = [j for j in vs if j not in cols]
                    v = [j for j in vs if j not in rows]
                    assert det(sub(ad, rows, cols)) == (
                        (-1)**(sum(rows)+sum(cols))*d**(r-1)*det(sub(m, u, v)))
                line.append(value)
                count += 1
            comp.append(line)
        assert det(comp) == (d**comb(n-1, r-1) if r else 1)
    return count


def determinant_checks():
    samples = [(cayley(q+1, (1,)), q) for q in range(2, 6)]
    samples += [(cayley(5, (1, 2)), 2), (graph([{1, 2}, {2, 3}, {3}, set()]), 4),
                (graph([{1}, {2}, {0, 3}, {4}, {5}, {3}]), 2),
                (graph([{1, 2}, {3}, {3}, {4}, {0}]), 3)]
    cnt = sum(check_minors(a, q) for a, q in samples)
    for q in range(2, 11):
        length = q + 3
        n = 2*(3*length//2 + 1)
        ds = []
        for step in (2, 3):
            a = cayley(n, (1, step))
            assert girth(a) > length
            m = matrix(a, q)
            d = det(m)
            assert (d-1) % q**(length+1) == 0
            for z in (m, transpose(m)):
                assert all(sum(row) == 1+2*q for row in z)
            ds.append(d)
        assert ds[0] > 0 > ds[1]
        assert (ds[0]-ds[1]) % ((1+2*q)*q**(length+1)) == 0
    print(f"Determinants: {cnt} polynomial minors, complementary minors and compounds; 9 sign pairs.")


def branches(s, k, c):
    rows = [set() for _ in range(s)]
    for z in range(s):
        for _ in range(c+1):
            i = z
            for _ in range(k-1):
                rows[i].add(len(rows))
                i = len(rows)
                rows.append(set())
            rows[i].add((z+1) % s)
    return graph(rows)


def check_height(a, q, g, c):
    m = matrix(a, q)
    x = solve(m, [1]*len(m))
    h = denominator(x)
    d = min(map(sum, a))
    exc = {i for i, row in enumerate(a) if sum(row) > d}
    b = [int(h*t) for t in x]
    assert min(x) > 0 and sum(x) > 1 and gcd(h, q) == 1
    k = (g-1)//len(exc) + 1
    assert h >= 1+q*d+q**k
    assert c*h == abs(1-(c+1)*(-q)**k)
    out = arcs(a)
    dist = {i: 0 for i in exc}
    fifo = sorted(exc)
    for j in fifo:
        for i, row in enumerate(a):
            if row[j] and i not in dist:
                fifo.append(i)
                dist[i] = dist[j]+1
    for i in range(len(a)):
        assert (h-(1+q*d)*b[i]) % q**(dist[i]+1) == 0
        assert sum((1+q*d)*b[j] < h for j in out[i]) >= len(out[i])-d


def arithmetic_checks():
    count = 0
    for q in range(2, 13):
        for s in range(1, q+1):
            k = q//s + 1
            for c in range(1, k+1):
                if gcd(q+1, k) % c or s*(1+(c+1)*(k-1)) > 75:
                    continue
                a = branches(s, k, c)
                g = girth(a)
                assert g == s*k > q
                assert det(matrix(a, q)) == 1 - (c+1)**s*(-q)**g
                for b in (a, transpose(a)):
                    check_height(b, q, g, c)
                count += 1
    # Outside QFree: exercise the critical inverse and trace with positive margin.
    for q in range(2, 10):
        a = cayley(q, (1,))
        m = matrix(a, q)
        b = [[u-1 for u in row] for row in m]
        d = det(b)
        inv = [[F(v, d) for v in row] for row in adj(b)]
        assert min(map(min, inv)) >= 0
        extra = [q*inv[(i+1) % q][i]-1 for i in range(q)]
        assert min(extra) >= 0
        total = sum(map(sum, inv))
        assert total == sum(extra) + sum(inv[i][i] for i in range(q)) > 0
        assert 1+total == 1/(1-sum(solve(m, [1]*q)))
    print(f"Arithmetic: {count} parallel-path rings on both sides; 8 out-of-class trace controls.")


def matched_pair(q, length):
    m = length-2
    rows = [{(i+1) % (q+1)} for i in range(q+1)]
    pos, neg = {1}, set()
    for j in range(m+1):
        base = len(rows)
        row = {0, 1} | ({base-2} if j else set())
        rows.extend([row, row])
        (pos if j % 2 else neg).update(range(base, base+(1 if j == m else 2)))
    return (graph(rows+[{0} | pos, {0, 2} | neg]),
            graph(rows+[{0} | neg, {0, 2} | pos]))


def face_checks():
    for q in range(2, 10):
        for length in (2, q+1, q+4):
            a, b = matched_pair(q, length)
            n = len(a)
            x, y = [], []
            for j, z in enumerate((a, b)):
                m = matrix(z, q)
                assert girth(z) == q+1 and det(m) == 1-(-q)**(q+1)
                assert all(not any(z[i][i:]) for i in range(q+1, n))
                x.append(solve(m, [1]*n))
                y.append(solve(transpose(m), [1]*n))
                score = [sum(row[:q+1]) for row in m]
                assert min(score) == (q if j else q+1)
                assert all(sum(row[:q+1]) <= q+1 for row in transpose(m))
            assert y[0] == y[1] and sum(x[0]) == sum(x[1])
            assert denominator(x[0]) == denominator(x[1]) == q+1
            change = F(q**length, q+1)
            assert [v-w for v, w in zip(*x)] == [0]*(n-2)+[-change, change]
    print("Equality face: 24 matched pairs at three precisions, including q+1.")


def check_cartan(a, q):
    n = len(a)
    limit = 2*(q+1)+2
    pw = list(powers(a, limit))
    assert all(not any(pw[j][i][i] for i in range(n)) for j in range(1, q+1))
    # Graded Euler coefficients of the alternating simple resolutions.
    terms = {i//2*(q+1)+i % 2: (-1)**i for i in range(6)}
    zero = [[0]*n for _ in a]
    for j in range(limit+1):
        coeff = zero
        for d in range(q+1):
            if j-d in terms:
                coeff = plus(coeff, multiply(pw[d], pw[j-d]), terms[j-d])
        assert coeff == (eye(n) if j == 0 else zero)
    out = [set(row) for row in arcs(a)]
    # Count parallel paths, prefix relations and surviving words independently.
    words = [(i,) for i in range(n)]
    surv = [eye(n)]
    forbidden = [zero]
    for l in range(1, q):
        words = [p+(v,) for p in words for v in sorted(out[p[-1]])]
        h = sum(len(out[p[0]] & out[p[-1]]) for p in words)
        assert h == sum(pw[l+1][i][v] for i in range(n) for v in out[i])
        rel = [[pw[l][i][v] if out[i] & out[v] else 0 for v in range(n)]
               for i in range(n)]
        assert sum(map(sum, rel)) <= h
        forbidden.append(rel)
        s = [[0]*n for _ in a]
        for p in words:
            if all(not out[i] & out[j] for i, j in combinations(p, 2)):
                s[p[0]][p[-1]] += 1
        surv.append(s)
        diff = plus(s, multiply(surv[l-1], a), -1)
        for j in range(1, l+1):
            diff = plus(diff, multiply(surv[l-j], forbidden[j]))
        assert min(map(min, diff)) >= 0


def nested(q):
    g = q+1
    return graph([{i*g+(j+1) % g} | {((i+1) % g)*g+t for t in range(g)}
                  for i in range(g) for j in range(g)])


def check_packing(a, q, d):
    n = len(a)
    rows = [set(row) for row in arcs(a)]
    t = graph([{(i+j*d) % n for j in range(q)} for i in range(n)])
    assert multiply(t, a) == [[int(i != j) for j in range(n)] for i in range(n)]
    assert abs(det(t)) == q and abs(det(a)) == d
    if n <= 14:
        z = det(a)
        assert [[F(v, z) for v in row] for row in adj(a)] == [
            [F(1, d)-u for u in row] for row in t]
    # Exhaust all unordered row choices on the smaller intervals.
    if n <= 17:
        eligible = [s for s in combinations(range(n), q)
                    if len(set().union(*(rows[v] for v in s))) == n-1]
        assert set(eligible) == set(arcs(t))


def check_shortcut(q):
    # One added bypass in a graph with layers of size two.
    g = q+2
    rows = [{2*((i+1) % g)+j for j in range(2)} for i in range(g) for _ in range(2)]
    rows[0].add(4)
    a = graph(rows)
    assert girth(a) == q+1
    check_cartan(a, q)
    charges = [0]*len(a)
    h = []
    pw = list(powers(a, q))
    for l in range(1, q):
        h.append(sum(pw[l+1][i][j] for i, row in enumerate(rows) for j in row))
        for i, row in enumerate(rows):
            charges[i] += sum(pw[l][i][j] for j, other in enumerate(rows) if row & other)
    assert h == [2]+[0]*(q-2)
    assert all(1-len(row)+charges[i] <= 0 for i, row in enumerate(rows))


def quiver_checks():
    for q in range(2, 9):
        check_shortcut(q)
        for d in (1, 2, 3):
            a = cayley(q*d+1, range(1, d+1))
            assert girth(a) == q+1
            check_packing(a, q, d)
            if d <= 2:
                check_cartan(a, q)
        b = nested(q)
        g = q+1
        assert girth(b) == g and len(b) == q*(q+2)+1
        rows = [set(row) for row in arcs(b)]
        assert all(len(row) == q+2 for row in rows)
        for i, j in combinations(range(len(b)), 2):
            assert bool(rows[i] & rows[j]) == ((i//g-j//g) % g in (0, 1, g-1))
        # A cyclic binary example with all one-step prefixes forbidden.
        n = 2**g - 1
        steps = {2**j for j in range(g)}
        reach = {0}
        for k in range(1, g+1):
            reach = {(v+s) % n for s in steps for v in reach}
            assert (0 in reach) == (k == g)
        assert all(2*s % n in steps for s in steps) and n >= q*g+1
    print("Quivers: 21 Cartan/Euler and relation checks, 21 tight packings, 14 obstructions.")


def rank_mod(rows, p):
    """Rank of a rectangular matrix over a prime field."""
    basis = {}
    for row in rows:
        x = [a % p for a in row]
        for j in range(len(x)):
            v = x[j]
            if not v:
                continue
            if j not in basis:
                inv = pow(v, -1, p)
                basis[j] = [u*inv % p for u in x]
                break
            x = [(u-v*t) % p for u, t in zip(x, basis[j])]
    return len(basis)


def grid(n):
    p = n+1
    while any(p % i == 0 for i in range(2, p) if i*i <= p):
        p += n
    for r in range(2, p):
        labels = [pow(r, i, p) for i in range(n)]
        if len(set(labels)) == n and pow(r, n, p) == 1:
            return p, labels
    raise AssertionError("primitive root missing")


def prod_mod(xs, p):
    v = 1
    for x in xs:
        v = v*x % p
    return v


def kernel_checks(q, d):
    n = q*d+1
    a = cayley(n, range(1, d+1))
    p, labels = grid(n)
    gp = [prod_mod((u-v for v in labels if v != u), p) for u in labels]
    kernel = [[prod_mod((v-u*h for h in labels[d+1:]), p) for v in labels]
              for u in labels]
    assert [[int(x != 0) for x in row] for row in kernel] == matrix(a, 1)
    b = [[x*pow(t, -1, p) % p for x, t in zip(row, gp)] for row in kernel]
    c = eye(n)
    reach = eye(n)
    for k in range(1, q+1):
        c = [[x % p for x in row] for row in multiply(c, b)]
        reach = multiply(reach, matrix(a, 1))
        assert all(c[i][i] == pow(b[i][i], k, p) != 0 for i in range(n))
        assert all(sum(x*y**j for x, y in zip(row, labels)) % p == 0
                   for row in c for j in range(k*d))
        assert all([bool(x) for x in row] == [bool(x) for x in r]
                   and sum(map(bool, row)) == k*d+1 for row, r in zip(c, reach))
        for size in range(1, min(q//k, 3)+1):
            for s in combinations(range(n), size):
                union = {j for i in s for j in range(n) if reach[i][j]}
                assert len(union) >= size+k*d
                assert rank_mod(sub(c, s, s), p) == size
    assert rank_mod(c, p) == 1
    assert not any(x % p for row in multiply(c, b) for x in row)
    assert len({pow(kernel[i][i], q, p)*pow(gp[i], 1-q, p) % p for i in range(n)}) == 1


def diagonal_check(q, n):
    p = 17
    labels = list(range(n))
    # Ascending coefficients of Lagrange cardinal polynomials.
    lag, gp = [], []
    for i in labels:
        c = [1]
        for j in labels:
            if i != j:
                c = [((c[r-1] if r else 0) - j*(c[r] if r < len(c) else 0)) % p
                     for r in range(len(c)+1)]
        z = sum(v*i**k for k, v in enumerate(c)) % p
        gp.append(z)
        lag.append([v*pow(z, -1, p) % p for v in c])
    for h in ([1]*n, [i+1 for i in labels], [pow(t, q-1, p) for t in gp]):
        r = max(j for j in labels if sum(h[i]*pow(gp[i], 1-q, p)*lag[i][j]
                                         for i in labels) % p)
        top = max(sum(deg) for deg in product(labels, repeat=q)
                  if sum(h[i]*prod_mod((lag[i][j] for j in deg), p)
                         for i in labels) % p)
        assert top == (q-1)*(n-1)+r


def switched(q, d):
    g = q+1
    rows = [{b*g*d+((i+1) % g)*d+j for j in range(d)}
            for b in range(2) for i in range(g) for _ in range(d)]
    for u, v in ((0, g*d), (g*d, 0)):
        rows[u].remove(u+d)
        rows[u].add(v+d)
    a = graph(rows)
    assert girth(a) == g and all(sum(r) == d for r in a+transpose(a))
    assert rows[d] == rows[2*d-1] and len(rows[0] & rows[1]) == d-1
    for start in (0, g*d):
        seen = {start}
        for _ in range(len(rows)):
            seen |= set().union(*(rows[u] for u in seen))
        assert len(seen) == len(rows)
    if len(a) <= 20:
        # On this grid the forbidden evaluation constraints already force zero
        # on a diagonal entry. The text proves impossibility on every grid.
        n = len(a)
        p, labels = grid(n)
        degree = n-1-d
        features = [[pow(z, i, p) for i in range(degree+1)] for z in labels]

        def ev(u, v):
            return [features[u][i]*features[v][j] % p for i in range(degree+1)
                    for j in range(degree+1-i)]

        forbidden = [ev(u, v) for u in range(n) for v in range(n)
                     if u != v and not a[u][v]]
        assert rank_mod(forbidden, p) == rank_mod(forbidden+[ev(0, 0)], p)


def block_check(q):
    # The first layer splits into singleton blocks, all other layers have mass 2.
    g = q+1
    n = 2*g
    blocks = [{0}, {g}] + [{i, i+g} for i in range(1, g)]
    rows = [{j for j, b in enumerate(blocks) if (min(b)-min(c)) % g == 1}
            for c in blocks]
    assert girth(graph(rows)) == g
    p, labels = grid(n)
    bad = [labels[i] for i in range(1, n) if i % g != 1]
    for i, c in enumerate(blocks):
        for j, b in enumerate(blocks):
            for u in c:
                for v in b:
                    x = prod_mod((labels[v]-labels[u]*z for z in bad), p)
                    if i != j and j not in rows[i]:
                        assert x == 0
                    if u == v:
                        assert x != 0
    out = [sum(len(blocks[j]) for j in row) for row in rows]
    assert len(bad) == max(n-len(c)-s for c, s in zip(blocks, out))
    assert min(len(c)+q*s for c, s in zip(blocks, out)) <= n
    direction = solve(matrix(cayley(g, (1,)), q), [-q]+[1]*q)
    assert sum(direction) == 0


def polynomial_checks():
    for q in range(2, 9):
        for d in (1, 2, 3):
            kernel_checks(q, d)
        for d in (2, 3):
            switched(q, d)
        block_check(q)
    for q in range(2, 6):
        diagonal_check(q, q+1)
    print("Fields: 21 filtered kernels, 14 switched graphs, 7 weighted grids, 12 diagonal tensors.")


def signed_balanced(edges):
    """Signed subset DP. Forget vertices when all incident arcs have been read."""
    last = {v: i for i, edge in enumerate(edges) for v in edge}
    table = {(): 1}
    for i, (u, v) in enumerate(edges):
        current = {}
        for key, count in table.items():
            for take in (0, 1):
                delta = dict(key)
                delta[u] = delta.get(u, 0) + take
                delta[v] = delta.get(v, 0) - take
                if any(last[w] == i and delta[w] for w in (u, v)):
                    continue
                k = tuple(sorted((w, x) for w, x in delta.items() if x))
                current[k] = current.get(k, 0) + (-1)**take*count
        table = {k: v for k, v in current.items() if v}
    assert set(table) <= {()}
    return table.get((), 0)


def at_checks():
    for q in range(2, 8):
        h = 2*(3*q//2+1)
        edges = []
        n = 1
        for length in (q+1, q+2):
            prev = 0
            for _ in range(length-1):
                v = n
                base = n+1
                n += 1+h
                edges.append((prev, v))
                for i in range(h):
                    for step in (1, 3):
                        if (i, step) == (0, 1):
                            edges.extend([(base, v), (v, base+1)])
                        else:
                            edges.append((base+i, base+(i+step) % h))
                prev = v
            edges.append((prev, 0))
        assert n % 2 == 0 and len(set(edges)) == len(edges) == 2*n
        assert all(side.count(i) == 2 for side in zip(*edges) for i in range(n))
        assert signed_balanced(edges) == 0
        compare = [(i, (i+s) % n) for i in range(n) for s in (1, 3)]
        assert signed_balanced(compare) > 0
    print("Alon-Tarsi: 6 matched regular pairs by exact signed subset summation.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    determinant_checks()
    arithmetic_checks()
    face_checks()
    quiver_checks()
    polynomial_checks()
    at_checks()
    print("PASS: exact finite checks only. See report.md for proofs.")
