"""Exact checks for the accompanying paper. No inputs, packages or output files."""
from fractions import Fraction as F
from math import lcm


def constants(q, t):
    j, r = (q + 1) // 2, (q + 2) // 2
    rho = F(q - 1, q)
    C = 2 - rho**j - rho**r
    A = (rho**(j - 1) + rho**(r - 1)) / q
    B = A + A / rho
    c = rho**(1 - j) - 1
    if t == 3:
        return F(1), F(0), F(0), F(0)
    if t == 4:
        return C - A, A, F(0), c
    assert t == 5 and 0 < C - B < C - A < 1 and A < F(2, q)
    J = A + (B - A) * (F(2, q) - A) / (C - A)
    assert A < J < B
    return C - B, J, (B - J) / q, c


def thresholds(q):
    p = [F(0), F(1, q), F(2*q - 1, q*q), F(3*q*q - 2*q + 1, q**3)]
    return p + {4: [], 5: [], 6: [F(14, 25)], 7: [F(101, 200)],
                8: [F(451, 1000), F(55, 100)], 9: [F(407, 1000), F(5001, 10000)]}[q]


def finite_cuts():
    # Each quadratic is certified on a whole interval by its three
    # degree-two Bernstein coefficients. Values at a zero-width interval work.
    margins, derivatives = [], []
    count = 0
    for q in range(3, 10):
        j, r = (q + 1) // 2, (q + 2) // 2
        C = 2 - F(q - 1, q)**j - F(q - 1, q)**r
        if q <= 4:
            assert C == {3: F(10, 9), 4: F(65, 64)}[q]
        if q == 3:
            continue
        assert q == 4 or 0 < C < 1
        p = thresholds(q)
        assert len(p) == r + 1 and p[j] + p[r] >= F(5001, 5000)
        for t in range(3, r + 1):
            L, u0, x0, w0 = p[t], p[t-1], p[t-2], p[t-3]
            b = (q*L - 1) / (q - 1)
            lam, J, Z, c = constants(q, t)
            v0 = u0 - x0
            assert 0 < v0 and x0 < u0 <= b < 1 and b >= F(2, q)
            assert 1 - q*(L - u0) >= v0
            assert 0 < lam <= 1 and q*lam > 2
            assert c*(F(2, q)/v0 - 1) < 1
            z = min(b, max(u0, L - F(q - 2, q*q)))
            for k in (0, 1):
                w = x0 if k else w0
                slope = ((1 - (1-lam)*k)*(1 - q*(b-x0))
                         + q*(x0 - (1-lam)*w) + J*k
                         + q*lam*(2*v0-b)/2 - 2*x0)
                assert slope > 0
                derivatives.append(slope)

                def phi(u):
                    v, d = u - x0, 1 - q*(L - u)
                    effective = d + c*(d/v - 1)*max(0, F(2, q) - d)
                    return ((x0 - (1-lam)*w)*(1-q*v) + J*w + Z
                            + q*lam*v*(effective-v)/2 - x0*x0)

                for a, h in ((u0, z), (z, b)):
                    coeff = (phi(a), 2*phi((a+h)/2) - (phi(a)+phi(h))/2, phi(h))
                    assert min(coeff) >= 0
                    if t > 3:
                        assert min(coeff) > 0
                        margins.extend(coeff)
                    count += 1
    print("Bare q=3..9:", count, "intervals, minimum strict coefficient",
          min(margins), "minimum x derivative bound", min(derivatives))


def scalar_limit():
    # A solution of the relaxed shell constraints, not a graph or LP dual.
    q, j, r = 10, 5, 6
    rho = F(9, 10)
    p = [F(v, 10000) for v in (0, 1000, 1900, 2810, 3704, 4570, 5400)]
    assert p[j] + p[r] == F(997, 1000)
    assert all(p[i-1] + q*(p[i]-p[i-1]) >= 1 for i in range(1, r+1))
    C, c = 2-rho**j-rho**r, rho**(1-j)-1
    for t in range(3, r+1):
        x, u = p[t-2], p[t-1]
        V, D = u-x, 1-q*(p[t]-u)
        m = 1-q*V
        assert 0 <= m <= 1 and D >= V
        R = V*(D-V) + min(V, c*(D-V))*max(0, F(2, q)-D)
        spent, demand = F(0), F(0)
        for i in range(1, t-1):
            s, weight = t-2-i, p[i]-p[i-1]
            K = sum((rho**(n-h)/q for n in (j, r) for h in range(1, s+1)), F())
            d = m + (q*R/(2*p[1]) if i == 1 else 0)
            assert m <= d <= 1
            demand += weight*d
            spent += weight*max(d, 2*p[s], K + (C-K)*d)
        assert demand == x*m + q*R/2 and spent <= x*x
    print("q=10 scalar relaxation: feasible at 997/1000")


def wide_range():
    # Coarse inequalities in the last-three-shell argument.
    n = 20000
    assert F(122, n) < F(1, 100)
    assert 12/(1 - F(6, n)) < F(121, 10)
    assert F(363, 10)*(1 + F(2, n)) + F(121, 5) < 61
    assert F(404, 99) < F(41, 10)
    assert F(41, 10)*(F(202, 100)+122) < 509
    assert F(101, 100) + F(509, n) < F(104, 100)
    # Lower bounds on (1+1/(q-1))^(j-1) and rho^(r-1).
    a = F(499, 1000)
    assert 1+a+a*a/2+a**3/6 > F(100, 61)
    assert 1-F(1, 2)+a*a/2-F(1, 48) > F(119, 200)
    assert F(78, 100)-F(2, n) >= F(77, 100)
    assert F(99, 509)*n > F(3, 5)
    assert 1+F(3, 5)*F(96, 101) > F(157, 100)
    bound = F(101, 100)*(F(202, 100)+F(23, 100)*F(101, 100)-F(119, 100))
    div = F(77, 100)*F(99, 100)*F(157, 100)
    assert 2*bound/div < F(9, 5) and 2*F(202, 100)/div < F(17, 5)
    assert F(9, 5)*(1+F(2, n)) < F(19, 10)
    assert 2*(1-F(1, n))**2*(1-F(1, n**2)) > F(19, 10)
    for q in range(3, 101):
        r = (q+2)//2
        alpha = [F(0)]
        for _ in range(r):
            alpha.append((1-alpha[-1])/q)
        cost = [F(0)]*(r+2)
        for t in range(r, 0, -1):
            cost[t] = (2 - int(t == r and q % 2 == 0) - cost[t+1])/q
        assert sum(cost) == sum(alpha[1:]) + sum(alpha[1:(q+1)//2+1])
        assert sum(cost) - 1 == (2 - (-F(1, q))**r
                                 - (-F(1, q))**((q+1)//2))/(q+1)**2
    print("Window estimates and alternating path identities: OK")


def indices(bits):
    while bits:
        low = bits & -bits
        yield low.bit_length()-1
        bits -= low


def union(rows, bits):
    answer = 0
    for i in indices(bits):
        answer |= rows[i]
    return answer


def transpose(rows):
    result = [0]*len(rows)
    for i, row in enumerate(rows):
        for v in indices(row):
            result[v] |= 1 << i
    return result


class Graph:
    def __init__(self):
        self.edges = []

    def nodes(self, n):
        start = len(self.edges)
        self.edges.extend([0]*n)
        return list(range(start, start+n))

    def arc(self, i, *targets):
        for j in targets:
            self.edges[i] |= 1 << j

    def cycle(self, n):
        c = self.nodes(n)
        for i in range(n):
            self.arc(c[i-1], c[i])
        return c

    def masks(self, q):
        out = self.edges
        inc = transpose(out)
        lo, hi, plus, twin = [], [], [], []
        for i, row in enumerate(out):
            seen = frontier = 1 << i
            for step in range(1, q+1):
                nxt = union(out, frontier)
                assert not (nxt >> i) & 1
                frontier = nxt & ~seen
                seen |= frontier
                if step == q//2:
                    lo.append(seen)
                if step == (q+1)//2:
                    hi.append(seen)
            shared = union(inc, row)
            plus.append(shared)
            twin.append(shared | union(out, inc[i]))
        back = transpose(lo)
        return tuple([a | b | c for a, b, c in zip(hi, back, extra)]
                     for extra in (plus, twin))

    def strong(self):
        for relation in (self.edges, transpose(self.edges)):
            seen = frontier = 1
            while frontier:
                frontier = union(relation, frontier) & ~seen
                seen |= frontier
            assert seen == (1 << len(relation))-1


def add(row, key, value):
    row[key] = row.get(key, 0) + value


def check_certificate(graph, q, rows, squares, mask):
    """Check Q and its Gram correction on all pairs with nonzero load."""
    n = len(mask)
    assert len(rows) == n
    scale = 1
    for row in rows:
        assert sum(row.values()) == 1 and min(row.values()) >= 0
        for a in row.values():
            scale = lcm(scale, a.denominator)
    for f in squares:
        for a in f.values():
            scale = lcm(scale, a.denominator)
    # Store W + W^T + 2P in one triangle. Diagonal receives both W terms.
    total = [{} for _ in range(n)]
    for i, row in enumerate(rows):
        for k, a in row.items():
            v = int(a * scale) * scale
            add(total[min(i,k)], max(i,k), (1 + (i == k))*v)
            for j in indices(graph.edges[k]):
                add(total[min(i,j)], max(i,j), (1 + (i == j))*q*v)
    for f in squares:
        scaled = {i: int(a*scale) for i, a in f.items()}
        for i, a in scaled.items():
            for j, b in scaled.items():
                if i <= j:
                    add(total[i], j, 2*a*b)
    for i, row in enumerate(total):
        for j, load in row.items():
            allowed = ((mask[i] >> j) & 1) + ((mask[j] >> i) & 1)
            assert load <= allowed*scale**2, (q, i, j, load, allowed, scale)


def weights(q):
    h = (q+1)//2
    w = [F(0)]*(h+1)
    for d in range(h, 1, -1):
        w[d-1] = (2 - int(d > q//2) - w[d])/q
    a = (q-2+w[1])/(q*q-1)
    b = 1-q*a
    m = (2-w[1])/q
    n = (1-m)/(q+1)
    s = (n+a)/2
    assert n == a*(q-1)/q and m == b+a/q
    assert 0 < s < a < m and a+b+sum(w) == 1
    assert q*s*s/(q-1) < a
    return w, a, b, m, n, s


def relay(q, k):
    graph = Graph()
    N, h = q+1, (q+1)//2
    wheel = graph.cycle(N)
    cycles = [graph.cycle(N) for _ in range(k)]
    b = graph.nodes(1)[0]
    graph.arc(wheel[0], b)
    graph.arc(b, wheel[2])
    tau = {c[i]: c[i-1] for c in cycles+[wheel] for i in range(N)}
    tau[b], tau[wheel[2]] = wheel[0], b
    tails = []
    for c in cycles:
        a = graph.nodes(1)[0]
        graph.arc(c[q], a)
        graph.arc(a, c[1], wheel[0])
        graph.arc(wheel[1], c[3])
        tau[a] = c[q]
        chain = graph.nodes(3*N)
        previous = wheel[0]
        for j, z in enumerate(chain, 1):
            graph.arc(previous, z)
            graph.arc(z, wheel[(j+1) % N])
            tau[z], previous = previous, z
        tau[c[2]] = chain[-1]
        graph.arc(chain[-1], c[2])
        tails.append(chain)
    core = len(graph.edges)
    roots = graph.nodes(k)
    for c, chain, s in zip(cycles, tails, roots):
        graph.arc(chain[-1], s)
        graph.arc(s, c[2])
    graph.strong()
    plus, twin = graph.masks(q)
    out = graph.edges
    w, a, base, m, n, slope = weights(q)
    delta = slope*slope/(q-1)
    marked = {v for c in cycles for v in c[:2]}
    rows, squares = [], []
    for i in range(core):
        amount = delta if i in marked else 0
        rows.append({tau[i]: a-amount, i: base+amount})
        for other in indices(out[tau[i]] & ((1 << core)-1) & ~(1 << i)):
            assert out[other] & out[i]
    for s, c in zip(roots, cycles):
        rows.append({c[0]: n+a, c[1]: m-a})
        squares.append({s: 1, c[1]: slope, c[0]: -slope})
    for i, row in enumerate(rows):
        j = i if i < core else cycles[i-core][2]
        for d in range(1, h):
            if i < core or d > 1:
                j = next(indices(out[j] & ((1 << core)-1)))
            add(row, j, w[d])
    check_certificate(graph, q, rows, squares, plus)
    # The same test vector witnesses all k strict inequalities.
    x = [q*q]*len(out)
    x[wheel[1]] = 0
    for c, tail, s in zip(cycles, tails, roots):
        x[s] = x[c[1]] = 0
        for z in tail[-h:]:
            x[z] = 0
        for v in c[2:]:
            x[v] = q
        x[c[3]] = q-1
    assert all(x[i]+q*sum(x[j] for j in indices(row)) >= q*q
               for i, row in enumerate(out))
    for s in roots:
        total = sum(x[j]*(((twin[s] >> j) & 1)+((twin[j] >> s) & 1))
                    for j in range(len(out)))
        assert total < q*q
        assert all(not ((twin[s] >> t) & 1) for t in roots if s != t)
    return len(out)


def cycle_extension(q):
    # H_q from D84. Check the one-square inverse construction.
    graph = Graph()
    N = q+1
    c = graph.cycle(N)
    s, t = graph.nodes(2)
    graph.arc(s, 2, t)
    graph.arc(t, 2, 3)
    plus, _ = graph.masks(q)
    w, _, _, m, n, _ = weights(q)
    # First row of (I+qA_C)^(-1) for the cyclic shift A_C.
    inv = [F((-q)**d, 1-(-q)**N) for d in c]
    assert all(inv[j]+q*inv[j-1] == (j == 0) for j in c)
    diff = {1: F(1, q), 0: F(-1, q)}
    rows = [{j: F(1, N) for j in c} for _ in c]
    for i, v in diff.items():
        for j in c:
            rows[i][j] -= v*sum(a*inv[(j-u) % N] for u, a in diff.items())
    for _ in (s, t):
        row = {0: n, 1: m}
        for d in range(1, (q+1)//2):
            row[(d+1) % N] = w[d]
        rows.append(row)
    check_certificate(graph, q, rows, [{s: 1, t: 1, **diff}], plus)


def small_cutoff(q):
    # Source vertices, several simultaneous mergers, and an overlapping cycle.
    graph = Graph()
    layers = [graph.nodes(3) for _ in range(q+1)]
    for i, layer in enumerate(layers):
        for a in layer:
            graph.arc(a, *layers[(i+1) % len(layers)])
    for a in graph.nodes(5):
        graph.arc(a, *layers[0])
    plus, _ = graph.masks(q)
    out = graph.edges
    targets = [next(indices(row)) for row in out]
    beta = F(q-2, q)
    rows = [{i: 1-beta, v: beta} for i, v in enumerate(targets)]
    # beta/2 is 1/6 or 1/4. Use a rational sum of squares in both cases.
    factors = (F(1, 3), F(1, 6), F(1, 6)) if q == 3 else (F(1, 2),)
    assert sum(v*v for v in factors) == beta/2
    squares = []
    for j in set(targets):
        group = [i for i, v in enumerate(targets) if j == v]
        for a in factors:
            f = {i: -a for i in group}
            f[j] = a
            squares.append(f)
    check_certificate(graph, q, rows, squares, plus)


def sharp_path(q):
    # Turn the alternating local path into a strongly connected star test.
    j, r = (q+1)//2, (q+2)//2
    graph = Graph()
    path = graph.nodes(r+1)
    hub = graph.nodes(2*q+2)
    x = [F(0)]
    for i in range(r):
        graph.arc(i, i+1)
        x.append((1-x[-1])/q)
    graph.arc(path[-1], hub[0])
    for i, v in enumerate(hub):
        graph.arc(v, hub[i+1] if i+1 < len(hub) else 0)
        x.append(F(i < len(hub)-r))
        if i >= len(hub)-r:
            graph.arc(v, hub[0])
    for s in range(r):
        prev = s
        for k, v in enumerate(graph.nodes(r-s), 1):
            graph.arc(prev, v)
            if s+k < r:
                graph.arc(v, s+k, s+k+1)
            else:
                graph.arc(v, hub[0])
            x.append(F(0))
            prev = v
    graph.strong()
    graph.masks(q+1)
    assert x[0] == 0 and min(x[i]+q*sum(x[v] for v in indices(row))
                             for i, row in enumerate(graph.edges)) == 1
    def ball(rows, h):
        bits = 1
        for _ in range(h):
            bits |= union(rows, bits)
        return bits
    back = transpose(graph.edges)
    cost = sum(x[v] for h, l in ((r, j), (j, r))
               for v in indices(ball(graph.edges, h) | ball(back, l)))
    assert cost == sum(x[:r+1]) + sum(x[:j+1])
    if q <= 5:
        assert cost == {3: F(10, 9), 4: F(69, 64), 5: F(132, 125)}[q]


def d83(g, acyclic):
    graph = Graph()
    R = 7*g+1
    roots = graph.nodes(R)
    cs = [graph.nodes(7) for _ in roots]
    ts = [{j: graph.nodes(1)[0] for j in roots if j != i} for i in roots]
    zs = graph.nodes(R)
    private = list(range(R, len(graph.edges)))
    esc = graph.nodes(R)
    us = graph.cycle(4)
    port = cs[0][0]
    graph.arc(us[2], port)
    for i in roots:
        graph.arc(i, *cs[i], *ts[i].values())
        graph.arc(esc[i], us[0])
        for p, v in enumerate(cs[i]):
            if acyclic:
                graph.arc(v, zs[i])
            else:
                graph.arc(v, cs[i][(p+1) % 7], cs[i][(p+2) % 7])
                if p == 0:
                    graph.arc(v, zs[i])
            for j in roots:
                if j != i:
                    graph.arc(v, esc[j] if ((j-i) % R-1)//g == p else j)
        for j, v in ts[i].items():
            graph.arc(v, cs[i][((j-i) % R-1)//g],
                      *(z for z in roots if z != i and z != j))
        graph.arc(zs[i], *(j for j in roots if j != i))
        if acyclic:
            graph.arc(i, zs[i])
        else:
            graph.arc(zs[i], cs[i][1], cs[i][2], cs[(i+1) % R][0])
    graph.strong()
    # A cycle of length <=3 is an arc back from a vertex at distance <=2.
    inc = transpose(graph.edges)
    plus = []
    for i, row in enumerate(graph.edges):
        reached = (1 << i) | row | union(graph.edges, row)
        assert not reached & inc[i]
        plus.append(reached | inc[i] | union(inc, row))
    n = len(plus)
    assert n == R*(R+9)+4
    # Group identical primal data. Compute the minimum budget over each
    # product by bit sets, checking every actual entry, including the diagonal.
    groups = [roots, [v for v in private if v != port], [port], esc] + [[v] for v in us]
    parts = [sum(1 << i for i in group) for group in groups]
    rows = [dict.fromkeys(roots, F(1, R)) for _ in range(3)]
    rows.append({us[0]: F(1, 3), us[2]: F(1, 9), us[3]: F(5, 9)})
    for i in range(4):
        rows.append({us[i-1]: F(1, 18), us[i]: F(11, 18),
                     us[(i+1) % 4]: F(1, 3)})
    squares = [(F(2, R), {0: 1, 1: -1, 2: -1})]
    for i in range(4):
        f = {4+(i-1) % 4: F(1, 3), 4+(i-2) % 4: F(-1, 3)}
        if i == 0:
            f.update({3: 1, 2: F(-1, 4)})
        squares.append((F(1), f))
    hits = []
    for row in rows:
        assert sum(row.values()) == 1 and min(row.values()) >= 0
        direct = [F(0)]*n
        for v, a in row.items():
            direct[v] += a
            for w in indices(graph.edges[v]):
                direct[w] += 3*a
        hits.append([max(direct[v] for v in group) for group in groups])
    for i, group in enumerate(groups):
        for j, part in enumerate(parts):
            penalty = sum(d*f.get(i, 0)*f.get(j, 0) for d, f in squares)
            load = hits[i][j] + hits[j][i] + 2*penalty
            assert load <= 2
            if load > 0:
                for v in group:
                    # Each ordered block is checked, so for double loads the
                    # reverse inclusion is checked on the transposed block.
                    missing = part & ~plus[v]
                    if load > 1:
                        assert not missing
                    else:
                        assert all(plus[w] & (1 << v) for w in indices(missing))
    return n


def main():
    finite_cuts()
    scalar_limit()
    wide_range()
    for q in (3, 4):
        small_cutoff(q)
    for q in range(3, 18):
        sharp_path(q)
    print("Strongly connected star tests and sharp q=3,4,5 bounds: OK")
    for q in range(3, 201):
        weights(q)
    for q in (3, 4, 5, 6, 9, 46, 126, 127):
        cycle_extension(q)
    orders = [d83(4, False), d83(7, True)]
    print("D83 plus certificates at orders", orders, "and D84 one-square checks: OK")
    sizes = [relay(q, k) for q, k in ((3, 1), (3, 6), (4, 5), (5, 3),
                                      (6, 2), (9, 4), (16, 3), (46, 2), (126, 1))]
    print("Relay plus primals and simultaneous twin rank probes:", len(sizes),
          "graphs up to order", max(sizes))
    print("PASS | exact arithmetic")


if __name__ == "__main__":
    main()
