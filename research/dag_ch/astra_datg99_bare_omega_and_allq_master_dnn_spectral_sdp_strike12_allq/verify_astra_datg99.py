#!/usr/bin/env python3
"""Independent exact arithmetic for DATG 99. Run with -B -W error, without -O."""
from fractions import Fraction as F


def verify_bare_constants():
    """All numerical implications for the two uniform threshold ranges."""
    def r(n):
        return F(n, 1000)

    def binomial(a, b):
        return 1 + F(3, 2)*r(a) + F(9, 8)*r(a)*r(b)

    assert binomial(499, 498) > 2
    assert binomial(249, 248) > F(10, 7)
    c = F(1, 12)
    gam = F(2, 3)
    lo = 1 - c/gam
    assert lo == F(7, 8)
    assert 1-5*c == F(7, 12)
    assert 2*c*c/gam == F(1, 48)
    cap = 2*c*c/gam+2*c*r(150)
    assert cap == F(11, 240)
    z = r(1150)
    assert 2*(z*z/1000+cap)/gam + 2*z*r(150) < r(490)
    assert ((z*z/1000+cap)*F(5, 2)+z*r(150))*F(12, 7) < r(510)
    assert (z*z+r(490))/(gam*(lo-r(510))) < 8
    assert (r(1)+F(1, 48)/lo)/gam <= r(38)
    assert (r(1)+F(1, 6)/lo)/gam <= r(288)
    assert r(288)+2*r(38)/r(150) < 1
    assert 1/(F(1, 12)-r(1)) <= 13
    assert 1-r(21) > F(1, 2)

    # Second pass. Every bound on a nonnegative affine function is
    # checked coefficientwise at the largest allowed 1/q.
    y = F(1, 10**7)
    c, gam, lo = r(167), r(999), r(832)
    assert 1-22*y >= gam and 1-c/gam >= lo
    lam, mu, C = r(398), r(299), r(441)
    assert 2*(1-21*y)*(r(200)-y) >= lam
    assert (1-21*y)*r(300) >= mu and 1-c/mu >= C
    assert 2*c*c/gam <= r(56) and 2*c == r(334)
    assert (y+r(56)/lo)/gam <= r(68)
    assert (y+r(334)/lo)/gam <= r(403)
    assert 8*r(68)+r(403) == r(947)
    z = F(5, 4)
    assert (z*z*y+r(56))/lam < r(141) and r(334)/lam < r(840)
    assert C*lo-r(141)-r(840)/4 > r(15) > C*r(34)
    assert C-r(141) == r(300) and 1-C+F(1, 4) < r(840)
    assert r(300)-r(840)/4 == r(90)
    assert 2*(z*z*y+r(56)+r(334)/4)/gam + 2*z/4 < r(910)
    assert (z*z+r(910))/(gam*r(34)) < 100
    assert 100000*r(1) == 100
    z = r(1001)
    assert (r(141)+r(840)*r(1)+z*r(1))/C < r(325)
    assert 3*z*z/lam/(C-r(325)) <= 100 and z/(C-r(325)) <= 10
    assert 100*y+10*r(1) < r(325)
    assert 2*z*100+6*z*z/gam <= 210
    assert 2*z*10+2*z <= 23
    assert lo-100*y-10*r(1) > r(820)
    assert 22*23*y < 1
    assert 23+(1+23*y)*(100*z+210)/r(820) < 1000
    assert (1+23*y)*(1+(10*z+23)/r(820)) < 100000
    assert r(947)+400000*y < 1
    assert 1/(c-y)+1000*y < 6
    assert 1-y-1000*y*y-y/(c-y) > F(1, 2)
    print("B6-B20: both uniform interval certificates and all cut constants OK")


def verify_convolution():
    # Exact discrete convolution, using a common integral scale for all terms.
    count = 0
    for n in range(2, 85):
        for b in {F(1, 2), 1-F(1, n), 1-F(1, n)-F(1, 2*n)}:
            if b < F(1, 2):
                continue
            scale = 2*n*b.denominator
            slope = int(scale*b)
            assert slope == scale*b
            g = [scale*i//n if i <= n else scale//2 for i in range(4*n+1)]
            f = [slope*i+j for i, j in enumerate(g)]
            assert all(u <= v for u, v in zip(f, f[1:]))
            for t in range(n+1, 4*n+1):
                lhs = 2*sum((f[i]-f[i-1])*f[t-i] for i in range(1, t))
                term = sum((g[i]-g[i-1])*g[t-i] for i in range(1, t))
                assert 2*sum(g[:t]) == scale*t and term >= 0
                assert lhs-f[t]**2 == slope*(scale-slope)*t-scale**2//4+2*term > 0
                assert 2*sum(slope*slope*(t-i) for i in range(1, t)) == slope**2*t*(t-1)
                count += 1
    for q in (1000, 1001, 1020, 9999999, 10000000, 10000001, 10**12):
        for tight in (False, True):
            if tight and q < 10**7:
                continue
            n = 167*q//1000 if tight else q//12
            a = 1-F(1, q)-F(1000, q*q) if tight else 1-F(8, q)
            b = a-F(1, n)
            for p in (q, q+1):
                j, r = p//2, (p+1)//2
                assert n < j <= r and F(1, 2) <= b < 1
                level = (p*b+1)/q
                assert level == (b*j+F(1, 2)+b*r+F(1, 2))/q
                if tight:
                    assert q*(1-level) < 6
                else:
                    assert b >= 1-F(21, q)
    print("B13-B15: exact integer convolution identities", count)


def verify_star_and_errors():
    for q in range(2, 81):
        p = q+1
        j, r = p//2, (p+1)//2
        start = r+1
        n = start+2*q+2
        out = [{(i+1) % n} for i in range(n)]
        for i in range(n-r, n):
            out[i].add(start)
        inc = [set() for _ in range(n)]
        for i, row in enumerate(out):
            for y in row:
                inc[y].add(i)
        for i in range(n):
            reach = {i}
            for _ in range(p):
                reach = set().union(*(out[v] for v in reach))
                assert i not in reach

        def ball(rows, h):
            seen = {0}
            for _ in range(h):
                seen |= set().union(*(rows[v] for v in seen))
            return seen

        x = [F(0)]
        for _ in range(r):
            x.append((1-x[-1])/q)
        assert all(x[i] == (1-F(-1, q)**i)/(q+1) for i in range(r+1))
        x.extend([F(1)]*(n-r-len(x))+[F(0)]*r)
        assert len(x) == n and min(x[i]+q*sum(x[y] for y in out[i]) for i in range(n)) == 1
        cost = sum(x[i] for l, k in ((r, j), (j, r)) for i in ball(out, l) | ball(inc, k))
        delta = (2-F(-1, q)**j-F(-1, q)**r)/(q+1)**2
        assert cost == 1+delta == sum(x[:j+1])+sum(x[:r+1])
        if q == 2:
            assert cost == F(5, 4)
        # B21, verified as an affine identity in independent shell variables.
        w = [F(0)]*(r+2)
        for i in range(r, 0, -1):
            w[i] = (1+(i <= j)-w[i+1])/q
        assert sum(w) == 1+delta
        assert all(q*w[i]+w[i+1] == 1+(i <= j) for i in range(1, r+1))
    print("B3, B5, B21: 79 actual star witnesses and affine coefficient checks")

def verify_dnn():
    """Reconstruct (D5)–(D10), the parity dual, and translation examples."""
    from fractions import Fraction as F

    def construct(q, rate):
        h = (q + 1) // 2
        if not rate:
            return {i: F(v) for i, v in enumerate(demand)}, F(0)
        if rate < 1:
            b, penalty = construct(q, 1 / rate)
            return {-1 - j: v / rate for j, v in b.items()}, penalty
        if q == 2 * h and not h % 2:
            a = [F(0)] * (h + 1)
            for t in range(h, 0, -1):
                a[t - 1] = (2 - a[t]) / rate
            assert a[0] == 2 * (1 - rate ** (-h)) / (1 + rate)
            delta = (1 - a[0]) / (1 + rate)
            a[0] += delta
            return dict(enumerate(a)), rate * delta
        b = {}
        for t in range(h):
            if q % 2:
                u = v = F(1)
            else:
                e = F(h - t if t % 2 else h + 1 + t, h + 1)
                u, v = e, e * min(rate, F(h + 1, h))
                if t % 2:
                    u, v = v, u
            assert max(u, v) <= rate * min(u, v)
            if rate == 1:
                b[t] = u
            else:
                b[t] = (rate * v - u) / (rate ** 2 - 1)
                b[-t - 1] = (rate * u - v) / (rate ** 2 - 1)
            assert b[t] + rate * b.get(-t - 1, 0) == u
            assert b.get(-t - 1, 0) + rate * b[t] == v
        return b, F(0)

    table = []
    count = 0
    for q in range(2, 33):
        h = (q + 1) // 2
        demand = [1] + [2] * (h - 1) + [q + 2 - 2 * h]
        assert sum(demand) == q + 1
        side = 2 * q + 1
        m = side * side
        degree = (m - 1) // q
        rates = {F(j, 7) for j in range(15)}
        rates.update((F(q), F(h, h + 1), F(h + 1, h), F(m - 1, m),
                      F(m + 1, m), F(q * (2 * side - 1), m)))
        for rate in sorted(rates):
            assert 0 <= rate <= q
            b, penalty = construct(q, rate)
            assert min(b.values()) >= 0 and penalty >= 0
            c = sum(b.values())
            phase = (q == 2 * h and h % 2 == 1 and
                     F(h, h + 1) < rate < F(h + 1, h))
            uniform = (q + 1) / (1 + rate)
            assert c == (F(h) / min(rate, F(1)) if phase else uniform)
            assert (c < uniform) == phase and c >= 1
            if rate == F(m - 1, m) and q in (6, 10, 14):
                table.append((q, m, degree, rate, c, uniform))
            # Form the entire Laurent product independently, with both signs.
            product = {}
            for t, coeff in b.items():
                product[t] = product.get(t, 0) + coeff
                product[t + 1] = product.get(t + 1, 0) + coeff * rate
            assert all(abs(j) <= h or not val for j, val in product.items())
            for length in (q + 1, q + 2):
                # Each row is a translate, including coinciding antipodes.
                hit = [F(0)] * length
                for j, val in product.items():
                    hit[j % length] += val
                mask = [int(j <= h or length - j <= q // 2)
                        for j in range(length)]
                price = [mask[j] + mask[-j] for j in range(length)]
                assert sum(price) == 2 * (q + 1)
                for j in range(length):
                    lap = 2 * (j == 0) - (j == 1) - (j == length - 1)
                    total = hit[j] + hit[-j] + penalty * lap
                    assert total <= price[j]
                    if not phase:
                        assert total == price[j]
                if q == 2 * h and h % 2:
                    selected = range(0, length, 2)
                    nsel = len(selected)
                    square = sum(price[(i - j) % length]
                                 for i in selected for j in selected)
                    assert square == 2 * (h * nsel + (h + 1) * (length % 2))
                    minimum = min(F(i in selected) + rate * ((i + 1) % length in selected)
                                  for i in range(length))
                    assert minimum == min(1, rate)
                    if phase:
                        assert square / (2 * nsel * minimum) == (
                            c + F((h + 1) * (length % 2), nsel) / minimum)
                count += 1

        # Check the translation families with s = 2 using the actual residues.
        axes = set(range(side)) | set(range(0, m, side))
        assert degree >= len(axes) == 2 * side - 1
        assert { (x + y) % m for x in axes for y in axes } == set(range(m))
        assert { (x - y) % m for x in axes for y in axes } == set(range(m))
        assert { (x - t) % m for x in axes for t in range(1, degree + 1) } == set(range(m))
        assert all(any((x + t) % m in axes for t in range(1, side + 1)) for x in range(m))
        assert q * degree == m - 1 and len(axes) * h <= m and len(axes) + 1 < m
        # Two possible jump sizes. Rebuild convolution, hits, and Gram correction.
        length = 2 * q + 1
        assert length > 2 * h + 2
        row, agg = {0: F(1)}, [F(0)] * length
        masses = [F(0)] * length
        cap = F(m // h, m)
        for t in range(h):
            assert sum(row.values()) == 1
            nxt = {}
            for j, mass in row.items():
                agg[j] += F(demand[t + 1], q) * mass
                for k in (j + 1, j + 2):
                    nxt[k] = nxt.get(k, 0) + mass / 2
                    masses[k] += cap * mass
            row = nxt
        assert sum(agg) == 1 and max(masses) <= 1 and masses[0] == 0
        for k in (1, 2):
            assert not masses[-k]
        hit = [agg[j] + q * cap * (agg[j - 1] + agg[j - 2])
               for j in range(length)]
        raw = [int(j <= 2 * h or length - j <= 2 * (q // 2))
               for j in range(length)]
        for j in range(length):
            gram = 2 * (j == 0) - agg[j] - agg[-j]
            assert hit[j] + hit[-j] + gram <= raw[j] + raw[-j]
    assert table == [
        (6, 169, 28, F(168, 169), F(169, 56), F(1183, 337)),
        (10, 441, 44, F(440, 441), F(441, 88), F(4851, 881)),
        (14, 841, 60, F(840, 841), F(841, 120), F(12615, 1681)),
    ]
    print("DNN: cyclic matrix and parity checks", count,
          "| translation and branching families", 31)
def verify_dnn_gap():
    """The opposite-parity bound and pure construction in (D11)–(D12)."""
    from fractions import Fraction as F
    table = []
    ncheck = 0
    for q in range(4, 33, 4):
        h, length = q // 2, q + 2
        m = (2 * q + 1) ** 2
        r = F(h + 1, h)
        for rate in (1 / r, F(m - 1, m), F(1), F(m, m - 1), r, F(q), F(1, q)):
            big = max(rate, 1 / rate)
            b = [F(0)] * length
            for t in range(h):
                e = F(h - t if t % 2 == 0 else h + 1 + t, h + 1)
                u, v = e, e * min(r, big)
                if not t % 2:
                    u, v = v, u
                if big == 1:
                    b[t] = u
                else:
                    b[t] = (big * v - u) / (big ** 2 - 1)
                    b[-t - 1] = (big * u - v) / (big ** 2 - 1)
            if rate < 1:
                b = [v / rate for v in reversed(b)]
            assert min(b) >= 0
            pure = sum(b)
            dnn = (q + 1) / (1 + rate)
            assert pure == min(dnn, F(h) / min(F(1), rate))
            assert (pure < dnn) == (1 / r < rate < r)
            costs = [b[j] + rate * b[j - 1] for j in range(length)]
            budget = [2 * (min(j, length - j) <= h) for j in range(length)]
            assert sum(budget[1::2]) == 2 * h
            assert sum(costs[1::2]) >= pure * min(F(1), rate)
            for j in range(length):
                assert costs[j] + costs[-j] <= budget[j]
                if pure == dnn or j % 2:
                    assert costs[j] + costs[-j] == budget[j]
            if rate == F(m - 1, m) and q in (8, 12, 16):
                table.append((q, m, rate, pure, dnn))
            ncheck += 1
    assert table == [
        (8, 289, F(288, 289), F(289, 72), F(2601, 577)),
        (12, 625, F(624, 625), F(625, 104), F(8125, 1249)),
        (16, 1089, F(1088, 1089), F(1089, 136), F(18513, 2177)),
    ]
    print("DNN: pure versus signed cyclic optima", ncheck)

def verify_quotient():
    """Q1–Q21. Check algebra independently of graph construction."""
    from fractions import Fraction as Rat
    from itertools import combinations, permutations, product
    from math import prod

    table = []
    for q in range(2, 151):
        k, e = divmod(q, 2)
        h = k + 1
        if q > 2:
            t = 2*q*q + q - 2
            m = (q-1)*(t+1)
            r = 2*q*q - 3*q
            d, f = m - 1 - q*r, m - 1 - q*(r-4)
            assert (q*t-m)**2 - d*f == 1
            loss = 2*t - 1 - Rat(m-1-e*r, k)
            assert loss == (4*q - 5 if e else 4*q - 1)
            threshold = (3*q*q - 1 + 5*q - 4)//(5*q - 3)
            if q in (7, 8, 11, 16, 31):
                table.append((q, loss, threshold, h))
        for a in range(h, q):
            s = q-a
            assert 2*s <= q-1
            assert Rat(s, q-1) + 2*Rat(s, 2*q-1) < 1
            for b in (1, 2, 3, q):
                gap = (2*a-q-1)*(q*b+a-1) - 2*s*s
                assert (gap >= 0) == (2*Rat(s, q-1) + Rat(s, q*(b+1)-1) <= 1)
                if b == 1:
                    assert gap == (5*q-3)*a - 3*q*q + 1
        for z in range(1, 10):
            r = q + 1
            t = z + r
            m = 1 + e*r + k*(2*t-1)
            d, s = m-1-q*r, q*t-m
            assert d-s == ((q-2)*(z-1) if e else 1+q*(z-1))
            assert s == k-1+e*z and d == 2*k*z-k
            if z >= 2:
                assert 2*d >= 3*s
        for u in (0, 1, 3):
            for extra in (0, 1, 3):
                steps = [u + extra]*(2*k)
                if e:
                    steps = [u + extra, u, u] + steps[2:]
                assert len(steps) == q
                assert 1 + sum(steps) + k >= 1 + q*u + k + k*extra
                assert not extra or 1 + sum(steps) + k >= q*(u+1)
    assert table == [(7, 23, 5, 4), (8, 31, 6, 5), (11, 39, 7, 6),
                     (16, 63, 10, 9), (31, 119, 19, 16)]

    for ell in (3, 4):
        for d in product(range(4), repeat=ell):
            for s in (1, 2, 5):
                det = 0
                for perm in permutations(range(ell)):
                    inv = sum(a > b for a, b in combinations(perm, 2))
                    det += (-1)**inv * prod(d[i] if i == j else -s
                                            for i, j in enumerate(perm))
                lambdas = [di+s for di in d]
                rank_one = prod(lambdas)*(1-sum(Rat(s, a) for a in lambdas))
                formula = prod(d) - s*s*sum(prod(c) for c in combinations(d, ell-2))
                formula -= 2*s**3*(1 if ell == 3 else sum(d))
                if ell == 4:
                    formula -= 3*s**4
                assert det == rank_one == formula

    def graph_check(q, sizes, blocks, hall=False):
        # Rows are local target indices, independently checked in both directions.
        ell = len(sizes)
        offsets = [sum(sizes[:i]) for i in range(ell)]
        graph = [set() for _ in range(sum(sizes))]
        deg = {}
        for i, j in product(range(ell), repeat=2):
            rows = blocks[i, j]
            assert len(rows) == sizes[i]
            t = len(rows[0])
            deg[i, j] = t
            columns = [0]*sizes[j]
            for x, row in enumerate(rows):
                assert len(row) == len(set(row)) == t
                for y in row:
                    assert 0 <= y < sizes[j]
                    columns[y] += 1
                    graph[offsets[i]+x].add(offsets[j]+y)
            assert len(set(columns)) == 1
            if hall and i != j:
                assert sizes[i] == sizes[j]
                width = sizes[i]
                for row in rows:
                    assert any({(y+d) % width for d in range(t)} == row for y in row)
                if width <= 13:
                    for mask in range(1, 1 << width):
                        out = set().union(*(row for x, row in enumerate(rows)
                                            if mask & (1 << x)))
                        assert len(out) >= min(width, mask.bit_count()+t-1)
        for i, j in combinations(range(ell), 2):
            assert sizes[i]*deg[i, j] == sizes[j]*deg[j, i]
            assert q*deg[i, j] > sizes[j]
        for x in range(len(graph)):
            reach = {x}
            for _ in range(q):
                reach = set().union(*(graph[y] for y in reach))
                assert x not in reach
        return graph, deg

    def steps(m, lo, hi):
        return [{(x+d) % m for d in range(lo, hi+1)} for x in range(m)]

    # Sharp equal-size two, three and four-color families and their strict mates.
    n_graphs = 0
    for ell, w, u in product((2, 3, 4), (1, 2, 3), (1, 2)):
        q = ell*w+1
        m = q*u + (ell-1)*w + 1
        for cut in (0, 1):
            blocks = {}
            for i, j in product(range(ell), repeat=2):
                if i == j:
                    blocks[i, j] = steps(m, 1, u - cut*(i == 0))
                else:
                    blocks[i, j] = steps(m, int(i > j), u+int(i > j))
            graph, deg = graph_check(q, [m]*ell, blocks, True)
            n_graphs += 1
            assert q*(u+1)-m == w
            val = sum(Rat(w, q*(u+1-deg[i, i])-1) for i in range(ell))
            assert val < 1 if cut else val == 1
            if ell == 2 and not cut:
                # Exact Q3 on the affine line through an internal step and a
                # two-cross-step product, including possible signed coefficients.
                for start in ({0}, {0} | blocks[0, 0][0]):
                    probs = []
                    for word in ((0, 0), (0, 1, 0)):
                        weights = {x: Rat(1, len(start)) for x in start}
                        for i, j in zip(word, word[1:]):
                            nxt = {}
                            for x, amount in weights.items():
                                for y in blocks[i, j][x]:
                                    nxt[y] = nxt.get(y, 0) + amount/deg[i, j]
                            weights = nxt
                        probs.append([weights.get(y, 0) for y in range(m)])
                    f, g = probs
                    diff = [x-y for x, y in zip(f, g)]
                    norm = sum(z*z for z in diff)
                    coeff = -sum(x*z for x, z in zip(g, diff))/norm
                    mix = [x + coeff*z for x, z in zip(g, diff)]
                    assert sum(mix) == 1 and mix[0] == 0
                    assert sum(x*z for x, z in zip(mix, diff)) == 0
                    gram = [[m*sum(x*y for x, y in zip(a, b))-1 for b in probs]
                            for a in probs]
                    c = (coeff, 1-coeff)
                    eta = sum(c[i]*c[j]*gram[i][j] for i, j in product(range(2), repeat=2))
                    assert 1+eta == m*sum(x*x for x in mix)
                    support = sum(x != 0 for x in mix)
                    assert Rat(m, 1+eta) <= support <= m-1
                    assert Rat(m, 1+eta) >= len(start)
                if m <= 13:
                    pairs = [({v for v in graph[y] if v < m}
                              | {v for z0 in graph[y] for v in graph[z0] if v < m})
                             for y in range(m)]
                    for x in range(m):
                        best = m
                        for mask in range(1 << m):
                            if not mask & (1 << x):
                                continue
                            subset = {y for y in range(m) if mask & (1 << y)}
                            targets = set().union(*(pairs[y] for y in subset))
                            if x not in targets:
                                best = min(best, len(targets-subset))
                        assert best == 2*u+1 and 1+u+(q//2)*best == m

    for q, u in product((5, 7, 11), (2, 3)):
        m = q*(u+1)-1
        blocks = {(0, 0): steps(m, 1, u-1), (1, 1): steps(2*m, 1, 2*u-1)}
        blocks[0, 1] = [{(2*i+t) % (2*m) for t in range(2*u+2)} for i in range(m)]
        blocks[1, 0] = [{(x//2+x%2+t) % m for t in range(1, u+2)} for x in range(2*m)]
        graph, deg = graph_check(q, [m, 2*m], blocks)
        n_graphs += 1
        for i, size in enumerate((m, 2*m)):
            t = deg[1-i, i]
            for x in range(size):
                cross = set().union(*(blocks[1-i, i][y] for y in blocks[i, 1-i][x]))
                lo, hi = ((1, 2*u+2) if not i else (2+x%2, 4*u+3+x%2))
                assert {(z-x) % size for z in cross} == set(range(lo, hi+1))
                ret = set(cross) | blocks[i, i][x]
                assert {(x+y) % size for y in range(1, 2*t)} <= ret
            assert size-1-q*deg[i, i] >= q*t-size > 0
    print("Q1-Q21: Gram, rooted boundaries, rectangular and complete-heavy checks,"
          " determinant, P71 loss and thresholds OK,", n_graphs, "graphs")

    # Q22–Q23 incidence lemma. Only the two composable blocks are tested
    # here, not the existence of an endpoint triangle with these blocks.
    saturated = 0
    for m, t in ((6, 2), (8, 3)):
        rows = steps(m, 0, t-1)
        cols = [{x for x, row in enumerate(rows) if y in row} for y in range(m)]
        for mask in range(1, 1 << m):
            common = set.intersection(*(row for x, row in enumerate(rows)
                                        if mask & (1 << x)))
            if common:
                assert len(common) + mask.bit_count() <= t+1
        for perm in permutations(range(m)):
            nxt = [rows[j] for j in perm]
            if any(len(set.union(*(nxt[y] for y in row))) != 2*t-1
                   for row in rows):
                continue
            saturated += 1
            for y, z0 in product(range(m), repeat=2):
                assert len(cols[y] & cols[z0]) == len(nxt[y] & nxt[z0])
    assert saturated > 0
    print("Q22-Q23: saturated composable block pairs with exact Gram identity", saturated)
def verify_walk_certificates():
    """C1-C10. All loads, support bounds and separating witnesses are exact."""
    from fractions import Fraction as Rat

    def transpose(out):
        inc = [[] for _ in out]
        for x, row in enumerate(out):
            for y in row:
                inc[y].append(x)
        return inc

    def profiles(rows, q):
        powers = [[1] * len(rows)]
        for _ in range(1, q):
            prev = powers[-1]
            powers.append([sum(prev[y] for y in row) for row in rows])
        return list(zip(*powers))

    def scores(rows, law, q):
        return [law[x] + q * sum(law[y] for y in row)
                for x, row in enumerate(rows)]

    def covariances(inc, backward, p, q, strict):
        # Check the compressed load via b_y, its group means and its
        # centered quadratic form, which is evaluated as a sum of squares.
        by_type, groups = {}, {}
        for x, key in enumerate(backward):
            assert by_type.setdefault(key, p[x]) == p[x]
        direct = scores(inc, p, q)
        for y, row in enumerate(inc):
            b = {backward[y]: 1}
            for x in row:
                key = backward[x]
                b[key] = b.get(key, 0) + q
            val = sum(c * by_type[key] for key, c in b.items())
            assert direct[y] == val
            groups.setdefault(len(row), []).append(val)
        mass = sum(p)
        for values in groups.values():
            m = len(values)
            total = sum(values)
            spread = m * sum(x*x for x in values) - total*total
            budget = mass*m - total
            assert 0 <= (m*max(values)-total)**2 <= (m-1)*spread
            if strict:
                assert budget > 0 and (m-1)*spread < budget**2
            else:
                assert budget == spread == 0
        return groups

    def short_returns(out, q):
        masks = [sum(1 << y for y in row) for row in out]
        reach = [0] * len(out)
        for _ in range(q-1):
            old = reach
            reach = masks.copy()
            for x, row in enumerate(out):
                for y in row:
                    reach[x] |= old[y]
        for x, row in enumerate(out):
            assert x not in row
            assert all((reach[y] >> x) & 1 == 0 for y in row)
        return reach

    def discrete_prime(out, inc):
        # Direct two-sided refinement and arbitrary pair module closure.
        n = len(out)
        colors = [0] * n
        for _ in range(n):
            table = {}
            nxt = []
            for x in range(n):
                key = (colors[x], tuple(sorted(colors[y] for y in out[x])),
                       tuple(sorted(colors[y] for y in inc[x])))
                nxt.append(table.setdefault(key, len(table)))
            colors = nxt
            if len(table) == n:
                break
        assert len(table) == n
        mask = [sum(1 << y for y in row) for row in out]
        rev = [sum(1 << y for y in row) for row in inc]
        all_bits = (1 << n) - 1
        for x in range(n):
            prev = (1 << x) - 1
            dif = [(mask[x] ^ mask[y]) | (rev[x] ^ rev[y]) for y in range(n)]
            # A forced smaller vertex invokes an already closed pair.
            for y in range(x+1, n):
                todo, seen = 1 << y, (1 << x) | (1 << y)
                while todo and not seen & prev and seen != all_bits:
                    bit = todo & -todo
                    more = dif[bit.bit_length()-1] & ~seen
                    seen |= more
                    todo = (todo ^ bit) | more
                assert seen == all_bits or seen & prev

    def separator(out, prof, q, w):
        # Even the larger class of arbitrary laws constant on each
        # opposite profile loses to this (unnormalized) column strategy.
        total = sum(w)
        gaps = {}
        for key, val in zip(prof, scores(out, w, q)):
            gaps[key] = gaps.get(key, 0) + val - total
        assert min(gaps.values()) > 0

    def equality(q):
        g = q + 1
        # Outer singleton chain 0,...,g-2 then the inserted cycle.
        inserted = list(range(g-1, 2*g-1))
        out = [[x+1] for x in range(g-2)] + [inserted]
        out.extend([[0, inserted[(i+1) % g]] for i in range(g)])
        inc = transpose(out)
        short_returns(out, q)
        p = [g] * (g-1) + [1] * g
        assert sum(p) == g*g
        assert set(scores(out, p, q)) == set(scores(inc, p, q)) == {g*g}
        for x, deg in enumerate(map(len, out)):
            h = Rat((deg-1)*(deg-g), 2-g)
            assert h == int(x in inserted)
            assert (1-h)**2/g + h*h/(g*g) == Rat(p[x], g*g)
        covariances(inc, profiles(inc, q), p, q, False)

    def family(q, t, extra):
        s = 10*q
        n = s+t
        out = [[x+1] for x in range(n-1)] + [[]]
        for x in range(s, n):
            out[x].append(0)
        if extra:
            for x in range(s):
                out[x].append(x+2)
        inc = transpose(out)
        assert all((x+1) % n in row for x, row in enumerate(out))
        assert 0 in out[s] and 0 in out[s+1]
        assert len(inc[0]) == t and len(out[0]) != t and 1+q*t > n
        assert len(set(map(len, inc))) > 1 and len(set(map(len, out))) > 1
        discrete_prime(out, inc)
        reach = short_returns(out, q)
        # Score on the prefix for the P79 upper game with full reach.
        lost = [0] * n
        for mask in reach[:s]:
            while mask:
                bit = mask & -mask
                lost[bit.bit_length()-1] += 1
                mask -= bit
        assert max(lost) <= 4*(q-1) and q*(s-4*(q-1)-1) > s
        assert min(int(x < s)+q*(s-lost[x]-int(x < s))
                   for x in range(n)) > s
        fw, bw = profiles(out, q), profiles(inc, q)
        if not extra:
            p = [(2-a[1])**2 for a in fw]
            assert sum(p) == s+1 and max(scores(inc, p, q)) == q+1
            pos = [n*v+1 for v in p]
            assert min(pos) > 0 and max(scores(inc, pos, q)) < sum(pos)
            assert set(bw[q-1:]) == {(1,) * q}
            z = Rat(q*t, n-q+1)
            assert z > q-1 and (1+z)/q > 1
            # Integer clearing of w_0=1, w_1=(z-1)/q, other
            # w_j=z/q through j=q-1.
            w = [q*(n-q+1), q*t-(n-q+1)] + [q*t]*(q-2) + [0]*(n-q)
            assert min(w) >= 0
            separator(out, bw, q, w)
        else:
            p = [int(a[1] == 2) for a in bw]
            assert sum(p) == s and all(p[2:s+2])
            groups = covariances(inc, bw, p, q, True)
            assert groups[2] == [1, 1+q]+[1+2*q]*(s-2)
            assert groups[t] == [2*q] and sum(groups[1]) == max(groups[1]) == q
            assert sum((a-1-2*q)**2 for a in groups[2]) == 5*q*q
            covariances(inc, bw, [n*v+1 for v in p], q, True)
            assert set(fw[:n-q+1]) == {tuple(2**j for j in range(q))}
            assert q*(t-q+1) > n-q+1
            separator(out, fw, q, [1]+[0]*(n-1))

    for q in range(2, 33):
        equality(q)
    count = 0
    for q in range(2, 9):
        for t in (10*q*q, 10*q*q+q+1):
            for extra in (False, True):
                family(q, t, extra)
                count += 1
    print("C1-C10: 31 nonuniform positive boundaries,", count,
          "strong prime separations with exact opposite-profile witnesses")
def verify_walk_depth():
    """C11-C12. Degree-only controls for both orientations."""
    def incidences(out, q, s):
        n = len(out)
        inc = [[] for _ in out]
        assert all((i+1) % n in row for i, row in enumerate(out))
        for x, row in enumerate(out):
            for y in row:
                assert (y == 0 and x >= s) or (x < y and (x == 0 or y-x <= 2))
                inc[y].append(x)
        assert max(out[0]) + 2*(q-1) < s
        return inc

    for q in range(3, 9):
        s = 10*q
        t = q*s
        n = s+t
        out = [[x+1] for x in range(n-1)] + [[]]
        for i in range(n):
            out[i].append(i+2 if i < s else 0)
        out[0].append(3)
        inc = incidences(out, q, s)
        assert list(map(len, out)) == [3]+[2]*(n-2)+[1]
        two = [sum(len(out[y]) for y in row) for row in out]
        assert two == [6]+[4]*(s-1)+[5]*(t-2)+[4, 3]
        p = [(5-x)**2 for x in two]
        loads = [p[y]+q*sum(p[x] for x in row) for y, row in enumerate(inc)]
        assert max(loads) == loads[0] == 1+5*q < sum(p) == s+5
        assert q*(t-1) > n-2

        length = 16*q*q
        s = 2*length
        t = q*s
        n = s+t
        out = [[x+1] for x in range(n-1)] + [[]]
        for i in range(s, n):
            out[i].append(0)
        out[0].extend(range(2, length+1))
        for i in range(length-1, n-2):
            out[i].append(i+2)
        inc = incidences(out, q, s)
        assert list(map(len, inc)) == [t, 1]+[2]*(n-2)
        two = [sum(len(inc[y]) for y in row) for row in inc]
        assert min(two[1:length+1]) >= t and set(two[length+1:]) == {4}
        p = [int(len(row) != t and a >= t) for row, a in zip(inc, two)]
        assert sum(p) == length
        loads = [p[y]+q*sum(p[x] for x in row) for y, row in enumerate(inc)]
        assert loads[:2] == [0, 1] and max(loads) <= 1+2*q
        assert sum(x != 0 for x in loads[2:]) <= length+1
        vals = loads[2:]
        total = sum(vals)
        spread = (n-2)*sum(x*x for x in vals) - total*total
        assert (n-3)*spread < ((n-2)*length - total)**2 and total < (n-2)*length
        assert (4*q+1)**2 >= length+1 and (1+2*q)*(4*q+2) < length
        assert q*t > 2*(n-2) and (n-2)+q*t*(q-2) > q*(n-2)
    print("C11-C12: 12 strict length-two controls against degree-only laws")


def verify_transfer():
    """D13-D15. Recompute the twin mask on each individual lifted graph."""
    def reverse(rows):
        inc = [set() for _ in rows]
        for i, row in enumerate(rows):
            for j in row:
                inc[j].add(i)
        return inc

    def visibility(rows, inc, q):
        def ball(adj, x, t):
            seen, layer = {x}, {x}
            for _ in range(t):
                layer = set().union(*(adj[v] for v in layer)) - seen
                seen.update(layer)
            return seen
        mask = []
        for i, row in enumerate(rows):
            b = ball(rows, i, (q+1)//2) | ball(inc, i, q//2)
            b.update(set().union(*(inc[j] for j in row)))
            b.update(set().union(*(rows[j] for j in inc[i])))
            mask.append(b)
        return mask

    count = 0
    for q in range(2, 12):
        k, m = 3, 3*q+1
        for alternative in range(3):
            n = (q+1, 2*q+3, 2*q+5)[alternative]
            H = [{(x+1) % n} for x in range(n)]
            if alternative == 2:
                H[1].add(3)
                H[-1] = {0, 1}
            for x in range(n):
                ends = {x}
                for _ in range(q):
                    ends = set().union(*(H[v] for v in ends))
                    assert x not in ends
            inc = reverse(H)
            B = visibility(H, inc, q)
            if not alternative:
                assert all(len(row) == n for row in B)
                assert all(1+q*len(row) == n for row in H+inc)
            G = []
            cells = [set(range(i*m, (i+1)*m)) for i in range(n)]
            for x in range(n*m):
                i, a = divmod(x, m)
                row = {i*m+(a+s) % m for s in range(1, k+1)}
                for j in H[i]:
                    row |= cells[j] - {j*m+a}
                G.append(row)
            G[0].remove(m+1)
            gin = reverse(G)
            lifted = visibility(G, gin, q)
            assert any(len(b) != len(c) for b, c in zip(G, gin))
            assert min(map(len, G)) == k+m-2
            assert n*m-q*min(map(len, G)) == m*(n-q-1)+1+2*q
            assert all(len(set(map(len, rows))) > 1 for rows in (G, gin))
            assert min(map(len, gin)) >= k
            for x, row in enumerate(G):
                i = x//m
                assert all(G[y] & row for y in row)
                assert lifted[x] == set().union(*(cells[j] for j in B[i]))
                for j, cell in enumerate(cells):
                    base = int(i == j)+q*int(j in H[i])
                    col = int(i == j)+q*int(j in inc[i])
                    assert (m-2)*base <= int(i == j)+q*len(row & cell) <= m*base
                    assert int(i == j)+q*len(gin[x] & cell) <= m*col
            count += 1
    print("D13-D15: actual twin masks, column and row comparisons", count)


def verify_shell_incidence():
    """B10-B12. Small exact graph exercises with nonzero cross-shell returns.

    The center feeds the first class of a cycle of length divisible by k.
    At each depth all cycle vertices can also exit to a unit-mass path.
    """
    count = 0
    for q in (36, 49, 60, 83):
        ell, u = q//2, q//4
        v = q-ell-u
        gamma = F(1, 2)
        lam = 2*gamma*(1-(1-1/(gamma*q))**u)
        mu = gamma*(1-(1-1/(gamma*q))**v)
        for k in (3, 4, 5):
            n = k*(q//k+1)
            nodes = set(range(n+k+1))
            path = list(range(n, n+k+1))
            G = [{(x+1) % n, path[x % k+1]} for x in range(n)]
            G.extend([{x+1} if x < path[-1] else set() for x in path])
            root = len(G)
            G.append({path[0]} | set(range(0, n, k)))
            weights = [F(1, n)]*n+[F(1)]*len(path)+[F(0)]

            def mass(s):
                return sum((weights[x] for x in s), F(0))

            def ball(x, allowed, depth):
                seen, layer = {x}, {x}
                for _ in range(depth):
                    layer = (set().union(*(G[y] for y in layer)) & allowed)-seen
                    seen |= layer
                    if not layer:
                        break
                return seen-{x}

            assert n > q and all(y < n or y in path for x in nodes for y in G[x])
            for x in range(n):
                assert G[x] & set(range(n)) == {(x+1) % n}
            for x in path:
                assert all(y > x for y in G[x])
            balls = [ball(root, nodes, i) for i in range(k+2)]
            assert balls[-1] == nodes
            assert all(weights[x]+q*mass(G[x]) >= q for x in balls[-2] | {root})
            prev_A = prev_J = prev_R = F(0)
            for i in range(1, k+1):
                P = balls[i-1]
                E = balls[max(0, i-2)]
                T, L = P-E, balls[i]-P
                Z, V, X = mass(T), mass(L), mass(P)
                d = q*(1-mass(balls[i+1]-balls[i]))
                p = max(V-1, F(0))
                c = X/q
                C = 1-c/mu
                assert C > 0
                R = J = A = F(0)
                for start in L:
                    reach = ball(start, balls[i], ell)
                    R += 2*weights[start]*mass(reach & P)
                    J += 2*weights[start]*mass(reach & T)
                    if reach & E:
                        A += weights[start]
                        assert mass(ball(start, balls[i], q-u) & T) >= C
                assert gamma*V*d <= V*V+R and gamma*(V-A)*d <= V*V+J
                assert R/q <= 2*c*c/gamma+2*c*p
                assert J <= 2*(Z*Z+prev_R)/(gamma*q)+2*Z*p
                assert C*A <= (Z*Z+prev_R)/(lam*q)+Z*p
                assert (C-prev_A)*A <= (Z*Z+prev_J)/(lam*q)+Z*p
                assert J <= 2*V*prev_A+2*(Z*Z+prev_J)/(gamma*q)+2*Z*p
                prev_A, prev_R, prev_J = A, R, J
                count += 1
            assert A > 0 and R > J > 0
    print("B10-B12: cross-shell incidence checks", count)



def verify_interval_obstruction():
    from itertools import combinations

    checks = 0
    for m in range(6, 17):
        for t in range(2, (m+1)//3+1):
            assert m > 3*t-2
            arc = [{(x+j) % m for j in range(t)} for x in range(m)]
            assert all(sum({i, (i+1) % m} <= a for a in arc) == t-1 for i in range(m))
            for subset in combinations(range(m), t):
                row = set(subset)
                pairs = sum((x+1) % m in row for x in row)
                assert pairs <= t-1 and (pairs == t-1) == (row in arc)
                parts = [arc[x] for x in row]
                union = set.union(*parts)
                if len(union) == 2*t-1:
                    assert row in arc
                    common = set.intersection(*parts)
                    assert len(common) == 1
                    for z in arc:
                        if z <= union:
                            assert common <= z
                            checks += 1
    print("Q24: intervals forced to contain the common point", checks)



def verify_ratios():
    """Q25-Q27 are a conditional construction. Test only formal counts."""
    count = 0
    for q in range(3, 37):
        p = q-1
        assert q*(p-1) == p*p-1
        # Forward and backward outer neighbors at the commutator block.
        for sign in (1, -1):
            def outer(x):
                return {(x+sign*s) % (p*p) for s in range(1, p)}
            assert not outer(0) & outer(p-1)
            for i in range(p):
                assert {v % p for v in outer(i)} == set(range(p))-{i}
        for ell in range(2, p+1):
            for z in ([1]*ell, [ell-i for i in range(ell)],
                      [3+i % 4 for i in range(ell-1)]+[3]):
                for f in (5, 6):
                    # No claim that a free graph has these formal input degrees.
                    n, d = q*5*z[-1], f*z[-1]
                    sigma = 1+q*d-n
                    K = q*q+sigma+1
                    a, D = (q*K+1)*n, K*n+d
                    assert 1+q*D == a+sigma and a > q*q+sigma
                    e = [1]*(ell-1)+[p-ell+1]
                    b = [e[-1]*a*v//z[-1] for v in z[:-1]]+[a]
                    assert all(x == a or x-a > sigma+1 for x in b)
                    c = q*(max(b)+p*p*a+2)+1
                    assert c > max(max(b), q*(p*p*a+1)) and c % q == 1
                    deg = [(c*v-1)//q-i for i, v in enumerate(b[:-1], 1)]
                    tau = [c*v-1-q*r for v, r in zip(b, deg)]
                    deg.append(c*D+(c-1)//q)
                    assert deg[0] != deg[-1] and all(0 <= t < q*q for t in tau)
                    assert 1+q*deg[-1] == c*(a+sigma)
                    sizes = [p*x*c*v for x, v in zip(e, b)]
                    assert all(m*z[-1] == sizes[-1]*w for m, w in zip(sizes, z))
                    totals = [deg[i]-(c-1)*b[i] for i in range(ell)]
                    assert len(set(totals)) == ell and max(totals) == totals[-1]
                    u = F(c-q, p*c)
                    laws, limits = [], []
                    for i in range(ell):
                        diag = deg[i]+(e[i]-1)*(c-1)*b[i]
                        assert u == F(q*e[i]*(c-1)*b[i], sizes[i])-1 > 0
                        actual = u+1-F(1+q*diag, sizes[i])
                        shift = F(tau[i], p*c*b[i]) if i < ell-1 else -F(sigma, p*a)
                        assert actual*e[i] == 1-F(q, p*c)+shift
                        limit = (1-F(sigma, p*a) if i == ell-1 else F(1))/e[i]
                        assert (1-F(q, c))*limit <= actual <= limit
                        limits.append(1/limit)
                        laws.append(u/actual)
                    assert p+F(1, p*a) < sum(limits) == p+F(e[-1]*sigma, p*a-sigma) < p+1
                    assert sum(laws)-min(laws) < 1 < sum(laws)
                    count += 1
    print("Q25-Q27: formal proportion and principal-game tests", count)



def main():
    if not __debug__:
        raise RuntimeError("Assertions are required")
    verify_bare_constants()
    verify_shell_incidence()
    verify_convolution()
    verify_star_and_errors()
    verify_dnn()
    verify_dnn_gap()
    verify_transfer()
    verify_quotient()
    verify_interval_obstruction()
    verify_ratios()
    verify_walk_certificates()
    verify_walk_depth()
    print("DATG 99: all exact checks passed")


if __name__ == "__main__":
    main()
