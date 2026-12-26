"""Exact finite checks for Pillar 82. Run from the repository root with -B -W error.

No numerical logs are evaluated. Multiplicative coordinates, conditional counts
and rational inequalities witness the analytic formulas proved in report.md.
"""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import ast
import sys


def transpose(out):
    rev = [[] for _ in out]
    for x, row in enumerate(out):
        for y in row:
            rev[y].append(x)
    return rev


def reachable(out):
    done, todo = {0}, [0]
    while todo:
        for y in out[todo.pop()]:
            if y not in done:
                done.add(y)
                todo.append(y)
    return len(done) == len(out)


def avg(xs):
    return F(sum(xs), len(xs))


def passive(out, f):
    return [avg([f[y] for y in row]) for row in out]


def push(out, u):
    result = [F(0)] * len(out)
    for x, row in enumerate(out):
        if u[x]:
            a = F(u[x], len(row))
            for y in row:
                result[y] += a
    return result


def solve(matrix, values):
    n = len(values)
    table = [list(map(F, row)) + [F(v)] for row, v in zip(matrix, values)]
    for i in range(n):
        pivot = next(j for j in range(i, n) if table[j][i])
        table[i], table[pivot] = table[pivot], table[i]
        lead = table[i][i]
        table[i] = [x / lead for x in table[i]]
        for j in range(n):
            if j != i and table[j][i]:
                a = table[j][i]
                table[j] = [x - a*y for x, y in zip(table[j], table[i])]
    return [row[-1] for row in table]


def prime_closures(out, rev):
    """Close each pair under outside distinguishers. Earlier pairs may be reused."""
    n = len(out)
    keys = [sum(1 << i for i in row) for row in out]
    inverse = [sum(1 << i for i in row) for row in rev]
    full = (1 << n) - 1
    for x in range(n):
        diff = [(keys[x] ^ keys[y]) | (inverse[x] ^ inverse[y]) for y in range(n)]
        for y in range(x+1, n):
            seen = (1 << x) | (1 << y)
            todo = 1 << y
            earlier = ((1 << y) - 1) ^ (1 << x)
            while todo and seen != full and not (seen & earlier):
                bit = todo & -todo
                extra = diff[bit.bit_length()-1] & ~seen
                todo = (todo ^ bit) | extra
                seen |= extra
            assert seen == full or seen & earlier
    return n*(n-1)//2


def marker_parameters(q, h, r, delta):
    g, m = q+1, q*h+1
    d, size = m+h, g*m
    ell = 2*m - int(r == 2*m)
    assert size-1 == q*d and m-1 == q*h
    assert q*ell > size and ell > d
    assert F(ell, d) > F(size, size-1)
    assert min(F(2*m, d+1), F(d+2*m, 2*m)) > F(size, size-1)
    assert (F(d+r, d) <= F(q, q-1)) == (r == 1)
    assert 1 + q*(d+r*ell) > size*(1+r)
    assert 1 + q*delta < size*r
    # Explicit strict supervector for (26) at a failing trial.
    if r == 2*m:
        assert F(d, d+r) < F(3, 7)
        assert F(d+F(r, 16), d+r) < F(q-1, q)
        assert F(1, 64) < F(q-1, 16*q)
    return g, m, d, size, ell


def marker_graph(q, h, r, delta):
    g, m, d, size, ell = marker_parameters(q, h, r, delta)
    n = size*(1+r)
    blocks = [list(range(i*m, (i+1)*m)) for i in range(g)]
    out = []
    for x in range(size):
        i, a = divmod(x, m)
        out.append([i*m + (a+j) % m for j in range(1, h+1)]
                   + blocks[(i+1) % g] + list(range(size+x*r, size+x*r+r)))
    for x in range(size):
        i = x // m
        targets = blocks[(i+1) % g] + blocks[(i+2) % g]
        for label in range(r):
            row = targets[:] if r == 1 else targets[:label] + targets[label+1:]
            if delta:
                row.append(size + ((x+m) % size)*r + label)
            out.append(row)
    rev = transpose(out)
    assert reachable(out) and reachable(rev)
    # Phase advance 0 or 1. A closed zero-advance walk stays inside one old interval.
    phase = [x//m for x in range(size)] + [
        ((x-size)//r//m+1) % g for x in range(size, n)]
    for x, row in enumerate(out):
        assert len(row) == len(set(row)) and x not in row
        for y in row:
            step = (phase[y] - phase[x]) % g
            assert step <= 1
            if step == 0:
                assert y < size
                if x < size:
                    assert 1 <= (y-x) % m <= h
        old_row = sum(y < size for y in row)
        old_col = sum(y < size for y in rev[x])
        assert old_row == (d if x < size else ell)
        assert old_col == (d if x < size else 1)
        assert len(row) == (d+r if x < size else ell+delta)
        assert len(rev[x]) == (d+r*ell if x < size else 1+delta)
        score, load = (x < size)+q*old_row, (x < size)+q*old_col
        if x < size:
            assert score == load == size
        else:
            assert load < size < score
        if r > 1:
            # b_x(t)=(1/64)^(score-size), z=(1,1/16) on the two types.
            mean_z = F(old_row + F(len(row)-old_row, 16), len(row))
            assert mean_z < F(q-1, q) * (1 if x < size else F(1, 16)) * 64**(score-size)
    assert all(((i+1) % g)*m in out[i*m] for i in range(g))
    assert len(rev[size]) != len(out[size])
    assert len(set(map(len, out))) == len(set(map(len, rev))) == 2
    # Check the complete signatures used by the module argument.
    assert all(set(blocks[(i+1) % g]) <= set(out[x]) and
               not set(blocks[i-1]).intersection(out[x])
               for i in range(g) for x in blocks[i])
    for x in range(size):
        seen = set()
        for z in range(size+x*r, size+(x+1)*r):
            assert [v for v in rev[z] if v < size] == [x]
            seen.add(tuple(v for v in out[z] if v < size))
        assert len(seen) == r
    pairs = prime_closures(out, rev) if n <= 500 else 0
    # (E2), direct check of possible fresh intermediate rows.
    prefix = {0}
    for _ in range(q-1):
        prefix |= {v for x in prefix for v in out[x]}
    for v in prefix:
        assert 0 not in out[v]
        assert sum(y < m for y in out[v]) == h*(v < m)
        assert v >= m or not set(out[v]).intersection(blocks[2])
    # The unrestricted channel can use the uniform off-diagonal old response.
    # Both active channels preserve pi. The entropy ratio is exactly q.
    assert (size-1) == q*d
    active = F(1, size*d)
    assert all(active*sum(v < size for v in rev[y]) == F(1, size) for y in range(size))
    assert F(d+r, d) == F(1, d)/F(1, d+r)
    # Every step of the stopped process against the exact primal witness.
    c = F(q*ell, size)
    penalty = F(delta, ell+delta)
    cost = [F(1)]*size + [c]*(n-size)
    H = cost[:]
    stopped = [F(1, n)]*size + [F(0)]*(n-size)
    alive = [F(0)]*size + [F(1, n)]*(n-size)
    for t in range(q+2):
        s = F(r, 1+r) * penalty**t
        p = [a+b for a, b in zip(stopped, alive)]
        assert p == [(1-s)/size]*size + [s/(size*r)]*(n-size)
        expected = 1 + s*(c-1)
        assert avg(H) == expected
        assert (expected == 1) == (t > 0 and not delta)
        # Count-based aggregation of rows of the actual incidence matrix.
        old, marker = p[0], p[-1]
        assert old+q*(d*old+r*ell*marker) == expected
        assert marker+q*(old+delta*marker) < 1
        if t == 0 or t == q:
            assert max(mfg_score(q, rev, p)) == expected
        if t == q+1:
            break
        if t == 0 or n < 600:
            H = [min(a, b) for a, b in zip(cost, passive(out, H))]
            moving = push(out, alive)
            for x in range(size):
                stopped[x] += moving[x]
                moving[x] = F(0)
            alive = moving
        else:
            # The equitable two-type reduction, already checked vertex by vertex.
            H = [F(1)]*size + [min(c, (ell + delta*H[-1])/(ell+delta))]*(n-size)
            stopped = [old + r*ell*marker/(ell+delta)]*size + [F(0)]*(n-size)
            alive = [F(0)]*size + [penalty*marker]*(n-size)
    return pairs, n


def check_markers():
    cases = pairs = largest = params = 0
    for q in range(2, 51):
        for h in range(3, 16):
            for r, delta in product((1, 2*(q*h+1)), range(2)):
                marker_parameters(q, h, r, delta)
                params += 1
                if (h == 3 and q <= 6) or (h == 4 and q <= 4):
                    count, n = marker_graph(q, h, r, delta)
                    cases += 1
                    pairs += count
                    largest = max(largest, n)
    print("Separation:", cases, "graphs, max order", largest, "pair closures", pairs,
          "parameter tuples", params)


def mfg_score(q, out, w):
    return [w[i] + q * sum(w[j] for j in row) for i, row in enumerate(out)]


def mfg_push(rows, w):
    result = [F(0)] * len(rows)
    for i, row in enumerate(rows):
        assert sum(row.values()) == 1 and min(row.values()) >= 0
        for j, p in row.items():
            result[j] += w[i] * p
    return result


def mfg_graph(q, out):
    n = len(out)
    assert all(row and len(set(row)) == len(row) for row in out)
    for i in range(n):
        layer = {i}
        for _ in range(q):
            layer = {j for v in layer for j in out[v]}
            assert i not in layer
    reverse = [[] for _ in out]
    for i, row in enumerate(out):
        for j in row:
            reverse[j].append(i)
    for graph in (out, reverse):
        todo, seen = [0], {0}
        while todo:
            for j in graph[todo.pop()]:
                if j not in seen:
                    seen.add(j)
                    todo.append(j)
        assert len(seen) == n


def mfg_gap(q):
    length = q + 1
    n = length + 1
    out = [[(i + 1) % n] for i in range(n)]
    out[0].append(2)
    mfg_graph(q, out)

    def loads(p):
        assert min(p) >= 0 and sum(p) == 1
        return [p[j] + q * sum(p[i] for i in range(n) if j in out[i])
                for j in range(n)]

    for m in (F(0), F(1, 2 * n), F(1, n)):
        p = [(1 - m) / length] * n
        p[1] = m
        col = loads(p)
        assert col[2] == max(col) == 1 + (q - 1) * m
    m = F(1, 4 * length)
    c = (q + 1 - m) / length
    p = [m] * n
    for k in range(length):
        p[(k + 2) % n] = c / (q + 1) - F(q * m * (-q)**k, 1 - (-q)**length)
    assert min(p) > 0
    col = loads(p)
    assert col[1] < c < 1 and all(v == c for j, v in enumerate(col) if j != 1)


def mfg_lanes(q):
    g = 3 * q + 1
    n = 2 * g
    out = [[((i // g) ^ switch) * g + (i + step) % g
            for switch in range(2) for step in range(1, 3 + switch)]
           for i in range(n)]
    mfg_graph(q, out)
    sigma = [[F(i // g == lane, g) for i in range(n)] for lane in range(2)]
    active = F(1 + 2 * q, g)
    gap = F(q - 1, g)
    h = [[v - active for v in mfg_score(q, out, s)] for s in sigma]
    for lane in range(2):
        assert h[lane] == [gap * (i // g != lane) for i in range(n)]
    assert sum((u - v) * (a - b) for u, v, a, b in zip(*sigma, *h)) == -2 * gap
    for swap in range(2):
        policies = []
        for lane in range(2):
            target = lane ^ swap
            winners = [[j for j in row if h[target][j] == 0] for row in out]
            policy = [{j: F(1, len(group)) for j in group} for group in winners]
            assert mfg_push(policy, sigma[lane]) == sigma[target]
            policies.append(policy)
            for i, row in enumerate(out):
                assert min(h[target][j] for j in row) == 0
                assert set(policy[i]) == {j for j in row if j // g == target}
        residual = sum(sigma[lane][i] * p * h[lane ^ swap ^ 1][j]
                       for lane in range(2) for i, row in enumerate(policies[lane])
                       for j, p in row.items())
        assert residual == 2 * gap

    # Nonuniform inputs in the two attracting neighborhoods, (G15).
    for lane in range(2):
        w = list(sigma[lane])
        delta = F(1, 9 * g * g)
        w[lane * g] -= 2 * delta
        w[(1 - lane) * g + 1] += delta
        w[lane * g + 2] += delta
        b = [w[i] + w[g + i] for i in range(g)]
        eps = [v - F(1, g) for v in b]
        d = [F(0)] * g
        for i in range(1, g):
            d[i] = d[i - 1] - (eps[i] + eps[i - 1]) / 2
        assert all(d[i] - d[i - 1] == -(eps[i] + eps[i - 1]) / 2 for i in range(g))
        rows = []
        for i in range(n):
            u = i % g
            p = F(1, 2) + d[u] / b[u]
            row = {(1 - lane) * g + (u + 1) % g: p,
                   (1 - lane) * g + (u + 2) % g: 1 - p}
            assert 0 < p < 1 and set(row) <= set(out[i])
            assert all(h[1 - lane][j] == 0 for j in row)
            rows.append(row)
        assert mfg_push(rows, w) == sigma[1 - lane]

    # Soft solutions in exponential coordinates, (G12)-(G14).
    for swap, a, threshold in ((0, 2, F(3)), (1, 3, F(4, 3))):
        b = 5 - a
        k = F(b - a, 5)
        assert 2 * (1 + k) / (1 - k) == threshold
        for r in range(1, 25):
            assert (1 + k**(2*r+1)) / (2*r+1) > k * (1 + k**(2*r-1)) / (2*r-1)
        for z in (F(1, 3), F(2, 3), F(1), F(3, 2), F(3), F(7)):
            x = z * (a * z + b) / (a * z*z + 2*b*z + a)
            t = (z - 1) / (z + 1)
            y = 2*x - 1
            assert y == (1 - k) * t / (1 - k*t*t)
            w = [x*u + (1-x)*v for u, v in zip(*sigma)]
            score = mfg_score(q, out, w)
            assert score == [((1 + 2*q)*x + 3*q*(1-x)) / g] * g + [
                ((1 + 2*q)*(1-x) + 3*q*x) / g] * g
            assert score[0] - score[g] == -gap * y
            future = [z if i // g == swap else F(1) for i in range(n)]
            sums = [sum(future[j] for j in row) for row in out]
            rows = [{j: future[j] / sums[i] for j in row} for i, row in enumerate(out)]
            assert mfg_push(rows, w) == (w[g:] + w[:g] if swap else w)
            ratio = z * (b*z+a) / (a*z+b)
            assert ratio == z * sums[g] / sums[0]
            assert ratio == (1+t)*(1+k*t) / ((1-t)*(1-k*t))
            if y:
                u = (ratio - 1) / (ratio + 1)
                assert u / y > 0
                assert 2 * sum(u**(2*j+1) / (2*j+1) for j in range(12)) / y > threshold
            else:
                assert ratio == z == 1


def mfg_substitution(q):
    length = q + 1
    sizes = [q + 2] + [1 + (i % 3) for i in range(1, length)]
    blocks = []
    n = 0
    for size in sizes:
        blocks.append(list(range(n, n + size)))
        n += size
    internal = [[] for _ in range(n)]
    for i, block in enumerate(blocks):
        for j, x in enumerate(block):
            if not i or j + 1 < len(block):
                internal[x] = [block[(j + 1) % len(block)]]
    out = [internal[x] + blocks[(i+1) % length] for i, block in enumerate(blocks)
           for x in block]
    mfg_graph(q, out)
    w = [F(2*(x+1), n*(n+1)) for x in range(n)]
    z = [F(1 + (7*x+2) % 5, 1 + (x % 3)) for x in range(n)]
    full_cost = mfg_score(q, out, w)
    full_sum = [sum(z[y] for y in row) for row in out]
    full_policy = [{y: z[y] / full_sum[x] for y in row} for x, row in enumerate(out)]
    next_w = mfg_push(full_policy, w)
    r = [w[x] / full_sum[x] for x in range(n)]
    for i, block in enumerate(blocks):
        target = blocks[(i+1) % length]
        external = sum(z[y] for y in target)
        incoming = sum(r[y] for y in blocks[i-1])
        for x in block:
            assert full_cost[x] == w[x] + q * (sum(w[y] for y in internal[x])
                                                + sum(w[y] for y in target))
            assert full_sum[x] == external + sum(z[y] for y in internal[x])
            assert next_w[x] == z[x] * (incoming + sum(r[y] for y in block if x in internal[y]))
            peak = max(max(z[y] for y in target), max((z[y] for y in internal[x]), default=0))
            winners = {y for y in target if z[y] == peak} | {y for y in internal[x] if z[y] == peak}
            assert winners == {y for y in out[x] if z[y] == max(z[j] for j in out[x])}

    # Heterogeneous edgeless children, exact equilibrium at every temperature.
    out = [blocks[(i + 1) % length] for i, block in enumerate(blocks) for _ in block]
    mfg_graph(q, out)
    w = [F(1, length*len(block)) for block in blocks for _ in block]
    rows = [{j: F(1, len(group)) for j in group} for group in out]
    assert mfg_push(rows, w) == w
    f = [F(q, length) + F(1, length*size) for size in sizes]
    assert mfg_score(q, out, w) == [f[i] for i, group in enumerate(blocks) for _ in group]
    rate = sum(f) / length
    h = [F(0)]
    for value in f:
        h.append(h[-1] + rate - value)
    assert h[-1] == h[0]
    bias = [h[i] for i, group in enumerate(blocks) for _ in group]
    assert all({bias[j] for j in out[i]} == {rate + bias[i] - score}
               for i, score in enumerate(mfg_score(q, out, w)))


def check_mfg():
    for q in range(2, 13):
        mfg_gap(q)
        mfg_lanes(q)
        mfg_substitution(q)
    print("MFG: 11 cutoffs, 132 soft profiles, hard attraction, frozen gap and substitution passed")

def blind_graph(q, d, k):
    """Canonical labels P_a=a and Z_(a,t)=td+a inside each X layer."""
    b, g = d * d, q + 1
    n = 2 * b * g
    adj = []
    for x in range(n):
        i, a = divmod(x, 2 * b)
        nxt = ((i + 1) % g) * 2 * b
        if a >= b:
            targets = list(range(b)) + [b + (a - b + t) % b for t in range(d)]
        elif a < d:
            targets = ([(a + t) % d for t in range(k)]
                       + [a + t * d for t in range(1, d - k + 1)] + [b + a])
        else:
            targets = list(range(d)) + [b + a]
        adj.append({nxt + v for v in targets})
    back = [set() for _ in range(n)]
    for x, row in enumerate(adj):
        for y in row:
            back[y].add(x)
    return adj, back


def blind_reach(rows):
    seen, stack = {0}, [0]
    while stack:
        for y in rows[stack.pop()] - seen:
            seen.add(y)
            stack.append(y)
    return len(seen) == len(rows)


def blind_horizons(q, d, adj):
    # Integer bases for exp(theta*r_c), theta = +/- n log(2).
    # The common denominator 2**max_reward implements the negative sign.
    b, n = d * d, len(adj)
    rewards = [1 + q * len(row) for row in adj]
    rx, ry = min(rewards), max(rewards)
    assert (rx, ry) == (1 + q * (d + 1), 1 + q * (b + d))
    for ax, ay in ((1 << rx, 1 << ry), (1 << (ry - rx), 1)):
        weights = [ax if r == rx else ay for r in rewards]
        vals = [1] * n
        for t in range(1, 5):
            # Scale the entire t-step moment by (d+1)^(t-1).
            if t == 1:
                vals = weights[:]
            else:
                nxt = []
                for a, row in zip(weights, adj):
                    s, rem = divmod(sum(vals[y] for y in row) * (d + 1), len(row))
                    assert rem == 0
                    nxt.append(a * s)
                vals = nxt
            factor = (d * ax + ay) ** (t - 1)
            assert vals == [a * factor for a in weights]
    for extremum in (min, max):
        values = [0] * n
        for t in range(1, 6):
            values = [r + extremum(values[y] for y in row)
                      for r, row in zip(rewards, adj)]
            assert values == [r + (t - 1) * extremum(rx, ry) for r in rewards]


def blind_digits(q, adj):
    base, n = q + 1, len(adj)
    width = base ** n
    digits = [base ** j for j in range(n)]
    raw = 0
    for i in reversed(range(n)):
        raw = raw * width + digits[i] + q * sum(digits[j] for j in adj[i])
    obs = F(raw, sum(digits) * ((width ** n - 1) // (width - 1)))
    scaled = obs * sum(digits) * ((width ** n - 1) // (width - 1))
    assert scaled.denominator == 1
    packed = scaled.numerator
    for i, row in enumerate(adj):
        packed, block = divmod(packed, width)
        for j in range(n):
            block, digit = divmod(block, base)
            assert digit == (i == j) + q * (j in row)
        assert block == 0
    assert packed == 0


def check_blind():
    graphs = 0
    for q in range(2, 9):
        g = q + 1
        for d in range(3, 7):
            b, n = d * d, 2 * g * d * d
            columns, values, scalars = {}, [], []
            for k in range(1, d):
                adj, back = blind_graph(q, d, k)
                graphs += 1
                columns[k] = back
                assert blind_reach(adj) and blind_reach(back)
                primary = {x for x in range(n) if x % (2 * b) < d}
                val = F(1 + q * k, g * d)
                values.append(val)
                for x, (row, col) in enumerate(zip(adj, back)):
                    i, a = divmod(x, 2 * b)
                    assert all(y // (2 * b) == (i + 1) % g for y in row)
                    if a < d:
                        assert ((i + 1) % g) * 2 * b + a in row
                    visible = (sum(y % (2 * b) < b for y in row),
                               sum(y % (2 * b) >= b for y in row))
                    assert visible == ((d, 1) if a < b else (b, d))
                    tin = (2 * b - d + k if a < d else d + 1 if a >= b
                           else b + int(a // d <= d - k))
                    assert len(col) == tin
                    score = F((x in primary) + q * len(primary & row), g * d)
                    load = F((x in primary) + q * len(primary & col), g * d)
                    if a < d:
                        assert score == load == val
                    else:
                        assert load < val < score
                    if d <= a < b and tin == b + 1:
                        hits = [y for y in col if y % (2 * b) < b]
                        assert len(hits) == 1 and len(back[hits[0]]) == 2 * b - d + k
                assert max(map(len, back)) > max(map(len, adj))
                avg = F(sum(1 + q * len(row) for row in adj), n * n)
                s = max(F(1 + q * len(col), n) - avg for col in back)
                assert (n * (s + avg) - 1) / q - 2 * b + d == k
                scalars.append(s)
                blind_horizons(q, d, adj)
                if d == 3:
                    blind_digits(q, adj)
            assert values[-1] - values[0] == F(q * (d - 2), g * d)
            assert sorted(set(scalars)) == scalars
            depths = []
            for s in scalars:
                lo, hi, depth = 0, d - 2, 0
                while lo < hi:
                    mid = (lo + hi) // 2
                    if s <= (scalars[mid] + scalars[mid + 1]) / 2:
                        hi = mid
                    else:
                        lo = mid + 1
                    depth += 1
                assert scalars[lo] == s
                depths.append(depth)
            assert max(depths) == (d - 2).bit_length()
            # Matching full columns for both adversaries, in every layer.
            for i in range(g):
                start = 2 * b * i
                fixed = range(start + d, start + b - d)
                adaptive = [start + d] + list(range(start + 3 * d, start + b))
                assert len(fixed) == d * (d - 2)
                assert len(adaptive) == d * (d - 3) + 1
                assert all(columns[1][x] == columns[2][x] for x in fixed)
                assert all(columns[d - 2][x] == columns[d - 1][x] for x in adaptive)
                assert all(columns[1][x] == columns[d - 1][x]
                           for x in range(start + b, start + 2 * b))
            # Exhaust every possible fixed-probe transcript of private counts.
            fixed_size = d * (d - 2) + 1
            for used in range(fixed_size + 1):
                possible = [k for k in range(1, d) if used <= d * (d - k)
                            and fixed_size - used <= d * (k - 1)]
                assert len(possible) <= 1
            assert [k for k in range(1, d)
                    if d * (k - 1) >= d * (d - 3) + 1] == [d - 1]
    print("Blindness and optimal probes:", graphs, "graphs passed")


def no_negative_cycle(out, costs):
    n = len(out)
    dist = [0]*n
    for _ in range(n):
        new = dist[:]
        for i, row in enumerate(out):
            for j in row:
                new[j] = min(new[j], dist[i]+costs[i])
        if new == dist:
            return True
        dist = new
    return False


def check_response(q):
    # Children include a directed cycle, paths and a singleton. All global rows
    # have positive degree. The exit denominators are those of the full graph.
    g = q+1
    sizes = [g] + [1+(j % 3) for j in range(1, g)]
    blocks = []
    n = 0
    for c in sizes:
        blocks.append(list(range(n, n+c)))
        n += c
    children, out = [], []
    for i, block in enumerate(blocks):
        local = [[(x+1) % len(block)] if i == 0 or x+1 < len(block) else []
                 for x in range(len(block))]
        children.append(local)
        out.extend([[block[y] for y in row]+blocks[(i+1) % g] for row in local])
    mfg_graph(q, out)
    # Reverse engineer rational multipliers exp(theta r_x)=degree_x a_x.
    z = [F(3+(x*x % 7), 2+x % 4) for x in range(n)]
    rho = F(q+4, q+2)
    a = [rho*z[x]/sum(z[y] for y in row) for x, row in enumerate(out)]
    sums = [sum(z[x] for x in b) for b in blocks]
    responses = []
    for i, (block, child) in enumerate(zip(blocks, children)):
        matrix = [[rho*(u == v) - a[x]*(v in child[u])
                   for v in range(len(block))] for u, x in enumerate(block)]
        external = sums[(i+1) % g]
        r = solve(matrix, [a[x] for x in block])
        assert all(val*external == z[x] for val, x in zip(r, block))
        assert sum(r)*external == sums[i]
        responses.append(sum(r))
    total = F(1)
    for v in responses:
        total *= v
    assert total == 1
    # Both hard signs, including failure by internal and crossing cycles.
    outcomes = set()
    for sign, bound in product((-1, 1), range(-5, 6)):
        costs = [sign*((7*x+1) % 9 - 4) - bound for x in range(n)]
        checks = []
        segments = []
        for block, local in zip(blocks, children):
            c = [costs[x] for x in block]
            checks.append(no_negative_cycle(local, c))
            best = c[:]
            for _ in range(len(block)-1):
                best = [c[i]+min([0]+[best[j] for j in row])
                        for i, row in enumerate(local)]
            segments.append(min(best))
        composed = all(checks) and sum(segments) >= 0
        assert composed == no_negative_cycle(out, costs)
        outcomes.add(composed)
    assert outcomes == {False, True}


def check_master(q, out):
    # Exact linearization of a one-move branch with terminal M(y-y0).
    n = len(out)
    w = [F(1, n)]*n
    y0 = push(out, w)
    tau = 4*(1+q*max(map(len, out)))
    assert tau > q
    K = [[F(j in row, len(row)) for j in range(n)] for row in out]
    M = [[int(x == j)+q*(j in row) for j in range(n)] for x, row in enumerate(out)]
    covariance = [[(y0[i]*(i == j) - sum(w[x]*K[x][i]*K[x][j] for x in range(n)))/tau
                   for j in range(n)] for i in range(n)]
    A = [[int(i == j)+sum(covariance[i][k]*M[k][j] for k in range(n))
          for j in range(n)] for i in range(n)]
    xi = [F(int(i == 0)-int(i == 1)) for i in range(n)]
    rhs = push(out, xi)
    eta = solve(A, rhs)
    assert sum(eta) == 0
    v = mfg_score(q, out, eta)
    kv = passive(out, v)
    tangent = [[K[i][j]*(kv[i]-v[j])/tau for j in range(n)] for i in range(n)]
    assert all(sum(row) == 0 for row in tangent)
    assert [rhs[j]+sum(w[i]*tangent[i][j] for i in range(n)) for j in range(n)] == eta
    direct = [sum(M[i][j]*xi[j]+K[i][j]*v[j] for j in range(n)) for i in range(n)]
    assert direct == [p+b for p, b in zip(mfg_score(q, out, xi), kv)]
    sigma = F(1, n*(3*n)**(n-1))
    bound = (n-1)*sigma**(1-n)
    assert min(p for row in K for p in row if p) >= sigma
    # Hitting-time equation with site zero held at the prescribed boundary.
    killed = [[int(i == j)-K[i][j]*int(i != 0) for j in range(n)] for i in range(n)]
    hits = solve(killed, [int(i != 0) for i in range(n)])
    assert hits[0] == 0 and 0 < max(hits) <= bound
    assert F(4*q*bound**2, 4*q*bound**2+1) < 1


def check_control(q):
    # A nonregular primitive graph with the two cycle lengths q+1 and q+2.
    n = q+2
    out = [[(i+1) % n] for i in range(n)]
    out[0].append(2)
    g = n-1
    check_master(q, out)
    score = mfg_score(q, out, [F(1, n)]*n)
    beta = F(2, 3)
    # Hard discounted optima from the two deterministic stationary policies.
    policies = []
    for dest in (1, 2):
        nxt = [dest] + [(i+1) % n for i in range(1, n)]
        mat = [[F(int(i == j))-beta*(nxt[i] == j) for j in range(n)] for i in range(n)]
        policies.append(solve(mat, score))
    for op in (min, max):
        u = [op(x, y) for x, y in zip(*policies)]
        assert u == [score[i]+beta*op(u[j] for j in row) for i, row in enumerate(out)]
    # Centered Poisson equation and the second-order equation for the log tilt.
    pi = [F(2, 2*n-1)]*n
    pi[1] /= 2
    assert push(out, pi) == pi
    base = sum(x*y for x, y in zip(pi, score))
    mat = [[F(i == j) - F(j in row, len(row)) + pi[j] for j in range(n)]
           for i, row in enumerate(out)]
    h = solve(mat, [v-base for v in score])
    kh = passive(out, h)
    var = [u-v*v for u, v in zip(passive(out, [x*x for x in h]), kh)]
    slope = sum(x*y for x, y in zip(pi, var))/2
    corr = solve(mat, [v/2-slope for v in var])
    assert slope > 0 and sum(x*y for x, y in zip(pi, h)) == 0
    assert [base+x for x in h] == [a+b for a, b in zip(score, kh)]
    assert [slope+x for x in corr] == [v/2+k for v, k in zip(var, passive(out, corr))]
    # Rational exponential coordinates for (6),(7),(17), full forward transport.
    rho = F(7, 4)
    z = [F(2+(x % 4), 2) for x in range(n)]
    b = [F(1+(x % 5), 3) for x in range(n)]
    kz = passive(out, z)
    weights = [rho*x/y for x, y in zip(z, kz)]
    rows = [{y: z[y]/(len(row)*kz[x]) for y in row} for x, row in enumerate(out)]
    powers = [b]
    tilted = [v*w for v, w in zip(z, b)]
    horizon = 2*n
    for k in range(1, horizon+1):
        tilted = [a*c for a, c in zip(weights, passive(out, tilted))]
        powers.append([sum(p*powers[-1][y] for y, p in row.items()) for row in rows])
        assert tilted == [rho**k*v*u for v, u in zip(z, powers[-1])]
    start = [F(i == 0) for i in range(n)]
    actual = steady = start
    for t in range(horizon):
        k = horizon-t
        opt = [{y: p*powers[k-1][y]/powers[k][i] for y, p in row.items()}
               for i, row in enumerate(rows)]
        steady = mfg_push(rows, steady)
        actual = mfg_push(opt, actual)
        assert actual == [v*x/powers[-1][0] for v, x in zip(steady, powers[k-1])]
    # A full-support power of the underlying primitive walk.
    support = {0}
    for _ in range(n*n):
        support = {v for x in support for v in out[x]}
    assert len(support) == n
    # Hard finite turnpike: unique cheapest cycle avoids site 1.
    costs = [int(i == 1) for i in range(n)]
    f = [((7*i) % 9)-4 for i in range(n)]
    vals = [f]
    for _ in range(2*n*g + 2*g):
        vals.append([costs[i]+min(vals[-1][j] for j in row)
                     for i, row in enumerate(out)])
    for k in range(2*n*g, 2*n*g+g):
        assert vals[k] == vals[k+g]
        assert vals[k] == [min(vals[l][i] for l in range(1, 2*n*g+1) if (l-k) % g == 0)
                           for i in range(n)]
    # Compare the stopping obstacle with actual exercise and residuals.
    for l in (1, q):
        H = [score]
        for _ in range(l):
            H.append([min(x, y) for x, y in zip(score, passive(out, H[-1]))])
        for optimal in (False, True):
            alive = [F(1, n)]*n
            stopped = [F(0)]*n
            gap = F(0)
            for k in range(l, -1, -1):
                if k:
                    cont = passive(out, H[k-1])
                    cut = [F(int(x <= y)) if optimal else F(1, 3) for x, y in zip(score, cont)]
                else:
                    cont, cut = H[0], [F(1)]*n
                for i, v in enumerate(alive):
                    mass = v*cut[i]
                    gap += mass*(score[i]-H[k][i]) + (v-mass)*(cont[i]-H[k][i])
                    stopped[i] += mass
                    alive[i] -= mass
                alive = push(out, alive)
            assert sum(stopped) == 1
            assert sum(x*y for x, y in zip(score, stopped))-avg(H[-1]) == gap >= 0
            if optimal:
                assert gap == 0



def density(x):
    x %= 1
    return F(1, 2) + 2*min(x, 1-x)


def primitive(x):
    k = x // 1
    y = x - k
    if y <= F(1, 2):
        return k + y/2 + y*y
    return k + 1 - (1-y)/2 - (1-y)**2


def check_spike(q, out, distances, girth):
    n = len(out)
    d = len(out[0])
    rev = transpose(out)
    # Reverse BFS here uses no closed-form distances.
    found, now = {0: 0}, {0}
    for k in range(1, n+1):
        now = {v for y in now for v in rev[y] if v not in found}
        found.update({v: k for v in now})
        if not now:
            break
    assert [found[i] for i in range(n)] == distances
    assert 1 + min(distances[y] for y in out[0]) == girth
    if d >= 2:
        assert all(any(y != 0 for y in row) for row in out)
    beta = F(2, 3)
    for op in (min, max):
        v = [F(0)]*n
        for k in range(1, 2*girth+2):
            v = [int(i == 0)+beta*op(v[j] for j in row) for i, row in enumerate(out)]
            if op is min and d >= 2:
                assert v == [int(i == 0) for i in range(n)]
            else:
                assert v == [sum(beta**j for j in range(t, k, girth)) for t in distances]
    if n > 26:
        return 0
    mat = [[int(i == j)+q*(j in row) for j in range(n)] for i, row in enumerate(out)]
    b = solve(mat, [int(i == 0)-F(1, n) for i in range(n)])
    a = F(1, 2*n)/(1+max(map(abs, b)))
    w = [F(1, n)+a*u for u in b]
    assert sum(w) == 1 and min(w) > 0
    c0 = F(1+q*d, n) - a/n
    assert mfg_score(q, out, w) == [c0+a*(x == 0) for x in range(n)]
    # Evaluate both sides of (16c) without logs, on opposite sides of s=1.
    for s in (F(1, 2), 1+F(1, 2*n*d**n)):
        mat = [[F(i == j)-s*F(j in row, d) for j in range(n)]
               for i, row in enumerate(out)]
        rhs = [int(i == 0) for i in range(n)]
        col = solve(mat, rhs)
        killed = [rhs] + mat[1:]
        z = solve(killed, rhs)
        assert z[0] == 1 and min(z) > 0
        phi = s*avg([z[j] for j in out[0]])
        assert phi == 1-1/col[0] and (phi < 1) == (s < 1)
        assert all(s*v == x*(phi if i == 0 else 1)
                   for i, (v, x) in enumerate(zip(passive(out, z), z)))
    return 1


def check_interval(q, d):
    n = q*d+1
    out = [[(i+j) % n for j in range(1, d+1)] for i in range(n)]
    assert q*d < n and len(out) == n
    unif = [F(1, n)]*n
    assert mfg_score(q, out, unif) == mfg_score(q, transpose(out), unif) == [1]*n
    assert push(out, unif) == unif
    counts = [1]+[0]*(n-1)
    coeffs = [1]
    threshold = (n-2)//(d-1)+1 if d > 1 else n+1
    for k in range(1, threshold+2):
        new = [0]*(len(coeffs)+d)
        for i, c in enumerate(coeffs):
            for j in range(1, d+1):
                new[i+j] += c
        coeffs = new
        counts = [sum(counts[(i-j) % n] for j in range(1, d+1)) for i in range(n)]
        assert counts == [sum(coeffs[i::n]) for i in range(n)]
        assert sum(counts) == d**k
        assert all(counts) == (d > 1 and k >= threshold)
        if k <= q:
            assert counts[0] == 0
        if d == 1:
            assert counts[k % n] == 1
    # Equation (34) with an actual inverse solve at small orders.
    if n <= 20:
        for graph in (out, transpose(out)):
            mat = [[int(i == j)+q*(j in row) for j in range(n)]
                   for i, row in enumerate(graph)]
            assert solve(mat, [1]*n) == unif
    spike = check_spike(q, out, [((-x) % n+d-1)//d for x in range(n)], q+1)
    # A triangular, nonconstant unit density gives an exact quadrature example.
    grid = [F(i, n) for i in range(n)]
    w = [primitive(x+F(1, n))-primitive(x) for x in grid]
    assert sum(w) == 1 and min(w) > 0
    r = mfg_score(q, out, w)
    R = [q*(primitive(x+F(1, q))-primitive(x)) for x in grid]
    E = F(3*(1+2*q), 2*n)
    assert max(abs(a-b) for a, b in zip(r, R)) <= E
    sampled = passive(out, [density(x) for x in grid])
    assert max(abs(a-b) for a, b in zip(sampled, R)) <= F(4, n)
    for j in range(1, d+1):
        for end in (F(j-1, q*d), F(j, q*d)):
            assert abs(F(j, n)-end) <= F(2, n)
    lo = F(q+1, 2*q)
    hi = 2-lo
    assert min(R) >= lo and max(R) <= hi
    b = max(k for k in range(n+1) if k*k <= n)
    for cost, center, minimum in ((r, -F(1, 2*q), lo), ([q-x for x in r], F(q-1, 2*q), q-hi)):
        start = ((center*n) // 1) % n
        path = [1]*b + [d]*((n-b)//d)
        if (n-b) % d:
            path.append((n-b) % d)
        assert sum(path) == n and len(path)-b <= q+1
        x, total = start, F(0)
        for step in path:
            total += cost[x]
            x = (x+step) % n
        assert x == start
        assert total/len(path) <= minimum+E+F(2*(b+1), n)+F(q*(q+1), b)


    return spike


def check_tower(q, g, depth):
    words = list(product(range(g), repeat=depth))
    n = len(words)
    degree = (n-1)//(g-1)
    def edge(x, y):
        for i, j in zip(x, y):
            if i != j:
                return (j-i) % g == 1
        return False
    out = [[i for i, y in enumerate(words) if edge(x, y)] for x in words]
    assert all(len(row) == degree for row in out + transpose(out))
    assert (1+q*degree == n) == (g == q+1)
    assert reachable(out) and reachable(transpose(out))
    # Integer step counts give all starts by group translation.
    support = {0}
    for k in range(1, g+2):
        support = {v for x in support for v in out[x]}
        assert (len(support) == n) == (depth >= 2 and k >= g)
        assert k >= g or 0 not in support
        if k == g:
            assert 0 in support
    # Character identity (16) over the integers. For steps before the last
    # nonzero frequency, the residue multiset is invariant under translation
    # by that nonzero digit. Its evaluation at a primitive root is zero.
    for a in words[1:]:
        last = max(j for j, v in enumerate(a) if v)
        early = [0]*g
        middle = late = 0
        for y in out[0]:
            shift = words[y]
            first = next(j for j, v in enumerate(shift) if v)
            t = sum(c*v for c, v in zip(a, shift)) % g
            if first < last:
                early[t] += 1
            elif first == last:
                assert t == a[last]
                middle += 1
            else:
                assert t == 0
                late += 1
        assert all(early[t] == early[(t+a[last]) % g] for t in range(g))
        assert middle == g**(depth-last-1)
        assert late == sum(g**j for j in range(depth-last-1))


    dist = [next((g-i for i in x if i), 0) for x in words]
    return check_spike(q, out, dist, g)


def check_mesh(q):
    L = 2*q
    delta = F(1, 16*q*L)
    d = 64*L
    n = q*d+1
    assert n >= 2/delta
    for j in range(n):
        s = F(j, n)
        if s < F(1, 2):
            s += 1
        center = s/L
        low = n*(center-delta)
        high = n*(center+delta)
        count = high.numerator//high.denominator + ((-low.numerator)//low.denominator) + 1
        assert count >= delta*n
        assert F(1, n) <= center-L*delta and center+L*delta <= F(d, n)


def check_models():
    intervals = towers = spikes = 0
    for q in range(2, 13):
        check_control(q)
        check_response(q)
        check_mesh(q)
        for d in (1, 2, 3, 5, 9):
            spikes += check_interval(q, d)
            intervals += 1
        for g in (q+1, q+2):
            for depth in range(1, 4):
                if g**depth <= 220:
                    spikes += check_tower(q, g, depth)
                    towers += 1
    print("Control: 11 cutoffs, exact Bellman, tilt, stopping, composition and mesh checks passed")
    print("Model kernels:", intervals, "intervals and", towers, "cyclic towers passed")
    print("Return resolvents:", spikes, "models, two exact tilts each")


def source_guard():
    # Reject optimization (which would remove the assertions), floating
    # literals, non-stdlib imports, bytecode creation and cache artifacts.
    if not __debug__ or not sys.dont_write_bytecode:
        raise RuntimeError("Use -B without optimization to run all exact assertions.")
    path = Path(__file__).resolve()
    tree = ast.parse(path.read_text(encoding="utf-8"))
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant):
            assert type(node.value) in (int, str, bool, type(None))
        if isinstance(node, ast.Import):
            assert all(alias.name in {"ast", "sys"} for alias in node.names)
        if isinstance(node, ast.ImportFrom):
            assert node.module in {"fractions", "itertools", "pathlib"}
    assert not any(path.parent.rglob("__pycache__")) and not any(path.parent.rglob("*.pyc"))


def main():
    source_guard()
    check_models()
    check_mfg()
    check_markers()
    check_blind()
    source_guard()
    print("PASS: all checks exact, no cache artifacts")


if __name__ == "__main__":
    main()

