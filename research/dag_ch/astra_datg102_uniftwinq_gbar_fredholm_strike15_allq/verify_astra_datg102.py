#!/usr/bin/env python3
"""Exact finite companion to DATG 102. Run at repository root with -B -W error."""
import ast
import sys
from fractions import Fraction as F
from math import comb, factorial, lcm
from pathlib import Path


def bits(x):
    while x:
        bit = x & -x
        yield bit.bit_length() - 1
        x ^= bit


def mask(it):
    v = 0
    for i in it:
        v |= 1 << i
    return v


def trans(a):
    b = [0] * len(a)
    for i, row in enumerate(a):
        for j in bits(row):
            b[j] |= 1 << i
    return b


def union(a, row):
    s = 0
    for i in bits(row):
        s |= a[i]
    return s


def mv(a, x):
    return [sum(x[i] for i in bits(row)) for row in a]


def integers(xs):
    den = lcm(*(x.denominator for x in xs))
    return [int(x * den) for x in xs]


def balls(a, q):
    """Boolean positive cumulative reach with a separate closed-walk check."""
    h = [0] * len(a)
    saved = {}
    for t in range(1, q + 1):
        h = [row | union(h, row) for row in a]
        assert all(not (row >> i & 1) for i, row in enumerate(h))
        if t in (q // 2, (q + 1) // 2):
            saved[t] = h
    return saved[q // 2], saved[(q + 1) // 2]


def twins(a, q, h, k):
    b = trans(a)
    back = trans(h)
    omega = [(1 << i) | k[i] | back[i] | union(b, a[i]) | union(a, b[i])
             for i in range(len(a))]
    assert (1 + q * min(map(int.bit_count, a))) * len(a) <= sum(map(int.bit_count, omega))
    return omega


def check_g(a, q, h, k, p, balanced=False):
    assert min(p) >= 0 and sum(p) > 0
    incoming = mv(trans(a), p)
    if balanced:
        assert min(p) > 0 and incoming == mv(a, p)
        # Test G at every complementary pair, including the outermost.
        row = [0] * len(a)
        covered = [None]
        for _ in range(1, q):
            row = [v | union(row, v) for v in a]
            covered.append([u+v for u, v in zip(mv(row, p), mv(trans(row), p))])
        for j in range(1, q):
            assert all(2*q*t <= u+v for t, u, v in zip(incoming, covered[j], covered[q-j]))
    reach = list(zip(*(mv(b, p) for b in (h, k, trans(h), trans(k)))))
    assert all(2 * q * v <= sum(z) for v, z in zip(incoming, reach))
    assert all(q * v + w <= sum(p) for v, w in zip(incoming, p))


def check_f(a, q, p, strict=False):
    value = max(p) + q * max(mv(trans(a), p))
    assert min(p) >= 0 and sum(p) > 0 and value <= sum(p)
    if strict:
        assert value < sum(p)


def strong_prime(a):
    """Every pair generates V under adjoining outside distinguishers."""
    n = len(a)
    full = (1 << n) - 1
    b = trans(a)
    for edges in (a, b):
        seen = 1
        while (new := seen | union(edges, seen)) != seen:
            seen = new
        assert seen == full
    for i in range(n):
        diff = [(a[i] ^ a[j]) | (b[i] ^ b[j]) for j in range(n)]
        for j in range(i):
            part = (1 << i) | (1 << j)
            todo = 1 << j
            while todo and part != full:
                bit = todo & -todo
                extra = diff[bit.bit_length() - 1] & ~part
                part |= extra
                todo = (todo ^ bit) | extra
            assert part == full, (n, i, j, part)
    outdeg = list(map(int.bit_count, a))
    indeg = list(map(int.bit_count, b))
    assert len(set(indeg)) > 1 and len(set(outdeg)) > 1 and indeg != outdeg
    return max(indeg)


def power(n, d):
    return [mask((i + j) % n for j in range(1, d + 1)) for i in range(n)]


def cycle_cells(q, widths, puncture=False):
    cells = []
    a = []
    for d in widths:
        n = q * d + 1
        start = len(a)
        cells.append(list(range(start, start + n)))
        a.extend(row << start for row in power(n, d))
    for cell, nxt in zip(cells, cells[1:] + cells[:1]):
        right = mask(nxt)
        for label, i in enumerate(cell):
            a[i] |= right
            if puncture and len(cell) > 1 and len(nxt) > 1:
                a[i] ^= 1 << nxt[label]
    return a, cells


def separations():
    count = 0
    for q in range(2, 13):
        for m in (2 * q + 2, 2 * q + 6):
            for s in (2 * m, 2):
                n = s + m + 1
                a = power(n, 1)
                for i in range(s):
                    a[i] |= 1 << s
                assert (n - s) % 2 == 1
                max_in = strong_prime(a)
                assert (q * max_in + 1 > n) == (s == 2 * m)
                twins(a, q, *balls(a, q))
                check_f(a, q, [int(i >= s) for i in range(n)], True)
                at = trans(a)
                assert list(bits(at[s])) == list(range(s))
                for j in range(s + 1, n):
                    assert at[j] == 1 << (j - 1) and a[j] == 1 << ((j + 1) % n)
                count += 1
        for d in (4, 5):
            b = min(q, 3)
            k = q * d + 1
            a, cells = cycle_cells(q, [d] * b + [0] * (q + 1 - b), True)
            assert 1 + q * strong_prime(a) > len(a)
            alpha, delta = F(k - 1, k), F(d, k)
            masses = ([1, 1, alpha] if b == 2 else [1, 1 / alpha] + [1] * (q - 1))
            p = integers([F(w, len(c)) for c, w in zip(cells, masses) for _ in c])
            h, l = balls(a, q)
            check_g(a, q, h, l, p, True)
            twins(a, q, h, l)
            for j, c in enumerate(cells):
                for i, prev in enumerate(cells):
                    target = (delta if i == j and len(c) == k else
                              (alpha if len(prev) == len(c) == k else 1)
                              if (i + 1) % len(cells) == j else 0)
                    assert all(F((a[u] & mask(c)).bit_count(), len(c)) == target for u in prev)
            coeff = [F(1)]
            for _ in range(1, b):
                coeff.append((1 - delta * coeff[-1]) / alpha)
            assert all(0 < x <= 1 for x in coeff) and sum(coeff) < b
            count += 1
        c = power(q + 1, 1)
        check_f(c, q, [1] * (q + 1))
        check_g(c, q, *balls(c, q), [1] * (q + 1), True)
        assert all(row == (1 << len(c)) - 1 for row in twins(c, q, *balls(c, q)))
    assert count == 66
    print("prime separation and uniform-comparison graphs", count, "tight cycles", 11)


def twin_tests():
    runs = 0
    for q in range(2, 17):
        n = 2 * q + 3
        g = power(n, 2)
        g[0] ^= 1 << 2
        g += [3, 0, 1 << (n + 1)]
        g[1] |= 1 << (n + 1)
        edges = [(i, j) for i, row in enumerate(g) for j in bits(row)] + [(0, 1)]
        a = [mask(u for u, (k, _) in enumerate(edges) if k == j) for _, j in edges]
        o = twins(a, q, *balls(a, q))
        for h in range(4):
            x = [1 + (i * i + h * i + q) % 11 for i in range(len(a))]
            score = min(w + q * z for w, z in zip(x, mv(a, x)))
            assert sum(u * v for u, v in zip(x, mv(o, x))) >= score * sum(x)
            runs += 1
        f = [(i + 1) % n for i in range(n)] + [0, 0, n, n + 1, n + 1]
        a = [1 << i for i in f]
        o = twins(a, q, *balls(a, q))
        s = (q + 1) // 2
        p = [F(0)] * (s + 1)
        for i in range(s, 0, -1):
            p[i - 1] = (int(i <= q // 2) + 1 - p[i]) / q
        beta = (1 - p[0]) * q / (2 * (q + 1))
        p[0] += (1 - p[0]) / (q + 1)
        assert min(p) >= 0 and sum(p) == 1
        qm = []
        for i in range(len(f)):
            row = [F(0)] * len(f)
            u = i
            for w in p:
                row[u] += w
                row[f[u]] += q * w
                u = f[u]
            qm.append(row)
        for i in range(len(f)):
            for j in range(len(f)):
                gram = int(i == j) - (f[i] == j) - (f[j] == i) + (f[i] == f[j])
                assert qm[i][j] + qm[j][i] + 2 * beta * gram <= ((o[i] >> j) & 1) + ((o[j] >> i) & 1)
    assert runs == 60
    print("line weights", runs, "functional DNN instances", 15)


def pe_constants(q):
    r, s = q // 2, (q + 1) // 2
    ks = [*range(1, r), *range(1, s)]
    a, b = sum(ks), sum(i * i for i in ks)
    star = F((a + b) ** 2, b)
    if q % 2:
        p = (q - 1) // 2
        assert star == F(p * (p + 1) ** 2 * (2 * p + 1) ** 2, 3 * (2 * p * p + 1))
        z = p - 2
        assert p * (p + 1) ** 2 * (2 * p + 1) - 3 * (2 * p * p + 1) * (2 * p - 1) == (
            2 * z**4 + 9 * z**3 + 16 * z**2 + 15 * z + 9)
    else:
        p = (q - 2) // 2
        assert star == F(4 * p * (p + 1) * (p + 2) ** 2, 3 * (2 * p + 1))
    assert (star > q * (q - 2)) == (q >= 5)
    assert (star * (q - 1) > q * q * (q - 2)) == (q >= 7)
    return a, b, star


def profile(i, n):
    """An integer generator. Only its exact output and tested signs matter."""
    u = 6283185307179586476 * min(i, n - i)
    v = 10**18 * n
    term = 10**35
    out = term
    for k in range(1, 21):
        term = -(term * u * u // (v * v * (2*k - 1) * (2*k)))
        out += term
    return 10**16 + out // 10**20


def pe_sample(q, width):
    a, b, star = pe_constants(q)
    t = q - 2 if q < 7 else q - 1
    assert (t + 1) ** 2 >= q * t and star * t > (q - 2) * (t + 1) ** 2
    rho = F(b - a, a + b)
    freq = (q // rho.denominator + 1) * rho.denominator
    while freq * (width - rho) <= q * width:
        freq += rho.denominator
    assert (freq * (width - rho)).denominator == 1
    n = int(freq * (width - rho))
    assert n > q * width
    w = [profile(i * freq % n, n) for i in range(n)]
    sums = [0]
    for v in w * 3:
        sums.append(sums[-1] + v)
    scale = 2 * (q - 2)
    scores = []
    for j in range(n, 2*n):
        right = sums[j + 1 + width] - sums[j + 1]
        left = sums[j] - sums[j - width]
        reach = sum(sums[j + 1 + k*width] - sums[j + 1] + sums[j] - sums[j - k*width]
                    for k in (q // 2, (q + 1) // 2))
        scores.append(scale * (t * right - left) - (t - 1) * (reach - 2 * (right + left)))
    w = [scale * x for x in w]
    assert all(-t * x <= d <= x for x, d in zip(w, scores))
    norm = sum(x*x for x in w)
    twice = 2*t*sum(x*d for x, d in zip(w, scores)) - (t-1)*sum(d*d for d in scores)
    if twice <= 0:
        return None
    atoms = 1 + (t - 1) * t*t * norm // twice
    total = 0
    for x, d in zip(w, scores):
        first, step = atoms*d + t*(atoms-1)*x, (t+1)*x
        k = min(atoms, max(0, -(-first // step)))
        assert (k == 0 or first - (k-1)*step > 0) and (k == atoms or first - k*step <= 0)
        pos = k*first - step*k*(k-1)//2
        signed = atoms*first - step*atoms*(atoms-1)//2
        total += x*(pos + t*t*(signed-pos))
    assert 0 < 2*total <= twice*atoms**2
    return q, t, width, n, atoms, (10**15 * total) // (atoms**2 * norm)


def pe_tests():
    for q in range(4, 101):
        pe_constants(q)
    print("PE: q t width N atoms floor(10^15 * clipped sum / block norm)")
    expected = {
        5: (3, 32, 318, 5061289, 1185474958),
        6: (4, 32, 254, 7053996, 2551774358),
        7: (6, 64, 891, 57037550, 1314936094),
        8: (7, 64, 636, 6621823, 19028287956),
        9: (8, 32, 473, 712499, 275120507205),
        12: (11, 64, 888, 349382, 1574336372041),
        16: (15, 64, 1140, 299060, 4916383572084),
    }
    for q, target in expected.items():
        for width in (32, 64, 128, 256, 512, 1024):
            ans = pe_sample(q, width)
            if ans:
                print(*ans)
                break
        assert ans is not None and ans[-1] > 0 and ans[1:] == target


def exact_moments(a, x, diag, degree):
    """Clear denominators of K, then compute rooted walks and first returns."""
    n = len(a)
    den = 2 * sum(x) * diag.denominator
    rows = [[(j, 2*x[j]*diag.denominator) for j in bits(a[i])] + ([(i, diag.numerator*x[i])] if diag else [])
            for i in range(n)]
    assert all(not (r & (1 << i | b)) for i, (r, b) in enumerate(zip(a, trans(a))))
    trace = [F(n)] + [F(0)] * degree
    for root in range(n):
        vec = [int(i == root) for i in range(n)]
        tabu = vec[:]
        first, closed = [0], [1]
        for j in range(1, degree + 1):
            new = [0] * n
            for idx, mult in enumerate(vec):
                if mult:
                    for v, t in rows[idx]:
                        new[v] += mult * t
            vec = new
            trace[j] += vec[root]
            if root == 0:
                new = [0] * n
                for idx, mult in enumerate(tabu):
                    if mult:
                        for v, t in rows[idx]:
                            new[v] += mult * t
                first.append(new[root])
                new[root] = 0
                tabu = new
                closed.append(vec[root])
                assert closed[j] == sum(first[k] * closed[j-k] for k in range(1, j+1))
    return [F(v, den**j) for j, v in enumerate(trace)]


def fb_ratio(q, score, trace):
    h = q * score - 1
    assert h > 0
    ratio = sum(F(factorial(q), j * factorial(q-j)) * trace[j] / h**(j-1)
                for j in range(3, q+1))
    assert ratio >= 1
    return ratio


def analytic(q, score, trace):
    """Bound L09 from below by polynomial truncation using the proved sign law."""
    assert F(1, q) < score <= F(1, q-1)
    coef = []
    for j in range(3, len(trace)):
        b = -(j*score-1) * sum((-1)**k * comb(j, k) * (1-k*score)**(j-2) for k in range(q))
        if j < q:
            assert b == 0
        if j == q:
            assert b == (q*score-1)**(q-1)
        if j > q:
            assert (b > 0) == (j*score < 2) and (b < 0) == (j*score > 2)
        coef.append((j-1)*(j-2)*trace[j] - b / factorial(j-3))
    assert len(trace) >= 2*q
    positive_interval(coef, F(0), 1 / score, 12)
    for k in (1, 2, 3):
        radius = F(k, 4) / score
        value = F(0)
        for c in reversed(coef):
            value = value * radius + c
        assert value > 0, (q, score, k)


def nested(q):
    widths = [1 + i % 3 for i in range(q + 1)]
    a, cells = cycle_cells(q, widths)
    slopes = [F(2*d+1, 2*len(c)) for c, d in zip(cells, widths)]
    u, v = 1, 0
    for t in slopes:
        u, v = -t*u, 1-t*v
    b = [v / (1-u)]
    for t in slopes:
        b.append(1-t*b[-1])
    assert b.pop() == b[0] and min(b) > 0 and len(set(b)) > 1
    x = integers([w / len(c) for c, w in zip(cells, b) for _ in c])
    p = integers([F(1, len(c)) for c in cells for _ in c])
    h, l = balls(a, q)
    twins(a, q, h, l)
    check_g(a, q, h, l, p, True)
    den = 2*sum(x)
    vals = {2*s + t for s, t in zip(mv(a, x), x)}
    assert len(vals) == 1
    score = F(vals.pop(), den)
    # For j<=q the preceding closed-walk check leaves only diagonal holds.
    trace = [F(sum(z**j for z in x), den**j) for j in range(q+1)]
    assert trace[3] * (4*q**3) >= 27*(q*score-1)**2
    return fb_ratio(q, score, trace)


def fred_tests():
    stats = [[] for _ in range(4)]
    for q in range(5, 17):
        for sector, shift, diag in ((0, 1, 1), (1, -2, 0), (2, -1, 0)):
            if diag:
                diag = min(F(1), F(8, q))
            n = 3*q + shift
            a = power(n, 3)
            x = [1]*n
            if sector != 2:
                a[0] ^= 1 << 2
                x[1] += 1
                strong_prime(a)
            if sector == 0:
                h, l = balls(a, q)
                twins(a, q, h, l)
                check_g(a, q, h, l, [1]*n)
            score = F(min(2*v+diag*u for v, u in zip(mv(a, x), x)), 2*sum(x))
            trace = exact_moments(a, x, diag, 2*q)
            if sector == 0:
                assert all(trace[j] == F(n-1+2**j, (2*(n+1))**j)*diag**j for j in range(3, q+1))
            if sector == 2:
                assert trace[q] == F(q, n**(q-1))
            stats[sector].append(fb_ratio(q, score, trace))
            analytic(q, score, trace)
        stats[3].append(nested(q))
    floor_ratios = [int(1000*min(row)) for row in stats]
    assert floor_ratios == [26329, 428571, 120000, 2528]
    print("FB minimum normalized ratios (floor to 1/1000)", floor_ratios)
    print("FB active tests", sum(map(len, stats)), "L09 full interval proofs", sum(map(len, stats[:3])),
          "polynomial point checks", 3*sum(map(len, stats[:3])))


def positive_interval(poly, left, right, depth):
    """Bernstein coefficients after an exact affine change of variable."""
    n = len(poly) - 1
    translated = [sum(comb(j, i)*poly[j]*left**(j-i) for j in range(i, n+1))
                  * (right-left)**i for i in range(n+1)]
    b = [sum(F(comb(k, i), comb(n, i))*translated[i] for i in range(k+1)) for k in range(n+1)]
    if min(b) >= 0 and max(b) > 0 and b[-1] > 0:
        return 1
    assert depth > 0 and min(b[0], b[-1]) >= 0
    mid = (left+right) / 2
    return (positive_interval(poly, left, mid, depth-1)
            + positive_interval(poly, mid, right, depth-1))


def sparse_games():
    count = 0
    for q in range(2, 13):
        m = 2*q+1
        sizes = [3*(1+i % 3) for i in range(m)]
        groups = []
        n = 0
        for t in sizes:
            groups.append(list(range(n, n+t)))
            n += t
        for l in (1, 2):
            a = [0]*n
            for i, u in enumerate(groups):
                for step in (1, 2):
                    v = groups[(i+step) % m]
                    for j, x in enumerate(u):
                        a[x] |= mask(y for k, y in enumerate(v) if (k-j-i*step) % 3 < l)
            p = integers([F(1, t) for t in sizes for _ in range(t)])
            h, k = balls(a, q)
            check_g(a, q, h, k, p, True)
            by_radius = [None]
            for j in range(1, q):
                row = a if j == 1 else [o | union(by_radius[-1], o) for o in a]
                by_radius.append(row)
            demand = [q*x for x in mv(trans(a), p)]
            for j in range(1, q):
                y = mv(trans(by_radius[j]), p)
                z = mv(by_radius[q-j], p)
                assert all(x <= u+v for x, u, v in zip(demand, y, z))
                count += 1
    assert count == 132
    print("sparse lifted split duals", count)


def exact_audit():
    if not __debug__ or not sys.dont_write_bytecode:
        raise RuntimeError("Use -B without -O")
    here = Path(__file__).resolve()
    assert not (here.parent / "__pycache__").exists()
    tree = ast.parse(here.read_text(encoding="utf-8"))
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant):
            assert type(node.value) in (int, bool, str, type(None))
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
            assert node.func.id not in {"float", "complex", "eval", "exec"}


if __name__ == "__main__":
    exact_audit()
    twin_tests()
    sparse_games()
    separations()
    pe_tests()
    fred_tests()
    exact_audit()
    print("ALL EXACT CHECKS PASSED")
