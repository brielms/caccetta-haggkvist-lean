"""DATG 107 exact finite checks. Run with -B -W error from the repository root."""
import ast
from fractions import Fraction
from math import factorial, lcm
from pathlib import Path
import sys

F = Fraction


def check_cover():
    """P97 reduced permutation search, now at equality of order and twice girth."""
    from fractions import Fraction as Rat
    from itertools import product

    def solve(rows):
        n = len(rows)
        a = [[Rat(j in row) for j in range(n)] + [Rat(1)] for row in rows]
        for j in range(n):
            pivot = next((i for i in range(j, n) if a[i][j]), None)
            if pivot is None:
                return None
            a[j], a[pivot] = a[pivot], a[j]
            a[j] = [F(x, a[j][j]) for x in a[j]]
            for i in range(n):
                if i != j and a[i][j]:
                    a[i] = [x - a[i][j]*y for x, y in zip(a[i], a[j])]
        return [row[-1] for row in a]

    def det(a):
        if not a:
            return 1
        return sum((-1)**j * det([r[:j]+r[j+1:] for r in a[1:]])
                   for j, v in enumerate(a[0]) if v)

    def counts(a, d):
        return [det([r[:j]+[1]+r[j+1:] for r in a]) * (1 if d > 0 else -1)
                for j in range(len(a))]

    def distances(rows):
        n = len(rows)
        d = [[0 if i == j else 1 if j in rows[i] else n+1
              for j in range(n)] for i in range(n)]
        for k in range(n):
            for row in d:
                for j in range(n):
                    row[j] = min(row[j], row[k]+d[k][j])
        return d

    def check_reduced(rows, g, x):
        n = 2*g
        ins = [{i for i in range(n) if j in rows[i]} for j in range(n)]
        y = solve(ins)
        assert y and 0 < min(y) and max(y) == 1 and sum(y) == sum(x)
        assert any(len(o) == 1 for o in rows)
        for family in (ins, rows):
            assert all(i == j or not family[i] <= family[j]
                       for i in range(n) for j in range(n))
        d = distances(rows)
        if max(map(max, d)) >= g:
            rim = {i for i in range(n) if len(rows[i]) == 2}
            assert len(rim) == g+1
            h, = set.intersection(*(rows[i] for i in rim))
            assert h not in rim
            seen, v = set(), min(rim)
            for _ in range(g+1):
                seen.add(v)
                v, = rows[v] - {h}
            assert seen == rim and v == min(rim)
            for _ in range(g-2):
                seen.add(h)
                h, = rows[h]
            assert len(seen) == n-1 and h not in seen and rows[h] == rim
            return 2
        assert all(d[j][i] == g-1 for i, row in enumerate(rows) for j in row)
        p = next(v for v in range(n) if len(rows[v]) == 1 and len(ins[v]) >= 2)
        path = [p]
        while len(rows[path[-1]]) == 1:
            h, = rows[path[-1]]
            assert h not in path
            path.append(h)
        h = path[-1]
        u = len(path)-1
        k = g-u
        assert 3 <= k < g
        e = sorted(set(range(n))-set(path))
        assert len(e) == g+k-1
        a, b = rows[h], ins[p]
        assert a <= set(e) and b <= set(e) and min(len(a), len(b)) >= 2
        dd = distances([row & set(e) for row in rows])
        assert max(dd[i][j] for i in e for j in e) < n
        da = {i: min(dd[j][i] for j in a) for i in e}
        db = {i: min(dd[i][j] for j in b) for i in e}
        assert min(da[i] for i in b) == k-2
        assert max(max(da.values()), max(db.values())) <= k-2
        assert all(dd[j][i] == g-1 or da[i]+1+db[j] == k-2
                   for i in e for j in rows[i] & set(e))
        r = [[int(j in rows[i]) for j in [p]+e] for i in [h]+e]
        d0 = det(r)
        assert d0
        c = counts(r, d0)
        b0 = counts([list(row) for row in zip(*r)], d0)
        assert c == [x[i]*abs(d0) for i in [p]+e]
        assert b0 == [y[i]*abs(d0) for i in [h]+e]
        assert 0 < min(c+b0) and max(c+b0) <= abs(d0)
        assert sum(c) < k*abs(d0) and max(c[0], b0[0]) < abs(d0)
        return 3

    def enumerate_reduced(g, two):
        n = 2*g
        if two:
            succ = [i//g*g+(i+1) % g for i in range(n)]
            options = [(i, j) for i in range(1, n) for j in range(1, n)
                       if i//g != j//g]
        else:
            succ = [(i+1) % n for i in range(n)]
            options = [(i, (i+t) % n) for i in range(1, n)
                       for t in range(1, g+1) if (i+t) % n]
        rows = [{j} for j in succ]
        stats = [0, 0, 0, 0]

        def extend(start, tails, heads):
            stats[0] += 1
            if tails == heads:
                stats[1] += 1
                sol = solve(rows)
                if sol and min(sol) > 0 and sum(sol) < g:
                    stats[check_reduced(rows, g, sol)] += 1
            for t in range(start, len(options)):
                i, j = options[t]
                v = succ[j]
                reach = {v}
                for _ in range(g-2):
                    reach = set().union(*(rows[r] for r in reach))
                    if i in reach:
                        break
                else:
                    rows[i].add(v)
                    extend(t+1, tails | (1 << i), heads | (1 << j))
                    rows[i].remove(v)
        extend(0, 0, 0)
        return stats

    stats = [enumerate_reduced(g, two) for g in (3, 4) for two in (False, True)]
    assert stats == [[1728, 137, 1, 0], [1728, 162, 0, 0],
                     [178929, 1828, 2, 10], [133650, 2490, 0, 4]]
    print("Reduced covers by girth and permutation type", stats)

    incidences = accepted = 0
    for g in range(3, 7):
        n = 2*g-1
        rim = set(range(g))
        old = [{(i+1) % g, g} for i in range(g)]
        old += [{j+1} for j in range(g, n-1)] + [rim]
        price = [1]*g + [g-1] + [g]*(g-2)
        d = distances(old)
        for pattern in product(range(3), repeat=n):
            ins = {i for i, r in enumerate(pattern) if r == 1}
            out = {i for i, r in enumerate(pattern) if r == 2}
            if any(d[j][i]+2 < g for j in out for i in ins):
                continue
            incidences += 1
            if any(row <= out for row in old):
                accepted += 1
                assert sum(price[i] for i in out) >= g and sum(price) == g*g-1
            elif out == {g}:
                assert ins <= rim | {n-1}
            elif out:
                assert out < rim and ins <= rim | {n-2, n-1}
                assert any((i-1) % g not in ins for i in rim-out)
    assert (incidences, accepted) == (7216, 3520)
    print("Induced rim extensions, free and admitting the cover", incidences, accepted)


# A. Tables of central exponential traces. The numerator generator of
# P97 is included locally, with additional orders and all-q orbit tests.
def template(n, variant):
    a = [[(0, 0) for _ in range(n)] for _ in range(n)]
    for i in range(n):
        for j in range(i):
            r = ((i+1)*(j+5) + 3*variant) % 7 - 3
            t = (i+2*j+variant) % 5 - 2 if variant >= 2 else 0
            if i <= 2:
                r, t = (-1 if i == 1 else 5), 0
            elif not (r or t):
                r = 1
            if variant >= 2 and (i, j) == (3, 1):
                r, t = 0, 2
                a[3][0] = a[0][3] = (2, 0)
            a[i][j], a[j][i] = (r, t), (r, -t)
        if i >= 3:
            a[i][i] = ((3*i+variant) % 9-4, 0)
    return a


def enclosure(a, sites, order=40):
    n = len(sites)
    if not n:
        return F(0), F(0)
    b = [[a[i][j] for j in sites] for i in sites]
    rad = max(sum(abs(r)+abs(s) for r, s in row) for row in b)
    assert rad < 8*(order+2)
    p = [[(int(i == j), 0) for j in range(n)] for i in range(n)]
    numer = n
    for t in range(1, order+1):
        new = []
        for row in p:
            current = []
            for col in zip(*b):
                x = y = 0
                for (r, s), (u, v) in zip(row, col):
                    x += r*u - s*v
                    y += s*u + r*v
                current.append((x, y))
            new.append(current)
        p = new
        assert sum(p[i][i][1] for i in range(n)) == 0
        numer = numer*(8*t)+sum(p[i][i][0] for i in range(n))
    mid = F(numer, factorial(order)*8**order)
    err = F(F(n*rad**(order+1), factorial(order+1)*8**(order+1)), 1-F(rad, 8*(order+2)))
    assert mid > err
    return mid-err, mid+err



def j_orbit(q, full, y, z, u, rims, ext):
    # Polynomial for the core dual average, scaled by (q+1)^2.
    terms = {}
    g = q+1
    def add(mask, coefficient):
        if mask:
            terms[mask] = terms.get(mask, 0) + coefficient
    for j in rims:
        add(y | z | j, q)
        add(full ^ j, -1)
    add(y | z, q*(g-len(rims)))
    add(full, -(g-len(rims)))
    add(y | z | u, -q)
    add(y | u, q)
    add(sum(rims), g*q)
    for j in ext:
        add(j, g*q)
        add(full ^ j, -g)
    add(full ^ y, -g)
    add(full, -g*(q-1-len(ext)))
    return terms


def j_direct(q, y, z, u, rims, ext):
    g = q + 1
    rows = [{(i+1) % g, g} for i in range(g)]
    rows += [{i+1} for i in range(g, 2*g-2)]+[set(range(g)), {g+1}]
    for i in range(1, g):
        rows[i].add(2*g-1)
    labels = [0]*(2*g)
    labels[1], labels[g], labels[-1] = u, y, z
    for i, j in zip([0]+list(range(2, g)), [r for r in rims if r != u]):
        labels[i] = j
    labels[g+1:g+1+len(ext)] = ext
    weights = [1]*g+[g]*q+[0]
    assert all(weights[j]+q*sum(weights[i] for i, row in enumerate(rows) if j in row)
               <= g*g for j in range(2*g))
    terms = {}
    for i, row in enumerate(rows):
        a, b = sum(labels[j] for j in row), sum(labels)-labels[i]
        terms[a] = terms.get(a, 0)+q*weights[i]
        terms[b] = terms.get(b, 0)-weights[i]
    return {j: v for j, v in terms.items() if j and v}


def check_j_orbits():
    stats = []
    for size in range(4, 9):
        full = (1 << size)-1
        # Use a common denominator in each table.
        models = []
        for variant in range(4):
            matrix = template(size, variant)
            tab = [enclosure(matrix, [i for i in range(size) if mask >> i & 1], 56)
                   for mask in range(full+1)]
            scale = lcm(*(x.denominator for pair in tab for x in pair))
            assert tab[5][0]+tab[6][0]-tab[7][1]-tab[4][1] > F(1, 1000)
            models.append([(int(a*scale), int(b*scale)) for a, b in tab])
        labels = [1 << j for j in range(size)]
        count = 0
        for y in [0]+labels:
            for z in [0]+[j for j in labels if j != y]:
                pool = full ^ y ^ z
                e = pool
                while True:
                    ext = [j for j in labels if j & e]
                    rims = [j for j in labels if j & (pool ^ e)]
                    for u in [0]+rims:
                        q0 = max(2, len(rims)-int(bool(u)), 1+len(ext))
                        ps = [j_orbit(q, full, y, z, u, rims, ext) for q in range(q0, q0+3)]
                        if size <= 6 or count % 101 == 0:
                            assert {j:v for j,v in ps[0].items() if v} == j_direct(
                                q0, y, z, u, rims, ext)
                        coef = []
                        for j, value in ps[0].items():
                            diff = ps[1][j]-value
                            coef.append((j, value, diff, ps[2][j]-value-2*diff))
                        for tab in models:
                            for idx in (1, 2, 3):
                                upper = sum(row[idx]*tab[row[0]][int(row[idx]>0)] for row in coef)
                                assert upper <= 0 and (idx != 1 or upper < 0), (
                                    size, y, z, u, rims, ext, q0, idx, upper)
                            count += 1
                    if not e:
                        break
                    e = (e-1) & pool
        stats.append(count)
    print("A: unbounded-q placement classes by size 4..8", stats, "total", sum(stats))


def j_coefficients(q):
    rho = F(-1, q)**q
    cs = [1-rho+F(q+1, q)*F(-1, q)**(q-j) for j in range(1, q+1)]
    assert 0 <= min(cs) and max(cs[:-1]) < cs[-1]
    assert 2*(q+rho) > (q-1)*cs[-1] and cs[-1] >= 2 and cs[0] <= 2
    return rho, cs


def check_elimination():
    trials = 0
    for q in range(2, 65):
        rho, cs = j_coefficients(q)
        for delta in (F(1, 10), F(4, 5)):
            t = F(1)
            r0 = [F((i*13+q) % 19 + 1, 10*q) for i in range(q)]
            debt = sum(a*b for a, b in zip(cs, r0))
            d = t+F(debt+cs[0]*delta, q+rho)
            rstar = (q-1)*t+delta+F(debt, cs[-1])
            assert 2*rstar > (q-1)*(d+t)
            for k in (1, q, q*q):
                r = [F(1)]*(q-1)+[F(k)]
                scale = F(debt, sum(a*b for a, b in zip(cs, r)))
                r = [v*scale for v in r]
                ext = (q-1)*t+delta+sum(r)
                total = ext+d+t
                b = [t-delta]
                for s in r:
                    b.append(F(total-b[-1]+s, q))
                assert b[-1] == d and sum(b[1:-1]) == ext > rstar
                assert all(0 < v < total for v in b)
                assert [q*b[j+1]+b[j]-total for j in range(q)] == r
                if k > 1:
                    assert ext < last
                last = ext
                trials += 1
    c, k = F(11, 10), 1000
    assert isinstance(c, Fraction)
    top = 1+F(144, 10*(k+1))
    assert F(144, k+1) < 1
    assert F(c**6+c**(-6), 2) > top
    assert F(9*c**8+8*c**(-9), 17) > top+F(1, 20)
    d0 = c**k+c+c**(-k)
    # Absolute bounds suffice, even for the extremely large q of A.6.
    assert d0 > top+1
    assert F(1, 1000)*F(100, 99)+F(51, 2000)*F(101, 99) < F(1, 20)
    assert F(99, 100)*F(1, 20) > F(2, 1000)
    print("A: exact recurrence recoveries", trials, "and both local obstruction inequalities")


def check_majority():
    # Coefficient inequalities for A.5 and symbolic sign certificates for the tail.
    for q in range(2, 65):
        rho, cs = j_coefficients(q)
        assert q+rho-(q-1)*cs[0] == 1+(q*q+q-1)*rho > 0
        assert q+rho-cs[-1] == q-2-F(1,q)+2*rho >= 0
    # q^3-q^2-q+1=(q-1)^2(q+1), and q>=3 in the second comparison.
    assert 1-F(1,3)-F(2,27) > 0
    count = 0
    for g in range(3, 17):
        q = g-1
        for mask in range(2, 1 << g):
            if not mask & 2:
                continue
            k = mask.bit_count()
            comp = [i for i in range(g) if not mask >> i & 1]
            n = len(comp)
            tails = {(i-1) % g for i in comp}
            m = sum((mask >> h) & 1 for h in tails)
            assert len(tails) == n and 0 not in tails and m <= min(k,n)
            assert q+1-n == k and k+n-m >= n
            if 2*k <= g:
                assert n >= k and g-m >= n
            count += 1
    print("A: majority obstruction, subsets containing label 1", count)


def j_dense():
    # All central sites active. Exterior variables eliminated by (A9).
    stats = [0, 0]
    for q in range(2, 10):
        g = q+1
        rho, cs = j_coefficients(q)
        for variant in range(4):
            for shift in (0, 16, -24):
                a = template(g+2, variant)
                for i in (g, g+1):
                    a[i][i] = (a[i][i][0]+shift, 0)
                def bounds(sites):
                    return enclosure(a, sorted(sites), 68)
                rim = set(range(g))
                block = set(range(g+2))
                slo, shi = bounds(block)
                dlo, dhi = bounds(rim)
                ylo, yhi = bounds(rim | {g})
                zlo, zhi = bounds(rim | {g+1})
                delta_lo = max(ylo, zlo)-dhi
                delta_hi = max(yhi, zhi)-dlo
                tlo, thi = slo-dhi, shi-dlo
                debt_lo = (q+rho)*(dlo-thi)-cs[0]*delta_hi
                debt_hi = (q+rho)*(dhi-tlo)-cs[0]*delta_lo
                assert tlo > delta_hi > 0 and delta_lo > 0
                if debt_hi <= 0:
                    stats[0] += 1
                    continue
                assert debt_lo > 0
                lower = (q-1)*tlo+delta_lo+F(debt_lo, cs[-1])
                upper = min(q*bounds({(i+1) % g, g} | ({g+1} if i else set()))[1]
                            - bounds(block-{i})[0] for i in rim)
                assert upper < lower
                stats[1] += 1
    print("A: dense (7.2) blocks excluded by exterior / interior", stats)


def check_loads():
    trials = 0
    for q in range(2, 14):
        g = q+1
        for b in range(1, 8):
            n = q*b+1
            counts = [0]*n
            for h in range(n):
                tails = {(h+j*b) % n for j in range(q)}
                arcs = [(i+k) % n for i in tails for k in range(1, b+1)]
                assert len(arcs) == n-1 and set(arcs) == set(range(n))-{h}
                for i in tails:
                    counts[i] += 1
                for z in range(n):
                    assert sum((z+k) % n in tails for k in range(b)) <= 1
            assert counts == [q]*n and 1+q*b == n
            trials += 1
        # All nonempty incidence subsets of size at most floor(g/2).
        loads = 0
        for h in range(g):
            tails = ((1 << g)-1) ^ (1 << ((h-1) % g))
            excess = [max(0, (s & tails).bit_count()-1)
                      for s in range(1, 1 << g) if s.bit_count() <= g//2]
            loads += sum(sorted(excess, reverse=True)[:2])
        assert loads <= g*(q-1)
    print("A: tiled interval systems", trials, "complete subset families", 12)


def check_interaction():
    # A rank-one complex column, reused in two shared directions.
    # The rim numerator is 11' (so its minimum is zero and A_ii=1/8).
    # For size g, ell_i = ||col_i||^2/sum ||col_j||^2.
    trials = arms = 0
    for g in range(3, 11):
        for variant in (0, 1):
            pair = [g, g+1]
            rim = list(range(g))
            a = [[(int(i < g and j < g), 0) for j in range(g+2)] for i in range(g+2)]
            a[g][g], a[g+1][g+1] = (3, 0), (-5, 0)
            a[g][g+1], a[g+1][g] = (1, 1), (1, -1)
            norms = []
            for i in rim:
                u, v = 1+i % 2, (i % 3-1)*variant
                norms.append(u*u+v*v)
                a[i][g], a[i][g+1] = (u, v), (-v, u)
                a[g][i], a[g+1][i] = (u, -v), (-v, -u)
            s = enclosure(a, rim+pair, 62)
            d = enclosure(a, rim, 62)
            y = enclosure(a, pair, 62)
            x = enclosure(a, [0], 62)
            low = s[0]-d[1]-y[1]
            assert low > 0 and x[1] < g
            beta = 0
            for i in rim:
                arm = enclosure(a, pair+[i], 62)[1]-y[0]-x[0]
                assert arm > 0 and arm*sum(norms) < x[0]*norms[i]*low
                beta += arm
                arms += 1
            assert beta < g*low
            trials += 1
    print("A: strict rank and spread comparisons", trials, "blocks", arms, "individual arms")


def check_resolvent():
    # Realification allows entirely rational symmetric Schur complements.
    def real_matrix(a, subset):
        idx = [(u, i) for u in (0, 1) for i in subset]
        return [[a[i][j][0] if u == v else (u-v)*a[i][j][1]
                 for v, j in idx] for u, i in idx]

    def inverse_tail(a, indices):
        n = len(a)
        mat = [[F(8*(i == j)-v) for j, v in enumerate(row)] +
               [F(8*(i == j)) for j in indices] for i, row in enumerate(a)]
        for j in range(n):
            p = mat[j][j]
            assert p > 0
            mat[j] = [F(r, p) for r in mat[j]]
            for i in range(n):
                if i != j and mat[i][j]:
                    r = mat[i][j]
                    mat[i] = [u-r*v for u, v in zip(mat[i], mat[j])]
        return [mat[i][n:] for i in indices]

    def is_pos(a):
        assert a == [list(row) for row in zip(*a)]
        while a:
            p = a[0][0]
            assert p > 0
            a = [[u-F(row[0]*v, p) for u, v in zip(row[1:], a[0][1:])] for row in a[1:]]

    def exp_tail(a, indices, degree=56):
        n = len(a)
        w = max(sum(map(abs, row)) for row in a)
        assert w < 8*(degree+2)
        err = F(F(w**(degree+1), 8**(degree+1)*factorial(degree+1)), 1-F(w, 8*(degree+2)))
        p = [[int(i == j) for j in indices] for i in range(n)]
        total = [p[i] for i in indices]
        for t in range(1, degree+1):
            cols = list(zip(*p))
            p = [[sum(x*y for x, y in zip(row, col)) for col in cols] for row in a]
            total = [[8*t*x+y for x, y in zip(row, p[i])] for row, i in zip(total, indices)]
        return [[F(v, 8**degree*factorial(degree)) for v in row] for row in total], err

    trials = 0
    for n in range(5, 10):
        for variant in (0, 2):
            a = template(n, variant)
            # Dense rank-two interaction; m=1 is an admissible common scale.
            for i in range(n):
                a[i][i] = (-32 if i < n-2 else -12, 0)
            s = enclosure(a, list(range(n)), 64)
            d = enclosure(a, list(range(n-2)), 64)
            assert s[1] < 2 and s[1]-d[0] < 1
            ind = [n-2, n-1, 2*n-2, 2*n-1]
            r = inverse_tail(real_matrix(a, range(n)), ind)
            is_pos([[int(i == j)-r[i][j] for j in range(4)] for i in range(4)])
            for h in range(n-2):
                subset = [i for i in range(n) if i != h]
                k = n-1
                part, err = exp_tail(real_matrix(a, subset), [k-2, k-1, 2*k-2, 2*k-1])
                is_pos([[r[i][j]-part[i][j]-int(i == j)*err for j in range(4)] for i in range(4)])
                trials += 1
    print("A: exact Loewner comparisons on dense single deletions", trials)


def check_chain_enumeration():
    # Exhaust all initial samples and sum their probabilities. Earlier tests
    # strictly precede each chain start, even after a prescribed d-head miss.
    total = 0
    for t, s in ((16, 4), (16, 10), (12, 12)):
        for n in (9, 13):
            u = F(t-1, t)
            reach = [(1 << i) - (1 << (i-s+1)) if i >= s-1 else 0 for i in range(n)]
            prob = sample_sum = miss_sum = 0
            wide = (1 << (n-1)) | (1 << (n-2))
            for sample in range(1 << n):
                weight = (t-1)**(n-sample.bit_count())
                lengths = []
                for i, mask in enumerate(reach):
                    if not mask or mask & sample:
                        lengths.append(1)
                    else:
                        lengths.append(1 + lengths[(mask & -mask).bit_length()-1])
                prob += weight
                sample_sum += weight*sum(lengths[i] for i in range(n) if sample >> i & 1)
                if not sample & wide:
                    miss_sum += weight*lengths[n-2]
                total += 1
            bound = F(1, 1-u**(s-1))
            assert prob == t**n
            assert sample_sum*t <= prob*n*bound
            assert miss_sum <= prob*u**2*bound
    print("B*: exhaustive Bernoulli subsets for descending repairs", total)


def _b_cut_survives(d, q, a, b, c, m):
    """Necessary relaxed inequalities for a first deficit at degree d."""
    floor = q * (d - 1) + 1
    if a + c * (b - 1) < floor:
        return False
    if c > q:
        return True
    u = min(c, d - 1)
    assert u >= 2
    for r in range(2, u + 1):
        k1 = a - r + (c - r) * (b - 1) + r - 1
        k2 = a - u + (c - u) * (b - 1)
        if (u - r) * k1 + (r - 1) * k2 + (u - 1) * m * (r - 1) < (u - 1) * floor:
            return False
    return True


def _b_copy_floor(d, cut, marked):
    """First order compatible with the gap count, for the three odd tables."""
    q = 2 * d - 7
    a = (q // 2) * d
    groups = 2 * d - cut
    order = q * d
    while True:
        added = order - (a - cut) - marked
        assert added > 0
        if added**2 + groups * (added + marked * (marked + 1)) <= groups * order * (order - q * d):
            return order
        order += 1


def check_b():
    # Identity for the continuous maximum as a polynomial in w.
    # Clearing 324 w^2 gives degree four. Five arguments suffice.
    for residue in (-1, 0, 1):
        for w in range(1, 6):
            d = w + 2
            r = Fraction(w + residue, 3)
            val = -2 * d - F(r**2, w) + (d + 1) * r + (d - 1 - r + F(r**2, 2 * w))**2
            poly = (277 * w**4 + (108 + 4 * residue) * w**3
                    + (-972 + 108 * residue + 42 * residue**2) * w**2
                    - 8 * residue**3 * w + residue**4)
            assert 324 * w**2 * val == poly
    cases = 0
    exceptions = []
    flat = []
    for d in range(8, 19):
        for h in (5, 6, 7):
            q = 2 * d - h
            ell = (q + 1) // 2
            horizons = [(ell, 1)] if h <= 6 else [(ell - 1, 1), (ell, 2)]
            for j, deficit in horizons:
                for b in range(1, d):
                    a = j * d - deficit - b
                    for c in range(1, 2 * d - deficit - b + 1):
                        cases += 1
                        m = 3 * d - deficit - b - c
                        if _b_cut_survives(d, q, a, b, c, m):
                            assert d - b in (3, 4) and a <= q * (d - b)
                            exceptions.append((d, q, j, deficit, b, c, a))
            if h == 7:
                for c in range(1, d + 1):
                    if _b_cut_survives(d, q, (ell - 1) * d, d - 1, c, 2 * d - c):
                        flat.append((d, c))
    assert exceptions == [(8, 9, 4, 1, 5, 10, 26), (8, 9, 5, 2, 4, 10, 34)]
    assert flat == [(8, 8), (9, 9), (10, 10)]
    for d, expected in ((8, (75, 77, 1)), (9, (103, 104, 20)), (10, (134, 136, 46))):
        u, r = d - 1, d // 2
        a = (d - 4) * d
        low1 = _b_copy_floor(d, r, r)
        low2 = _b_copy_floor(d, u, 0)
        k1, k2 = a + (d - r) * u, a - u + (d - u) * u
        separation = (u - r) * (low1 - k1) + r * (low2 - k2) - u * d * r
        assert (low1, low2, separation) == expected
    # Independent checks of every per-row incidence count in bounded cut sizes.
    counts = 0
    for u in range(2, 32):
        for loss in (0, 1):
            for r in range(1 + loss, u):
                for t in range(u - r + 1):
                    for first in range(r + 1):
                        left = (u - r - t) * max(0, first - loss) + (r - loss) * max(0, first + t - loss)
                        assert left <= (u - loss) * (r - loss)
                        counts += 1
    print("B: two-cut parameter boxes", cases, "degree-growth exclusions", len(exceptions),
          "flat tables", len(flat), "row inequalities", counts, "polynomial identities", 15)


def check_quadratic():
    # Outside this finite triangle, the linear theorem applies.
    def poly(h):
        return 47 * 17 * h * h - 81 * (162 * h - 280)
    assert poly(15) > 0 and poly(16) > poly(15)
    cases = pairs = odd = even = 0
    summary = []
    for h in range(8, 15):
        start = 17 * h * h // 81 + 1
        stop = (162 * h - 281) // 47
        totals = []
        for d in range(start, stop + 1):
            pairs += 1
            q = 2 * d - h
            assert q >= d and 17*h*h < 81*d and 162*q < 277*d-280
            ell = (q+1)//2
            for j, e in ((ell-1, 1), (ell, 2), (ell, 1)):
                boxes = []
                for b in range(1, d):
                    for c in range(1, 2*d-e-b+1):
                        a, m = j*d-e-b, 3*d-e-b-c
                        cases += 1
                        if _b_cut_survives(d, q, a, b, c, m):
                            boxes.append((b, c))
                if (j, e) != (ell, 1):
                    assert not boxes
            totals.append(len(boxes))
            for b, c in boxes:
                if h % 2:
                    assert b != d-1
                    odd += 1
                    continue
                assert c <= q
                even += 1
                a, m = ell*d-1-b, 3*d-1-b-c
                u = min(c, d-1)
                def needed(s, t):
                    groups = c-s+m
                    order = q*d-1
                    while True:
                        added = order - (a-s) - t
                        assert added >= 0 and groups > 0
                        if added**2+groups*(added+t*(t+1)) <= groups*order*(order-q*d+1):
                            return order
                        order += 1
                for r in range(1, u+1):
                    n1, n2 = needed(r, r), needed(u, 0)
                    k1, k2 = a+(c-r)*b, a-u+(c-u)*b
                    if (u-r)*(n1-k1)+r*(n2-k2) > u*m*r:
                        break
                else:
                    raise AssertionError((h, d, b, c))
        summary.append((h, start, stop, totals))
    print("B: strict quadratic comparison", pairs, "pairs", cases, "boxes", odd, "odd", even, "even")
    print("B: counts by gap", summary)


def check_b_selection():
    coeff = {}
    for t, s in ((16, 4), (16, 10), (12, 12)):
        u = Fraction(t - 1, t)
        k = t * u**t
        g = F(1, 1 - u**(s - 1))
        alpha = F(1 + g, t)
        assert t < 92 and 92 * (1 + g) * u**92 <= k
        assert k == (t - 1) * u**(t - 1)
        assert alpha > F(k, 92) and 1 + g > alpha + F(k, 92)
        coeff[t, s] = alpha, k, g
    a, k, _ = coeff[16, 4]
    b, _, _ = coeff[16, 10]
    p, h, g = coeff[12, 12]
    for q in (180, 181):
        values = ((q + 11) * a + k, (2 * q + 5) * b + k,
                  F((3 * q + 21) * p, 2) + (3 + Fraction(2, 92)) * h,
                  14 * (1 + g) + (q + 3) * p + 2 * h)
        margins = [Fraction(q - 5, 2) - x for x in values]
        if q == 180:
            first = margins
            assert all(x > 0 for x in margins)
        else:
            assert all(y > x for x, y in zip(first, margins))
    print("B*: descending samples, 3 parameter pairs, four increasing margins x100 rounded down",
          [int(100 * x) for x in first])


def check_b_traps():
    # Record horizon, two radii counted with multiplicity, and the exact
    # charge bound. The choices w=g+1 allow every claimed missing count.
    cases = tight = 0
    for q in range(180, 4097):
        g = q + 1
        radii = q // 2, q - q // 2
        assert max(radii) + 12 <= q
        for d in (g, g + 1, g + 2):
            assert 2 * (d * (q // 2 - 1) - q + 1) > d * (q - 5)
            for w in range(g, d + 1):
                for missing in range(1 if w == g else 12):
                    gain = sum(w * (j - 1) - missing for j in radii)
                    charges = 0
                    for j in radii:
                        s = q - j
                        assert s + 1 <= max(radii) + 1
                        floor = d - 1 + s * d - s
                        charges += q * d - w - floor
                    margin = (w - d) * q + 2 * d - 2 - q - 2 * missing
                    assert gain - charges == margin > -w
                    cases += 1
        # A g-cycle of g-cycles with complete forward joins, d=q+2.
        # Each seeded layer consists of one entire cyclic cell.
        n, d = g * g, g + 1
        assert n == q * d + 1
        for j in radii:
            assert j < g and j + 1 < g
            ordinary = j + j * g
            records = j - 1
            assert ordinary == j * d + j - 1 - records
            excluded = g + (q - j + 1) * g
            assert n - excluded == g * records
        tight += 1
    # Direct reach and charge identities on smaller copies of the same family.
    examples = 0
    for q in range(2, 15):
        g, d = q + 1, q + 2
        cells = [set(range(a * g, (a + 1) * g)) for a in range(g)]
        graph = [cells[(a + 1) % g] | {a * g + (x + 1) % g}
                 for a in range(g) for x in range(g)]
        assert all(len(out) == d for out in graph)
        for j in (q // 2, q - q // 2):
            counts = [0] * g
            for root in range(g * g):
                ball = set()
                layer = {root}
                seed = cells[(root // g + 1) % g]
                for s in range(1, j + 1):
                    layer = set().union(*(graph[x] for x in layer)) - ball
                    ball.update(layer)
                    assert root not in ball and len(ball) == s * d
                    if s < j:
                        trap = (root // g + s) % g
                        assert seed == cells[trap] and seed <= ball
                        counts[trap] += 1
                        seed = set().union(*(graph[x] for x in seed)) - seed
                assert len(ball) == j * d
            assert counts == [g * (j - 1)] * g
        examples += 1
    print("B*: two-horizon trap budgets", cases, "tight calibrations", tight,
          "explicit cycle joins", examples)


# C. The two incidence partitions, their equality conditions and separations.
def c_transpose(rows):
    pred = [set() for _ in rows]
    for i, row in enumerate(rows):
        assert i not in row
        for j in row:
            pred[j].add(i)
    return pred


def c_parts(fibres):
    parent = list(range(len(fibres)))

    def root(i):
        while parent[i] != i:
            parent[i] = parent[parent[i]]
            i = parent[i]
        return i

    for row in fibres:
        if row:
            i = next(iter(row))
            for j in row:
                parent[root(j)] = root(i)
    blocks = {}
    for i in range(len(parent)):
        blocks.setdefault(root(i), set()).add(i)
    return list(blocks.values())


def c_geometry(rows, pred, q):
    # One forward and one reverse traversal certify strength.
    for rel in (rows, pred):
        seen = {0}
        new = {0}
        while new:
            new = set().union(*(rel[i] for i in new)) - seen
            seen.update(new)
        assert len(seen) == len(rel)
    # A return of length <= q would be encountered by this BFS.
    for x in range(len(rows)):
        seen = new = {x}
        for _ in range(q):
            hit = set().union(*(rows[i] for i in new))
            assert x not in hit
            new = hit - seen
            seen = seen | new
            if not new:
                break
    # Any proper module in a strong graph fits in one output.
    # A module within S survives as a subset of a single signature class.
    work = [row for row in rows if len(row) > 1]
    while work:
        block = work.pop()
        groups = {}
        for i in block:
            key = frozenset(rows[i] - block), frozenset(pred[i] - block)
            groups.setdefault(key, set()).add(i)
        assert len(groups) > 1, "proper module"
        work.extend(part for part in groups.values() if len(part) > 1)


def c_instance(q, m, family):
    length, k = 2 * (q + 1), 2 * q + 1
    rows = []

    def new(count):
        start = len(rows)
        rows.extend(set() for _ in range(count))
        return list(range(start, start + count))

    x, y, w = new(m), new(m), new(m - 1)
    fan = set(x + y + w)
    z = new(length + 1)
    t = z[0]
    for i in fan:
        rows[i].add(t)
    for i in range(m):
        rows[x[i]].add(y[i])
        if i + 1 < m:
            rows[x[i]].update((x[i + 1], w[i]))
            rows[x[i + 1]].add(w[i])
    if family == 1:
        for i in range(length):
            rows[z[i]].add(z[i + 1])
        rows[x[0]].update(z[1:])
        r, u, v = [z[-1]] + new(k), new(k), new(k)
        for i in range(k):
            rows[r[i]].update((r[i + 1], u[i], v[i]))
            rows[u[i]].update((t, x[1]))
            rows[v[i]].update((t, x[2]))
        rows[r[k]].update((t, x[0]))
        selected = r[:-1]
    else:
        z.extend(new(1))
        for i in range(length + 1):
            rows[z[i]].update(z[i + 1:i + 3])
        rows[x[0]].add(z[1])
        selected = new(k)
        rows[z[-1]].update(selected)
        rows[selected[0]].update([t] + x)
        for j in range(1, k):
            rows[selected[j]].add(x[j - 1])
    return rows, fan, y, z, selected


def c_separation(q, m, family):
    from fractions import Fraction
    rows, fan, y, z, selected = c_instance(q, m, family)
    pred = c_transpose(rows)
    c_geometry(rows, pred, q)
    n, t, k = len(rows), z[0], len(selected)
    degrees = list(map(len, rows))
    indegrees = list(map(len, pred))
    assert len(set(degrees)) > 1 and len(set(indegrees)) > 1
    assert indegrees[t] > degrees[t] and 1 + q * indegrees[t] > n
    assert n - len(fan) < 10 * (q + 1) and fan <= pred[t]
    assert pred[y[0]] < pred[t] and y[0] in pred[t]
    min_degree = min(indegrees)
    assert min_degree == 1 and all(indegrees[i] == min_degree for i in y)
    # No nonincreasing, tie-preserving function of indegree, nor any Pillar 103 D law.
    assert 2 * m > m + n - len(fan)
    low = {i for i, d in enumerate(degrees) if d == 1}
    s = len(low)
    assert s >= 2 * m - 1 and s >= 2 * q
    assert Fraction(s, n) - Fraction(len(low - fan), s - q) > Fraction(1, 2)
    h, tails = c_parts(rows), c_parts(pred)
    chosen = set(selected)
    loads = [(j in chosen) + q * len(chosen & fibre) for j, fibre in enumerate(pred)]
    assert k == 2 * q + 1 and max(loads) < k
    if family == 1:
        assert all({i} in tails for i in chosen)
        assert all(2 * len(part & pred[t]) > len(part) for part in h)
        assert max(loads) <= q + 1
        disjoint = chosen
    else:
        assert chosen in h and max(loads) <= 2 * q
        a = z[-1]
        assert {a} in tails and len(tails) == 2
        total = sum(degrees) - degrees[a]
        hits = sum(degrees[i] for i in pred[t])
        assert total - hits == 2 * (len(z) - 2) + k
        assert pred[selected[0]] == {a} and degrees[selected[0]] == m + 1
        # Compare the exact lower and upper bounds on b from the two columns.
        assert Fraction(q - 1, q * total - degrees[selected[0]]) > Fraction(
            1, q * hits + degrees[t])
        disjoint = chosen - {selected[0]}
    assert len(disjoint) >= q + 1 and all(len(disjoint & fibre) <= 1 for fibre in pred)
    return n


def c_energies(rows, prices):
    # Direct ordered entries of the commutators (cleared by 1+d_i),
    # backward moments, and independent pair expansion of both.
    from fractions import Fraction
    pred = c_transpose(rows)
    n = len(rows)
    a = [Fraction(prices[i], max(1, len(rows[i]))) for i in range(n)]
    comm = sum((prices[j] - prices[k]) ** 2 for row in rows for j in row for k in row)
    disp = sum(len(f) * sum(a[i] ** 2 for i in f) - sum(a[i] for i in f) ** 2
               for f in pred)
    assert comm == 2 * sum(len(pred[i] & pred[j]) * (prices[i] - prices[j]) ** 2
                           for i in range(n) for j in range(i))
    assert disp == sum(len(rows[i] & rows[j]) * (a[i] - a[j]) ** 2
                       for i in range(n) for j in range(i))
    assert (comm == 0) == all(len({prices[i] for i in b}) == 1 for b in c_parts(rows))
    assert (disp == 0) == all(len({a[i] for i in b}) == 1 for b in c_parts(pred))
    return comm, disp


def check_c():
    graphs = vertices = calibrations = 0
    for q in range(2, 11):
        for family in (1, 2):
            vertices += c_separation(q, 100 * (q + 1), family)
            graphs += 1
        for d in range(1, 6):
            n = q * d + 1
            rows = [{(i + j) % n for j in range(1, d + 1)} for i in range(n)]
            assert all(1 + q * len(row) == n for row in rows + c_transpose(rows))
            assert c_energies(rows, [1] * n) == (0, 0)
            costs = c_energies(rows, list(range(1, n + 1)))
            assert all((value > 0) == (d > 1) for value in costs)
            calibrations += 1
    for mask in range(64):
        # Arbitrary three-vertex incidences, including sinks and isolated vertices.
        rows = [{(i + j + 1) % 3 for j in range(2) if mask >> (2 * i + j) & 1}
                for i in range(3)]
        c_energies(rows, [2, 3, 5])
        c_energies(rows, [1, 1, 1])
        c_energies(rows, [max(1, len(row)) for row in rows])
    print("C: prime strict separations", graphs, "vertices", vertices,
          "positive equality cases", calibrations, "incidence masks", 64)


def main():
    if not __debug__:
        raise RuntimeError("Assertions are required")
    assert sys.dont_write_bytecode
    tree = ast.parse(Path(__file__).read_text(encoding="utf-8"))
    for node in ast.walk(tree):
        assert not isinstance(node, ast.Constant) or not isinstance(node.value, (float, complex))
        assert not isinstance(node, ast.Name) or node.id not in {"eval", "exec"}
        assert not isinstance(node, ast.Div)
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Pow):
            if isinstance(node.right, ast.UnaryOp) and isinstance(node.right.op, ast.USub):
                assert isinstance(node.left, ast.Name) and node.left.id == "c"
    check_cover()
    check_resolvent()
    check_loads()
    check_elimination()
    j_dense()
    check_interaction()
    check_majority()
    check_j_orbits()
    check_b()
    check_quadratic()
    check_b_selection()
    check_chain_enumeration()
    check_b_traps()
    check_c()
    assert not Path(__file__).parent.joinpath("__pycache__").exists()
    print("All exact checks passed.")


if __name__ == "__main__":
    main()
