"""Finite, exact checks for DATG 60. Run with assertions enabled."""
from collections import deque
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import gcd, prod


def transpose(out):
    ins = [set() for _ in out]
    for i, row in enumerate(out):
        for j in row:
            ins[j].add(i)
    return ins


def distances(out):
    result = []
    for r in range(len(out)):
        row = [-1] * len(out)
        row[r] = 0
        queue = deque([r])
        while queue:
            i = queue.popleft()
            for j in out[i]:
                if row[j] == -1:
                    row[j] = row[i] + 1
                    queue.append(j)
        result.append(row)
    return result


def check_graph(out, q, prime=True, irregular=True):
    n = len(out)
    rev = transpose(out)
    d = distances(out)
    assert all(min(row) == 0 for row in d)
    assert min(d[j][i] + 1 for i, row in enumerate(out) for j in row) > q
    if irregular:
        assert all(len(set(map(len, side))) > 1 for side in [out, rev])
        assert any(len(out[i] & out[j]) != len(rev[i] & rev[j])
                   for i in range(n) for j in range(n))
    if prime:
        for a, b in combinations(range(n), 2):
            seen, todo = {a, b}, [b]
            while todo and len(seen) < n:
                i = todo.pop()
                add = ((out[a] ^ out[i]) | (rev[a] ^ rev[i])) - seen
                todo.extend(add)
                seen.update(add)
            assert len(seen) == n
    return rev, d


def scores(out, q, w):
    return [w[i] + q * sum(w[j] for j in row) for i, row in enumerate(out)]


def check_f1(out, q, p, rev, d):
    for y in range(len(out)):
        payment = sum(p[i] for i in range(len(out))
                      if d[i][y] + d[y][i] == q + 1 and i not in rev[y])
        assert payment >= (q - 1) * sum(p[i] for i in rev[y])


def solve(out, q, b):
    size = len(out)
    mat = [[F(int(i == j) + q * int(j in out[i])) for j in range(size)]
           + [F(b[i])] for i in range(size)]
    for i in range(size):
        j = next(t for t in range(i, size) if mat[t][i])
        mat[i], mat[j] = mat[j], mat[i]
        mat[i] = [x / mat[i][i] for x in mat[i]]
        for t in range(size):
            if t != i and mat[t][i]:
                z = mat[t][i]
                mat[t] = [x - z * y for x, y in zip(mat[t], mat[i])]
    return [row[-1] for row in mat]


def characteristic(matrix, indices, x):
    total = 0
    for perm in permutations(indices):
        inversions = sum(a > b for a, b in combinations(perm, 2))
        total += (-1) ** inversions * prod(
            x * int(i == j) - matrix[i][j] for i, j in zip(indices, perm))
    return total


def spectral_check():
    c = F(11, 10)
    gap = 2 * (c**6 + c**-6) - (c + c**8 + c**-9) - 1
    assert gap == F(1033590273836429, 235794769100000000) > F(1, 250)
    assert c**8 > 2 and c < 2
    for q in range(2, 65):
        k = 10000 * q
        b2 = F(k*k - 1, 2)
        r = F(-12, k+1)
        # Rational similarity by diag(b,1,1,1), where b^2=b2.
        mat = [[1, 1, 1, r], [b2, 0, -1, 6],
               [b2, -1, 0, 6], [r*b2, 6, 6, 0]]
        coupling = F(144*k, k+1)
        assert r*r*b2 + 72 == coupling
        # Five evaluations determine a polynomial of degree <= 4.
        for x in (-3, -1, 0, 2, 11):
            assert characteristic(mat, (0, 1, 2, 3), x) == (
                (x-k)*(x-1)*(x*x+k*x-coupling))
            assert characteristic(mat, (0, 1, 2), x) == (x-1)*(x*x-k*k)
            assert characteristic(mat, (1, 2, 3), x) == (x-1)*(x-8)*(x+9)
            for j in (1, 2):
                assert characteristic(mat, (j, 3), x) == x*x - 36
        assert (q-1)*F(144, 10*(k+1)) < F(1, 600)
        # Exact finite scale in A11; only the *bound* 2^k is needed.
        d = q << (k+20)
        n = q*d+1
        size = n+q
        m = n-2
        scale = m*(1 + (k+1)**2 * (q*d) + 8*size)
        assert scale // m - 1 - (k+1)**2 * (q*d) == 8*size
        assert n-2 > d and size >= q*d and size >= 4
        # N*2^(-N) <= 1/N, using the elementary induction in the paper.
        assert 4*F(1, 10*q*q*2**20) + F(1, q*q*2**20) <= F(2, q*q*2**20)
        budget = F(16+2*(q+1)**2, q*q*2**20)
        assert budget < F(9, 2**20) < F(1, 250) - F(1, 600)
    print("A4-A13: spectra, strict rational gap and finite error budget passed.")


def core(q, d):
    n = q*d+1
    rows = [{(i+j) % n for j in range(1, d+1)} | {n} for i in range(n)]
    rows += [{n+j+1} for j in range(q-1)] + [set(range(n))]
    return rows, [1]*n + [n]*q


def lift_check():
    for q in range(2, 10):
        for d in (2, 3, 5):
            n = q*d+1
            base, p = core(q, d)
            mass = sum(p)
            assert scores(base, q, p) == scores(transpose(base), q, p) == [mass]*len(p)
            special = {d: 2, 2*d: 3, n: 4}
            pool = set(range(n)) - special.keys()

            def active(s):
                return tuple(sorted(([1] if pool <= s else []) +
                                    [j for i, j in special.items() if i in s]))

            # Recompute (A9) for independent basis variables F(T), ignoring F(empty).
            counts = {}
            for i, row in enumerate(base):
                for t, sign in [(active(row), q), (active(set(range(len(p))) - {i}), -1)]:
                    if t:
                        counts[t] = counts.get(t, 0) + sign*p[i]
            assert counts == {(1, 2, 3): (q-1)*n, (1, 2, 3, 4): -(q-1)*n,
                              (2, 4): q*d, (3, 4): q*d, (4,): q*(n-2*d),
                              (2, 3, 4): -(n-2), (1, 3, 4): -1, (1, 2, 4): -1}
            if d == 2:
                w = [F(z, mass) for z in p]
                s = [F((i+1)**2, q+1) - 1 for i in range(len(p))]
                mean = sum(x*y for x, y in zip(w, s))
                u = solve(base, q, [mean-x for x in s])
                assert not sum(u)
                t = 1 + max(abs(x)/y for x, y in zip(u, w))
                z = [x+t*y for x, y in zip(u, w)]
                assert min(z) > 0
                assert all(r+x-sum(z) == mean for r, x in zip(scores(base, q, z), s))
            for split in (False, True):
                rows = [row.copy() for row in base]
                pp = [2*x for x in p]
                if split:
                    clone = len(rows)
                    for row in rows:
                        if 0 in row:
                            row.add(clone)
                    rows.append(rows[0].copy())
                    pp[0] = 1
                    pp.append(1)
                rows[0].add(len(rows))
                rows.append({n, n+1})
                pp.append(0)
                rev, dist = check_graph(rows, q)
                check_f1(rows, q, pp, rev, dist)
                dual = scores(rev, q, pp)
                slack = {len(rows)-1} | ({0, clone} if split else set())
                assert max(dual) == sum(pp)
                assert {j for j, x in enumerate(dual) if x < sum(pp)} == slack
                if not split:
                    assert min(scores(rows, q, pp)) == sum(pp)
                    assert scores(rows, q, pp)[-1] > sum(pp)
                # Exact local-product checks using the first-coordinate reduction.
                labels = list(range(n)) + [n+i for i in range(q) for _ in range(n)]
                for y, source in enumerate(rev):
                    phase = 0 if y < n or y >= len(base) else y-n+1
                    if y == len(rows)-1:
                        phase = 1
                    center = y if y < n else 0
                    for h, label in enumerate(labels):
                        if label in source:
                            a, b = divmod(h, n)
                            step = (a-phase) % (q+1)
                            assert step == q or (step == 0 and phase == 0
                                                 and 1 <= (center-b) % n <= d)
                assert q*d < n
    print("A3, A9, A17: incidence counts, correction, primes, F1 and product tests passed.")



def joint_checks():
    for q in range(2, 14):
        g = q+1
        for length in (q+2, 2*q+5):
            # y=0, x=1, z=2
            n = q+length+1
            rows = [set() for _ in range(n)]
            short = list(range(3, q+2))
            long_path = list(range(q+2, n))
            for interior in (short, long_path):
                path = [0] + interior + [1]
                for i, j in zip(path, path[1:]):
                    rows[i].add(j)
            rows[1] = {0, 2}
            rows[2] = {0}
            p = [2, 1, 1] + [2]*(q-1) + [1]*(length-1)
            rev, d = check_graph(rows, q)
            assert max(scores(rev, q, p)) < sum(p) or (
                max(scores(rev, q, p)) == sum(p) and min(scores(rev, q, p)) < sum(p))
            for y in range(n):
                ranks = [{i for i in range(n) if d[i][y] == j} for j in range(q+1)]
                assert ranks[1] == rev[y]
                demand = sum(p[i] for i in rev[y])
                available = {i for i in range(n) if d[i][y]+d[y][i] == g and i not in rev[y]}
                assert (bool(available) == (y in {0, 1, *short}))
                if y == 0:
                    assert available == set(short)
                    assert sum(p[i] for i in available) == (q-1)*demand
                    assert not rev[2] & ranks[2]
                else:
                    for j in range(3, q+1):
                        assert sum(p[i] for i in ranks[j]) >= demand
                    for r in range(1, len(rev[y])+1):
                        for subset in combinations(rev[y], r):
                            neighbors = set.union(*(rev[i] for i in subset)) & ranks[2]
                            assert sum(p[i] for i in neighbors) >= sum(p[i] for i in subset)
            assert set.union(*(rev[y] for y in [2]+long_path)) >= {0, 1}
        # The long shortcut cycle in section 6.
        n = 2*g+3
        rows = [{(i+1) % n} for i in range(n)]
        rows[0].add(2)
        check_graph(rows, g)
        for r in range(n):
            y, used = r, set()
            for _ in range(q):
                assert r not in rows[y] and used.isdisjoint(rows[y])
                used.update(rows[y])
                y = 2 if not y else (y+1) % n
    print("C1-C3 and section 6: matched ranks, shortest returns and windows passed.")


def quotient_checks():
    seen = 0
    for q in range(2, 18):
        for u, t in product(range(1, 9), repeat=2):
            if u > t or gcd(u, t) != 1:
                continue
            for a in range(1, 34):
                for b in range(a, 34):
                    h, remainder = divmod(q*q*u*t*a*b-q-1, q*u*t*(a+b)-u-t)
                    if remainder or h < a+b or q*a <= h or u*a < 2 or h*(u+t) < 2*q+1:
                        continue
                    assert (q*a-h)*(q*b-h)*u*t - (h*u-1)*(h*t-1) == q
                    assert 0 < 2*(h*(a+b)-q*a*b) < a+b
                    assert b > a >= 2 and 5*h > 6*q
                    seen += 1
    for q in range(5, 202, 2):
        a = (3*q+3)//2
        b = a+1
        h = (3*q*q+4*q+1)//4
        assert a+b < h < q*a and h*(a+b)-q*a*b == q+1
        assert 4*h-1-3*q*(q+1) == q and 2*(q+1) < a+b
    assert seen
    print("P7-P9: quotient arithmetic passed;", seen, "bounded count tuples, no graph assumption.")


def reversal_checks():
    for q in range(2, 13):
        g = q+1
        rows = []
        for i in range(g):
            nxt = (i+1) % g
            rows.extend([{3*nxt, 3*nxt+1}, {3*i, 3*nxt, 3*nxt+2}, {3*i, 3*nxt}])
        rev, d = check_graph(rows, q)
        centers = [1, 0, 0]*g
        assert min(scores(rows, q, centers)) == max(scores(rev, q, centers)) == g
        assert min(scores(rev, q, [q-1, q, 0]*g)) == q*q
        assert max(scores(rows, q, [0, q, q-1]*g)) == q*q < (2*q-1)*g
        back = distances(rev)
        for i in range(3*g):
            assert all(d[i][j] == back[j][i] for j in range(3*g))
            remaining = set(range(3*g)) - {i}
            todo = [remaining.pop()]
            while todo:
                v = todo.pop()
                add = (rows[v] | rev[v]) & remaining
                remaining.difference_update(add)
                todo.extend(add)
            assert not remaining
    # Exhaust every orientation of two triangles with a common vertex.
    pairs = [(0, 1), (1, 2), (2, 0), (0, 3), (3, 4), (4, 0)]
    good = 0
    for signs in product((0, 1), repeat=6):
        graph = [set() for _ in range(5)]
        for (a, b), s in zip(pairs, signs):
            if s:
                a, b = b, a
            graph[a].add(b)
        strong = all(min(line) == 0 for line in distances(graph))
        assert strong == (len(set(signs[:3])) == len(set(signs[3:])) == 1)
        good += int(strong)
    assert good == 4
    print("D: both saddle laws, round trips, connectivity and independent reversals passed.")

def verify_color_cuts():
    """Section 4. Integral pins, disjoint returns and independent grid checks."""

    def bits(mask):
        while mask:
            bit = mask & -mask
            yield bit.bit_length() - 1
            mask ^= bit

    def basic_checks(out, cutoff, starts, pair_starts):
        n = len(out)
        all_vertices = (1 << n) - 1
        incoming = [0] * n
        for i, row in enumerate(out):
            for j in bits(row):
                incoming[j] |= 1 << i
        for x in starts:
            reached = 0
            frontier = 1 << x
            for r in range(1, n + 1):
                nxt = 0
                for i in bits(frontier):
                    nxt |= out[i]
                if r <= cutoff:
                    assert not (nxt >> x) & 1
                frontier = nxt & ~reached
                reached |= nxt
                if not frontier:
                    break
            assert reached == all_vertices
        for x in pair_starts:
            for y in range(n):
                if y == x:
                    continue
                closure = (1 << x) | (1 << y)
                pending = 1 << y
                while pending and closure != all_vertices:
                    b = pending & -pending
                    pending ^= b
                    t = b.bit_length() - 1
                    forced = ((out[x] ^ out[t]) |
                              (incoming[x] ^ incoming[t])) & ~closure
                    closure |= forced
                    pending |= forced
                assert closure == all_vertices
        return incoming

    def check_returns(out, root, paths):
        used = set()
        for path in paths:
            last = root
            for y in path:
                assert y != root and y not in used
                assert (out[last] >> y) & 1
                used.add(y)
                last = y
            assert (out[last] >> root) & 1

    for q in range(2, 11):
        length = 2 * q + 3
        n = 2 * length
        out = [((3 << ((2 * (i // 2 + 1)) % n)) |
                ((1 << ((i + 4) % n)) if i % 2 else 0))
               for i in range(n)]
        incoming = basic_checks(out, q + 1, range(n), range(n))
        assert (out[0] & out[-1]).bit_count() == 1
        assert incoming[0] & incoming[-1] == 0
        for x in range(n):
            assert out[x].bit_count() == incoming[x].bit_count() == 2 + x % 2
            for color in range(2):
                path = [(2 * (x // 2 + k) + color) % n
                        for k in range(1, length)]
                paths = [path[::2], path[1::2]] if x % 2 == color == 1 else [path]
                check_returns(out, x, paths)
                assert len(paths) == sum(j % 2 == color for j in bits(out[x]))

    for q in range(2, 65):
        length = q + 2
        size = length ** 3
        degree = length ** 2 + length + 1
        assert ((q - 1) * size - q * (length - 1) ** 3 ==
                (q - 2) * (2 * q ** 2 + 7 * q + 9) + 10 > 0)
        assert size == 1 + (length - 1) * degree
        assert 1 + q * (degree + 1) < length * size
        assert (q - 2) * size + 1 < (q - 1) * size
        assert length * size > q
        if q not in (2, 5):
            continue
        words = list(product(range(length), repeat=3))
        index = {w: i for i, w in enumerate(words)}
        h_rows = []
        for w in words:
            row = 0
            for r in range(3):
                prefix = w[:r] + ((w[r] + 1) % length,)
                for suffix in product(range(length), repeat=2-r):
                    row |= 1 << index[prefix + suffix]
            assert row.bit_count() == degree
            h_rows.append(row)
        out = []
        for layer in range(length):
            a = 2 * layer * size
            nxt = 2 * ((layer + 1) % length) * size
            out.extend((h_rows[z] << a) | (1 << (nxt + z)) |
                       (1 << (nxt + size + z)) for z in range(size))
            out.extend([((1 << size) - 1) << nxt] * size)
        # Independent rotations in all four coordinates are automorphisms.
        incoming = basic_checks(out, q + 1, [0, size],
                                [0, size] if q == 2 else [])
        a_mask = sum(((1 << size) - 1) << (2 * i * size)
                     for i in range(length))
        for x, row in enumerate(out):
            ca, cb = (row & a_mask).bit_count(), (row & ~a_mask).bit_count()
            ia = (incoming[x] & a_mask).bit_count()
            ib = (incoming[x] & ~a_mask).bit_count()
            if (a_mask >> x) & 1:
                assert (ca, cb, ia, ib) == (degree + 1, 1, degree + 1, size)
            else:
                assert (ca, cb, ia, ib) == (size, 0, 1, 0)
        paths = [[2 * j * size for j in range(1, length)]]
        for r in range(3):
            for suffix in product(range(length), repeat=2-r):
                paths.append([index[(0,) * r + (j,) + suffix]
                              for j in range(1, length)])
        assert len(paths) == degree + 1
        check_returns(out, 0, paths)

    # Non-free oriented cycles check the deletion algebra, never a CH premise.
    for q in range(3, 13):
        for deleted in range(q):
            shore = set(range(q)) - {deleted}
            sink = (deleted - 1) % q
            assert sink in shore and (sink + 1) % q == deleted
            loss = len(shore) - 1 + q - q
            assert loss == q - 2 > 0
            assert (q - 1) - loss == 1  # h = 1 at primitive weights
            assert loss % q == (len(shore) - 1) % q

    # On C_(q+2) each pin j selects the cheaper of offsets j+1 and j+2.
    for q in range(5, 11):
        n = q + 2
        for total in (11, 17, 24):
            costs = []
            reduced = []
            for c in range(total // 3 + 1):
                for b in range((total - 3 * c) // 2 + 1):
                    a = total - 3 * c - 2 * b
                    weights = ([1] * (q - 4) + [1 + q * a] +
                               [1 + q * b] * 2 + [1 + q * c] * 3)
                    val = 0
                    for x in range(n):
                        row = weights[x:] + weights[:x]
                        val += (x + 1) * (row[-1] - (q - 1) * row[1] +
                                          sum(min(row[j+1], row[j+2])
                                              for j in range(1, q - 1)))
                    costs.append(val)
                    sums = {i + 2 * j + 3 * k for i in range(a + 1)
                            for j in range(b + 1) for k in range(c + 1)}
                    if len(sums) == (a + 1) * (b + 1) * (c + 1):
                        assert len(sums) <= total + 1
                        reduced.append(val)
            assert min(costs) == min(reduced)
    print("Color cuts, mixed DAG witnesses, deletion controls and grids passed.")


def inverse_with_determinant(matrix):
    n = len(matrix)
    aug = [[F(x) for x in row] + [F(i == j) for j in range(n)]
           for i, row in enumerate(matrix)]
    det = F(1)
    for i in range(n):
        k = next(j for j in range(i, n) if aug[j][i])
        if i != k:
            aug[i], aug[k] = aug[k], aug[i]
            det = -det
        factor = aug[i][i]
        det *= factor
        aug[i] = [v/factor for v in aug[i]]
        for j in range(n):
            if i != j and aug[j][i]:
                amount = aug[j][i]
                aug[j] = [v-amount*b for v, b in zip(aug[j], aug[i])]
    return [row[n:] for row in aug], det


def deletion_simplices():
    # Nonfree cycles, solely to test the algebra when an induced failure exists.
    for q in range(5, 11):
        out = [{(i+1) % q} for i in range(q)]
        rev = transpose(out)
        nmat = [[int(i == j) + q*int(j in out[i])-1
                 for j in range(q)] for i in range(q)]
        inv, sign = inverse_with_determinant(nmat)
        assert min(map(min, inv)) >= 0 and sum(map(sum, inv)) == q
        alternatives = []
        for i in range(q):
            options = []
            for s in range(2, q-1):
                for r in (F(0), F(1, 2*q), F(1, q)):
                    law = [F(0)]*q
                    law[(i-1) % q] = 1-r
                    law[(i-1-s) % q] = r
                    assert not law[i]
                    row = [x-1 for x in scores(rev, q, law)]
                    assert row[i] > 0 and all(x <= 0 for j, x in enumerate(row) if j != i)
                    options.append((law, row))
            alternatives.append(options)
        for j in range(q):
            chosen = [max(opts, key=lambda pair: pair[0][j]/pair[1][i])
                      for i, opts in enumerate(alternatives)]
            u, mat = map(list, zip(*chosen))
            mi, mdet = inverse_with_determinant(mat)
            _, udet = inverse_with_determinant(u)
            assert udet*sign == mdet > 0
            gamma = [sum(col)/q for col in zip(*mi)]
            assert sum(gamma) == 1
            assert all(gamma[i] >= 1/(q*mat[i][i]) for i in range(q))
            assert all(sum(a*b for a, b in zip(gamma, col)) == F(1, q)
                       for col in zip(*u))
            assert sum(u[i][j]/mat[i][i] for i in range(q)) <= 1
    print("P12: independent deletion laws and coordinate extrema passed on nonfree controls.")



def boundary_checks():
    """Evaluate all feasible shores independently for (B1)-(B3)."""
    for q in range(2, 10):
        n = q+3
        rows = [{(i+1) % n} for i in range(n)]
        rows[0].add(2)
        rows[2].add(4)
        rev, dist = check_graph(rows, q, prime=False, irregular=False)
        all_set = set(range(n))
        for x in range(n):
            plus = [{y for y in all_set if 1 <= dist[x][y] <= j}
                    for j in range(q+1)]
            minus = [{y for y in all_set if 1 <= dist[y][x] <= j}
                     for j in range(q+1)]
            cuts = {(j, s): [] for j in range(q) for s in range(1, q-j+1)}
            optional = sorted(all_set - {x} - rev[x])
            for flags in product((0, 1), repeat=len(optional)):
                shore = {y for y, flag in zip(optional, flags) if flag}
                boundary = set.union(rows[x], *(rows[y] for y in shore)) - shore
                for (j, s), bucket in cuts.items():
                    if plus[j] <= shore and shore.isdisjoint(minus[s]):
                        bucket.append(boundary)
            for (j, s), bucket in cuts.items():
                assert set.intersection(*bucket) == plus[j+1] & minus[s]
            costs = [[1+(x+3*y) % 5 for y in range(n)],
                     [int(y % 2 == 1) for y in range(n)]]
            values = []
            for price in costs + [[a+b for a, b in zip(*costs)]]:
                val = {k: min(sum(price[y] for y in b) for b in bucket)
                       for k, bucket in cuts.items()}
                values.append(val)
                for j in range(q-1):
                    for s in range(1, q-j-1):
                        assert val[j, s]+val[j+1, s+1] >= val[j+1, s]+val[j, s+1]
                d = sum(price[y] for y in rows[x])
                a1 = sum(val[j, q-j] for j in range(1, q))
                a2 = a1-val[q-1, 1]+sum(price[y] for y in rev[x])
                assert a1 <= a2 <= sum(price)-price[x]-d
            assert all(values[2][k] >= values[0][k]+values[1][k] for k in cuts)
    # Two integral partition networks with overlapping supplier cells.
    for n in range(3, 7):
        for shift in range(2):
            costs = tuple((i+shift) % 3 for i in range(n))
            vectors = list(product(range(3), repeat=n))

            def outputs(offset):
                return [v for v in vectors if all(
                    sum(v[i] for i in range(n) if (i+offset)//2 == j) <= 2
                    for j in range((n+offset+1)//2))]

            first, second = outputs(0), outputs(1)
            capped = [v for v in first if all(x <= y for x, y in zip(v, costs))]
            mass = max(map(sum, set(capped) & set(second)))

            def rank(collection, subset):
                return max(sum(v[i] for i in subset) for v in collection)

            subsets = [tuple(i for i in range(n) if mask & (1 << i))
                       for mask in range(1 << n)]
            r, s, h = [{a: rank(c, a) for a in subsets} for c in (first, second, capped)]
            assert mass == min(h[a] + s[tuple(i for i in range(n) if i not in a)]
                               for a in subsets)
            assert mass == min(r[a] + s[b] + sum(costs[i] for i in range(n)
                                                 if i not in a and i not in b)
                               for a in subsets for b in subsets if set(a).isdisjoint(b))
    print("5a and B1-B3: common deliveries, pin intersections and cut inequalities passed.")



def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    spectral_check()
    lift_check()
    boundary_checks()
    verify_color_cuts()
    joint_checks()
    quotient_checks()
    deletion_simplices()
    reversal_checks()
    print("All finite DATG 60 checks passed.")


if __name__ == "__main__":
    main()
