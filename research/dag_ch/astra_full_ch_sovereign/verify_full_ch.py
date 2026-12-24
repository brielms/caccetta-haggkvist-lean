"""Deterministic finite checks for report.md. Python standard library only."""
from fractions import Fraction as F
from itertools import product, permutations
from math import factorial, prod
from random import Random


def check(condition):
    if not condition:
        raise AssertionError("exact verification failed")


def bits(mask):
    return [j for j in range(mask.bit_length()) if mask >> j & 1]


def circulant(n, d):
    return [sum(1 << ((i + j) % n) for j in range(1, d + 1)) for i in range(n)]


def matrix(rows, indices=None):
    ids = range(len(rows)) if indices is None else indices
    return [[(rows[i] >> j) & 1 for j in ids] for i in ids]


def multiply(a, b):
    cols = list(zip(*b))
    return [[sum(u*v for u, v in zip(row, col)) for col in cols] for row in a]


def solve(a):
    """Return determinant and inverse, with exact singularity detection."""
    n = len(a)
    d = F(1)
    work = [list(map(F, row)) + [F(j == i) for j in range(n)]
            for i, row in enumerate(a)]
    for i in range(n):
        k = next((j for j in range(i, n) if work[j][i]), None)
        if k is None:
            return F(0), None
        if i != k:
            work[k], work[i] = work[i], work[k]
            d = -d
        value = work[i][i]
        d *= value
        work[i] = [v/value for v in work[i]]
        for j in range(n):
            if j != i and work[j][i]:
                value = work[j][i]
                work[j] = [u-value*v for u, v in zip(work[j], work[i])]
    return d, [row[n:] for row in work]


def signed_covers(a):
    total = 0
    for perm in permutations(range(len(a))):
        if all(a[i][v] for i, v in enumerate(perm)):
            unseen = set(perm)
            sign = -1
            while unseen:
                v = min(unseen)
                sign = -sign
                while v in unseen:
                    unseen.remove(v)
                    v = perm[v]
            total += sign
    return total


def sign_checks():
    graphs = minimal = 0
    for n in range(1, 5):
        pairs = [(i, j) for i in range(n) for j in range(i)]
        for values in product(range(3), repeat=len(pairs)):
            rows = [0]*n
            for (i, j), c in zip(pairs, values):
                if c == 1:
                    rows[i] |= 1 << j
                if c == 2:
                    rows[j] |= 1 << i
            graphs += 1
            a = matrix(rows)
            check(signed_covers(a) == (-1)**(n+1)*solve(a)[0])
            # Mixed cones at the all-ones vector for the integral closed game.
            count = 0
            b = [[3*a[i][j]+int(i == j) for j in range(n)] for i in range(n)]
            for mask in range(1 << n):
                m = [[b[i][j] if mask >> j & 1 else int(i == j)
                      for j in range(n)] for i in range(n)]
                d, inv = solve(m)
                check(d and all(sum(row) != 0 for row in inv))
                if min(map(sum, inv)) > 0:
                    count += (-1)**mask.bit_count() * (1 if d > 0 else -1)
            check(count == 0)
            # Independent subset recursion. An inverse >= 0 gives a witness
            # immediately, and the least strict subsets must have such an inverse.
            for diag in (0, 1):
                winners = []
                for mask in range(1, 1 << n):
                    if any(mask & z == z for z in winners):
                        continue
                    sub = matrix(rows, bits(mask))
                    h = len(sub)
                    b = [[4*sub[i][j]+diag*int(i == j) for j in range(h)]
                         for i in range(h)]
                    d, inv = solve([[u-1 for u in row] for row in b])
                    if not d or min(map(min, inv)) < 0:
                        continue
                    winners.append(mask)
                    minimal += 1
                    db, bi = solve(b)
                    check((-1)**(h+1)*d > 0 and d*db > 0)
                    check(min(map(sum, bi)) > 0 and min(map(sum, zip(*bi))) > 0)
                    check(sum(map(sum, bi)) < 1)
                    if diag == 0:
                        check(signed_covers(sub) > 0)
    check(minimal > 0)
    print("Signed cone and cycle counts:", graphs, "oriented graphs,", minimal,
          "minimal supports across the two controls")


def maximal_pairs(rows):
    n = len(rows)
    intersections = {(1 << n)-1}
    for row in rows:
        intersections.update([r & row for r in intersections])
    return [(sum(1 << i for i, row in enumerate(rows) if row & u == u), u)
            for u in sorted(intersections)]


def adjoint(rows):
    nodes = maximal_pairs(rows)
    return nodes, [sum(1 << j for j, (t, _) in enumerate(nodes) if t & u)
                   for _, u in nodes]


def qfree(rows, q):
    reach = rows[:]
    for _ in range(q):
        if any(r >> i & 1 for i, r in enumerate(reach)):
            return False
        nxt = []
        for r in reach:
            z = 0
            for j in bits(r):
                z |= rows[j]
            nxt.append(z)
        reach = nxt
    return True


def interval(a, size, n):
    return sum(1 << ((a+j) % n) for j in range(size))


def hull_check(q, length):
    n = 2*q+1
    intervals = [interval(a, j, n) for j in range(1, length+1) for a in range(n)]
    windows = [interval(a-2, j+1, n) for j in range(1, length+1) for a in range(n)]
    rows = [sum(1 << j for j, w in enumerate(windows) if x & w == x)
            for x in intervals]
    nodes, arcs = adjoint(rows)
    hulls = {}
    for i, (left, right) in enumerate(nodes):
        if not left or not right:
            continue
        union = 0
        for j in bits(left):
            union |= intervals[j]
        candidates = set()
        for j in bits(right):
            start = (j % n)-2
            indices = [k for k in range(j//n+2) if union >> ((start+k) % n) & 1]
            candidates.add(((start+min(indices)) % n, max(indices)-min(indices)+1))
        check(len(candidates) == 1)
        hulls[i] = candidates.pop()
    for i, (a, size) in hulls.items():
        x = interval(a, size, n)
        for j in bits(arcs[i]):
            if j in hulls:
                c, width = hulls[j]
                check(x & interval(c-2, width+1, n) == x)
    return len(hulls)


def marker_color(word, n, q):
    r = (n+3)*q
    check(len(word) == 2*r+1)
    marks = set()
    for i in range(n):
        marks.update([j for j, v in enumerate(word) if v == i
                      and all(abs(j-k) > q for k in marks)])
    if r in marks:
        return 0
    a = max(k for k in marks if k < r)
    b = min(k for k in marks if k > r)
    check(q+1 <= b-a <= 2*q+1)
    return r-a + min(r-a, 2*q+1-(b-a))


def host_checks():
    rng = Random(9373)
    windows = hulls = contacts = 0
    for q in range(3, 10):
        n = 2*q+1
        base = circulant(n, 2)
        nodes, rows = adjoint(base)
        check(qfree(rows, q))
        for i, (left, right) in enumerate(nodes):
            for j in bits(rows[i]):
                check(right & nodes[j][0])
                for k in bits(rows[j]):
                    for u in bits(right & nodes[j][0]):
                        check(nodes[j][1] & nodes[k][0] & ~base[u] == 0)
        # Both sides of (14), including parent arcs not forced by intersection.
        active = [i for i, (left, right) in enumerate(nodes) if left and right]
        for width in (1, 2, None):
            ids = [i for i in active if width is None or nodes[i][0].bit_count() == width]
            x = F(1, 4 if width is None else 2)
            check(len(ids) == n*(2 if width is None else 1))
            for i in ids:
                baseline = sum(x for j in ids if rows[i] >> j & 1)
                if width is not None:
                    check(baseline == 1)
                for u in bits(nodes[i][0]):
                    loss = gain = value = 0
                    for j in ids:
                        t = nodes[j][0]
                        hit = F((t & base[u]).bit_count(), t.bit_count())
                        value += x*hit
                        if rows[i] >> j & 1:
                            loss += x*(1-hit)
                        else:
                            gain += x*hit
                    check(value == baseline-loss+gain)
                    contacts += 1
        for j in range(1, q+1):
            hulls += hull_check(q, j)
        r = (n+3)*q
        for _ in range(14):
            word = [rng.randrange(n)]
            for _ in range(2*r+30):
                word.append((word[-1]+rng.choice((1, 2))) % n)
            colors = [marker_color(word[i:i+2*r+1], n, q) for i in range(31)]
            check(all((b-a) % n in (1, 2) for a, b in zip(colors, colors[1:])))
            windows += len(colors)-1
        if q <= 5:
            sizes = [n]
            for _ in range(q):
                _, base = adjoint(base)
                sizes.append(len(base))
                check(qfree(base, q))
            print("Host orders through depth", q, sizes)
    print("Marker transitions:", windows, "active hulls:", hulls,
          "transfer identities:", contacts)


def word_coefficient(rows, m, t):
    # Multiply finite row series. Count different orders by multinomials.
    n = len(rows)
    fac = [factorial(k) for k in range(n*m+1)]
    dp = {(0,)*n: F(1)}
    for row in rows:
        targets = bits(row)
        denom = len(targets)+t
        new = {}
        for state, mass in dp.items():
            for counts in product(*(range(m-state[j]+1) for j in targets)):
                count = sum(counts)
                ways = fac[count] // prod(fac[k] for k in counts)
                out = list(state)
                for j, k in zip(targets, counts):
                    out[j] += k
                out = tuple(out)
                new[out] = new.get(out, 0)+mass*ways/denom**(1+count)
        dp = new
    return dp.get((m,)*n, F(0))


def poisson_coefficient(rows, m, t):
    # Independently expand the column polynomials in (8) and integrate monomials.
    n = len(rows)
    poly = {(0,)*n: 1}
    for j in range(n):
        incoming = [i for i, r in enumerate(rows) if r >> j & 1]
        for _ in range(m):
            nxt = {}
            for state, mass in poly.items():
                for i in incoming:
                    key = state[:i]+(state[i]+1,)+state[i+1:]
                    nxt[key] = nxt.get(key, 0)+mass
            poly = nxt
    return sum((mass*prod(factorial(a)/(t+r.bit_count())**(a+1)
                           for a, r in zip(state, rows))
                for state, mass in poly.items()), F(0))/factorial(m)**n


def word_checks():
    cases = 0
    for q in range(3, 9):
        for rows in (circulant(q+1, 1), circulant(2*q+1, 2)):
            check(qfree(rows, q))
            det, _ = solve(matrix(rows))
            for t in (F(1, 7), F(2, 3)):
                for m in range(3 if len(rows) <= 8 else 2):
                    if len(rows) > 11 and len(bits(rows[0])) > 1:
                        continue
                    z = word_coefficient(rows, m, t)
                    check(z == poisson_coefficient(rows, m, t))
                    check(0 < abs(det)*z*(1+t)**(q*(m+1)) <= 1)
                    if rows[0].bit_count() == 1:
                        check(z == (1+t)**(-len(rows)*(m+1)))
                    cases += 1
    for rows in ([2, 4, 8, 16, 1 | 2], [2, 4, 8, 0], [2, 4, 8, 1, 1]):
        check(qfree(rows, 3))
        for m in range(4):
            z = word_coefficient(rows, m, F(1, 3))
            check(z == poisson_coefficient(rows, m, F(1, 3)))
            check(abs(solve(matrix(rows))[0])*z*F(4, 3)**(3*(m+1)) <= 1)
            cases += 1
    # Outside the girth hypothesis, C_3 at q=4 violates (6) exactly.
    check(not qfree(circulant(3, 1), 4))
    check(word_coefficient(circulant(3, 1), 10, F(1, 11))*F(12, 11)**44 > 2)
    for n in range(4, 501):
        k = 2*n+1
        l = (k-1).bit_length()
        m = 64*k**3*l
        check(9*n*m <= 2**(15*l))
        check(F(3*m, 2*k*k)-15*n*l-F(1, k) > 1)
    print("Word and independent integral expansions:", cases,
          "finite cutoff estimates:", 497)


def representative_checks():
    # A structural control for the real-matrix alternative, without a girth
    # hypothesis. At b=3/8, C5 with steps 1,2 is minimal for strictness.
    n, b = 5, F(3, 8)
    rows = circulant(n, 2)
    a = matrix(rows)
    k = [[v-b for v in row] for row in a]
    _, h = solve(k)
    check(min(map(min, h)) > 0)
    for mask in range(1, (1 << n)-1):
        _, inv = solve([[v-b for v in row] for row in matrix(rows, bits(mask))])
        check(inv is None or min(map(min, inv)) < 0)
    cols = list(zip(*a))
    singles = [tuple(int(i == j) for i in range(n)) for j in range(n)]
    options = [[col]+[singles[i] for i in range(n) if col[i]] for col in cols]

    def test_losses(c, expect):
        d = [[v-u for v, u in zip(row, new)] for row, new in zip(a, c)]
        hd = multiply(h, d)
        mat = [[int(i == j)-hd[i][j] for j in range(n)] for i in range(n)]
        _, inv = solve(mat)
        _, lifted = solve([[v-b for v in row] for row in c])
        check((inv is not None and min(map(min, inv)) >= 0) == expect)
        check((lifted is not None and min(map(min, lifted)) >= 0) == expect)
        if inv is not None:
            check(multiply(inv, h) == lifted)
        if expect:
            w = list(map(sum, lifted))
            check(min(w) > 0)
            check(all(sum((u-b)*v for u, v in zip(row, w)) == 1 for row in c))

    selectors = 0
    for variant in product(range(3), repeat=n):
        chosen = [options[j][v] for j, v in enumerate(variant)]
        test_losses(list(zip(*chosen)), not any(variant))
        selectors += 1
    for num in range(33):
        c = [[v*F(32-num, 32) for v in row] for row in a]
        test_losses(c, num < 2)  # uniform mass gives equality at 2
    for omit in range(1 << n):
        # Every head may use its two shared singletons. An unmasked head
        # additionally has a private representative covering both tails.
        available = singles+[c for j, c in enumerate(cols) if not omit >> j & 1]
        if not omit:
            # Fractional strict law using every shared label, then private only.
            check(all(sum(w*v for w, v in zip([1]*5+[19]*5, row)) > 100*b
                      for row in zip(*available)))
            check(all(sum(row) > n*b for row in a))
            continue
        r = bits(omit)[0]
        alpha = [u/sum(h[r]) for u in h[r]]

        def score(col):
            return sum(x*y for x, y in zip(alpha, col))

        check(min(map(score, cols)) >= b and max(map(score, available)) <= b)
        check(sum((score(c)-b)/2 for c in cols) == 1-F(n, 2)*b)
        for j, choices in enumerate(options):
            for v in choices:
                if v not in available:
                    continue
                check(sum(h[r][i]*(cols[j][i]-v[i]) for i in range(n)) >= int(r == j))
        best = sum(max(score(v) for v in choices if v in available)/2
                   for choices in options)
        check(1-best >= 1-b*F(n, 2))
    print("Representative lists:", 1 << n, "selectors:", selectors,
          "scaled deletion tests:", 33)


def outside_checks():
    # Tests (20) for every S and largest admissible R, in the first host.
    families = 0
    for q in range(3, 7):
        n = 2*q+1
        base = circulant(n, 2)
        for left in range(1 << n):
            right = (1 << n)-1
            for i in bits(left):
                right &= base[i]
            incoming = F(sum(bool(row & left) for row in base), 2)
            outgoing = F(right.bit_count(), 2)
            check(min(incoming, outgoing) <= 1)
            families += 1
    # A nonmaximal support where a tie in (21) is resolved jointly.
    n = 11
    rows = circulant(n, 1)
    for i in (1, 6):
        rows[i] |= 1 << n
    rows[9] |= 1 << (n+1)
    rows.extend([(1 << 2) | (1 << (n+1)), 1 << 4])
    check(qfree(rows, 3))
    full = matrix(rows)
    a = [row[:n] for row in full[:n]]
    b = [row[n:] for row in full[:n]]
    c = [row[:n] for row in full[n:]]
    d = [row[n:] for row in full[n:]]
    _, inv = solve(a)
    corr = multiply(inv, b)
    schur = [[u-v for u, v in zip(row, tilt)]
             for row, tilt in zip(d, multiply(c, corr))]
    check(schur == [[-1, 1], [0, 0]])
    check(list(map(sum, zip(*b))) == [2, 1])
    for eps in (F(1, 2), F(1, 7), F(1, 101)):
        mass = [1-eps*sum(row) for row in corr]+[eps, eps]
        check(min(mass) > 0 and sum(mass) == n-eps)
        check(all(sum(v*w for v, w in zip(row, mass)) == 1 for row in full))
    print("Parent subset tests:", families, "joint perturbations:", 3)


def spectral_checks():
    # Complex arithmetic in Q[i]. Check Fejer's exact remainder and (13).
    def mul(z, w):
        a, b = z
        c, d = w
        return a*c-b*d, a*d+b*c

    def norm(z):
        return z[0]**2+z[1]**2

    cases = 0
    for x, y in product(range(-6, 7), repeat=2):
        z = F(x, 6), F(y, 6)
        if norm(z) > 1:
            continue
        powers = [(F(1), F(0))]
        for _ in range(12):
            powers.append(mul(powers[-1], z))
        sums = [(sum(v[0] for v in powers[:j]), sum(v[1] for v in powers[:j]))
                for j in range(13)]
        for r in range(1, 13):
            h = sum((1-F(j, r))*powers[j][0] for j in range(2, r))
            lhs = 1+2*((1-F(1, r))*z[0]+h)-norm(sums[r])/r
            check(lhs == (1-norm(z))*sum(norm(sums[j]) for j in range(1, r))/r)
            check(norm(z)*norm(sums[r])/r <= 8*norm(z)+2*h)
            cases += 1
    for q in range(3, 14):
        r = (q-2)//4+1
        check(4*(r-1)+2 <= q)
        rows = circulant(2*q+1, 2)
        a = matrix(rows)
        power = a
        for _ in range(q):
            check(sum(row[j] for j, row in enumerate(power)) == 0)
            power = multiply(power, a)
    print("Exact disk inequalities:", cases, "trace tests for q=3..13")


if __name__ == "__main__":
    sign_checks()
    host_checks()
    word_checks()
    representative_checks()
    outside_checks()
    spectral_checks()
    print("PASS")
