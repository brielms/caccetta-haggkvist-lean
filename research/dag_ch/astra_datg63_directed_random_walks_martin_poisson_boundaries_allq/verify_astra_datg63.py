#!/usr/bin/env python3
"""Finite exact checks for Directed walks above the girth threshold.

All arithmetic is rational or integral. No reading of data files, local imports,
numerical log evaluations, network requests or persistent output is needed.
"""
from fractions import Fraction as F
from itertools import combinations, product
from math import factorial, prod


def reverse(rows):
    rev = [set() for _ in rows]
    for v, row in enumerate(rows):
        assert v not in row
        for u in row:
            assert 0 <= u < len(rows)
            rev[u].add(v)
    return rev


def strong(rows):
    todo = [0]
    seen = {0}
    for v in todo:
        for w in rows[v]:
            if w not in seen:
                todo.append(w)
                seen.add(w)
    assert len(seen) == len(rows)


def check_graph(rows, q, core=None):
    rev = reverse(rows)
    strong(rows)
    strong(rev)
    # With a core, prove that all possible returns have a core rotation.
    if core is None:
        core = len(rows)
    else:
        assert all(v < core or v > u
                   for u in range(core, len(rows)) for v in rows[u])
    for start in range(core):
        level = {start}
        for _ in range(q):
            level = {v for u in level for v in rows[u]}
            assert start not in level
    return rev


def prime_test(rows, rev):
    # The least module containing a pair also contains every distinguisher.
    n = len(rows)
    full = (1 << n) - 1
    out = [sum(1 << j for j in a) for a in rows]
    inc = [sum(1 << j for j in a) for a in rev]
    for i in range(n):
        diffs = [(a ^ out[i]) | (b ^ inc[i]) for a, b in zip(out, inc)]
        for j in range(i+1, n):
            mask = (1 << i) | (1 << j)
            queue = 1 << j
            while queue and mask != full:
                bit = queue & -queue
                new = diffs[bit.bit_length()-1] & ~mask
                queue = (queue ^ bit) | new
                mask |= new
            assert mask == full


def matrix_product(a, b):
    cols = list(zip(*b))
    return [[sum(x*y for x, y in zip(row, col)) for col in cols] for row in a]


def resolvent(a):
    n = len(a)
    aug = [[F(i == j) - v for j, v in enumerate(row)] +
           [F(i == j) for j in range(n)] for i, row in enumerate(a)]
    for i in range(n):
        k = next(j for j in range(i, n) if aug[j][i])
        aug[i], aug[k] = aug[k], aug[i]
        aug[i] = [v/aug[i][i] for v in aug[i]]
        for j in range(n):
            if j != i and aug[j][i]:
                aug[j] = [u - aug[j][i]*v for u, v in zip(aug[j], aug[i])]
    return [row[n:] for row in aug]


def check_substitution():
    # Variable probabilities and transports on a finite quotient of the lift.
    for g in (3, 5, 7):
        size = 2*g-1
        n = size*2
        z = F(3, 5)
        u = [[F(0)]*n for _ in range(n)]
        e = [[F(0)]*n for _ in range(n)]
        for i in range(size):
            for sheet in range(2):
                k = i+sheet*size
                if i < g:
                    a = F(i+1, i+2)
                    u[k][(i+1) % g + size*(sheet ^ (i == 0))] = z*a
                    e[k][g + size*(sheet ^ (i % 2))] = z*(1-a)
                elif i == size-1:
                    for j in range(g):
                        e[k][j + size*(sheet ^ (j % 2))] = z*F(2*(j+1), g*(g+1))
                else:
                    e[k][i+1+sheet*size] = z
        full = [[a+b for a, b in zip(r, s)] for r, s in zip(u, e)]
        assert all(sum(row) == z for row in full)
        G = resolvent(full)
        C = resolvent(u)
        computed = matrix_product(resolvent(matrix_product(C, e)), C)
        assert G == computed
        for j in range(n):
            assert G[0][j] > 0
            K = [row[j]/G[0][j] for row in G]
            assert all(K[i] == sum(a*b for a, b in zip(row, K)) +
                       F(i == j)/G[0][j] for i, row in enumerate(full))
    # Compression in (2.6) on a finite box, including gapped sets.
    for d in range(1, 6):
        for k in range(1, 7):
            weights = list(range(d, 0, -1))
            best = min(sum(w for x in B for s, w in enumerate(weights, 1)
                           if x+s not in B) for B in combinations(range(11), k))
            assert best == sum(min(k, s)*w for s, w in enumerate(weights, 1))
    print("Cut compression, substitution resolvents and normalized kernels passed")


def check_trees():
    # Precisely specified first-letter measures; include inverse pairs and
    # self-inverse letters. Compare traffic, first passage and Green equations.
    for inv, raw in [((0, 1, 2), (2, 3, 4)),
                     ((1, 0, 3, 2), (1, 4, 2, 3)),
                     ((1, 0, 2, 3, 4), (2, 4, 1, 2, 3))]:
        a = [F(x, sum(raw)) for x in raw]
        S = range(len(a))
        f = [a[i]/(1-a[inv[i]]) for i in S]
        b = [f[i]/(1-f[i]*f[inv[i]]) for i in S]
        u = 1/sum(b)
        p = [u*x for x in b]
        assert all(0 < x < 1 for x in f)
        assert sum(p) == 1 and u == 1 - sum(p[i]*f[inv[i]] for i in S)
        law = [[a[j]*int(j != inv[i])/(1-a[inv[i]]) for j in S] for i in S]
        w = [a[i]*(1-a[inv[i]]) for i in S]
        for i in S:
            assert f[i] == p[i] + sum(p[j]*f[inv[j]]*f[i] for j in S if j != i)
            assert sum(law[i]) == 1
            assert sum(w[j]*law[j][i] for j in S) == w[i]
            assert u*w[i] == p[i]*(1-a[inv[i]]) - p[inv[i]]*a[i]
            assert p[i]/f[i]+sum(p[j]*f[inv[j]] for j in S if j != i) == 1
        probs = {(): F(1)}
        for _ in range(5):
            nxt = {}
            for word, mass in probs.items():
                for i in S:
                    prob = law[word[-1]][i] if word else a[i]
                    if prob:
                        new = word+(i,)
                        nxt[new] = mass*prob
                        assert nxt[new] == prod(f[j] for j in new)*(1-a[inv[i]])
            probs = nxt
            assert sum(probs.values()) == 1
    # At the double root work with t*f and f^2, also for nonsquare valences.
    for m in range(3, 35):
        f2 = F(1, m-1)
        t2 = F(m*m, 4*(m-1))
        tf = F(m, 2*(m-1))
        assert tf**2 == t2*f2
        assert 2*(m-1)*tf == m
        assert f2 == tf*(1+(m-1)*f2)/m
        assert 1/(1-tf) == F(2*(m-1), m-2)
        f1 = F(1, m-1)
        assert m*f1 == 1+(m-1)*f1**2
        assert 1/(1-f1) == F(m-1, m-2)
        assert (1-f1)*(1-F(1, m)) == F(m-2, m)
    print("Tree Green, critical roots, cocycles, end laws and speeds passed")


def ab_trails(n, start, end, counts):
    """Directed Euler list count (5.5), with direct weighted tree enumeration."""
    if any(k < 0 for k in counts):
        return 0
    out = {start: [], end: []}
    balance = [0] * n
    denominator = 1
    for arc, mult in enumerate(counts):
        if mult:
            v, step = divmod(arc, 2)
            w = (v + step + 1) % n
            out.setdefault(v, []).append((w, mult))
            out.setdefault(w, [])
            balance[v] += mult
            balance[w] -= mult
            denominator *= factorial(mult)
    balance[start] -= 1
    balance[end] += 1
    if any(balance):
        return 0
    vertices = [v for v in out if v != end]
    tree_count = 0
    for exits in product(*(out[v] for v in vertices)):
        successor = dict(zip(vertices, (w for w, _ in exits)))
        if all(ab_reaches(v, end, successor) for v in vertices):
            tree_count += prod(k for _, k in exits)
    if not tree_count:
        return 0
    numerator = tree_count
    for v, arcs in out.items():
        numerator *= factorial(sum(k for _, k in arcs) - int(v != end))
    quotient, remainder = divmod(numerator, denominator)
    assert not remainder
    return quotient


def ab_reaches(v, end, successor):
    for _ in successor:
        if v == end:
            return True
        v = successor[v]
    return v == end


def ab_heisenberg():
    # Denominators 16 and 11, reciprocal critical radius 11/16.
    p = (1, 4, 1, 9, 1)
    tilted = (1, 2, 2, 3, 3)
    steps = ((0, 0), (1, 0), (-1, 0), (0, 1), (0, -1))
    assert sum(p) == 16 and sum(tilted) == 11
    assert all(sum(w * d[i] for w, d in zip(tilted, steps)) == 0 for i in (0, 1))
    states = {(0, 0, 0, 0): (1, 1)}
    for length in range(1, 7):
        nxt = {}
        for (advance, x, y, area), (weight, changed) in states.items():
            for j, (dx, dy) in enumerate(steps):
                key = (advance + j + 1, x + dx, y + dy, area + x * dy)
                a, b = nxt.get(key, (0, 0))
                nxt[key] = (a + weight * p[j], b + changed * tilted[j])
        states = nxt
        by_words = {}
        for word in product(range(5), repeat=length):
            x = sum(steps[j][0] for j in word)
            y = sum(steps[j][1] for j in word)
            area = sum(steps[word[i]][0] * steps[word[k]][1]
                       for k in range(length) for i in range(k))
            key = (length + sum(word), x, y, area)
            by_words[key] = by_words.get(key, 0) + prod(p[j] for j in word)
        assert by_words == {k: w for k, (w, _) in states.items()}
        assert sum(b for _, b in states.values()) == 11 ** length
        for (_, x, y, _), (w, b) in states.items():
            assert w * 2 ** max(-x, 0) * 3 ** max(-y, 0) == (
                b * 2 ** max(x, 0) * 3 ** max(y, 0))
        if length == 4:
            # Same displacement and advance, different central coordinate.
            assert all((14, 0, 0, c) in states for c in (-1, 0, 1))


def check_abelian():
    """Check (4.7)–(4.8), (5.5)–(5.7), (5.9), (5.11) and (5.13)."""
    ab_heisenberg()
    z = F(2, 3)
    for q in (2, 3, 5, 8, 13):
        n = 2 * q + 1
        u = [F(i + 2, 2) for i in range(n)]
        p = [F(1, 3), F(2, 3)] * n
        rows = [a for i in range(n) for a in (F(i + 1, i + 3), F(2, i + 3))]
        factors = [rows[e] * u[e // 2] / (z * p[e] * u[(e // 2 + e % 2 + 1) % n])
                   for e in range(2 * n)]
        for i in range(n):
            assert sum(z * p[2*i+s] * factors[2*i+s] * u[(i+s+1) % n]
                       for s in range(2)) == u[i]
        # Enumerate every rooted word through depth nine and group by edge counts.
        frontier = {(0, (0,) * (2*n)): 1}
        arrivals = [F(0)] * 10
        for length in range(10):
            more = {}
            for (j, counts), number in frontier.items():
                assert ab_trails(n, 0, j, counts) == number
                if length:
                    tails = []
                    for e in (0, 1):
                        rest = list(counts)
                        rest[e] -= 1
                        tails.append(ab_trails(n, e + 1, j, rest))
                    assert sum(z * p[e] * F(tails[e], number) / (z * p[e])
                               for e in (0, 1)) == 1
                used = [(e, k) for e, k in enumerate(counts) if k]
                h = u[j] * prod(factors[e] ** k for e, k in used)
                word_mass = z ** length * prod(p[e] ** k for e, k in used)
                assert word_mass * h == prod(rows[e] ** k for e, k in used)
                advance = sum((1 + e % 2) * k for e, k in used)
                if advance < len(arrivals):
                    arrivals[advance] += number * word_mass
                for s in (0, 1):
                    lifted = list(counts)
                    lifted[2*j+s] += 1
                    key = ((j + 1 + s) % n, tuple(lifted))
                    more[key] = more.get(key, 0) + number
            assert sum(frontier.values()) == 2 ** length
            frontier = more
        assert arrivals[0] == 1
        for k in range(1, len(arrivals)):
            assert arrivals[k] == z * sum(p[s-1] * arrivals[k-s]
                                          for s in (1, 2) if k >= s)
        # Substitute a directed g-cycle at one site of a directed g-cycle.
        # The sole internal block has a geometric sequence of complete turns.
        g = q + 1
        a = [F(i + 1, i + 3) for i in range(g)]
        turn = prod(a)
        assert 0 < turn < 1
        for start in range(g):
            survive, first_exit = F(1), F(0)
            for step in range(g):
                i = (start + step) % g
                first_exit += survive * (1 - a[i]) * u[i] / u[g]
                survive *= a[i] * u[i] / u[(i + 1) % g]
            assert survive == turn
            assert first_exit * u[g] / (1 - turn) == u[start]
    print("Abelian and nilpotent covers, Euler bridges and pressure passed")


def add_entropy(poly, masses, scale=F(1)):
    """Coefficients of log(prime) for an exact rational entropy."""
    for p in masses:
        if not p:
            continue
        for n, sign in ((p.numerator, -1), (p.denominator, 1)):
            k = 2
            while n > 1:
                if k*k > n:
                    k = n
                while n % k == 0:
                    poly[k] = poly.get(k, F(0)) + sign*scale*p
                    n //= k
                k += 1


def check_channel():
    for q in (2, 3, 6, 9, 12):
        n = 2*q+1
        # Deterministic tour phases on the interval, final channel nonuniform.
        P = [[F(i+1, i+3) if j == (i+1) % n else
              F(2, i+3) if j == (i+2) % n else F(0) for j in range(n)]
             for i in range(n)]
        Q = [[sum(P[(i+2*k) % n][j] for k in range(q))/q for j in range(n)]
             for i in range(n)]
        assert all(sum(row) == 1 and row[i] == 0 for i, row in enumerate(Q))
        assert list(map(sum, zip(*P))) == list(map(sum, zip(*Q)))
        # The first-tour hitting laws differ in entropy by exactly log q.
        coeffs = {}
        add_entropy(coeffs, (x/n for row in Q for x in row))
        add_entropy(coeffs, (x/n for row in P for x in row), -1)
        add_entropy(coeffs, [F(1, q)]*q, -1)
        assert not any(coeffs.values())
    print("Marked hitting laws, matched outputs and exact logarithmic gain passed")


def check_tiling(q, d):
    # Test the full finite cylinder partition. The insertion image is read
    # from its first two letters, and deletion has unrestricted remaining tail.
    n = q*d+1
    insertion = {(0, 0)} if d == 1 else {
        (a, b) for a in range(d+1) for b in range(d+1) if a != b}
    assert F(n-1, d) == q
    for target in range(n):
        seen = set()
        for s in range(1, d+1):
            old = (target-s) % n
            possible = {(c+s) % n for c in range(n) if c != old}
            ins = {(0, 0)} if d == 1 else {
                ((a+s) % (d+1), a) for a in range(d+1)}
            region = set(product(possible, ins))
            assert len(region)*d == (n-1)*len(insertion)
            assert seen.isdisjoint(region)
            seen.update(region)
        assert seen == set(product(set(range(n))-{target}, insertion))


def core_graph(q, steps):
    g = q+1
    cells, which = [], []
    for i, d in enumerate(steps):
        size = q*d+1
        cells.append(list(range(len(which), len(which)+size)))
        which += [i]*size
    m = len(which)
    rows = [set() for _ in which]
    paths = []
    for i, cell in enumerate(cells):
        for j, x in enumerate(cell):
            rows[x].update(cell[(j+k) % len(cell)] for k in range(1, steps[i]+1))
            rows[x].update(cells[(i+1) % g])
            path = [x]
            for k in range(1, q+2+x):
                y = len(rows)
                rows[path[-1]].add(y)
                path.append(y)
                rows.append({v for a in range(1, min(k+1, g)+1)
                             for v in cells[(i+a) % g]})
            paths.append(path)
    assert len(paths) == m
    return rows, which, cells, paths


def check_core(q, steps, exhaustive_pairs):
    rows, which, cells, paths = core_graph(q, steps)
    n, m, g = len(rows), len(which), q+1
    rev = check_graph(rows, q, m)
    if exhaustive_pairs:
        prime_test(rows, rev)
    assert all(len(r) > 1 for r in rev[:m])
    assert all(len(r) == 1 for r in rev[m:])
    assert all(len(path) == q+2+x for x, path in enumerate(paths))
    assert len(set(map(len, rows))) > 1
    assert len(set(map(len, rev))) > 1
    S = set(range(m))
    U = {x for x in S if steps[which[x]] == 1}
    r = F(q, g)
    height = [1+int(x in U) for x in range(m)]
    B = m+r*len(U)
    w = [F(1, g*len(cells[which[x]])) for x in range(m)]
    assert sum(w) == 1
    assert all((1+r*(x in U))/B == w[x] for x in S)
    # Exact realization in the small perturbation (11.7), for every delta
    # by cancelling the common factor, and once at its actual rational value.
    beta = F(1, 4)
    neg = beta*r*B/m
    assert 0 < neg < 1-beta
    assert neg < F(sum(height), m)*beta
    assert neg/r + sum(beta*r**k/m for k in height) == neg+beta
    if q == 2:
        t = F(1, 100*g*(2*q+1))
        D0 = t.denominator**(m-1)
        delta = t/(10*n*n*factorial(n)**2*D0**(2*n))
        mark = neg/(1-delta*beta)
        assert 0 < mark < 1
        assert (1-delta*beta)*(delta*mark) == r*B*(delta*beta/m)
        assert 4*n*n*factorial(n)**2*delta*D0**(2*n) < t
    assert m >= 5
    for k, path in enumerate(paths):
        x = path[0]
        assert x == k and rows[x] & rows[path[1]]
        assert not (rev[x] & rev[path[1]])
        assert all(rev[b] == {a} for a, b in zip(path, path[1:]))
        assert rows[path[-1]] == S and rows[path[-2]] == S | {path[-1]}
        assert all(rows[x] & rows[y] for y in rows[x] & S)
    # In each tree gate all generating letters occur with equal total mass.
    for size in (g, g, 2*q+1, 3):
        class_sizes = [len(range(j, m, size)) for j in range(size)]
        probs = [F(1, 2*size*class_sizes[j % size]) for j in range(m)]
        assert all(sum(probs[j::size]) == F(1, 2*size) for j in range(size))
    lower, upper = F(0), F(1)
    fails_uniform = False
    for y in range(n):
        base = w[y] if y < m else F(0)
        load = base + q*sum(w[x] for x in rev[y] if x < m)
        score = base + q*sum(w[x] for x in rows[y] if x < m)
        if y < m:
            assert load == score == 1
        else:
            assert load < 1 < score
        gap = m - (y < m) - q*len(rev[y] & S)
        slope = len(U) - (y in U) - q*len(rev[y] & U)
        assert gap + r*slope == (1-load)*B
        fails_uniform |= gap < 0
        if slope > 0:
            lower = max(lower, F(-gap, slope))
        elif slope < 0:
            upper = min(upper, F(-gap, slope))
        else:
            assert gap >= 0
    assert fails_uniform and lower == r == upper
    return n


def check_flux():
    # Exhaust the allocations of six distinct geometric leaf weights to
    # unmarked, lone U, only V, and internal switch in (11.8).
    for q in (2, 5, 11):
        t = F(1, 100*(q+1)*(2*q+1))
        assert 5*t < F(1, (q+1)*(2*q+1))
        for assignment in product(range(4), repeat=6):
            groups = [[t**(i+1) for i, a in enumerate(assignment) if a == k]
                      for k in range(1, 4)]
            A, B, C = map(sum, groups)
            if not C and not (A and B):
                continue
            total = A+B+C
            individual = groups[2] + [v*B/total for v in groups[0]]
            assert sum(individual) == C + F(A*B, total)
            assert max(individual) >= (1-4*t)*sum(individual)
    print("Finite geometric switch estimates and concentration passed")


def check_certificates():
    sizes = []
    for q in (2, 3, 4, 5, 7):
        for d in (1, 2, 3):
            check_tiling(q, d)
        for steps in ([2]+[1]*q, [1]+[2]*q):
            sizes.append(check_core(q, steps, q == 2))
    for q in (2, 3, 4, 5, 7, 11, 17):
        for i in range(q+1):
            assert {(j+1) % (q+1) for j in range(q+1) if j != i} == (
                set(range(q+1))-{(i+1) % (q+1)})
    print("Both certificates and rigidity passed on", len(sizes),
          "graphs with up to", max(sizes), "vertices")


def blind_walk(q, L, triple):
    g = q+1
    rows = []
    for i in range(g):
        y = g+i*L
        if i or triple is None:
            row = (y, y+1, (i+1) % g)
        else:
            row = tuple(g+j for j in triple)
        rows.append(row)
    for i in range(g):
        for j in range(L):
            rows.append((g+i*L+(j+1) % L, (i+2) % g, (i+1) % g))
    return rows


def check_blindness():
    labels = (1, -1, 0)
    p = (F(2, 3), F(1, 6), F(1, 6))
    assert sum(p) == 1
    assert sum(k*v for k, v in zip(labels, p)) == F(1, 2)
    for a, lam in [(F(1), F(1)), (F(1, 4), F(1)), (F(1, 2), F(5, 6))]:
        assert sum(v*a**k for k, v in zip(labels, p)) == lam
    assert sum(k*v*F(1, 2)**k for k, v in zip(labels, p)) == 0
    tested = 0
    for q in (2, 3, 4, 6, 9):
        g, L = q+1, max(q+1, 5)
        parent = blind_walk(q, L, None)
        n = len(parent)
        support = set(range(g))
        for triple in [None, *combinations(range(L), 3)]:
            rows = blind_walk(q, L, triple)
            rev = check_graph(list(map(set, rows)), q)
            assert all(len(set(row)) == 3 for row in rows)
            assert rows[1:] == parent[1:]
            assert sum(len(a) == 2*L+1 for a in rev) == g-(triple is not None)
            # Directly exhibit two return words with displacements ±1.
            for first in (0, 1):
                at = rows[0][first]
                assert rows[at][2] == 1
                assert all(rows[i][2] == (i+1) % g for i in range(1, g))
            loads = [(y in support)+q*len(support & pred) for y, pred in enumerate(rev)]
            assert max(loads) == g
            tight = {y for y, load in enumerate(loads) if load == g}
            if triple is None:
                assert tight == support
                assert min((x in support)+q*len(support & set(row))
                           for x, row in enumerate(rows)) == g
            else:
                assert tight == support-{1}
                assert not (set(rows[0]) & tight)
                assert 0 not in rows[1]
                tested += 1
        # Compare labeled endpoint distributions on Z after summing out types.
        expected = {0: 1}
        pair = (parent, blind_walk(q, L, (0, 1, 2)))
        states = [{(0, 0): 1} for _ in pair]
        for depth in range(1, 13):
            next_sheet = {}
            for k, mass in expected.items():
                for a, c in zip(labels, (4, 1, 1)):
                    next_sheet[k+a] = next_sheet.get(k+a, 0)+mass*c
            expected = next_sheet
            for t, rows in enumerate(pair):
                moved = {}
                for (x, k), mass in states[t].items():
                    for y, a, c in zip(rows[x], labels, (4, 1, 1)):
                        key = (y, k+a)
                        moved[key] = moved.get(key, 0)+mass*c
                states[t] = moved
                observed = {}
                for (_, k), mass in moved.items():
                    observed[k] = observed.get(k, 0)+mass
                assert observed == expected and sum(observed.values()) == 6**depth
    print("Blind pairs and row recovery passed for", tested, "changed triples")


def check_exit_coordinates():
    # Embedded nearest-neighbor hub walk on the line (a two-petal lift).
    # The two first-exit signs weight the harmonic rays by 1 and (1/2)^x.
    p, b = F(2, 3), F(1, 3)
    root = b/p
    old = None
    for n in range(9):
        sites = list(range(-n, n+1))
        mat = [[p if y == x+1 else b if y == x-1 else F(0)
                for y in sites] for x in sites]
        leaving = [[b*int(x == -n), p*int(x == n)] for x in sites]
        exit_law = matrix_product(resolvent(mat), leaving)
        a = exit_law[n]
        assert sum(a) == 1
        assert sum(v*root**j for v, j in zip(a, (-n-1, n+1))) == 1
        for i, x in enumerate(sites):
            assert sum(exit_law[i]) == 1
            assert sum(v*root**j for v, j in zip(exit_law[i], (-n-1, n+1))) == root**x
        if old is not None:
            backward = [[old[i]*exit_law[idx][j]/a[j] for j in (0, 1)]
                        for i, idx in enumerate((0, 2*n))]
            assert all(sum(col) == 1 for col in zip(*backward))
            for t in (F(0), F(1, 3), F(1)):
                new = [v*(1-t+t*root**x) for v, x in zip(a, (-n-1, n+1))]
                prev = [v*(1-t+t*root**x) for v, x in zip(old, (-n, n))]
                assert [sum(c*v for c, v in zip(row, new)) for row in backward] == prev
        old = a
    print("Discount-free exit matrices, characters and coherent sphere laws passed")


def determinant(mat):
    mat = [row[:] for row in mat]
    result = F(1)
    for i in range(len(mat)):
        j = next((k for k in range(i, len(mat)) if mat[k][i]), None)
        if j is None:
            return F(0)
        if i != j:
            mat[i], mat[j] = mat[j], mat[i]
            result = -result
        pivot = mat[i][i]
        result *= pivot
        for j in range(i+1, len(mat)):
            if mat[j][i]:
                coeff = mat[j][i]/pivot
                mat[j] = [a-coeff*b for a, b in zip(mat[j], mat[i])]
    return result


def check_exit_cofactors():
    # Compare stationary hitting equations with (11.9) for every ordered
    # electrode pair on two small intervals, independently of the stalk test.
    for q in (2, 3):
        n = 2*q+1
        ids = range(n)
        P = [[F(i+1, i+4) if j == (i+1) % n else
              F(3, i+4) if j == (i+2) % n else F(0) for j in ids] for i in ids]
        L = [[F(i == j)-P[i][j] for j in ids] for i in ids]
        cof = [determinant([[L[i][j] for j in ids if j != x]
                            for i in ids if i != x]) for x in ids]
        assert min(cof) > 0
        assert all(sum(cof[i]*L[i][j] for i in ids) == 0 for j in ids)
        for word in product(range(3), repeat=n):
            if 1 not in word or 2 not in word:
                continue
            t, u, v = [[i for i, a in enumerate(word) if a == mark] for mark in range(3)]
            sub = [[P[i][j] for j in t] for i in t]
            killed = [[L[i][j] for j in t] for i in t]
            hit = [sum(P[i][j] for j in v) for i in ids]
            via = [sum(c*hit[j] for j, c in zip(t, row)) for row in resolvent(sub)]
            det = determinant(killed)
            assert det > 0
            flux = F(0)
            for i in u:
                success = hit[i]+sum(P[i][j]*z for j, z in zip(t, via))
                block = [[hit[i]]+[P[i][j] for j in t]] + [
                    [-hit[j]]+row for j, row in zip(t, killed)]
                assert cof[i]*determinant(block) == cof[i]*success*det
                flux += cof[i]*success
            assert flux > 0
    print("All ordered electrode pairs on two intervals passed the cofactor formula")


def check_height_obstruction():
    for q in (2, 3, 5):
        for cap in (2, 5, 9):
            d = 2*cap
            g = q+1
            n = q*d+1
            assert n > cap*g and 1+q*d == n
            assert F(1, g*g)/F(1, g*n) > cap
            # At each target, d disjoint insertion classes cover q*d letters.
            assert {(a, (a-s) % (d+1)) for a in range(d+1) for s in range(1, d+1)} == {
                (a, b) for a in range(d+1) for b in range(d+1) if a != b}
    print("Four-factor placements versus bounded uniform launch heights passed")


def main():
    if not __debug__:
        raise RuntimeError("The verifier requires enabled assertions")
    check_substitution()
    check_exit_coordinates()
    check_exit_cofactors()
    check_abelian()
    check_trees()
    check_channel()
    check_certificates()
    check_flux()
    check_height_obstruction()
    check_blindness()
    print("All finite exact checks passed.")


if __name__ == "__main__":
    main()

