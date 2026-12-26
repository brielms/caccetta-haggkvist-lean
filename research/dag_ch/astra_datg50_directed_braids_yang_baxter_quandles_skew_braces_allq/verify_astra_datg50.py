#!/usr/bin/env python3
"""Finite exact checks for DATG 50. Run with assertions enabled."""
from collections import Counter
from fractions import Fraction
from itertools import permutations, product
from math import comb, gcd, lcm, prod


def hom_rank(columns, p):
    """Column reduction over the prime field, using the largest row as pivot."""
    pivots = {}
    for column in columns:
        v = {i: a % p for i, a in column.items() if a % p}
        while v:
            i = max(v)
            a = v[i]
            if i not in pivots:
                b = pow(a, -1, p)
                pivots[i] = {j: b * c % p for j, c in v.items()}
                break
            for j, c in pivots[i].items():
                value = (v.get(j, 0) - a * c) % p
                if value:
                    v[j] = value
                else:
                    v.pop(j, None)
    return len(pivots)


def hom_faces(word, r, rows):
    """Slide each strand out at the left and at the right, then delete it."""
    column = {}
    for i in range(len(word)):
        for step in (-1, 1):
            w = list(word)
            j = i
            while 0 <= j + step < len(w):
                k = min(j, j + step)
                w[k], w[k + 1] = r[w[k], w[k + 1]]
                j += step
            del w[j]
            row = rows.get(tuple(w))
            if row is not None:
                column[row] = column.get(row, 0) + (-step if i % 2 == 0 else step)
    return {i: a for i, a in column.items() if a}


def hom_complex(n, r, free_rank, *, normalized=False, torsion=1, primes=(101,)):
    """Compare actual face ranks with the predicted dimensions including UCT terms."""
    through = 3 if n <= 4 else 2
    rows, previous, ranks = {(): 0}, [{}], {p: 0 for p in primes}
    for degree in range(1, through + 2):
        basis, columns = {}, []
        for w in product(range(n), repeat=degree):
            col = hom_faces(w, r, rows)
            if normalized and any(r[pair] == pair for pair in zip(w, w[1:])):
                assert not col
                continue
            square = {}
            for i, a in col.items():
                for j, b in previous[i].items():
                    square[j] = square.get(j, 0) + a * b
            assert not any(square.values())
            basis[w] = len(columns)
            columns.append(col)
        for p in primes:
            rank = hom_rank(columns, p)
            if degree > 1:
                expected = free_rank(degree - 1) + (torsion % p == 0)
                actual = len(rows) - ranks[p] - rank
                assert actual == expected, (n, normalized, degree - 1, p, actual, expected)
            ranks[p] = rank
        rows, previous = basis, columns


def hom_solution(n, r, involutive, group_order):
    """Nondegeneracy, both diagonals, the braid relation and translation group."""
    xs = range(n)
    identity = tuple(xs)
    assert len(set(r.values())) == n * n
    assert all(r[r[pair]] == pair for pair in r) == involutive
    left = [tuple(r[x, y][0] for y in xs) for x in xs]
    right = [tuple(r[x, y][1] for x in xs) for y in xs]
    for permutations in (left, right):
        assert all(sorted(f) == list(xs) for f in permutations)
        assert sorted(f.index(i) for i, f in enumerate(permutations)) == list(xs)
    group, queue = {identity}, [identity]
    generators = set(left + right)
    for f in queue:
        for h in generators:
            fh = tuple(f[i] for i in h)
            if fh not in group:
                group.add(fh)
                queue.append(fh)
    assert len(group) == group_order
    for x, y, z in product(xs, repeat=3):
        a, b = r[x, y]
        c, d = r[b, z]
        u, v = r[y, z]
        s, t = r[x, u]
        assert (*r[a, c], d) == (s, *r[t, v])
    return list(zip(left, right))


def hom_alexander(n):
    g = gcd(n, 2)
    r = {(x, y): (y, (2 * y - x) % n) for x, y in product(range(n), repeat=2)}
    hom_complex(n, r, lambda j: g ** j)
    hom_complex(n, r, lambda j: g * (g - 1) ** (j - 1), normalized=True)
    size, table = n, r
    while True:
        order = 2 * size // gcd(size, 2) if size > 2 else 1
        actions = hom_solution(size, table, size <= 2, order)
        reduced = size // gcd(size, 2)
        assert all((actions[x] == actions[y]) == (x % reduced == y % reduced)
                   for x, y in table)
        if reduced == size:
            break
        table = {(x % reduced, y % reduced): (b % reduced, c % reduced)
                 for (x, y), (b, c) in table.items()}
        assert all(table[x, y] == (y, (2 * y - x) % reduced) for x, y in table)
        size = reduced

    # Elements d_x e_0^k in (Z^(g-1) + g Z/n) semidirect Z, t = -1.
    def generator(x):
        return (x % g, x - x % g, 1)

    def multiply(u, v):
        a, b, k = u
        c, d, ell = v
        return a + c, (b + (-2 * c - d if k % 2 else d)) % n, k + ell

    for (x, y), (u, v) in r.items():
        assert multiply(generator(x), generator(y)) == multiply(generator(u), generator(v))
    for x, y, z in product(map(generator, range(n)), repeat=3):
        assert multiply(multiply(x, y), z) == multiply(x, multiply(y, z))


def hom_permutation(lengths):
    """One shift or disjoint shifts, with both rack and involutive braidings."""
    f = []
    for m in lengths:
        start = len(f)
        f.extend(start + (i + 1) % m for i in range(m))
    n = len(f)
    pairs = list(product(range(n), repeat=2))
    primes = tuple(p for p in (2, 3, 5, 7, 101) if p == 101 or lcm(*lengths) % p == 0)
    rack = {(x, y): (y, f[x]) for x, y in pairs}
    inv = {(x, y): (f[y], f.index(x)) for x, y in pairs}
    for r in (rack, inv):
        assert len(set(hom_solution(n, r, r is inv, lcm(*lengths)))) == 1
    # Twisting the second position by f converts every defining relation to a swap.
    for (x, y), (u, v) in inv.items():
        assert (u, f[v]) == (f[y], x)
    hom_complex(n, rack, lambda j: len(lengths) ** j, primes=primes)

    def orbits(j):
        return sum(prod(ms) // lcm(*ms) for ms in product(lengths, repeat=j))

    for normalized in (False, True):
        def free_rank(j):
            if not normalized:
                return orbits(j)
            return sum((-1) ** (j - i) * comb(j - 1, i - 1) * orbits(i)
                       for i in range(1, j + 1))

        hom_complex(n, inv, free_rank, normalized=normalized, torsion=gcd(*lengths),
                    primes=primes)


def check_homology(q):
    n = q + 1
    hom_alexander(n)
    hom_permutation((n,))
    hom_permutation((2, 3 + q % 2))
    mixed = {(x, y): ((y + 1) % n, (x + 1) % n)
             for x, y in product(range(n), repeat=2)}
    assert len(set(hom_solution(n, mixed, False, n))) == 1
    k = gcd(n, 2)
    hom_complex(n, mixed, lambda j: k ** (j - 1))
    # The group of the mixed shift reduces to the involutive law on k colors.
    for (x, y), (u, v) in mixed.items():
        assert sorted((x % k, (y + 1) % k)) == sorted((u % k, (v + 1) % k))
    for x in range(n):
        assert mixed[x, (x - 1) % n] == (x, (x + 1) % n)


def pr_bits(values):
    return sum(1 << i for i in values)


def pr_reach(start, mask, neighbors):
    seen = todo = 1 << start
    while todo and seen != mask:
        bit = todo & -todo
        todo ^= bit
        fresh = neighbors(bit.bit_length() - 1) & mask & ~seen
        todo |= fresh
        seen |= fresh
    return seen


def check_prime_graph(q, out):
    """Strong connectivity, short returns, primeness and degree obstructions."""
    n = len(out)
    full = (1 << n) - 1
    outgoing = list(map(pr_bits, out))
    incoming = [0] * n
    for i, row in enumerate(out):
        assert i not in row
        for j in row:
            assert 0 <= j < n
            incoming[j] |= 1 << i
    for side in (outgoing, incoming):
        assert pr_reach(0, full, side.__getitem__) == full
    powers = outgoing
    for _ in range(1, q):
        nxt = []
        for i, row in enumerate(out):
            bits = 0
            for j in row:
                bits |= powers[j]
            assert not (bits >> i) & 1
            nxt.append(bits)
        powers = nxt
    degrees = [bits.bit_count() for bits in incoming]
    assert len(set(degrees)) >= 3 and 1 + q * max(degrees) > n
    assert any(len(row) != degrees[i] for i, row in enumerate(out))

    # With i fixed, j forces every distinguisher of i,j into its module.
    # Proper nontrivial modules through i correspond to nonempty proper
    # forward-closed subsets of this auxiliary graph on V minus i.
    for i in range(n):
        mask = full ^ (1 << i)
        start = int(i == 0)
        oi, ii = outgoing[i], incoming[i]

        def force(j):
            return (oi ^ outgoing[j]) | (ii ^ incoming[j])

        def reverse(k):
            pred = incoming[k] ^ (full if (oi >> k) & 1 else 0)
            succ = outgoing[k] ^ (full if (ii >> k) & 1 else 0)
            return pred | succ

        assert pr_reach(start, mask, force) == mask
        assert pr_reach(start, mask, reverse) == mask


def check_quandle_game(q):
    g = q + 1
    layers, out = [], []
    for i in range(g):
        n = 5 * g * g if i == 0 else 2 * g + 4
        layer = list(range(len(out), len(out) + n))
        layers.append(layer)
        out.extend({v} for v in layer[1:] + layer[:1])
    old = [set(layer[:2]) for layer in layers]
    points = [(i, j) for i in range(g) for j in range(g)]
    charge = {(i, j): layers[i][2 + q + j] for i, j in points}
    z = {(a, b): layers[0][2 + q + g + 1 + a * g + b] for a, b in points}
    targets = set(z.values())
    assert max(targets) < layers[0][-2]
    for i, layer in enumerate(layers):
        after = (i + 1) % g
        for u in layer:
            out[u].update(old[after])
        out[layer[0]].add(layers[after][-1])
    for (i, j), u in charge.items():
        if i:
            out[u].update(z[a, (j - a * i) % g] for a in range(g))
    check_prime_graph(q, out)
    assert len(out) == 5 * g * g + (g - 1) * (2 * g + 4)

    # The spanning cycles force the uniform symmetrized quadratic law.
    # The cones, joined paths and common out-sets check the hypotheses
    # of the rank-one obstruction, including the exceptional crossings.
    for i, layer in enumerate(layers):
        after = (i + 1) % g
        later = (i + 2) % g
        p, b, c = layers[after][-1], *layers[after][:2]
        assert b in out[p] and c in out[b]
        assert out[layer[0]] & out[layer[1]] == old[after]
        assert p in out[layer[0]] and p not in out[layer[1]]
        for u, v in zip(layer, layer[1:] + layer[:1]):
            assert v in out[u] and old[after] <= out[u]
            assert out[v].isdisjoint(old[later])
            rest = out[u] - old[after] - {v}
            if u == layer[0]:
                rest.remove(p)
            assert rest <= targets
            if rest:
                assert u in charge.values() and u not in targets

    support = set.union(*old)
    charged = set(charge.values())
    assert len(support) == 2 * g and len(charged) == g * g
    rows = [int(u in support) + q * len(row & support) for u, row in enumerate(out)]
    assert min(rows) == 2 * q and all(rows[u] == 2 * q for u in charged)

    # R_a(x) = T x + (I-T)a, T(x,y)=(-y,x+y).
    def right(x, a):
        i, j = x
        u, v = a
        return ((-j + u + v) % g, (i + j - u) % g)

    table = {a: {x: right(x, a) for x in points} for a in points}
    for a, ra in table.items():
        assert ra[a] == a and len(set(ra.values())) == g * g
        for b, rb in table.items():
            rab = table[rb[a]]
            assert all(rb[ra[x]] == rab[rb[x]] for x in points)
    inverse = {y: x for x, y in table[0, 0].items()}
    turns = {}
    for dx, dy in ((1, 0), (0, 1)):
        a = ((-dy) % g, (dx + dy) % g)
        shift = {x: table[a][inverse[x]] for x in points}
        for i, j in points:
            assert shift[i, j] == ((i + dx) % g, (j + dy) % g)
        orbits = []
        for x in points:
            orbit = []
            y = x
            for _ in range(g):
                orbit.append(charge[y])
                y = shift[y]
            assert y == x and len(set(orbit)) == g
            orbits.append(orbit)
        turns[dy] = orbits

    # Check all base points and columns independently, then the dual.
    loads = []
    for y in range(len(out)):
        f = {u: int(u == y) + q * int(y in out[u]) for u in charged}
        assert all(sum(f[u] for u in orbit) <= q for orbit in turns[y in targets])
        loads.append(sum(f.values()))
    assert max(loads) == q * g
    assert all(loads[y] == q * g for y in support)
    # Old columns preclude repeating a layer in a common g-tuple.
    # Every pair selected in layers 1 and 2 overloads a common target.
    for i in range(g):
        assert all(old[(i + 1) % g] <= out[charge[i, j]] for j in range(g))
    for j, k in points:
        a = (k - j) % g
        y = z[a, (j - a) % g]
        assert y in out[charge[1, j]] & out[charge[2, k]]
    size = sum(map(len, out))
    assert size == 3 * len(out) + g + (g - 1) * g * g
    return len(out), size


def heisenberg(g):
    def mul(x, y):
        i, a, b = x
        j, c, d = y
        return (i + j) % (2 * g), (a + c) % g, (b + d + i * c) % g

    def inv(x):
        i, a, b = x
        return -i % (2 * g), -a % g, (i * a - b) % g

    def add(x, y):
        i, a, b = x
        j, c, d = y
        return (i + (-1)**i * j) % (2 * g), (a + c) % g, (b + d) % g

    def lam(x, y):
        i, j = x[0], y[0]
        return (-1)**i * j % (2 * g), y[1], (y[2] + i * y[1]) % g

    return mul, inv, add, lam


def check_brace_game(q, expanded):
    g = q + 1
    m = g * g if expanded else g
    old, private, out = [], [], []
    for i in range(g):
        for cycles, size in ((old, m), (private, m + (i == 0))):
            ring = list(range(len(out), len(out) + size))
            cycles.append(ring)
            out.extend({v} for v in ring[1:] + ring[:1])
    for i in range(g):
        j = (i + 1) % g
        for v in private[i]:
            out[v].update(old[i][:2])
        for v in old[i] + private[i]:
            out[v].update(old[j])
        out[old[i][-1]].update((private[i][1], private[j][0]))
    check_prime_graph(q, out)
    paid = set().union(*old)
    for i in range(g):
        j = (i + 1) % g
        for ring in (old[i], private[i]):
            for x, y in zip(ring, ring[1:] + ring[:1]):
                assert y in out[x] and set(old[j]) <= out[x]
                assert out[y].isdisjoint(old[(j + 1) % g])
        assert set.intersection(*(out[v] for v in old[i])) == set(old[j])
        assert private[j][0] in out[old[i][-1]] - out[old[i][0]]
        assert old[j][0] in out[private[j][0]]
        assert private[i][1] in out[old[i][-1]] and old[i][0] in out[private[i][0]]
    num = q * m + g
    scores = [int(x in paid) + q * len(out[x] & paid) for x in range(len(out))]
    assert min(scores) == num and {scores[x] for x in paid} == {num}
    mul, inv, add, lam = heisenberg(g)
    group = list(product(range(2 * g), range(g), range(g)))
    zero = (0, 0, 0)
    label = {(i, a, b): old[i % g][a * g + b if expanded else b] for i, a, b in group}
    choices = {v: u for u, v in label.items()}
    inc = [set() for _ in out]
    for x, y in label.items():
        for v in out[y]:
            inc[v].add(x)
    e, f = (1, 0, 0), (0, 1, 0)
    central = mul(mul(mul(f, e), inv(f)), inv(e))
    assert central == (0, 0, q)
    for x in group:
        assert mul(inv(x), x) == zero
        for y in (e, f, central):
            assert add(x, lam(x, y)) == mul(x, y)
            for z in (e, f, central):
                assert lam(mul(x, y), z) == lam(x, lam(y, z))
                assert lam(x, add(y, z)) == add(lam(x, y), lam(x, z))
    maximal = Fraction(0)
    checked = set()
    for y in range(len(out)):
        fiber = {x for x in group if label[x] == y}
        root = choices.get(y)
        if root is None:
            i, a, b = next(iter(inc[y]), zero)
            root = (i, a, (b + 1) % g)
        mask = frozenset(mul(inv(root), x) for x in inc[y])
        forbidden = {zero} | {mul(inv(root), x) for x in fiber}
        if y in paid:
            assert len(mask) == (m + 1) * (2 * g * g // m)
            if root[2] or not expanded:
                assert central in mask
            for i, a, b in fiber:
                neg = ((-1)**(i + 1) * i % (2 * g), -a % g, -b % g)
                steps = (add(neg, s) for s in inc[y])
                assert any(add(t, t) == zero for t in steps)
        else:
            assert len(mask) <= 2 * g * g // m
        key = mask, frozenset(forbidden)
        if key not in checked:
            checked.add(key)
            ball, excess = {zero}, 0
            for _ in range(q):
                added = {mul(x, s) for x in ball for s in mask}
                assert not (added & forbidden)
                gain = len(added - ball)
                assert gain >= len(mask)
                excess += gain - len(mask)
                ball |= added
            assert len(group) - len(fiber) - q * len(mask) == (
                len(group) - len(ball | forbidden) + excess + int(not fiber))
        maximal = max(maximal, Fraction(q * len(mask) + len(fiber), len(group)))
    assert maximal == Fraction(num, g * m)
    return len(out), maximal


def interval(n, d):
    return [{(i + s) % n for s in range(1, d + 1)} for i in range(n)]


def substitute(base, children):
    ids, out = [], []
    for child in children:
        ids.append(list(range(len(out), len(out) + len(child))))
        out.extend(set() for _ in child)
    for i, child in enumerate(children):
        for x, row in enumerate(child):
            out[ids[i][x]].update(ids[i][y] for y in row)
            for j in base[i]:
                out[ids[i][x]].update(ids[j])
    return out


def walk_words(out, k):
    def extend(w):
        if len(w) == k:
            if w[0] in out[w[-1]]:
                yield w
        else:
            for y in out[w[-1]]:
                yield from extend(w + (y,))

    for x in range(len(out)):
        yield from extend((x,))


def energy(out, w):
    return sum(y in out[x] for x in w for y in w)


def full_twist(out, w):
    a, cost = list(w), 0
    for _ in w:
        for i in range(len(w) - 1):
            cost += a[i + 1] in out[a[i]]
            a[i], a[i + 1] = a[i + 1], a[i]
    assert tuple(a) == w and cost == energy(out, w)
    return cost


def check_partitions(q):
    g = q + 1
    for d in (1, 2, 3):
        n = q * d + 1
        out = interval(n, d)
        assert all(sum(v in row for row in out) == d for v in range(n))
        for k in range(1, g + 2):
            direct = Counter(full_twist(out, w) for w in walk_words(out, k))
            predicted = Counter()
            for steps in product(range(1, d + 1), repeat=k):
                if sum(steps) % n:
                    continue
                w = tuple(sum(steps[:j]) % n for j in range(k))
                predicted[energy(out, w)] += n
            assert direct == predicted and bool(direct) == ((k + n - 1) // n <= k * d // n)
            if k == g:
                assert sum(direct.values()) == n * comb(d + q - 1, q)
        # Homogeneous switches on tight intervals preserve the integer advance.
        pairs = list(product(range(1, d + 1), repeat=2))
        for a, b in pairs:
            assert (a + b) % n == a + b and b in out[0] and a + b in out[b]
            if a + b <= d:
                assert a + b in out[0]
        assert sum((x + y) ** 2 for x, y in pairs) == (
            2 * d * sum(i * i for i in range(1, d + 1)) + 2 * sum(range(1, d + 1)) ** 2)
        assert all(sum(w) < n for w in product(range(1, d + 1), repeat=q))
    base = interval(g, 1)
    children = [interval(g, 1), [set(), set()]] + [[set()] for _ in range(g - 2)]
    out = substitute(base, children)
    for k in (q, g, g + 1):
        direct = Counter(full_twist(out, w) for w in walk_words(out, k))
        predicted = Counter()
        for start in range(g):
            for moves in product((0, 1), repeat=k):
                if sum(moves) % g:
                    continue
                b = tuple((start + sum(moves[:t])) % g for t in range(k))
                if not any(moves):
                    child = children[start]
                    predicted.update(energy(child, w) for w in walk_words(child, k))
                    continue
                polynomial = Counter({energy(base, b): 1})
                for i in set(b):
                    pos = [j for j in range(k) if b[j] == i]
                    sub = Counter()
                    for vals in product(range(len(children[i])), repeat=len(pos)):
                        a = dict(zip(pos, vals))
                        if all(a[(j + 1) % k] in children[i][a[j]] for j in pos
                               if (j + 1) % k in a):
                            sub[energy(children[i], vals)] += 1
                    updated = Counter()
                    for e, r in polynomial.items():
                        for f, s in sub.items():
                            updated[e + f] += r * s
                    polynomial = updated
                predicted.update(polynomial)
        assert direct == predicted
    return out


def check_incidence(out):
    n = len(out)
    colors = list(product(range(n), range(2)))
    for involutive in (False, True):
        def switch(x, y):
            i, a = x
            j, b = y
            return (j, b ^ (involutive and i in out[j])), (i, a ^ (j in out[i]))

        table = {(x, y): switch(x, y) for x, y in product(colors, repeat=2)}
        assert len(set(table.values())) == len(table)
        assert all(table[v] == k for k, v in table.items()) == involutive
        for x, y, z in product(colors, repeat=3):
            a, b = table[x, y]
            c, d = table[b, z]
            u, v = table[y, z]
            s, t = table[x, u]
            assert (*table[a, c], d) == (s, *table[t, v])
            if involutive:
                def straighten(w):
                    return [(i, (a - sum(j in out[i] for j, _ in w[:k])) % 2)
                            for k, (i, a) in enumerate(w)]
                p, r, h = straighten((x, y, z))
                assert straighten((a, c, d)) == [r, h, p]
    assert all(out) and all(any(i in row for row in out) for i in range(n))


def check_blind(q):
    n = 2 * q + 1
    full = interval(n, 2)
    cut = [row.copy() for row in full]
    cut[0].remove(2)
    for out in (full, cut, interval(n, 1)):
        assert all((i + 1) % n in row for i, row in enumerate(out))
        assert all(not list(walk_words(out, k)) for k in range(1, q + 1))
        assert hom_rank([{i: 1 for i in row} for row in out], 3) == n
        assert len(set(map(frozenset, out))) == n
        assert len({tuple(i for i in range(n) if j in out[i]) for j in range(n)}) == n
        check_incidence(out)
    # Solve M^T h = n e_2 - 1, then perturb the uniform law for a strict dual.
    matrix = [[Fraction(int(x == y) + q * int(y in full[x])) for x in range(n)]
              + [Fraction(n * int(y == 2) - 1)] for y in range(n)]
    for i in range(n):
        j = next(j for j in range(i, n) if matrix[j][i])
        matrix[i], matrix[j] = matrix[j], matrix[i]
        matrix[i] = [v / matrix[i][i] for v in matrix[i]]
        for j in range(n):
            if j != i:
                matrix[j] = [a - matrix[j][i] * b for a, b in zip(matrix[j], matrix[i])]
    h = [row[-1] for row in matrix]
    eps = Fraction(1, 4 * n * n) / (1 + max(map(abs, h)))
    p = [Fraction(1, n) + eps * v for v in h]
    assert min(p) > 0 and sum(p) == 1
    assert all(p[y] + q * sum(p[x] for x in range(n) if y in cut[x]) < 1 for y in range(n))



def check_switch(samples, switch, mul, *, involutive):
    pair = {(a, b): switch(a, b) for a, b in product(samples, repeat=2)}
    assert set(pair) == set(pair.values())
    assert all(pair[v] == k for k, v in pair.items()) == involutive
    for x in samples:
        assert {pair[x, y][0] for y in samples} == set(samples)
        assert {pair[y, x][1] for y in samples} == set(samples)
    for (x, y), (v, z) in pair.items():
        assert mul(x, y) == mul(v, z)
    for x, y, z in product(samples, repeat=3):
        a, b = pair[x, y]
        c, d = pair[b, z]
        u, v = pair[y, z]
        s, t = pair[x, u]
        assert (*pair[a, c], d) == (s, *pair[t, v])


def check_braces(q):
    g = q + 1
    # Tight invariant prefix with a shear action. Compute both Cayley graphs.
    group = list(product(range(g), repeat=3))
    mask = [(1, a, b) for a, b in product(range(g), repeat=2)]
    mask += [(0, 1, b) for b in range(g)] + [(0, 0, 1)]
    zero = (0, 0, 0)

    def add(x, y):
        return tuple((a + b) % g for a, b in zip(x, y))

    def lam(x, y):
        return y[0], y[1], (y[2] + x[0] * y[1]) % g

    def mul(x, y):
        return add(x, lam(x, y))

    def braid(x, y):
        v = lam(x, y)
        return v, (x[0], x[1], (x[2] - v[0] * x[1]) % g)

    check_switch(mask, braid, mul, involutive=True)
    actions = {x: tuple(braid(x, y)[0] for y in mask) for x in mask}
    assert len(set(actions.values())) == 2
    for x, y in product(mask, repeat=2):
        assert (actions[x] == actions[y]) == (x[0] == y[0])
        a, b = braid(x, y)
        assert (actions[a], actions[b]) == (actions[y], actions[x])
    # Lift triangular increment exchange and test the projected coset relation.
    for x, y in product(mask, repeat=2):
        a, b = braid(x, y)
        assert (a, lam(a, b)) == (lam(x, y), x)
    for i in range(g):
        cell = [x for x in group if x[0] == i]
        destinations = {(i + s[0]) % g for s in mask}
        assert all({mul(x, s)[0] for s in mask} == destinations ==
                   {add(x, s)[0] for s in mask} for x in cell)
    assert len(group) == 1 + q * len(mask)
    steps = set(mask)
    cycle = interval(g, 1)
    inner = substitute(cycle, [cycle] * g)
    tower = substitute(cycle, [inner] * g)
    index = {x: i for i, x in enumerate(group)}
    for x in group:
        assert {lam(x, s) for s in mask} == steps
        assert {index[mul(x, s)] for s in mask} == tower[index[x]]
        assert {index[add(x, s)] for s in mask} == tower[index[x]]
    counts = Counter({zero: 1})
    for j in range(1, g + 1):
        nxt, other = Counter(), Counter()
        for x, n in counts.items():
            for s in mask:
                nxt[mul(x, s)] += n
                other[add(x, s)] += n
        assert nxt == other and bool(nxt[zero]) == (j == g)
        counts = nxt
    # A trivial skew brace with a nonabelian additive group and a normal mask.
    def dihedral(x, y):
        i, a, b = x
        j, c, d = y
        return (i + j) % g, (a + (-1)**b * c) % 3, b ^ d

    def hurwitz(x, y):
        i, a, b = y
        inv = (-i % g, -(-1)**b * a % 3, b)
        return y, dihedral(dihedral(inv, x), y)

    normal = [(1, a, b) for a, b in product(range(3), range(2))]
    check_switch(normal, hurwitz, dihedral, involutive=False)
    assert len({tuple(hurwitz(x, y)[1] for x in normal) for y in normal}) == 6
    # Semidirect extension, full first coset and inversion on the inner group.
    ext = list(product(range(2 * g), range(g)))
    s = {(1, a) for a in range(g)} | {(0, 1)}
    for i, a in ext:
        actual = {((i + j) % (2 * g), (a + (-1)**i * b) % g) for j, b in s}
        expected = {((i + 1) % (2 * g), b) for b in range(g)} | {
            (i, (a + (-1)**i) % g)}
        assert actual == expected
        # The inner coordinate at layer i is (-1)^i a.
        assert {(j, (-1)**j * b % g) for j, b in actual} == {
            ((i + 1) % (2 * g), b) for b in range(g)} | {(i, ((-1)**i * a + 1) % g)}
    # The additive dihedral reflection and multiplicative shift have different orders.
    circ, _, plus, _ = heisenberg(g)
    v = (1, 0, 0)
    assert plus(v, v) == zero
    x = zero
    for _ in range(q):
        x = circ(x, v)
        assert x != zero
    # Check a cyclic wreath action on a binary vector space at basis vectors.
    def rotate(a, i):
        return a[-i:] + a[:-i] if i else a

    def wreath(x, y):
        i, a = x
        j, b = y
        return ((i + j) % g, tuple(v ^ w for v, w in zip(a, rotate(b, i))))

    basis = [tuple(int(i == j) for j in range(g)) for i in range(g)]
    probes = list(zip(range(g), basis))
    for x, y, z in product(probes, repeat=3):
        assert wreath(wreath(x, y), z) == wreath(x, wreath(y, z))
    # Non-nilpotent tight semidirect example, tested by exact congruences.
    r = q * g
    m = sum(r**j for j in range(g))
    assert m % q == 1 % q and gcd(m, r - 1) == 1 and pow(r, g, m) == 1
    assert all(pow(r, j, m) != 1 for j in range(1, g))
    assert g * m == 1 + q * (m + (m - 1) // q)


def check_defect():
    # Perfect bottom group, certified by generating it with commutators.

    group = [p for p in permutations(range(5))
             if sum(p[i] > p[j] for i in range(5) for j in range(i + 1, 5)) % 2 == 0]

    def mul(a, b):
        return tuple(a[i] for i in b)

    inv = {a: tuple(a.index(i) for i in range(5)) for a in group}
    derived = {mul(mul(a, b), mul(inv[a], inv[b])) for a in group for b in group}
    assert len(derived) == 60 and derived == set(group)
    for q in (62, 63, 101):
        assert 60 * (q + 1) - q * 60 - 1 == 59 < q - 2
        assert all(j % (q + 1) for j in range(1, q + 1))


def integer_factors(columns, size):
    """Unimodular Euclidean reduction of a small integer boundary matrix."""
    rows = [[col.get(i, 0) for col in columns] for i in range(size)]
    factors = []
    while rows and rows[0]:
        pivot = min(((abs(x), i, j) for i, row in enumerate(rows)
                     for j, x in enumerate(row) if x), default=None)
        if pivot is None:
            break
        _, i, j = pivot
        rows[0], rows[i] = rows[i], rows[0]
        for row in rows:
            row[0], row[j] = row[j], row[0]
        a = rows[0][0]
        for i, row in enumerate(rows[1:], 1):
            if row[0]:
                k = row[0] // a
                rows[i] = [x - k * y for x, y in zip(row, rows[0])]
        if any(row[0] for row in rows[1:]):
            continue
        for j in range(1, len(rows[0])):
            rows[0][j] %= a
        if any(rows[0][1:]):
            continue
        bad = next((r for r in rows[1:] if any(v % a for v in r)), None)
        if bad is not None:
            rows[0] = [x + y for x, y in zip(rows[0], bad)]
            continue
        factors.append(abs(a))
        rows = [row[1:] for row in rows[1:]]
    assert all(b % a == 0 for a, b in zip(factors, factors[1:]))
    return factors


def check_integral(q):
    n = q + 1
    pairs = list(product(range(n), repeat=2))
    inv = {(x, y): ((y + 1) % n, (x - 1) % n) for x, y in pairs}
    rack = {(x, y): (y, (x + 1) % n) for x, y in pairs}
    alex = {(x, y): (y, (2 * y - x) % n) for x, y in pairs}
    for r in (inv, rack, alex):
        for norm in ((False,) if r is rack else (False, True)):
            rows = {(x,): x for x in range(n)}
            ranks, prev = [], 0
            for deg in (2, 3):
                words = [w for w in product(range(n), repeat=deg) if not norm or
                         all(r[xy] != xy for xy in zip(w, w[1:]))]
                cols = [hom_faces(w, r, rows) for w in words]
                factors = integer_factors(cols, len(rows))
                torsion = [v for v in factors if v > 1]
                if r is inv:
                    assert torsion == ([n] if deg == 2 else [])
                elif r is rack or deg == 2:
                    assert not torsion
                for prime in (2, 3, 5, 7, 101):
                    assert sum(x % prime != 0 for x in factors) == hom_rank(cols, prime)
                ranks.append(len(rows) - len(factors) - prev)
                prev = len(factors)
                rows = {w: i for i, w in enumerate(words)}
            c = gcd(n, 2)
            expected = ([1, n - int(norm)] if r is inv else
                        [1, 1] if r is rack else [c, c * (c - int(norm))])
            assert ranks == expected


def check_local_switches(q):
    for d in range(1, q + 1):
        steps = tuple(range(1, d + 1))
        for a in steps:
            for perm in permutations(steps):
                second = tuple(a + b - c for b, c in zip(steps, perm))
                if all(e in steps for e in second):
                    gap = sum(b * (e - a) for b, e in zip(steps, second))
                    assert 2 * gap == sum((b - c)**2 for b, c in zip(steps, perm))
                    assert (gap == 0) == (perm == steps)

        def middle(x, y, z):
            return (x + z - y) % (q * d + 1)

        for a, b, c in product(steps, repeat=3):
            u, v, w = a, a + b, (a + b + c) % (q * d + 1)
            i = middle(0, u, v)
            j = middle(i, v, w)
            k = middle(u, v, w)
            ell = middle(0, u, k)
            assert middle(0, i, j) == ell and j == middle(ell, k, w)


def check_operad(q):
    g = q + 1
    base, child = interval(g, 1), interval(g, 1)
    tower = substitute(base, [child] * g)
    weight = [i % 5 - 2 for i in range(g**2)]
    totals = [sum(weight[g * i:g * (i + 1)]) for i in range(g)]
    for j, row in enumerate(tower):
        i, a = divmod(j, g)
        predicted = sum(weight[g * i + b] for b in child[a]) + sum(totals[k] for k in base[i])
        assert predicted == sum(weight[b] for b in row)
    sub = [[set()], [set(), set()]] + [[set()] for _ in range(g - 2)]
    inner = substitute(child, sub)
    assert substitute(base, [inner] * g) == substitute(tower, sub * g)
    # A lift of the base cycle with final transposition has one doubled cycle.
    lift = {(i, j): ((i + 1) % g, j ^ int(i == g - 1)) for i, j in product(range(g), range(2))}
    start = x = (0, 0)
    for j in range(1, 2 * g + 1):
        x = lift[x]
        assert (x == start) == (j == 2 * g)
    # Incidence rack and quandle Betti numbers by actual faces on the unit cycle.
    r = {(x, y): (y, x ^ int(y // 2 in base[x // 2]))
         for x, y in product(range(2 * g), repeat=2)}
    hom_complex(2 * g, r, lambda j: g**j)
    hom_complex(2 * g, r, lambda j: g * (g - 1)**(j - 1), normalized=True)


    # Involution: count the orbits by averaging fixed words in the binary group.
    inv = {(x, y): (y ^ int(x // 2 in base[y // 2]), x ^ int(y // 2 in base[x // 2]))
           for x, y in product(range(2 * g), repeat=2)}

    def inv_rank(deg):
        total = sum(comb(g, h) * (2 * h)**deg for h in range(g + 1))
        assert total % (2**g) == 0
        return total // (2**g)

    hom_complex(2 * g, inv, inv_rank)
    # Every permutation of P is a probe in the augmented quandle.
    # Build the spacing permutations from a rational law on the tight interval.
    n = 2 * q + 1
    tight = interval(n, 2)
    for y in range(n):
        incoming = sorted(x for x in range(n) if y in tight[x])
        available = [x for x in range(n) if x != y and x not in incoming]
        copies = [incoming] + [available[i:i + 2] for i in range(0, len(available), 2)]
        tau = {y: y}
        for first, second in zip(copies, copies[1:] + copies[:1]):
            tau.update(zip(first, second))
        assert set(tau.values()) == set(range(n))
        points, used = set(incoming), set()
        for _ in range(q):
            assert not points & used and y not in points
            used |= points
            points = {tau[x] for x in points}
        assert points == set(incoming) and len(used) == n - 1


def main():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    for q in range(2, 7):
        check_homology(q)
        check_integral(q)
        check_operad(q)
        check_local_switches(q)
        check_incidence(check_partitions(q))
        check_blind(q)
        check_braces(q)
        tight = check_brace_game(q, False)
        slack = check_brace_game(q, True)
        n, edges = check_quandle_game(q)
        print(f"q={q}  brace {tight[0]}:{tight[1]} and {slack[0]}:{slack[1]}  "
              f"quandle n={n}, arcs={edges}, v={Fraction(q, q + 1)}  OK")
    check_defect()
    print("All exact finite checks passed.")


if __name__ == "__main__":
    main()

