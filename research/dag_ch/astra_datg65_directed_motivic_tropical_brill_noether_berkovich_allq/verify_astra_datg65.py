#!/usr/bin/env python3
"""Exact finite audits for Pillar 65. Run with -B -W error and assertions on."""
from fractions import Fraction as F
from itertools import combinations, product
from math import gcd, prod

if not __debug__:
    raise RuntimeError("Run this verifier with assertions enabled")


def adjacency(n, edges):
    out = [set() for _ in range(n)]
    inc = [set() for _ in range(n)]
    for i, j in edges:
        assert 0 <= i < n and 0 <= j < n and i != j
        out[i].add(j)
        inc[j].add(i)
    return out, inc


def graph_checks(n, edges, q, prime=False):
    out, inc = adjacency(n, edges)
    assert not mot_cyclic(n, edges, q) and mot_cyclic(n, edges, q + 1)
    for a in (out, inc):
        seen = {0}
        pending = [0]
        while pending:
            new = a[pending.pop()] - seen
            pending.extend(new)
            seen.update(new)
        assert len(seen) == n
    if prime:
        # Close each pair under vertices distinguishing either direction.
        masks = [[sum(1 << v for v in row) for row in a] for a in (out, inc)]
        full = (1 << n) - 1
        for i, j in combinations(range(n), 2):
            processed = 1 << i
            pending = 1 << j
            while pending and (processed | pending) != full:
                bit = pending & -pending
                k = bit.bit_length() - 1
                processed |= bit
                for a in masks:
                    pending |= a[i] ^ a[k]
                pending &= ~processed
            assert processed | pending == full, (q, n, i, j)
        assert all(len(set(map(len, rows))) > 1 for rows in (out, inc))
        assert any(len(a) != len(b) for a, b in zip(out, inc))
    return out, inc


def matrix(out, q):
    return [[int(i == j) + q * (j in row) for j in range(len(out))]
            for i, row in enumerate(out)]


def scores(out, w, q):
    return [w[i] + q * sum(w[j] for j in row) for i, row in enumerate(out)]


def det(rows):
    """Fraction-free Bareiss elimination with pivot sign."""
    a = [list(row) for row in rows]
    n = len(a)
    if not n:
        return 1
    last = sign = 1
    for j in range(n - 1):
        r = next((i for i in range(j, n) if a[i][j]), None)
        if r is None:
            return 0
        if r != j:
            sign *= -1
            a[j], a[r] = a[r], a[j]
        for i in range(j + 1, n):
            for k in range(j + 1, n):
                z = a[i][k] * a[j][j] - a[i][j] * a[j][k]
                assert z % last == 0
                a[i][k] = z // last
        last = a[j][j]
    return sign * a[-1][-1]


def solve(rows, rhs):
    a = [[F(x) for x in row] + [F(y)] for row, y in zip(rows, rhs)]
    for j in range(len(a)):
        pivot = next(i for i in range(j, len(a)) if a[i][j])
        a[pivot], a[j] = a[j], a[pivot]
        a[j] = [x / a[j][j] for x in a[j]]
        for i in range(len(a)):
            if i != j and a[i][j]:
                a[i] = [x - a[i][j] * y for x, y in zip(a[i], a[j])]
    return [row[-1] for row in a]


def analytic_checks(out, q):
    a = matrix(out, q)
    n = len(a)
    determinant = det(a)
    assert determinant % q == 1
    for row in zip(*a):
        assert min(row) == 0
    # Reconstruct affine pieces from primitive jumps relative to row 0.
    jumps = [[x - y for x, y in zip(row, a[0])] for row in a]
    for u, v in combinations(jumps, 2):
        assert gcd(*(x - y for x, y in zip(u, v))) == 1
    axis = list(map(min, zip(*jumps)))
    assert [[x - y for x, y in zip(row, axis)] for row in jumps] == a
    minors = [det([row[:j] + row[j+1:] for row in jumps[1:]]) for j in range(n)]
    y = solve(a, [1] * n)
    num = [v * determinant for v in y]
    assert all(x.denominator == 1 for x in num)
    assert list(map(abs, minors)) == list(map(abs, num))
    assert gcd(*minors) == gcd(*(int(x) for x in num))
    # Three outgoing rays in each factor, with all graph coordinates.
    for i in range(n):
        rays = []
        for u, v in ((1, 0), (0, 1), (-1, -1)):
            rays.append([u, v] + [u * row[i] for row in a] + [u])
        assert all(sum(col) == 0 for col in zip(*rays))
    return gcd(*minors)


def make_prime(q, d, h, step):
    """Generate the actual nested graph from maximal prefix labels."""
    m, n0 = q + 1, q*d + 1
    tree, leaves, edges = {}, [], set()

    def grow(path):
        b = n0 if len(path) == h - 1 else m
        parts = []
        tree[path] = []
        for k in range(b):
            child = path + (k,)
            tree[path].append(child)
            if len(child) < h and (k in (0, 1) if not path else k == 0):
                parts.append(grow(child))
            else:
                parts.append([len(leaves)])
                leaves.append(child)
        for i, part in enumerate(parts):
            for s in range(1, 1 + (b - 1) // q):
                edges.update(product(part, parts[(i + s) % b]))
        return sum(parts, [])

    core = grow(())
    n = len(core)
    entrances = []
    for i in (0, 1):
        base = (i,) + (0,) * (h - 2)
        incoming = {leaves.index(base + (step*j,)) for j in range(d)}
        entrances.append(incoming)
        edges.update((k, n+i) for k in incoming)
        edges.update((n+i, k) for k, word in enumerate(leaves)
                     if (word[0] - i) % m in (1, 2))
    return tree, leaves, edges, entrances


def check_harmonic(tree, leaves, inc, w, q):
    labels = {p: i for i, p in enumerate(leaves)}
    paths = set(labels) | set(tree)
    lengths = {v: (1 - F(1, len(tree[v])) if v in tree else F(1))
               for v in paths if v}
    safe_sets = []
    for j, incoming in enumerate(inc):
        values = {v: F(int(i == j) + q * (i in incoming)) for v, i in labels.items()}
        safe_sets.append({v for v, a in values.items() if a <= 1})
        for v in reversed(tree):
            values[v] = sum(values[c] for c in tree[v]) / len(tree[v])
        z = {(): values[()]}
        for v, children in tree.items():
            for c in children:
                z[c] = z[v] + lengths[c] * (values[c] - z[v])
        assert z[()] == w[j] + q * sum(w[i] for i in incoming) <= 1
        assert all(z[v] == values[v] for v in leaves)
        for v, children in tree.items():
            total = sum((z[c] - z[v]) / lengths[c] for c in children)
            if v:
                total += (z[v[:-1]] - z[v]) / lengths[v]
            assert total == 0
        # Sublevel vertices form a rooted subtree, so edge interpolation
        # cannot introduce a detached component.
        assert all(z[v] > 1 or z[v[:-1]] <= 1 for v in paths if v)
    assert all(a & b for a, b in combinations(safe_sets, 2))
    assert len(lengths) < 2 * len(leaves)


def check_petals(q, d, h, leaves, inc, w, step):
    sizes = [q + 1] * (h - 1) + [q*d + 1]
    words = list(product(*(range(b) for b in sizes)))
    labels = {v: i for i, v in enumerate(leaves)}
    petals = [[] for _ in w]
    for word in words:
        i = next(labels[word[:k]] for k in range(1, h+1) if word[:k] in labels)
        petals[i].append(word)
    assert [len(p) for p in petals] == [len(words)*x for x in w]
    for j, incoming in enumerate(inc):
        used = set(petals[j])
        for i in incoming:
            for word in petals[i]:
                if j < len(leaves):
                    target = leaves[j]
                    k = next(l for l, (a, b) in enumerate(zip(word, target)) if a != b)
                    size = sizes[k]
                    width = (size - 1) // q
                    shift = (target[k] - word[k]) % size
                    assert 1 <= shift <= width
                    letters = [(target[k] - shift - t * width) % size for t in range(q)]
                else:
                    k = h - 1
                    first = [step*l for l in range(d)]
                    rest = sorted(set(range(sizes[k])) - set(first))
                    table = first + rest
                    offset = first.index(word[k])
                    letters = [table[offset + d*t] for t in range(q)]
                for letter in letters:
                    image = word[:k] + (letter,) + word[k+1:]
                    assert image not in used
                    used.add(image)
        # One nonzero half-phase on each represented circle after summing.
        expected = len(words) if j < len(leaves) else q*d
        assert len(used) == expected


def check_primes():
    cases = [(q, d, h, step) for q in (2, 3, 4, 5, 7)
             for d, h in ((2, 2), (3, 3), (2, 4)) for step in (1, 2)]
    cases += [(2, 2, 7, 2), (3, 2, 6, 1)]
    largest = 0
    for q, d, h, step in cases:
        tree, leaves, edges, entrances = make_prime(q, d, h, step)
        n = len(leaves)
        out, inc = graph_checks(n + 2, edges, q, prime=True)
        m, r = q + 1, (q + 1)**(h-1) * (q*d + 1)
        largest = max(largest, r)
        assert n + 2 == 2*(1 + q*(d+h-2)) + m
        w = [F(1, prod(len(tree[v[:i]]) for i in range(len(v)))) for v in leaves]
        w += [F(0), F(0)]
        assert sum(w) == 1 and len(set(w[:-2])) == h
        assert scores(out, w, q) == [1]*n + [F(2*q, m)]*2
        assert scores(inc, w, q) == [1]*n + [F(q*d, r)]*2
        assert sum(x == 1/F(m) for x in w) == q-1
        assert gcd(*(int(x*r) for x in w)) == 1
        assert all((x*r).denominator == 1 for x in w)
        check_harmonic(tree, leaves, inc, w, q)
        check_petals(q, d, h, leaves, inc, w, step)
        for b in entrances[1]:
            assert 1+q*len(out[b]) == 1+q*(d+h) < r
        # Independently check the firing period, including its overload.
        lap = [[len(out[i])*int(i == j) - int(i in inc[j]) for i in range(n+2)]
               for j in range(n+2)]
        pi = solve(lap[:-1] + [[1]*(n+2)], [0]*(n+1) + [1])
        assert min(pi) > 0 and max(scores(inc, pi, q)) > 1
        assert len(inc[leaves.index((2,))]) > len(out[leaves.index((2,))])
        # The exact core grid survives the singleton head covers.
        u = [int(x*r) for x in w]
        assert all(sum(u[i] for i in row) <= (r-u[j]) // q for j, row in enumerate(inc))
        # Independently evaluate a tropical section by bottom-up substitution.
        vals = {v: (i*i + q*i + 1, i*i + q*i + 1) for i, v in enumerate(leaves)}
        for v in reversed(tree):
            parts = [vals[x] for x in tree[v]]
            b = len(parts)
            vals[v] = (sum(x for x, _ in parts),
                       min(y + q*sum(parts[(l+t) % b][0] for t in range(1, (b-1)//q+1))
                           for l, (_, y) in enumerate(parts)))
        law = [vals[v][0] for v in leaves] + [0, 0]
        assert vals[()] == (sum(law), min(scores(out, law, q)[:n]))
    return f"{len(cases)} prime graphs, harmonic equations, divisor orbits up to {largest} petals"


def blind_graph(q, reverse):
    m = q+1
    edges = {(i, (i+1) % m) for i in range(m)}
    for t in range(m, m+5):
        edges.update(((0, t), (t, 2)))
        edges.add((1, t) if reverse and t == m else (t, 1))
    return edges


def check_blind_ranks(q, reverse, edges):
    """Realize the two finite groups and enumerate subtractions."""
    m, n = q+1, q+6
    rows = div_firings(n, edges)
    assert div_index(n-1, [row[1:] for row in rows]) == 1
    assert div_index(n-1, [row[1:] for row in rows[:n]]) == 16
    if reverse:
        mods = (4, 2, 2)
        zero = (0, 0, 0)
        marks = [zero, (2, 0, 0)] + [zero]*(m-2) + [zero, (1, 0, 0),
                     (1, 1, 0), (1, 0, 1), (3, 1, 1)]
    else:
        mods = (2, 2, 2, 2)
        zero = (0,)*4
        marks = [zero]*m + [tuple(int(i == j) for j in range(4)) for i in range(4)]
        marks.append((1,)*4)
    for row in rows[:n]:
        assert all(sum(c*v[k] for c, v in zip(row, marks)) % b == 0
                   for k, b in enumerate(mods))
    group = set(product(*(range(x) for x in mods)))

    def combine(a, b, sign=1):
        return tuple((x+sign*y) % k for x, y, k in zip(a, b, mods))
    alphabet = set(marks)
    assert len(alphabet) == 6
    assert {combine(x, y) for x, y in combinations(alphabet, 2)} == group - {zero}
    balls = [{zero}]
    for _ in range(7):
        balls.append({combine(x, y) for x in balls[-1] for y in alphabet})
    spectra = []
    for degree in range(8):
        ranks = []
        for z in group:
            rank = -1
            for k in range(degree+1):
                if any(combine(z, y, -1) not in balls[degree-k] for y in balls[k]):
                    break
                rank = k
            ranks.append(rank)
        spectra.append(sorted(ranks))
    assert spectra[:3] == [[-1]*15+[0], [-1]*10+[0]*6, [0]*15+[1]]
    assert spectra[3:] == [[i-2]*16 for i in range(3, 8)]
    return spectra


def check_blind_colours(q, edges, reverse):
    m, n = q+1, q+6
    counts = mot_colours(n, edges, q)
    for z in range(n+2):
        p, u, f = [sum(a*prod(range(z-j+1, z+1)) for j, a in enumerate(row))
                   for row in counts]
        L, eps = (z-1)**(q-1), (-1)**(q-1)
        assert p == ((z-1)*(z-2)*(z-3)**5*(L-eps)
                     + (z-1)*(z-2)**5*(L+(z-1)*eps))
        assert u == z**n - z*(z**6 - (z-1)**6)
        t = m + int(reverse)
        assert f == prod(range(z-t+1, z+1))*(z-t)**(n-t)
    return counts[:2]


def check_blindness():
    for q in range(2, 15):
        m, n = q+1, q+6
        groups, colours, degrees, undirected = [], [], [], []
        for reverse in (False, True):
            edges = blind_graph(q, reverse)
            out, inc = graph_checks(n, edges, q)
            assert len(edges) == m+15
            degrees.append([sorted(map(len, r)) for r in (out, inc)])
            undirected.append({tuple(sorted(e)) for e in edges})
            groups.append(check_blind_ranks(q, reverse, edges))
            if q <= 3:
                colours.append(check_blind_colours(q, edges, reverse))
            analytic_checks(out, q)
            assert (1 in out[m]) != reverse
            w = [F(0)]*n
            p = [F(0)]*n
            if not reverse:
                w[:m] = p[:m] = [F(1, m)]*m
                value = F(1)
            else:
                c, xi = F(q, m), F(-1, q)**m
                t0 = (1-xi)/(m*(1-c*xi))
                t = [t0, (1-c*t0)/q]
                for _ in range(2, m):
                    t.append((1-t[-1])/q)
                assert t0 + (t[-1]-1)/q == 0
                value = 1/(1+(1-c)*t0/m)
                assert value < 1 and sum(t)*value == 1
                # Slot 0 of the reduced cycle corresponds to label 1 and the
                # five extra vertices. Split its dual between x and the y's.
                for i in range(1, m):
                    w[(i+1) % m] = t[i]*value
                    p[(i+1) % m] = t[-i]*value
                w[m] = p[m] = c*t0*value
                w[1] = w[m]/q
                for i in range(m+1, n):
                    p[i] = w[1]/4
            assert min(w+p) >= 0 and sum(w) == sum(p) == 1
            assert min(scores(out, w, q)) == value == max(scores(inc, p, q))
        assert undirected[0] == undirected[1] and groups[0] == groups[1]
        assert degrees[0][1] not in degrees[1]
        if colours:
            assert colours[0] == colours[1]
    return "13 reversal pairs, both exact saddle laws, vertex ranks, metric marks and colour loci"


def extra_checks():
    for q in range(2, 10):
        for d in (1, 2, 3):
            n = q*d + 1
            out = [{(i+t) % n for t in range(1, d+1)} for i in range(n)]
            index = analytic_checks(out, q)
            assert index*n == abs(det(matrix(out, q)))
        m = q+1
        edges = [(2*i+a, 2*((i+1) % m)+b) for i in range(m)
                 for a in range(2) for b in range(2)]
        out, inc = adjacency(2*m, edges)
        law = [F(1, 2*m)]*(2*m)
        assert max(scores(inc, law, q)) == min(scores(out, law, q)) < 1
        for choices in product((0, 1), repeat=m):
            p = [F(choices[i//2] == i % 2, m) for i in range(2*m)]
            assert max(scores(inc, p, q)) == 1
    return "24 interval tie indices, primitive slopes, tripod balancing, dependent row spaces"



def div_index(n, columns):
    """Exact index of a full-rank lattice given by column generators."""
    rows = [list(column) for column in columns]
    index = 1
    for i in range(n):
        for j in range(i + 1, len(rows)):
            while rows[j][i]:
                q = rows[i][i] // rows[j][i]
                rows[i], rows[j] = (
                    rows[j],
                    [a - q * b for a, b in zip(rows[i], rows[j])],
                )
        assert rows[i][i]
        index *= abs(rows[i][i])
    return index


def div_firings(n, edges):
    """Outgoing and reverse firing relations on vertex phases."""
    out = [[0] * n for _ in range(n)]
    rev = [[0] * n for _ in range(n)]
    for i, j in edges:
        out[i][i] += 1
        out[i][j] -= 1
        rev[j][j] += 1
        rev[j][i] -= 1
    return out + rev


def div_nullity(rows, p):
    """Nullity over a prime field."""
    a = [list(row) for row in rows]
    n = len(a[0])
    r = 0
    for j in range(n):
        pivot = next((i for i in range(r, len(a)) if a[i][j] % p), None)
        if pivot is None:
            continue
        a[r], a[pivot] = a[pivot], a[r]
        inv = pow(a[r][j], -1, p)
        for i in range(r + 1, len(a)):
            c = (a[i][j] * inv) % p
            if c:
                a[i] = [(x - c * y) % p for x, y in zip(a[i], a[r])]
        r += 1
    return n - r


def div_tower(h):
    """Compare (2.15)-(2.16) to the entire unrooted phase system."""
    edges = []
    for i in range(h):
        for j in range(h):
            edges.append((i * h + j, i * h + (j + 1) % h))
            edges.extend((i * h + j, ((i + 1) % h) * h + b) for b in range(h))
    full = div_firings(h * h, edges)
    a = h + 1
    f = [0]
    for _ in range(h):
        f.append(1 + a * f[-1])
    compressed = []
    for i in range(h):
        row = [0] * (2 * h)
        row[h + i] = f[h]
        compressed.append(row)
        row = [0] * (2 * h)
        row[i] = a - 1
        row[h + i] = -1
        row[(i + 1) % h] = -h
        row[h + (i + 1) % h] = -sum(f[:-1])
        compressed.append(row)
        for j in range(h):
            row = [0] * (2 * h)
            row[i] = a - 1
            row[h + i] = a * f[j] - f[(j - 1) % h]
            row[(i - 1) % h] = -h
            row[h + (i - 1) % h] = -sum(f[:-1])
            compressed.append(row)
    for p in (2, 3, 5, 7, 11):
        assert div_nullity(full, p) == div_nullity(compressed, p)
    if h <= 4:
        adj = [0] * (h * h)
        for i, j in edges:
            adj[i] |= 1 << j
            adj[j] |= 1 << i
        minimum = min(
            sum((adj[i] & ~mask).bit_count() for i in range(h * h) if mask >> i & 1)
            for mask in range(1, 1 << (h * h - 1))
        )
        assert minimum == 2 * h + 2


def div_odd_cycles():
    """Half-classes on the underlying K5 of I(5,2), over all deletion sets."""
    from itertools import combinations, permutations
    edges = list(combinations(range(5), 2))
    even = set()
    for seq in permutations(range(5), 4):
        cycle = 0
        for i in range(4):
            cycle |= 1 << edges.index(tuple(sorted((seq[i], seq[i - 1]))))
        even.add(cycle)
    assert len(even) == 15
    bip = []
    odd = []
    for mask in range(1 << len(edges)):
        selected = [e for i, e in enumerate(edges) if mask >> i & 1]
        if any(all(((color >> u) ^ (color >> v)) & 1 for u, v in selected)
               for color in range(16)):
            bip.append(len(edges) - len(selected))
        if not any(mask & cycle == cycle for cycle in even):
            component = list(range(5))
            for u, v in selected:
                old, new = component[u], component[v]
                component = [new if x == old else x for x in component]
            odd.append(len(selected) - 5 + len(set(component)))
    assert (min(bip), max(odd)) == (4, 2)


def check_divisors():
    from itertools import product
    from math import gcd
    for q in range(2, 23):
        d = 3 * (q - 1)
        n = q * d + 1
        assert gcd(n, d + 1) == 1
        assert 2 * n * (d * d // 4) > d * (n - 1)
    for q, d in ((2, 2), (2, 3), (3, 2), (3, 6), (4, 3), (5, 4)):
        n = q * d + 1
        edges = [(i, (i + j) % n) for i in range(n) for j in range(1, d + 1)]
        rows = div_firings(n, edges)
        assert div_index(n - 1, [row[1:] for row in rows]) == 1
    div_odd_cycles()
    for h in range(3, 8):
        div_tower(h)
    for b in range(1, 9):
        for alpha in range(7):
            for t in range(1, 7 * b):
                beta = (alpha - t) % 7
                head = (t + beta - alpha) // 7
                tail = b + (beta != 0) - (alpha != 0) - head
                assert 7 * head + alpha == t + beta
                assert min(head, tail) >= (alpha == 0)
                assert head + tail <= b + (alpha == 0)
    states = 0
    for m in range(1, 6):
        phase = list(product(range(3), repeat=m))
        weights = [sum(x != 0 for x in v) for v in phase]
        for z, s in zip(phase, weights):
            worst = [-1] * (m + 1)
            for y, weight in zip(phase, weights):
                worst[weight] = max(worst[weight], sum(a != b for a, b in zip(z, y)))
            for r in range(1, m + 1):
                worst[r] = max(worst[r], worst[r - 1])
            for k in range(-2, 2 * m + 3):
                observed = max([-1] + [r for r in range(k + 1)
                                       if worst[min(r, m)] <= k - r])
                assert observed == max(-1, (k - s) // 2, k - m)
                dual = 2 * m - 2 - k
                assert observed - max(-1, (dual - s) // 2, dual - m) == k + 1 - m
                states += 1
    return f"metric divisors: {states} ternary phase ranks, 6 lattice indices, 25 tower nullities, cuts and half-classes"



def mot_cyclic(n, edges, cutoff):
    """Positive closed walk of length at most cutoff, via Boolean powers."""
    adj = [0] * n
    for i, j in edges:
        adj[i] |= 1 << j
    active = adj[:]
    for _ in range(cutoff):
        if any(bits & (1 << i) for i, bits in enumerate(active)):
            return True
        nxt = []
        for bits in active:
            image = 0
            while bits:
                low = bits & -bits
                image |= adj[low.bit_length() - 1]
                bits -= low
            nxt.append(image)
        active = nxt
    return False


def mot_partitions(n):
    def rec(word, size):
        if len(word) == n:
            yield word, size
        else:
            for i in range(size + 1):
                yield from rec(word + (i,), max(size, i + 1))
    yield from rec((), 0)


def mot_colours(n, edges, q):
    counts = [[0] * (n + 1) for _ in range(3)]
    for word, size in mot_partitions(n):
        mono = [(i, j) for i, j in edges if word[i] == word[j]]
        counts[0][size] += not mono
        counts[1][size] += not mot_cyclic(n, mono, n)
        counts[2][size] += not mot_cyclic(size, ((word[i], word[j]) for i, j in edges), q)
    return counts


def mot_colour_checks():
    from itertools import product
    from math import prod

    for q, d in ((2, 1), (2, 2), (3, 2), (4, 1), (5, 1), (6, 1)):
        n = q * d + 1
        edges = [(i, (i+s) % n) for i in range(n) for s in range(1, d+1)]
        proper, acyclic, free = mot_colours(n, edges, q)
        assert free == [0] * n + [1]
        for rule, counts in ((min, proper), (max, acyclic)):
            valid = [0]
            for bits in range(1, 1 << n):
                sites = [i for i in range(n) if bits >> i & 1]
                gaps = [b-a for a, b in zip(sites, sites[1:] + [sites[0]+n])]
                if rule(gaps) > d:
                    valid.append(bits)
            # Squarefree coefficient of (4.3), one colour at a time.
            coeff = {0: 1}
            for k in range(1, n+2):
                nxt = {}
                for used, number in coeff.items():
                    for added in valid:
                        if not used & added:
                            key = used | added
                            nxt[key] = nxt.get(key, 0) + number
                coeff = nxt
                assert coeff.get((1 << n)-1, 0) == sum(
                    a * prod(range(k-j+1, k+1)) for j, a in enumerate(counts))
        if len(edges) <= 10:
            orientations = sum(not mot_cyclic(n, (e if flag else e[::-1]
                               for e, flag in zip(edges, bits)), n)
                               for bits in product(range(2), repeat=len(edges)))
            assert orientations == (-1)**n * sum(
                a * (-1)**j * prod(range(1, j+1)) for j, a in enumerate(proper))
        if d == 1:
            for p in (2, 3):
                count = sum(all((x[j]-x[i]) % p != 1 for i, j in edges)
                            for x in product(range(p), repeat=n))
                assert count == (p-1)**n + (-1)**n * (p * (n % p == 0) - 1)

    # An independent pair and a transitive pair in a cycle. Only the
    # independent pair can merge in a free quotient.
    for q in range(2, 6):
        blocks = [(0, 1), (2, 3)] + [(i,) for i in range(4, q+3)]
        n = q + 3
        edges = [(2, 3)] + [(x, y) for a, b in zip(blocks, blocks[1:]+blocks[:1])
                            for x in a for y in b]
        assert mot_colours(n, edges, q)[2] == [0]*(n-1) + [1, 1]


def mot_orbit_histogram(q, d, p):
    from math import gcd
    n = q*d+1
    assert gcd(n, p) == 1
    b = gcd(n, d+1) - 1
    labels = {i for i in range(n) if i == 0 or (d+1)*i % n}
    factors = [(1, p**b-1)] if b else []
    while labels:
        i = next(iter(labels))
        length = 0
        while i in labels:
            labels.remove(i)
            length += 1
            i = p*i % n
        factors.append((length, p**length-1))
    hist = [1] + [0]*n
    for length, weight in factors:
        for k in range(n, length-1, -1):
            hist[k] += weight * hist[k-length]
    return hist


def mot_krylov_checks(q, d, p):
    from itertools import product
    n = q*d+1
    graph = [[(i+s) % n for s in range(1, d+1)] for i in range(n)]
    hist = [0] * (n+1)
    eig = set()
    brute = [0] * (n+1)
    vectors = list(product(range(p), repeat=n))
    for v in vectors:
        w = list(v)
        basis = {}
        orbit = []
        for _ in range(n):
            orbit.append(w)
            col = w[:]
            for i in range(n):
                if not col[i]:
                    continue
                if i not in basis:
                    inv = pow(col[i], -1, p)
                    basis[i] = [(a*inv) % p for a in col]
                    break
                col = [(a-col[i]*b) % p for a, b in zip(col, basis[i])]
            else:
                break
            w = [sum(w[j] for j in row) % p for row in graph]
        hist[len(basis)] += 1
        if q % p and any(v):
            mv = [(a + q*sum(v[j] for j in row)) % p for a, row in zip(v, graph)]
            pivot = next(i for i, a in enumerate(v) if a)
            inv = pow(v[pivot], -1, p)
            if all((a*mv[pivot]*inv-b) % p == 0 for a, b in zip(v, mv)):
                eig.add(tuple(a*inv % p for a in v))
        if len(vectors) <= 130:
            while len(orbit) < n:
                orbit.append([sum(orbit[-1][j] for j in row) % p for row in graph])
            for u in vectors:
                for h in range(1, n+1):
                    if sum(a*b for a, b in zip(u, orbit[h-1])) % p:
                        break
                    brute[h] += 1
    expected = mot_orbit_histogram(q, d, p)
    if (q, d, p) == (3, 2, 2):
        # Bad reduction. In F_8, the six nontrivial seventh roots pair
        # under x -> x+1 with the same x+x^2, forming three conjugate
        # two-dimensional eigenspaces. The rational orbit has size one.
        assert hist != expected
        expected = [1, 1, 0, 63, 63, 0, 0, 0]
    assert hist == expected, (q, d, p, hist, expected)
    if q % p:
        assert len(eig) * (p-1) == expected[1]
    if len(vectors) <= 130:
        for h in range(1, n+1):
            assert brute[h] == sum(a*p**(n-min(h, j)) for j, a in enumerate(expected))


def mot_zeta_checks():
    # Count Frobenius-stable multisets of proper C_3-colourings over F_2.
    # On F_{2^r} as a set a cyclic bit shift has the Frobenius orbit counts:
    # its k-th power fixes exactly 2^gcd(r,k) strings, as does Frobenius.
    from itertools import permutations
    from math import comb
    degree = 5
    series = [1] + [0]*degree
    for r in range(1, degree+1):
        mask = (1 << r) - 1
        unseen = set(permutations(range(1 << r), 3))
        while unseen:
            point = next(iter(unseen))
            length = 0
            while point in unseen:
                unseen.remove(point)
                point = tuple(((a << 1) & mask) | (a >> (r-1)) for a in point)
                length += 1
            if length == r:
                for m in range(r, degree+1):
                    series[m] += series[m-r]
    # [P_C3] = L^3 - 3L^2 + 2L.
    pred = [1] + [0]*degree
    for scalar, exponent in ((8, -1), (4, 3), (2, -2)):
        factor = [scalar**j * (comb(-exponent+j-1, j) if exponent < 0
                               else (-1)**j * comb(exponent, j))
                  for j in range(degree+1)]
        pred = [sum(pred[m-j]*factor[j] for j in range(m+1)) for m in range(degree+1)]
    assert pred == series


def check_motives():
    mot_colour_checks()
    cases = ((2, 1, 5), (2, 1, 7), (3, 1, 5), (3, 1, 7), (4, 1, 3),
             (6, 1, 2), (8, 1, 2), (2, 2, 3), (3, 2, 2), (4, 2, 2))
    for q, d, p in cases:
        mot_krylov_checks(q, d, p)
    mot_zeta_checks()
    return "colour partitions, orientations, shifts, substitution, 10 return histograms, zeta through degree 5"


def check_interval_marks():
    """Compare the integral presentation with the Smith and mark formulas."""
    checked = nontrivial = 0
    for q in range(2, 10):
        for d in range(1, 11):
            n, r = q*d + 1, d+1
            b = gcd(n, r)
            if n > 45 or (b == 1 and q > 4):
                continue
            edges = [(i, (i+k) % n) for i in range(n) for k in range(1, d+1)]
            rels = [row[1:] for row in div_firings(n, edges)]
            factors = [] if b == 1 else [r]*(b-2) + [r//b]
            index = div_index(n-1, rels)
            assert index == prod(factors)
            checked += 1
            if index == 1:
                continue
            nontrivial += 1
            # Adjoin t times every generator and check the resulting indices.
            for t in range(2, r+1):
                if r % t == 0:
                    multiples = [[t*int(i == j) for j in range(n-1)] for i in range(n-1)]
                    assert div_index(n-1, rels+multiples) == prod(gcd(t, a) for a in factors)
            for i in range(1, min(n, b+1)):
                mark = [int(j == i) for j in range(1, n)]
                assert (div_index(n-1, rels+[mark]) == index) == (i % b == 0)
    return f"{checked} interval Smith orders and {nontrivial} nontrivial vertex groups"



def check_endpoint_sums():
    instances = 0
    for q in range(2, 18):
        for d in range(3, 18, 2):
            n = q*d + 1
            if gcd(n, d+1) != 2:
                continue
            order = (d+1)//2
            sums = {(i % 2 + ((i+j) % n) % 2) % order
                    for i in range(n) for j in range(1, d+1)}
            available = {0}
            for k in range(2, 5):
                possible = [t for t in range(order)
                            if all((t-s) % order in available for s in sums)]
                if possible:
                    break
                available |= {(a+1) % order for a in available}
            assert possible and k == (3 if d == 3 else 4)
            instances += 1
    return f"{instances} exceptional interval endpoint tests"



def main():
    for check in (check_divisors, check_interval_marks, check_endpoint_sums, extra_checks, check_motives, check_primes, check_blindness):
        print("PASS", check())
    print("PASS Pillar 65 finite exact checks")


if __name__ == "__main__":
    main()
