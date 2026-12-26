"""Pillar 83. Standalone exact verification with integers and fractions."""

from fractions import Fraction as F
from itertools import combinations

if not __debug__:
    raise RuntimeError("Enable assertions for verification")


# The bit masks and fraction-free solve are adapted from the Pillar 74 verifier.
def tight_union(table, mask):
    result = 0
    while mask:
        low = mask & -mask
        result |= table[low.bit_length() - 1]
        mask -= low
    return result


def tight_paths(rows, cutoff):
    """Masks of positive-length paths of length at most cutoff."""
    reach = list(rows)
    for _ in range(1, cutoff):
        reach = [r | tight_union(reach, r) for r in rows]
    return reach


def tight_free(rows, q):
    return all(not (r >> i & 1) for i, r in enumerate(tight_paths(rows, q)))


def tight_solve(rows, q):
    """Fraction-free Gauss-Jordan, followed by an original-equation check."""
    n = len(rows)
    m = [[(i == j) + q * (rows[i] >> j & 1) for j in range(n)] + [1]
         for i in range(n)]
    den = 1
    for k in range(n):
        a = m[k][k]
        assert a % q == 1
        for i in range(n):
            if i != k:
                b = m[i][k]
                for j in range(k + 1, n + 1):
                    m[i][j] = (a * m[i][j] - b * m[k][j]) // den
        den = a
    assert (den - 1) % q ** (q + 1) == 0
    nums = [r[-1] for r in m]
    assert all(nums[i] + q * sum(x for j, x in enumerate(nums) if r >> j & 1) == den
               for i, r in enumerate(rows))
    return [F(x, den) for x in nums]


def tight_interval(q, d):
    n = q * d + 1
    return [sum(1 << ((i + j) % n) for j in range(1, d + 1)) for i in range(n)]



def bits(s):
    while s:
        b = s & -s
        yield b.bit_length() - 1
        s ^= b


def mask(vertices):
    return sum(1 << i for i in vertices)


def ball(G, i, k):
    seen = 0
    front = 1 << i
    for _ in range(k):
        front = tight_union(G, front) & ~seen
        if not front:
            break
        seen |= front
    return seen


def reverse(G):
    R = [0] * len(G)
    for i, row in enumerate(G):
        for j in bits(row):
            R[j] |= 1 << i
    return R


def prime(G):
    R = reverse(G)
    n = len(G)
    for i, j in combinations(range(n), 2):
        S = 1 << i
        todo = 1 << j
        while todo and S.bit_count() < n:
            b = todo & -todo
            x = b.bit_length() - 1
            S |= b
            todo = (todo | (G[i] ^ G[x]) | (R[i] ^ R[x])) & ~S
        if S.bit_count() < n:
            return False
    return True


def graph_check(G, q, irregular=True):
    n = len(G)
    R = reverse(G)
    assert tight_free(G, q) and prime(G)
    assert all((ball(D, 0, n) | 1).bit_count() == n for D in (G, R))
    if irregular:
        assert all(len(set(map(int.bit_count, D))) > 1 for D in (G, R))
        assert any(a.bit_count() != b.bit_count() for a, b in zip(G, R))


def score(G, q, x):
    return [x[i] + q * sum(x[j] for j in bits(s)) for i, s in enumerate(G)]


def selectors(q, d):
    n = q * d + 1
    G = [mask((i + j) % n for j in range(1, d)) for i in range(n)]
    def rec(i):
        if i == n:
            assert tight_free(G, q)
            yield tuple(G)
            return
        for s in range(q):
            j = (i + d + s) % n
            if not (ball(G, j, q - 1) >> i & 1):
                G[i] |= 1 << j
                yield from rec(i + 1)
                G[i] ^= 1 << j
    out = set(rec(0))
    expected = {tuple(tight_interval(q, d))}
    if d == 2:
        expected.add(tuple(mask(((i + 1) % n, (i + q + 1) % n)) for i in range(n)))
    assert out == expected
    for D in out:
        graph_check(D, q, False)
        assert tight_solve(D, q) == [F(1, n)] * n == tight_solve(reverse(D), q)
    print("selectors", q, d, q ** n, len(out))


def seed_graph(q, d):
    g = q + 1
    deg = [0] * g
    for j in range(d - 1):
        deg[j % g] += 1
    blocks, n = [], 0
    for a in deg:
        blocks.append(((1 << (1 + q * a)) - 1) << n)
        n += 1 + q * a
    G, x = [], []
    for j, a in enumerate(deg):
        start = len(G)
        G.extend((s << start) | blocks[(j + 1) % g] for s in tight_interval(q, a))
        x.extend([F(1, g * (q * a + 1))] * (q * a + 1))
    assert tight_free(G, q) and not prime(G) and len(G) == q * d + 1
    assert tight_solve(G, q) == x == tight_solve(reverse(G), q)
    # Minimum-leaf deletion test on each side, checked in the actual graph.
    for D in (G, reverse(G)):
        for root, weight in enumerate(x):
            if weight != min(x):
                continue
            block = next(B for B in blocks if B >> root & 1)
            remaining = block ^ (1 << root)
            # Forward labels in the appropriate orientation within this slot.
            V = list(bits(block))
            if D != G:
                V.reverse()
            action = {}
            for i in bits(remaining):
                succ = list(bits(remaining & D[i]))
                if not succ:
                    orbit = [i]
                    break
                action[i] = max(succ, key=lambda j: (V.index(j) - V.index(i)) % len(V))
            else:
                path = []
                y = min(action)
                while y not in path:
                    path.append(y)
                    y = action[y]
                orbit = path[path.index(y):]
            law = x.copy()
            for i in V:
                law[i] = F(int(i in orbit), g * len(orbit))
            loads = score(reverse(D), q, law)
            assert sum(law) == 1 and law[root] == 0 and loads[root] > 1
            assert all(a <= 1 for j, a in enumerate(loads) if j != root)
            assert all(a == 1 for j, a in enumerate(loads) if x[j] != min(x))
            assert sum(loads) == n
    return G


def completions(q, d):
    base = seed_graph(q, d)
    n = len(base)
    W = tight_interval(n - 1, 1)
    assert all(s & t == t for s, t in zip(base, W))
    trials = set()
    for k in range(1, 129):
        state = k + 1000 * d + 100000 * q
        def step():
            nonlocal state
            state = (6364136223846793005 * state + 1442695040888963407) % (1 << 64)
            return state
        G = W.copy()
        for i in range(n):
            for j in bits(base[i] & ~W[i]):
                if (step() >> 61) < k % 8:
                    G[i] |= 1 << j
        pairs = [(i, j) for i in range(n) for j in range(n) if i != j and not (G[i] >> j & 1)]
        for z in reversed(range(1, len(pairs))):
            j = step() % (z + 1)
            pairs[z], pairs[j] = pairs[j], pairs[z]
        for i, j in pairs:
            if not (ball(G, j, q - 1) >> i & 1):
                G[i] |= 1 << j
        trials.add(tuple(G))
    counts = [len(trials), 0, 0, 0, 0, 0]
    for G in sorted(trials):
        R = reverse(G)
        assert tight_free(G, q) and all((s & t) == t for s, t in zip(G, W))
        assert all((ball(R, i, q - 1) | s | (1 << i)).bit_count() == n for i, s in enumerate(G))
        prim = prime(G)
        irr = any(len(set(map(int.bit_count, D))) > 1 for D in (G, R))
        counts[1] += prim
        counts[2] += prim and irr
        w = tight_solve(G, q)
        if min(w) > 0 and sum(w) == 1:
            counts[3] += 1
            p = tight_solve(R, q)
            assert sum(p) == 1
            if min(p) > 0:
                counts[4] += 1
                assert p == w and max(p) <= F(1, q + 1)
                counts[5] += prim and irr
    print("completions", q, d, n, *counts)
    return tuple(counts)


def searches():
    expected = {(3, 3): (101, 47), (3, 4): (115, 44), (3, 5): (108, 59),
                (3, 6): (118, 55), (3, 7): (126, 48), (4, 3): (104, 30),
                (4, 4): (120, 18), (5, 3): (108, 18), (5, 4): (122, 11)}
    print("distinct, prime totals", sum(a for a, _ in expected.values()),
          sum(b for _, b in expected.values()))
    for q in range(3, 6):
        for d in range(2, 8 if q == 3 else 5):
            selectors(q, d)
            if d >= 3:
                n, a = expected[q, d]
                assert completions(q, d) == (n, a, a, 1, 1, 0)


def unit(n, i):
    return [F(j == i) for j in range(n)]


def cover_test(G, q, u, mu, menu):
    # Independently check both LP witnesses and the positive-part spectral proof.
    n = len(G)
    R = reverse(G)
    d = list(map(int.bit_count, G))
    r = n - 1 - q * min(d)
    z = [a - min(d) for a in d]
    assert min(u + mu) >= 0
    for i in range(n):
        assert sum(u[j] for j in bits(G[i])) >= z[i]
        assert sum(mu[j] for j in bits(R[i])) <= 1
    assert sum(u) == sum(x * y for x, y in zip(mu, z)) <= r
    H = [max(0, 1 - a) for a in u]
    assert set(menu) == {i for i in range(n) if H[i]}
    strict = set()
    for i, law in menu.items():
        assert min(law) >= 0 and sum(law) == 1 and law[i] == 0
        b = [a - 1 for a in score(R, q, law)]
        assert b[i] > 0 and all(x <= 0 for j, x in enumerate(b) if i != j)
        s = sum(x * y for x, y in zip(H, b))
        assert s <= 0
        if s < 0:
            strict.add(i)
    return strict


def check_rank_supply(G, q, support):
    # The listed equal masses use only reverse ranks. Also check the
    # individually assigned predecessor at rank two.
    R = reverse(G)
    for y in range(len(G)):
        demand = set(bits(R[y])) & support
        if not demand:
            continue
        assert len(demand) == 1
        for j in range(2, q + 1):
            layer = set(bits(ball(R, y, j) & ~ball(R, y, j - 1))) & support
            assert layer
            if j == 2:
                assert any(G[a] >> next(iter(demand)) & 1 for a in layer)


def short_fan(q):
    n = q + 2
    G = tight_interval(n - 1, 1)
    G[0] |= 1 << 2
    graph_check(G, q)
    R = reverse(G)
    roots = [i for i in range(n) if i != 1]
    U = {i: unit(n, (i - 1) % n) for i in roots}
    assert cover_test(G, q, unit(n, 1), unit(n, 0), U) == {2}
    assert max(score(R, q, [1] * n)) > n
    load = score(R, q, [0] + [1] * (n - 1))
    assert max(load) == n - 1 and min(load) < n - 1
    block = set(roots) - {2}
    adj = {}
    for i in block:
        a = score(R, q, U[i])
        adj[i] = {j for j in block if not a[j]}
        assert len(adj[i]) <= q - 1 and a[2] <= 1
    good = {i for i in block if len(adj[i]) < q - 1}
    for _ in block:
        good |= {i for i in block if adj[i] & good}
    assert good == block
    assert all(score(R, q, [1] * n)[j] < n for j in block)
    # Solve the binding equations backwards as affine functions of total mass.
    def correction(m):
        t = [F(1)] * n
        for j in reversed(range(3, n + 1)):
            t[j-1] = (m - t[j % n]) / q
        return t
    a = sum(correction(0))
    b = sum(correction(1)) - a
    m = a / (1 - b)
    t = correction(m)
    assert min(t) >= 1 and sum(t) == m
    loads = score(R, q, t)
    assert all(loads[i] == m for i in block) and loads[2] == m - 1
    assert loads[1] < m
    check_rank_supply(G, q, set(roots))


def triangle_cover(q):
    # Each stem comprises its head through its terminal branch vertex.
    L = q + 3
    n = 3 * L
    G = [1 << (i + 1) for i in range(n)]
    heads = [0, L, 2 * L]
    tails = [a + L - 1 for a in heads]
    for i, b in enumerate(tails):
        G[b] = (1 << heads[i]) | (1 << heads[(i + 1) % 3])
    graph_check(G, q)
    U = {i: unit(n, i - 1) for i in range(n) if i not in heads}
    for i in range(3):
        law = [F(0)] * n
        law[tails[i]] = law[tails[i - 1]] = F(3, 4 * q)
        fillers = [a for a in range(n) if 1 <= a % L <= L - 3]
        for a in fillers:
            law[a] = F(2 * q - 3, 2 * q * len(fillers))
        U[heads[i]] = law
    u = [F(x in heads, 2) for x in range(n)]
    mu = [F(x in tails, 2) for x in range(n)]
    assert len(cover_test(G, q, u, mu, U)) == n
    assert max(score(reverse(G), q, [1] * n)) <= n
    assert all(any(G[i] >> j & 1 for j in heads[:2]) for i in tails)
    assert all(not all(G[i] >> j & 1 for i in tails) for j in range(n))


def cyclic_equality(q):
    n = q + 1
    G = tight_interval(q, 1)
    graph_check(G, q, False)
    assert not cover_test(G, q, [0] * n, [0] * n,
                          {i: unit(n, (i - 1) % n) for i in range(n)})
    assert tight_solve(G, q) == [F(1, n)] * n == tight_solve(reverse(G), q)
    if q >= 3:
        # Two nonadjacent points form an independent flexible block.
        S = (0, 2)
        y = [F(i not in S, n) for i in range(n)]
        assert all(not (G[i] & mask(S)) for i in S)
        loads = score(reverse(G), q, y)
        assert all(1 - loads[i] == F(1, n) for i in S)
        assert all((1 - loads[i + 1]) / q == F(1, n) for i in S)
    # Split off one independent point. Its cap and the cap at its exit agree.
    p = [F(0)] + [F(1, n)] * q
    loads = score(reverse(G), q, p)
    assert 1 - loads[0] == (1 - loads[1]) / q == F(1, n)


def folded(q):
    L = q + 5
    sizes = [16, 32, 12] + [16] * (L - 4) + [120]
    n = sum(sizes)
    assert n == 16 * q + 196
    phases, groups, k = [], [], 0
    for h, size in enumerate(sizes):
        phases.append(list(range(k, k + size)))
        width = 15 if h == L - 1 else 2
        groups.append([mask(range(i, i + width)) for i in range(k, k + size, width)])
        k += size
    G = []
    for h, vertices in enumerate(phases):
        target = groups[(h + 1) % L]
        for j, i in enumerate(vertices):
            if h == 0:
                s = 1 | (1 << j)
            elif h == 1:
                s = j + 1
            elif h == 2:
                s = 1 << j if j < 8 else 3 << (2 * (j - 8))
            elif h == L - 1:
                s = 1 + 2 * j
            else:
                a = j // 2
                s = (1 << a) | (1 << ((a + j % 2) % 8))
            G.append(tight_union(target, s))
    R = reverse(G)
    assert tight_free(G, q + 1)
    # Check all structural hypotheses of the common-predecessor module proof.
    for h, vertices in enumerate(phases):
        assert len({G[i] for i in vertices}) == len(vertices)
        assert tight_union(G, mask(vertices)) == mask(phases[(h + 1) % L])
        assert all(len({R[i] for i in bits(group)}) == 1 and group.bit_count() >= 2
                   for group in groups[h])
    assert all((ball(D, 0, n) | 1).bit_count() == n for D in (G, R))
    assert all(len(set(map(int.bit_count, D))) > 1 for D in (G, R))
    assert R[0].bit_count() == 120 != G[0].bit_count()
    assert 1 + 120 * q > n
    check_rank_supply(G, q, {P[0] for P in phases})
    S = phases[0] + phases[2]
    C = [i for i in range(n) if i not in S]
    assert not tight_union(G, mask(S)) & mask(S)
    # Contract S to the last vertex and drop all arcs touching it.
    cells = [1 << i for i in C] + [mask(S)]
    Q = []
    for cell in cells:
        N = tight_union(G, cell)
        Q.append(mask(i for i, block in enumerate(cells) if block & N))
    assert not tight_free(Q, 2)
    repaired = [r & ((1 << len(C)) - 1) for r in Q[:-1]] + [0]
    assert tight_free(repaired, q)
    s = F(7) if q >= 3 else F(13, 2)
    y = [F(0)] * n
    for h in range(4, L):
        mass = min(F(1), L - s) if h == L - 1 else max(F(0), F(q - 3, q))
        for i in phases[h]:
            y[i] = mass / sizes[h]
    lam = [y[i] for i in C] + [s]
    assert sum(lam) == L and max(score(reverse(repaired), q, lam)) <= L
    assert max(score(reverse(Q), q, lam)) > L
    p = y.copy()
    for i in phases[0]:
        p[i] = F(1, 16)
    for i in phases[2]:
        p[i] = (s - 1) / 12
    base = score(R, q, y)
    assert all(0 <= p[i] <= L - base[i] for i in S)
    # Check both incidence families and every edge capacity of the proposed flow.
    for h in (1, 3):
        for j, group in enumerate(groups[h]):
            E = set(bits(R[next(bits(group))])) & set(S)
            assert all(E == set(bits(R[a])) & set(S) for a in bits(group))
            assert sum(p[i] for i in E) <= min((L - base[a]) / q for a in bits(group))
        for i in S:
            inc = [j for j, group in enumerate(groups[h]) if G[i] & group]
            if h == 1:
                assert len(set(inc) - {0}) <= 1
            else:
                assert len({j % 2 for j in inc}) == len(inc)
    assert sum(p) == L and max(score(R, q, p)) < L
    assert all(not p[i] for i in phases[1]) and all(p[i] for i in phases[2])
    flat = y.copy()
    for i in S:
        flat[i] = s / len(S)
    assert max(score(R, q, flat)) > L
    assert all(a <= sum(y) for a, w in zip(base, y) if w)
    if q == 2:
        mixed = [v / (3 * sum(y)) + F(2 * (i in S), 3 * len(S)) for i, v in enumerate(y)]
        assert max(score(R, q, mixed)) < 1
    if q >= 3:
        assert sum(y) == q - 2 and sum(y[i] for i in bits(R[0])) == 1
        assert len(set(S) & set(bits(R[phases[1][0]]))) == 16
        assert F(q - 2, q) + F(7, 4 * q) < 1
        if q >= 5:
            assert F(120, n) >= F(1, q - 2)
    print("fold", q, n, s, max(score(R, q, p)), "budget", L)



def padding(q):
    # A free control for the conditional reduction, with core score exactly one.
    m, L = q + 1, q * (q + 1) + 1
    G = tight_interval(q, 1)
    G[0] |= 1 << m
    G.extend((1 << 1) | (1 << 2) | (1 << (m + k)) for k in range(1, L))
    G.append((1 << m) - 1)
    graph_check(G, q)
    x = [1] * m + [0] * L
    scores = score(G, q, x)
    assert scores[:m] == [m] * m and min(scores[m:]) > m
    R = reverse(G)
    for D, u in ((G, x), (R, [0] * (m + L - 1) + [L])):
        low = min(map(int.bit_count, D))
        assert sum(u) <= m + L - 1 - q * low
        for row in D:
            assert sum(u[j] for j in bits(row)) >= row.bit_count() - low


def inverse_cycle(q):
    # Formal control: the cycle of length q violates the cutoff.
    G = tight_interval(q - 1, 1)
    assert not tight_free(G, q)
    M = [[F((i == j) + q * (s >> j & 1) - 1) for j in range(q)]
         for i, s in enumerate(G)]
    N = [row + unit(q, i) for i, row in enumerate(M)]
    for i in range(q):
        k = next(k for k in range(i, q) if N[k][i])
        N[i], N[k] = N[k], N[i]
        N[i] = [x / N[i][i] for x in N[i]]
        for j in range(q):
            if i != j:
                N[j] = [a - N[j][i] * b for a, b in zip(N[j], N[i])]
    T = [row[q:] for row in N]
    for i, t in enumerate(T):
        assert min(t) >= 0 and sum(t) == 1
        a = [q * x for x in t]
        assert [sum(t[k] * M[k][j] for k in range(q)) for j in range(q)] == unit(q, i)
        assert [a[j-1] for j in range(q)] == [1 + (i == j) - t[j] for j in range(q)]
    # The signed diagonal-cover optimum and its dual both have value zero.
    assert score(reverse(G), q, [F(q, q + 1)] * q) == [q] * q
    B = sum(map(sum, T))
    r = len(G) - 1 - q * min(map(int.bit_count, G))
    assert r * B + len(G) == 0
    assert all(1 - (len(G) - r) * sum(row) / (B + 1) == 0 for row in T)


def arithmetic_checks():
    # Endpoints of the symbolic degree and congruence arguments.
    q = 6
    n, low, E = 20, 3, 10
    possible = [a for a in range((n + 1) // 2, 2 * q)
                if (a - (n - 2) // q) % q == 1]
    assert possible == [E] and 2 * E == n
    arcs = n * low + E
    prod = n * low * (low + 1)
    assert (arcs, prod) == (70, 240)
    assert (q * q * prod, (n - 2) * (n - q * arcs)) == (8640, -7200)
    assert (q * q * prod - (n - 2) * (n - q * arcs)) % (q ** 3)
    for q in range(3, 33):
        # If the parity obstruction survives, the two cut counts
        # of Theorem 7.4 can both be tested with integers alone.
        if q % 4 == 2 and q >= 10:
            assert (q - 2) * (q // 2) > 2 * q + 1
            assert (2 * q - 6) * (q // 2) > 3 * q + 2
        assert F(2 * q + 1, 3) < F(3 * (q // 2 + 1), 2)
        assert 2 * (3 * q + 1) < 12 * (q // 2 + 1)
    print("arithmetic checks passed")


if __name__ == "__main__":
    arithmetic_checks()
    searches()
    for cutoff in range(2, 11):
        cyclic_equality(cutoff)
        short_fan(cutoff)
        triangle_cover(cutoff)
        folded(cutoff)
        padding(cutoff)
        inverse_cycle(cutoff)
    print("All exact checks passed.")

