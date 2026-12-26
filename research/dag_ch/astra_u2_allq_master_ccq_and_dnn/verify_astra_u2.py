"""Exact arithmetic regression checks for report.md. No inputs or third-party packages."""
from fractions import Fraction as F
from itertools import combinations
from math import lcm


class Graph:
    def __init__(self, q):
        self.q = q
        self.h = (q + 1) // 2
        self.out = []
        self.cycles = []
        self.port = {}  # p -> unique cycle tail z
        self.target = {}  # satellite -> designated cycle vertex

    def vertex(self):
        self.out.append(set())
        return len(self.out) - 1

    def add(self, u, *heads):
        self.out[u].update(heads)

    def cycle(self, extra=0):
        c = [self.vertex() for _ in range(self.q + 1 + extra)]
        for i, v in enumerate(c):
            self.add(c[i - 1], v)
        self.cycles.append(c)
        return c

    def portal(self, z, *heads):
        p = self.vertex()
        self.add(z, p)
        self.add(p, *heads)
        self.port[p] = z
        return p

    def satellite(self, k, *extra):
        s = self.vertex()
        self.add(s, k, *extra)
        self.target[s] = k
        return s

    def masks(self, strong):
        """Shortest directed distances, twin tests, and twice each exact mask."""
        q, h, out = self.q, self.h, self.out
        n = len(out)
        inc = [set() for _ in out]
        for i, row in enumerate(out):
            assert row and i not in row
            for j in row:
                inc[j].add(i)
        dist = []
        girth = n + 1
        for i in range(n):
            d = [n + 1] * n
            d[i] = 0
            queue = [i]
            for u in queue:
                for v in out[u]:
                    if v == i:
                        girth = min(girth, d[u] + 1)
                    if d[v] == n + 1:
                        queue.append(v)
                        d[v] = d[u] + 1
            if strong:
                assert len(queue) == n
            dist.append(d)
        assert girth == q + 1
        lo = q // 2
        plus, twin = [], []
        for i in range(n):
            a, b = bytearray(n), bytearray(n)
            for j in range(n):
                x, y = dist[i][j], dist[j][i]
                a[j] = (2 if out[i] & out[j] else
                        int(x <= h or y <= lo) + int(y <= h or x <= lo))
                b[j] = 2 if inc[i] & inc[j] else a[j]
            plus.append(bytes(a))
            twin.append(bytes(b))
        return plus, twin, dist


def scale_matrix(rows, extra=()):
    """Clear all denominators at once, retaining integer arithmetic thereafter."""
    den = 1
    for row in rows:
        den = lcm(den, *(x.denominator for x in row))
    den = lcm(den, *(x.denominator for x in extra))
    return den, [[x.numerator * (den // x.denominator) for x in row] for row in rows]


def primal(g, omega):
    """Build the rational Q and the signed Gram factors. Test every matrix entry."""
    q, n = g.q, len(g.out)
    h = g.h
    at = {v: (c, i) for c in g.cycles for i, v in enumerate(c)}
    assert len(at) + len(g.port) + len(g.target) == n
    # Project each portal onto the successor of its unique core tail.
    rep = list(range(n))
    for c in g.cycles:
        assert len(c) >= q+1
        for i, z in enumerate(c):
            assert g.out[z] == {c[(i + 1) % len(c)]} | {p for p in g.port if g.port[p] == z}
            for p in g.port:
                if g.port[p] == z:
                    rep[p] = c[(i+1) % len(c)]
                    assert c[(i+2) % len(c)] in g.out[p]
    gram = [[0] * n for _ in range(n)]  # q^2 P
    for k, (c, i) in at.items():
        f = {v: 1 for v in range(n) if rep[v] == c[i-1]}
        f.update({v: -1 for v in range(n) if rep[v] == c[i-2]})
        for v, a in g.target.items():
            if k == a:
                assert k in g.out[v]
                f[v] = q
        for u, a in f.items():
            for v, b in f.items():
                gram[u][v] += a * b

    # Core rows. Solve the diagonal and arc equations exactly.
    tail = [F(0)] * (h+1)
    for j in range(h-1, 0, -1):
        tail[j] = ((1 if j == h-1 and q % 2 else 2) - tail[j+1]) / q
    D, A = 1 - F(2, q*q), 2 + F(2, q*q) - tail[1]
    left = (q*D-A)/(q*q-1)
    center = (q*A-D)/(q*q-1)
    path = [left, center] + tail[1:h]
    assert min(path) > 0 and sum(path) == 1

    weights = [2 - F(2, q)] + [F(2)] * (q // 2) + [F(1)] * (q % 2)
    for j in range(h, -1, -1):
        weights[j] = (weights[j] - (weights[j + 1] if j < h else 0)) / q
    mass = sum(weights)
    assert mass > 1
    weights = [w / mass for w in weights]
    Q = [[0] * n for _ in range(n)]
    for u in range(n):
        if u in g.target:
            c, i = at[g.target[u]]
            for j, w in enumerate(weights):
                Q[u][c[(i-2+j) % len(c)]] = w
        else:
            c, i = at[rep[u]]
            for j, w in enumerate(path):
                Q[u][c[(i-1+j) % len(c)]] = w
    d, qi = scale_matrix(Q, [F(1, q*q)])
    W = [row[:] for row in qi]
    for i, row in enumerate(qi):
        assert sum(row) == d and min(row) >= 0
        for j, a in enumerate(row):
            if a:
                for v in g.out[j]:
                    W[i][v] += q*a
    for i in range(n):
        for j in range(i, n):
            lhs = W[i][j] + W[j][i] + (2*d // (q*q))*gram[i][j]
            assert lhs <= d*omega[i][j], (q, i, j, F(lhs, d), omega[i][j])
    return gram


def obstruction(q, strong, extra=0):
    g = Graph(q)
    c = g.cycle()
    s, t = g.satellite(2), g.satellite(2, 3)
    g.add(s, t)
    branch = []
    if strong:
        p1 = prev = g.portal(0, 1, 2)
        for j in range(2, 2*q + 1):
            k = j if j <= g.h else 2
            p = g.satellite(k, k+1)
            g.add(prev, p)
            if j <= g.h and j % 2 == 0:
                a = g.satellite(j, j+1)
                branch.append(a)
                g.add(prev, a)
            prev = p
        g.add(prev, s)
    for _ in range(extra):
        a = g.satellite(2, 3)
        if strong:
            g.add(p1, a)
    return g, c, s, t, branch


def substitution(g, masks, steps, strong):
    """Check both identities of (17) with M, and both lifted masks."""
    big = Graph(g.q)
    blocks, owner = [], []
    for i in range(len(g.out)):
        d = steps.get(i, 0)
        size = g.q*d + 1
        group = [big.vertex() for _ in range(size)]
        for t, v in enumerate(group):
            big.add(v, *(group[(t+a) % size] for a in range(1, d+1)))
        blocks.append(group)
        owner.extend([i]*size)
    for i, nbr in enumerate(g.out):
        heads = [v for j in nbr for v in blocks[j]]
        for u in blocks[i]:
            big.add(u, *heads)
    bp, bt, _ = big.masks(strong)
    for mask, expanded in zip(masks, (bp, bt)):
        for i, group in enumerate(blocks):
            row = bytes(mask[i][j] for j in owner)
            assert all(expanded[u] == row for u in group)
    incoming = [set() for _ in big.out]
    for u, nbr in enumerate(big.out):
        for v in nbr:
            incoming[v].add(u)
    for u, i in enumerate(owner):
        for j, block in enumerate(blocks):
            for adj, arc in [(big.out, j in g.out[i]), (incoming, i in g.out[j])]:
                count = len(adj[u].intersection(block))
                assert int(i == j) + g.q*count == len(block)*(int(i == j) + g.q*arc)
    return len(owner)


def subsets(seq):
    for k in range(1, len(seq) + 1):
        yield from combinations(seq, k)


def dual(g, c, s, t, masks, continuous):
    q, h, n = g.q, g.h, len(g.out)
    r, e = divmod(q, 2)
    L = [0] + list(range(h+3, q+1))
    m, z = len(L), h+2
    assert m == r-1
    u = F(13, 2) if continuous else F(10, 3)
    v = [F(1), F(0)]
    while len(v) <= q:
        v.append((1-v[-1])/q)
    x = [F(1, q)] + [(1-u*v[j])/q for j in range(1, q+1)]
    B = (1+u*(1+F(q-1, m)))/q
    a = B*B - F(1, q*q) if continuous else 2*u/(q*q)
    X, y = [[0] * n for _ in range(n)], [0] * n
    X[s][s], X[t][t] = a, F(1, q*q)
    y[s], y[t] = u, (q+1-u)/q
    for i in c:
        y[i] = q+1
        for j in c:
            X[i][j] = 1
        X[s][i] = X[i][s] = u*v[i]
        X[t][i] = X[i][t] = x[i]
    d, Z = scale_matrix(X, y)
    for i, row in enumerate(Z):
        assert min(row) >= 0 and d*y[i] >= 0
        threshold = int(d*y[i])
        assert threshold == d*y[i]
        for j, heads in enumerate(g.out):
            assert row[j] == Z[j][i]
            assert row[j] + q*sum(row[k] for k in heads) >= threshold, (q, i, j)
    delta = 1 - 2*sum(v[2:r+2]) - e*v[r+2]
    gap = (u*(1-F(1, q))*delta + u*((2-e)*v[r+2] + e*v[r+3])/q
           - a - F(1, q*q) - F(3, q))
    assert delta == (q-1+(2-e*(1+F(1, q)))*F(-1, q)**r)/(q+1)**2
    assert delta >= F(q-3, q*q)
    assert a-2*u/q < 0
    assert q*a + F(1, q) < 2*u
    if not continuous:
        assert gap >= F(q-43, 3*q*q) + u/q**3
    else:
        assert 2*u+(q*B)**2 < (u-3)*q
    assert gap >= (u-3)/q - 2*u/(q*q) + u/(q**3) - a - F(1, q*q) > 0
    for om in masks:
        assert all(om[j] == om[0] for j in L)
        assert all(om[i][j] == 2 for i in c for j in c)
        for i, last in [(s, r+1), (t, r+2)]:
            assert [om[i][j] for j in c] == [0]+[2]*last+[1]*e+[0]*(q-last-e)
        assert om[s][t] == 2
        # Project onto the support of X. Every nonzero missing rectangle
        # projects to one of the following pairs (also test nonmaximal pairs).
        assert all(om[i][j] or not Z[i][j] or
                   ({i, j} & {s, t} and {i, j} & set(L + [z]))
                   for i in range(n) for j in range(n))
        count = 0
        for A in subsets([s, t]):
            for D in [L, [z], L+[z]]:
                if any(om[i][j] for i in A for j in D):
                    continue
                count += 1
                aa = sum(Z[i][j] for i in A for j in A)
                bb = sum(Z[i][j] for i in D for j in D)
                ab = sum(Z[i][j] for i in A for j in D)
                assert 2*ab <= aa+bb and 2*q*ab <= min(q*q*aa+bb, aa+q*q*bb)
                if continuous:
                    assert ab*ab <= aa*bb
        assert count == 5
        cost = F(sum(om[i][j]*Z[i][j] for i in range(n) for j in range(n)), 2*d)
        assert sum(y) - cost == gap > 0
        if q == 46:
            assert cost / sum(y) == F(
                615238911719405653480847964662830200540745145,
                615239098196530931284367418915852508999974912,
            ) < 1 - F(1, 5_000_000)
    return gap, cost / sum(y)


def overlap(q, incidence, multiplicity):
    """Strong incidence family, private cycles and one external cycle per symbol."""
    g = Graph(q)
    labels = sorted(set().union(*incidence))
    private = [g.cycle() for _ in incidence]
    external = {j: g.cycle() for j in labels}
    root = [g.satellite(c[0]) for c in private]
    groups = {}
    for j, d in external.items():
        group = [g.satellite(d[0]) for _ in range(multiplicity)]
        groups[j] = group
        for u, v in combinations(group, 2):
            g.add(u, v)
    portals, sets = [], []
    for c, edges in zip(private, incidence):
        heads = {c[g.h]} | {v for j in edges for v in groups[j]}
        p = g.portal(c[g.h-2], *sorted(heads))
        portals.append(p)
        sets.append(heads)
    # Separate paths from the deficit roots put the external entrances
    # in their h-balls while preserving all private signed tests.
    arms = [set() for _ in root]
    entrances = {d[0] for d in external.values()}
    for i, c in enumerate(private):
        for d in external.values():
            last = root[i]
            for _ in range(g.h - 1):
                v = g.satellite(c[0])
                g.add(last, v)
                arms[i].add(v)
                last = v
            g.add(last, d[0])
    tails = [set() for _ in root]
    for j, d in external.items():
        dp = g.portal(d[0], d[1], d[2])
        for i, c in enumerate(private):
            last = dp
            for _ in range(q):
                v = g.satellite(d[2])
                g.add(last, v)
                last = v
            for _ in range(g.h):
                v = g.satellite(c[0])
                g.add(last, v)
                tails[i].add(v)
                last = v
            g.add(last, root[i])
    plus, twin, dist = g.masks(True)
    gram = primal(g, plus)
    n = len(g.out)
    # Integer units 1/(2q) for the genuine rank-one dual vector w.
    w = [2*q] * n
    for i, c in enumerate(private):
        for v in c[:-2]:
            w[v] = 2
        w[c[-1]] = w[portals[i]] = 0
        w[root[i]] = 1
        for v in tails[i] | arms[i] | entrances:
            w[v] = 0
    assert min(a + q*sum(w[v] for v in g.out[j]) for j, a in enumerate(w)) == 2*q
    for i, c in enumerate(private):
        p, s = portals[i], root[i]
        expected = set(c[:g.h]) | {s, c[-1], p} | tails[i] | arms[i] | entrances
        assert all(dist[s][v] == g.h for v in entrances)
        assert all(twin[a][b] == 0 for a, b in combinations(entrances, 2))
        for om in (plus, twin):
            S = {j for j in range(n) if om[s][j]}
            assert S == expected
            assert g.out[p] - S == sets[i] and not g.out[p] & S
            assert sum(w[j] for j in S) == 1 + 2*g.h < 2*q
            assert sum(om[s][j]*w[j] for j in S) == 2 + 2*q < 4*q
        assert all(twin[a][b] == 2 for a, b in combinations(sets[i], 2))
        far = [external[j][0] for j in incidence[i]]
        assert all(dist[p][v] == 2 for v in far)
        assert all(twin[a][b] == 0 for a, b in combinations(far, 2))
        # Localized star test, in integer units 1/q^2.
        v = [q*q] * n
        for j in c[:-2]:
            v[j] = q
        v[c[1]] = q-1
        v[c[-1]] = v[s] = v[p] = 0
        for j in tails[i] | arms[i] | entrances:
            v[j] = 0
        assert min(a + q*sum(v[z] for z in g.out[j]) for j, a in enumerate(v)) >= q*q
        assert sum(twin[s][j]*v[j] for j in range(n)) < q*q
        assert gram[s][s] > 0
    for i, j in combinations(range(len(root)), 2):
        assert twin[root[i]][root[j]] == 0
        assert sets[i] & sets[j] == {v for a in incidence[i] & incidence[j] for v in groups[a]}
    return n


def main():
    if not __debug__:
        raise RuntimeError("Run without -O so that all assertions are active.")
    cases = 0
    for q in (3, 4, 5, 6, 7, 8, 12, 29, 45, 46, 47, 48, 49, 126, 127):
        for strong in (False, True):
            g, c, s, t, branch = obstruction(q, strong)
            plus, twin, dist = g.masks(strong)
            primal(g, plus)  # stronger primal mask
            assert all(dist[0][v] <= g.h for v in branch)
            assert all(twin[a][b] == 0 for a, b in combinations(branch, 2))
            cases += 1
            if q >= 46:
                gap, ratio = dual(g, c, s, t, (plus, twin), False)
                assert ratio < 1
                if strong:
                    print(f"q={q}, n={len(g.out)}, 3 scales, gap >= {gap*10**9//1}/10^9")
            if q >= 126:
                gap, ratio = dual(g, c, s, t, (plus, twin), True)
                assert ratio < 1
                if strong:
                    print(f"q={q}, n={len(g.out)}, all scales, gap >= {gap*10**9//1}/10^9")
    print(f"Checked {cases} complete DNN certificates on cycle extensions.")
    for q, strong in [(3, True), (46, False), (47, True), (126, True)]:
        g, c, s, t, _ = obstruction(q, strong, extra=4)
        masks = g.masks(strong)[:2]
        primal(g, masks[0])
        if q >= 46:
            dual(g, c, s, t, masks, q >= 126)
        steps = dict.fromkeys(range(len(g.out)), 1) if q == 3 else {0: 2, s: 1}
        n = substitution(g, masks, steps, strong)
        print(f"q={q}, n={n}, padded graph and exact substitution identities passed")
    for q in range(3, 21):
        g = Graph(q)
        for extra in (0, 1, q+2):
            c = g.cycle(extra)
            for i, k in enumerate(c):
                g.portal(c[i-1], k, c[(i+1) % len(c)])
                g.satellite(k)
                if i % 2:
                    g.satellite(k)
        plus, _, _ = g.masks(False)
        primal(g, plus)
    print("Long cycles, simultaneous attachments and portals passed.")
    for q in (3, 4, 5, 6, 7, 8, 11, 16):
        n = overlap(q, [{0, 1, 2}, {1, 2}, {0, 2}, {2}], 3)
        print(f"q={q}, n={n}, strong overlapping escapes and rank tests passed")
    print("PASS: exact integer and Fraction checks")


if __name__ == "__main__":
    main()
