#!/usr/bin/env python3
"""Pillar 37. Finite exact audits of the results in report.md."""
import resource
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, permutations, product
from math import comb, factorial, lcm
from pathlib import Path

if not __debug__:
    raise RuntimeError("Enable assertions for this verifier")


def ldl(rows):
    """Fraction-free LDL by scaled Schur complements, using the upper triangle."""
    n = len(rows)
    assert all(len(r) == n for r in rows)
    assert all(rows[i][j] == rows[j][i] for i in range(n) for j in range(i))
    scale = lcm(*(x.denominator for r in rows for x in r))
    a = [[int(x * scale) for x in r] for r in rows]
    last, rank = 1, 0
    for k, row in enumerate(a):
        pivot = row[k]
        if pivot == 0:
            assert not any(row[k:])
            continue
        assert pivot > 0
        rank += 1
        for i in range(k+1, n):
            r, b = a[i], row[i]
            for j in range(i, n):
                r[j], rem = divmod(r[j]*pivot - b*row[j], last)
                assert rem == 0
        last = pivot
    return rank


@lru_cache(maxsize=30000)
def order_moment(edges):
    vertices = {x for e in edges for x in e}
    if not vertices:
        return F(1)
    first = vertices - {v for _, v in edges}
    return sum((order_moment(tuple(e for e in edges if e[0] != x))
                for x in first), F(0)) / len(vertices)


def order_matrix(n, t, d=None):
    # Reverse comparisons are one minus forward comparisons.
    edges = list(combinations(range(n), 2))
    basis = [frozenset(c) for s in range(t+1) for c in combinations(edges, s)]
    matrix = [[0]*len(basis) for _ in basis]
    for i, a in enumerate(basis):
        for j in range(i+1):
            union = a | basis[j]
            z = order_moment(tuple(sorted(union)))
            if d is not None:
                z = sum(order_moment(tuple(sorted(union | {(0, u)})))
                        for u in range(1, n)) - d*z
            matrix[i][j] = matrix[j][i] = z
    return matrix


def check_sos():
    for n in (5, 7, 9):
        basis = [frozenset()] + [frozenset([e]) for e in permutations(range(n), 2)]

        def fair(s):
            return F(int(not any((b, a) in s for a, b in s)), 2**len(s))

        mat = [[fair(x | y) for x in basis] for y in basis]
        assert ldl(mat) == 1 + comb(n, 2)
        assert sum(mat[0][1:]) == n*((n-1)//2)
        for e in permutations(range(n), 2):
            for root in range(n):
                row = [frozenset([(root, j)]) for j in range(n) if root != j]
                assert sum(fair(c | {e}) for c in row) >= F(n-2, 2)*fair({e})
            for length in range(2, n+1):
                cycle = [(i, (i+1) % length) for i in range(length)]
                assert sum(fair({e, f}) for f in cycle) <= (length-1)*fair({e})
    n = 7
    gram, loc = order_matrix(n, 2), order_matrix(n, 1, 1)
    r, s = ldl(gram), ldl(loc)
    assert (r, s) == (197, 21) and (len(gram), len(loc)) == (232, 22)
    assert ldl(order_matrix(10, 1, 1)) == 46
    for k in range(2, 5):
        for e in combinations(list(permutations(range(k), 2)), k):
            count = sum(all(p[a] < p[b] for a, b in e) for p in permutations(range(k)))
            assert order_moment(tuple(sorted(e))) == F(count, factorial(k))
    assert sum((d-1)*(d-5)**2 for d in range(n)) == 0
    for t in range(10):
        m = t+1
        c = [(-1)**(m-i)*comb(m, i)*comb(m+i, i) for i in range(m+1)]
        assert all(sum(F(a, i+j+1) for i, a in enumerate(c)) == 0 for j in range(m))
        beta = F(1, 2*m*m)
        assert ldl([[F(1, i+j+2)-beta/(i+j+1) for i in range(m)]
                    for j in range(m)]) == (m if t else 0)
    order_moment.cache_clear()
    print("SoS: full degree-four order-law ranks", (r, s), "and quadrature checks")


def poly_sum(*terms):
    ans = Counter()
    for p in terms:
        ans.update(p)
    return {m: c for m, c in ans.items() if c}


def poly_mul(*terms):
    ans = {(): F(1)}
    for p in terms:
        new = Counter()
        for x, a in ans.items():
            for y, b in p.items():
                new[tuple(sorted(x + y))] += a*b
        ans = {m: c for m, c in new.items() if c}
    return ans


def const(c):
    return {(): F(c)} if c else {}


def var(x):
    return {(x,): F(1)}


def minus(p):
    return {m: -c for m, c in p.items()}


def check_compilation():
    # Ordinary polynomial ring. Boolean errors are retained on the RHS.
    add, mul, one = poly_sum, poly_mul, const(1)
    x, y = var("x"), var("y")

    def boolean(z):
        return add(mul(z, z), minus(z))

    gap = add(one, minus(x), minus(y))
    assert mul(gap, gap) == add(gap, boolean(x), boolean(y), mul(const(2), x, y))
    for q in range(2, 13):
        route = [var(f"e{i}") for i in range(q-1)]
        L = mul(*route)
        delta = add(*(mul(*route[:i], *route[:i], boolean(z), *route[i+1:])
                      for i, z in enumerate(route)))
        assert delta == add(mul(L, L), minus(L))
        col = [var(f"x{i}") for i in range(q)]
        for anchored in (False, True):
            b = add(const(1-int(anchored)), minus(add(*col)))
            err = add(*(boolean(z) for z in col),
                      *(mul(const(2), u, v) for u, v in combinations(col, 2)),
                      mul(const(2*int(anchored)), add(*col)))
            w = var("w")
            assert mul(w, L, b) == add(mul(w, L, b, L, b),
                                         minus(mul(w, delta, b, b)), minus(mul(w, L, err)))
        # Identity (11) before imposing either the simplex or the packing.
        weights = [var(f"w{i}") for i in range(q+1)]
        eps = var("eps")
        rows = [[var(f"arc{i}_{j}") if i != j else {} for j in range(q+1)]
                for i in range(q)]
        failures = [add(weights[i], minus(one), minus(eps),
                        *(mul(const(q), a, w) for a, w in zip(row, weights)))
                    for i, row in enumerate(rows)]
        slack = [add(const(int(j != 0)), *(minus(row[j]) for row in rows))
                 for j in range(q+1)]
        assert add(*failures, *(add(weights[0], minus(w)) for w in weights[:q]),
                   *(mul(const(q), b, w) for b, w in zip(slack, weights)),
                   mul(const(-q), add(*weights, minus(one)))) == mul(const(-q), eps)
        n = q+1
        total = add(*weights)
        r = F(q, 2) - F(q-2, 2*n)
        arcs = {(i, j): var(f"a{i}_{j}") for i, j in permutations(range(n), 2)}
        lhs = add(mul(const(r), total, total), *(minus(mul(w, w)) for w in weights),
                  *(mul(const(-q), weights[i], weights[j], a) for (i, j), a in arcs.items()))
        diff = [add(w, mul(const(F(-1, n)), total)) for w in weights]
        rhs = add(*(mul(const(F(q-2, 2)), a, a) for a in diff),
                  *(mul(const(q), weights[i], weights[j],
                        add(one, minus(arcs[i, j]), minus(arcs[j, i])))
                    for i, j in combinations(range(n), 2)))
        assert lhs == rhs
        # Check the fixed mask certificate with a nonconstant law.
        G = nested(q, 2)
        p = [F(1, (q+1)**j) for j in range(1, 3) for _ in range(q)]
        p += [F(1, (q+1)**2), F(0)]
        loads = score(G, q, p, True)
        for j, load in enumerate(loads):
            entries = [(var(f"a{i}"), const(q*p[i])) for i in range(len(G)) if j in G[i]]
            lhs = add(const(1-p[j]), *(minus(mul(a, c)) for a, c in entries))
            rhs = add(const(1-load), *(mul(c, add(mul(add(one, minus(a)), add(one, minus(a))),
                                                   minus(boolean(a)))) for a, c in entries))
            assert lhs == rhs and load <= 1
    for q in range(2, 8):
        n = 2*(q+1)
        G = [{(u+2) % n, ((u+2) % n) ^ 1} for u in range(n)]
        counts = [Counter() for _ in range(q)]
        for start in range(n):
            for choices in product(range(2), repeat=q-1):
                seq = [start]
                for bit in choices:
                    seq.append(sorted(G[seq[-1]])[bit])
                flat = [v for u in seq for v in G[u]]
                assert len(set(flat)) == 2*q and start not in flat
                for count, u in zip(counts, seq):
                    count[u] += 1
        assert all(sorted(c.values()) == [2**(q-1)]*n for c in counts)
    # A circular endpoint word either packs or gives a short closed walk.
    for n in range(2, 8):
        for q in range(2, 7):
            for steps in product(range(n), repeat=q):
                seen = {0}
                x = 0
                for step in steps:
                    window = {(x+j) % n for j in range(1, step+1)}
                    if x + step >= n:
                        assert 0 in window and len(seen) == x+1
                        break
                    assert not window & seen
                    seen.update(window)
                    x += step
                else:
                    assert sum(steps) < n and len(seen) == 1+sum(steps)
    for n in range(2, 6):
        # Expand the row-equation Nullstellensatz identity in the ordinary ring.
        x = {(i, j): var(f"{i}>{j}") for i, j in permutations(range(n), 2)}
        walk = [one] * n
        rows = [add(*(x[i, j] for j in range(n) if i != j)) for i in range(n)]
        d = n - 1
        certificate = const(n*d**n)
        for length in range(n):
            certificate = add(certificate, *(mul(const(d**(n-length-1)), walk[i],
                                                   add(rows[i], const(-d))) for i in range(n)))
            walk = [add(*(mul(walk[i], x[i, j]) for i in range(n) if i != j))
                    for j in range(n)]
        assert add(*walk) == certificate
        cycles = []
        for size in range(2, n+1):
            for perm in permutations(range(n), size):
                if perm[0] == min(perm):
                    cycles.append({f"{perm[i-1]}>{perm[i]}" for i in range(size)})
        assert all(any(c <= set(term) for c in cycles) for term in certificate)
        assert qfree([{(i+1) % n} for i in range(n)], n-1)
    print("Compilation: SoS identities, circular words and Nullstellensatz identities")


def check_separations():
    for q in range(2, 11):
        m = q+1
        G = nested(q, 2)
        H = [{i for i, row in enumerate(G) if j in row} for j in range(len(G))]
        assert prime(H) and qfree(H, q) and strong(H)
        law = [F(1, m)]*q + [F(1, m*m)]*m + [F(0)]
        assert score(H, q, law)[-1] < 1 and max(score(H, q, law)) == 1
        # A raw packing of mass 1+a on the transpose.
        a = F(1, 2*q*q*m)
        z = [F(0)] * len(G)
        z[-1] = F(1, m) + q*a
        z[q+1] = F(1, m)
        z[1:q] = [F(1, m)-a] * (q-1)
        assert sum(z) == 1+a and max(score(H, q, z, True)) <= 1
        # Forward windows on a tight interval have integral rooted packings.
        d = 3
        N = q*d+1
        I = [{(i+j) % N for j in range(1, d+1)} for i in range(N)]
        assert qfree(I, q) and prime(I)
        for i in range(N):
            assert Counter(v for j in range(q) for v in I[(i+j*d) % N]) == Counter(set(range(N))-{i})
        L = q+3
        # Prefix, rim, common exit, and a private q-step return.
        stop, exit_node = q-2, q-1+L
        rim = list(range(stop+1, exit_node))
        graph = [set() for _ in range(exit_node+q)]
        for i in range(stop):
            graph[i].add(i+1)
        graph[stop].update(rim)
        for i, j in zip(rim, rim[1:]+rim[:1]):
            graph[i].update((j, exit_node))
        for i in range(exit_node, len(graph)):
            graph[i].add((i+1) % len(graph))
        assert strong(graph) and qfree(graph, q)
        centers = {0}
        for _ in range(q-1):
            centers |= {v for i in centers for v in graph[i]}
        assert centers == set(range(exit_node))
        packing = [F(1)]*stop + [1-F(1, L)] + [F(1, L)]*L + [F(0)]*q
        prices = [F(0)] + [F(1)]*stop + [F(1, L)]*L + [1-F(1, L)] + [F(0)]*(q-1)
        assert sum(packing) == sum(prices) == q-F(1, L)
        assert all(sum(prices[u] for u in graph[i]) == 1 for i in centers)
        assert all(sum(packing[i] for i in centers if u in graph[i]) <= 1
                   for u in range(len(graph)))
        for b in range(1, 3*L+1):
            cost = (q-2)*b + min(b-j+max(b, L*j) for j in range(b+1))
            assert cost == q*b - b//L
        # A rank-(q+1) optimal base with each cell filled by another cycle.
        lifted = [{((i//m + 1) % m)*m + a for a in range(m)} |
                  {(i//m)*m + (i+1) % m} for i in range(m*m)]
        assert qfree(lifted, q)
        assert min(F(len(row), m*m) for row in lifted) == F(1, m)+F(1, m*m)
        assert F(1, m) < F(d, N) < F(1, q)
        for k in range(2, q):
            n = 2*k+1
            assert F(2, n) > F(1, q)
            J = [{(i+j) % n for j in range(1, 3)} for i in range(n)]
            assert qfree(J, k) and not qfree(J, q)
            assert all(len(u) == 2 for u in J)
    # Flag Gram matrices by grouping over shared roots.
    for k in range(2, 6):
        N = 2*k+1

        def word(xs):
            return tuple(int(0 < (b-a) % N <= 2) - int(0 < (a-b) % N <= 2)
                         for a, b in combinations(xs, 2))

        for h in range(k-1):
            t = (k-h)//2
            groups = {}
            for roots in product(range(N), repeat=h):
                freq = Counter(word(roots + extra) for extra in product(range(N), repeat=t))
                groups.setdefault(word(roots), []).append(freq)
            for counts in groups.values():
                keys = sorted(set().union(*counts))
                gram = [[sum(v[i]*v[j] for v in counts) for i in keys] for j in keys]
                assert ldl(gram) > 0
    print("Separations: reversal, rooted covers, intervals and flag Gram matrices")



def nested(q, h, twins=False, extra=True):
    """Slot 0 continues the chain. The q singleton slots come first."""
    b = h * q
    core = b + 1 + int(twins)
    G = [set() for _ in range(core + int(extra))]
    for left in range(0, b, q):
        right = left + q
        for i in range(left, right - 1):
            G[i].add(i + 1)
        G[right - 1].update(range(right, core))
        for v in range(right, core):
            G[v].add(left)
    if extra:
        G[b].add(core)
        G[core].update((0, 1))
    return G


def strong(G):
    if not G:
        return False
    rev = [set() for _ in G]
    for i, row in enumerate(G):
        for j in row:
            rev[j].add(i)
    for graph in (G, rev):
        seen, stack = {0}, [0]
        while stack:
            for j in graph[stack.pop()]:
                if j not in seen:
                    seen.add(j)
                    stack.append(j)
        if len(seen) < len(G):
            return False
    return True


def qfree(G, q):
    for i in range(len(G)):
        frontier = {i}
        for _ in range(q):
            frontier = {v for u in frontier for v in G[u]}
            if i in frontier:
                return False
            if not frontier:
                break
    return True


def prime(G):
    """Close each pair under all outside vertices distinguishing it."""
    n = len(G)
    full = (1 << n) - 1
    rows = [sum(1 << v for v in row) for row in G]
    cols = [sum(1 << i for i, row in enumerate(G) if v in row)
            for v in range(n)]
    for root in range(n):
        diff = [(rows[root] ^ rows[i]) | (cols[root] ^ cols[i])
                for i in range(n)]
        for j in range(root + 1, n):
            queue = 1 << j
            reached = queue | (1 << root)
            while queue and reached != full:
                bit = queue & -queue
                queue ^= bit
                new = diff[bit.bit_length() - 1] & ~reached
                reached |= new
                queue |= new
            if reached != full:
                return False
    return True


def solve(B, rhs):
    """Rational forward elimination and back substitution."""
    n = len(B)
    assert len(rhs) == n and all(len(row) == n for row in B)
    T = [list(map(F, row)) + [F(y)] for row, y in zip(B, rhs)]
    for k in range(n):
        pivot = next((j for j in range(k, n) if T[j][k]), None)
        if pivot is None:
            raise ValueError("singular matrix")
        T[k], T[pivot] = T[pivot], T[k]
        for i in range(k + 1, n):
            if T[i][k]:
                a = T[i][k] / T[k][k]
                for j in range(k, n + 1):
                    T[i][j] -= a * T[k][j]
    x = [F(0)] * n
    for i in reversed(range(n)):
        x[i] = (T[i][n] - sum(T[i][j] * x[j] for j in range(i + 1, n))) / T[i][i]
    return x


def score(G, q, p, transpose=False):
    assert len(G) == len(p)
    values = list(p)
    for i, row in enumerate(G):
        for j in row:
            a, b = (j, i) if transpose else (i, j)
            values[a] += q * p[b]
    return values


def _check_chain_identities(G, q, h):
    """Check both recurrences coefficientwise, homogenizing 1 as sum p."""
    b, z, m = q * h, len(G) - 1, q + 1
    a = [F(0)]
    for _ in range(q):
        a.append((1 - a[-1]) / q)
    assert all(0 < c < 1 for c in a[1:])
    assert m * sum(a) == q + a[q] and q * (a[1] + a[2]) > 1
    for k in range(len(G)):
        p = [int(i == k) for i in range(len(G))]
        col = score(G, q, p, True)
        t, r = 1 - p[z], 1
        for left in range(0, b, q):
            f = [sum(p[left + q:z])] + p[left:left + q]
            assert sum(f) == t
            z0 = p[z] if left == 0 else 0
            sl = [1 - col[left + i] for i in range(q)]
            assert sl == [r - f[i] - q * f[i - 1] - q * z0 * (i <= 2)
                          for i in range(1, m)]
            rr = r - q * f[q]
            assert f[0] - rr == m * (t - r) + 2 * q * z0 + sum(sl)
            assert (1 - a[q]) * (f[q] - F(r, m)) == (
                t - r + q * (a[1] + a[2]) * z0
                + sum(c * s for c, s in zip(a[1:], sl)))
            t, r = f[0], rr
        assert all(1 - col[i] == r - p[i] for i in range(b, z))
        assert col[z] == p[z] + q * p[b]
    # One zero forces all remaining slots to saturate. Two occupied
    # consecutive slots would then violate the successor constraint.
    for missing in range(m):
        assert any(i != missing and (i + 1) % m != missing for i in range(m))


def check_prime():
    cases = 0
    for q, h in ([(q, 2) for q in range(2, 11)]
                 + [(2, 12), (5, 7), (8, 4), (13, 3)]):
        b, m = h * q, q + 1
        C = nested(q, h, extra=False)
        B = [[int(i == j) + q * int(j in row) for j in range(b + 1)]
             for i, row in enumerate(C)]
        BT = list(zip(*B))
        mu = [F(1, m ** (1 + i // q)) for i in range(b)] + [F(1, m ** h)]
        assert sum(mu) == 1 and min(mu) > 0
        assert solve(B, [1] * (b + 1)) == solve(BT, [1] * (b + 1)) == mu
        assert mu[b].denominator == m ** h
        for twins in (False, True):
            G = nested(q, h, twins=twins)
            assert strong(G) and prime(G) and qfree(G, q)
            _check_chain_identities(G, q, h)
            for bottom in range(b, len(G) - 1):
                p = mu[:b] + [mu[b] * int(i == bottom) for i in range(b, len(G))]
                assert sum(p) == 1 and sum(x > 0 for x in p) == b + 1
                assert max(score(G, q, p, True)) == 1
                assert all((x * m ** h).denominator == 1 for x in p)
                assert all(p[i].denominator >= q * m ** (i // q) for i in range(b))
            if not twins:
                col, row = score(G, q, p, True), score(G, q, p)
                assert col[:-1] == row[:-1] == [1] * (b + 1)
                assert col[-1] == q * mu[b] < 1 < row[-1] == F(2 * q, m)
            else:
                # Split the old mark equally. Perturb the old dual in a
                # zero-mass direction reducing every tight column.
                d = solve(BT, [int(i == b) - mu[b] for i in range(b + 1)])
                assert sum(d) == 0
                p = mu[:b] + [mu[b] / 2, mu[b] / 2, F(0)]
                d = d[:b] + [d[b] / 2, d[b] / 2, F(0)]
                col, dc = score(G, q, p, True), score(G, q, d, True)
                assert col[:b] == [1] * b and max(col[b:]) < 1
                assert dc[:b] == [-mu[b]] * b
                bounds = [F(1)] + [-x / y for x, y in zip(p, d) if y < 0]
                bounds += [(1 - x) / y for x, y in zip(col, dc) if y > 0]
                step = min(bounds) / 2
                w = [x + step * y for x, y in zip(p, d)]
                assert step > 0 and min(w) >= 0 and sum(w) == 1
                assert max(score(G, q, w, True)) < 1
            cases += 1
    print("Prime chains, exact dual solves, support and denominator identities:", cases)


def local_layers(G, root, radius):
    """Underlying BFS, including parent pointers for geodesic extraction."""
    adj = [row.copy() for row in G]
    for i, row in enumerate(G):
        for j in row:
            adj[j].add(i)
    parent = {root: None}
    layer = [root]
    for _ in range(radius):
        new = []
        for u in layer:
            for v in sorted(adj[u]):
                if v not in parent:
                    parent[v] = u
                    new.append(v)
        layer = new
        if not layer:
            break
    return parent, layer


def local_tree_view(G, root, radius):
    # All the balls compared here are trees. Include both boundary degrees.
    incoming = [set() for _ in G]
    for u, out in enumerate(G):
        for v in out:
            incoming[v].add(u)
    ball = set(local_layers(G, root, radius)[0])
    assert sum(len(G[u] & ball) for u in ball) == len(ball) - 1

    def visit(u, parent):
        children = (G[u] | incoming[u]) & ball
        return (len(incoming[u]), len(G[u]), tuple(sorted(
            (v in G[u], v in incoming[u], visit(v, u))
            for v in children if v != parent)))
    return visit(root, None)


def local_average(G, q, fallback):
    R, n = 3 * (q - 1), len(G)
    total = [F(0)] * n
    modes = set()
    for root in range(n):
        prev, layer = local_layers(G, root, R)
        modes.add(bool(layer))
        if layer:
            path = [layer[0]]
            while path[-1] != root:
                path.append(prev[path[-1]])
            assert len(path) == R + 1
            p, used = [F(0)] * n, set()
            for i in path[::3]:
                assert not (used & (G[i] | {i}))
                used.update(G[i] | {i})
                p[i] = F(1, q)
        else:
            assert len(prev) == n
            p = fallback
        assert sum(p) == 1 and max(score(G, q, p, True)) <= 1
        total = [a + b / n for a, b in zip(total, p)]
    assert sum(total) == 1 and max(score(G, q, total, True)) <= 1
    return modes


def local_bouquet(a, b):
    G = [set() for _ in range(a + b - 1)]
    for loop in (list(range(a)), [0] + list(range(a, len(G)))):
        for u, v in zip(loop, loop[1:] + loop[:1]):
            G[u].add(v)
    return G


def local_query_pair(q, h):
    """Two deep children, each with a private extra vertex."""
    m, k = q + 1, h * q + 1
    N = 2 * k + m - 2
    slots = [set(range(k)), set(range(k, 2 * k))]
    slots.extend({j} for j in range(2 * k, N))
    G = [set() for _ in range(N + 2)]
    law = [F(1, m)] * N + [F(0), F(0)]
    for i in range(2):
        for u, row in enumerate(nested(q, h, extra=False)):
            G[i*k + u].update(i*k + v for v in row)
            law[i*k + u] = F(1, m**(1 + min(h, 1 + u // q)))
        G[(i+1)*k - 1].add(N + i)
        G[N + i] = slots[(i+1) % m] | slots[(i+2) % m]
    for i, part in enumerate(slots):
        for u in part:
            G[u].update(slots[(i+1) % m])
    assert prime(G) and strong(G) and qfree(G, q)
    assert sum(law) == 1
    M = [[int(i == j) + q * int(j in G[i]) for j in range(N)]
         for i in range(N)]
    before = score(G, q, law)
    dual = score(G, q, law, True)
    assert before[:N] == dual[:N] == [1] * N
    assert min(before[N:]) > 1 and max(dual[N:]) < 1
    # A direct strict dual after each deletion, using the intact inverse.
    MT = [list(row) for row in zip(*M)]
    for v in slots[1]:
        z = solve(MT, [int(i == v) for i in range(N)])
        assert sum(z) == law[v]
        t = min(law[i] / (2 * (1 + abs(z[i]))) for i in range(N))
        raw = [law[i] + t * z[i] for i in range(N)] + [F(0), F(0)]
        assert min(raw[:N]) >= t and sum(raw) > 1
        p = [a / sum(raw) for a in raw]
        for u in slots[0]:
            G[u].remove(v)
            assert prime(G) and strong(G) and qfree(G, q)
            assert score(G, q, law)[u] == 1 - q * law[v]
            assert max(score(G, q, p, True)) < 1
            G[u].add(v)
    return k * k


def local_gap_queries(q, h):
    # Outer C_m with T_h in slot zero. The first outer singleton is label 0.
    m = q + 1
    G = nested(q, h + 1, extra=False)
    eta = F(q - 1, q * m + 1)
    delta = eta / m
    c = [(1 - delta) / m - q * eta * F((-q)**j, 1 - (-q)**m)
         for j in range(m)]
    assert sum(c) == 1 - eta and min(c) > 0
    assert all(c[j] + q * c[j-1] + q * eta * (j == 0) == 1 - delta
               for j in range(m))
    internal = [F(1, m**min(h, 1 + i // q)) for i in range(h*q + 1)]
    law = [F(1, m)] * q + [a / m for a in internal]
    assert score(G, q, law) == score(G, q, law, True) == [1] * len(G)
    for u in range(q, len(G)):
        G[u].remove(0)
        p = c[1:] + [c[0] * a for a in internal]
        p[u] += eta
        assert strong(G) and qfree(G, q) and sum(p) == 1
        assert max(score(G, q, p, True)) <= 1 - delta
        G[u].add(0)


def check_local():
    alternatives = sum(local_query_pair(q, h)
                       for q, h in ((2, 1), (2, 2), (5, 1), (7, 1)))
    for q in (2, 5, 8, 13, 17):
        local_gap_queries(q, 2)
        m, R = q + 1, 3 * (q - 1)
        path = [{i + 1} for i in range(q)] + [set()]
        cycle = [row.copy() for row in path]
        cycle[-1].add(0)
        p = [F(1, 2*q)] * (q - 1) + [F(0), F(m, 2*q)]
        assert sum(p) == 1 and max(score(path, q, p, True)) <= F(3, 4)
        assert score(cycle, q, [F(1, m)] * m) == [1] * m
        if q >= 5:
            r = q // 2 - 1
            assert local_tree_view(cycle, q // 2, r) == local_tree_view(path, q // 2, r)
        line = [{i + 1} for i in range(R + 1)] + [set()]
        assert local_average(line, q, [F(0)] * (R + 1) + [F(1)]) == {True, False}
        # The two stars are transposes, both square-zero, with different games.
        star = [set(range(1, m))] + [set() for _ in range(q)]
        rev = [set()] + [{0} for _ in range(q)]
        for G, law, val in ((star, [F(0)] + [F(1, q)] * q, F(1, q)),
                            (rev, [F(1)] + [F(0)] * q, F(1))):
            assert all(not G[v] for row in G for v in row)
            assert min(score(G, q, law)) == max(score(G, q, law, True)) == val
        if q >= 5:
            bad, good = local_bouquet(q, 3*q + 2), local_bouquet(2*q + 1, 2*q + 1)
            assert len(bad) == len(good) and strong(bad) and strong(good)
            assert not qfree(bad, q) and qfree(good, q)
            r = (q - 3) // 2
            assert {local_tree_view(bad, i, r) for i in range(len(bad))} <= {
                local_tree_view(good, i, r) for i in range(len(good))}
    for q in (6, 9, 14, 20):
        G = nested(q, 3)
        n, m, r = len(G), q + 1, (q - 4) // 2
        long_cycle = [{(i + 1) % n} for i in range(n)]
        assert n == 3*q + 2 and n > 2*m
        assert qfree(G, q) and strong(G) and prime(G)
        s = [F(1, m**min(3, 1 + i // q)) for i in range(n - 1)] + [F(0)]
        assert sum(s) == 1 and s[2 + r] == F(1, m)
        assert score(G, q, s)[:-1] == score(G, q, s, True)[:-1] == [1] * (n - 1)
        assert score(G, q, s)[-1] > 1 and score(G, q, s, True)[-1] < 1
        view = local_tree_view(G, 2 + r, r)
        assert all(local_tree_view(long_cycle, i, r) == view for i in range(n))
        uniform = [F(1, n)] * n
        assert score(long_cycle, q, uniform) == score(long_cycle, q, uniform, True)
        assert max(score(long_cycle, q, uniform)) == F(m, n) < F(1, 2)
    print("LOCAL and queries passed,", alternatives, "prime single-arc deletions")


def check_sa():
    """Check DAG moments, conditioning, linear lifts and the obstruction to raising p."""

    def parameter(k):
        # floor(k^(2/3) / 128), by an integer binary search.
        lo, hi = 0, k
        while hi - lo > 1:
            mid = (lo + hi) // 2
            if (128 * mid) ** 3 <= k * k:
                lo = mid
            else:
                hi = mid
        assert (128 * lo) ** 3 <= k * k < (128 * hi) ** 3
        a = max(F(1, 32), F(lo))
        return a, 1 / (k - a)

    def small_cylinders(n, k):
        arcs = list(permutations(range(n), 2))
        bit = {arc: 1 << j for j, arc in enumerate(arcs)}
        cycles = []
        for size in range(2, n + 1):
            for vertices in permutations(range(n), size):
                if vertices[0] == min(vertices):
                    cycles.append(tuple(bit[vertices[j - 1], vertices[j]] for j in range(size)))
        masks = [sum(c) for c in cycles]
        stars = [[bit[i, j] for j in range(n) if j != i] for i in range(n)]
        p = parameter(k)[1]
        u, v = p.numerator, p.denominator
        # Common denominator v^(k+1), also for shorter cylinders.
        mass = [u**j * v**(k + 1 - j) for j in range(k + 2)]

        @lru_cache(None)
        def moment(s):
            if any(s & c == c for c in masks):
                return 0
            return mass[s.bit_count()]

        @lru_cache(None)
        def weight(pos, neg):
            if pos & neg:
                return 0
            if not neg:
                return moment(pos)
            x = neg & -neg
            return weight(pos, neg ^ x) - weight(pos | x, neg ^ x)

        counts = [0, 0]
        for width in range(k + 2):
            for subset in combinations(bit.values(), width):
                mask = sum(subset)
                pos = mask
                while True:
                    neg = mask ^ pos
                    z = weight(pos, neg)
                    assert z >= 0
                    counts[0] += 1
                    if width < k:
                        ext = {x: weight(pos | x, neg) for x in bit.values()}
                        for x, y in ext.items():
                            assert 0 <= y <= z and y + weight(pos, neg | x) == z
                        for cycle, c in zip(cycles, masks):
                            assert sum(ext[x] for x in cycle) <= (len(cycle) - 1) * z
                            # Even when the lifted equation exceeds the truncation,
                            # every positive monomial containing this cycle vanishes.
                            assert weight(pos | c, neg) == 0
                            counts[1] += 1
                        for i, star in enumerate(stars):
                            comp = {i}
                            while True:
                                old = len(comp)
                                for a, b in arcs:
                                    if mask & bit[a, b] and (a in comp or b in comp):
                                        comp.update((a, b))
                                if len(comp) == old:
                                    break
                            assert len(comp) <= k
                            for j in set(range(n)) - comp:
                                assert v * ext[bit[i, j]] == u * z
                            assert v * sum(ext[x] for x in star) >= (n - k) * u * z
                    if not pos:
                        break
                    pos = (pos - 1) & mask
        weight.cache_clear()
        moment.cache_clear()
        return counts

    cases = [small_cylinders(n, k) for n, k in ((5, 3), (4, 4), (4, 5))]
    q = 1 << 24
    rank = q + (1 << 8)
    for k in (*range(3, 1501), 4096, 65536, rank, 10**9):
        a, p = parameter(k)
        if a == F(1, 32):
            assert (k + 1) * p < F(3, 2)
            h = k * (k - 1) // 2 - 2 * (k // 2)
            assert h >= F(k, 3) and F(2, 3) * h >= a / p
            factor = F(2, 3) + F(31, 96*k)
            assert 1 - (k-1)*p/3 >= factor
            assert F(k*k-1, 2)*factor >= (1+a)*k >= (1+a)/p
            m = k - 1
            assert F(m * (m - 1), 3) + F(3, 2) >= (F(1, 2) + a) / p
            assert F(m * (m - 2), 3) + 3 >= (F(1, 2) + a) / p
        else:
            b = a + 3
            assert (32 * b)**3 <= k*k and k**2 >= 128**3 and (k+1)*p < F(3, 2)
            r = F(31*k, 128)
            assert r * (r - 2) / 2 >= r*r/4 >= F(k*k, 80) >= 2*b*k
            assert (F(2*k, 5)**3 / b**2 - (k+1)) / 2 >= 2*b*k
            assert 1 - (k+1)*p + b*k*p*p >= 2*p

    # A large false instance even with the additive 73 girth bound.
    d = 2 * rank + 1
    n = (q - 73) * d - 1
    assert n < q*d and (n + d - 1)//d + 73 <= q < rank
    assert (n - rank) * parameter(rank)[1] >= d

    def obstruction(t):
        u = range(t)
        w = range(t, 2*t)
        left = [[2*t + i*t + a for a in range(t)] for i in range(t)]
        right = [[2*t + t*t + i*t + b for b in range(t)] for i in range(t)]
        edges = [(x, u[i]) for i in range(t) for x in right[i]]
        edges += [(u[i], w[j]) for i in range(t) for j in range(t) if i != j]
        edges += [(w[i], x) for i in range(t) for x in left[i]]
        groups = [[(x, y) for x in left[i] for y in right[i]] for i in range(t)]
        order = 2*t + 2*t*t

        def acyclic(extra):
            adj = [[] for _ in range(order)]
            deg = [0] * order
            for x, y in edges + extra:
                adj[x].append(y)
                deg[y] += 1
            ready = [x for x, count in enumerate(deg) if not count]
            for x in ready:
                for y in adj[x]:
                    deg[y] -= 1
                    if deg[y] == 0:
                        ready.append(y)
            return len(ready) == order

        assert len(edges) == 3*t*t - t and all(acyclic(g) for g in groups)
        for g, h in combinations(groups, 2):
            assert all(not acyclic([x, y]) for x in g for y in h)
        k = len(edges) + sum(map(len, groups))
        assert k == t**3 + 3*t*t - t
        for p, sign in ((parameter(k)[1], 1), (F(1, (t-1)*t*t), -1)):
            z = 1 - t + t * (1 - p)**(t*t)
            assert sign * z > 0
            if t == 2:
                pool = groups[0] + groups[1]
                assert z == sum((-p)**j for j in range(len(pool)+1)
                                for subset in combinations(pool, j) if acyclic(list(subset)))

    for t in (2, 3, 4):
        obstruction(t)
    print("SA:", sum(x for x, _ in cases), "cylinders,", sum(y for _, y in cases),
          "cycle lifts, hub obstructions, false instance at rank", rank)



def check_moment_separation():
    # Assemble an SA moment submatrix on opposite two-step paths directly.
    for k in range(4, 10):
        p = F(32, 32*k - 1)
        n = k*k + 2
        N = n - 2
        paths = [((i, u), (u, 1-i)) for i in range(2) for u in range(2, n)]
        entries = []
        for i, path in enumerate(paths):
            row = []
            for j, other in enumerate(paths):
                edges = set(path + other)
                cyclic = (i < N) != (j < N)
                row.append(F(0) if cyclic else p**len(edges))
            entries.append(row)
        assert entries[0][0] == p*p and entries[0][1] == p**4
        quadratic = sum(map(sum, entries)) / N**2 - 4*p**4
        assert quadratic == 2*(p*p-p**4)/N - 2*p**4 < 0

    # Orbit Gram reduction for the matrix of the fair tournament.
    # For a matrix unit orbit E_a, use tr(E_a^T B E_b).
    for n in range(4, 8):
        arcs = [()] + list(permutations(range(n), 2))

        def orbit(x, y):
            labels = {}
            return (len(x), len(y), tuple(labels.setdefault(z, len(labels)) for z in x+y))

        types = sorted({orbit(x, y) for x in arcs for y in arcs})
        assert len(types) == 10
        ind = {t: i for i, t in enumerate(types)}
        gram = [[0]*len(types) for _ in types]
        for x, y in product(arcs, repeat=2):
            b = 4 if not (x or y) else (2 if not x or not y or x == y
                                       else int(x != y[::-1]))
            for z in arcs:
                gram[ind[orbit(x, z)]][ind[orbit(y, z)]] += b
        assert 0 < ldl(gram) < len(types)

    # Hamilton path union obstruction and the factorial bound on intervals.
    for r in range(2, 8):
        first = tuple(range(r))
        base = tuple(zip(first, first[1:]))
        for word in permutations(first):
            if word != first:
                assert any(a > b for a, b in zip(word, word[1:]))
                assert not order_moment(tuple(sorted(set(base) | set(zip(word, word[1:])))))
        for d in range(1, 10):
            n = r*d + 1
            assert n*d**(r-1) <= comb(n, r)
    print("SA negative squares, orbit Gram matrices and Hamilton path products")


def check_grids():
    # Enumerate every grid up to the claimed optimum on the shortest depth
    # for two cutoffs. Prune only by nonnegative partial column loads.
    for q in (2, 3):
        m = q+1
        for twins in (False, True):
            G = nested(q, 2, twins)
            n = len(G)
            loads = [0]*n

            def count(i, remaining, bound):
                high = min(remaining, bound-loads[i],
                           min((bound-loads[j])//q for j in G[i]))
                if i == n-1:
                    return int(high == remaining)
                total = 0
                for amount in range(high+1):
                    loads[i] += amount
                    for j in G[i]:
                        loads[j] += q*amount
                    total += count(i+1, remaining-amount, bound)
                    for j in G[i]:
                        loads[j] -= q*amount
                    loads[i] -= amount
                return total

            assert not any(count(0, B, B) for B in range(1, m*m))
            assert count(0, m*m, m*m) == 1 + int(twins)
            assert not any(loads)
    print("Small prime grids: exact enumeration up to the least denominator")



if __name__ == "__main__":
    check_sa()
    check_sos()
    check_moment_separation()
    check_prime()
    check_grids()
    check_compilation()
    check_local()
    check_separations()
    rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    assert rss < 580000
    assert not (Path(__file__).resolve().parent / "__pycache__").exists()
    print("PASS. Linux peak RSS (KiB):", rss)
