#!/usr/bin/env python3
"""Finite exact checks for DATG 34. Run with -B -W error, without -O."""
import collections
import functools
import itertools
import math
from fractions import Fraction

if not __debug__:
    raise RuntimeError("These checks require assertions")


def graph(n, edges):
    rows = [set() for _ in range(n)]
    for i, j in edges:
        assert 0 <= i < n and 0 <= j < n and i != j
        rows[i].add(j)
    return tuple(map(frozenset, rows))


def arcs(D):
    return tuple((i, j) for i, row in enumerate(D) for j in sorted(row))


def reverse(D):
    return graph(len(D), ((j, i) for i, j in arcs(D)))


def interval(q, d):
    n = q*d + 1
    return graph(n, ((i, (i+j) % n) for i in range(n) for j in range(1, d+1)))


def cycle(m):
    return interval(m-1, 1)


def empty_graph(n):
    return graph(n, ())


def linear(n):
    return graph(n, itertools.combinations(range(n), 2))


def induced(D, vertices):
    V = sorted(vertices)
    return tuple(frozenset(j for j, v in enumerate(V) if v in D[u]) for u in V)


def subst(B, children):
    assert len(children) == len(B) and all(children)
    tags = [(i, v) for i, H in enumerate(children) for v in range(len(H))]
    return tuple(frozenset(t for t, (j, y) in enumerate(tags)
                           if j in B[i] or (j == i and y in children[i][x]))
                 for i, x in tags)


def distances(D):
    n = len(D)
    rows = []
    for root in range(n):
        a, todo = [n+1]*n, [root]
        a[root] = 0
        for v in todo:
            for u in D[v]:
                if a[u] > n:
                    a[u] = a[v]+1
                    todo.append(u)
        rows.append(tuple(a))
    return tuple(rows)


def check_free(D, q, strong=False):
    rho = distances(D)
    assert all(rho[j][i] >= q or rho[j][i] > len(D) for i, j in arcs(D))
    if strong:
        assert max(map(max, rho)) < len(D)
    return rho


# Both Hopf algebras. A polynomial monomial is a sorted tuple of digraph
# keys. Each key is a canonical tuple of adjacency bit masks.
@functools.lru_cache(None)
def hop_key(D):
    n = len(D)
    cells = collections.defaultdict(list)
    for i in range(n):
        cells[len(D[i]), sum(i in row for row in D)].append(i)

    def encode(parts):
        order = tuple(itertools.chain.from_iterable(parts))
        idx = {v: i for i, v in enumerate(order)}
        return tuple(sum(1 << idx[j] for j in D[i]) for i in order)

    return min(encode(p) for p in itertools.product(
        *(itertools.permutations(cells[c]) for c in sorted(cells))))


def hop_decode(key):
    return tuple(frozenset(j for j in range(len(key)) if row >> j & 1)
                 for row in key)


@functools.lru_cache(None)
def hop_her(D):
    left = set(range(len(D)))
    factors = []
    while left:
        comp = {left.pop()}
        todo = list(comp)
        while todo:
            u = todo.pop()
            fresh = {v for v in left if v in D[u] or u in D[v]}
            todo.extend(fresh)
            comp.update(fresh)
            left.difference_update(fresh)
        factors.append(hop_key(induced(D, sorted(comp))))
    return tuple(sorted(factors))


def hop_mul(a, b):
    return tuple(sorted(a + b))


def hop_subsets(V):
    for k in range(len(V) + 1):
        yield from map(frozenset, itertools.combinations(V, k))


@functools.lru_cache(None)
def hop_modules(D):
    V = frozenset(range(len(D)))
    tr = tuple(frozenset(i for i in V if v in D[i]) for v in V)
    return tuple(B for B in hop_subsets(V) if B and all(
        (B.isdisjoint(R) or B <= R) for v in V - B for R in (D[v], tr[v])))


def hop_parts(V, blocks):
    if not V:
        yield ()
        return
    v = min(V)
    for B in blocks:
        if v in B and B <= V:
            for rest in hop_parts(V - B, blocks):
                yield (B,) + rest


def hop_quot(D, pi):
    return tuple(frozenset(j for j, B in enumerate(pi)
                           if i != j and min(B) in D[min(A)])
                 for i, A in enumerate(pi))


@functools.lru_cache(None)
def hop_delta(m, sub):
    if len(m) != 1:
        out = collections.Counter({((), ()): 1})
        for g in m:
            tmp = collections.Counter()
            for (a, b), x in out.items():
                for (c, d), y in hop_delta((g,), sub).items():
                    tmp[hop_mul(a, c), hop_mul(b, d)] += x * y
            out = tmp
        return out
    D = hop_decode(m[0])
    V = frozenset(range(len(D)))
    out = collections.Counter()
    if sub:
        for pi in hop_parts(V, hop_modules(D)):
            a = tuple(sorted(hop_key(induced(D, sorted(B)))
                             for B in pi if len(B) > 1))
            b = (hop_key(hop_quot(D, pi)),) if len(pi) > 1 else ()
            out[a, b] += 1
    else:
        for B in hop_subsets(V):
            out[hop_her(induced(D, sorted(B))), hop_her(induced(D, sorted(V - B)))] += 1
    return out


def hop_check_coassoc(m, sub):
    left, right = collections.Counter(), collections.Counter()
    decomp = hop_delta(m, sub)
    assert decomp[m, ()] == decomp[(), m] == 1
    for (u, v), x in decomp.items():
        for (a, b), y in hop_delta(u, sub).items():
            left[a, b, v] += x * y
        for (a, b), y in hop_delta(v, sub).items():
            right[u, a, b] += x * y
    assert left == right


def hop_takeuchi(m, sub):
    # Keep the degree vector to compute the substitution ABS character
    # (one on each generator) from the very same iterated coproduct.
    S, counts = collections.Counter(), collections.Counter()
    todo = collections.Counter({((), (), m): 1})
    while todo:
        nxt = collections.Counter()
        for (alpha, prod, tail), x in todo.items():
            for (u, v), y in hop_delta(tail, sub).items():
                if not u:
                    continue
                b = alpha + (sum(len(g) - int(sub) for g in u),)
                p = hop_mul(prod, u)
                if v:
                    nxt[b, p, v] += x * y
                else:
                    S[p] += (-1)**len(b) * x * y
                    counts[b] += x * y
        todo = nxt
    return S, counts


@functools.lru_cache(None)
def hop_orient(n, edges):
    # Enumerate acyclic orientations of a simple quotient directly.
    total = 0
    for bits in range(1 << len(edges)):
        rows = [set() for _ in range(n)]
        for j, (u, v) in enumerate(edges):
            if bits >> j & 1:
                u, v = v, u
            rows[u].add(v)
        left = set(range(n))
        while left:
            sinks = {v for v in left if rows[v].isdisjoint(left)}
            if not sinks:
                break
            left.difference_update(sinks)
        total += int(not left)
    return total


def hop_her_formulas(D):
    V = frozenset(range(len(D)))
    S, P = collections.Counter(), collections.Counter()
    for pi in hop_parts(V, tuple(B for B in hop_subsets(V) if B)):
        k = len(pi)
        m = tuple(sorted(g for B in pi for g in hop_her(induced(D, sorted(B)))))
        P[m] += (-1)**(k - 1) * math.factorial(k - 1)
        if len(m) == k:
            edges = tuple((i, j) for i, j in itertools.combinations(range(k), 2)
                          if any(v in D[u] or u in D[v] for u in pi[i] for v in pi[j]))
            S[m] += (-1)**k * hop_orient(k, edges)
    return S, P


def hop_primitive(P, sub):
    red = collections.Counter()
    for m, x in P.items():
        for (u, v), y in hop_delta(m, sub).items():
            if u and v:
                red[u, v] += x * y
    return not any(red.values())


def hop_trees(D):
    # Enumerate laminar subfamilies directly, independently of coproduct flags.
    V = frozenset(range(len(D)))
    proper = [B for B in hop_modules(D) if 1 < len(B) < len(D)]
    S = collections.Counter()

    def visit(family, start):
        factors = []
        for A in family:
            inside = [B for B in family if B < A]
            pi = [B for B in inside if not any(B < C for C in inside)]
            pi.extend(frozenset([u]) for u in A.difference(*pi))
            factors.append(hop_key(hop_quot(D, pi)))
        S[tuple(sorted(factors))] += (-1)**len(factors)
        for i in range(start, len(proper)):
            B = proper[i]
            if all(B < A or A < B or B.isdisjoint(A) for A in family):
                visit(family + (B,), i + 1)

    visit((V,), 0)
    return S


def hop_flags(D):
    V = frozenset(range(len(D)))
    flags, mu = {}, {}
    for pi in sorted(hop_parts(V, hop_modules(D)), key=len, reverse=True):
        if len(pi) == len(D):
            flags[pi] = collections.Counter({(): 1})
            mu[pi] = 1
            continue
        counts = collections.Counter()
        mu[pi] = 0
        for rho, ways in flags.items():
            if len(rho) > len(pi) and all(any(A <= B for B in pi) for A in rho):
                mu[pi] -= mu[rho]
                for alpha, x in ways.items():
                    counts[alpha + (len(rho) - len(pi),)] += x
        flags[pi] = counts
    return flags[(V,)], mu[(V,)]


def rooted_coproducts(D):
    """Compare both orders of choosing points over all two-level flags."""
    V = frozenset(range(len(D)))
    partitions = list(hop_parts(V, hop_modules(D)))
    for coarse in partitions:
        for fine in partitions:
            groups = [[i for i, F in enumerate(fine) if F <= C] for C in coarse]
            if sum(map(len, groups)) != len(fine):
                continue
            for r in V:
                left, right = collections.Counter(), collections.Counter()
                for points in itertools.product(*((r,) if r in C else C for C in coarse)):
                    choices = [next(((x,) for x in points if x in F), F) for F in fine]
                    for inner in itertools.product(*choices):
                        left[points, inner] += 1
                root_block = next(i for i, F in enumerate(fine) if r in F)
                for inner in itertools.product(*((r,) if r in F else F for F in fine)):
                    outer = [(root_block,) if root_block in ids else ids for ids in groups]
                    for indices in itertools.product(*outer):
                        right[tuple(inner[i] for i in indices), inner] += 1
                assert left == right and left and max(left.values()) == 1


def hereditary_abs(D, proper):
    """Apply the selected hereditary character to each positive-degree factor."""
    def allowed(factor):
        for key in factor:
            if proper:
                if any(key):
                    return False
            elif not col_acyclic(key, (1 << len(key))-1):
                return False
        return True

    @functools.cache
    def evaluate(m):
        if not m:
            return {(): 1}
        out = collections.Counter()
        for (a, b), c in hop_delta(m, False).items():
            if a and allowed(a):
                for rest, value in evaluate(b).items():
                    out[(sum(map(len, a)),)+rest] += c*value
        return out

    ans = evaluate(hop_her(D))
    evaluate.cache_clear()
    return ans


def check_hopf():
    E, T = empty_graph, linear
    e2, e3 = hop_key(E(2)), hop_key(E(3))
    assert hop_primitive({(e3,): 1, (e2, e2): Fraction(-3, 2)}, True)
    # Expected Möbius numbers from the three single-node types and towers.
    tests = [(E(n), (-1)**(n - 1) * math.factorial(n - 1)) for n in range(2, 6)]
    tests += [(T(n), (-1)**(n - 1)) for n in range(2, 6)]
    tests += [(interval(q, d), -1) for d in (1, 2) for q in range(2, 5 // d + 1)]
    tests += [(subst(cycle(m), [cycle(m)] + [E(1)] * (m - 1)), 0)
              for m in range(3, 7)]
    tests += [(subst(cycle(3), [cycle(3), cycle(3), E(1)]), 0),
              (subst(E(2), [cycle(3), T(2)]), 0)]
    her_count = 0
    for D, expected in tests:
        g = (hop_key(D),)
        hop_check_coassoc(g, True)
        S, abs_counts = hop_takeuchi(g, True)
        flags, mu = hop_flags(D)
        assert S == hop_trees(D) and flags == abs_counts
        assert mu == sum(S.values()) == expected
        prime = len(hop_modules(D)) == len(D) + 1
        assert hop_primitive({g: 1}, True) == prime
        if prime:
            assert S == collections.Counter({g: -1})
            assert abs_counts == {(len(D) - 1,): 1}
        if len(D) <= 6:
            her_count += 1
            rooted_coproducts(D)
            for proper in (False, True):
                packed = collections.Counter()
                for (alpha, _), c in col_table(D, proper).items():
                    packed[alpha] += c
                assert packed == hereditary_abs(D, proper)
            h = hop_her(D)
            hop_check_coassoc(h, False)
            assert sum(hop_delta(h, False).values()) == 2**len(D)
            H, P = hop_her_formulas(D)
            assert H == hop_takeuchi(h, False)[0]
            assert hop_primitive(P, False)
            assert any(P.values()) == (len(h) == 1)
    for m in range(3, 7):
        tower = subst(cycle(m), [cycle(m)] + [E(1)] * (m - 1))
        c = hop_key(cycle(m))
        assert hop_trees(tower) == collections.Counter(
            {(hop_key(tower),): -1, (c, c): 1})
        assert hop_flags(tower)[0] == {(2*m - 2,): 1, (m - 1, m - 1): 1}
    print("Hopf coproducts, antipodes, primitives, ABS flags and module Möbius",
          her_count, "hereditary and", len(tests), "substitution cases")

# Colorings, changes of basis, and finite separation witnesses.


def col_acyclic(rows, mask):
    while mask:
        sinks = sum(1 << i for i, row in enumerate(rows)
                    if (1 << i) & mask and not (row & mask))
        if not sinks:
            return False
        mask ^= sinks
    return True


def col_bits(D):
    return tuple(sum(1 << v for v in row) for row in D)


def col_table(D, proper):
    """Packed monomial coefficients indexed by (composition, ascent degree)."""
    rows = col_bits(D)
    good = [all(not (row & mask) for i, row in enumerate(rows) if mask & (1 << i))
            if proper else col_acyclic(rows, mask) for mask in range(1 << len(D))]

    @functools.cache
    def count(mask):
        if not mask:
            return {((), 0): 1}
        ans = collections.Counter()
        low = mask
        while low:
            if good[low]:
                rest = mask ^ low
                asc = sum((row & rest).bit_count() for i, row in enumerate(rows)
                          if low & (1 << i)) if proper else 0
                first = (low.bit_count(),)
                for (a, t), v in count(rest).items():
                    ans[first + a, asc + t] += v
            low = (low - 1) & mask
        return ans

    result = count((1 << len(D)) - 1)
    count.cache_clear()
    return result


def col_F(M, n):
    """Boolean inversion followed by independent zeta reconstruction."""
    tables = {}
    for (a, t), value in M.items():
        cuts = pos = 0
        for b in a[:-1]:
            pos += b
            cuts |= 1 << (pos - 1)
        tables.setdefault(t, [0] * (1 << (n - 1)))[cuts] = value
    F = {}
    for t, values in tables.items():
        out = values.copy()
        for i in range(n - 1):
            for j in range(len(out)):
                if j & (1 << i):
                    out[j] -= out[j ^ (1 << i)]
        for j, expected in enumerate(values):
            assert sum(c for h, c in enumerate(out) if h & j == h) == expected
            if out[j]:
                F[j, t] = out[j]
    return F


@functools.cache
def col_parts(n, largest):
    if n == 0:
        return ((),)
    return tuple((i,) + tail for i in range(min(n, largest), 0, -1)
                 for tail in col_parts(n - i, i))


def col_transpose(a):
    return tuple(sum(b >= i for b in a) for i in range(1, a[0] + 1))


@functools.cache
def col_m_entry(basis, shape, content):
    """Power and elementary products. Schur uses horizontal-strip branching."""
    if not shape or not content:
        return int(not shape and not content)
    if basis == 's':
        spans = [range(b, a + 1) for a, b in zip(shape, shape[1:] + (0,))]
        return sum(col_m_entry('s', tuple(j for j in sub if j), content[1:])
                   for sub in itertools.product(*spans) if sum(sub) == sum(shape) - content[0])
    total = 0
    if basis == 'e':
        for inds in itertools.combinations(range(len(content)), shape[0]):
            left = [c - int(j in inds) for j, c in enumerate(content)]
            total += col_m_entry('e', shape[1:], tuple(sorted(filter(None, left), reverse=True)))
    else:
        for i, amt in enumerate(content):
            if amt >= shape[0]:
                left = list(content)
                left[i] -= shape[0]
                total += col_m_entry('p', shape[1:], tuple(sorted(filter(None, left), reverse=True)))
    return total


def col_bases(M, n, proper):
    """Require symmetry, solve and recompose three integral transition matrices."""
    F = col_F(M, n)
    if proper:
        assert min(F.values()) >= 0
    m = collections.Counter()
    for (a, t), value in M.items():
        part = tuple(sorted(a, reverse=True))
        assert value == M[part, t]
        if part == a:
            m[a, t] = value
    # No missing permutations of a composition.
    assert sum(M.values()) == sum(v * col_perm_count(a) for (a, _), v in m.items())
    results = {}
    for basis in ('p', 's', 'e'):
        answer = collections.Counter()
        targets = col_parts(n, n)
        if basis == 'p':
            targets = targets[::-1]
        for t in {t for a, t in m}:
            solved = {}
            for mu in targets:
                shape = col_transpose(mu) if basis == 'e' else mu
                residual = m[mu, t] - sum(c * col_m_entry(basis, lam, mu)
                                          for lam, c in solved.items())
                if residual:
                    # A symmetric integer-valued monomial expansion can have
                    # rational p-coefficients in individual ascent degrees.
                    solved[shape] = Fraction(residual, col_m_entry(basis, shape, mu))
                    answer[shape, t] = solved[shape]
                    if basis != 'p' or not proper:
                        assert solved[shape].denominator == 1
            for mu in targets:
                assert m[mu, t] == sum(c * col_m_entry(basis, lam, mu)
                                       for lam, c in solved.items())
        results[basis] = answer
    return results


def col_perm_count(a):
    c = math.factorial(len(a))
    for k in collections.Counter(a).values():
        c //= math.factorial(k)
    return c


def col_cycle_ie(D):
    """Minimal cyclic sets, inclusion-exclusion, and component sizes."""
    rows = col_bits(D)
    bad = []
    for s in range(1, 1 << len(D)):
        if not any(s & t == t for t in bad) and not col_acyclic(rows, s):
            bad.append(s)
    terms = collections.Counter({tuple(1 << i for i in range(len(D))): 1})
    for edge in bad:
        updated = terms.copy()
        for parts, coefficient in terms.items():
            union = sum(s for s in parts if s & edge)
            merged = tuple(sorted([s for s in parts if not s & edge] + [union]))
            updated[merged] -= coefficient
        terms = collections.Counter({p: c for p, c in updated.items() if c})
    result = collections.Counter()
    for parts, coefficient in terms.items():
        result[tuple(sorted((s.bit_count() for s in parts), reverse=True)), 0] += coefficient
    return result


def col_substitution(B, children, proper):
    rows = col_bits(B)
    n = sum(map(len, children))
    pieces = [col_table(child, proper) for child in children]
    output = collections.Counter()
    for k in range(1, n + 1):
        options = []
        for piece in pieces:
            table = []
            for (a, t), count in piece.items():
                for slots in itertools.combinations(range(k), len(a)):
                    vec = [0] * k
                    for j, b in zip(slots, a):
                        vec[j] = b
                    table.append((vec, t, count))
            options.append(table)
        for data in itertools.product(*options):
            colors = [item[0] for item in data]
            alpha = tuple(map(sum, zip(*colors)))
            if min(alpha) == 0:
                continue
            if proper:
                if any(colors[i][c] and colors[j][c] for i, row in enumerate(B)
                       for j in row for c in range(k)):
                    continue
                t = sum(item[1] for item in data) + sum(
                    colors[i][a] * colors[j][b] for i, row in enumerate(B)
                    for j in row for a in range(k) for b in range(a + 1, k))
            else:
                if not all(col_acyclic(rows, sum(1 << i for i, vec in enumerate(colors)
                                                if vec[c])) for c in range(k)):
                    continue
                t = 0
            coeff = 1
            for _, _, value in data:
                coeff *= value
            output[alpha, t] += coeff
    return output


def col_witnesses():
    children = []
    for extra in ((1, 3), (2, 4)):
        edges = [(0, 1), (0, 2), (1, 2), (2, 3), (3, 4), extra]
        D = tuple(frozenset(j for i, j in edges if u == i) for u in range(5))
        children.append(D)
        direct = collections.Counter()
        for k in range(1, 6):
            for w in itertools.product(range(k), repeat=5):
                if len(set(w)) == k and all(w[i] != w[j] for i, j in edges):
                    direct[tuple(w.count(i) for i in range(k)),
                           sum(w[i] < w[j] for i, j in edges)] += 1
        assert direct == col_table(D, True)
        profiles = {(2, 2, 1): (0, 0, 1, 2, 1, 0, 0),
                    (2, 1, 1, 1): (0, 1, 6, 10, 6, 1, 0),
                    (1,) * 5: (1, 8, 29, 44, 29, 8, 1)}
        for part, profile in profiles.items():
            assert tuple(direct[part, i] for i in range(7)) == profile
        assert sum(direct.values()) == sum(col_perm_count(a) * sum(v)
                                           for a, v in profiles.items())
        col_bases(direct, 5, True)
    for mode in (True, False):
        assert col_table(children[0], mode) == col_table(children[1], mode)
    return tuple(children)


def check_colors():
    for q, d in ((q, d) for d in range(1, 5) for q in range(2, 8//d+1)):
        D = interval(q, d)
        n = len(D)
        ac = col_table(D, False)
        A = col_bases(ac, n, False)
        assert A['p'] == col_cycle_ie(D)
        for k in range(2, q+2):
            shape = (k,)+(1,)*(n-k)
            deficit = math.comb(n, k)*math.factorial(n-k) - ac[shape, 0]
            cycles = Fraction(n*math.comb(d+q-1, q), q+1) if k == q+1 else 0
            assert deficit == cycles*math.factorial(n-k)
            assert A['p'][shape, 0] == -cycles
        assert 2 * ac[(2,) + (1,) * (n - 2), 0] == ac[(1,) * n, 0] == math.factorial(n)
        assert min(A['e'].values()) < 0
        for mask in range(1 << n):
            assert col_acyclic(col_bits(D), mask) == any(
                all(not mask & (1 << ((i + j) % n)) for j in range(d)) for i in range(n))
        if d == 1:
            assert min(A['s'].values()) >= 0
            assert A['e'][(n,), 0] == (-1) ** n * n
            assert A['e'][(n - 1, 1), 0] == (-1) ** (n - 1) * n
        if d == 2:
            u, v = 2, 1
            for _ in range(n):
                u, v = v, v - 2 * u
            assert A['s'][(1,) * n, 0] == 1 - u
        proper = col_table(D, True)
        P = col_bases(proper, n, True)
        for (a, t), count in proper.items():
            assert count == proper[a, n * d - t]
        if d == 1:
            for part in col_parts(n, n):
                seq = [P['e'][part, t] for t in range(n + 1)]
                expected = [0]*(n+1)
                for offsets in itertools.product(*(range(1, k) for k in part)):
                    expected[sum(offsets)] += Fraction(n*col_perm_count(part), len(part))
                assert seq == expected
                assert min(seq) >= 0 and seq == seq[::-1]
                assert all(seq[i] ** 2 >= seq[i - 1] * seq[i + 1] for i in range(1, n))
        nums = [1]
        for k in range(1, n + 1):
            a = (k,) + (1,) * (n - k)
            val = sum(count for (aa, _), count in proper.items() if aa == a)
            if k * (d + 1) > n:
                assert val == 0
            else:
                nums.append(n * math.comb(n - d * k, k) // (n - d * k))
                assert val == math.factorial(n - k) * nums[-1]
        assert all(b * b > a * c for a, b, c in zip(nums, nums[1:], nums[2:]))
        raw = [z*math.factorial(n-i) for i, z in enumerate(nums)]
        assert all(b*b > a*c for a, b, c in zip(raw, raw[1:], raw[2:]))
        assert all(sum(P['e'][part, t] for t in range(n*d+1)) >= 0
                   for part in col_parts(n, n))
    for B, pieces in [(cycle(3), [cycle(3), linear(1), linear(1)]),
                      (cycle(4), [linear(2), empty_graph(2), linear(1), linear(1)])]:
        D = subst(B, pieces)
        for proper in (True, False):
            M = col_table(D, proper)
            assert M == col_substitution(B, pieces, proper)
            if not proper:
                assert col_bases(M, len(D), False)['p'] == col_cycle_ie(D)
            else:
                assert min(col_F(M, len(D)).values()) >= 0
    for b in range(4, 9, 2):
        D = subst(cycle(b + 1), [empty_graph(2)] + [linear(1)] * b)
        S = col_bases(col_table(D, False), b + 2, False)
        assert S['s'][(1,) * (b + 2), 0] == -2
    # A minimum cyclic set of size m is either entirely internal
    # or consists of one independent choice from every block.
    for m in range(3, 10):
        counts = []
        for child in (linear(m), cycle(m)):
            G = subst(cycle(m), [child] * m)
            internal = sum(not col_acyclic(col_bits(induced(G, range(i*m, (i+1)*m))),
                                            (1 << m) - 1) for i in range(m))
            assert all(set(range(((i+1) % m)*m, ((i+1) % m+1)*m)) <= G[i*m+j]
                       for i in range(m) for j in range(m))
            counts.append((math.comb(m*m, m) - m ** m - internal) * math.factorial(m*m - m))
        assert counts[0] - counts[1] == m * math.factorial(m*m - m)
    star = graph(3, [(0, 1), (0, 2)])
    twocolor = col_table(star, True)
    assert {k: v for k, v in twocolor.items() if len(k[0]) <= 2} == {
        ((1, 2), 2): 1, ((2, 1), 0): 1}
    star = graph(4, [(0, 1), (0, 2), (0, 3)])
    unrefined = collections.Counter()
    for (part, _), coeff in col_table(star, True).items():
        unrefined[part, 0] += coeff
    assert col_bases(unrefined, 4, True)['s'][(2, 2), 0] == -1
    # Stable sets in the join of a seven-point independent set and a clique.
    split = tuple(frozenset(j for j in range(i+1, 29) if j >= 7) for i in range(29))
    assert col_acyclic(col_bits(split), (1 << 29) - 1)
    small = [sum(all(not (split[i] & set(S)) for i in S)
                 for S in itertools.combinations(range(29), k)) for k in range(4)]
    assert small == [1, 29, 21, 35] and small[2] ** 2 < small[1] * small[3]
    print("Colorings and M/F/p/s/e expansions, substitution, sign and blindness checks passed")

# Weighted chains in the reverse distance order.
def ch_pack(back, rank, q, a):
    """Integral maximum flow on the split levels, with a matching cut."""
    n, big = len(a), sum(a) + 1
    s, t = 2 * n, 2 * n + 1
    res = [{} for _ in range(t + 1)]

    def add(u, v, c):
        res[u][v], res[v][u] = c, 0

    verts = [v for v in range(n) if 1 <= rank[v] <= q]
    for v in verts:
        add(2 * v, 2 * v + 1, a[v])
        if rank[v] == 1:
            add(s, 2 * v, big)
        if rank[v] == q:
            add(2 * v + 1, t, big)
        else:
            for w in back[v]:
                if rank[w] == rank[v] + 1:
                    add(2 * v + 1, 2 * w, big)
    value = 0
    while True:
        prev = {s: s}
        queue = [s]
        for u in queue:
            for v, c in res[u].items():
                if c and v not in prev:
                    prev[v] = u
                    queue.append(v)
            if t in prev:
                break
        if t not in prev:
            break
        v, aug = t, big
        while v != s:
            aug = min(aug, res[prev[v]][v])
            v = prev[v]
        value += aug
        v = t
        while v != s:
            u = prev[v]
            res[u][v] -= aug
            res[v][u] += aug
            v = u
    cut = [v for v in verts if 2*v in prev and 2*v+1 not in prev]
    assert sum(a[v] for v in cut) == value
    used = [0] * n
    for v in verts:
        used[v] = res[2*v+1][2*v]
        assert 0 <= used[v] <= a[v]
    for k in range(1, q + 1):
        assert sum(used[v] for v in verts if rank[v] == k) == value
    return value, used


def ch_law(D, q, a, tight):
    back, dist, total = reverse(D), distances(D), sum(a)
    verts = range(len(D))
    excess = defect = bound = 0
    for r in verts:
        rank = [dist[v][r] for v in verts]
        assert all(rank[v] >= q for v in D[r])
        k = sum(a[v] for v in back[r])
        flow, used = ch_pack(back, rank, q, a)
        assert flow == k
        slack = total - a[r] - q*k
        assert slack >= 0
        bound += a[r] * slack
        for v in verts:
            if v == r:
                continue
            delta = min(rank[v], q)
            excess += a[r] * a[v] * (2*delta - q - 1)
            defect += a[r] * (a[v] - used[v]) * (2*delta - q - 1)
            if tight:
                assert rank[v] + dist[r][v] == q + 1 and used[v] == a[v]
        if tight:
            assert a[r] + q*sum(a[v] for v in D[r]) == total
    assert 0 <= excess == defect <= (q - 1) * bound
    assert (bound == 0) == tight


def ch_pillar22(q):
    """One root suffices by translation. Negation identifies the reverse."""
    d, g = 4*q, q+1
    L = q*d + 1
    n, deg = g*L, L+d-1

    def at(i, j):
        return (i % g)*L + j % L

    D = graph(n, ((i*L+t, v) for i in range(g) for t in range(L)
                  for v in ([at(i, t+j) for j in range(1, d+1)] +
                            [at(i+1, t+j) for j in range(1, L)])))
    back = reverse(D)
    for G in (D, back):
        assert len(set(G)) == n and all(len(row) == deg for row in G)
    value = Fraction(1 + q*deg, n)
    assert 1 - value == Fraction(q, n)
    # The least module containing each translated pair {0,v} is all of V.
    out, inc = ([sum(1 << j for j in row) for row in G] for G in (D, back))
    full = (1 << n) - 1
    for v in range(1, n):
        m, todo = 1 | (1 << v), 1 << v
        while todo and m != full:
            b = todo & -todo
            i = b.bit_length() - 1
            force = ((out[0] ^ out[i]) | (inc[0] ^ inc[i])) & ~m
            m |= force
            todo = (todo ^ b) | force
        assert m == full

    rank, queue = [n+1]*n, [0]
    rank[0] = 0
    for v in queue:
        for w in back[v]:
            if rank[w] > n:
                rank[w] = rank[v]+1
                queue.append(w)
    assert len(queue) == n and min(rank[v] for v in D[0]) == q
    used = {0}
    for j in range(1, deg+1):
        prev = 0
        for k in range(1, q+1):
            v = at(0, -(k-1)*d-j) if j <= d else at(-k, j-d-k+1)
            assert rank[v] == k and v in back[prev] and v not in used
            used.add(v)
            prev = v
    assert n-len(used) == q
    defect = sum(2*min(rank[v], q)-g for v in range(n) if v not in used)
    assert 0 <= sum(2*min(h, q)-g for h in rank[1:]) == defect <= (q-1)*q
    # The price of every row avoiding column 0 is at least one.
    alpha = Fraction(1, 2*q)
    beta = (1-alpha/q)/(L-1)
    price = [Fraction(0)] + [alpha/(L-1)]*(L-1) + [beta]*((q-1)*L)
    price += [Fraction(0)] + [(1-alpha)/d]*d + [Fraction(0)]*(L-d-1)
    assert len(price) == n and sum(price) < q
    assert all(sum(price[v] for v in row) >= 1 for row in D if 0 not in row)


def check_ch():
    for q in range(2, 8):
        base = interval(q, 2)
        ch_law(base, q, [1]*len(base), True)
        fibers = [cycle(q+1), base] + [graph(1, ())]*(len(base)-2)
        common = (q+1)*len(base)
        a = [common//len(H) for H in fibers for _ in H]
        ch_law(subst(base, fibers), q, a, True)
        ch_law(cycle(q+2), q, [1]*(q+2), False)
        # The chord strands atom 1 below root 2 in the reverse order.
        D = graph(q+2, [(i, (i+1) % (q+2)) for i in range(q+2)] + [(0, 2)])
        back = reverse(D)
        r = [row[2] for row in distances(D)]
        assert r[0] == r[1] == 1 and back[1] == {0}
        assert ch_pack(back, r, q, [1]*len(D))[0] == 1 < len(back[2])
        rho = check_free(D, q, True)
        for x in range(q+2):
            ball = [y for y in range(q+2) if rho[x][y] < q]
            assert col_acyclic(col_bits(induced(D, ball)), (1 << len(ball))-1)
            used, u = {x}, x
            for _ in range(q):
                assert used.isdisjoint(D[u])
                used.update(D[u])
                u = 2 if u == 0 else (u+1) % (q+2)
        ch_pillar22(q)
    print("Reverse chains, min cuts, weighted rigidity, chord and prime prices passed")

def ch_binary(q):
    g = q+1
    n = (1 << g) - 1
    step = [1 << i for i in range(g)]
    D = graph(n, ((i, (i+s) % n) for i in range(n) for s in step))
    assert all(step[(j+1) % g] in D[s] for j, s in enumerate(step))
    back = reverse(D)
    rank, todo = [n + 1] * n, [0]
    rank[0] = 0
    for u in todo:
        for v in back[u]:
            if rank[v] > n:
                rank[v] = rank[u] + 1
                todo.append(v)
    assert len(todo) == n and min(rank[v] for v in D[0]) == q
    used = {0}
    for j in range(g):
        x = 0
        for k in range(1, g):
            y = (x-step[(j+k-1) % g]) % n
            assert y in back[x] and y not in used and rank[y] == k
            used.add(y)
            x = y
    assert ch_pack(back, rank, q, [1]*n)[0] == g
    assert Fraction(1+q*g, n) <= 1


# A poset is a dictionary of strict lower sets, in a linear extension.
def geodesic(rho, r, k):
    V = sorted((v for v, h in enumerate(rho[r]) if h <= k and h < len(rho)),
               key=lambda v: rho[r][v])
    return {v: frozenset(x for x in V if x != v and rho[r][x]+rho[x][v] == rho[r][v])
            for v in V}


def mobius(P):
    mu = {}
    for v in P:
        mu[v, v] = 1
        for u in P[v]:
            mu[u, v] = -sum(mu.get((u, x), 0) for x in P[v])
    for v in P:
        for u in P[v]:
            assert 1 + sum(mu[x, v] for x in P[v] if x == u or u in P[x]) == 0
    return mu


def ideal_table(P):
    """Strict ideal flags by jump sizes, i.e. weak P-partitions."""
    V = list(P)
    lower = [sum(1 << j for j, x in enumerate(V) if x in P[v]) for v in V]
    flags = {0: {(): 1}}
    for s in range(1, 1 << len(P)):
        if any((s >> i) & 1 and mask & ~s for i, mask in enumerate(lower)):
            continue
        counts = collections.Counter()
        for t, ways in flags.items():
            if t & ~s == 0:
                for a, w in ways.items():
                    counts[a + ((s ^ t).bit_count(),)] += w
        flags[s] = counts
    return flags[(1 << len(P))-1]


def transfer(d, k, m):
    """Tight interval transfer with running maxima. Keep full color content."""
    def unit(c):
        return tuple(int(i == c) for i in range(m))

    table = collections.Counter({((i,)*d, unit(i)): 1 for i in range(m)})
    for _ in range(k):
        nxt = collections.Counter()
        for (L, a), count in table.items():
            for U in itertools.combinations_with_replacement(range(m), d):
                if any(x < y for x, y in zip(U, L)):
                    continue
                choices = [(z,) if z > max(L[j], U[j-1] if j else -1)
                            else range(L[j], z+1) for j, z in enumerate(U)]
                for colors in itertools.product(*choices):
                    b = tuple(c+colors.count(i) for i, c in enumerate(a))
                    nxt[U, b] += count
        table = nxt
    out = collections.Counter()
    for (_, a), w in table.items():
        out[a] += w
    return out


def content(P, m):
    flags = ideal_table(P)
    out = collections.Counter()
    for a, w in flags.items():
        for ix in itertools.combinations(range(m), len(a)):
            b = [0]*m
            for i, t in zip(ix, a):
                b[i] = t
            out[tuple(b)] += w
    assert sum(out.values()) == sum(w*math.comb(m, len(a)) for a, w in flags.items())
    return out


def verify_inflation(B, H, q, r, k):
    D = subst(B, H)
    rho = check_free(D, q)
    P = geodesic(rho, r, k)
    tags = [(i, x) for i, h in enumerate(H) for x in range(len(h))]
    i, x = tags[r]
    base = geodesic(distances(B), i, k)
    local = geodesic(distances(H[i]), x, k)
    assert set(P) == {v for v, (j, y) in enumerate(tags)
                      if (y in local if i == j else j in base)}
    for v, (j, y) in enumerate(tags):
        if v not in P:
            continue
        expected = {u for u, (l, z) in enumerate(tags)
                    if (l == i and z in local[y] if i == j else
                        u == r or (l != i and l in base[j]))}
        assert P[v] == expected
    mu = mobius(P)
    inside = mobius(local)

    def chains(a, b):
        if a == b:
            return 1
        if a not in base[b]:
            return 0
        return -1 - sum(len(H[j])*chains(a, j) for j in base[b] if a in base[j])

    for (u, v), value in mu.items():
        l, z = tags[u]
        j, y = tags[v]
        assert value == (inside[z, y] if j == i else chains(l, j))
    # Independent count using the range of each non-root fiber.
    m = 3
    J = [j for j in base if j != i]
    total = 0
    choices = tuple(itertools.combinations_with_replacement(range(m), 2))
    for c in range(m):
        anchored = sum(v for a, v in content(local, m).items() if a[c] and not any(a[:c]))
        for word in itertools.product(choices, repeat=len(J)):
            R = dict(zip(J, word))
            R[i] = (c, c)
            if all(R[l][1] <= R[j][0] for j in J for l in base[j]):
                factor = anchored
                for j in J:
                    size = R[j][1]-R[j][0]+1
                    h = len(H[j])
                    factor *= size**h - 2*(size-1)**h + max(0, size-2)**h
                total += factor
    assert sum(content(P, m).values()) == total


def global_inverse(rho):
    """All shortest factorizations, including non-strong graphs."""
    n = len(rho)
    mu = {}
    reachable = sorted((rho[u][v], u, v) for u in range(n) for v in range(n)
                       if rho[u][v] < n)
    for h, u, v in reachable:
        J = [x for x in range(n) if rho[u][x]+rho[x][v] == h]
        mu[u, v] = int(u == v)-sum(mu[u, x] for x in J if x != v)
        assert sum(mu[x, v] for x in J) == int(u == v)
    for r in range(n):
        local = mobius(geodesic(rho, r, n))
        assert all(mu[key] == val for key, val in local.items())


def check_component_order(q):
    # A diamond base. Internal nontrivial reachability, antichain and
    # strongly connected fibers give different endpoint factors.
    B = graph(4, [(0, 1), (0, 2), (1, 3), (2, 3)])
    H = [linear(2), empty_graph(3), cycle(q+1), linear(3)]
    D = subst(B, H)
    rho = check_free(D, q)
    n = len(D)
    classes = {frozenset(j for j in range(n) if max(rho[i][j], rho[j][i]) < n)
               for i in range(n)}
    reps = sorted(map(min, classes))
    assert sorted(map(len, classes)) == [1]*8+[q+1]
    P = {v: {u for u in reps if u != v and rho[u][v] < n} for v in reps}
    mu = mobius(P)
    owner = [i for i, child in enumerate(H) for _ in child]
    fiber = [[v for v in reps if owner[v] == i] for i in range(4)]
    inside = [mobius({v: P[v].intersection(F) for v in F}) for F in fiber]
    t = [sum(m.values()) for m in inside]
    assert t == [1, 3, 1, 1]
    for (u, v), value in mu.items():
        i, j = owner[u], owner[v]
        if i == j:
            assert value == inside[i][u, v]
        else:
            a = sum(inside[i].get((u, x), 0) for x in fiber[i])
            b = sum(inside[j].get((x, v), 0) for x in fiber[j])
            paths = -1 + (t[1]+t[2] if (i, j) == (0, 3) else 0)
            assert value == a*b*paths


def check_incidence():
    count = 0
    for q in range(2, 9):
        for d in range(1, 6):
            D = interval(q, d)
            rho = check_free(D, q, True)
            P = geodesic(rho, 0, q)
            assert len(P) == len(D)
            mu = mobius(P)
            for u, v in itertools.product(P, repeat=2):
                h = rho[0][v]-rho[0][u]
                t = h*d-v+u
                expected = (-1)**h * math.comb(t, h-1) if h > 0 and t >= 0 else int(u == v)
                assert mu.get((u, v), 0) == expected
                assert (u in P[v]) == (h > 0 and t >= 0)
            top = -sum(mu[0, v] for v in P)
            assert top == (-1)**(q+1)*math.comb(d-1, q)
            for k in range(1, q+1):
                if d*k <= 9 and d <= 4:
                    Q = geodesic(rho, 0, k)
                    for m in range(1, 4):
                        assert transfer(d, k, m) == content(Q, m)
                    count += 1
        B = cycle(q+1)
        cone = graph(q+2, arcs(B)+tuple((q+1, v) for v in range(q+1)))
        assert len(geodesic(check_free(cone, q), q+1, 1)) == q+2
        assert not col_acyclic(col_bits(cone), (1 << (q+2))-1)
        check_component_order(q)
        global_inverse(distances(cone))
        global_inverse(distances(interval(q, 2)))
        if 2*q+1 <= 11:
            H = [B] + [empty_graph(1)]*q
            global_inverse(distances(subst(B, H)))
            for r in (0, q+1, 2*q):
                verify_inflation(B, H, q, r, q)
    print("Incidence, Möbius and order polynomials:", count, "ball transfers plus substitutions")



# Primal and dual witnesses use probability normalization.
def saddle(D, q, x, y, value):
    assert len(x) == len(y) == len(D) and min(x+y) >= 0 and sum(x) == sum(y) == 1
    assert min(x[i]+q*sum(x[j] for j in row) for i, row in enumerate(D)) == value
    assert max(y[i]+q*sum(y[j] for j in row) for i, row in enumerate(reverse(D))) == value


def check_windows(D, q, e, f):
    N = q*e+1
    completed = [set(v for v, y in enumerate(f) if 1 <= (y-x) % N <= e) for x in f]
    assert all(row <= full for row, full in zip(D, completed))
    for root in range(len(D)):
        used, tail = {root}, root
        for _ in range(q):
            heads = completed[tail]
            if not heads:
                break
            assert not (heads & used)
            used.update(heads)
            tail = max(heads, key=lambda v: (f[v]-f[tail]) % N)


def check_games():
    A, B = col_witnesses()
    path = graph(3, [(0, 1), (1, 2)])
    assert col_table(reverse(A), True) == col_table(reverse(B), True) == col_table(A, True)
    for q in range(2, 10):
        g, h = q+1, Fraction(1, q)
        j = (1-h)*h
        covers = ((A, [0, 0, h, j, 1], [j, 0, h, 0, 1]),
                  (B, [0, 0, h, 0, 1], [0, h, 0, 0, 1]),
                  (reverse(A), [1, j, 0, h, 0], [1, 0, 0, h, j]))
        for C, x, y in covers:
            L = sum(x)
            saddle(C, q, [z/L for z in x], [z/L for z in y], 1/L)
        graphs, values = [], []
        for left, (right, x, y) in ((A, covers[1]), (reverse(B), covers[2])):
            H = subst(path, [left, linear(1), right])
            scale = 1/(sum(x)+h)
            X = [scale*z for z in [0]*5+[h]+x]
            Y = [scale*z for z in [h]+[0]*5+y]
            saddle(H, q, X, Y, scale)
            D = subst(cycle(g), [H]*g)
            check_free(D, q, True)
            value = (q+scale)/g
            saddle(D, q, [z/g for z in X]*g, [z/g for z in Y]*g, value)
            graphs.append(D)
            values.append(value)
            # A common nonzero target, with all images injective.
            e = 10*g+1
            order = list(range(11)) if left == A else [4, 3, 2, 1, 0, 5, 10, 9, 8, 7, 6]
            f = [(i//11)*(e-10) + order[i % 11] for i in range(len(D))]
            check_windows(D, q, e, f)
        assert 1 > values[0] > values[1]
        p = [11*((-i) % g)+j for i in range(g) for j in (6, 7, 8, 9, 10, 5, 0, 1, 2, 3, 4)]
        assert {(p[v], p[u]) for u, v in arcs(graphs[0])} == set(arcs(graphs[1]))
        for H in (linear(g), cycle(g)):
            D = subst(cycle(g), [H]*g)
            check_free(D, q, True)
            a = [Fraction(1, g)]*g if H == cycle(g) else [0]*(g-1)+[1]
            law = [Fraction(z, g) for z in a]*g
            saddle(D, q, law, law, 1)
            top = (g-1)*g*g + g*(g*(g-1)//2 if H == linear(g) else g-1)
            assert sum(u < v for u, v in arcs(D)) == top
            if H == linear(g):
                e = (g-1)*g+1
                spacing = e-g+1
                target = [(i//g)*spacing+i % g for i in range(g*g)]
                check_windows(D, q, e, target)
            else:
                assert not col_acyclic(col_bits(H), (1 << g)-1)
                assert all(v in D[0] for v in range(g, 2*g))
        for d in range(1, 5):
            D = interval(q, d)
            a = [Fraction(1, len(D))]*len(D)
            saddle(D, q, a, a, 1)
        ch_binary(q)
    print("Exact saddles, simultaneous blindness, converse and binary chains passed")


def components(n, edges):
    blocks = list(range(n))
    for i, j in edges:
        if blocks[i] != blocks[j]:
            blocks = [blocks[i] if z == blocks[j] else z for z in blocks]
    return len(set(blocks))


@functools.cache
def potts(n, edges):
    counts = collections.Counter()
    for F in hop_subsets(edges):
        counts[components(n, F), len(F)] += 1
    return counts


def at(poly, m, z):
    return sum(c*m**k*z**s for (k, s), c in poly.items())


def conflict(D, N, e):
    """Group labelings by their bad pairs with no sheet constraints yet."""
    E = arcs(D)
    out = collections.Counter()
    n = len(D)
    for tail in itertools.product(range(N), repeat=n-1):
        f = (0,)+tail
        out[tuple((i, j) for i, j in E if not 1 <= (f[j]-f[i]) % N <= e)] += N
    return out


def gain_dc(D, N, e):
    """Expand or impose one forbidden gain. Keep loops and repeated pairs."""
    bad = [a for a in range(N) if not 1 <= a <= e]

    @functools.cache
    def rec(n, constraints):
        if not constraints:
            return {(n, 0): N**n}
        (u, v, shift), *rest = constraints
        if u == v:
            p = rec(n, tuple(rest))
            if shift % N not in bad:
                return p
            out = collections.Counter(p)
            for (k, s), c in p.items():
                out[k, s+1] += c
            return out
        out = collections.Counter(rec(n, tuple(rest)))
        def ren(i):
            w = u if i == v else i
            return w - int(w > v)
        for a in bad:
            diff = (a-shift) % N
            smaller = tuple((ren(i), ren(j), (b+diff*((j == v)-(i == v))) % N)
                            for i, j, b in rest)
            for (k, s), c in rec(n-1, smaller).items():
                out[k, s+1] += c
        return out

    result = rec(len(D), tuple((i, j, 0) for i, j in arcs(D)))
    rec.cache_clear()
    return result


def orient_counts(n, E):
    weak = cyclic = 0
    for mask in range(1 << len(E)):
        O = tuple((j, i) if mask >> k & 1 else (i, j) for k, (i, j) in enumerate(E))
        R = distances(graph(n, O))
        cyclic += int(all(R[j][i] < n for i, j in O))
        if all(R[j][i] > n for i, j in O):
            weak += sum(all(w[i] <= w[j] for i, j in O)
                        for w in itertools.product(range(2), repeat=n))
    return weak, cyclic


def spin_trace(q, d, m, e, z):
    """Trace on length-d histories, evaluated by sparse integer multiplication."""
    colors = tuple(itertools.product(range(m), range(q*e+1)))
    states = tuple(itertools.product(colors, repeat=d))
    move = {}
    for a in states:
        move[a] = []
        for y in colors:
            k = sum(x[0] == y[0] and not 1 <= (y[1]-x[1]) % (q*e+1) <= e for x in a)
            if (1+z)**k:
                move[a].append((a[1:]+(y,), (1+z)**k))
    trace = 0
    for init in states:
        table = {init: 1}
        for _ in range(q*d+1):
            nxt = collections.Counter()
            for s, c in table.items():
                for t, h in move[s]:
                    nxt[t] += c*h
            table = nxt
        trace += table.get(init, 0)
    return trace


def spin_sub(B, H, q, e, m, z):
    colors = tuple(itertools.product(range(m), range(q*e+1)))

    def pair(x, y):
        return 1+z*int(x[0] == y[0] and not 1 <= (y[1]-x[1]) % (q*e+1) <= e)

    states = []
    for D in H:
        counts = collections.Counter()
        for w in itertools.product(colors, repeat=len(D)):
            counts[tuple(sorted(w))] += math.prod(pair(w[i], w[j]) for i, j in arcs(D))
        states.append(counts)
    return sum(math.prod(states[i][w] for i, w in enumerate(words)) *
               math.prod(pair(x, y) for i, j in arcs(B) for x in words[i] for y in words[j])
               for words in itertools.product(*states))


def hom_count(q, d, e):
    """Independent backtracking in the target. Fix the first image by translation."""
    D = interval(q, d)
    N = q*e+1
    w = [0]

    def visit():
        v = len(w)
        if v == len(D):
            return 1
        total = 0
        for step in range(1, e+1):
            y = (w[-1]+step) % N
            if all((v not in D[i] or 1 <= (y-x) % N <= e)
                   and (i not in D[v] or 1 <= (x-y) % N <= e) for i, x in enumerate(w)):
                w.append(y)
                total += visit()
                w.pop()
        return total
    return N*visit()


def check_reciprocity():
    tests = 0
    for q in range(2, 6):
        cases = [(cycle(q+1), 1, None)]
        if q+2 <= 5:
            H = [linear(2)] + [linear(1)]*q
            cases.append((subst(cycle(q+1), H), None, H))
        if 2*q+1 <= 5:
            cases.append((interval(q, 2), 2, None))
        for D, d, H in cases:
            n = len(D)
            for e in (0, 1):
                N = q*e+1
                P = collections.Counter()
                for E, mult in conflict(D, N, e).items():
                    p = potts(n, E)
                    for a, b in p.items():
                        P[a] += b*mult
                    weak, tc = orient_counts(n, E)
                    assert (-1)**n*at(p, -2, -1) == weak
                    assert (-1)**components(n, E)*at(p, -1, 1) == tc
                    assert (-1)**n*at(p, -1, -1) == hop_orient(n, E)
                assert P == gain_dc(D, N, e) == gain_dc(reverse(D), N, e)
                for z in (-1, 2):
                    rhs = (spin_trace(q, d, 2, e, z) if d else
                           spin_sub(cycle(q+1), H, q, e, 2, z))
                    assert rhs == at(P, 2, z)
                tests += 1
    for q in range(2, 7):
        for d in range(1, 4):
            n = q*d+1
            for e in range(1, d+3):
                expected = (q*e+1)*math.comb(e-d+n-1, n-1) if e >= d else 0
                assert hom_count(q, d, e) == expected
                if e < d:
                    continue
                for multiset in itertools.combinations_with_replacement(range(n), e-d):
                    s = [multiset.count(i) for i in range(n)]
                    a = [1+sum(s[(i+1+j*d) % n] for j in range(q)) for i in range(n)]
                    assert sum(a) == q*e+1
                    assert all(sum((a+a)[i:i+d]) == e-s[i] for i in range(n))
    print("Gain deletion and contraction, reciprocity, flows, transfers:", tests, "polynomials")
    print("Interval homomorphisms and inverse slack maps passed")


if __name__ == "__main__":
    check_hopf()
    check_colors()
    check_incidence()
    check_ch()
    check_games()
    check_reciprocity()
    print("All exact checks passed.")

