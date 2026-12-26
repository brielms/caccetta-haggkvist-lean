"""DATG 97. Deterministic exact checks. Run from the root with -B -W error."""
from fractions import Fraction as F
from itertools import permutations, combinations, product
from math import factorial
from pathlib import Path
import ast
import sys


def trace_family(q, kind):
    """The cyclic core, followed by the private sites in owner order."""
    g = q + 1
    sizes = [g] + ([3]*q if kind == 2 else [2, 4*g] + [1]*(q-2))
    if kind == 4:
        sizes = [g]+[2]*q
    cells, core = [], 0
    for m in sizes:
        cells.append(list(range(core, core + m)))
        core += m
    out = [set() for _ in range(core)]
    for i, cell in enumerate(cells):
        nxt = cells[(i+1) % g]
        for j, a in enumerate(cell):
            out[a].update(nxt)
            if not i:
                out[a].add(cell[(j+1) % g])
            if len(cell) > 1:
                out[a].add(len(out))
                out.append(set(nxt) | set(cells[(i+2) % g]))
    return cells, out


def trace_structure(q, out):
    """Check distances and the least module containing each pair."""
    n = len(out)
    full = (1 << n) - 1
    preds = [{i for i, row in enumerate(out) if j in row} for j in range(n)]
    deg, ind = list(map(len, out)), list(map(len, preds))
    assert len(set(deg)) > 1 and len(set(ind)) > 1 and deg != ind
    assert 1 + q*max(ind) > n
    for root in range(n):
        front = seen = {root}
        for level in range(1, n+1):
            nxt = set().union(*(out[i] for i in front))
            assert level > q or root not in nxt
            front, seen = nxt - seen, seen | nxt
            if not front:
                break
        assert len(seen) == n
    rows = [sum(1 << j for j in row) for row in out]
    cols = [sum(1 << j for j in row) for row in preds]
    for i in range(n):
        for j in range(i):
            have = (1 << i) | (1 << j)
            todo = 1 << j
            while todo and have != full:
                bit = todo & -todo
                k = bit.bit_length() - 1
                new = ((rows[i] ^ rows[k]) | (cols[i] ^ cols[k])) & ~have
                have |= new
                todo = (todo ^ bit) | new
            assert have == full
    return preds


def trace_check(q, kind):
    from fractions import Fraction as F
    from itertools import combinations
    from math import lcm
    cells, out = trace_family(q, kind)
    preds = trace_structure(q, out)
    n, g = len(out), q+1
    core = sum(map(len, cells))
    c = [F(1)] + [F(1, len(cell)) for cell in cells[1:]]

    def solve(step):
        def propagate(seed):
            u = [seed] + [F(0)]*(g-1)
            for i in range(g):
                j = (step*i) % g
                u[(j+step) % g] = (1-c[j]*u[j])/q
            return u
        a = propagate(F(0))[0]
        t = propagate(a/(1+a-propagate(F(1))[0]))
        assert all(F(q-1, q*q) < z < F(1, q) for z in t)
        return [s/len(cell) for s, cell in zip(t, cells) for _ in cell] + [F(0)]*(n-core)

    x, y = solve(1), solve(-1)
    assert sum(x) == sum(y) > 1
    for i in range(n):
        row = x[i] + q*sum(x[j] for j in out[i])
        col = y[i] + q*sum(y[j] for j in preds[i])
        if i < core:
            assert row == col == 1
        else:
            assert row > 1 > col
    d = lcm(*(z.denominator for z in y))
    b = [int(d*z) for z in y]
    assert all(F(w, d) == z for w, z in zip(b, y))
    assert all((w-d) % q == 0 for w in b[:core])
    r = ((1-core)*d-1) % q + 1
    assert (d-sum(b)-r) % q == 0

    def load(T):
        common = set.intersection(*(preds[j] for j in T))
        return sum(b[j] for j in T) + q*sum(b[i] for i in common)

    # Compare direct compressed powers on a nonconstant matrix with the two expansions.
    U = sorted(set(cells[0][:2]+cells[1][:3]+cells[2][:3]+[core]))
    h = [[1+(i+j+i*j) % 5 if i != j else 0 for j in U] for i in U]

    def power_trace(S, k):
        I = [j for j, a in enumerate(U) if a in S]
        block = [[h[i][j] for j in I] for i in I]
        p = block
        for _ in range(k-1):
            p = [[sum(a*z for a, z in zip(row, col))
                  for col in zip(*block)] for row in p]
        return sum(row[i] for i, row in enumerate(p))

    for k in (2, 3):
        top = max(map(load, combinations(range(n), k)))
        if kind != 4:
            assert top > d-r
        assert top != sum(b)
        assert (top < sum(b)) == (k == (3 if kind == 4 else kind))
        if (kind, k) in ((2, 3), (4, 2)):
            assert all(len(cell) == k for cell in cells[1:])
        lhs = sum(b[i]*(power_trace(set(U)-{i}, k)-q*power_trace(out[i], k))
                  for i in range(core))
        rhs = 0
        for J in combinations(range(len(U)), k):
            product = 1
            for j in range(k):
                product *= h[J[j]][J[(j+1) % k]]
            rhs += (2 if k == 2 else 6)*(sum(b)-load([U[j] for j in J]))*product
        assert lhs == rhs
    pi = [F(1, g*len(cell)) for cell in cells for _ in cell] + [F(0)]*(n-core)
    assert max(pi[i]+q*sum(pi[j] for j in preds[i]) for i in range(n)) == 1
    for cell in cells:
        both = set.intersection(*(preds[j] for j in cell))
        assert sum(pi[j] for j in cell)+q*sum(pi[i] for i in both) == 1
    for j in range(core, n):
        i, = preds[j]
        assert 1 - sum(pi[k] for k in out[i]) >= q*pi[i]
    return n, F(d, sum(b))


def verify_criteria():
    from math import comb
    pairs = triples = 0
    for q in range(2, 8):
        g = q+1
        for k in (2, 3):
            n, value = trace_check(q, k)
            assert 0 < value < 1 and n == (8*q+2 if k == 2 else 11*g+1)
            pairs += comb(n, 2)
            triples += comb(n, 3)
            cycle = [{(i+1) % g} for i in range(g)]
            assert is_free(cycle, q) and solve_one(cycle) == [1]*g
            assert all(len(set.intersection(*({(j-1) % g} for j in T))) == 0
                       for T in combinations(range(g), k))
            assert g >= k > g-q  # cyclic equality, d=g, r=q, K_k=k
        n, value = trace_check(q, 4)
        assert 0 < value < 1 and n == 6*q+2
        pairs += comb(n, 2)
        triples += comb(n, 3)
    print("hollow powers: 18 primes and 6 equality cycles,", pairs, triples, "pair/triple tests")


def cycle_orders():
    tested = kept = 0
    for k in range(3, 10):
        for tail in permutations(range(1, k)):
            tested += 1
            seq = (0,) + tail
            wind = sum(a > b for a, b in zip(seq, seq[1:]+(0,)))
            if wind < 2:
                continue
            if any(a < d < c < b or b < a < d < c or c < b < a < d or d < c < b < a
                   for a, b, c, d in combinations(seq, 4)):
                continue
            starts = [x for j, x in enumerate(seq) if x != (seq[j-1]+1) % k]
            if wind == 2:
                ordered = sorted(starts)
                assert len(starts) % 2
                for j, x in enumerate(starts):
                    assert starts[(j+1) % len(starts)] == ordered[(ordered.index(x)+2) % len(starts)]
                continue
            kept += 1
            m = 2*wind-1
            assert len(starts) == m
            ordered = sorted(starts)
            for j, x in enumerate(starts):
                assert starts[(j+2) % m] == ordered[(ordered.index(x)+1) % m]
    assert (tested, kept) == (46232, 256)
    print("cyclic orders:", tested, "including", kept, "admissible at winding >= 3")


def solve_one(out):
    n = len(out)
    a = [[F(j in row) for j in range(n)]+[F(1)] for row in out]
    for j in range(n):
        h = next((i for i in range(j, n) if a[i][j]), None)
        if h is None:
            return None
        a[h], a[j] = a[j], a[h]
        a[j] = [v/a[j][j] for v in a[j]]
        for i in range(n):
            if i != j and a[i][j]:
                a[i] = [x-a[i][j]*y for x, y in zip(a[i], a[j])]
    return [r[-1] for r in a]


def is_free(out, q):
    for i, row in enumerate(out):
        reach = row
        for t in range(q):
            if i in reach:
                return False
            if t+1 < q:
                reach = set().union(*(out[j] for j in reach))
    return True


def rim_test(out, g):
    n = len(out)
    assert n == 2*g-1
    rim = {i for i in range(n) if len(out[i]) == 2}
    assert len(rim) == g
    outside = set(range(n))-rim
    y, = set.intersection(*(out[i] for i in rim))
    assert y in outside
    v = next(iter(rim))
    seen = set()
    for _ in range(g):
        seen.add(v)
        v, = out[v]-{y}
    assert seen == rim
    seen.clear()
    for _ in range(g-2):
        seen.add(y)
        y, = out[y]
    assert seen | {y} == outside and out[y] == rim


def minimal_covers():
    totals = [0, 0, 0]
    for n in range(4, 10):
        g = n//2+1
        out = [{(i+1) % n} for i in range(n)]
        options = [(i, (i+d) % n) for i in range(1, n)
                   for d in range(1, n-g+1) if (i+d) % n]
        def extend(start, tails, heads):
            totals[0] += 1
            if tails == heads:
                totals[1] += 1
                sol = solve_one(out)
                assert sol is not None
                if min(sol) > 0 and sum(sol) < g:
                    totals[2] += 1
                    rim_test(out, g)
            for t in range(start, len(options)):
                i, j = options[t]
                v = (j+1) % n
                level = {v}
                for _ in range(g-2):
                    level = set().union(*(out[r] for r in level))
                    if i in level:
                        break
                else:
                    out[i].add(v)
                    extend(t+1, tails | (1 << i), heads | (1 << j))
                    out[i].remove(v)
        extend(0, 0, 0)
    assert totals == [232677, 216, 6]
    print("Hamiltonian cover audit (free, balanced supports, deficient):", *totals)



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
    err = F(n*rad**(order+1), factorial(order+1)*8**(order+1)) / (1-F(rad, 8*(order+2)))
    assert mid > err
    return mid-err, mid+err


def trace_tables():
    for size, variant in product(range(4, 7), range(4)):
        a = template(size, variant)
        assert all(a[i][j] != (0, 0) for i in range(size) for j in range(i))
        t = [enclosure(a, [j for j in range(size) if mask >> j & 1])
             for mask in range(1 << size)]
        assert t[5][0]+t[6][0]-t[7][1]-t[4][1] > F(1, 1000)
        for i in range(size):
            for j in range(i):
                assert t[(1 << i)+(1 << j)][0] > t[1 << i][1]+t[1 << j][1]
        if variant >= 2:
            assert a[3][1] == (0, 2) and a[3][0] == (2, 0)
        yield size, variant, t

def strike():
    models = list(trace_tables())
    count = [0, 0]
    hard = [0, 0]
    allfills = [0, 0]
    for q, kind in product(range(2, 8), (2, 3)):
        cells, out = trace_family(q, kind)
        n = len(out)
        core = sum(map(len, cells))
        def orbit(seed):
            mass = [seed]
            for i, cell in enumerate(cells):
                coeff = F(1) if i == 0 else F(1, len(cell))
                mass.append((1-coeff*mass[-1])/q)
            return mass
        a = orbit(F(0))[-1]
        seq = orbit(a/(1+a-orbit(F(1))[-1]))
        assert seq[-1] == seq[0]
        opt = [u/len(c) for u, c in zip(seq, cells) for _ in c]
        profiles = [[F(1)]*n, opt+[min(opt)/8]*(n-core)]
        from math import lcm
        u = lcm(*map(len, cells))
        pi = [u//len(c) for c in cells for _ in c]+[0]*(n-core)
        assert all(pi[j]+q*sum(pi[i] for i in range(n) if j in out[i]) <= sum(pi)
                   for j in range(n))
        pool = cells[0][:3]+cells[1][:2]+[cells[2][0]]
        pools = [pool, pool[1:]+[core], [pool[0], pool[3], pool[1], pool[4], core, core+1]]
        for order in pools:
            for step in range(6):
                arr = order[step:]+order[:step]
                for size in (4, 5, 6):
                    sites = arr[:size]
                    full = (1 << size)-1
                    one = [0]*n
                    for j, v in enumerate(sites):
                        one[v] = 1 << j
                    pair = [(sum(one[j] for j in row), full ^ one[i])
                            for i, row in enumerate(out)]
                    for profile in profiles:
                        diag = [F(0) if one[i] else profile[i] for i in range(n)]
                        total = sum(diag)
                        slopes = [q*sum(diag[j] for j in row)+diag[i]-total
                                  for i, row in enumerate(out)]
                        for r, variant, table in models:
                            if r != size:
                                continue
                            field = int(variant >= 2)
                            count[field] += 1
                            if profile is profiles[0]:
                                cert = sum(p*(q*table[o][1]-table[c][0])
                                           for p, (o, c) in zip(pi, pair) if p)
                                allfills[field] += int(cert <= 0)
                            lower = F(0)
                            upper = None
                            for b, (o, c) in zip(slopes, pair):
                                s = q*table[o][1]-table[c][0]
                                if b > 0:
                                    lower = max(lower, -s/b)
                                elif b < 0:
                                    bound = -s/b
                                    upper = bound if upper is None else min(upper, bound)
                                elif s <= 0:
                                    upper = F(0)
                            assert upper is not None and upper <= lower
                            hard[field] += int(upper > 0)
    assert allfills == [1296, 1296] and count == [2592, 2592] and hard == [320, 315]
    print("free exterior diagonal certificates:", *allfills)
    print("dense-block rays (real, complex):", *count, "with positive upper endpoint:", *hard)



def boundary_graph(q):
    g = q+1
    out = [{(i+1) % g, g} for i in range(g)]
    out += [{i+1} for i in range(g, 2*g-2)]+[set(range(g)), {g+1}]
    for i in range(1, g):
        out[i].add(2*g-1)
    return out


def boundary_search():
    from math import lcm
    # Also use a common integer denominator for the order-40 trace enclosures.
    models = []
    for size, variant, table in trace_tables():
        d = lcm(*(z.denominator for entry in table for z in entry))
        tab = [(int(lo*d), int(hi*d)) for lo, hi in table]
        assert all((F(a, d), F(b, d)) == ab for (a, b), ab in zip(tab, table))
        models.append((size, variant, tab))
    counts = [0]*3
    for q in range(2, 8):
        g = q+1
        out = boundary_graph(q)
        n = len(out)
        assert n == 2*g and is_free(out, q)
        cols = trace_structure(q, out)
        if q == 2:
            law = [1, 1, 0, 0, 0, 2]
            pack = [[0]*n for _ in out]
            pack[-1][0] = 2
            pack[0][1] = pack[1][1] = 1
            for h in range(n):
                pack[h][-1] = law[h]
                assert all(not pack[h][i] or h not in out[i] for i in range(n))
                assert all(sum(pack[h][i] for i in cols[j]) <= law[h] for j in range(n))
            assert list(map(sum, zip(*pack))) == [q*z for z in law]
        pi = [1]*g + [g]*q + [0]
        price = [2*a for a in pi]
        price[g] = price[-1] = g
        for j in range(n):
            assert pi[j]+q*sum(pi[i] for i in cols[j]) <= sum(pi)
            c = price[j]+q*sum(price[i] for i in cols[j])
            assert c <= sum(price) and (c < sum(price)) == (j in (g, n-1))
        for size in (4, 5, 6):
            full = (1 << size)-1
            tables = [a for t, _, a in models if t == size]
            # Search the central block. At the first cutoff also use all sites.
            sites = list(range(n)) if q == 2 else list(range(g+1))+[n-1]
            for a in permutations(sites, size):
                masks = [0]*n
                for k, j in enumerate(a):
                    masks[j] = 1 << k
                demands = [(pi[i], sum(masks[j] for j in row), full ^ masks[i])
                           for i, row in enumerate(out) if pi[i]]
                for tab in tables:
                    assert sum(p*(q*tab[o][1]-tab[c][0]) for p, o, c in demands) < 0
                    counts[size-4] += 1
    assert counts == [45216, 224160, 953280]
    print("first open order, arbitrary exterior diagonal, by block size:", *counts)


def phase_tests():
    checks = 0
    for size in range(3, 11):
        values = []
        for z in [(-3, 0), (0, 3), (3, 0)]:
            a = [[(0, 0)]*size for _ in range(size)]
            for i in range(size-1):
                a[i][i+1] = a[i+1][i] = (1+i % 3, 0)
            a[0][-1] = z
            a[-1][0] = (z[0], -z[1])
            values.append([enclosure(a, [j for j in range(size) if j != i])
                           for i in range(-1, size)])
        assert values[0][1:] == values[1][1:] == values[2][1:]
        for a, b in zip(values, values[1:]):
            assert a[0][1] < b[0][0]
        checks += 1
    print("phase cycle lengths:", checks)


def closure_checks():
    decorations = layers = 0
    for q in range(2, 12):
        g = q+1
        for selected in ({0}, set(range(0, g-1, 2))):
            cells = []
            n = 0
            for j in range(g):
                r = g if j in selected else 1
                cells.append(list(range(n, n+r)))
                n += r
            out = [set() for _ in range(n)]
            w = [0]*n
            for j, cell in enumerate(cells):
                for k, v in enumerate(cell):
                    w[v] = g//len(cell)
                    out[v].update(cells[(j+1) % g])
                    if j in selected:
                        out[v].add(cell[(k+1) % g])
            assert is_free(out, q)
            assert all(w[i]+q*sum(w[v] for v in row) == sum(w)
                       for i, row in enumerate(out))
            if len(selected) == 1:
                rim_test(out, g)
                price = [1]*g+[g-1]+[g]*(q-1)
                assert all(sum(price[v] for v in row) == g for row in out)
                assert sum(price) == g*g-1
            decorations += 1
        # Independent cyclic layers with matchings removed, girth G.
        for b in range(2, 6):
            G = b*(q//b+1)
            out = [{((i//3+1) % G)*3+j for j in range(3) if j != i % 3}
                   for i in range(3*G)]
            assert is_free(out, G-1) and not is_free(out, G)
            # Weights 1/3 per tail have total G and load 2/3.
            for h in range(len(out)):
                keep = [row for row in out if h not in row]
                assert len(keep) >= 3*(G-1)
                assert all(sum(j in row for row in keep) <= 3 for j in range(len(out)))
            layers += 1
    print("decorated constructions, periodic deletions:", decorations, layers)


if __name__ == "__main__":
    assert sys.flags.dont_write_bytecode
    path = Path(__file__).resolve()
    assert not (path.parent / "__pycache__").exists()
    tree = ast.parse(path.read_text(encoding="utf-8"))
    assert all(type(node.value) in (str, int, bool, type(None))
               for node in ast.walk(tree) if isinstance(node, ast.Constant))
    cycle_orders()
    minimal_covers()
    verify_criteria()
    closure_checks()
    strike()
    phase_tests()
    boundary_search()
    assert not (path.parent / "__pycache__").exists()
    print("All exact DATG 97 checks passed.")
