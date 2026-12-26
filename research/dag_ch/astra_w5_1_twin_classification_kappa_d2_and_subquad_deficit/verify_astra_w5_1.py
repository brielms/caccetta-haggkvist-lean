"""Exact, deterministic, solver-free regression checks for Wave 5 slot 1."""
import sys
from fractions import Fraction
from itertools import combinations
from resource import RUSAGE_SELF, getrusage

if not __debug__ or not sys.dont_write_bytecode:
    raise RuntimeError("Enable assertions and run with -B")


def step(g, vertices):
    return {v for u in vertices for v in g[u]}


def ball(g, vertices, radius):
    for _ in range(radius):
        vertices = vertices | step(g, vertices)
    return vertices


def transpose(g):
    rev = [set() for _ in g]
    for u, row in enumerate(g):
        for v in row:
            rev[v].add(u)
    return rev


def circle(n, d):
    return [{(i+j) % n for j in range(1, d+1)} for i in range(n)]


def free(g, q):
    return all(i not in ball(g, row, q-1) for i, row in enumerate(g))


def strong(g, deleted):
    live = set(range(len(g))) - deleted
    for graph in (g, transpose(g)):
        seen = {min(live)}
        while True:
            new = step(graph, seen) & (live - seen)
            if not new:
                break
            seen |= new
        if seen != live:
            return False
    return True


def stationary_test(g, q, mass):
    """Scale the probability by its common denominator. Allow slack in order."""
    d, n = len(g[0]), len(g)
    rev = transpose(g)
    assert all(d*mass[x] == sum(mass[y] for y in rev[x]) for x in range(n))
    walks = [set() for _ in g], [set() for _ in g]
    for x in range(n):
        layer = {x}
        for j in range(1, q+1):
            layer = step(g, layer)
            assert x not in layer
            walks[j % 2][x].update(layer)
    even, odd = walks
    returns = sum(mass[x]*mass[y] for x in range(n) for y in even[x] if x in odd[y])
    sigma = sum(v*v for v in mass)
    surplus = sum(mass)**2 + returns - (1+q*d)*sigma
    for rows in (g, rev):
        twins = sum(mass[x]*mass[y] for x, y in combinations(range(n), 2)
                    if rows[x] == rows[y])
        assert 3*surplus >= (d-1)*sigma + 4*twins


def nonsingular_test(g):
    """Direct elimination in a prime field for the matrix in (5)."""
    n, prime = len(g), 1000003
    rows = [[int(i == j)+2*int(j in g[i])+int(i in g[j])
             for j in range(n)] for i in range(n)]
    for j in range(n):
        pivot = next(i for i in range(j, n) if rows[i][j])
        rows[j], rows[pivot] = rows[pivot], rows[j]
        inverse = pow(rows[j][j], -1, prime)
        for i in range(j+1, n):
            mult = rows[i][j]*inverse % prime
            if mult:
                for k in range(j, n):
                    rows[i][k] = (rows[i][k] - mult*rows[j][k]) % prime
        assert all(rows[i][j] == 0 for i in range(j+1, n))


def small_blocks():
    """Check the terminal set rules on all labelled orders four and five."""
    count = closed = 0
    for n in (4, 5):
        pairs = list(combinations(range(n), 2))
        for code in range(3**len(pairs)):
            g = [set() for _ in range(n)]
            for i, j in pairs:
                code, digit = divmod(code, 3)
                if digit:
                    u, v = (i, j) if digit == 1 else (j, i)
                    g[u].add(v)
            if not free(g, 3):
                continue
            count += 1
            assert any(len(step(g, row)-row) >= len(row) for row in g)
            rev = transpose(g)
            r = [len(row) for row in g]
            missing = [n-1-r[i]-len(rev[i]) for i in range(n)]
            if min(r) == 0 or max(missing) > 2:
                continue
            assert min(r) <= 2
            small = {i for i in range(n) if r[i] <= 2}
            for i in range(n):
                assert r[i]+missing[i] >= 2
                if r[i]+missing[i] == 2:
                    assert r[i] == missing[i] == 1
                    assert all(r[v] == 1 for v in g[i])
                if r[i]+missing[i] <= 3:
                    assert g[i] <= small
            if n == 4:
                assert all(r[i] == len(rev[i]) == 1 for i in range(n))
            closed += 1
    print("Triangle-free blocks and positive-minimum blocks with at most two nonneighbors", count, closed)


def descent_tests():
    """Recompute the bounds in (*) and the budgets for removing four vertices."""
    cases = 0
    for degree in range(6, 81):
        for alpha, slack in ((0, 0), (1, 0), (0, 1)):
            # slack=1 models the second descent, after the initial 3,4,4 removal.
            for d in range(5, degree-3*slack+1):
                n = [d+alpha, d-1, d-1-slack]
                removed = [degree-d, degree-d+slack, degree-d+slack]
                middle = 3-alpha-slack
                assert sum(n)+sum(removed)+middle == 3*degree+1
                h0 = [degree-removed[i]-(middle if i == 2 else 0) for i in range(3)]
                # Subtract the maximum possible contribution from discarded
                # predecessors, then from the old middle vertices.
                eta0 = [degree-(n[i]-1)-removed[i-1]-(middle if i == 0 else 0)
                        for i in range(3)]
                assert eta0 == [-2, 2, 2]
                # Cross arc i -> i+1. Predecessors and targets in i-1 are disjoint.
                assert [n[i-1]-h0[(i+1) % 3] for i in range(3)] == [-1, 3, -1]
                # Maximum number missed after removing the first two cycles.
                assert [removed[i]+n[(i+1) % 3]+(middle if i == 2 else 4)
                        -(degree-1) for i in range(3)] == [4, 4, 4]
                assert [h0[0]-1, h0[1]-1, h0[2]-1] == [n[1], n[2], n[0]-4]
                cases += 1
    print("Remainder size and cross-arc calculations", cases)


def growth_tests():
    """Scalar inequalities in (F), and internal step choices modulo 2q+1."""
    count = 0
    for q in range(3, 101):
        m = 2*q+1
        allowed = []
        for r in range(2, m):
            # For a fixed number of r-steps, append the least number of ones.
            if all(b+(-b*r) % m > q for b in range(1, q+1)):
                allowed.append(r)
        assert allowed == [2, q+1]
        for t in range(1, q-2):
            d = q-2-t
            for degree in (3, 4, 5, 8, 15, 47, 101, 1009):
                lower = d*degree+2-d+2*t+4
                if 2*lower <= (d+t+1)*degree+3:
                    assert d <= t and lower > d*degree+d
                count += 1
    print("Growth comparisons and moduli", count, 98)



def product_tests():
    count = 0
    for q in range(3, 10):
        h = 2*q+1
        for t in range(1, 4):
            k, r = h*t, q*t+1
            blocks = [set(range(i*h, (i+1)*h)) for i in range(r)]
            g = []
            for i, row in enumerate(circle(r, t)):
                targets = set().union(*(blocks[j] for j in row))
                for inner in circle(h, 2):
                    g.append(targets | {i*h+j for j in inner})
            assert len(g) == q*(k+2)+1 and free(g, q)
            for graph in g, transpose(g):
                assert all(len(row) == k+2 for row in graph)
                assert len({frozenset(row) for row in graph}) == len(g)
            if q == 3:
                nonsingular_test(g)
            deleted = step(g, blocks[0]) - blocks[0]
            assert len(deleted) == k and not strong(g, deleted)
            assert strong(g, deleted - {min(deleted)})
            orbit = [blocks[(t*i) % r] for i in range(r)]
            rows = [step(g, b) - b for b in orbit]
            for i, b in enumerate(orbit):
                assert len(rows[i]) == k
                assert step(g, rows[i]) - rows[i] == rows[(i+1) % r]
                assert set().union(b, *(rows[(i+j) % r] for j in range(q))) == set(range(r*h))
                assert rows[(i+q) % r] == (rows[i] - orbit[(i+1) % r]) | b
            count += 1
    print("Degree-two products and orbit partitions", count)


def core_row(q, k, z):
    m, h = q*k+1, q//2
    weights = {(z+j*k) % m: q+2*j for j in range(-h, h) if q+2*j}
    if q % 2:
        weights[(z+h*k) % m] = q-1
    assert sum(weights.values()) == q*(q-1)
    return weights


def gap_lift(a, m):
    gap, start = max(((v-u) % m, v) for u, v in zip(a[-1:]+a[:-1], a))
    return start, start+m-gap


def exterior_row(a, e, q, k):
    """Return unnormalized integer masses. a and e are sorted tuples."""
    m = q*k+1
    if e:
        left = next(l for l in e if all((v-l) % m < k for v in e))
        width = max((v-left) % m for v in e)
        assert all(width < (v-left) % m <= 2*k for v in a)
        if q >= 5:
            z = next(v for v in a if (v+k) % m in a)
            assert all(1 <= (z-v) % m <= k for v in e)
            return core_row(q, k, z)
        p = left - int(width < k-1)
        a0, a1 = sorted(a, key=lambda v: (v-left) % m)[::len(a)-1]
        return {p % m: 1, a0: 6-q, a1: q-1}
    if q >= 5:
        return empty_large(a, q, k)
    lo, hi = gap_lift(a, m)
    if q == 3:
        if hi-lo < 2*k:
            return {(lo-1) % m: 1, lo: 3, hi % m: 2}
        return empty_three(a, k)
    if hi-lo == k:
        return core_row(4, k, lo)
    u, v = next((u, v) for u, v in combinations(a, 2) if k < v-u < m-k)
    return {u: 1, v: 1}


def check_matrix(q, k, patterns, extra=()):
    """Rebuild every raw mask entry from the arcs and multiply Q by I+qA."""
    m = q*k+1
    g = circle(m, k) + [set(a) for a, _ in patterns]
    rows = [core_row(q, k, z) for z in range(m)]
    for x, (a, e) in enumerate(patterns, m):
        assert len(a) >= k+1 and len(e) <= k
        rows.append(exterior_row(tuple(sorted(a)), tuple(sorted(e)), q, k))
        for i in e:
            g[i].add(x)
    for i, j in extra:
        g[m+i].add(m+j)
    assert free(g, q)
    rev = transpose(g)
    mask, hits, den = [], [], []
    for i, row in enumerate(rows):
        assert row and min(row.values()) > 0 and min(row) >= 0 and max(row) < m
        den.append(sum(row.values()))
        w = [0]*len(g)
        for u, mass in row.items():
            w[u] += mass
            for j in g[u]:
                w[j] += q*mass
        hits.append(w)
        mask.append(ball(g, {i}, (q+1)//2) | ball(rev, {i}, q//2)
                    | step(rev, g[i]) | step(g, rev[i]))
    for i in range(len(g)):
        for j in range(i+1):
            budget = int(j in mask[i])+int(i in mask[j])
            value = hits[i][j]*den[j]+hits[j][i]*den[i]
            assert value <= budget*den[i]*den[j], (q, k, patterns, i, j)
            if i < m:
                assert value == 2*den[i]*den[j]


def local_patterns(q, k):
    """All nonempty entrances up to rotation, including all exit supersets."""
    for bits in range(1, 1 << k, 2):
        e = tuple(i for i in range(k) if bits >> i & 1)
        for size in range(k+1, 2*k-max(e)+1):
            for a in combinations(range(max(e)+1, 2*k+1), size):
                yield a, e


def pair_tests():
    count = singles = 0
    for q in range(3, 12):
        for k in range(1, 4):
            m, h = q*k+1, q//2
            patterns = list(local_patterns(q, k))
            # Include every empty-entrance row in the old interval branch at 3.
            if q == 3:
                patterns += [(a, ()) for a, e in patterns if e == (0,)]
            prepared = []
            for a, e in patterns:
                check_matrix(q, k, [(a, e)])
                row = exterior_row(a, e, q, k)
                # Paths x -> a ... e_y -> y. Count only paths through the core.
                full = {(u+j) % m for u in a for j in range((h-2)*k+1)}
                half = {(u+j) % m for u in a for j in range(((q+1)//2-2)*k+1)}
                prepared.append((set(a), set(e), row, sum(row.values()), full, half))
                singles += 1
            for a, e, x, dx, fx, hx in prepared:
                for b, f, y, dy, fy, hy in prepared:
                    for s in range(m):
                        fb = {(u+s) % m for u in f}
                        ea = {(u-s) % m for u in e}
                        budget = 2 if (a & {(u+s) % m for u in b} or e & fb or
                                       fx & fb or fy & ea) else int(bool(hx & fb))+int(bool(hy & ea))
                        num = sum(x.get(u, 0) for u in fb)*dy + sum(y.get(u, 0) for u in ea)*dx
                        assert q*num <= budget*dx*dy, (q, k, a, e, b, f, s)
                        count += 1
    print("Single matrices and ordered rotated pairs", singles, count)


def whole_graph_tests():
    count = 0
    for q in range(3, 15):
        for k in range(1, 6):
            m = q*k+1
            near = (set(range(k, 2*k+1)), set(range(k)))
            far = ({(i+2*k) % m for i in range(k, 2*k+1)},
                   {(i+2*k) % m for i in range(k)})
            spread = ({(i*m)//(k+1) for i in range(k+1)}, set())
            group = [near, near, (set(range(1, 2*k+1)), {0}), spread]
            check_matrix(q, k, group, [(3, 0), (3, 2), (0, 1)])
            check_matrix(q, k, [near, spread])
            # Two different entrance windows can form short returns. Test them
            # separately with an arbitrary directed exterior cycle of sources.
            check_matrix(q, k, [far]+[spread]*(q+1),
                         [(1+i, 1+(i+1) % (q+1)) for i in range(q+1)])
            count += 3
    print("Multi-exterior matrices", count)


def empty_three(a, k):
    """Integer masses for a dispersed exit set at q=3. Normalize by their sum."""
    m = 3 * k + 1
    exits = set(a)

    def good(start, end):
        return sum(i % m not in exits for i in range(end + 1, start + 2 * k + 1)) <= k

    for start in a:
        if good(start, start):
            for end in range(start + k + 1, start + 2 * k + 1):
                if end % m in exits:
                    return {start: 2, end % m: 1}
            end = start + 2 * k + 1
            assert end % m in exits and good(end, end)
            return {start: 1, end % m: 1}

    def advance(start):
        return next(t for t in range(start + 1, start + 2 * k + 1)
                    if t % m in exits and good(start, t))

    for start in a:
        middle = advance(start)
        end = advance(middle)
        if advance(end) > start + m:
            continue
        if end - start <= k:
            end = next(t for t in range(start + k + 1, start + 2 * k + 2)
                       if t % m in exits)
        assert max(middle - start, end - middle, start + m - end) <= 2 * k
        assert good(start, middle) and good(middle, end) and good(end, start + m)
        return {start: 1, middle % m: 1, end % m: 1}
    raise AssertionError("no good triple")


def empty_large(a, q, k):
    """Integer masses for q >= 5. Normalize by their sum."""
    h, m = q // 2, q * k + 1
    gap, left = max(((x - y) % m, x) for x, y in zip(a, a[-1:] + a[:-1]))
    d = m - gap
    right = left + d

    def five(*positions):
        row = {t % m: 1 for t in positions}
        assert len(row) == 5
        return row

    if q == 5:
        if k < d < 2 * k:
            return five(right - 2 * k, left, left + k, right, right + k)
        if d >= 2 * k and gap >= k + 2 and k >= 2:
            interior = sorted(left + (x - left) % m for x in a
                              if x != left and x != right % m)
            if interior[-1] > left + k:
                shift = k if d > 2 * k else 1
                return five(left, left + shift, interior[-1], right, right + k)
            assert d <= 3 * k
            if right - interior[0] > k:
                return five(left, interior[0], interior[0] + k, right, right + k)
            assert k == 2 and d == 4 and interior == [left + 2]
            return five(left, left + 1, left + 3, left + 4, left + 6)

    anchors = {p for p in range(m) if all(1 <= (x - p) % m <= 2 * k for x in a)}

    def expanded(radius):
        return anchors | {(x + j) % m for x in a for j in range(radius + 1)}

    full = expanded((h - 2) * k)
    visible = expanded((h - 1) * k) if q % 2 else full
    row = {t: 1 + int(t in full) for t in sorted(visible)}
    assert sum(row.values()) >= m
    return row


def dispersed_tests():
    """Exhaust normalized small exit sets. Test simultaneous entrance hits at 3."""
    for q, last in ((3, 6), (5, 4), (6, 3), (7, 3), (8, 2), (9, 2)):
        count = 0
        for k in range(1, last+1):
            m, h = q*k+1, q//2
            for size in range(k+1, min(k+3, m)+1):
                for rest in combinations(range(1, m), size-1):
                    a = (0,)+rest
                    lo, hi = gap_lift(a, m)
                    if q == 3 and hi-lo < 2*k:
                        continue
                    row = exterior_row(a, (), q, k)
                    den = sum(row.values())
                    assert min(row.values()) > 0 and max(row) < m and min(row) >= 0
                    full = {(u+j) % m for u in a for j in range(-k, (h-1)*k+1)}
                    vis = full | {(u+j) % m for u in a for j in range(((q+1)//2-1)*k+1)}
                    for i in range(m):
                        cost = row.get(i, 0)+q*sum(row.get((i-j) % m, 0) for j in range(1, k+1))
                        assert cost <= den*(int(i in full)+int(i in vis)), (q, k, a, i)
                    if q == 3:
                        assert set(row) <= set(a)
                        # For a given nonempty set of hit atoms, intersection of
                        # the corresponding windows bounds all possible exits.
                        for r in range(1, len(row)+1):
                            for group in combinations(row, r):
                                if not any(all((u-v) % m < k for u in group) for v in group):
                                    continue
                                cost = q*sum(row[u] for u in group)
                                assert cost <= 2*den
                                if cost > den:
                                    holes = [z for z in range(m) if z not in a and
                                             all(1 <= (z-u) % m <= 2*k for u in group)]
                                    assert len(holes) <= k
                    else:
                        # Check the largest possible sum on each entrance
                        # interval, and the sum with all fully visible atoms absent.
                        good = {(u+j) % m for u in a for j in range((h-2)*k+1)}
                        good |= {p for p in row if all(1 <= (x-p) % m <= 2*k for x in a)}
                        visible = good | {(u+j) % m for u in a for j in range(((q+1)//2-2)*k+1)}
                        assert set(row) <= visible
                        for i in range(m):
                            band = [(i+j) % m for j in range(k)]
                            assert q*sum(row.get(t, 0) for t in band) <= 2*den
                            assert q*sum(row.get(t, 0) for t in band if t not in good) <= den
                    count += 1
        print("Empty-entrance sets", q, count)


def flow_test(g, q, twins):
    """Check the forward cuts. No tight-order assumption in these tests."""
    rev = transpose(g)
    d = len(g[0])
    assert free(g, q) and all(len(row) == d for row in g)
    x = min(twins)
    s = len(rev[x])
    assert all(g[v] == g[x] and rev[v] == rev[x] for v in twins)
    total = sum(max(0, d-len(row)) for row in rev)
    bound = max(0, len(twins)*max(s, d)-total)
    p = set(twins)
    layers = []
    for _ in range(q-1):
        cur = step(g, p) - p
        layers.append(cur)
        p |= cur
    assert not rev[x] & p
    layers.append(set(range(len(g))) - p)
    p = set(twins)
    for left, right in zip(layers, layers[1:]):
        p |= left
        cross = sum(len(g[v] & right) for v in left)
        backward = sum(len(rev[v] - p) for v in p)
        assert backward >= len(twins)*s
        assert cross-backward == sum(d-len(rev[v]) for v in p)
        assert bound <= cross <= len(left)*len(right)
        assert bound <= d*len(left)
    assert len(layers[-1]) >= s


def flow_and_budget_tests():
    cases = 0
    for q in range(3, 17):
        for d in (2, 5, 8):
            # Complete cyclic joins. These positive twin examples have slack.
            g = [{((i//d+1) % (q+1))*d+j for j in range(d)} for i in range((q+1)*d)]
            flow_test(g, q, set(range(d)))
            stationary_test(g, q, [1]*len(g))
            power = circle(q*d+1, d)
            stationary_test(power, q, [1]*len(power))
            if q == 3:
                nonsingular_test(power)
            # Add an outgoing copy with one predecessor and redirect one arc
            # elsewhere in the cycle to make the graph nonregular.
            g.append(g[2*d].copy())
            g[d].remove(2*d)
            g[d].add(len(g)-1)
            flow_test(g, q, set(range(d)))
            mass = [d]*(len(g)-1) + [1]
            mass[2*d] -= 1
            stationary_test(g, q, mass)
            cases += 2
    # Exact scalar examples for the asymptotic relaxation, not graphs.
    for q in range(5, 201):
        d = (q-1)**2
        b = (q-2)**2
        w = (q-2)*(q-1)
        assert w*w == b*d and b+2*d+(q-2)*w+(q-1) == q*d+1
        assert w >= d*(1-Fraction(1, q//2+1))
        assert (q*(d-b)-2*d) == q-2
    print("Cut tests on graphs above tight order", cases)


if __name__ == "__main__":
    small_blocks()
    descent_tests()
    growth_tests()
    product_tests()
    flow_and_budget_tests()
    pair_tests()
    whole_graph_tests()
    dispersed_tests()
    peak = getrusage(RUSAGE_SELF).ru_maxrss
    assert peak*1024 < 600_000_000
    print("All checks passed. Peak resident KiB", peak)
