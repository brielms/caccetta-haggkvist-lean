"""Deterministic rational checks for the accompanying report. No input files."""
from fractions import Fraction as Q
from itertools import combinations, product
from collections import Counter

ZERO, ONE = Q(0), Q(1)
stats = Counter()


def solve(mat):
    """Gauss-Jordan on a square augmented system over the rationals."""
    a = [list(map(Q, row)) for row in mat]
    n = len(a)
    for i in range(n):
        j = next(j for j in range(i, n) if a[j][i])
        a[i], a[j] = a[j], a[i]
        k = a[i][i]
        a[i] = [x / k for x in a[i]]
        for j in range(n):
            if i != j and (k := a[j][i]):
                a[j] = [x - k*y for x, y in zip(a[j], a[i])]
    return [row[-1] for row in a]


def circ(n, d):
    return [{(i+j) % n for j in range(1, d+1)} for i in range(n)]


def blowup(rows, sizes):
    parts = [set(range(sum(sizes[:i]), sum(sizes[:i+1])))
             for i in range(len(rows))]
    return [set().union(*(parts[j] for j in row))
            for row, size in zip(rows, sizes) for _ in range(size)]


def transpose(g):
    return [{x for x, row in enumerate(g) if z in row} for z in range(len(g))]


def powers(g, length):
    r = [[{x} for x in range(len(g))]]
    for _ in range(length):
        r.append([set().union(*(g[y] for y in s)) for s in r[-1]])
    return r


def check_qfree(r, q):
    assert all(x not in s for rows in r[1:q+1] for x, s in enumerate(rows))


def constant(q):
    return Q(7, 32) if q == 3 else Q(1, 2*(q-1))


def mark_separation():
    for q in range(3, 70):
        a = 2*(q//2+1)
        lengths = list(range(a, 2*a, 2))+list(range(2*q+1, 2*q+a, 2))
        assert len(lengths) == a and len({v % a for v in lengths}) == a
        found = {0}
        for v in range(1, 9*q+1):
            if any(v-t in found for t in lengths):
                found.add(v)
            assert (v in found) == (v >= (2*q+1 if v % 2 else a))
            if v >= 2*q:
                assert v in found
        stats["mark separations"] += 1


def scalar_checks():
    # Compare two square roots against a rational threshold by squaring.
    def root_sum_ge(a, b, c):
        assert a >= 0 and b >= 0 and c >= 0
        u = c*c - a - b
        return u <= 0 or 4*a*b >= u*u

    assert 384**2 * 3 > 665**2
    for q in range(3, 501):
        s, c = Q(q, q-1), constant(q)
        h, l, u = Q(1, q), Q(q-1, q*q), Q(1, q+1)
        eps = ZERO if q == 3 else Q(1, 2*(q-1)**2)
        cap = c*(1+s) + eps
        assert cap <= 1
        if q == 3:
            assert c*(2+1+s) <= 1
            assert 2 - s == c*(1+1/(1-Q(2, 9)))
            assert 1-c/(3*Q(2, 3)**2) > 0
            for i in range(101):
                K = 1+Q(i, 200)
                assert c*(1+K+1+s) <= K
        else:
            assert cap == Q(q, (q-1)**2)
            assert 2*cap <= 1 and cap <= 2*h
            assert Q(1, q-1)+eps == cap-eps
            assert Q(q-2, q-1) >= eps
            assert 1/(1-u) == 1+h
        a, b = 1+h, (1-h)*(1+c*h)
        assert root_sum_ge(a, b, 2) and 4*a*b > (4-a-b)**2
        # Rational upper approximation to the critical coefficient.
        lo, hi = ZERO, c
        for _ in range(20):
            mid = (lo+hi)/2
            if root_sum_ge(1+h, (1-h)*(1+mid*h), 2):
                hi = mid
            else:
                lo = mid
        assert hi < c
        delta = (c-hi)/(q+1+c)
        assert (c-hi)*(1-delta) == delta*(q+1+hi)
        assert 0 < delta < 1
        assert Q(3, 5*q*(q+1)) <= l/4
        assert 1-h*h >= Q(8, 9) > Q(9, 10)**2
        assert 1/(2*(1+Q(9, 10))**2) < Q(3, 20) <= Q(3, 10)*(q-1)/(q+1)
        # Tight-transition polynomial and the two endpoint bounds.
        for x in (l, h, u):
            y = (1-x)/q
            z = y-x
            assert l <= y <= h and z >= -h*h
            diff = z/2+Q(3, 10)*((y-u)**2-(x-u)**2)
            assert diff == z/2-Q(3, 10)*(q-1)/(q+1)*z*z
            assert 1+z >= (1+diff)**2
            disp = (x-h)/2+Q(3, 10)*((x-u)**2-(h-u)**2)
            assert root_sum_ge(1+h, (1+c*h)*(1-x), 2-disp)
        stats["scalar cutoffs"] += 1


def stationary(g, q):
    n = len(g)
    ids = range(n)
    w = solve([[int(x == y)+q*int(y in g[x]) for y in ids]+[1] for x in ids])
    assert min(w) > 0 and max(w) <= Q(1, q)
    assert all(w[x]+q*sum(w[y] for y in g[x]) == 1 for x in ids)
    p = [[q*w[y]/(1-w[x]) if y in g[x] else ZERO for y in ids] for x in ids]
    assert all(sum(row) == 1 for row in p)
    mu = solve([[p[x][y]-int(x == y) for x in ids]+[0]
                for y in range(n-1)]+[[1]*n+[1]])
    assert min(mu) > 0 and sum(mu) == 1
    assert all(sum(mu[x]*p[x][y] for x in ids) == mu[y] for y in ids)
    return w, p, mu


def allocation(g, q):
    """Recompute every local allocation, including simultaneous charges."""
    n, k, m = len(g), q//2, (q+1)//2
    ids = range(n)
    D = powers(g, 2*q-1)
    check_qfree(D, q)
    w, P, mu = stationary(g, q)
    inc = transpose(g)
    r = [1-x for x in w]
    C = constant(q)
    eps = ZERO if q == 3 else Q(1, 2*(q-1)**2)

    def row(i, S):
        return sum((P[i][y] for y in S), ZERO)

    def phi(R):
        return sum(mu[i]*sum(mu[t] for t in R[i]) for i in ids)

    def zeros():
        return [[ZERO]*n for _ in ids]

    U = [None]+[[set().union(*(D[h][i] for h in range(1, 2*j, 2)))
                 for i in ids] for j in range(1, m+1)]
    V = [None]+[[set().union(*(D[h][i] for h in range(2, 2*j+1, 2)))
                 for i in ids] for j in range(1, k+1)]
    H = [V[k][i] & transpose(U[m])[i] for i in ids]
    Z = [set(ids)-{i}-V[k][i]-transpose(U[m])[i] for i in ids]
    p, sig = phi(g), sum(x*x for x in mu)
    G = [[mu[i]*mu[t]*row(i, g[t]) for t in ids] for i in ids]
    assert sum(G[i][t] for i, t in product(ids, repeat=2) if i != t) == p-sig
    active, inactive, add = zeros(), zeros(), zeros()
    paid_direct, paid_indirect = zeros(), zeros()
    rem = ZERO
    for j in range(1, k+1):
        ut = transpose(U[j])
        T, S = ZERO, ZERO
        multiplicity = (2 if j < k else int(m > k))
        for i, t in product(ids, repeat=2):
            h = row(i, ut[t])
            a, b = 1-h, row(i, g[t])
            assert bool(h) == (t in V[j][i])
            assert a >= b and r[i]*b == r[t]*row(t, g[i])
            factor = mu[i]*mu[t]
            if h:
                T += factor*a
                if j == k:
                    active[i][t] += factor*a
            if j < m:
                v = row(t, U[j+1][i])-h-row(t, g[i])
                if h:
                    assert v == a-r[i]/r[t]*b
                    active[i][t] += factor*multiplicity*v
                else:
                    assert v == row(t, U[j+1][i]-g[i])
                    if j == m-1:
                        inactive[i][t] += factor*v
                S += factor*v
        assert T == phi(V[j])-phi(U[j])
        if j < m:
            assert S == phi(U[j+1])-phi(U[j])-p
        rem += multiplicity*S
    extra, paid_z = ZERO, ZERO
    for i, t in combinations(ids, 2):
        if i in g[t] or (t not in g[i] and w[t] > w[i]):
            i, t = t, i
        assert i not in g[t]
        bonus = (eps*G[t][i] if t not in g[i] and w[i] > Q(1, q+1)
                 and w[i] > w[t] else ZERO)
        if bonus:
            stats["positive extras"] += 1
        extra += bonus
        add[t][i] += bonus
        need = C*(G[i][t]+G[t][i])+bonus
        if t in Z[i]:
            assert need <= mu[i]*mu[t]
            paid_z += need
            how = "uncovered"
        elif t in V[k][i]:
            paid_direct[i][t] += need
            how = "direct"
        else:
            assert i in U[m][t]-g[t]
            routed = ZERO
            for v in inc[i]:
                amount = need*mu[v]*P[v][i]/mu[i]
                if v in V[m-1][t]:
                    paid_direct[t][v] += amount
                else:
                    paid_indirect[t][v] += amount
                routed += amount
            assert routed == need
            how = "via predecessor"
        if need:
            stats[how] += 1
    for i, t in product(ids, repeat=2):
        assert active[i][t]+add[i][t] >= paid_direct[i][t]
        assert inactive[i][t] >= paid_indirect[i][t]
    assert sum(map(sum, paid_indirect))+sum(map(sum, paid_direct))+paid_z == C*(p-sig)+extra
    E = T+rem+phi(Z)
    assert E == phi(V[k])+phi(U[m])-q*p+phi(Z)
    assert 1+phi(H) == sig+q*p+E and E >= C*(p-sig)
    center = sig+q*p+C*(p-sig)
    scalar = sum(mu[i]*P[i][y]*(mu[y]/w[y]) *
                 (1-w[i]+w[y]+C/q*(1-w[i]-q*w[y])) for i in ids for y in g[i])
    assert scalar == center and center*sum(w) >= 1
    if len(set(map(len, g))) == 1:
        assert len(set(w)) == 1
        assert E >= (p-sig)/3
        # Reassign the two equal terms of each unordered pair, in units
        # of G_ij/3. Test separate active, inactive and uncovered budgets.
        direct, through, idle = zeros(), zeros(), zeros()
        paid = ZERO
        for i, t in combinations(ids, 2):
            assert G[i][t] == G[t][i]
            scale = G[i][t]/3
            both = [(i, t), (t, i)]
            choices = [(x, z) for x, z in both if z in V[k][x]]
            if choices:
                for x, z in choices:
                    direct[x][z] += (2*scale)/len(choices)
                paid += 2*scale
            elif any(z in Z[x] for x, z in both):
                assert 2*scale <= mu[i]*mu[t]
                paid += 2*scale
            else:
                routes = [(x, z) for x, z in both if z not in g[x]]
                for x, z in routes:
                    assert z in U[m][x]-g[x]
                    for y in inc[z]:
                        if len(routes) == 1:
                            assert x in V[k][y]
                        part = 2*scale*mu[y]*P[y][z]/(mu[z]*len(routes))
                        if y in V[m-1][x]:
                            through[x][y] += part
                        else:
                            idle[x][y] += part
                        paid += part
        assert paid == (p-sig)/3
        for i, t in product(ids, repeat=2):
            assert direct[i][t]+through[i][t] <= active[i][t]
            assert idle[i][t] <= inactive[i][t]
        stats["one-third allocations"] += 1
    odd = any(i in D[j][i] for j in range(q+1, 2*q, 1) if j % 2 for i in ids)
    assert bool(phi(H)) == odd
    if not odd:
        assert sum(w) >= 1
        assert (sum(w) == 1) == (n == q+1 and all(len(t) == 1 for t in g))
    stats["weighted instances"] += 1


def weighted_suite():
    for q in range(3, 10):
        for n in (q+1, 2*q+1, 2*q+2):
            allocation(circ(n, 1), q)
        for n in (2*q+1, 2*q+2):
            g = circ(n, 1)
            g[0].add(3)
            allocation(g, q)
        allocation(circ(2*q+1, 2), q)
        allocation(circ(3*q+1, 3), q)
        allocation(blowup(circ(q+1, 1), [1, 2, 3]+[1]*(q-2)), q)
        allocation(blowup(circ(2*q+1, 2), [2, 1, 2]+[1]*(2*q-2)), q)
    assert all(stats[k] for k in ("positive extras", "uncovered", "direct",
                                  "via predecessor"))


def opposite_check(g, tight):
    n, d = len(g), len(g[0])
    ids = range(n)
    assert all(len(t) == d for t in g)
    D = powers(g, 7)
    check_qfree(D, 3)
    ig = transpose(g)
    U = [g[x] | D[3][x] for x in ids]
    V = D[2]
    Ut = transpose(U)
    mu = stationary(g, 3)[2]
    sigma = sum(x*x for x in mu)
    rhs = err = pole = miss = ZERO
    assert (len(set(mu)) == 1) == tight
    for x, z in product(ids, repeat=2):
        a = len(g[x] & g[z])
        c = len(g[x] & ig[z])
        back = len(g[z] & ig[x])
        weight = mu[x]*mu[z]
        m = a+c+back
        if x == z:
            assert m == d
            continue
        S = len(g[z] & U[x])-c-a
        T = d*int(c > 0)-c
        H = c > 0 and z in Ut[x]
        Z = not c and z not in Ut[x]
        lhs = S+T+d*(int(Z)-int(H))
        assert lhs == d-a-2*c-len(g[z]-U[x])+d*int(z not in Ut[x])
        assert S >= 0 and T >= 0
        err += weight*lhs
        if H:
            pole += weight*(2*c+a-d)
            miss = max(miss, 2*c+a-d)
        if z in g[x]:
            assert not back and m <= d-1
            rhs += 2*weight*(d-1-m)
            if tight:
                assert x in D[3][z] and x in D[4][z] and m == d-1
        elif x not in g[z]:
            assert m <= (d+1 if c and back else d)
            rhs += weight*(d+1-m)
            if tight:
                assert m == d+1
    assert rhs == (d+1)*(1-(3*d+1)*sigma)
    assert err == d*(1-(3*d+1)*sigma)
    assert miss == d and (not tight or pole > 0)
    stats["opposite-pair graphs"] += 1


def weighted_opposites():
    # Nonuniform weights, genuine mutual two-step pairs and stochastic loops.
    g = circ(16, 5)
    ids = range(len(g))
    inc = transpose(g)
    w = list(map(Q, [3, 4, 2, 3]*4))
    tot = sum(w)
    scale = min(w[x]+3*sum(w[y] for y in g[x]) for x in ids)
    w = [v/scale for v in w]
    mat = []
    for x in ids:
        den = sum(w[y] for y in g[x])
        mat.append([w[x] if x == y else (1-w[x])*w[y]/den if y in g[x] else ZERO
                    for y in ids])
        assert sum(mat[-1]) == 1 and all(mat[x][y] <= 3*w[y] for y in ids)
    lam = solve([[mat[x][y]-int(x == y) for x in ids]+[0]
                 for y in range(len(g)-1)]+[[1]*len(g)+[1]])
    mean = ZERO
    for x, z in product(ids, repeat=2):
        R = sum(mat[x][y]*mat[z][y]/w[y] for y in ids)
        S = sum(mat[x][y]*mat[y][z]/w[z] for y in ids)
        St = sum(mat[z][y]*mat[y][x]/w[x] for y in ids)
        a, b = g[x] & inc[z], g[z] & inc[x]
        ceiling = 3
        if x != z and a and b:
            J = a | b | (g[x] & g[z])
            ceiling = 9*sum(w[y] for y in J)
            stats["weighted opposites"] += 1
        assert R+S+St <= ceiling
        mean += lam[x]*lam[z]*(R+S+St)
    assert mean == 3*sum(lam[i]**2/w[i] for i in ids)
    assert tot == sum(w)*scale


def profile():
    n, d = 233, 80
    assert Q(d, n) > Q(342702, 10**6)
    # count, forward arc, reverse arc, c, c', a, diagonal
    types = [(1, 0, 0, 0, 0, 80, 1), (72, 0, 0, 45, 45, 0, 0)]
    for c, a in ((26, 53), (53, 26)):
        types += [(40, 1, 0, c, 0, a, 0), (40, 0, 1, 0, c, a, 0)]
    for reverse in (False, True):
        cnt = Counter()
        for mult, A, B, c, cp, a, diag in types:
            if reverse:
                A, B, c, cp = B, A, cp, c
            non = 1-A-B-diag
            if not diag:
                margins = [d-A, d-B, 72-non]
                cols = [d-B, d-A, 72-non]
                table = [[a, c, margins[0]-a-c], [cp, a, margins[1]-cp-a]]
                table.append([v-table[0][j]-table[1][j] for j, v in enumerate(cols)])
                assert list(map(sum, table)) == margins
                assert list(map(sum, zip(*table))) == cols
                assert min(map(min, table)) >= 0 and sum(margins) == n-2
            assert int(c > 0) == A+non
            assert int(d-a-A > 0) == 1-diag
            # Local disjoint count at steps 1, 2 and 3 in integer units.
            # Entries are first term, second term, and remainder.
            s1 = d-c-a if c else d-B-a
            assert c+a+s1 == d-B
            s2 = A
            assert d-A+0+s2 == d
            s3 = 0
            assert d+0+s3 == d
            assert min(s1, s2, s3) >= 0
            if A:
                assert c+a == d-1 and a > 0 and cp == 0
            local = dict(size=1, arcs=A, c=c, used=a, sq=c*c, norm=a*a,
                         four=c*cp, H=int(c > 0), T=d*int(c > 0)-c,
                         S1=s1, S2=s2, S3=s3, F2=1-diag,
                         trans=A*c, common=A*a, charge=2*A,
                         signed=2*A*(d-1-c-a)+non*(d+1-a-c-cp))
            for key, value in local.items():
                cnt[key] += mult*value
        assert cnt["size"] == n and cnt["arcs"] == d
        assert cnt["used"] == cnt["c"] == d*d
        assert cnt["sq"] == cnt["norm"] == 285200
        assert cnt["four"] == 72*45**2 and n*cnt["four"] % 4 == 0
        assert cnt["common"] == cnt["trans"] == 40*79
        assert cnt["F2"] == n-1 and cnt["H"] == 152
        T, S1, S2, S3 = [Q(cnt[k], d) for k in ("T", "S1", "S2", "S3")]
        assert (T, S1, S2, S3) == (72, 72, 1, 0)
        assert 1+3*d+T+S1-cnt["H"] == n == 4*d-cnt["charge"]+S1+S2+S3
        assert cnt["signed"] == (d+1)*(n-3*d-1)
        stats["profile directions"] += 1


def cut_checks(g, q, expected=None):
    """Enumerate every nonempty subset in both orientations by bit masks."""
    n, d = len(g), min(map(len, g))
    full = (1 << n)-1
    D = powers(g, q)
    check_qfree(D, q)
    rev = transpose(g)
    deg_in = list(map(len, rev))
    high = {i for i in range(n) if deg_in[i] > d}
    for direction in (g, rev):
        rows = [sum(1 << y for y in row | {i}) for i, row in enumerate(direction)]
        closed = [0]*(full+1)
        k, minimal = n, []
        for a in range(1, full+1):
            bit = a & -a
            closed[a] = closed[a^bit] | rows[bit.bit_length()-1]
            if closed[a] == full:
                continue
            b = closed[a].bit_count()-a.bit_count()
            if b < k:
                k, minimal = b, []
            if b == k and all(a & m != m for m in minimal):
                minimal.append(a)
        if direction is g:
            true_k = k
        else:
            assert true_k == k
        if expected is not None:
            assert k == expected
        for m in minimal:
            if m.bit_count() > 1:
                assert all(closed[m ^ (1 << i)] & (1 << i)
                           for i in range(n) if m & (1 << i))
        # Rooted minimizers and complementary reverse candidates.
        atom = []
        for i in range(n):
            mask = sum(1 << y for y in range(n) if i in direction[y])
            val, size, a = min((closed[a].bit_count()-a.bit_count(), a.bit_count(), a)
                               for a in range(1, full+1)
                               if a & (1 << i) and not (a & mask))
            comp = (full ^ closed[a]) | (1 << i)
            assert not (comp & (rows[i] ^ (1 << i)))
            assert (sum(1 << y for y, row in enumerate(rows)
                        if row & comp) & ~comp).bit_count() <= val
            atom.append(val)
        if direction is g:
            forward = atom
        else:
            assert forward == atom
        stats["subsets both ways"] += full
    if true_k >= d-1:
        assert n >= q*d
        if q <= 4:
            assert n > q*d
    if true_k >= d-2 and min(deg_in) >= d:
        assert max(forward) >= d and n > q*d
    if q == 3 and true_k >= d-2 and not any(g[v] & high for v in high):
        assert n > 3*d
    stats["cut graphs"] += 1


def small_graphs():
    # All 2-out-regular triangle-free order-7 graphs after fixing O(0).
    n = 7
    g = [set() for _ in range(n)]
    g[0] = {1, 2}
    count = 0

    def visit(x):
        nonlocal count
        if x == n:
            count += 1
            cut_checks(g, 3)
            return
        legal = [y for y in range(n) if y != x and x not in g[y]
                 and not any(x in g[z] for z in g[y])]
        for pair in combinations(legal, 2):
            g[x] = set(pair)
            visit(x+1)
        g[x] = set()

    visit(1)
    assert count >= 48
    stats["order seven"] = count
    for q, d in ((3, 3), (3, 4), (4, 3), (5, 2)):
        cut_checks(circ(q*d+1, d), q, d)
        for deficit in (1, 2):
            if deficit >= d:
                continue
            n = q*d+1+deficit
            g = circ(n, d)
            for x in range(deficit):
                g[x].remove(d)
                g[x].add(d+1+x)
            assert min(map(len, transpose(g))) == d-deficit
            cut_checks(g, q, d-deficit)
    # A tight example with cyclic out-neighborhoods and a real d-1 cut.
    g = blowup(circ(4, 1), [4]*4)
    for i in range(16):
        g[i].add(4*(i//4)+(i+1) % 4)
    cut_checks(g, 3, 4)


def main():
    scalar_checks()
    mark_separation()
    profile()
    weighted_suite()
    weighted_opposites()
    for d in range(2, 12):
        opposite_check(circ(3*d+1, d), True)
        if d >= 3:
            assert 3*d*(Q(1, 3*d+2)+Q(1, 9*d+4)) > 1
    for d in (8, 9, 13):
        g = circ(3*d+5, d)
        g[0].remove(d)
        g[0].add(d+1)
        opposite_check(g, False)
    small_graphs()
    assert stats["order seven"] == 48
    for label in sorted(stats):
        print(label, stats[label])
    print("All exact checks passed.")


if __name__ == "__main__":
    main()
