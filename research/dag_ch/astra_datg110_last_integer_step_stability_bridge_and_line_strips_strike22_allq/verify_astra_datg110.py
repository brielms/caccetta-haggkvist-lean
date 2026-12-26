"""DATG 110. Exact scalar certificates and finite structural controls."""
from fractions import Fraction as F
from math import gcd


class P:
    """Sparse Laurent polynomial in s."""
    def __init__(self, a):
        if isinstance(a, P):
            self.c = a.c
        elif isinstance(a, dict):
            self.c = {i: F(x) for i, x in a.items() if x}
        else:
            self.c = {0: F(a)} if a else {}

    def __add__(self, b):
        c = dict(self.c)
        for i, x in P(b).c.items():
            c[i] = c.get(i, 0) + x
        return P(c)

    __radd__ = __add__

    def __neg__(self):
        return self * (-1)

    def __sub__(self, b):
        return self + (-P(b))

    def __rsub__(self, b):
        return P(b) + (-self)

    def __mul__(self, b):
        c = {}
        for i, x in self.c.items():
            for j, y in P(b).c.items():
                c[i+j] = c.get(i+j, 0) + x*y
        return P(c)

    __rmul__ = __mul__

    def __truediv__(self, b):
        ((i, x),) = P(b).c.items()
        return self * P({-i: 1/x})

    def __rtruediv__(self, b):
        return P(b) / self

    def __pow__(self, n):
        a = P(1)
        for _ in range(n):
            a = a*self
        return a


def envelopes():
    # Every item is strict on 0 < s <= 1/40, with q eliminated adversely.
    items = []

    def pos(name, expr):
        c = P(expr).c
        m = min(c)
        lower = c[m] + sum(v * F(1, 40)**(i-m)
                           for i, v in c.items() if i > m and v < 0)
        assert lower > 0, (name, c, lower)
        items.append(name)

    s = P({1: 1})
    z = s**3/100                # upper bound for q^(-1/2)
    y = z*z                     # upper bound for q^(-1)
    a = 1-(1+8*s)*y
    ell = (1-y)/2
    r = (1+y)/2
    h = s+y
    L = 1-5*s
    rho = s*s/12
    d = 1+7*s
    pos("positive slope", a)
    pos("three short horizons", ell-3*h)
    pos("shortened double slope", 2*a*(ell-2*h)-L)
    pos("common mass / ah", rho*a*s-6*z-10*y)
    pos("common mass / al", 14*a*ell-6-10*z)
    pos("rough directly", rho-14*z)
    pos("early product", 5-(F(1, 2)+8*y)*F(17, 2)-y/8-s)
    pos("late averaging", 3-F(5, 3))
    pos("return exclusion", 2*(1-rho)-(1+2*s*s+rho))
    pos("ordinary slope", d*L-(1+2*s*s+rho))
    pos("first failure", s*s-rho)
    pos("prefix X and V", 8-(6+r*(1+8*s)+2*s))
    pos("prefix crossing", 2-r*d-rho)
    pos("large shell count", (s*s-rho)*5/(s*s)-2-2*s-r*d-s*s)
    pos("accessible mass", 1-10*z)
    pos("sample N", s/2-y-s/3)
    pos("sample eight", s/3-8*y)
    pos("sample misses", s/4-7*168**8*z**7/(s**16))
    E = s*s+rho+s/4+d*s
    pos("compressed excess", 3*s/2-E)
    pos("positive low mass", L/8-3*s/2)
    pos("compressed return loss", 10*s-5*s*d-3*s)
    pos("return branch pays", 2*(1-rho)-d)
    pos("protected mass", L/8-s*s-rho-F(1, 10))
    pos("bad first targets", s-10*(1+s*s)*rho)
    pos("grant loss", 10*s-5*s*d-2*(s*s+rho))
    pos("cap", 2-d)
    pos("discarded cuts", 3*s/4-14*z*(1+5/(s*s)))
    pos("strict transfer margin", s/2-4*y)
    pos("loss below one", F(3, 4)-16*s)
    # Two chart estimates, all charges in units of q.
    pos("chart mean", 4-(2+1+8*s))
    pos("late split exists", a*ell-s*s)
    pos("late product", 3-(F(1, 2)+4*y)*F(9, 2)-y/8-s)
    pos("two costs", 9-3-4*(1+2*y))
    pos("overlap", s*s-9*y/(s*s))
    pos("uncovered", 3*s*s-(1+2*y-2*a*ell+2*s*s))
    pos("chart cut domain", 14/(s*s)-(2+12/(s*s)+r*(1+8*s)))
    pos("chart product", 10/(s*s)-(F(1, 2)+14*y/(s*s)) *
        (14/(s*s)+F(1, 2))-y/8-s)
    pos("chart short reach", (s/8)*a*s-10*z/s-14*y/(s*s))
    pos("chart return branch", 2*(1-s/8)-(1+2*s+s/8))
    pos("chart small deficit", 2*L-(1+2*s+s/8))
    pos("chart crossing", 2/(s*s)-2*r-s/8)
    pos("chart large count", (s-s/8)*16/(s**3)-10/(s*s)-2*r-s)
    charges = (3*s*s+2*(32/(s**3)+1)*14*y/(s*s)+3*(s+s/8)
               +4*(1+s)*s+40*(1+s)*y/s+10*y)
    pos("exceptional tails", 8*s*(1-y)-charges)
    pos("leakage", 3*s*(1-y)**2-2*s*(1-y)-(1+s)*y)
    pos("atom cap", 3*(1-y)-2)
    pos("untrimmed mean", 6-(2+1+8*s+2))
    for b, Q, C in [(40, 40960000000000, F(13, 20)),
                    (64, 687194767360000, F(1, 2))]:
        assert 10000*b**6 == Q and F(1, 4)+F(16, b) == C
    assert F(1, 2)+F(2, 7) < 1
    assert F(2*10, 3)+F(1, 16) < 10-2
    # Worst margin of path construction and the mixture, q >= 3.
    assert F(1, 8)*(F(3, 4)-F(7, 12)) == F(1, 48)
    assert F(1, 48) > (1+F(1, 144))/100
    return len(items)


def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length()-1
        mask -= b


def image(rows, mask):
    ans = 0
    for i in bits(mask):
        ans |= rows[i]
    return ans


def balls(rows, k):
    out = [0]*len(rows)
    for _ in range(k):
        out = [row | image(rows, prev) for row, prev in zip(rows, out)]
    return out


def free(rows, q):
    return all(not ((mask >> i) & 1) for i, mask in enumerate(balls(rows, q)))


def interval(i, j):
    return (1 << j)-(1 << i)


def cyclic(n, d):
    return [sum(1 << ((i+j) % n) for j in range(1, d+1)) for i in range(n)]


def reach_increase(rows, k):
    return max([0]+[m.bit_length()-1-i for i, m in enumerate(balls(rows, k))])


def fold(rows, q):
    # All bit indices here are zero based. M is a count.
    d = min(map(int.bit_count, rows))
    k = q-1
    M = 1+reach_increase(rows, k)
    retained = (1 << M)-1
    new, deficits = [], []
    for row in rows[:M]:
        kept = row & retained
        t = max(0, row.bit_length()-M)
        low = (1 << t)-1
        small = low & row
        menu = kept | low | (image(rows, small) & retained)
        D = max(0, d-menu.bit_count())
        if D:
            r = small.bit_count()
            assert 0 < D <= min(r, d-t)
            e = 2*r+D-t
            if e > 0:
                start = small & -small
                reached = start
                for _ in range(k):
                    assert all((rows[u] & small).bit_count() >= e
                               for u in bits(reached))
                    reached |= image(rows, reached) & small
                assert e <= r
                if q >= 4:
                    assert 2*e <= r
        assert (3 if q == 3 else 7)*D <= (1 if q == 3 else 2)*d
        deficits.append(D)
        new.append(menu | interval(M, M+D))
    new += [rows[0]]*max(deficits)
    assert min(map(int.bit_count, new)) >= d and free(new, k)
    return max(deficits)


def ordered_cases():
    count = compressed = 0
    for n in range(3, 6):
        pairs = [(i, j) for i in range(n) for j in range(i)]
        for code in range(3**len(pairs)):
            rows = [0]*n
            for i, j in pairs:
                code, r = divmod(code, 3)
                if r == 1:
                    rows[i] |= 1 << j
                if r == 2:
                    rows[j] |= 1 << i
            if not all(rows):
                continue
            d = min(map(int.bit_count, rows))
            for q in range(2, n):
                if not free(rows, q):
                    break
                k = q-1
                R = reach_increase(rows, k)
                assert R+1 >= k*d
                forward = [x | ((1 << max(0, i-R))-1)
                           for i, x in enumerate(rows)]
                assert free(forward, q)
                count += 1
                if q >= 3:
                    fold(rows, q)
                # Simultaneously contract all rows hitting one of two targets.
                for selected in (1, 3, (1 << n)-1):
                    groups = {}
                    keys = []
                    for i, row in enumerate(rows):
                        hit = row & selected
                        key = (hit & -hit).bit_length()-1 if hit else n+i
                        keys.append(groups.setdefault(key, len(groups)))
                    graph = [0]*len(groups)
                    for key, idx in groups.items():
                        if key < n:
                            graph[idx] = 1 << keys[key]
                        else:
                            for y in bits(rows[key-n]):
                                graph[idx] |= 1 << keys[y]
                    assert free(graph, q) and all(graph)
                    compressed += 1
    return count, compressed



def fold_limits():
    count = 0
    for q in range(3, 14):
        for p in (1, 2, 3):
            d = 4*p
            base = 7*p
            size = q*d+1
            M = base+size+1
            rows = [interval(base, base+d)]*(M+3*p)
            for i, row in enumerate(cyclic(size, d)):
                rows[base+i] = row << base
            for i in range(2*p, 3*p):
                rows[i] = interval(0, 2*p) | interval(M, M+2*p)
            rows[M-1] = interval(2*p, 3*p) | interval(M, M+3*p)
            assert free(rows, q)
            assert reach_increase(rows, q-1) == M-1
            assert fold(rows, q) == p
            count += 1
    return count


def grid_cases():
    count = 0
    for q in range(2, 13):
        k = q-1
        for D in (3, 4, 7):
            m = q+1
            n = q*D+1
            d = (D-1)*m+1
            outer = cyclic(n, D)
            outer[1] ^= 1 << (1+D)
            assert free(outer, q) and free(cyclic(m, 1), q)
            assert (reach_increase(outer, k)+1)*m == (k*D+1)*m
            for prepend in (0, 1):
                ends = ([1] if prepend else []) + [prepend+(i+1)*m for i in range(n)]
                sizes = ([1] if prepend else []) + [m]*n
                paths = {}
                for i, (end, width) in enumerate(zip(ends, sizes)):
                    if end-width >= d:
                        break
                    u = i
                    for _ in range(k):
                        old = u
                        if prepend and not u:
                            u = D
                        else:
                            b = u-prepend
                            u += D-(b == 1)
                            assert (outer[b] >> (u-prepend)) & 1
                        assert k*(ends[u]-ends[old]-d) >= -sizes[old]
                    paths[i] = u
                # Exact grid cover, denominator 2*k*n_total.
                den = 2*k*ends[-1]
                step = d*den-ends[-1]
                theta = den//k-1
                forbidden = []
                for end, width in zip(ends, sizes):
                    lo, hi = end*den-width*theta, min(end*den, k*step)
                    for j in range(k):
                        left = max(lo, j*step)-j*step
                        right = min(hi, (j+1)*step)-j*step
                        if left < right:
                            forbidden.append((left, right))
                assert sum(y-x for x, y in forbidden) < step
                start = 0
                for left, right in sorted(forbidden):
                    if start < left:
                        break
                    start = max(start, right)
                assert start < step
                # The first gap has integer endpoints. Use a strict interior phase.
                start += F(1, 2)
                assert 0 < start < step
                assert all(not (left <= start <= right) for left, right in forbidden)
                for j in range(k):
                    u = start+j*step
                    b = next(i for i, end in enumerate(ends) if end*den > u)
                    assert u < ends[b]*den-sizes[b]*theta
                i = next(i for i, end in enumerate(ends) if end*den > start)
                assert ends[paths[i]]-ends[i]+sizes[i] >= k*d
                count += 1
    return count


def transpose(rows):
    rev = [0]*len(rows)
    for x, row in enumerate(rows):
        for y in bits(row):
            rev[y] |= 1 << x
    return rev


def distances(rows):
    table = []
    for i in range(len(rows)):
        cur, seen, depth = 1 << i, 1 << i, 0
        dist = [0]*len(rows)
        while cur:
            depth += 1
            cur = image(rows, cur) & ~seen
            seen |= cur
            for v in bits(cur):
                dist[v] = depth
        assert seen == (1 << len(rows))-1
        table.append(dist)
    return table


def prime(rows, rev):
    # Once a pair is in a module, all incidence distinguishers are forced.
    full = (1 << len(rows))-1
    for i in range(len(rows)):
        for j in range(i):
            done = 1 << i
            group = done | (1 << j)
            while group != full and group != done:
                nxt = group & ~done
                # If one already certified pair is contained, the closure is full.
                if (group & ((1 << i)-1)).bit_count() > 1:
                    group = full
                    break
                u = (nxt & -nxt).bit_length()-1
                done |= 1 << u
                group |= (rows[i] ^ rows[u]) | (rev[i] ^ rev[u])
            assert group == full, (len(rows), i, j)


def inspect_graph(rows, q):
    rev = transpose(rows)
    assert free(rows, q)
    dist = distances(rows)
    prime(rows, rev)
    assert len(set(map(int.bit_count, rows))) > 1
    assert len(set(map(int.bit_count, rev))) > 1
    assert any(a.bit_count() != b.bit_count() for a, b in zip(rows, rev))
    return rev, dist


def scores(rows, q, law):
    return [law[i]+q*sum(law[y] for y in bits(row))
            for i, row in enumerate(rows)]


def old_sign(rows, q, law):
    val = scores(rows, q, law)
    return 2*sum(a*b for a, b in zip(val, law))+(q-2)*min(val)-q


def separation_cases():
    count = 0
    for q in range(2, 18):
        for d in (3, 5, 7):
            n = q*d+1
            rows = cyclic(n, d)
            for h in range(2):
                last = 0
                for t in range(1, q):
                    rows[last] |= 1 << len(rows)
                    last = len(rows)
                    rows.append(interval(1, (t+1)*d+1-h))
            rev, _ = inspect_graph(rows, q)
            assert rev[n] == rev[n+q-1] == 1
            law = [F(1, n)]*n+[F(0)]*(len(rows)-n)
            assert max(scores(rev, q, law)) <= 1
            primal = scores(rows, q, law)
            assert primal[:n] == [1]*n and min(primal[n:]) > 1
            e = F(1, 8)
            law = [(1-e)*p for p in law]
            law[n+q-2] += e
            if q > 2:
                assert old_sign(rows, q, law) > F(1, 48)
            u = F(1, 200*q)
            law = [(1-u)*p+u/len(rows) for p in law]
            assert min(law) > 0 and sum(law) == 1
            assert (old_sign(rows, q, law) > 0) == (q > 2)
            count += 1
        for D in (2, 3, 5):
            n = (q+1)*D+1
            rows = cyclic(n, D)
            rows[0] ^= 2
            rev, dist = inspect_graph(rows, q)
            assert gcd(D, n) == 1 and free(rows, q+1)
            assert (q-1)*D < n
            assert all((row >> ((i+D) % n)) & 1 for i, row in enumerate(rows))
            for y in range(n):
                cost = 0
                for x in range(n):
                    i, j = dist[x][y], dist[y][x]
                    mid = 2 <= i <= q and 2 <= j and i+j <= q+2
                    if D < (y-x) % n <= q*D:
                        assert mid and i+j == q+2
                    cost += int(mid or j == 1)
                assert cost >= (q-1)*rev[y].bit_count()
            count += 1
    return count


def shell_controls():
    # A cycle of cycles with full joins, open mass 1/(q+2) per point.
    # By rotational symmetry one root suffices. These are finite algebra
    # controls for the two-radius comparison, below the analytic cutoff.
    count = 0
    for q in range(20, 49):
        n = q+1
        rows = []
        for i in range(n):
            j = (i+1) % n
            for a in range(n):
                rows.append(interval(j*n, (j+1)*n) | (1 << (i*n+(a+1) % n)))
        assert free(cyclic(n, 1), q)
        assert all(row.bit_count() == q+2 for row in rows)
        ell, r = q//2, q-q//2
        wt = F(1, q+2)
        branch = interval(n, 2*n)
        assert branch.bit_count()*wt >= F(19, 20)
        whole = rows[0]
        subsets = {}
        for t in range(1, r+1):
            assert branch == interval(n, (t+1)*n)
            assert whole == branch | interval(1, 1+t)
            subsets[t] = (whole, branch)
            if t < r:
                whole |= image(rows, whole)
                branch |= image(rows, branch)
        grant = 2*(subsets[ell][0] & ~subsets[r][1]).bit_count()*wt
        assert grant == 2*ell*wt
        full_cost = sum(subsets[t][0].bit_count()*wt for t in (ell, r))
        use = sum(subsets[t][1].bit_count()*wt for t in (ell, r))
        assert use+grant <= full_cost <= n*n*wt
        for t in (ell, r):
            for i in range(2, t):
                cut = subsets[i][1] & ~subsets[i-1][1]
                nxt = subsets[i+1][1] & ~subsets[i][1]
                d = q*(1-nxt.bit_count()*wt)
                assert d == q*wt
                assert cut.bit_count()*wt*grant == d*d + (q if q % 2 == 0 else -1)*wt*wt
                assert d <= F(1, 4)+10*F(1, 40)+cut.bit_count()*wt*grant
                assert image(rows, cut) == cut | nxt
                count += 1
        # The two opposing ball relations have disjoint supports off the root.
        inv = transpose(rows)
        before = inv[0]
        for _ in range(1, r):
            before |= image(inv, before)
        assert not (before & subsets[ell][0])
    return count


def strips():
    count = 0
    for q in range(2, 41):
        a = F(1, q)
        for d in (2*q+1, 4*q+3):
            m = q*d+1
            b = F(2, m)+F(1, m*q)
            assert F(2, m) < b < a/q
            for j in range(1, q-1):
                assert (j+1)*(a+b)+b < 1
            # Coordinates are relative to a slot. Gains are multiplied by m.
            for f in ([a]*4, [0, 0, 0, F(3, 4)], [a, 0, a, a],
                      [F(1, 3), 0, F(1, 5), F(1, 2)]):
                # The last profiles are algebraic controls, not claims of feasibility.
                c = min(f)
                avg = sum(f, F(0))/4
                for j, val in enumerate(f):
                    for u in (F(j, 4), F(j+1, 4)):
                        z, jump, incoming = val-1+u, 1-u-a, u-a
                        assert z+jump == val-a
                        assert z+1-u == val
                        assert (q-1)*(c-a)+val-c == z-incoming+(q-2)*c
                assert q*(c-a)+2*(avg-c) == 2*avg-1+(q-2)*c
                count += 1
            # Four relative quarter cells in the perforated model.
            # Jump D has the one deleted pair. Earlier jumps are complete.
            last_join = [15, 13, 15, 15]
            final = last_join[:]
            child = [0, 0, 0, 7]
            assert free(child, q)
            for _ in range(1, q-1):
                assert all(mask & 1 and mask & 8 for mask in final)
                final = [image(last_join, mask) for mask in final]
            gap = sum(4-v.bit_count() for v in last_join)*F(1, 16)
            mean_z = sum(row.bit_count() for row in child)*F(1, 16)-F(1, 2)
            if q > 2:
                assert 2*mean_z <= gap < 2*mean_z+(q-2)*F(3, 4)
            assert child[0] == 0 and last_join[0] == 15
            count += 1
            if q >= 3:
                for parts in (8, 16, 32):
                    masses = [F(1, 8) if parts//4 <= i < parts//2 and i % 2 == 0
                              else F(0) for i in range(parts)]
                    joins = [(1 << (parts-int(parts*v)))-1 for v in masses]
                    ends = joins[:]
                    for i in range(1, q-1):
                        for j, mask in enumerate(ends):
                            loss = masses[j] if i == 1 else 0
                            assert mask == (1 << (parts-int(parts*loss)))-1
                        ends = [image(joins, mask) for mask in ends]
                    new = 2*mean_z-sum(masses)/parts
                    prior = new+(q-2)*F(3, 4)
                    assert new < 0 < prior
                    count += 1
    return count


def main():
    print("Laurent envelopes", envelopes())
    print("restricted shell cuts", shell_controls())
    print("ordered inputs and contractions", *ordered_cases())
    print("folding obstructions", fold_limits())
    print("merging grids", grid_cases())
    print("prime separation graphs", separation_cases())
    print("slot controls", strips())
    print("PASS")


if __name__ == "__main__":
    main()

