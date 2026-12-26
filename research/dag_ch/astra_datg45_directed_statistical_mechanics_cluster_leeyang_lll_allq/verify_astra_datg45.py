#!/usr/bin/env python3
"""Exact finite audits for DATG 45. Run with -B -W error. No external packages."""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb, factorial, gcd, prod
from resource import getrusage, RUSAGE_SELF

if not __debug__:
    raise RuntimeError("Assertions must be enabled")


def bits(s):
    while s:
        b = s & -s
        yield b.bit_length() - 1
        s ^= b


def subs(s):
    t = s
    while t:
        yield t
        t = (t - 1) & s


def full(n):
    return (1 << n) - 1


def graph(n, arcs):
    a = [0] * n
    for i, j in arcs:
        assert i != j and 0 <= min(i, j) <= max(i, j) < n
        a[i] |= 1 << j
    return tuple(a)


def edges(a):
    return [(i, j) for i, row in enumerate(a) for j in bits(row)]


def rev(a):
    return graph(len(a), ((j, i) for i, j in edges(a)))


def interval(q, d):
    n = q*d + 1
    return graph(n, ((i, (i+s) % n) for i in range(n) for s in range(1, d+1)))


def conflicts(sets):
    return tuple(sum(1 << j for j, y in enumerate(sets) if j != i and x & y)
                 for i, x in enumerate(sets))


def out(a):
    return conflicts([r | (1 << i) for i, r in enumerate(a)])


def cycles(a):
    # Root at the least label, retaining cyclic orders with identical supports.
    def extend(path, seen):
        for j in bits(a[path[-1]]):
            if j == path[0]:
                yield path
            elif j > path[0] and not seen >> j & 1:
                yield from extend(path + (j,), seen | (1 << j))
    return [p for i in range(len(a)) for p in extend((i,), 1 << i)]


def mask(c):
    return sum(1 << i for i in c)


def audit_graph(a, q, prime=True):
    n = len(a)
    b = rev(a)
    for i in range(n):
        reached = step = 1 << i
        for k in range(1, n):
            nxt = 0
            for j in bits(step):
                nxt |= a[j]
            if k <= q:
                assert not nxt >> i & 1
            reached |= nxt
            step = nxt
        assert reached == full(n)
    if prime:
        for i, j in combinations(range(n), 2):
            s = todo = (1 << i) | (1 << j)
            while todo and s != full(n):
                t = (todo & -todo).bit_length()-1
                todo ^= 1 << t
                new = ((a[i] ^ a[t]) | (b[i] ^ b[t])) & ~s
                s |= new
                todo |= new
            assert s == full(n)
        assert len(set(map(int.bit_count, a))) > 1
        assert any((a[i] & a[j]).bit_count() != (b[i] & b[j]).bit_count()
                   for i in range(n) for j in range(n))


# Low coefficients first.
def trim(p):
    p = list(p)
    while len(p) > 1 and not p[-1]:
        p.pop()
    return tuple(p)


def add(p, r, c=1, shift=0):
    b = list(p) + [0]*max(0, len(r)+shift-len(p))
    for i, v in enumerate(r):
        b[i+shift] += c*v
    return trim(b)


def mul(p, r):
    b = [0]*(len(p)+len(r)-1)
    for i, v in enumerate(p):
        for j, w in enumerate(r):
            b[i+j] += v*w
    return trim(b)


def ev(p, x):
    y = 0
    for c in reversed(p):
        y = y*x+c
    return y


def translate(p, t):
    return trim(sum(p[k]*comb(k, j)*t**(k-j) for k in range(j, len(p)))
                for j in range(len(p)))


def log_series(p, m):
    assert p[0] == 1
    a = [0]
    for k in range(1, m+1):
        v = k*p[k] if k < len(p) else 0
        a.append(F(v-sum((k-j)*p[j]*a[k-j] for j in range(1, min(k, len(p)))), k))
    return a


def log_powers(p, m):
    h, b = add(p, (1,), -1), (1,)
    ans = [F(0)]*(m+1)
    for k in range(1, m+1):
        b = trim(mul(b, h)[:m+1])
        if b == (0,):
            break
        for i, x in enumerate(b):
            ans[i] += F((-1)**(k+1)*x, k)
    return ans


def sturm(p, a, b):
    def rem(f, g):
        while len(f) >= len(g) and f != (0,):
            f = add(f, g, -F(f[-1], g[-1]), len(f)-len(g))
        return tuple(-x for x in f)
    chain = [p, trim(i*p[i] for i in range(1, len(p)))]
    while True:
        r = rem(*chain[-2:])
        if r == (0,):
            break
        chain.append(r)

    def changes(t):
        signs = [v > 0 for f in chain if (v := ev(f, t))]
        return sum(x != y for x, y in zip(signs, signs[1:]))
    assert ev(p, a) and ev(p, b)
    return changes(a)-changes(b)


def disk(p, radius):
    # Schur test on x^m p(radius/x), in descending order.
    a, b = radius.numerator, radius.denominator
    assert all(int(v) == v for v in p)
    f = [int(v)*a**i*b**(len(p)-1-i) for i, v in enumerate(p)]
    while len(f) > 1:
        if abs(f[0]) <= abs(f[-1]):
            return False
        g = [f[0]*v - f[-1]*w for v, w in zip(f, reversed(f))][:-1]
        d = gcd(*g)
        f = [v//d for v in g]
    return True


def routh_disk(p, r):
    # z=r(1+s)/(1-s) maps the open right half-plane outside the disk.
    n = len(p)-1
    b = (0,)
    for i, c in enumerate(p):
        term = mul(tuple(comb(i, j) for j in range(i+1)),
                   tuple((-1)**j*comb(n-i, j) for j in range(n-i+1)))
        b = add(b, term, c*r**i)
    if len(b) != n+1:
        return False
    a = [F((-1)**i*x) for i, x in enumerate(b)][::-1]
    if a[0] < 0:
        a = [-x for x in a]
    rows = [a[::2]+[0], a[1::2]+[0, 0]]
    for _ in range(n-1):
        u, v = rows
        if min(u[0], v[0]) <= 0:
            return False
        rows = [v, [u[i]-u[0]*v[i]/v[0] for i in range(1, min(len(u), len(v)))]+[0]]
    return min(rows[0][0], rows[1][0]) > 0


def gas(a, cs, sign):
    by = [[] for _ in a]
    for s, k in Counter(map(mask, cs)).items():
        by[(s & -s).bit_length()-1].append((s, k))

    @lru_cache(None)
    def solve(s):
        if not s:
            return (1,)
        i = (s & -s).bit_length()-1
        z = solve(s ^ (1 << i))
        for u, k in by[i]:
            if u & s == u:
                z = add(z, solve(s ^ u), sign*k, u.bit_count())
        return z
    return solve(full(len(a)))


def permutation_sum(a, signed):
    dp = {0: (1,)}
    for i, row in enumerate(a):
        nxt = {}
        for s, p in dp.items():
            for j in bits((row | (1 << i)) & ~s):
                t = s | (1 << j)
                sign = (-1)**((s >> (j+1)).bit_count() + (j != i)) if signed else 1
                nxt[t] = add(nxt.get(t, (0,)), p, sign, int(j != i))
        dp = nxt
    return dp[full(len(a))]


def independence(h, x, s=None):
    @lru_cache(None)
    def rec(t):
        if not t:
            return 1
        i = (t & -t).bit_length()-1
        u = t ^ (1 << i)
        return rec(u) + x[i]*rec(u & ~h[i])
    return rec(full(len(h)) if s is None else s)


def countdown(d, x):
    # Product trace, independent of conflict-graph deletion.
    total = 0
    for start in range(d+1):
        u = [int(i == start) for i in range(d+1)]
        for t in x:
            u = [u[0]+u[1]] + u[2:] + [t*u[0]]
        total += u[start]
    return total


def ind_poly(h):
    @lru_cache(None)
    def rec(t):
        if not t:
            return (1,)
        i = (t & -t).bit_length()-1
        u = t ^ (1 << i)
        return add(rec(u), rec(u & ~h[i]), 1, 1)
    return rec(full(len(h)))


def dag_shift(a):
    # Source inclusion-exclusion, in w=1+lambda.
    @lru_cache(None)
    def rec(s):
        if not s:
            return (1,)
        p = (0,)
        for t in subs(s):
            r = s ^ t
            f = sum((a[i] & r).bit_count() for i in bits(t))
            p = add(p, rec(r), (-1)**(t.bit_count()-1), f)
        return p
    return rec(full(len(a)))


def dag_direct(a):
    es = edges(a)
    ce = [sum(1 << es.index(e) for e in zip(c, c[1:]+c[:1])) for c in cycles(a)]
    m = len(es)
    z, b = [0]*(m+1), [0]*(m+1)
    for s in range(1 << m):
        u = 0
        for c in ce:
            if c & s == c:
                u |= c
        if not u:
            z[s.bit_count()] += 1
        if u == s:
            blocks = [{i} for i in range(len(a))]
            for k in bits(s):
                i, j = es[k]
                hits = [t for t in blocks if i in t or j in t]
                blocks = [t for t in blocks if t not in hits] + [set.union(*hits)]
            b[s.bit_count()] += (-1)**(s.bit_count()-len(a)+len(blocks))
    z = trim(z)
    check = (0,)
    for k, x in enumerate(z):
        check = add(check, [(-1)**i*comb(m-k, i) for i in range(m-k+1)], x, k)
    assert check == trim(b)
    return z


def ursell(cs, order, sign):
    # Multisets of polymers. Compute connected signs by the component at 0.
    total = [F(0)]*(order+1)
    sets = list(map(mask, cs))
    for k in range(1, order//min(map(len, cs))+1):
        for idx in combinations_with_replacement(range(len(cs)), k):
            m = sum(len(cs[i]) for i in idx)
            if m > order:
                continue
            h = conflicts([sets[i] for i in idx])
            free = [int(all(not h[i] & s for i in bits(s))) for s in range(1 << k)]
            u = [0]*(1 << k)
            for s in range(1, 1 << k):
                u[s] = free[s]-sum(u[t]*free[s ^ t] for t in subs(s)
                                   if t != s and t & (s & -s))
            assert (-1)**(k-1)*u[-1] >= 0
            total[m] += F(sign**k*u[-1], prod(factorial(v) for v in Counter(idx).values()))
    return total


def exp_bounds(x):
    assert 0 <= x < 8
    lo = sum(x**k/factorial(k) for k in range(21))
    return lo, lo + x**21/factorial(21)/(1-x/22)


def interval_audits():
    for q, d in [(q, 1) for q in range(2, 10)] + [(q, 2) for q in range(2, 7)] + [(2, 3)]:
        a = interval(q, d)
        n, g = len(a), q+1
        cs = cycles(a)
        assert min(map(len, cs)) == g
        count = sum(len(c) == g for c in cs)
        assert g*count == n*comb(q+d-1, q)
        z, plus = [gas(a, cs, s) for s in (-1, 1)]
        assert z == permutation_sum(a, True) and plus == permutation_sum(a, False)
        assert ev(z, -q) % q == 1
        assert disk(z, F(99, 100*d)) and not disk(z, F(1, d))
        assert disk(plus, F(1, d)) == (d > 1)
        assert routh_disk(z, F(1, 2*d)) and routh_disk(plus, F(1, 2*d))
        logz = log_series(z, 64)
        assert log_series(plus, 64) == log_powers(plus, 64)
        step = [1]+[0]*(n-1)
        for k in range(1, 65):
            step = [sum(step[(i-j) % n] for j in range(1, d+1)) for i in range(n)]
            assert -k*logz[k] == n*step[0]
        if len(cs) <= 30:
            for sign, p in [(-1, z), (1, plus)]:
                assert ursell(cs, 3*g, sign) == log_series(p, 3*g)
        if n <= 10:
            b = dag_shift(a)
            dag = translate(b, 1)
            assert len(b)-1 == n*d-d*(d+1)//2 and b[0] == (-1)**(n-1)
            assert sum(map(abs, b)) <= n**(n+1)
            if n*d <= 16:
                assert dag == dag_direct(a)
            t = log_series(dag, g)
            assert all(t[k] == F(n*d*(-1)**(k-1), k) for k in range(1, g))
            assert t[g] == F(n*d*(-1)**(g-1), g)-count
            r = F(1, 4*d)
            assert disk(dag, r) and routh_disk(dag, r)
            assert not disk(dag, F(2)) and not routh_disk(dag, F(2))
        check_game(a, q, [F(1, n)]*n, [F(1, n)]*n, 1)
    print("cycle/permanent, connected Ursell, order-64 logs, DAG and disk certificates OK")


def test_packing():
    for q in range(2, 14):
        for d in range(1, 6):
            n = q*d+1
            h = out(interval(q, d))
            p = (1,)+tuple(F(n*comb(n-d*k, k), n-d*k)
                            for k in range(1, n//(d+1)+1))
            assert p == ind_poly(h)
            assert sturm(p, -1-max(p), 0) == len(p)-1
            # Exact neighborhood polynomial, geometric and rational comparisons.
            s = h[0] | 1
            coeff = sum(d < i+j < n-d for i in range(1, d+1) for j in range(1, d+1))
            for x in [F(1, d), F(1, 2*d)]:
                assert independence(h, [x]*n, s) == 1+(2*d+1)*x+coeff*x*x
            db = F((2*d)**(2*d), (2*d+1)**(2*d+1))
            elo, ehi = exp_bounds(F(1))
            assert F(1, 2*d+1)/elo < db
            lo, hi = F(0), F(1, 2*d+1)
            for _ in range(32):
                mid = (lo+hi)/2
                if coeff*mid*mid < (1-(2*d+1)*mid)**2/4:
                    lo = mid
                else:
                    hi = mid
            assert db < lo and disk(p, lo)
            if coeff:
                assert disk(p, hi)
            else:
                assert not disk(p, hi)
            critical = F(1, 2*d-1)
            assert all(row.bit_count()*critical/(1+critical) == 1 for row in h)
            if n <= 10:
                radii = [F(i+1, n*(n+1)) for i in range(n)]
                for t in subs(full(n)):
                    act = [-x if t >> i & 1 else 0 for i, x in enumerate(radii)]
                    assert independence(h, act, t) == countdown(d, act) > 0
                assert independence(h, [-F(1, n)]*n) == ev(p, -F(1, n))
        # Continuum polynomial on the t=d*lambda scale.
        limit = (1,) + tuple(F(q*(q-k)**(k-1), factorial(k)) for k in range(1, q))
        assert sturm(limit, -1-max(limit)/limit[-1], 0) == q-1
    print("out-packing, Sturm counts, Shearer polydisks and optimized uniform criteria OK")


def cluster_criteria():
    # At d=2 all cycles meet. Distinguish KP, Dobrushin, FP by rational witnesses.
    elo, ehi = exp_bounds(F(1))
    for q in range(2, 7):
        a = interval(q, 2)
        cs = cycles(a)
        lens = list(map(len, cs))
        assert min(lens)*2 > len(a)
        u, v = F(0), F(1, 2)
        for _ in range(24):
            x = (u+v)/2
            if ehi*sum(x**l for l in lens) < 1:
                u = x
            else:
                v = x
        assert elo*sum(v**l for l in lens) > 1
        assert sum(F(1, 2)**l for l in lens) == 1
        p = [u**l for l in lens]
        mu = [ehi*y for y in p]
        assert sum(mu) < 1 and prod(1+y for y in mu) < ehi
        assert prod(1+ehi*v**l for l in lens) < ehi
        assert sum(v**l for l in lens) < 1
    # A nonclique example. Direct neighborhood checks including nonlinear FP.
    a = interval(2, 3)
    cs = cycles(a)
    h = conflicts(list(map(mask, cs)))
    n = len(h)
    p = [F(1, 6)**len(c) for c in cs]
    mu = [2*x for x in p]
    for i in range(n):
        s = h[i] | (1 << i)
        fp = independence(h, mu, s)
        db = prod(1+mu[j] for j in bits(s))
        kp = exp_bounds(sum(mu[j] for j in bits(s)))[1]
        assert fp < db < kp < 2
        assert sum(p[i]/(1+p[i]) for _ in bits(h[i])) < 1
    # Rounded-down FP iteration. A universal vertex and two disjoint neighbors
    # impose a finite upper bound on any feasible supersolution.
    u = next(i for i in range(n) if h[i].bit_count() == n-1)
    i, j = next((i, j) for i, j in combinations(range(n), 2) if not h[i] >> j & 1)
    pairs = [(i, j) for i, j in combinations(range(n), 2) if not h[i] >> j & 1]
    neighborhoods = [r | (1 << k) for k, r in enumerate(h)]
    pairlists = [[(x, y) for x, y in pairs if s >> x & 1 and s >> y & 1]
                 for s in neighborhoods]
    scale = 10**15
    p = [F(333, 1000)**len(c) for c in cs]
    y = [0]*n
    for _ in range(160):
        y = [p[k].numerator*(scale**2 + scale*sum(y[x] for x in bits(s))
                             + sum(y[x]*y[z] for x, z in pairlists[k]))
             // (scale*p[k].denominator) for k, s in enumerate(neighborhoods)]
        if y[u]*p[u]*p[i]*p[j] > scale:
            break
    assert y[u]*p[u]*p[i]*p[j] > scale
    assert disk(gas(a, cs, -1), F(333, 1000))
    print("rational KP bounds, Dobrushin products, FP feasibility and obstruction OK")


def critical_laws():
    # Recover the optimizing log-Jacobian balance without evaluating a log.
    for q in range(2, 11):
        k = q+1
        es = edges(interval(q, 1))
        for i in range(k):
            path = [i]+list(range(k+i*q, k+(i+1)*q))+[i]
            es.extend(zip(path, path[1:]))
        a = graph(k*k, es)
        cc = cycles(a)
        assert len(cc) == k+1 and all(len(c) == k for c in cc)
        cc.sort(key=lambda c: -len(set(c) & set(range(k))))
        h = conflicts(list(map(mask, cc)))
        assert h == (full(k+1)^1,)+(1,)*k
        sets = [r | (1 << i) for i, r in enumerate(h)]
        # Inhomogeneous FP threshold, with all local marginal probabilities
        # recovered by deleting closed neighborhoods.
        c = F(2, k-2)
        mu = [c]+[F(1)]*k
        z = [independence(h, mu, s) for s in sets]
        p = [x/y for x, y in zip(mu, z)]
        assert p == [c/(c+2**k)]+[1/(2+c)]*k
        pi = [F(1)]+[2**(k-1)*(2+c)/((c+2**k)*(1+c))]*k
        for j, r in enumerate(sets):
            assert sum(pi[i]*mu[j]*independence(h, mu, sets[i] & ~r)/z[i]
                       for i in bits(r)) == pi[j]
        assert independence(h, [-x for x in p]) == (1-p[1])**k-p[0] > 0
        # Both explicit entropy optimizers for a nonconstant left vector.
        masses = [sum(pi[i] for i in bits(s)) for s in sets]
        kp = [v/m for v, m in zip(pi, masses)]
        db = [v/(m-v) for v, m in zip(pi, masses)]
        for j, s in enumerate(sets):
            assert kp[j]*masses[j] == db[j]*masses[j]/(1+db[j]) == pi[j]
            lo, hi = exp_bounds(sum(kp[i] for i in bits(s)))
            assert 0 < kp[j]/hi < kp[j]/lo < 1
            assert 0 < db[j]/prod(1+db[i] for i in bits(s)) < 1
    print("inhomogeneous critical equations and balanced FP, KP, Dobrushin laws OK")


def substitute(b, children):
    sizes = list(map(len, children))
    start = [sum(sizes[:i]) for i in range(len(b))]
    es = [(start[i]+x, start[i]+y) for i, h in enumerate(children) for x, y in edges(h)]
    es += [(start[i]+x, start[j]+y) for i, j in edges(b)
           for x in range(sizes[i]) for y in range(sizes[j])]
    return graph(sum(sizes), es), start


def det(m):
    return sum((-1)**sum(x > y for i, x in enumerate(p) for y in p[i+1:])
               * prod(row[j] for row, j in zip(m, p)) for p in permutations(range(len(m))))


def sub_gases(b, children, z):
    # Evaluate both identities on more nodes than the degree.
    minors, pencil = [], []
    for i, h in enumerate(children):
        n = len(h)
        k = [[int(x == y)-z*(h[x] >> y & 1) for y in range(n)] for x in range(n)]
        di = det(k)
        ci = det([[t+1 for t in row] for row in k])-di
        pencil.append([di*(i == j)-z*ci*(b[i] >> j & 1) for j in range(len(b))])
        minors.append([sum(prod(int(x == y)+z*(h[x] >> y & 1) for x, y in zip(xs, ys))
                           for xs in combinations(range(n), r) for ys in permutations(range(n), r))
                       for r in range(n, -1, -1)])
    total = 0
    es = edges(b)
    for f in product(*(range(1+min(len(children[i]), len(children[j]))) for i, j in es)):
        ro, co = [0]*len(b), [0]*len(b)
        for (i, j), k in zip(es, f):
            ro[i] += k
            co[j] += k
        if ro != co or any(k >= len(m) for k, m in zip(ro, minors)):
            continue
        num = prod(factorial(k)**2 for k in ro)
        den = prod(factorial(k) for k in f)
        assert not num % den
        total += z**sum(f)*(num//den)*prod(m[k] for k, m in zip(ro, minors))
    return det(pencil), total


def sub_dag(b, children):
    n = sum(map(len, children))
    ans = Counter()
    for k in range(1, n+1):
        profiles = []
        for h in children:
            p = Counter()
            for word in product(range(k), repeat=len(h)):
                p[tuple(word.count(j) for j in range(k)),
                  sum(word[x] < word[y] for x, y in edges(h))] += 1
            profiles.append(list(p.items()))
        for choice in product(*profiles):
            if any(all(not m[t] for (m, _), _ in choice) for t in range(k)):
                continue
            f = sum(s for (_, s), _ in choice)
            f += sum(choice[i][0][0][x]*choice[j][0][0][y] for i, j in edges(b)
                     for x, y in combinations(range(k), 2))
            ans[f] += (-1)**(n-k)*prod(c for _, c in choice)
    return trim(ans[i] for i in range(max(ans)+1))


def check_substitution():
    for b, hs in [
        (interval(2, 1), [interval(2, 1), (2, 0), (0,)]),
        (graph(3, [(0, 1), (2, 1)]), [(0,), (0, 0), (2, 0)]),
        (interval(3, 1), [(0, 0), (0,), (0,), (0, 0)])]:
        a, start = substitute(b, hs)
        cs = cycles(a)
        pol = [gas(a, cs, s) for s in (-1, 1)]
        for z in range(-2, len(a)):
            assert sub_gases(b, hs, z) == tuple(ev(p, z) for p in pol)
        assert sub_dag(b, hs) == dag_shift(a)
        x = [F(-i-1, 3*len(a)**2) for i in range(len(a))]
        y = []
        for i, h in enumerate(hs):
            act = x[start[i]:start[i]+len(h)]
            y.append(sum(act) if b[i] else independence(out(h), act)-1)
        assert independence(out(a), x) == independence(out(b), y)
    print("signed/positive substitution, DAG ordered profiles and sink-cell packing OK")


def score(a, q, w):
    return [w[i]+q*sum(w[j] for j in bits(r)) for i, r in enumerate(a)]


def check_game(a, q, w, p, value):
    assert sum(w) == sum(p) == 1 and min(w+p) >= 0
    assert min(score(a, q, w)) == max(score(rev(a), q, p)) == value


def exact_game(a, q):
    # Bland pivots on the packing LP. The two strategies are rechecked
    # directly, independently of the optimality logic of the tableau.
    n = len(a)
    rows = [[F((i == j)+q*(r >> i & 1)) for j, r in enumerate(a)]
            + [F(i == j) for j in range(n)] + [F(1)] for i in range(n)]
    rows.append([F(-1)]*n+[F(0)]*(n+1))
    basis = list(range(n, 2*n))
    while min(rows[-1][:-1]) < 0:
        j = next(j for j, v in enumerate(rows[-1][:-1]) if v < 0)
        _, _, i = min((r[-1]/r[j], basis[i], i) for i, r in enumerate(rows[:-1])
                      if r[j] > 0)
        pivot = rows[i][j]
        rows[i] = [v/pivot for v in rows[i]]
        basis[i] = j
        for k, row in enumerate(rows):
            if k != i and row[j]:
                rows[k] = [u-row[j]*v for u, v in zip(row, rows[i])]
    total = rows[-1][-1]
    p = [F(0)]*n
    for i, j in enumerate(basis):
        if j < n:
            p[j] = rows[i][-1]/total
    w = [v/total for v in rows[-1][n:2*n]]
    check_game(a, q, w, p, 1/total)
    return 1/total


def induced(a, keep):
    return graph(len(keep), ((i, j) for i, x in enumerate(keep)
                             for j, y in enumerate(keep) if a[x] >> y & 1))


def pressure_det(a, w, q):
    return det([[int(i == j) - q*w[j]/(1-w[j])*(r >> j & 1)
                 for j in range(len(a))] for i, r in enumerate(a)])


def bouquet(q, k):
    es = []
    for i in range(k):
        branch = [0]+list(range(1+i*q, 1+(i+1)*q))+[0]
        es.extend(zip(branch, branch[1:]))
    return graph(k*q+1, es)


def majorants(cs, q):
    return [F(q, len(c)-1)**len(c) for c in cs]


def diamond_ring(q):
    L, m = 4*q+1, q+4
    es = []
    for i in range(L):
        u = i*m
        es += [(u+j, u+(j+1) % (q+2)) for j in range(q+2)]
        es += [(u, u+m-2), (u+m-2, u+m-1), (u+m-1, u+3), (u, (u+m) % (L*m))]
    return graph(m*L, es)


def pressure_tests():
    for q in range(2, 10):
        a = bouquet(q, 3)
        audit_graph(a, q)
        assert exact_game(a, q) < 1
        cs = cycles(a)
        assert len(cs) == 3 and set(majorants(cs, q)) == {1}
        # Every union of petals meeting the pair condition is a single petal.
        for group in subs(full(len(cs))):
            vs = set().union(*(set(cs[i]) for i in bits(group)))
            pairwise = all(any(x in c and y in c for c in cs) for x, y in combinations(vs, 2))
            assert pairwise == (group.bit_count() == 1)
        g = q+1
        w = [F(i+1, len(a)*(len(a)+1)//2) for i in range(len(a))]
        z = [prod(q*w[i]/(1-w[i]) for i in c) for c in cs]
        assert sum(z) < 1 and sum((sum(w[i] for i in c[1:])/(1-w[0]))**q for c in cs) < 1
        if q <= 3:
            h = bouquet(q, 2)
            s = [F(1, len(h))]*len(h)
            y = s.copy()
            y[1], y[-1] = 2*s[1], F(0)
            assert pressure_det(h, s, q) > pressure_det(h, y, q) > 0
        # Strong irreducible scalar vs local-neighborhood obstruction.
        ell = 4*q+1
        h, b = F(q, q+1)**(q+2), F(1, 4)**ell
        assert 2*ell*h > 1 and 2*h*exp_bounds(F(1))[0] > 1
        assert (1-2*h)**ell > b
        if q <= 5:
            ring = diamond_ring(q)
            audit_graph(ring, q)
            if len(ring) <= 60:
                assert exact_game(ring, q) < 1
            cc = cycles(ring)
            assert Counter(map(len, cc)) == {q+2: 2*ell, ell: 1}
            # Eliminate the center first to avoid an exponential state space.
            cc.sort(key=len, reverse=True)
            hh = conflicts(list(map(mask, cc)))
            assert independence(hh, [-b]+[-h]*(2*ell)) == (1-2*h)**ell-b
        # An actual boundary law of independent random successors.
        a = interval(q, 2)
        cc = cycles(a)
        w = [F(i+1, len(a)*(len(a)+1)//2) for i in range(len(a))]
        r = [prod(w[i]/sum(w[j] for j in bits(a[i])) for i in c) for c in cc]
        assert sum(r) == 1  # clique
        assert all(prod(q*w[i]/(1-w[i]) for i in c) <= cap
                   for c, cap in zip(cc, majorants(cc, q)))
        u = [F(1, g)]*g
        check_game(interval(q, 1), q, u, u, 1)
        # Both equality types, including proper support on a terminal cycle.
        sink = graph(g, [(i, 0) for i in range(1, g)])
        point = [F(1)]+[F(0)]*q
        check_game(sink, q, point, point, 1)
        ext = graph(g+1, edges(interval(q, 1))+[(g, 0), (g, 1)])
        check_game(ext, q, u+[F(0)], u+[F(0)], 1)
        assert exact_game(graph(g+1, edges(ext)[:-1]), q) < 1
    print("pressure transfers, pair-covered supports, sunflower and Shearer separation OK")


def trunk(q, m):
    n = q+m
    return graph(n, [(i, (i+1) % n) for i in range(n)] + [(i, m) for i in range(m)])


def avoid(a, t):
    m = len(edges(a))
    return (1-t)**m * ev(dag_shift(a), 1/(1-t))


def sink_tests():
    for q in range(2, 11):
        for m in (2, 4, q+2):
            a = trunk(q, m)
            n = len(a)
            audit_graph(a, q)
            assert exact_game(a, q) < 1
            assert max(r.bit_count() for r in rev(a))*q+1 > n
            # For the chain with every exit, exposure of the first i chain
            # vertices gives a recursion for the path to the first trunk vertex.
            def weights(t):
                route = 0
                x = []
                for i in range(m):
                    x.append((1-t)**(a[i].bit_count()-1)*(1-t**q*route))
                    route = t+(1-t)*t*route
                return x+[F(1)]*q
            lo, hi = F(0), F(1)
            for _ in range(32):
                mid = (lo+hi)/2
                if sum(weights(mid)) > q+1:
                    lo = mid
                else:
                    hi = mid
            assert sum(weights(lo)) > q+1 > sum(weights(hi))
            upper = score(rev(a), q, weights(lo))
            assert upper[0] < q+1
            if n <= 8:
                t = F(2, 5)
                for i, u in enumerate(weights(t)):
                    sub = induced(a, [j for j in range(n) if i != j])
                    assert u == (1-t)**(a[i].bit_count()-1)*avoid(sub, t)
    print("DAG deletion laws, rational crossing brackets, prime reverse fans OK")


def cyclic_block_tests():
    for q in range(2, 10):
        for h in (q+1, q+3):
            # b=0, W=1,...,h with x0=1, trunk=h+1,...,h+q.
            n = h+1+q
            es = [(i, i % h+1) for i in range(1, h+1)]
            es += [(0, i) for i in range(1, h+1)]
            es += [(i, h+1) for i in range(h+1) if i != 1]
            es += [(i, (i+1) % n) for i in range(h+1, n)]
            a = graph(n, es)
            audit_graph(a, q)
            assert exact_game(a, q) < 1
            cs = cycles(a)
            assert min(map(len, cs)) == q+1 and max(map(len, cs)) == n
            assert any(len(c) == q+1 and 0 in c for c in cs)
            block = induced(a, list(range(h+1)))
            assert [len(c) for c in cycles(block)] == [h]
            leading = 0
            for x in range(h+1):
                left = [set(zip(c, c[1:]+c[:1])) for c in cs if x not in c]
                common = set.intersection(*left)
                assert common  # tau(D-x)=1
                if a[x].bit_count() == 1:
                    leading += len(common)
                if n <= 8:
                    sub = induced(a, [i for i in range(n) if i != x])
                    z = translate(dag_shift(sub), 1)
                    assert len(z)-1 == len(edges(sub))-1 and z[-1] == len(common)
            assert leading == q < h
    print("cyclic blocks, feedback leading terms and strict rational game certificates OK")


def blind(q):
    g = q+1
    es = []
    for i in range(g):
        b, c = 3*i, 3*((i+1) % g)
        es += [(b+1, b), (b+2, b)]
        es += [(b+x, c+y) for x in range(3) for y in range(3) if (x, y) != (0, 2)]
    return graph(3*g, es)


def blindness_tests():
    for q in range(2, 15):
        a = blind(q)
        g = q+1
        b = rev(a)
        audit_graph(a, q)
        audit_graph(b, q)
        assert len(edges(a)) == 10*g
        assert out(a) == out(b)
        h = ind_poly(out(a))
        assert h == tuple(F(g*comb(g-k, k)*3**k, g-k) for k in range(g//2+1))
        u = [F(1, g), F(0), F(0)]*g
        v = [F(0), F(1, 2*g), F(1, 2*g)]*g
        check_game(a, q, u, u, 1)
        check_game(b, q, v, v, F(2*q+1, 2*g))
        if len(a) <= 12:
            ca, cb = cycles(a), cycles(b)
            assert {(c[0],)+c[:0:-1] for c in ca} == set(cb)
            for sign in (-1, 1):
                z = gas(a, ca, sign)
                assert z == gas(b, cb, sign) == permutation_sum(b, sign < 0)
                assert log_powers(z, 64) == log_series(z, 64)
            assert dag_shift(a) == dag_shift(b)
    print("prime reversal, four polynomial identities and exact minimax strategies OK")


def main():
    interval_audits()
    test_packing()
    cluster_criteria()
    critical_laws()
    check_substitution()
    pressure_tests()
    sink_tests()
    cyclic_block_tests()
    blindness_tests()
    rss = getrusage(RUSAGE_SELF).ru_maxrss
    assert rss < 600000
    print("PASS | exact integer/Fraction audits | peak RSS", rss, "KiB")


if __name__ == "__main__":
    main()

