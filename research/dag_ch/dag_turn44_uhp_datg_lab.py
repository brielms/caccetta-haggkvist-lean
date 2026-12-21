"""Turn 44. Exact symbolic checks and finite adversarial experiments."""
from fractions import Fraction as Q
import sympy as sp


# Strike 2. Relay payments, unrestricted graph families, and a cloning obstruction.
def relay_sets(A):
    n = len(A)
    O = [{j for j in range(n) if row >> j & 1} for row in A]
    assert all(i not in O[i] and i not in O[j] and not (O[j] & {a for a in range(n) if i in O[a]})
               for i in range(n) for j in O[i])
    return O


def relay_targets(O):
    result = []
    for S in O:
        reach = {i: {i} | (O[i] & S) for i in S}
        for j in S:
            for i in S:
                if j in reach[i]:
                    reach[i] |= reach[j]
        result.append({frozenset(T) for T in reach.values() if all(T == reach[a] for a in T)})
    return result


def relay_prime(O):
    n = len(O)
    full = (1 << n)-1
    out = [sum(1 << j for j in S) for S in O]
    inc = [sum(1 << j for j in range(n) if i in O[j]) for i in range(n)]
    for i in range(n):
        for j in range(i):
            todo, seen = 1 << j, 1 << i
            while todo and seen != full:
                a = (todo & -todo).bit_length()-1
                seen |= 1 << a
                todo = (todo | (out[i] ^ out[a]) | (inc[i] ^ inc[a])) & ~seen
            if seen != full:
                return False
    return True


def relay_forced(O, T, i):
    # Dual obstruction against every first-price choice and every circulation.
    H, = T[i]
    assert 1 < len(H) < 16 and all(O[a] & H for a in H)
    return any(T[a].isdisjoint(T[b]) for a in H for b in H if a != b)


def relay_rows(O, v, d, M, X):
    n = len(v)
    assert all(sum(M[i]) == d and all(
        0 <= M[i][j] <= v[j]*((i == j)+3*(j in O[i])) and
        (i == j or (M[i][j] > 0) == (j in O[i])) for j in range(n)) for i in range(n))
    b = [3*sum(v)-d-Q(sum(v[j]*M[j][i] for j in range(n)), v[i])-sum(M[i][j] for j in X)
         for i in range(n)]
    cost = (3*sum(v)-d)*sum(v[i] for i in X)-sum(
        (1+(i in X))*v[i]*sum(M[i][j] for j in X) for i in range(n))
    assert cost == sum(v[i]*b[i] for i in X)
    return b, cost


def relay_mirror():
    O = relay_sets([1638,7612,4440,12320,8320,6480,4752,10504,13312,6554,6232,12292,8208,1])
    T = relay_targets(O)
    assert relay_prime(O) and relay_forced(O,T,0)
    n = len(O)
    B = sp.Matrix([[int(i == j)+3*(j in O[i]) for j in range(n)] for i in range(n)])
    d = 4477292
    p = B.inv()*sp.ones(n,1)
    v = [int(t*d) for t in p]
    assert min(v)>0 and sum(v)==4630537 and B*sp.Matrix(v)==d*sp.ones(n,1)
    dual = B.T.inv()*sp.ones(n,1)
    assert min(dual)>0 and sum(dual)==Q(sum(v),d)
    assert B.T*(dual/sum(dual)) == Q(d,sum(v))*sp.ones(n,1)
    assert Q(d,sum(v))<1
    # Mirror14: exact primal and dual optima for the relaxed unmarking test.
    for i,primal,dual0,expected in [
        (0,[0,Q(31,378),Q(5,189),0,Q(257,1134),Q(5,189),Q(37,378),0,0,Q(2,27),Q(5,189),0,0,1],
         [Q(257,378),Q(37,126),Q(5,63),0,0,Q(5,63),Q(31,126),0,0,Q(2,9),Q(5,63),0,0,0],Q(635,378)),
        (1,[Q(91,369),0,0,Q(1,41),Q(9,41),0,0,0,Q(1,41),Q(278,1107),0,Q(1,41),Q(8,123),Q(32,123)],
         [0,0,Q(11,41),Q(6,41),Q(18,41),Q(13,41),0,Q(17,41),0,0,Q(11,41),0,0,0],Q(76,41)),
        (9,[Q(877,3402),0,0,Q(5,189),Q(2,27),0,Q(2525,10206),Q(31,378),Q(5,189),0,0,Q(5,189),Q(37,378),Q(257,1134)],
         [0,Q(257,378),0,Q(5,63),Q(2,9),0,0,Q(37,126),Q(5,63),0,0,Q(5,63),Q(31,126),0],Q(635,378))]:
        col=3*sp.ones(n,1)-B[:,i]-sp.eye(n)[:,i]/2
        X,Y=sp.Matrix(primal),sp.Matrix(dual0)
        assert min(X)>=0 and min(Y)>=0 and min(B*X)>=1 and min(col-B.T*Y)>=0
        assert col.dot(X)==sum(Y)==expected<2
    M = [[int(B[i,j])*v[j] for j in range(n)] for i in range(n)]
    b, cost = relay_rows(O,v,d,M,set(range(n)))
    assert cost == 3*sum(v)*(sum(v)-d)
    assert {i for i in range(n) if 2*b[i]<v[i]} == {9,13}
    H, = T[9]
    assert H == {3,4,7,8,11,12} and T[13] == {frozenset({0})}
    triple = {3,8,11}
    assert {i for i in range(n) if frozenset({13}) in T[i]} == H
    assert all(T[i] == {frozenset({13})} for i in H)
    assert O[7] & H == triple and all(O[i] & H == {12} for i in triple)
    assert O[12] & H == {4} and O[4] & H == {7}
    assert Q(1,3) < Q(16-6,16-6)  # 3 rho <= 1, 16 alpha + 6 rho <= 6
    assert 16*(1-Q(1,3))+6*Q(1,3)>6
    assert all(not (O[12] & O[i] & H) for i in triple)
    assert all(not (O[a] & O[b] & H) for a in H for b in O[a] & H)
    # Exact prices, all three blocks. Powers are extended by zero off the target.
    lam = {a: Q(1,4*(3 if a in triple else 1)) for a in H}
    assert sum(lam.values()) == 1
    h = {a: sum(lam[i]*int(B[i,a]) for i in H) for a in H}
    assert max(h.values()) == 1 and set(h[i] for i in triple) == {Q(5,6)}
    assert H.isdisjoint({0,13})
    # Audit the nonlinear replacement, including all partial occupations of H.
    Z = set().union(*(O[a]-{13} for a in [13]))
    assert Z == {0}
    for mask in range(1 << len(H)):
        Y = {i for a,i in enumerate(sorted(H)) if mask >> a & 1}
        e = sum(v[i] for i in H-Y)
        for head_in in [False, True]:
            X = Y | ({13} if head_in else set())
            bx, _ = relay_rows(O,v,d,M,X)
            val = sum(v[i] for i in Y)
            arc_mass = sum(v[i]*v[j] for i in Y for j in Y & O[i])
            assert 4*arc_mass <= val**2
            correction = 0
            for i in Y:
                m = sum(v[a] for a in O[i] & Y)
                f = sum(v[a] for a in Y-{i} if a not in O[i] and i not in O[a])
                e13 = 0 if head_in else v[13]
                Q3 = bx[i]-v[i]+d-3*v[0]
                c = Q3-e13-m-Q(f,2)
                assert c >= Q(v[i]+e13,2)+f
                correction += c*v[i]
            assert 2*correction + sum(v[i]**2 for i in Y) >= val**2
            assert d-3*sum(v[a] for a in set().union(*(O[i]-H for i in H)))-e <= sum(h[i]*v[i] for i in Y)
    return cost


def relay_family():
    from random import Random
    rng = Random(441723)
    O = relay_sets([7686,15884,15896,16176,16224,16321,16259,16135,2561,1024,10240,4096,8704,256])
    T = relay_targets(O)
    assert relay_prime(O) and relay_forced(O,T,0)
    p = sp.Matrix([[int(i == j)+3*(j in O[i]) for j in range(14)] for i in range(14)]).inv()*sp.ones(14,1)
    assert min(p)<0 and sum(p)==Q(-484757,363443)
    pairs = {0:(9,11),3:(9,11),4:(9,11),5:(0,13),6:(0,13),7:(0,13)}
    assert set(pairs) == {i for i in range(14) if min(map(len,T[i]))>1}
    for i,(a,b) in pairs.items():
        assert {a,b} <= O[i] and a not in O[b] and b not in O[a] and not O[a] & O[b]
    seen, accepted, blocked = set(), 0, 0
    for d in [4,5,6,7]:
        n = 2**d-1
        S = {1 << j for j in range(d)}
        base = [{(i+j)%n for j in S} for i in range(n)]
        assert len({(a-b)%n for a in S for b in S if a != b}) == d*(d-1)
        for trial in range(17):
            keep = 2+trial%7
            O = [{j for j in base[i] if not trial or i == 0 or j == (i+1)%n or
                  (i in S and j == (2*i)%n) or rng.randrange(10)<keep} for i in range(n)]
            key = tuple(sum(1 << j for j in Y) for Y in O)
            if key in seen:
                continue
            seen.add(key)
            assert relay_sets(key)==O
            T = relay_targets(O)
            assert O[0] == S and T[0]=={frozenset(S)}
            assert all(len(O[i] & O[j]) <= 1 for i in range(n) for j in O[i])
            for i in range(n):
                if min(map(len,T[i])) == 1:
                    continue
                H, = T[i]
                assert H == base[i]
                assert all((j in H)+3*sum(j in O[a] for a in H) <= Q(3*d,2) for j in range(n))
            if not trial:
                assert all(T[i]=={frozenset(O[i])} for i in range(n))
                assert all(O[i]!=O[j] for i in range(n) for j in range(i))
                assert n>1+3*d and 2*(3*n-3*(1+3*d))>=1
            if relay_prime(O):
                accepted += 1
                blocked += int(any(relay_forced(O,T,i) for i in range(n) if min(map(len,T[i]))>1))
    return len(seen), accepted, blocked


def relay_local():
    # Labels i,k,j,r,a,b,y,l,s.
    O = [{1,2,4,5},{2,3,4,5},{3,6},{4,6},{5,6},{2,6},{7,8},{0,1,8},{0,1}]
    assert relay_sets([sum(1 << j for j in Y) for Y in O]) == O
    v = [12,12,30,12,24,30,78,3,228]
    X = {0,1,2,4,5,6,7}
    M = [[v[j]*((i==j)+3*(j in O[i])) for j in range(9)] for i in range(9)]
    for i,j,m0 in [(3,6,216),(4,6,186),(5,6,180),(6,8,213),(7,8,225)]:
        M[i][j]=m0
    b,cost = relay_rows(O,v,300,M,X)
    assert sum(v[i] for i in X)==189 and cost==90873
    assert b[:3]==[-18,-18,531] and {i for i in X if 2*b[i]<v[i]}=={0,1}
    sigma = {}
    for i in X:
        sigma[i], = [j for j in O[i]&X if not O[j]&O[i]&X]
    assert sigma[0]==sigma[1]==2 and sigma[6]==7 and O[2]&X=={6}
    assert {0,1}<=O[7] and 3 in O[1] and 6 in O[3]
    assert not any(not O[1]&O[j] for j in O[1])
    usable = {i:{a for a in O[sigma[i]]&X if i not in O[sigma[a]]} for i in X}
    assert all(not usable[i] and not any(i in usable[j] for j in X) for i in [0,1])
    D = sum(v[i]*(Q(v[i],2)-b[i]) for i in [0,1])
    assert D == 576 and Q(v[2]**2,2)<D<v[2]*b[2]
    independent_bound = 0
    for r in {3,8}:
        P = X-O[r]-set().union(*(O[a] for a in O[r]))
        independent_bound += v[r]*int(bool(P & {1,2}))
    assert independent_bound == 12 < Q(sum(M[i][r] for i in [1,2] for r in {3,8}),3)==24
    # Exact sibling inequalities for every subset of every fiber.
    from itertools import combinations
    for j in X:
        group = {i for i in X if sigma[i]==j}
        for k0 in range(1,len(group)+1):
            for subset in combinations(sorted(group),k0):
                S = set(subset)
                for i in S:
                    M0 = sum(v[a] for a in {3,8} if i not in O[a])
                    u = sum(v[a] for a in X-{i}-O[i]-O[j] if i not in O[a])
                    dx = Q(v[i]+3*sum(v[a] for a in O[i]&X)-sum(M[i][a] for a in X),3)
                    z = [Q(M[a][3]+M[a][8],3) for a in range(9)]
                    assert b[i]-v[i]+v[j] >= 3*(u+dx+M0-z[j])
                    for k in S&O[i]:
                        diff = sum(v[a] for a in S&O[i]-O[k])
                        assert v[i]+3*diff-v[k] <= 3*(u+dx+z[k]-z[i])
    return cost


def relay_algebra():
    a,r,e,z,U,f,x,m,t = sp.symbols('a r e z U f x m t')
    Pj, t_i, t_j, ei, Fi, FiX, di, dj, eps, zi, zj, zk, Xi = sp.symbols(
        'Pj t_i t_j ei Fi FiX di dj eps zi zj zk Xi')
    # R1, R4: M_i=ei+Fi-FiX and u_i=FiX-t_j. Only row conservation is substituted.
    bp = 3*(Fi-t_i+(x/3+t_i+ei-sp.Rational(1,3))+di+eps)
    assert sp.expand(bp-(x-1+3*(Fi+ei+di+eps))) == 0
    assert sp.expand((bp-x+Pj-3*(FiX-t_j+di+ei+Fi-FiX-zj+dj+eps)).subs(
        t_j,(1-Pj)/3+dj-zj)) == 0
    # R9 after inserting the 6/5 averaging estimate, prior to dividing by z_j.
    Q3 = 3*(U+m-zj+dj+eps)
    a0 = sp.Rational(5,3)
    excess = a0*(U+zk-zi-x/3)+f/2-Q3+sp.Rational(4,3)*(Xi-e)
    deduced = zk+sp.Rational(9,5)*(zj-m-dj-eps)-zi-x/3-f/2-sp.Rational(4,5)*(e+U-f-Xi)
    assert sp.expand(excess-a0*deduced) == 0
    assert sp.expand(((3*(e+f)+x+2*m)/2-e-m-f/2)-(e/2+x/2+f))==0
    for alpha, rate in [(sp.Rational(5,3),sp.Rational(23,33)), (sp.Rational(3,2),sp.Rational(8,11))]:
        beta = alpha + sp.Rational(1,2)
        gamma = 3-beta
        kap = beta/gamma
        T = 2*a/(1+kap)
        assert 3*(1-rate)/rate == alpha/(1+gamma/3)
        assert alpha/3*kap>=sp.Rational(1,2)
        assert sp.simplify(T-(1+kap)*T**2/(4*a)-a*gamma/3)==0
        assert sp.simplify((r**2+T*(1-r*z)-T**2/(4*a)).subs(z**2,kap/a) -
                           ((r-T*z/2)**2+a*gamma/3).subs(z**2,kap/a)).subs(z**2,kap/a).simplify()==0
        internal_cap = sp.Rational(6,5) if alpha == a0 else 1
        assert alpha*(3-internal_cap)==3
        assert sp.expand(3*(U+e)+alpha-(alpha*(U+1+rate*e-z-x/3)+f/2)
                         - (alpha*z+gamma*U+(3-alpha*rate)*e+alpha*x/3+(U-f)/2))==0
        assert 0 < T.subs(a,3*(1-rate)/rate) < alpha
        # The upper comparison solution saturates the Volterra inequality.
        comparison = z+t/(2*a)
        assert sp.simplify(a*comparison**2-sp.integrate(comparison,(t,0,t))-a*z**2)==0
    assert Q(5,3)/(3+Q(5,3))==1-Q(9,14)


def run_relay():
    relay_algebra()
    cost = relay_mirror()
    counts = relay_family()
    assert counts==(68,67,67)
    print("Relay | Mirror14 scaled full cut",cost,"| cycle thinnings (distinct, prime, blocked)",counts,
          "| high-rate cut numerator",relay_local())


def dense_quad(H, B, T):
    """Exact envelope on the whole leader polygon, including both source cases."""
    from itertools import combinations
    a = sp.Symbol('a')
    u, l, f = 1-a, (H-a)/3, (2*H-1)/8
    assert H > B/3 and f > 0
    V = [u-(3-B)/4, u-(2*H+a)/9, u-2*l/3-f, u-5*l/3]
    cross = [(u-l)/2, 4*(u-f)/9]
    lines = [sp.Integer(0), a] + V + cross
    cuts = {sp.Integer(0), B/3, B/4}
    for x, y in combinations(lines, 2):
        L = sp.Poly(x-y, a)
        if L.degree() == 1:
            c = -L.nth(0)/L.nth(1)
            if 0 < c < B/3:
                cuts.add(c)
    vals = []
    for lo, hi in zip(sorted(cuts), sorted(cuts)[1:]):
        at = lambda x: x.subs(a, (lo+hi)/2)
        vmax = min(a, max(V, key=at), key=at)
        assert at(vmax) >= 0
        for j, z in enumerate(cross):
            for v in [lines[0], vmax, z]:
                if at(v) > at(vmax) or at(v) < 0:
                    continue
                c = min(v, u-v-l if j == 0 else 4*(u-v-f)/5, key=at)
                P = sp.Poly(4*(a*a+v*v+c*(u-v)) -
                            (0 if hi <= B/4 else (4*a-B)**2)-T, a)
                assert P.degree() <= 2
                vals += [P.eval(lo), P.eval(hi)]
                if P.nth(2) < 0:
                    x = -P.nth(1)/(2*P.nth(2))
                    if lo < x < hi:
                        vals.append(P.eval(x))
    return max(vals)


def dense_sort_controls():
    """Sampled weighted tests of the legal redesign. No failure assumption."""
    from random import Random
    rng = Random(4404)

    def legal(A, q):
        for i in range(len(A)):
            h = {i}
            for _ in range(q):
                h = set().union(*(A[j] for j in h))
                assert i not in h

    def gap(A, t, S, T):
        return sum(t[i]*t[j] for i in S for j in T
                   if i != j and i not in A[j] and j not in A[i])

    def value(A, t, q):
        return (sum(max(0, 1-sum(t[j] for j in A[i]))**2 for i in range(len(A)))
                + gap(A, t, range(len(A)), range(len(A)))/(q*(q-2)))

    reduced = 0
    for trial in range(24):
        q = 3 + trial % 5
        # External layers 1,...,q and two groups in layer zero. The
        # remainders in layer zero also test the direction of the split.
        layers = [list(range(4*i, 4*i+4)) for i in range(q)]
        X = list(range(4*q))
        S = list(range(len(X), len(X)+24))
        A = [set() for _ in X+S]
        t = [Q(1, 2) if i in layers[0] else Q(1, 17) for i in X]
        t += [Q(rng.randrange(6, 13), 6000) for i in S]
        for L, R in zip(layers, layers[1:]):
            for i in L:
                A[i].update(R)
        for i in S:
            A[i].update(layers[0][:3])
            if rng.randrange(2):
                A[i].add(layers[0][-1])
            A[i].update(j for j in S if i < j and rng.randrange(20) == 0)
        groups = [S[:12], S[12:]]
        for G in groups:
            for z in layers[-1]:
                A[z].update(rng.sample(G, rng.randrange(2, 6)))
        legal(A, q)
        if trial % 2:
            # Split every selected vertex and preserve both exterior incidences.
            val = value(A, t, q)
            for i in S:
                j = len(A)
                X.append(j)
                A.append(set(A[i]))
                for z in range(j):
                    if i in A[z]:
                        A[z].add(j)
                A[i].add(j)
                t.append(t[i]/2)
                t[i] /= 2
            assert val == value(A, t, q)
            legal(A, q)
        P = [z for z in X if sum(t[j] for j in A[z]) < Q(5, 4)]
        new = [{X.index(j) for j in A[z] if j in X} for z in X]
        weights = [t[z] for z in X]
        M = sum(t[i] for i in S)
        for G in groups:
            U = sum(t[i] for i in G)
            I = [sum(t[i] for i in G if i in A[z]) for z in X]
            O = [sum(t[i] for i in G if z in A[i]) for z in X]
            cuts = sorted({Q(0), U, *O, *(U-v for v in I)})
            assert min(U-v for v in I) >= U/4
            for lo, hi in zip(cuts, cuts[1:]):
                pred = {z for z in range(len(X)) if U-I[z] <= lo}
                out = {z for z in range(len(X)) if O[z] >= hi}
                assert sum(weights[j] for j in out) >= 1
                assert pred.isdisjoint(out)
                for z in pred:
                    for w in out:
                        assert any(i in A[X[z]] and X[w] in A[i] for i in G)
                new.append(out)
                weights.append(hi-lo)
                for z in pred:
                    new[z].add(len(new)-1)
        legal(new, q)
        XX, SS = list(range(len(X))), list(range(len(X), len(new)))
        assert gap(A, t, X, S) == gap(new, weights, XX, SS)
        for z in XX:
            assert sum(weights[i] for i in new[z]) == sum(t[i] for i in A[X[z]])
        live = [i for i in SS if any(i in new[z] for z in XX)]
        assert sum(weights[i] for i in live) <= 3*M/4
        assert gap(new, weights, live, live) <= 9*M*M/16
        assert gap(A, t, S, S) > 9*M*M/16
        # Exact elimination with row incidence, total and the gap functional.
        cols = {}
        for i in live:
            h = sum(weights[z] for z in XX if i not in new[z] and z not in new[i])
            cols[i] = [1, h]+[int(i in new[X.index(z)]) for z in P]
        start = len(live)
        while len(live) > len(P)+2:
            C = sp.Matrix([cols[i] for i in live]).T
            direction = C.nullspace()[0]
            assert C*direction == sp.zeros(C.rows, 1)
            d = [Q(x) for x in direction]
            step = min(weights[i]/x for i, x in zip(live, d) if x > 0)
            for i, x in zip(live, d):
                weights[i] -= step*x
                assert weights[i] >= 0
            live = [i for i in live if weights[i]]
        reduced += start-len(live)
        keep = XX+live
        final = [{keep.index(j) for j in new[z] if j in keep} for z in keep]
        w = [weights[z] for z in keep]
        legal(final, q)
        assert value(final, w, q) < value(A, t, q)
    assert reduced > 0
    return reduced


def run_dense():
    R = sp.Rational
    # Deletion, budget and an independent check of interval sorting on sample groups.
    y, x, g, m, T, U, a, lam, D = sp.symbols('y x g m T U a lam D', positive=True)
    assert sp.expand((y+x)**2-y**2+(-2*m*y*x+g)/m-x*x-g/m) == 0
    assert sp.expand(x*(T-U)+x*U-x*T) == 0
    assert sp.expand(U**2-(3*U/4)**2-7*U**2/16) == 0
    assert sp.expand((a*lam)**2-(1+2*D)*2*lam*(a*lam)
                     -a*lam**2*(a-2-4*D)) == 0
    # A global price budget gives only the weaker cubic inequality.
    assert sp.expand((a*D)**3-a**3*D**3) == 0
    reduced = dense_sort_controls()
    # Signed sinkless packing, second predecessor charge, source branches.
    Z, P, i, H, c, u, v, l, f = sp.symbols('Z P i H c u v l f', positive=True)
    assert sp.expand(9*Z*P+1-Z*i+Z*(1-P-i)-3-Z*(8*P-2*i-2/Z+1)) == 0
    assert sp.expand(P/3+u-v-P-(u-v-2*P/3)) == 0
    assert sp.expand(u-v-c-f-c/4-5*(4*(u-v-f)/5-c)/4) == 0
    assert sp.expand(u-(u-l)/2-l-(u-l)/2) == 0
    assert sp.expand(4*(u-4*(u-f)/9-f)/5-4*(u-f)/9) == 0
    q1 = R(33,20)
    assert 1+4/q1 == R(113,33) < R(45,13)
    b, Zs = R(16,13), R(161,125)
    caps = [(R(1), q1, 4-q1**2),
            (1/Zs, (b+3*(Zs-1))/Zs, (4-b*b)/Zs**2),
            (R(1), R(241,100), 4-R(40,29)**2)]
    res = [dense_quad(*row) for row in caps]
    assert res == [-R(1901,76320), -R(41941033,3450603520), -R(1740079,16820000)]
    assert max(res) < 0
    for L, cap in [(R(17,4), b), (R(39,10), R(40,29))]:
        assert cap == 4/(L-1)
        bound = cap*L/(2*(L-1)*(1+sp.sqrt(L-1)))
        if L == R(17,4):
            assert bound < Zs-1 and L < R(9,2)
        else:
            assert cap+3*bound < R(241,100)
    # Algebra of the near-null cancellation, tested without assuming F PSD.
    n = 11
    A = sp.Matrix(n, n, lambda i, j: int((j-i)%n in (1, 2, 3)))
    F = sp.ones(n)-sp.eye(n)-A-A.T
    t = sp.Matrix([R(1+(i*5)%8, 13) for i in range(n)])
    t0 = sp.Matrix([R(1+(i*3)%9, 17) for i in range(n)])
    one = sp.ones(n, 1)
    r = one-A*t0
    y = (one-A*t).applyfunc(lambda x: max(x, 0))
    s = (A*t-one).applyfunc(lambda x: max(x, 0))
    E = [i for i in range(n) if not s[i]]
    J = [i for i in range(n) if s[i]]
    w = t-t0
    G = F/3+A[E,:].T*A[E,:]
    assert E and J and A*w == s+r-y
    assert (w.T*G*w)[0]+sum(r[i]**2 for i in J) == (r-y).dot(r-y)+(w.T*F*w)[0]/3
    assert (w.T*F*w)[0] == sum(w)**2-w.dot(w)-2*w.dot(s+r-y)
    print("Branch 2: 24 sampled legal rearrangements, eliminated", reduced,
          "pieces. Continuous leader bounds", *res)


def inv_interval(q, d):
    n = q*d+1
    return sp.Matrix(n, n, lambda i, j: int(bool(1 <= (j-i) % n <= d)))


def inv_deletions(A, q):
    # Arbitrary signed excesses are checked by equality. No validity inference
    # is made on short-cycle controls.
    n = A.rows
    R = sp.Rational
    J, I, u = sp.ones(n), sp.eye(n), sp.ones(n, 1)
    B, F, N, k, h = I+q*A, J-I-A-A.T, n-1, q-1, q-2
    K = B-J
    H = K.inv()
    e = 1/(1+sum(H))
    p, lam = e*H*u, e*H.T*u
    assert min(p) > 0 and min(lam) > 0 and B*p == B.T*lam == u
    assert H*B == I+H*J and B*H == I+J*H
    delta = e*(1+q*sum(p)/h)
    g, V = B.T*p-u, A.T*u
    assert p.dot(p)+R(q,h)*p.dot(F*p)-1 == -delta
    assert -q*A.T*p+R(q,h)*F*p == -(q*e*u+k*g)/h
    t = R(k,q)**h
    T = t*I + (q-(k+1)*t)*A
    # Adjust rows to the required sum. The slack identity needs no sign.
    for i in range(n):
        T[i,:] = t*I[i,:]+q*(1-t)*A[i,:]/sum(A[i,:])
    slack = q*J-B.T-(k-t)*I-T*B
    assert slack*H == k*t/e*u*lam.T-(B.T+(k-t)*I)*H-T
    for cells in [[list(range(n))], [list(range(0,n,2)),list(range(1,n,2))]]:
        for cell in cells:
            w = sp.Matrix([1/p[i] if i in cell else 0 for i in range(n)])
            w = w/sum(w)
            err = raw = adjusted = sp.Integer(0)
            for i in cell:
                z = I[:,i]-w
                a = p[i]/(1-w[i])
                tau = q*V.dot(z)/N
                x, b = p-a*z, 1-a*tau
                assert min(x) == x[i] == 0 and b >= 0
                r = b*u-q*A*x
                correction = r[i]**2+sum(min(0,r[j])**2 for j in range(n) if j != i)
                cost = sum(max(0,r[j])**2 for j in range(n) if j != i) + R(q,h)*x.dot(F*x)-b*b
                base = q*q*(A*z).dot(A*z)+R(q,h)*z.dot(F*z)-q*q*V.dot(z)**2/N
                linear = 2*(R(k,h)*g.dot(z)+e*tau)
                discrepancy = (cost+delta+correction)/a**2-base
                assert discrepancy == linear/a
                err -= linear*w[i]/p[i]
                raw += discrepancy
                adjusted += discrepancy/(1-w[i])
            assert err == raw and adjusted == 0


def inv_cover_controls(q):
    # A single expanded cell in a tight directed cycle. Check all covers
    # of the relevant exterior sets and retain both orientations.
    R = sp.Rational
    cells = [0]*(q+1)+list(range(1,q+1))
    n = len(cells)
    A = sp.Matrix(n,n,lambda i,j: int((cells[j]-cells[i]) % (q+1) == 1 or
                                      (cells[j] == cells[i] == 0 and (j-i) % (q+1) == 1)))
    p = sp.Matrix([R(1,(q+1)*cells.count(c)) for c in cells])
    assert sum(p) == 1
    for G in (A,A.T):
        assert (sp.eye(n)+q*G)*p == sp.ones(n,1)
        O = [{j for j in range(n) if G[i,j]} for i in range(n)]
        mass = lambda S: sum((p[i] for i in S), sp.Integer(0))
        i = next(i for i in range(n) if len(O[i]) == q+1)
        C = O[i]
        Z = set.union(*(O[a] for a in C))-C
        d = 1-q*mass(Z)
        independent = [set(x for x in Z if (mask >> x)&1) for mask in range(1 << n)]
        alpha = max(mass(U) for U in independent if all(not (U & O[x]) for x in U))
        cap = mass(Z)-alpha
        for x in C:
            assert len(O[x] & C) == 1
            y = next(iter(O[x] & C))
            assert p[x]+q*p[y] == d+q*mass(Z-O[x])
            assert mass(Z-O[x])+mass(Z-O[y]) >= cap
        assert mass(C) == R(len(C),q+1)*(d+q*cap/2)
        if q == 3:
            assert d == p[i] and alpha > (1-R(8,3*len(C)))*mass(Z)
        else:
            assert mass(Z) == (1-max(p))/4 and alpha > 3*mass(Z)/4


def inv_partition():
    # Direct block discrepancy, energy increment, triangle substitution and
    # reciprocal-weight deviations on a deterministic legal, irregular sample.
    n = 21
    A = sp.Matrix(n,n,lambda i,j: int(bool(1 <= (j-i) % n <= 6 and (5*i+j*j) % 13 > 2)))
    assert (A**3).trace() == 0
    R = sp.Rational
    def projection(labels):
        C = sp.Matrix(n,n,lambda i,j: R(int(labels[i] == labels[j]),labels.count(labels[i])))
        assert C*C == C == C.T
        return C
    x = sp.Matrix([int((3*i+2) % 11 < 6) for i in range(n)])
    y = sp.Matrix([int(i % 4 < 2) for i in range(n)])
    labels = [i//7 for i in range(n)]
    C = projection(labels)
    G = projection(list(zip(labels, x, y)))
    D, E = C*A*C, G*A*G
    norm = lambda M: sum(v*v for v in M)
    assert norm(A-D) == sum(v*(1-v) for v in D)
    assert norm(E)-norm(D) == norm(E-D) >= x.dot((A-D)*y)**2/n**2
    assert (D**3-A**3).trace() == ((D-A)*D**2+A*(D-A)*D+A**2*(D-A)).trace()
    eps = R(1,10)
    loss = sp.Integer(0)
    for c in set(labels):
        cell = [i for i in range(n) if labels[i] == c]
        w = sp.Matrix([1/(1+eps*(i%2)) if i in cell else 0 for i in range(n)])
        w /= sum(w)
        assert max(abs(w[i]-R(1,len(cell))) for i in cell) <= eps/len(cell)
        loss += sum(norm(A[:,i]-A*w) for i in cell)
    assert loss <= norm(A-D)+eps**2*n*n
    # Balanced complete double bipartition attains the double-pair bound.
    U = sp.Matrix(18,18,lambda i,j: int((i < 9) != (j < 9)))
    assert (U**3).trace() == 0 and 2*sum(U) == U.rows**2
    assert sum(v*(1-v) for v in U/2) == R(U.rows**2,8)


def run_inv():
    R = sp.Rational
    # The A39 six-site control is used for nonuniform redistribution only.
    A = sp.zeros(6)
    for i,j,w in ((0,1,2999),(1,2,2999),(2,3,2999),(3,0,2999),
                  (4,0,3000),(3,4,3000),(5,2,3000),(1,5,3000),
                  (4,1,1067),(0,5,1067),(2,4,1056),(5,3,1056),(4,5,600)):
        A[i,j] = R(w,3000)
    for G in (A,A.T):
        inv_deletions(G,3)
    A = inv_interval(4,2)
    for i in (6,7,8):
        A[i,i-3] = R(1,20)
    for G in (A,A.T):
        inv_deletions(G,4)
    for q in [3,4]:
        inv_cover_controls(q)
        G = inv_interval(q,3)
        n = G.rows
        t = R(q-1,q)**(q-2)
        T = t*sp.eye(n)
        for l in range(1,q-1):
            T += R(q-1,q)**(q-2-l)*sp.Matrix(n,n,lambda i,j: int((j-i)%n == 3*l))
        B = sp.eye(n)+q*G
        assert min(q*sp.ones(n)-B.T-(q-1-t)*sp.eye(n)-T*B) >= 0
        assert T*sp.ones(n,1) == (q-(q-1)*t)*sp.ones(n,1)
    inv_partition()
    q,s,M,z,c,d,r,a,v,u,b = sp.symbols("q s M z c d r a v u b",positive=True)
    assert R(2)*R(2,3)/(3-R(2,3)) == R(4,7)
    assert R(3**2,16*2) == R(9,32) < R(1,2)
    assert sp.expand((s-2)**2/2+2+2*(s-2)-s**2/2) == 0
    assert sp.expand((r-R(1,2))**2+r*(1-r)-R(1,4)) == 0
    assert all(k > 0 for k in sp.Poly(sp.expand(((s-1)**2*(4*s+1)-R(9,4)*s**3).subs(s,r+4)),r).all_coeffs())
    D = lambda t:(1-t)/4
    assert sp.expand(1-4*(1-z-M-D(M)-D(c)-D(z))-(3*z+3*M-c)) == 0
    assert (1-8*R(1,9))/13 == R(1,117)
    assert sp.expand(M+4*(D(M)-a)+a/2-D(M)-(9*M-1)/8-7*(D(M)-a)/2) == 0
    assert sp.expand(d+3*((1-d)/3-r)/2-(1+d)/2+3*r/2) == 0
    assert sp.expand(u*u+5*v*(b-u)/3-b*b-(b-u)*(5*v/3-b-u)) == 0
    # Weighted-column variant, the total-variation identity, and its scalar bound.
    x, h, t = sp.symbols("x h t",positive=True)
    root = (h+sp.sqrt(h*h+4))/2
    assert sp.simplify(root*(1+x*x)-(h+2*x)-root*(x-1/root)**2) == 0
    assert sp.expand((h+1)**2-h*(h+1)-1) == h
    assert sp.simplify(h+2*x-(h+2-2/(1+x))-2*x**2/(1+x)) == 0
    assert sp.expand((1+x)/2-2/(4+t)-x/2-t/(2*(4+t))).simplify() == 0
    P = sp.Matrix([R(1,7),R(2,7),R(4,7)])
    assert sum(y*(1-1/(3*y))**2 for y in P) == sum(1/y for y in P)/9-1
    Z = sp.eye(3)-sp.ones(3)/3
    assert sum((Z[:,i] for i in range(3)),sp.zeros(3,1)) == sp.zeros(3,1)
    print("Branch 1 redistribution, block energy, inverse identities and rigidity checks passed")



def dense_linear():
    """Finite theorem coefficients, exact randomized rounding and sorting controls."""
    from itertools import product, combinations
    from random import Random
    c, d, h = sp.symbols('c d h', nonnegative=True)
    C, D, m = c+1, d+1, h+3
    a = 64*m*C*D
    for expr in ((142+64*m)*C*D-128*C*D-a-2*(4*C*D+3),
                 7*C*D-(4*C*D+3), 3*a-32*D,
                 7*a-16*(1+2*D), a**2-56*m*(C*D)**2):
        assert all(x >= 0 for x in sp.Poly(expr, c, d, h).coeffs())
    assert Q(3, 256)+Q(1,128) == Q(5,256) < Q(1,8)
    assert Q(3,2)-Q(3,256)-Q(1,4) > 1 and Q(6,256)<Q(1,4)
    assert (142+64*3)*18 == 6012
    x, z, b, f, r = sp.symbols('x z b f r', positive=True)
    assert sp.cancel((x*z-z*x)/(x+z)) == 0
    assert sp.cancel((x*z**2+z*x**2)/(x+z)-x*z) == 0
    assert sp.expand((b+f+r)**2+b*b-(b+f)**2-(b+r)**2-2*f*r) == 0
    # Four sign cells of (r+u)_+^2 <= r_+^2+2r_+u+u^2.
    assert sp.expand((r+b)**2-r**2-2*r*b-b*b) == 0
    assert sp.expand((-r+(r+b))**2-(r+b)**2+r*(r+2*b)) == 0
    rng = Random(44041)
    # Enumerate every outcome for independently rounded pairs. Test the total
    # clipping cost and products against a nonnegative symmetric gap pattern.
    pairs = [(Q(1,1000), Q(2,1000)), (Q(4,1000), Q(1,1000)),
             (Q(3,1000), Q(2,1000)), (Q(1,1000), Q(3,1000))]
    initial = [t for pair in pairs for t in pair]
    lam = max(initial)
    rows = [([rng.randrange(2) for _ in initial], Q(rng.randrange(-5,6),1000))
            for _ in range(20)]
    gaps = [(i,j) for i,j in combinations(range(len(initial)),2) if rng.randrange(2)]
    variance = [Q(0)]*len(rows)
    eg = cost = prob = Q(0)
    for bits in product(range(2), repeat=len(pairs)):
        w, p = [], Q(1)
        for choice, pair in zip(bits, pairs):
            w.extend([sum(pair) if j==choice else Q(0) for j in range(2)])
            p *= pair[choice]/sum(pair)
        prob += p
        eg += p*sum(w[i]*w[j] for i,j in gaps)
        for j, (A, r0) in enumerate(rows):
            change = sum(t*(y-x) for t, x, y in zip(A, w, initial))
            variance[j] += p*change**2
            cost += p*(max(0,r0+change)**2-max(0,r0)**2)
    assert prob == 1 and eg <= sum(initial[i]*initial[j] for i,j in gaps)
    assert cost <= sum(variance) <= len(rows)*len(pairs)*lam**2
    for (A,_), v in zip(rows,variance):
        assert v == sum(x*z for i,(x,z) in enumerate(pairs) if A[2*i]!=A[2*i+1])
    # A legal layered host: sites of the last exterior layer feed pieces,
    # which feed the first layer. All complete cycles have length q+1.
    # Missing exits are distinct low-mass sites so unions can trigger freezing.
    operations = frozen_total = 0
    for _ in range(8):
        n = 96
        preds = [{j} for j in range(n)]
        outs = [set(range(n+1))-{j} for j in range(n)]
        active = set(range(n))
        def miss(j):
            return Q(n-len(outs[j])+1, 64)
        budget = sum(map(miss, active))
        assert budget <= n*Q(5,256)
        while True:
            candidates = [(i,j) for i,j in combinations(sorted(active),2)
                          if preds[i]-preds[j] and preds[j]-preds[i]]
            if not candidates:
                break
            i,j = rng.choice(candidates)
            p,r = preds[i],preds[j]
            A,B = outs[i],outs[j]
            before = set(product(p,A)) | set(product(r,B))
            preds[i],preds[j],outs[i],outs[j] = p&r,p|r,A|B,A&B
            after = set(product(preds[i],outs[i])) | set(product(preds[j],outs[j]))
            assert after <= before
            assert len(p&r)**2+len(p|r)**2-len(p)**2-len(r)**2 == 2*len(p-r)*len(r-p)>0
            assert miss(i) <= Q(1,4) and miss(j) <= Q(1,4)
            operations += 1
            for z in (i,j):
                if miss(z) > Q(1,8):
                    active.remove(z)
        frozen = n-len(active)
        frozen_total += frozen
        assert sum(miss(i) for i in range(n)) == budget
        assert frozen <= 5*n//32
        assert sum(bool(preds[i]) for i in active) <= 1
        assert all(sum(j in p for p in preds) == 1 for j in range(n))
        assert all(sum(j in O for O in outs) == n-1 for j in range(n))
    assert operations and frozen_total
    print('Linear bound: all 16 rounding outcomes,', operations,
          'pair comparisons and', frozen_total, 'frozen records')



# Strike 1. Polynomial certificates for the bridges on a contact path.
def cap_path():
    q, M, X, U, D = sp.symbols('q M X U D')
    a, b, t, u, g, p, r = sp.symbols('a b t u g p r')
    m = q*(q-2)
    c = M/m
    base = ((a+b+(q-2)*r+p)**2
            - 2*(a*b+b*r+(q-3)*r*r+r*p+p*a+t*(p-t))
            - c*(a*a+b*b+(q-2)*r*r+t*t+(p-t)**2)
            + m*((g-b)**2+(q-2)*(g-r)**2+(g-p)**2)
            + 2*M*t*(g-a-p+t)-M*c*t*t-M*g*g)

    def matrix(form, vs):
        H = (sp.hessian(m*form, vs)/2).applyfunc(sp.cancel)
        v = sp.Matrix(vs)
        assert sp.cancel((v.T*H*v)[0]-m*form) == 0
        return H

    def coeff(P, variables, sign):
        f = sp.Poly(P, *variables)
        assert sign*f.coeff_monomial(1)>0 and all(sign*z>0 for z in f.coeffs())

    def chord(H, end=1, alternative=False):
        for j in range(1, H.rows+1):
            L = H[:j,:j].subs(M, 0).det(method='domain-ge')
            coeff(L.subs(q, X+3), [X], 1)
        det = H.det(method='domain-ge')
        num, den = sp.cancel(det.subs(M, end)).as_numer_denom()
        coeff(den.subs(q, X+3), [X], 1)
        if not alternative:
            coeff(num.subs(q, X+3), [X], -1)
        else:
            coeff(num.subs(q, X+5), [X], -1)
            f = sp.Poly(num.subs(q, X+3), X)
            coeff(sum(z*2**i*(1+X)**(f.degree()-i) for (i,),z in f.terms()), [X], -1)

    short = base.subs({b:r, g:r, p:r})
    chord(matrix(short+2*M*t*(r-t), [a,t,r]))
    chord(matrix(base.subs(g,r), [a,b,t,p,r]), 1+(q-3)/(4*(q-2)))
    for upper in [0,1]:
        extra = ((1-c)*u**2+2*u*((q-2)*r+t)+m*(2*u*(b-g)+u*u)
                 + upper*M*(2*u*(g-b)-c*u*u))
        chord(matrix(base+extra, [a,b,t,u,g,p,r]), alternative=bool(upper))
    sign_counts = []
    for cross in [t+(q-2)*r, (1+D)*r-t]:
        H = matrix(short+(1-c)*u**2+2*u*cross, [a,t,r,u])
        f = sp.Poly(H.det(method='domain-ge'), M)
        L = 4*(q-2)*(1+U)
        V = sum(z*(L+(q-3)*U)**i*L**(f.degree()-i) for (i,),z in f.terms())
        coeff(V.subs(q, X+3), [X,U,D], -1)
        sign_counts.append(len(sp.Poly(V.subs(q,X+3),X,U,D).terms()))
    assert sign_counts == [96,270]
    # Check the six restrictions against the original arc form independently.
    # Incidence tests are examples. The determinants above are polynomial identities.
    for qi in (3,4,8,17):
        for mode in ('back','base','left','right','S','T'):
            y,x,z = qi,qi+1,qi+2
            edges = {(i,i+1) for i in range(qi-1)}
            edges |= {(qi-1,y),(qi-1,x),(x,0),(y,0)}
            edges.add((x,y) if mode=='back' else (y,x))
            vals = {a:-5,b:7,t:-3,u:6,g:4,p:1,r:2,q:qi}
            if mode in ('back','left','right'):
                vals.update({b:2,g:2,p:2})
            elif mode=='base':
                vals[g]=2
            active={y}
            if mode=='back':
                form = short+2*M*t*(r-t)
                vals[u]=0
            elif mode=='base':
                form = base
                vals[u]=0
            elif mode=='left':
                edges |= {(x,z),(z,0),(z,1)}
                form = short+(1-c)*u**2+2*u*(t+(qi-2)*r)
            elif mode=='right':
                edges |= {(z,y),(z,0),(z,qi-1)}
                vals[D]=qi-2
                form = short+(1-c)*u**2+2*u*((1+D)*r-t)
            else:
                edges |= {(x,z),(0,z),(z,1)}
                if mode=='T':
                    active.add(z)
                form = base+(1-c)*u**2+2*u*((q-2)*r+t)+m*(2*u*(b-g)+u*u)
                if mode=='T':
                    form += M*(2*u*(g-b)-c*u*u)
            vec=[vals[a],vals[b]]+[2]*(qi-2)+[vals[t],vals[p]-vals[t],vals[u]]
            av=[sum(vec[j] for i,j in edges if i==v) for v in range(qi+3)]
            gi=vals[g]
            for mi in (Q(1), Q(13,12), Q(5,3)):
                ci=mi/(qi*(qi-2))
                actual=(sum(vec)**2-2*sum(vec[i]*vec[j] for i,j in edges)
                        -ci*sum(v*v for v in vec)
                        +qi*(qi-2)*sum((gi-av[i])**2 for i in range(qi))
                        +mi*sum(2*vec[i]*(gi-av[i])-ci*vec[i]**2 for i in active)-mi*gi**2)
                assert form.subs({**vals,M:mi})==actual
    print("Caps: all six symbolic exclusions, signs", sign_counts)


def dense_cap():
    """Exact margin, concentration and curvature checks for the two-cap extension."""
    from random import Random
    M, W, B, c, w, u, y, t, Aw, ATw, ATl = sp.symbols(
        'M W B c w u y t Aw ATw ATl', positive=True)
    gamma = 1+M
    assert sp.expand(gamma*W-M*B-(2*gamma+M)*B-(gamma*W-(2+4*M)*B)) == 0
    assert sp.cancel(gamma/(2+4*M)-sp.Rational(1,4)-1/(4+8*M)) == 0
    assert sp.expand((W-c*w-Aw-ATw-M*(ATl-t)) -
                     (W-Aw-(c*w+ATw+M*ATl-M*t))) == 0
    assert sp.expand((u+y)**2-u**2-y**2-2*u*y)==0
    C, D, m = sp.symbols('C D m')
    a = 64*m*C*D
    for expr in ((278+64*m)*C*D-256*C*D-a-2*(8*C*D+3),
                 11*C*D-(8*C*D+3), a-16*D, 7*a-16*(1+2*D),
                 a*a-2*m*99*(C*D)**2, 99*(C*D)**2-(8*C*D+1)*11*C*D):
        poly = sp.Poly(sp.expand(expr.subs({C:C+1,D:D+1,m:m+3})),C,D,m)
        assert all(z >= 0 for z in poly.coeffs())
    assert Q(3,256)*16 == Q(3,16) and 1-Q(1,128)-Q(1,8)>Q(3,4)
    # Sample sign changes at both hinges under a single random pair transfer.
    # Its two possible residual shifts are -y,+x with probabilities x/(x+y), y/(x+y).
    rng = Random(4415)
    for _ in range(512):
        x, y = Q(rng.randrange(1,40),100), Q(rng.randrange(1,40),100)
        r, cap = Q(rng.randrange(-30,91),100), Q(rng.randrange(1,70),100)
        def two(z):
            return max(0,z)**2-max(0,z-cap)**2
        assert (x*two(r-y)+y*two(r+x))/(x+y)-two(r) <= x*y
    # Structural controls, imposing only the neighborhood upper bounds used
    # in the margin proof. They are not claimed stationary or first zeros.
    for q in (3,4,5,9):
        k, n = 4, 4*q+1
        O = [{(i+j)%n for j in range(1,k+1)} for i in range(n)]
        I = [{j for j in range(n) if i in O[j]} for i in range(n)]
        F = [set(range(n))-{i}-I[i]-O[i] for i in range(n)]
        z = [Q(rng.randrange(1,51)) for i in range(n)]
        mass = lambda S: sum(z[i] for i in S)
        M0 = Q(q*(q-2)*3,4)
        targets = {i for i in range(n) if i%2}
        assert all(targets & L for L in O)
        B0 = max(max(mass(I[j]) for j in targets), max(map(mass,F))/M0)
        W0 = (sum(z)+M0*B0)/(1+M0)
        for i in range(n):
            for j in targets & O[i]:
                assert I[i] | {i} <= I[j] | F[j]
                assert z[i]+mass(I[i]) <= (1+M0)*B0
        assert sum(z[i]*(mass(O[i])-mass(I[i])) for i in range(n)) == 0
        assert B0 >= (1+M0)*W0/(2+4*M0) > W0/4
    print('Two-cap extension: exact coefficient signs, 512 two-hinge rounding probes')



def cap_solve(H, rhs):
    """Fraction-free LDL elimination. Return None exactly at a nonpositive pivot."""
    n = len(H)
    R = [row+[b] for row,b in zip(H,rhs)]
    old = 1
    for j in range(n):
        pivot = R[j][j]
        if pivot <= 0:
            return None
        for i in range(j+1,n):
            for k in range(j+1,n+1):
                value, rem = divmod(pivot*R[i][k]-R[i][j]*R[j][k],old)
                assert rem == 0
                R[i][k] = value
        old = pivot
    v = [0]*n
    for i in range(n-1,-1,-1):
        v[i] = Q(R[i][-1]-sum(R[i][j]*v[j] for j in range(i+1,n)),R[i][i])
    assert all(sum(a*b for a,b in zip(row,v))==b0 for row,b0 in zip(H,rhs))
    return v


def cap_finite(A, den, counts):
    """All principal supports and all potentially negative pieces, q = 3."""
    import itertools
    n=len(A)
    m=3
    O=[{j for j,a in enumerate(row) if a} for row in A]
    I=[{j for j in range(n) if i in O[j]} for i in range(n)]
    assert all(i not in O[i] and not O[i]&I[i] and not O[j]&I[i]
               for i in range(n) for j in O[i])
    assert all(0<=a<=den for row in A for a in row)
    # Any proper allocation in E must include an incoming E-arc.
    for mask in range(1,1<<n):
        E={i for i in range(n) if (mask>>i)&1}
        pred=[sum(A[i][j]**2 for i in E) for j in range(n)]
        if any(not pred[i] for i in E):
            continue
        cols=[j for j in range(n) if pred[j]]
        G=[[m*sum(A[k][i]*A[k][j] for k in E)+
            den*((i!=j)*den-A[i][j]-A[j][i]) for j in range(n)] for i in range(n)]
        R=[m*den*sum(A[i][j] for i in E) for j in range(n)]
        # Reject every extension of a nonpositive E-block.
        if cap_solve([[G[i][j] for j in sorted(E)] for i in sorted(E)], [0]*len(E)) is None:
            continue
        counts[0]+=1
        other=sorted(set(cols)-E)
        for pat in itertools.product(*[(0,1,2) if pred[j]>den**2 else (0,1) for j in other]):
            T={j for j,a in zip(other,pat) if a==2}
            S={j for j,a in zip(other,pat) if a==1}
            Y=sorted(E|T|S)
            if any(not O[i] & set(Y) for i in Y):
                continue  # minimal failure is strong
            H=[[G[i][j]-m*den*((i in T)*A[i][j]+(j in T)*A[j][i]+den*(i==j and i in T))
                for j in Y] for i in Y]
            rhs=[R[i]-m*den**2*(i in T) for i in Y]
            counts[1]+=1
            v=cap_solve(H,rhs)
            if v is None:
                continue
            counts[2]+=1
            if min(v)<=0 or sum(v)<=1:
                continue
            w=dict(zip(Y,v))
            r={i:1-sum((A[i][j]*w[j] for j in Y),Q(0))/den for i in Y}
            if any(r[i]>=0 for i in S) or any(r[i]<=w[i] for i in T):
                continue
            if any(not 0<=r[i]<=w[i] for i in E):
                continue
            val=sum(max(0,r[i])**2-max(0,r[i]-w[i])**2 for i in Y)-1
            val+=sum(w[i]*w[j]*((i!=j)*den-A[i][j]-A[j][i]) for i in Y for j in Y)/(den*m)
            assert val==len(E)-1-Q(sum(v[i]*rhs[i] for i in range(len(v))),m*den**2)
            assert val>=0
            counts[3]+=1
            counts[4]+=int(bool(S or T))


def cap_sample():
    from random import Random
    rng=Random(44131)
    counts=[0]*5
    # Saturate a Hamilton cycle, or two cyclic blocks linked by a ramp.
    samples=[]
    for trial in range(12):
        n=8+trial%2
        A=[{(i+1)%n} for i in range(n)]
        if trial==0:
            A=[{1,4},{2},{3},{0},{5,1,2},{6,1,2,3},{7,0,1,3},{4,0,1,3}]
        else:
            pairs=[(i,j) for i in range(n) for j in range(n) if i!=j]
            rng.shuffle(pairs)
            for i,j in pairs:
                if i not in A[j] and not any(i in A[z] for z in A[j]):
                    A[i].add(j)
        samples.append(A)
    draws=rng.getstate()
    for A in samples:
        n=len(A)
        for den in (1,23,101):
            R=[[(den-rng.randrange(1,1+den//6) if den>1 else 1) if j in A[i] else 0
                for j in range(n)] for i in range(n)]
            cap_finite(R,den,counts)
    assert counts==[1298,23781,1249,482,0]
    print("Stationary sample (binary, fractional):",len(samples),2*len(samples),
          "E blocks, systems, PD, feasible, with errors",counts)
    for mode,expected in [('skew',[12,178,12,4,0]),('mixed',[277,5389,279,126,0])]:
        den=11 if mode=='skew' else 23
        counts=[0]*5
        rr=Random(44131)
        rr.setstate(draws)
        for A in samples:
            R=[[(den-rr.randrange(1,den) if mode=='skew' or rr.randrange(7)==0 else den)
                if j in row else 0 for j in range(len(A))] for row in A]
            cap_finite(R,den,counts)
        assert counts==expected
        print("Stationary sample",mode,len(samples),counts)


def cap_algebra():
    u,c,l,d,t,s,b,bp,xi,eta,degree,n,W,f,g = sp.symbols(
        'u c l d t s b bp xi eta degree n W f g')
    alpha=1+u
    w,z=l+d,u**2*l+d
    delta=1-c
    nu=alpha*c-1
    left=w+alpha*(-c*l+s-t)
    right=z+alpha*(-c*d-s+u**2*t)
    assert sp.expand(u*w+z-alpha*(u*l+d))==0
    assert sp.expand(u*left+right-alpha*(delta*(u*l+d)+(u-1)*(s+u*t)))==0
    joint=((u*u*xi-u*nu*eta)*l+(u*eta-nu*xi)*d+
           alpha*(u*eta-xi)*s+alpha*u*(u*xi-eta)*t)
    assert sp.expand(u*eta*left+xi*right-joint)==0
    R=u*b+bp
    assert sp.expand(u*(b+bp)+u**2*b+bp-alpha*R)==0
    assert sp.expand((n-1-(1+f)*degree+delta+(f-u)*degree)-(n-c-alpha*degree))==0
    assert sp.expand((1+u*u-1)*(b+bp)-(u*u-1)*bp-(u*u*b+bp))==0
    assert sp.expand((2+4*(u*u-1))*b-(u**2*b+bp)-
                     ((2+3*(u*u-1))*b-(b+bp)))==0
    a,M,m,j,h,x = sp.symbols('a M m j h x')
    # T42 (25) ray, optimize after moving the linear terms.
    assert sp.expand(j*x*x-2*h*x-j*(x-h/j)**2+h*h/j)==0
    assert sp.expand((t-x*a)**2-t*t-2*x*(c*l+delta*w/m)-
                     (x*x*a*a-2*x*(a*t+c*l+delta*w/m)))==0
    # PD obstruction on an empty signature.
    assert sp.Matrix([[delta,-M],[-M,delta-M*c]]).det().expand()==sp.expand(delta*(delta-M*c)-M**2)
    for q in [3,4,5,9]:
        r=Q(q-1,q)
        assert sum(r**i for i in range(q-1)) == q*(1-r**(q-1))
        # Several private paths, including opposite arcs in the original graph.
        size=5
        paths={(i,j): [i]+list(range(size+(i*size+j)*q,size+(i*size+j+1)*q))+[j]
               for i in range(size) for j in range(size) if j!=i}
        edges={(a,b) for path in paths.values() for a,b in zip(path,path[1:])}
        cycle=set(paths[0,1]+paths[1,2]+paths[2,0])
        for v in set().union(*map(set,paths.values())):
            assert (v in cycle)+q*sum((v,w) in edges for w in cycle)<=len(cycle)
            assert (v in cycle)+q*sum((w,v) in edges for w in cycle)<=len(cycle)


def cap_cut_checks():
    from itertools import combinations
    from random import Random
    rng=Random(444)
    for trial in range(90):
        n=9+trial%5
        q=3+trial%3
        m=q*(q-2)
        A=[{(i+1)%n} for i in range(n)]
        pairs=[(i,j) for i in range(n) for j in range(n) if i!=j]
        rng.shuffle(pairs)
        for i,j in pairs:
            reach=front={j}
            for _ in range(q-1):
                front=set().union(*(A[k] for k in front))
                reach=reach|front
            if i not in reach:
                A[i].add(j)
        Z=set(range(n))
        w=[rng.randrange(1,21) for i in Z]
        def mass(S):
            return sum(w[i] for i in S)
        def gap(i,j):
            return i!=j and i not in A[j] and j not in A[i]
        def cross(U,V):
            return (sum(w[i]*w[j] for i in V for j in A[i]&U),
                    sum(w[i]*w[j] for i in V for j in U if gap(i,j)))
        path=sum(w[i]*w[j]*w[k] for i in Z for j in A[i] for k in A[j] if gap(i,k))
        single=sum(w[i]*w[j]*w[k] for i,j,k in combinations(Z,3)
                   if sum([gap(i,j),gap(j,k),gap(k,i)])==2)
        for closed in [False,True]:
            rev=gap_total=0
            for i in Z:
                V=A[i]|({i} if closed else set())
                R,G=cross(Z-V,V)
                rev+=w[i]*R
                gap_total+=w[i]*G
            assert rev==path
            assert gap_total==path+single+closed*sum(w[i]**2*w[j] for i,j in pairs if gap(i,j))
        def backward(Y):
            if len(Y)<2:
                return 0
            for i in Y:
                V=A[i]&Y
                if not V:
                    return backward(Y-{i})
                R,G=cross(Y-V,V)
                if R<=G:
                    return R+backward(Y-V)+backward(V)
            raise AssertionError('averaged cut')
        assert 2*backward(Z)<=sum(w[i]*w[j] for i,j in pairs if gap(i,j))
        V={i for i in Z if rng.randrange(2)} or {0}
        U=Z-V
        R,G=cross(U,V)
        c=Q(rng.randrange(1,16),16)
        def D(Y):
            return (1-c)*sum(w[i]**2 for i in Y)+sum(w[i]*w[j] for i in Y for j in Y if gap(i,j))
        def phi(Y,b,rows):
            def cost(i):
                t=b-mass(rows[i]&Y)
                return max(0,t)**2-max(0,t-c*w[i])**2
            return sum(cost(i) for i in Y)+D(Y)/m-c*b*b
        join=[(A[i]&U)|V if i in U else A[i]&V for i in Z]
        for b in [Q(mass(V),2),mass(V),mass(V)+Q(mass(U),2)]:
            val=phi(Z,b,join)-Q(2*G,m)  # D in phi uses the original gaps
            ref=(phi(V,b,A)+D(U)/m if b<=mass(V) else
                 phi(U,b-mass(V),A)+(1+m*c)*D(V)/m)
            assert val==ref
            assert phi(Z,b,A)>=ref+Q(2*G,m)-2*c*R
    print("Caps: packing and degree identities, weighted triple counts and cut comparisons passed")


if __name__ == '__main__':
    cap_algebra()
    cap_cut_checks()
    cap_path()
    cap_sample()
    run_relay()
    run_inv()
    dense_linear()
    dense_cap()
    run_dense()
    print("Turn 44 exact checks passed.")
