"""Turn 30 Track A. Offline deterministic proposals and exact certificate replay.
OPENBLAS_NUM_THREADS=1 python3 -B dag_turn30_trackA_lab.py
"""

from fractions import Fraction as Rat
from collections import Counter
from itertools import combinations, product
import numpy as np
from dag_controls import controls, circulant, interval
from dag_turn14_trackA_lab import free, gap, reach, prime, saturate
from dag_turn26_uhp_datg_lab import fixtures as fixtures30
from dag_turn27_trackA_lab import rowlaw


def ship_forest(z, c, C, edges):
    """Signed optimum of the specified transport forest, in mass units."""
    n = len(z)
    adj = [[] for _ in range(2*n)]
    for i, j in edges:
        adj[i].append(n+j)
        adj[n+j].append(i)
    num, den = 0, C
    trees, seen = [], set()
    for i in range(n):
        if not adj[i] or i in seen:
            continue
        order, parent = [i], {i: -1}
        for j in order:
            for k in adj[j]:
                if k == parent[j]:
                    continue
                assert k not in parent
                parent[k] = j
                order.append(k)
        seen.update(order)
        X = sum(z[j] for j in order if j < n)
        costs = [c[j-n] for j in order if j >= n]
        m, S = len(costs), sum(costs)
        num += Rat(X*S, m)
        den += sum(a*a for a in costs) - Rat(S*S, m)
        trees.append((order, parent, X, S, m))
    lam = num/den
    nodes, d, flows = z[:] + [0]*n, [0]*n, {}
    for order, parent, X, S, m in trees:
        level = (X+lam*S)/m
        for k in order:
            if k >= n:
                nodes[k] = d[k-n] = level - lam*c[k-n]
        for k in order[:0:-1]:
            j = parent[k]
            flows[min(k, j), max(k, j)-n] = nodes[k]
            nodes[j] -= nodes[k]
        assert nodes[order[0]] == 0
    return flows, d, lam


def ship_qp(A, q, z, access):
    """Exact active-set QP. Each sign has primal flows and exact KKT."""
    n = len(A)
    z = list(map(int, z))
    N = sum(z)
    assert min(z) >= 0 and N > 0
    rows = [np.flatnonzero(R).tolist() for R in access]
    c = list(map(int, A.astype(object) @ z))
    G = int(np.array(z, object) @ gap(A) @ z)
    C = Rat(G, q*(q-2))
    src = [i for i in range(n) if z[i]]
    edges = {(i, min(rows[i], key=c.__getitem__)): z[i] for i in src}
    if C == 0:
        d = [0]*n
        for (i, j), f in edges.items():
            d[j] += f
        assert sum(a*b for a, b in zip(c, d)) == 0
    else:
        for it in range(100*n+100):
            target, d, lam = ship_forest(z, c, C, edges)
            bad = [k for k, f in target.items() if f < 0]
            if bad:
                t, k = min((edges[j]/(edges[j]-target[j]), j) for j in bad)
                edges = {j: f+t*(target[j]-f) for j, f in edges.items() if j != k}
                continue
            edges = target
            price = [a+lam*b for a, b in zip(d, c)]
            rank = [0]*n
            for k, j in enumerate(sorted(range(n), key=price.__getitem__)):
                rank[j] = k
            heads = dict(edges.keys())
            move = []
            for i in src:
                j = min(rows[i], key=rank.__getitem__)
                if price[j] < price[heads[i]]:
                    move.append((price[j]-price[heads[i]], i, j))
            if not move:
                break
            _, i, j = min(move)
            edges[i, j] = Rat(0)
        else:
            raise ArithmeticError("forest pivot limit")
    cost = sum(a*b for a, b in zip(c, d))
    value = C*(N*N-sum(a*a for a in d))-cost*cost
    prices = [C*a+cost*b for a, b in zip(d, c)]
    lo = [min(prices[j] for j in row) for row in rows]
    row, col = [0]*n, [0]*n
    for (i, j), f in edges.items():
        assert access[i,j] and f >= 0 and (not f or prices[j] == lo[i])
        row[i] += f
        col[j] += f
    assert row == z and col == d and sum(col) == N
    if value < 0:
        v = [C*a/cost for a in d]
        W = sum(z[i]*min(c[j]+v[j] for j in rows[i]) for i in src)
        assert W**2 > N*N*(C+sum(a*a for a in v))
        return value, d, (z, v)
    # Half the envelope derivative of the margin with N frozen.
    grad = ((N*N-sum(a*a for a in d))*Rat(1, q*(q-2))*(gap(A).astype(object) @ z)
            - cost*(A.T.astype(object) @ d) - np.array(lo, object))
    return value, d, np.array(grad, float)/N**3


def ship_segment(A, q, z, u, w, v):
    """All real mixtures by the five coefficients of a binary quartic."""
    z, u, w, v = [np.array([int(t) if isinstance(t,np.integer) else t
                             for t in x], object) for x in (z,u,w,v)]
    F = gap(A)
    T = [z@F@z, 2*(z@F@w), w@F@w]
    D = [sum(z)**2-u@u, 2*(sum(z)*sum(w)-u@v), sum(w)**2-v@v]
    E = [u@A@z, u@A@w+v@A@z, v@A@w]
    co = np.convolve(np.array(T,object),np.array(D,object))-q*(q-2)*np.convolve(
        np.array(E,object),np.array(E,object))
    return min(co) >= 0

def ship_probes():
    rng = np.random.default_rng(303109)
    names = {'Mirror14','Z31','Z31edit','Z63extra','Z31binary','Relax14',
             'Best14','Paley43','H76','H102','nested92'}
    selected = {(name,q): A for name,q,A in fixtures30() if name in names}
    assert {s for s,q in selected} == names
    stats = Counter()
    def test(A, q, r, name, starts, steps):
        assert free(A,q)
        R, n = reach(A,r), len(A)
        local = Counter()
        for z in starts:
            step, best = 2., None
            for it in range(steps+1):
                val, d, grad = ship_qp(A,q,z,R)
                assert val >= 0, (name, q, r, grad)
                N = sum(map(int, z))
                score = Rat(val, N**4)
                for key in ('kkt', 'zero' if not val else 'strict'):
                    stats[q,r,key] += 1
                    local[key] += 1
                if best is None or score < best[0]:
                    if best is not None:
                        stats[q,r,'improved'] += 1
                        if ship_segment(A,q,best[1],best[2],z,d):
                            stats[q,r,'segments'] += 1
                            local['segments'] += 1
                    best = score, z, d, grad
                    step = min(8., 1.5*step)
                else:
                    step *= .4
                if not best[0]:
                    break
                x = best[1] / int(sum(best[1])) - step*best[3]
                cuts = (np.cumsum(np.sort(x)[::-1])-1)/np.arange(1,n+1)
                z = np.rint(10**6*np.maximum(0., x-cuts.max())).astype(np.int64)
        if name != 'prime':
            print('shipment', name, q, r, dict(local), flush=True)

    def starts(A):
        n = len(A)
        yield np.ones(n, dtype=np.int64)
        yield rng.integers(1,40,n)
        yield rng.integers(0,4,n)
        yield np.maximum(1,np.rint(2000*rng.exponential(1,n)**3)).astype(np.int64)
        z = np.ones(n, dtype=np.int64)
        z[rng.choice(n,3,replace=False)] = [800,400,400]
        yield z
    for (name,q), A in selected.items():
        for r in sorted({1,q-2} if q <= 4 else {q-2}):
            test(A,q,r,name,list(starts(A)),3 if len(A)>40 else 8)
    for q in (5,6):
        for name,A in [('path',np.eye(3,k=1,dtype=int)),('cycle',interval(q+1)),
                       ('wide',interval(5*q+1,5)),('long',np.eye(2*q,k=1,dtype=int))]:
            seeds = [np.ones(len(A),dtype=int), rng.integers(1,10,len(A)),
                     np.array([2,1,1]+[0]*(len(A)-3))]
            test(A,q,q-2,name,seeds,7)
            if name in ('path','cycle'):
                z = [2,1,1] if name=='path' else [1,1,1]+[0]*(q-2)
                assert ship_qp(A,q,z,reach(A,1))[0]<0
                assert ship_qp(A,q,z,reach(A,q-2))[0]>=0
    for q in (3,4,5,6):
        found = set()
        for k in range(600):
            n = q+6+k%13
            A = saturate(interval(n),q,rng)
            if k%3:
                A[(rng.random(A.shape)<.095) & (interval(n)==0)] = 0
            if A.tobytes() in found or not prime(A):
                continue
            assert free(A,q) and reach(A,n-1).all() and min(A.sum(1))>0
            found.add(A.tobytes())
            seeds = list(starts(A))
            for r in sorted({1,q-2} if q<5 else {q-2}):
                test(A,q,r,'prime',seeds,8)
            if len(found)==32:
                break
        assert len(found)==32
        print('prime graphs',q,len(found), flush=True)
    for q,r,K,Z,S in [(3,1,999,153,588),(4,1,1050,134,793),(4,2,1033,133,745),
                       (5,3,1251,107,961),(6,4,1348,73,1000)]:
        assert tuple(stats[q,r,j] for j in ('kkt','strict','zero','segments')) == (K,K-Z,Z,S)
    print('shipment totals',sorted(stats.items()), flush=True)


def local_incidence30(A, q, local, uniform):
    """Verify every rooted product and every unordered cross coefficient."""
    n, F = len(A), gap(A)
    assert free(A,q)
    k = q+1
    def matrix(lists):
        Z = np.zeros_like(A)
        for i, group in enumerate(lists):
            assert len(set(group)) == len(group) == k
            Z[i,group] = 1
        assert np.all(Z<=A)
        return Z
    V, U = matrix(local), matrix(uniform)
    J = U @ A
    M = J+J.T
    assert not np.diag(M).any() and np.max(M*(A+A.T)) <= 1
    assert np.max(M*F) <= (5 if q==3 else 3)
    products = []
    for i, row in enumerate(local):
        heads = [np.flatnonzero(A[i]&A[j]).tolist() for j in row]
        flat = sum(heads, [])
        assert len(flat) == len(set(flat))
        pairs = [(0,2),(1,3)] if q==3 else [(j,(j+1)%5) for j in range(5)]
        groups = []
        for j,l in pairs:
            G = set()
            for a,b in product(heads[j],heads[l]):
                assert F[a,b]
                G.add(tuple(sorted((a,b))))
            groups.append(G)
        assert len(set.union(*groups)) == sum(map(len,groups))
        products.append(groups)
    shared = []
    for i,j in combinations(range(n),2):
        repeats = sum(bool(g & f) for g in products[i] for f in products[j])
        if repeats:
            shared.append((i,j))
        overlap = int(V[i]@V[j])
        if q == 3:
            assert U[i]@U[j] <= 2 and overlap <= 2 and repeats <= 1
            if M[i,j] > 4*F[i,j]:
                assert repeats == 0 and overlap <= 1
        else:
            assert overlap <= 1 and repeats == 0
    return shared


def ship_laws30():
    rng = np.random.default_rng(3011)
    for name,q,A in controls():
        if name not in ('Z31edit','Z63extra'):
            continue
        n = len(A)
        def translate(steps):
            return [[(i+j)%n for j in steps] for i in range(n)]
        if q == 3:
            local = translate([3,4,9,17])
            for i,row in {0:[3,5,9,17],5:[8,9,13,22],22:[25,26,30,8],
                          28:[1,5,6,30]}.items():
                local[i] = row
            uniform = local.copy()
            uniform[28] = [1,5,6,14]
        else:
            local = uniform = translate([3,8,33,4,17])
        shared = local_incidence30(A,q,local,uniform)
        assert shared == ([(0,1),(27,28),(28,29)] if q==3 else [])
        print('all-weight incidence',name,shared,flush=True)
        # Independent checks of the three actual shipments at rational weights.
        for size in (3,5,9,17,n):
            for _ in range(14):
                x = np.zeros(n,dtype=object)
                x[rng.choice(n,size,replace=False)] = rng.integers(1,35,size).tolist()
                N = sum(x)
                T = (x@gap(A)@x)//2
                u, w = np.zeros(n,object), np.zeros(n,object)
                for i,row in enumerate(local):
                    c = A[row]@(A[i]*x)
                    law,_ = rowlaw(q,c)
                    H = (c[0]*c[2]+c[1]*c[3] if q==3 else
                         sum(c[j]*c[(j+1)%5] for j in range(5)))
                    assert sum(law)==1 and min(law)>=0 and max(law)<=Rat(1,q-1)
                    assert q*(q-2)*(law@c)**2 <= 2*H*(1-law@law)
                    u[row] += x[i]*law
                    w[uniform[i]] += Rat(x[i],q+1)
                assert sum(u) == sum(w) == N
                assert any(q*(q-2)*(a@A@x)**2 <= 2*T*(N*N-a@a) for a in (x,u,w))
    for m in range(6,25):
        n = 2**m-1
        S = [2**i for i in range(m)]
        L = {a+b for a,b in combinations(S,2) if (a+b)%n not in
             {(3*2**k)%n for k in range(m)}}
        assert len(L)*2 == m*(m-3)
        counts = Counter((a+b)%n for a in L for b in S)
        assert all(2 <= x.bit_count() <= 3 for x in counts)
        assert max(counts.values())<=3
        assert (m-3)*max(counts[x]+counts[n-x] for x in counts) <= 2*len(L)
    # Test the Sidon construction, both sink and cycle cases, by incidence.
    A = circulant(15,[1,2,4,8])
    assert prime(A) and free(A,3) and reach(A,14).all()
    assert (A@A.T-4*np.eye(15,dtype=int)).max()<=1
    assert (((1-gap(A))@A.T)>0).all()
    assert set(np.flatnonzero((A@A.T)[0]==0))=={5,10}
    assert A[5,7] and A[7,0] and A[10,11] and A[11,0]
    for q in (3,4):
        for m in range(q+1,8):
            n = 2**m-1
            A = circulant(n,[2**i for i in range(m)])
            assert free(A,q) and np.max(A@A.T-m*np.eye(n,dtype=int))<=1
            seq = [1,2,4,8] if q==3 else [1,4,16,2,8]
            L = [[(i+j)%n for j in seq] for i in range(n)]
            local_incidence30(A,q,L,L)
        A = circulant(23,[1,3])
        assert free(A,q) and np.max(A@A.T-2*np.eye(23,dtype=int))<=1
        P = interval(23)
        assert np.all((q-2)*(P@A+(P@A).T)<=2*gap(A))
    print('local laws and binary two-step translations verified',flush=True)


def packing30():
    """LP optima, signed singleton faces and explicit diagnostic controls."""
    from collections import Counter
    from fractions import Fraction as F
    from math import lcm
    import numpy as np
    import sympy as sp
    from dag_controls import interval, lex, masks
    from dag_turn14_trackA_lab import prime, free, saturated, saturate, reach
    from dag_turn17_trackA_lab import fixtures
    from dag_turn23_trackA_lab import lp, rational_ray

    def opt(M, i, sign):
        # min c^T w, M w <= 1, w a probability. C=M-J.
        # A single homogeneous cone encodes primal and dual with equal costs.
        n = len(M)
        I = np.eye(n, dtype=np.int64)
        c = sign*I[i]
        J = np.ones_like(M)
        C = M-J
        res = lp(c, M, J[0], J[:1], [1])
        assert res.success
        X = np.r_[1, res.x, -res.ineqlin.marginals]
        def valid(Y):
            k, w, p = Y[0], Y[1:1+n], Y[1+n:]
            return (k > 0 and min(Y) >= 0 and sum(w) == k and
                    max(C @ w) <= 0 and min(C.T @ p+k*c.astype(object)) >= c@w)
        fr = [F(float(x)).limit_denominator(10**6) for x in X]
        den = lcm(*(x.denominator for x in fr))
        Y = np.array([int(x*den) for x in fr], dtype=object)
        if not valid(Y):
            b = np.eye(2*n+1, dtype=np.int64)
            w, p = b[1:n+1], b[n+1:]
            L = np.vstack((b, -C @ w, C.T @ p+np.outer(c, b[0])-c @ w))
            Y = rational_ray(L, (w.sum(axis=0)-b[0])[None, :], X)
        assert valid(Y)
        return sp.Rational(Y[1+i], Y[0])

    def face(A, q, i):
        n = len(A)
        B = sp.eye(n)+q*sp.Matrix(A)
        U, e = B.inv(), sp.ones(n, 1)
        L = (q*e*e.T-B-B.T)/(q-2)
        T = U.T*L*U
        v, p = T*e, U*e
        C = T[i,i]
        assert C
        t = -v[i]/C
        z, mu = p+t*U[:, i], v+t*T[:, i]
        H = [j for j in range(n) if j != i]
        P, Pi = sum(p), sum(B.extract(H, H).inv())
        assert Pi == P-p[i]*sum(U[:,i])/U[i,i]
        assert L*z == B.T*mu and mu[i] == 0
        assert B*z == e+t*sp.eye(n)[:,i] and sum(mu) == (z.T*L*z)[0]
        # The deletion line with coordinate x at the candidate slack label.
        R = B.extract(H, H).inv()
        g = R*B.extract(H, [i])
        a = 1-sum(g)
        b = (B.extract([i], H)*R*sp.ones(n-1, 1))[0]-1
        beta = 1-(B.extract([i], H)*g)[0]
        assert sum(z) == Pi+a*z[i] and t == b+beta*z[i]
        # Check the two general packing identities as affine functions on
        # the probability simplex, using its unit vectors as a basis.
        Z, delta, h = sum(z), 1-sum(mu), q-2
        s = B*z-e
        Astar = z+h*mu
        const = ((q*Z+h)*(Z-1)+h*delta)
        assert 2*s.dot(z) == const
        assert (2*Z*s - const*e ==
                h*((Z-1)**2+(2*Z-1)*delta)*e + 2*Z*(sum(Astar)*e-B.T*Astar))
        assert const*e-(q*Z+h)*s == h*delta*e+(q*Z+h)*(Z*e-B*z)
        assert (q*Pi-1)*a-b+(q*a*a-2*beta)*z[i] == 0
        return (P, Pi, sum(v), C, t, z, mu, U, T, B)

    def diagnostics():
        R = sp.Rational
        A = masks((6, 12, 24, 48, 224, 129, 163, 3))
        assert free(A, 3) and reach(A, 8).all() and prime(A) and saturated(A, 3)
        # Every open row induces an acyclic graph.
        for row in A:
            J = np.flatnonzero(row)
            D = A[np.ix_(J, J)]
            assert not np.linalg.matrix_power(D, len(J)).any()
        P, Pi, m0, C, t, z, mu, U, T, B = face(A, 3, 6)
        assert (P, Pi, U[6,6], m0, C, t, sum(mu), sum(z)) == (
            R(721,506), 1, -R(2107,2024), R(829871,256036), R(402437,128018),
            R(4579,5348), R(5725,6112), R(1399,1528))
        assert z*42784 == sp.Matrix([-368,10405,3979,6814,6121,5869,-6321,12673])
        assert mu*42784 == sp.Matrix([9379,3142,3079,6103,8686,4654,0,5032])
        delta = 1-sum(mu)
        assert C*z[0]**2-delta*U[0,6]**2 == -R(4601,64009)
        # A positive definite 3x3 block plus an entrywise nonnegative remainder.
        W = 18963*(T-T[:,6]*T[6,:]/C+mu*mu.T/delta)
        D = sp.zeros(8)
        J = [1,3,7]
        D[1,1], D[3,3], D[7,7] = 1315, 7237, 5095
        D[1,3] = D[3,1] = -134
        D[1,7] = D[7,1] = -1205
        assert min(W-D) >= 0 and W[6,:] == sp.zeros(1,8)
        assert all(D.extract(J[:j], J[:j]).det() > 0 for j in (1,2,3))
        def literal(B, i, w, p, alpha, eta, r, beta):
            n = B.rows
            e, u = sp.ones(n,1), sp.eye(n)[:,i]
            assert min(w) >= 0 and sum(w) == 1 and max(B*w) <= 1
            assert min(eta) >= 0 and sum(eta) == 1 and max(B.T*eta) <= 1
            assert min(p) >= 0 and min(B.T*p+u) >= alpha and alpha-sum(p) == w[i]
            assert min(r) >= 0 and min(B*r-u) >= beta and sum(r)-beta == eta[i]
            assert w[i] > 2*eta[i]
        vm = sp.Matrix
        H = vm([1,1,1,1,1,1,0,1])
        literal(B, 6, vm([30,0,36,10,24,5,33,0])/138, vm([18,2,27,0,6,0,23,0])/46,
                R(87,46), H/7, H/5, R(7,5))
        for q in (3,4,5):
            D = lex(interval(q+1), [masks((2,0))]+[interval(1)]*q)
            P, Pi, m0, C, t, z, mu, U, T, B = face(D,q,0)
            assert free(D,q) and reach(D,len(D)).all() and m0>1
            assert z == mu == vm([0]+[1]*(q+1))/(q+1) and t == R(q-1,q+1)
            if q == 3:
                assert (P,Pi,U[0,0],m0,C) == (R(46,41),1,-R(40,41),R(2576,1681),R(3580,1681))
            A = lex(interval(q+1), [masks((2,0))]+[interval(1)]*(q-1)+[masks((0,0))])
            assert free(A,q) and reach(A,len(A)).all()
            P, Pi, m0, C, t, z, mu, U, T, B = face(A,q,0)
            assert P*Pi*U[0,0] < 0 and (Pi < 0 or q*Pi > 2)
            assert min(z)>0 and min(mu[1:])>0 and C>0 and t>0 and m0>sum(mu)>1
            lo, hi = opt(np.array(B,dtype=np.int64),0,1), opt(np.array(B.T,dtype=np.int64),0,-1)
            assert lo > (q-1)*hi > 0
            if q == 3:
                assert z*57529 == vm([1317,15469,14020,14503,7171,7171])
                assert mu*57529 == vm([0,14152,14590,21091,7471,7471])
                assert (P,Pi,U[0,0],m0,C,t,sum(mu)) == (
                    R(192,163), R(166,161), -R(161,163), R(48000,26569),
                    R(57529,26569), R(32255,57529), R(64775,57529))
                literal(B, 0, vm([19,5,16,22,10,10])/82, vm([41,0,36,51,6,6])/82,
                        R(159,82), vm([5,19,22,28,10,10])/94,
                        vm([0,47,38,41,20,20])/94, R(161,94))
            assert (lo,hi,sum(mu)) == {
                3:(R(19,82),R(5,94),R(64775,57529)),
                4:(R(235,1227),R(41,1383),R(9252174,8725217)),
                5:(R(1693,10418),R(217,11458),R(6217888411,5994918403))}[q]
            print('  positive interior separation' , q, lo, hi, 'm', sum(mu))

    def proposals():
        rng = np.random.default_rng(30023)
        one, pair = interval(1), masks((2,0))
        rel = dict(fixtures())['Relax14']
        yield 3, masks((6,12,24,48,224,129,163,3))
        yield 3, rel
        yield 3, rel.T
        yield 3, lex(interval(4), [rel, pair, one, interval(4)])
        yield 3, lex(interval(4), [rel, rel, one, one])
        for q in (3,4,5):
            C = interval(q+1)
            yield q, lex(C, [pair]+[one]*q)
            yield q, lex(C, [pair]+[one]*(q-1)+[masks((0,0))])
            yield q, lex(C, [interval(2*q+1,2), pair]+[one]*(q-1))
            yield q, lex(interval(3*q+1,3), [pair, C]+[one]*(3*q-1))
            for n in (q+3,2*q+2,3*q+2,4*q+3):
                for j in range(4):
                    D = saturate(interval(n), q, rng)
                    if j % 2:
                        D[(rng.random(D.shape)<.09) & (interval(n)==0)] = 0
                    yield q, D

    diagnostics()
    tally = Counter()
    for q, A in proposals():
        n = len(A)
        assert free(A, q) and reach(A,n).all()
        M = np.eye(n,dtype=np.int64)+q*A
        P = sum(sp.Matrix(M).inv())
        m0 = P*(q*P-2)/(q-2)
        if m0 < 1:
            continue
        tally[q,'graphs'] += 1
        for i in range(n):
            lo, hi = opt(M,i,1), opt(M.T,i,-1)
            tally[q,'labels'] += 1
            if lo <= (q-1)*hi:
                continue
            tally[q,'sep'] += 1
            P, Pi, _, C, t, z, mu, U, T, B = face(A,q,i)
            if not (P*Pi*U[i,i] < 0 and (Pi < 0 or q*Pi > 2) and C>0 and t>0):
                continue
            tally[q,'minor'] += 1
            if min(z)>0 and min(mu[:i]+mu[i+1:])>0:
                assert sum(mu) >= 1
                tally[q,'interior'] += 1
    for q, expected in ((3,(22,245,29,19,1)), (4,(18,217,32,23,1)), (5,(20,294,40,20,1))):
        assert tuple(tally[q,k] for k in ('graphs','labels','sep','minor','interior')) == expected
        print('  packing sweep q,graphs,labels,separation,minor+curvature+slack,interior',
              q, *(tally[q,k] for k in ('graphs','labels','sep','minor','interior')))


def conditioning30():
    from collections import Counter
    import numpy as np
    import dag_turn27_trackA_lab as t27
    from dag_turn27_trackA_lab import (cases, adapt, twin, reach, free, cone,
        optimize, safe_cert, rational_ray, final_price, prime, masks, interval,
        fixtures, lex)
    # Closed form of the all-price version of packing (6), tail rows.
    def elim(A,k):
        sub=(A@(1-A).T).T==0  # sub[i,j] iff O_j lies in O_i
        if k=='Q':
            sub &= A.astype(bool)
            return np.flatnonzero((sub@A).max(1)<sub.sum(1))
        np.fill_diagonal(sub,False)
        return np.flatnonzero((sub@A).max(1)<sub.sum(1)-1)

    def strict(g,L,E):
        r=optimize(g,L,E)
        d=g['d'][0]
        if not r.success or r.fun>=1-1.e-8:
            assert safe_cert(L,E) or safe_cert(L,E,d)
            return None
        x=rational_ray(L,E,np.r_[1,r.x])
        assert d@x>0
        return x

    def parallel(g,L,E,x,assigned):
        # Probe each original face (no earlier pivot in the same round).
        forced=[('y',i) for i in assigned]
        flex=[]
        for i in range(len(g['s'])):
            if i in assigned:continue
            for a,b in ('sy','ys'):
                if g[a][i]@x==0:continue
                G=np.vstack((E,g[a][i]))
                r=optimize(g,L,G)
                if not r.success:
                    assert safe_cert(L,G)
                    forced.append((b,i))
                    break
                w=rational_ray(L,G,np.r_[1,r.x])
                assert w[0]>0 and min(L@w)>=0 and not any(G@w)
            else:
                flex.append(i)
        M=np.vstack([E]+[g[b][i] for b,i in forced])
        assert strict(g,L,M) is None
        return flex

    def replay(gen):
        c=Counter(); seen=set()
        for q,B in gen():
            sig=(q,B.tobytes())
            if twin(B) or not reach(B,len(B)).all() or sig in seen:continue
            assert free(B,q)
            seen.add(sig)
            for k in ('V','Q'):
                g,L,E=cone(B,q,k)
                x=strict(g,L,E)
                if x is None:continue
                assert q==3
                c[k]+=1
                c['prime']+=int(prime(B))
                H=elim(B,k)
                P=[i for i in range(len(B)) if i not in H]
                c['pivots'+k]+=len(H)
                assert final_price(B,q,k,P)
                # Every old strict case also has a genuinely stronger pivot.
                assert any(safe_cert(L,np.vstack((E,g['s'][i]))) for i in P
                           if g['s'][i]@x>0)
        print('T27 dissection',gen.__name__,len(seen),dict(c),flush=True)
        return len(seen),tuple(c[i] for i in ('V','Q','prime','pivotsV','pivotsQ'))
    assert replay(cases)==(1492,(21,19,13,174,214))
    assert replay(adapt)==(403,(17,10,7,90,69))

    A=masks((491570, 491572, 491576, 491569, 1015904, 1016000, 1032576, 1032960, 1048079, 1047583, 1034303, 1036351, 1040447, 1033278, 163855, 327680, 917504, 262144, 524288, 16384))
    small=[masks(c) for c in ((8,9,3,16,4),(28,5,24,48,32,2),(48,52,49,7,96,64,8),(114,116,112,23,96,192,128,8),(226,228,232,225,47,192,384,256,16))]
    assert prime(A)
    for B,z,H in [(A,[37936]+[0]*14+[9660,5124,0,4732,11068,8956]+[2415]*4+
                 [0]*10+[5736,0,0,784,8716,12376],list(range(4,14))+[16]),
                 (small[0],[2253,840,0,553,471,594,0,420,454,870,504],[])]:
        assert free(B,3) and reach(B,len(B)).all() and elim(B,'Q').tolist()==H
        g,L,E=cone(B,3,'Q')
        w=np.array(z,dtype=object)
        assert min(L@w)>=0 and not any(E@w) and g['d'][0]@w>0
        assert not any(g['y'][H]@w)
        if B is small[0]:
            assert np.array_equal(E[0]-E[1],g['t'][0]-g['t'][1]-g['y'][0]-2*g['y'][1])
            assert np.array_equal(-4*g['d'][0],(g['s']-E)[[0,2,3,4]].sum(0)-2*g['y'][1])
        assert t27.closure(B,3,'Q')[0]==([[
            ('y',i) for i in range(14)]+[('s',14),('y',15),('y',16),('s',18),('s',19)]]
            if B is A else [[('y',1),('s',2),('s',3),('s',4)]])
        C=lex(B,[interval(4)]*len(B))
        h,J,M=cone(C,3,'Q')
        u=np.r_[4*w[0],np.repeat(w[1:],4)]
        assert free(C,3) and min(J@u)>=0 and not any(M@u) and h['d'][0]@u>0
        assert elim(C,'Q').tolist()==[4*i+j for i in H for j in range(4)]


    # Follow strict instances past all ordinary packing deletions. For each
    # survivor test both zero faces on the original cone, then impose one batch.
    def catalog(A,small):
        one=interval(1)
        R=dict(fixtures())['Relax14']
        for B in [A,*small]:
            yield B
            for i,j in zip(*B.nonzero()):
                C=B.copy()
                C[i,j]=0
                yield C
            for i,j in zip(*np.nonzero(~reach(B,2).T&~B.astype(bool))):
                C=B.copy()
                C[i,j]=1
                yield C
        for B in [A,small[0],R]:
            for C in [small[0],R]:
                for r in (1,2):
                    blocks=[B,one,one,one]
                    blocks[r]=C
                    yield lex(interval(4),blocks)
            for i in range(len(B)):
                H=[one]*len(B)
                H[i]=interval(4)
                yield lex(B,H)

    c=Counter();seen=set();best=0
    for B in catalog(A,small):
        if B.tobytes() in seen or not reach(B,len(B)).all():continue
        seen.add(B.tobytes())
        assert free(B,3)
        for k in ('Q','V'):
            g,L,E=cone(B,3,k)
            x=strict(g,L,E)
            if x is None:continue
            c[k]+=1
            H=elim(B,k)
            G=np.vstack([E,g['y'][H]])
            w=strict(g,L,G)
            if w is None:continue
            assert k=='Q'
            c['remain']+=1
            c['prime']+=int(prime(B))
            c['nopack']+=not len(H)
            possible=parallel(g,L,E,w,H)
            c['2+']+=len(possible)>=2
            best=max(best,len(possible))
    print('Packing adversaries',len(seen),dict(c),'max flexible',best,flush=True)
    assert (len(seen),best)==(277,5)
    assert c==Counter(Q=142,V=31,remain=112,prime=71,nopack=27,**{'2+':26})



def paired30():
    """Sink prices, exact dual obstructions, strong prime trials."""
    import numpy as np
    from collections import Counter
    from dag_controls import masks, interval, lex
    from dag_turn14_trackA_lab import free, prime, gap, reach
    from dag_turn23_trackA_lab import lp, rational_ray
    from dag_turn26_uhp_datg_lab import fixtures

    def price(A, q, z, signed=False):
        b, n = int(z[0]), len(A)
        a, pi = np.array(z[1:n+1], object), np.array(z[n+1:], object)
        assert b > 0 and sum(a) == b and min(pi) >= 0
        assert min(a + int(signed)*pi) >= 0
        D = gap(A) @ pi - A.T @ a
        assert min(D) >= 0 and max(a + q*(q-2)*(A @ pi) - D) <= b

    def obstruction(A, q, b, u, y):
        u, y = np.array(u, object), np.array(y, object)
        assert min(u-y) >= 0 and min(y) >= 0 and sum(y) < b
        assert min(A @ u + y) >= b and max(gap(A) @ u - q*(q-2)*(A.T @ y)) <= 0

    def find(A, q, signed=False):
        # The optimizer nominates a basis. Replay the integer vector.
        n = len(A)
        I, F, j = np.eye(n, dtype=int), gap(A), np.ones((n, 1), int)
        L = np.block([[0*j, I, int(signed)*I], [0*j, 0*I, I],
                      [0*j, -A.T, F], [j, -I-A.T, F-q*(q-2)*A]])
        E = np.r_[-1, np.ones(n, int), np.zeros(n, int)][None, :]
        r = lp(np.r_[np.zeros(n), np.ones(n)], -L[:, 1:], L[:, 0],
               E[:, 1:], -E[:, 0], bounds=[(None, None)]*n + [(0, None)]*n)
        if not r.success:
            return False
        z = rational_ray(L, E, np.r_[1, r.x])
        price(A, q, z, signed)
        return True

    def common(A):
        k4free = True
        for i, j in zip(*np.nonzero(A)):
            U = np.flatnonzero(A[i] & A[j])
            if len(U):
                H = A[np.ix_(U, U)]
                if H.any(1).all():
                    return False, False
                if H.any():
                    k4free = False
        return True, k4free

    names = {'Mirror14', 'Best14', 'Relax14', 'Z31', 'Z31edit', 'Paley43',
             'H76', 'H102', 'nested92', 'Z31binary', 'Z63extra'}
    seen = set()
    for name, q, A in fixtures():
        if name not in names or (name, q) in seen:
            continue
        seen.add((name, q))
        assert free(A, q)
        if name == 'Relax14':
            obstruction(A, q, 7, [0,1,0,1,0,1,1,2,7,5,7,7,7,7],
                        [0,1,0,1,0,1,1,2,0,0,0,0,0,0])
            obstruction(A.T, q, 7, [1,3,4,3,4,3,4,3,1,1,1,1,1,0],
                        [1,0,0,0,0,0,0,0,1,1,1,1,1,0])
            price(A, q, [7,0,0,0,0,-2,0,0,0,1,2,1,2,1,2]+[0]*4+[2]+[0]*9, True)
            assert find(A.T, q, True)
        else:
            assert find(A, q) and find(A.T, q)
    assert {z[0] for z in seen} == names and len(seen) == 13
    print("Paired controls in both orientations, signed needed on Relax14", sorted(seen), flush=True)

    P = masks((962,2020,872,1776,4065,64,128,256,512,1056,2144,4320,485))
    assert free(P, 4) and reach(P, len(P)).all() and prime(P)
    assert common(P) == common(P.T) == (True, False)
    obstruction(P, 4, 60, [4,6,11,3,9,51,60,60,60,60,9,11,6],
                [4,6,11,3,9,0,0,0,0,0,9,11,6])
    obstruction(P.T, 4, 46, [46,15,46,46,46,11,8,3,9,14,0,46,31],
                [0,0,0,0,0,11,8,3,9,14,0,0,0])
    price(P, 4, [36,0,0,-4,0,-5]+[9]*5+[0]*3+[0,0,4,0,5]+[0]*8, True)
    assert find(P.T, 4, True)

    for q in range(5, 22):
        n, h = q+1, q-2
        A = lex(np.array([[0,1],[0,0]]), [interval(n)]*2)
        t, D = (2, [0,4]) if q == 6 else (1, list(range(0,n,3)))
        for i in range(n):
            omit = ([0] if i%2 == 0 else [2,4]) if q == 5 else [(t*i+j)%n for j in D]
            A[i, n+np.array(omit)] = 0
        assert free(A, q) and common(A) == common(A.T) == (True, True)
        for side, G in enumerate((A, A.T)):
            if q == 5:
                b = 32
                top = [1,7]*3 if side else [5,3]*3
            else:
                b = h*(q-1)
                top = [len(D)]*n
            y = [0]*n + top if side else top + [0]*n
            obstruction(G, q, b, [v or b for v in y], y)
            z = [n*(n-1)] + ([n]*n + [-1]*n + [0]*n + [1]*n if side else
                              [-1]*n + [n]*n + [1]*n + [0]*n)
            price(G, q, z, True)

    def bits(R):
        while R:
            b = R & -R
            yield b.bit_length()-1
            R -= b

    def sample(n, q, k4, rng):
        A = interval(n)
        rows = [1 << ((i+1) % n) for i in range(n)]
        def eligible():
            for i in range(n):
                for j in bits(rows[i]):
                    U = rows[i] & rows[j]
                    if not U:
                        continue
                    if k4:
                        if any(rows[k] & U for k in bits(U)):
                            return False
                    elif all(rows[k] & U for k in bits(U)):
                        return False
            return True
        dist = np.minimum(q, (np.arange(n)[None,:] - np.arange(n)[:,None]) % n)
        for raw in rng.permutation(n*n):
            i, j = divmod(int(raw), n)
            if dist[j, i] < q or A[i, j]:
                continue
            rows[i] |= 1 << j
            if not eligible():
                rows[i] ^= 1 << j
                continue
            A[i, j] = 1
            np.minimum(dist, dist[:, i, None]+1+dist[j,:], out=dist)
        return A

    rng = np.random.default_rng(300435)
    stats, hashes = Counter(), set()
    k4ships = Counter()
    for q in (3, 4):
        for k4 in (True, False):
            for n in (9, 11, 13, 16, 19):
                for _ in range(34):
                    A = sample(n, q, k4, rng)
                    key = q, A.tobytes()
                    if key in hashes or not prime(A):
                        continue
                    hashes.add(key)
                    ok, independent = common(A)
                    assert free(A, q) and reach(A, n).all() and ok and (independent or not k4)
                    if independent and q == 3:
                        z = 1 + (np.arange(n,dtype=int)**2+7*len(hashes))%13
                        for r in (1,2):
                            R = reach(A,r)
                            bad = (1-gap(A)) @ A.T
                            clean = R & (bad == 0)
                            k4ships[r, "all rows clean"] += int(clean.any(1).all())
                            assert ship_qp(A,q,z,R)[0] >= 0
                            k4ships[r, "KKT"] += 1
                    if not (find(A, q) or find(A.T, q)):
                        assert q == 4 and not independent
                        I = np.eye(n, dtype=int)
                        j = np.ones((n,1), int)
                        for G in (A, A.T):
                            L = np.block([[0*j,I,-I], [0*j,0*I,I], [-j,G,I],
                                          [0*j,-gap(G),q*(q-2)*G.T]])
                            E = np.zeros((1, 1+2*n), int)
                            sol = lp(np.r_[np.zeros(n),np.ones(n)], -L[:,1:], L[:,0])
                            z = rational_ray(L, E, np.r_[1,sol.x])
                            obstruction(G, q, z[0], z[1:n+1], z[n+1:])
                        assert find(A, q, True)
                        stats[q, 'signed only'] += 1
                        continue
                    stats[q, 'K4-free' if independent else 'sink, contains K4'] += 1
    assert stats == Counter({(3,'K4-free'):165,(3,'sink, contains K4'):112,
                             (4,'K4-free'):162,(4,'sink, contains K4'):70,(4,'signed only'):3})
    assert [k4ships[r,k] for r in (1,2) for k in ('KKT','all rows clean')] == [165,61,165,68]
    print("K4-free q=3 shipment trials", sorted(k4ships.items()), flush=True)
    print("Paired prime survey, old prices or verified signed-only", sorted(stats.items()), flush=True)

def algebra30():
    """Check the rational identities of both local cost laws independently."""
    import sympy as sp
    a,b,r,s = sp.symbols("a b r s")
    P = (a*a+b*b)/(a+b)**2
    assert sp.cancel(sp.Rational(2,3)*(sp.Rational(1,2)-P/4)*a*b -
                     (a*b/(a+b))**2 - a*b*(a-b)**2/(6*(a+b)**2)) == 0
    z = 1-4*r/(2*r+3+s)
    H = 1+4*r+2*r*s
    p = 2*z*z+(1-2*z)**2/3
    mean = 2*r*z+(1-2*z)*(3+s)/3
    assert sp.cancel(H-4*mean**2/(1-p)-4*(1-r)**2-2*(1-r)*s-s*s/3)==0
    assert sp.expand(5*H-3*(2*r+1+s/3)**2 -
        (-12*r*r+8*r+2+(6*r-2)*s-s*s/3)) == 0
    print("Symbolic cost identities passed.",flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Exact certificate replay requires assertions enabled")
    algebra30()
    ship_laws30()
    ship_probes()
    packing30()
    conditioning30()
    paired30()
    print('All Turn 30 checks passed.', flush=True)
