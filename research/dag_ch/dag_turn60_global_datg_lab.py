"""Turn 60. Exact certificates and identity checks. No numerical optimization."""
from itertools import combinations
from sympy import Matrix, Rational as Q, diag, eye, ones, zeros, symbols, diff, cancel, expand


def mass(w, sites):
    return sum(w[j] for j in sites)


def neighbors(A):
    V = set(range(A.rows))
    exits = [{j for j in V if A[i, j]} for i in V]
    preds = [{j for j in V if A[j, i]} for i in V]
    gaps = [V - {i} - exits[i] - preds[i] for i in V]
    return V, exits, preds, gaps


def legal(A):
    assert A.trace() == 0 and min(A) == 0 and max(A + A.T) <= 1
    assert (A**3).trace() == 0 and (A**2).multiply_elementwise(A.T) == zeros(A.rows)


def peel(A, w, sites, outside, t):
    """Replay (9)-(10) on one specified set, recording the exact remainder."""
    V, O, I, _ = neighbors(A)
    X, Y = set(sites), set(outside)
    assert not X & Y and X
    assert all(not (O[j] - X - Y) for j in X)
    x = mass(w, X)
    assert 0 <= t <= x
    scores = (eye(A.rows) + 3*A)*w
    earlier, widths = set(), zeros(A.rows, 1)
    atomic = remainder = prefix = 0
    while earlier != X:
        current = X - earlier
        q = mass(w, earlier)
        j = min(current, key=lambda k: (w[k] + 3*mass(w, O[k] & current), k))
        slack = x-q-w[j]-3*mass(w, O[j] & current)
        assert slack >= 0
        misses = mass(w, earlier - O[j])
        assert w[j]+3*mass(w, O[j] & X) == x+2*q-3*misses-slack
        ell = widths[j] = min(w[j], max(0, t-q))
        prefix += ell*scores[j]
        atomic += ell**2
        remainder += ell*(ell+slack+3*misses)
        earlier.add(j)
    assert sum(widths) == t
    H = 0
    for y in Y:
        c, b = mass(w, X & I[y]), mass(widths, I[y])
        assert 0 <= b <= min(c, t)
        H += w[y]*min(c, t)
        remainder += 3*w[y]*min(c-b, t-b)
    assert remainder >= atomic
    assert 3*H == prefix - t*(x+t) + remainder
    return H, remainder


def peeling_witness():
    A = zeros(7)
    for i, j in [(1,2),(2,3),(3,4),(4,1),(1,5),(5,3),(2,6),(4,6),(5,6)]:
        A[i, j] = 1
    for j in range(1,7):
        A[0,j] = 1
    legal(A)
    V, O, I, F = neighbors(A)
    X = O[0]
    assert X == set(range(1,7))
    assert all((i in {1,3,6}) != (j in {1,3,6}) for i in X for j in O[i])
    incoming = [len(I[y] & X) for y in sorted(X)]
    assert incoming == [1,1,2,1,1,3]
    assert min(incoming) > 0 and 3*max(incoming) > len(X)
    # Certify both hereditary hypotheses on this one witness. Any minimal
    # strict support would produce a positive subunit equalizer on itself.
    supports = 0
    for order in range(1,7):
        for S in combinations(sorted(X), order):
            U = (eye(order) + 3*A.extract(S,S)).inv()
            for M in (U, U.T):
                p = M*ones(order,1)
                assert min(p) <= 0 or sum(p) >= 1
            supports += 1
    assert supports == 63
    peel(A.T, ones(7,1)/6, X, {0}, Q(7,12))
    print("Peeling obstruction verified. Internal incoming counts", incoming)


def two_tails(A, w, i, cutoff):
    """Complementary price peeling (11a) and reverse occupation in (11)."""
    V,O,I,F = neighbors(A)
    positive = {j for j in V if w[j] > 0}
    R = (O[i] | F[i]) & positive
    amount = mass(w,R)
    u = min(amount, max(0,(1-amount-3*cutoff)/2))
    b = {j:mass(w,O[j]&I[i]) for j in R}
    heavy = {j for j in R if b[j]>cutoff}
    assert heavy <= F[i] and mass(w,heavy) >= u
    earlier, atoms = set(), 0
    while mass(w,earlier) < u:
        current = R-earlier
        q = mass(w,earlier)
        j = min(current,key=lambda v:(w[v]+3*mass(w,O[v]&current),v))
        assert w[j]+3*mass(w,O[j]) == 1
        assert 3*b[j] >= 1-amount-2*q and j in heavy
        atoms += min(w[j],u-q)**2
        earlier.add(j)
    assert 3*sum(w[j]*(b[j]-cutoff) for j in heavy) >= u*(1-amount-3*cutoff-u)+atoms
    X = I[i] & positive
    if X:
        t = min(cutoff,mass(w,X))
        H,_ = peel(A.T, w, X, F[i], t)
        assert t*mass(w,F[i])-H == sum(w[j]*max(0,t-b[j]) for j in R & F[i])
    return u


def continued_deletion(A, p, U, i, start):
    """Check one post-deletion switch on the asymmetric identity fixture."""
    V,O,I,F = neighbors(A)
    n = A.rows
    B = eye(n)+3*A
    t = start+Q(1,100)
    raw = p-t*U[:,i]
    v = raw.applyfunc(lambda x:max(x,0))
    missing = (-raw).applyfunc(lambda x:max(x,0))
    b = B*missing
    s = 1-sum(v)
    assert min(raw)<0 and s>0 and v[i]>0
    assert B*v == ones(n,1)-t*eye(n)[:,i]+b
    d = min([v[i]]+[(s+b[k])/2 for k in I[i] if v[k]>0])
    z = v-d*eye(n)[:,i]
    assert z[i]>0
    gains = {y for y in F[i] if 3*mass(v,O[y]&I[i]) <= s+d+b[y]}
    N = A.copy()
    for y in gains:
        for k in O[y]&I[i]:
            N[y,k] = 0
        N[i,y] = 1
    legal(N)
    excess = (eye(n)+3*N)*z-sum(z)*ones(n,1)
    assert excess[i] == 3*mass(v,gains)+s+b[i]-t
    assert all(excess[j]>=0 for j in V-{i} if z[j]>0)
    assert excess[i]<0 and any(excess[j]>0 for j in V-{i} if z[j]>0)


def inverse_and_shared_switch():
    # Turn 3 section 1, fixed asymmetric arithmetic input. P > 1 here.
    masks = (48,5,128,70,544,524,19,337,75,270)
    n = len(masks)
    A = Matrix(n,n,lambda i,j: (masks[int(i)] >> int(j)) & 1)
    legal(A)
    for M in (A, A.T):
        V,O,I,F = neighbors(M)
        B = eye(n)+3*M
        U = B.inv()
        one = ones(n,1)
        p, r = U*one, U.T*one
        P = sum(p)
        e = 1-P
        assert P == sum(r) == Q(519005,455381) and p != r
        assert min(p) > 0 and min(r) > 0
        H = (B-ones(n)).inv()
        assert U+p*r.T/e == H and e*H*one == p and e*H.T*one == r
        g = B.T*p-one
        assert p.dot(g) == 0 and g == B.T*(p-r)
        X = diag(*p)
        price = M*X*M
        assert B*X*B == X+3*(M*X+X*M)+9*price
        arc_excess = arc_mass = total_peel = 0
        t = min(mass(p,O[i]) for i in V)/2
        for i in V:
            oi, li, fi = [mass(p,S) for S in (O[i], I[i], F[i])]
            assert 3*oi == 1-p[i] and 3*li == 1-p[i]+g[i]
            assert 3*fi == 1-p[i]-g[i]-3*e
            assert 3*sum(p[j]*price[i,j] for j in V) == oi-sum(p[j]**2 for j in O[i])
            _, R = peel(M,p,O[i],F[i],t)
            L = sum(p[j]*max(0,t-price[i,j]) for j in F[i])
            total_peel += p[i]*(R+3*L-t*(oi-p[i]+t))
            ti = min(p[k]/U[k,i] for k in V if U[k,i] > 0)
            w = p-ti*U[:,i]
            assert min(w) == 0 and B*w == one-ti*eye(n)[:,i]
            assert sum(w) == P-ti*r[i] and B.T*w == one+g-ti*B.T*U[:,i]
            two_tails(M,p,i,t)
            if sum(w)<1:
                assert two_tails(M,w,i,(1-sum(w))/2)>0
                continued_deletion(M,p,U,i,ti)
            for j in F[i]:
                assert mass(w,O[j]&I[i]) == price[j,i]-ti*mass(U[:,i],O[j]&I[i])
            for j in O[i]:
                common, prev = O[i]&O[j], I[i]&I[j]
                Y = V - {i,j} - I[i] - I[j] - common
                D = 1-3*mass(p,Y)
                assert D-p[i] == 3*e+2*(p[j]-p[i])+g[i]+g[j]+3*(mass(p,common)-mass(p,prev))
                arc_excess += p[i]*p[j]*(D-p[i])
                arc_mass += p[i]*p[j]
                if common:
                    assert all(not (O[k]-common-Y) for k in common)
                    # Algebra of (13), using a nonconstant input on every column.
                    mu = zeros(n,1)
                    for k in common:
                        mu[k] = Q(1,len(common))
                    h = B.T*mu
                    N = V-common-Y
                    coef = Matrix([2-3*int(k in N)-2*int(k in common) for k in range(n)])
                    residual = Matrix([(1-h[k] if k in common else 3-h[k] if k in Y else 0) for k in range(n)])
                    assert coef.T*H == mu.T+residual.T*H
        assert arc_excess == 3*e*arc_mass+sum(p[i]*g[i]**2 for i in V)/3
        assert total_peel == -3*t*e*P

    # A two-root switch with a shared blocker. Check signed residuals (6)-(7),
    # irrespective of whether an actual improving move is available.
    M = zeros(7)
    for i,j in [(0,3),(1,3),(3,4),(4,2),(2,0),(2,1),(5,2),(5,6),(6,0)]:
        M[i,j] = 1
    legal(M)
    V,O,I,F = neighbors(M)
    B = eye(7)+3*M
    U = B.inv()
    one = ones(7,1)
    p,r = U*one,U.T*one
    w = Matrix([2,1,3,4,2,1,2])/30
    d = one-B*w
    b = Matrix([1,1,0,0,0,0,0])/60
    z = w-b
    lam = Q(7,6)
    assert min(d) >= 0 and w == p-U*d and min(z) > 0
    residual = (1-lam*(sum(p)-r.dot(d)-sum(b)))*one-d-B*b
    assert residual == B*z-lam*sum(z)*one
    new = M.copy()
    for y in (4,5):
        D = {0,1}
        N = O[y] & (I[0]|I[1]|D)
        assert 2 in N and mass(z,N) < sum(mass(z,O[y] & I[i]) for i in D)
        for j in N:
            new[y,j] = 0
        for i in D:
            new[i,y] = 1
            residual[i] += 3*z[y]
        residual[y] -= 3*mass(z,N)
    legal(new)
    assert residual == (eye(7)+3*new)*z-lam*sum(z)*one
    print("Inverse rays, shared deletions, common sets and arc/price identities passed.")


def symbolic_checks():
    P,W,r,t,m,s,h,D,lam = symbols("P W r t m s h D lam")
    c = (1-lam*W)/(3-lam)
    assert cancel((1-3*c)-lam*(W-c)) == 0
    assert cancel((1-t-c)-lam*(W-c)-(2*c-t)) == 0
    assert cancel((1-W)/2-(P-W)/(3*P-1)-(1-P)*(3*W-1)/(2*(3*P-1))) == 0
    assert cancel(c.subs({lam:1/P, W:P-t*r})-t*r/(3*P-1)) == 0
    a,u,v,d,k,y = symbols("a u v d k y")
    qj,qk = u+m*d/2,v+m*k/2
    phi = (a-m/2)*qk+y*(1-d/m)*(qj-qk)
    obj = m**3/4+6*phi-(s+m)*(3*a-s-m)**2-D*(s+m)**3
    second = diff(obj,m,2).subs({s:1-m,a:(1+h)/3})
    assert cancel(second-(3*m/2-3*k+12*y*d*(v-u)/m**3-2+4*h-6*D)) == 0
    assert 2-Q(4,8)-Q(3,2)*Q(3,4)-Q(6,64) == Q(9,32)
    # A symbolic two-dimensional block with a nonsymmetric exterior.
    b11,b12,b21,b22 = symbols("b11 b12 b21 b22")
    a1,a2,j,l = symbols("a1 a2 j l")
    # First coordinate is the retained sum z, second is the discarded contrast w.
    B = Matrix([[b11,b12,a1],[b21,b22,a2],[j,l,s]])
    E = diag(1,0,1)
    Bnew = E*B*E+diag(b22,0,0)
    L = (B**2)[0,0]+(B**2)[1,1]+b11*b22-b12*b21
    assert expand((Bnew**3).trace()-(B**3).trace()+3*(B**3)[1,1]-3*b22*L) == 0
    print("Threshold jump, variable-mass curvature and symbolic compression passed.")


def trace(C, x):
    return ((C*diag(*x))**3).trace()


def attach(B, y, m, exits, entrances):
    R = B.row_join(entrances)
    R = R.col_join(exits.T.row_join(Matrix([[Q(1,2)]])))
    z = y.col_join(Matrix([m]))
    assert min(R) >= 0 and max(R+R.T) <= 1
    return R,z


def optimize(B, y, m, a):
    """Primal fill and dual threshold in (25) on a specified exterior."""
    V = range(B.rows)
    d = (a*ones(B.rows,1)-B*y).applyfunc(lambda t: max(0,t))
    u = B*diag(*y)*d
    cap = ones(B.rows,1)-d/m
    assert min(cap) >= 0
    price = u+m*d/2
    L = max(0,a-m/2)
    demand, theta = L, 0
    v = zeros(B.rows,1)
    for i in sorted(V,key=lambda j:price[j]):
        if demand == 0:
            break
        theta = price[i]
        v[i] = min(cap[i],demand/y[i])
        demand -= y[i]*v[i]
    assert demand == 0
    phi = sum(y[i]*price[i]*v[i] for i in V)
    assert phi == L*theta-sum(y[i]*cap[i]*max(0,theta-price[i]) for i in V)
    R,z = attach(B,y,m,v,d/m)
    assert min(R*z) >= a
    value = trace(B,y)+m**3/8+3*phi
    assert trace(R,z) == value
    return value


def cubic_checks():
    # One unequal-weight algebra fixture, including a saturated reciprocal
    # pair, unused pair capacity, binary arcs and gaps. No sign test on D.
    n = 7
    C = eye(n)/2
    for i,j in [(0,1),(1,2),(1,3),(2,4),(3,4),(3,5),(4,5),(4,6),
                (5,6),(5,0),(6,0),(6,1)]:
        C[i,j] = 1
    C[0,2] = C[2,3] = Q(3,4)
    C[0,4], C[2,0] = Q(1,5), Q(1,4)
    G = ones(n)-C-C.T
    x = Matrix([487,479,508,453,485,489,469])/3370
    a = Q(2401,6740)
    assert min(G) >= 0 and min(x)>0 and sum(x) == 1
    assert C*x == a*ones(n,1) and Q(1,3)<a<Q(3,8)
    X = diag(*x)
    P = C*X*C
    R = P*X*C
    T = trace(C,x)
    assert sum(x[i]*R[i,i] for i in range(n)) == T
    assert all(sum(x[j]*C[j,i]*P[i,j] for j in range(n)) == R[i,i] for i in range(n))
    h = 3*a-1
    for S in [(3,), (2,), (0,2), (1,4,6)]:
        W = [i for i in range(n) if i not in S]
        y = x.extract(W,[0])
        B = C.extract(W,W)
        m = mass(x,S)
        L = max(sum(C[i,j]*x[j] for j in S) for i in W)
        lost = (3*sum(x[i]*R[i,i] for i in S)
                -3*sum(x[i]*x[j]*C[i,j]*P[j,i] for i in S for j in S)
                +trace(C.extract(S,S),x.extract(S,[0])))
        assert T-trace(B,y) == lost
        assert min(B*y) == a-L
        assert (1-m)**3*(2*trace(B,y/(1-m))-max(0,3*min(B*y)/(1-m)-1)**2) == (
            2*(T-lost)-(1-m)*max(0,h+m-3*L)**2)
        optimize(B,y,m,a)
        if len(S)==1:
            j = S[0]
            assert lost == 3*m*R[j,j]-3*m*m*P[j,j]/2+m**3/8
    for i,j in [(0,2),(0,3),(0,4),(3,1)]:
        m = x[j]
        y = x+m*(eye(n)[:,i]-eye(n)[:,j])
        gamma = min(C[k,i]-C[k,j] for k in range(n) if k != j)
        omega = (P[i,i]+P[j,j])/2-C[i,j]*P[j,i]-C[j,i]*P[i,j]
        assert trace(C,y)-T == 3*m*(R[i,i]-R[j,j])+3*m*m*omega
        assert min((C*y)[k] for k in range(n) if k != j) == a+m*gamma
    total_change = correction = gain = optimized_change = 0
    # All summands in a single instance of the identity underlying (27).
    for i,j in combinations(range(n),2):
        m = x[i]+x[j]
        W = [k for k in range(n) if k not in (i,j)]
        B = C.extract(W,W)
        y = x.extract(W,[0])
        out = Matrix([(x[i]*C[i,k]+x[j]*C[j,k])/m for k in W])
        inc = Matrix([(x[i]*C[k,i]+x[j]*C[k,j])/m for k in W])
        new,z = attach(B,y,m,out,inc)
        eta = x[i]*x[j]*G[i,j]/m
        assert new*z == a*ones(n-1,1)+eta*eye(n-1)[:,-1]
        Tnew = trace(new,z)
        L = x[i]*P[i,i]+x[j]*P[j,j]+x[i]*x[j]*(Q(1,4)-C[i,j]*C[j,i])
        contrast = x[i]*x[j]*(R[i,i]+R[j,j]-R[i,j]-R[j,i])/m
        assert (Tnew-T)/3 == -contrast+eta*L
        opt = optimize(B,y,m,a)
        assert opt <= Tnew
        total_change += m*(Tnew-T)/3
        correction += x[i]*x[j]*G[i,j]*L
        gain += m*(Tnew-opt)/3
        optimized_change += m*(opt-T)/3
    assert total_change == a**3-T+correction == optimized_change+gain
    assert gain > 0
    print("Deletion, transfer and optimized contraction identities passed.")


if __name__ == "__main__":
    peeling_witness()
    inverse_and_shared_switch()
    symbolic_checks()
    cubic_checks()
    print("Turn 60 exact certificates passed.")
