"""Turn 61. Exact certificates only. Run with the offline Python and -B.

PROVED labels refer to finite identities and inequalities checked here.
The accompanying treatise gives the general arguments and specifies open claims.
"""
from fractions import Fraction as Q
from math import comb, factorial
import sympy as S

Z = S.Symbol("Z")
half = S.Rational(1, 2)


def matrix(n, rate):
    return S.Matrix([[rate(i, j) for j in range(n)] for i in range(n)])


def step(row):
    return matrix(len(row), lambda i, j: row[(j-i) % len(row)])


def admissible(C, x, a):
    n = C.rows
    assert min(C) >= 0 and max(C+C.T) <= 1 and min(x) > 0 and sum(x) == 1
    assert C*x == S.ones(n, 1)*a


def det_poly(M):
    # Coefficients of det(I-Z M) in increasing order.
    return S.Poly.from_list(M.charpoly().all_coeffs()[::-1], Z).as_expr()


def ret(M, q, t):
    return sum(t**(q-j)*S.trace(M**j)/(j*factorial(q-j)) for j in range(3, q+1))


def floor(q, s, h):
    return s*h**(q-1)/factorial(q)


def schur():
    # Positive, nonnormal, unequal weights, diagonal and reciprocal returns.
    x = S.Matrix([2, 3, 4, 5])/14
    C = S.Matrix([[3, 5, 2, 4], [3, 2, 5, 4], [4, 1, 3, 5], [1, 4, 3, 2]])/10
    a = min(C*x)
    C = S.diag(*[a/b for b in C*x])*C
    admissible(C, x, a)
    M = C*S.diag(*x)
    q = 7
    h = q*a-1
    assert h > 0
    D = det_poly(M)
    polys = []
    sum_returns = [0]*(q+1)
    for v in range(4):
        I = [i for i in range(4) if i != v]
        N = M.extract(I, I)
        u = M.extract([v], I)
        w = M.extract(I, [v])
        d = M[v, v]
        s = 1-x[v]
        A = min(N*S.ones(3, 1))
        assert A == a-max(w)
        dv = det_poly(N)
        polys.append(dv)
        k = Z*d + Z**2*(u*(S.eye(3)-Z*N).inv()*w)[0]
        assert S.cancel(dv*(1-k)-D) == 0
        assert S.cancel(((S.eye(4)-Z*M).inv())[v, v]-dv/D) == 0
        # First returns and powers of their series, truncated at q.
        f = [0, d] + [(u*N**(j-2)*w)[0] for j in range(2, q+1)]
        power = [1]+[0]*q
        log = [0]*(q+1)
        for r in range(1, q+1):
            power = [sum(f[k]*power[j-k] for k in range(1, j+1))
                     for j in range(q+1)]
            for j in range(1, q+1):
                log[j] += power[j]/S.Integer(r)
        assert log[2] == (u*w)[0]+d*d/2
        for j in range(1, q+1):
            assert j*log[j] == S.trace(M**j)-S.trace(N**j)
            sum_returns[j] += log[j]
        t = max(0, q*A-s)
        J = sum(h**(q-j)*log[j]/factorial(q-j) for j in range(3, q+1))
        child = s**q*(ret(N/s, q, t/s)-floor(q, 1, t/s))
        assert ret(M, q, h)-floor(q, 1, h) == (
            child+J+ret(N, q, h)-ret(N, q, t)+floor(q, s, t)-floor(q, 1, h))
        # Factorization through one eliminated vertex, now with its exits free.
        Qw = (S.eye(3)-Z*N).inv()*w
        b = S.Rational(1, 3)
        r = 1-b*d-b*b*(u*Qw.subs(Z, b))[0]
        assert r > 0 and r == D.subs(Z, b)/dv.subs(Z, b)
        assert S.cancel(det_poly(N+w*u/(a-d)).subs(Z, 1/a)) == 0
    assert S.expand(sum(polys)-4*D+Z*D.diff(Z)) == 0
    for j in range(3, q+1):
        assert 0 <= sum_returns[j] <= S.trace(M**j)
    print("PROVED  Schur, Jacobi, repeated visits and scaled child identity")


def scalar_barrier():
    e = S.Symbol("e")
    C = step([half, 1, 1, 1-e, 0, 0, 0, e])
    N = C[1:, 1:]
    assert S.expand(S.trace(C**3)) == 25-24*e+48*e**2
    assert S.expand(S.trace(N**3)) == S.Rational(127, 8)-12*e+30*e**2
    K = C.subs(e, S.Rational(1, 100))
    assert min(K) >= 0 and max(K) == 1 and max(K+K.T) == S.Rational(101, 100)
    assert K*S.ones(8, 1) == S.ones(8, 1)*7/2
    assert 2*S.trace(K**3) < 8*(3*7*half-8)**2
    for v in range(8):
        B = K.minor_submatrix(v, v)
        assert min(B*S.ones(7, 1)) == 5*half
        assert S.trace(B**3) > (5*half)**3
    print("KILLED  scalar deletion inference without shared pair capacities")


def repair():
    C = step([half]+[1]*4+[0]*6)
    N = C[1:, 1:]
    assert S.trace(C**3) == S.Rational(275, 8)
    assert S.trace(N**3) == S.Rational(101, 4)
    assert 2*S.trace(C**3) == 11*(5*half)**2
    assert min(N*S.ones(10, 1)) == 7*half
    T, H = range(6, 10), range(6)
    P = N**2
    U = N.copy()
    for i in T:
        U[i, i-6] = 1
    E = U-N
    assert E*E == S.zeros(10)
    assert max(U+U.T) <= 1 and min(U) >= 0
    assert U*S.ones(10, 1) == S.ones(10, 1)*9/2
    old = sum(N[i, j]*P[j, i] for i in T for j in H)
    new = sum(U[i, j]*P[j, i] for i in T for j in H)
    # Row prices all 3, no mass retained on the heads.
    dual = sum(3*sum(U[i, j] for j in H)
               -sum((1-N[j, i])*max(0, 3-P[j, i]) for j in H) for i in T)
    assert dual == new == old+12
    assert S.trace(U**3) == S.trace(N**3)+3*(new-old)
    assert 2*S.trace(U**3) == 10*(7*half)**2
    assert 2*S.trace(N**3) > 10*(half)**2
    retained = N.copy()
    for i in T:
        retained[i, 0] += 1
    head_price = [sum((1-N[j, i])*max(0, 3-P[j, i]) for i in T) for j in H]
    assert head_price[0] == max(head_price) == 6
    assert sum(retained[i, j]*P[j, i] for i in T for j in H) == dual-6 == old+6
    rates = retained*S.diag(half, *([1]*9))
    assert max(rates+rates.T) <= 1 and retained*S.ones(10, 1) == S.ones(10, 1)*9/2
    assert 2*S.trace(retained**3) == 2*(S.trace(N**3)+18) > 11*(5*half)**2
    # An independent small LP with a genuinely split head budget and two
    # positive head prices. Each of two disjoint cheap slots needs new mass.
    D = S.Matrix([[0, 2], [2, 0]])
    c = S.ones(2)
    y = [S.Integer(1), S.Integer(1)]
    b = [half, half]
    Y = S.diag(3*half, 3*half)
    lam = [1, 1]
    fees = [sum(c[i, j]*max(0, lam[i]-D[i, j]) for i in range(2)) for j in range(2)]
    assert all(0 <= Y[i, j] <= c[i, j]*(y[j]+b[j]) for i in range(2) for j in range(2))
    assert sum(D[i, j]*Y[i, j] for i in range(2) for j in range(2)) == (
        sum(lam[i]*sum(Y.row(i)) for i in range(2))-sum(fees)-max(fees)) == 0
    print("PROVED  rectangular repair, sharp primal and dual, split budget")


def block_schur():
    # The reverse rectangle vanishes. Two passages first interact in degree six.
    N = S.Matrix([[1, 1, 0, 0, 1, 2], [0, 1, 0, 0, 2, 0],
                  [1, 2, 1, 0, 0, 0], [1, 0, 1, 1, 0, 0],
                  [0, 0, 1, 2, 1, 0], [0, 0, 2, 0, 1, 1]])/12
    E = S.zeros(6)
    W = S.Matrix([[1, -1], [-1, 2]])/12
    E[:2, 4:] = W
    assert min(N+E) >= 0 and N[4:, :2] == S.zeros(2)
    assert max(6*(N+E+(N+E).T)) <= 1
    L = Z*((S.eye(6)-Z*N).inv())[4:, :2]
    assert S.cancel(det_poly(N+E)-det_poly(N)*(S.eye(2)-L*W).det()) == 0
    t = S.Symbol("t")
    def nonlinear(q):
        linear = sum(t**(q-k)*S.trace(N**(k-1)*E)/factorial(q-k)
                     for k in range(3, q+1))
        return S.expand(ret(N+E, q, t)-ret(N, q, t)-linear)
    assert nonlinear(5) == 0
    assert nonlinear(6) == S.trace(((N**2)[4:, :2]*W)**2)/2 != 0
    print("PROVED  block Schur formula and first nonlinear interaction")


def circle_trace(j, a):
    # Reflected slice, all windings.
    return sum((-1)**(j-k)*comb(j, k)*(k*a-m)**(j-1)
               for k in range(1, j+1) for m in range(1, int(k*a)+1))/factorial(j-1)


def determinant_obstruction():
    d, n = S.symbols("d n")
    p, t = 4*d-n, 3*d-n
    cubic = (t+1)*(t+2)/2+S.Rational(1, 8)
    quartic = ((p+1)*(p+2)*(p+3)/6-4*(t+1)*(t+2)*(t+3)/6
               +(t+1)*(t+2)+S.Rational(1, 16))
    assert S.expand(2*cubic-(t+3*half)**2) == 0
    assert S.expand(quartic-((p+2)**3-4*(t+3*half)**3)/6+(8*d+1)/48) == 0
    a = Q(5, 14)
    C = step([half, 1, 1, 0, 0, 0, 0])
    admissible(C, S.ones(7, 1)/7, S.Rational(5, 14))
    M = C/7
    assert S.trace(M**3) == circle_trace(3, a)
    assert circle_trace(4, a)-Q(S.trace(M**4)) == Q(17, 16464)
    B = C*2/5
    assert sum(abs(b-S.Rational(1, 7)) for b in (B**2).row(0)) == S.Rational(136, 175)
    assert Q(136, 175) < Q(9, 10)**2
    assert Q(1, 1)/(Q(78, 25)*a) < Q(9, 10)
    # A finite Abel-summation certificate for an entire open real interval.
    power = [1]+[0]*6
    cumulative = Q(0)
    prefix = []
    N = 68
    for j in range(1, N+1):
        power = [power[i]+2*power[i-1]+2*power[i-2] for i in range(7)]
        if j >= 4:
            cumulative += circle_trace(j, a)/a**j-Q(7*power[0], 5**j)
            prefix.append(cumulative)
    tail = (2/a-2)*Q(9, 10)**(N-1)*10
    assert min(prefix) > Q(7, 200) > tail
    print("KILLED  interval determinant dominance for every positive R below the pole")
    print("PROVED  minimum derivative prefix", min(prefix), "and tail < 7/200")

    # A compactly encoded ordinary loopless witness. No large matrix is built.
    L = 10**6
    b = L//2-1
    a = Q(2*L+b, 7*L)
    T3 = Q(comb(3*b-L+2, 2), 49*L**2)
    T4 = (4+Q(comb(4*b-L+3, 3)-4*comb(3*b-L+3, 3), L**3))/343
    R = Q(1, 32)
    gap = (circle_trace(3, a)-T3)*R**3/3+(circle_trace(4, a)-T4)*R**4/4
    assert gap-R**5*a**4/(5*(1-R*a)) > Q(1, 10**10)
    print("KILLED  ordinary zero-diagonal zeta comparison at R = 1/32")


def tree_control():
    # Full rank, nonconstant, equalized and strictly inside the rate constraints.
    C = S.eye(3)/8+S.ones(3)*S.Rational(5, 24)
    a = S.Rational(1, 4)
    admissible(C, S.ones(3, 1)/3, a)
    M = C/3
    T = S.trace(M**3)
    assert M.det() != 0 and a**3 < T < (3*a-1)**2/2
    # The coefficient at z^3 can be read with R=z+a*z^2+3*a^2*z^3/2.
    R = Z+a*Z**2+3*a*a*Z**3/2
    psi = S.expand((1-R+R**2/2-R**3/6)*(1+T*R**3/3))
    assert psi.coeff(Z, 3) == T/3-(3*a-1)**2/6 < 0
    print("KILLED  unclipped Delta Psi implication below the cubic threshold")


def flat_segment():
    # A long entrance chain into v. Clones of label 1 have identical rows.
    a = S.Rational(51, 200)
    x = S.Matrix([S.Rational(13, 100)]*7+[S.Rational(9, 400)]*4)
    C = S.zeros(11)
    for i in range(7):
        C[i, (i+1) % 7] = C[i, (i+2) % 7] = 1
    C[0, 7] = 1
    for i in range(7, 11):
        C[i, 1] = C[i, 2] = 1
        if i < 10:
            C[i, i+1] = 1
    C = S.diag(*[a/s for s in C*x])*C
    labels = list(range(11))+[1]
    y = S.Matrix(list(x)+[x[1]/2])
    y[1] /= 2
    A = C.extract(labels, labels)
    admissible(A, y, a)
    M = A*S.diag(*y)
    assert S.trace(M**3) == 0 and S.trace(M**4) > 0
    assert M[10, 1] > 0 and (M**2)[1, 10] == (M**3)[1, 10] == 0
    assert min((S.eye(12)+M)**11) > 0
    E = S.zeros(12)
    E[10, 1], E[10, 11] = 1, -1
    for sign in (-1, 1):
        admissible(A+sign*E/100, y, a)
    H = E*S.diag(*y)
    assert H*M == H**2 == S.zeros(12) and S.trace(H) == 0
    print("KILLED  positive partial derivatives need not remove a flat segment")


def bern(poly, end=S.Integer(1)):
    """Power coefficients to Bernstein coefficients on [0,end]."""
    p = S.Poly(poly, Z)
    n = p.degree()
    return [sum(p.nth(i)*end**i*comb(k, i)/comb(n, i) for i in range(k+1))
            for k in range(n+1)]


def landscape(f):
    d = 5+half+f
    a = d/16
    P = step([half]+[1]*5+[f]+[0]*9)

    def block(i, j):
        if i == j:
            return half
        if (j//4-i//4) % 4 == 1:
            return 1
        if i//4 == j//4:
            return {1: 1, 2: f}.get((j-i) % 4, 0)
        return 0

    B = matrix(16, block)
    for A in (P, B):
        admissible(A, S.ones(16, 1)/16, a)
        assert min((S.eye(16)+A)**15) > 0
    assert S.trace(P**3) == 2+48*f+48*f**2
    assert S.trace(B**3) == 2+48*f+24*f**2
    DP, DB = (2*S.trace(A**3)/16**3-(3*a-1)**2 for A in (P, B))
    assert DP > DB == 3*f*(1-2*f)/256 > 0
    assert DB == {S.Rational(9, 50): S.Rational(27, 20000),
                  S.Rational(21, 50): S.Rational(63, 80000)}[f]

    def stationarity(A, pivot):
        # Adjugate recurrence for the normalized variable Z = a R.
        L = A/d
        coef = L.charpoly().all_coeffs()
        Q0 = A**2
        H = Q0
        g = [S.Integer(0)]*16
        for k in range(16):
            for i in range(16):
                g[i] += H[i, 0]*Z**k
            H = H*L+coef[k+1]*Q0
        assert H == S.zeros(16)
        tests = [g[pivot]-g[0]]
        for j in range(1, 16):
            if A[0, j] == 1:
                # Translation by the inverse group element for reverse cost.
                rev = (-j) % 16 if A == P else 4*((-(j//4)) % 4)+(-j) % 4
                tests.extend([g[pivot]-g[j], g[rev]-g[j]])
            elif A[0, j]+A[j, 0] == 0:
                tests.append(g[j]-g[pivot])
            elif A[0, j] != 0:
                assert A[0, j] == f and j == pivot and A[0, j]+A[j, 0] < 1
        for v in tests:
            w = S.cancel(v/(1-Z))
            assert min(bern(w, S.Rational(2, 5))) > 0
        return S.cancel(det_poly(L)/(1-Z))

    p, b = stationarity(P, 6), stationarity(B, 2)
    c = S.trace(B**2-P**2)/d**2
    numerator = S.cancel((-p.diff(Z)*b+b.diff(Z)*p+Z*c*p*b)/Z**2)
    signs = ''.join('+' if t > 0 else '-' if t < 0 else '0' for t in bern(numerator))
    if f == S.Rational(21, 50):
        assert signs == '+'*30
    else:
        assert signs == '+'+'-'*29
        # log(b/p) <= b/p - 1. The second-order majorant below is sharper.
        z0 = S.Rational(1, 4)
        r = (b/p).subs(Z, z0)
        assert 0 < r < 1 and r-1-(r-1)**2/2+c*z0*z0/2 < 0
    print("PROVED  score", a, "sixfold cubic defects P,B =", DP, DB,
          "derivative signs", signs)

    # A feasible lower competitor when the weights can also vary.
    lam = 1-2*f
    u, v = -lam/100, lam/10
    t = [1+u+v, 1-u+v, 1+u-v, 1-u-v]+[1]*12
    K = B.copy()
    for i in range(4):
        j = (i+2) % 4
        K[i, j] = (d-4-t[i]/2-t[(i+1) % 4])/t[j]
    admissible(K, S.Matrix(t)/16, a)
    assert S.trace((K*S.diag(*t))**3)-S.trace(B**3) == -3*v**4/lam < 0


def joint_curvature():
    w, e, u, v, r = S.symbols("w e u v r")
    t = [w/4+u+v, w/4-u+r, w/4+u-v, w/4-u-r]
    def entry(i, j):
        return [t[i]/2, t[j], e-t[i]/2-t[(i+1) % 4], 0][(j-i) % 4]
    M = matrix(4, entry)
    c3 = (24*e**2*w-6*e*w*w-w**3)/16
    assert S.expand(S.trace(M**3)-c3-3*(w-2*e)*u**2-6*r*u*v) == 0
    fourth = S.expand(S.trace(M.subs(u, 0)**4))
    coeff = (-16*e**2+16*e*w-3*w**2)/4
    assert all(fourth.coeff(i, 2).subs({v: 0, r: 0}) == coeff.expand() for i in (v, r))
    assert fourth.coeff(r, 1).coeff(v, 1) == 0
    assert S.expand(S.diff(c3, w, w)+S.diff(c3, e, e)) == S.Rational(21, 8)*w-3*e/4
    assert S.expand(-S.diff(c3, e, w)) == -3*e+3*w/4
    print("PROVED  joint weighted curvature and strict downhill competitor")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    schur()
    scalar_barrier()
    repair()
    block_schur()
    determinant_obstruction()
    tree_control()
    flat_segment()
    landscape(S.Rational(9, 50))
    landscape(S.Rational(21, 50))
    joint_curvature()
    print("PASS  exact Turn 61 certificates. OPEN  unrestricted Fredholm inequality.")
