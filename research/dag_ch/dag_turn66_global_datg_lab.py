"""Turn 66. Exact Farkas witness and symbolic checks of the scalar reductions."""
from fractions import Fraction as F
from itertools import combinations, product
from math import factorial
import sympy as s


def subsets(items):
    for size in range(1, len(items) + 1):
        yield from combinations(items, size)


def separation():
    r = (64, 160, 128, 96, 224, 224, 1)
    n = sum(r)
    labels = range(len(r))
    edges = {(0, 2), (0, 3), (1, 2), (1, 3), (4, 5), (0, 6), (2, 6)}

    def gap(i, j):
        return int((min(i, j), max(i, j)) in edges)

    def w(i, j):
        return 1 - gap(i, j)

    I = [[i for i in labels if i != l and w(l, i)] for l in labels]
    d = [sum(r[i]*gap(l, i) for i in labels) for l in labels]
    assert d == [225, 224, 225, 224, 224, 224, 192]
    mean = F(sum(r[i]*d[i] for i in labels), n)
    e = [t - mean for t in d]
    var = sum(r[i]*e[i]**2 for i in labels)
    a = (1 - mean/n)/2
    assert (n, mean, var, a) == (897, F(201088, 897), F(1065152, 897), F(603521, 1609218))
    assert 3*a > 1
    target = 4*n**3*(3*a - 1)**2
    # Prices and coefficients use unnormalized mass units throughout.
    def field(i, j):
        if i in (4, 5):
            return -e[j]/448 if j not in (4, 5) else F(0)
        return e[i]/448 if j in (4, 5) else F(0)

    for i in labels:
        assert sum(r[j]*w(i, j)*field(i, j) for j in labels) == e[i]
        for j in labels:
            assert field(i, j) == -field(j, i) and abs(field(i, j)) <= 1
            assert w(i, j) or not field(i, j)
    Z = ew = abs0 = 0
    for l, i, j in product(labels, repeat=3):
        mass = r[l]*r[i]*r[j]
        z = w(l, i)*w(l, j)*w(i, j)
        ew += mass*z
        Z += mass*gap(l, i)*gap(l, j)*gap(i, j)
        abs0 += mass*w(l, i)*w(l, j)*gap(i, j)
        u, v, t = field(l, i), field(i, j), field(j, l)
        assert z*(1 + u*v + v*t + t*u) >= 0
        if w(l, i)*w(l, j)*gap(i, j):
            assert len({l, i, j}) == 3
    assert Z == 49152
    zero_primal = ew - 3*var - target - 3*abs0
    assert zero_primal == 6*var - 4*Z
    assert zero_primal/n**3 == -F(56655488, 215798547627)

    for stronger in (False, True):
        def f(i, j):
            if stronger:
                return field(i, j)
            return F(int((i, j) == (0, 1)) - int((i, j) == (1, 0)), 8)

        def V(l, i, j):
            if i not in I[l] or j not in I[l]:
                return F(0)
            if i == j:
                return F(1)
            i, j = sorted((i, j))
            if l in (4, 5):
                if j == 6:
                    return F((-1, 1, -1, 1)[i])
                value = F(1 if (i < 2) == (j < 2) else -1)
                if stronger and (i, j) == (0, 2):
                    value += F(1, 8192)
                return value
            value = F(-gap(i, j))
            if stronger and (i, j) == (4, 5):
                value += e[l]**2/(2*224**2)
            return value

        J = F(0)
        for l in labels:
            for i in I[l]:
                assert f(l, i) == -f(i, l) and abs(f(l, i)) <= 1
            J += r[l]*e[l]*sum(r[i]*f(l, i) for i in I[l])
            for Q in subsets(I[l]):
                form = sum(r[i]*r[j]*V(l, i, j) for i, j in product(Q, repeat=2))
                linear = sum(r[i]*f(l, i) for i in Q)
                # Minimum over ALL real shifts, so every subset penalty is zero.
                assert form >= linear**2, (l, Q, form, linear)
        assert J == (var if stronger else 1280) and J >= var
        geo = F(0)
        for l, i, j in product(labels, repeat=3):
            v = V(l, i, j)
            assert -1 <= v <= 1 and v == V(l, j, i)
            geo += r[l]*r[i]*r[j]*w(l, i)*w(l, j)*gap(i, j)*v
            if len({l, i, j}) == 3 and w(l, i)*w(i, j)*w(j, l):
                assert abs(v) + abs(V(i, j, l)) + abs(V(j, l, i)) <= 1
        dual = ew - 3*var - target + 3*geo
        if stronger:
            assert dual == zero_primal + 6*448 + 3*(var - 448*e[4]**2)
            assert dual/n**3 == -F(49155070528, 193571297221419)
            assert sum(r[i]*abs(e[i]) for i in I[4])/448 == F(254, 483)
        else:
            assert dual == zero_primal
            for l in (4, 5):
                assert sum(V(l, i, j) for i, j in product((0, 2, 6), repeat=2)) == -3
        assert dual < 0
    print("KILLED full subset LP. Exact maximum", zero_primal/n**3)
    print("KILLED strengthened subset test with prescribed means and arbitrary shifts.")
    Q = (0, 2, 6)
    assert all(gap(i, j) for i, j in combinations(Q, 2))
    assert all(set(Q) <= set(I[l]) for l in (4, 5))
    credit = F(3, 4)*(r[4]+r[5])*2*min(r[i]*r[j] for i, j in combinations(Q, 2))*F(3, 2)
    assert credit == 64512 > Z
    print("PROVED local PSD repair by the unweighted sum of three spokes.")


def symbolic_deletion():
    # Verify the entire two-way formula for arbitrary rectangular changes.
    # Summation over two variable indices in each block includes diagonal terms.
    y = s.symbols('y0:4', positive=True)
    Y = s.diag(*y)
    B = s.Matrix(4, 4, lambda i, j: s.Rational(1, 2) if i == j else s.Symbol(f'b{i}{j}'))
    N = B*Y
    p = s.Matrix(2, 2, s.symbols('p0:4'))
    r = s.Matrix(2, 2, s.symbols('r0:4'))
    L = s.zeros(4)
    for i, j in product(range(2), repeat=2):
        L[i, j+2] = p[i, j]/y[i]
        L[j+2, i] = -r[i, j]/y[j+2]
    price = B*Y*B
    linear = sum(p[i, j]*price[j+2, i]-r[i, j]*price[i, j+2]
                 for i, j in product(range(2), repeat=2))
    savings = sum(p[i, j]*r[k, j]*B[k, i]/y[j+2]
                  + r[i, j]*p[i, k]*B[k+2, j+2]/y[i]
                  for i, j, k in product(range(2), repeat=3))
    assert s.expand(s.trace(N*N*L) - linear) == 0
    assert s.expand(s.trace(N*L*L) + savings) == 0
    assert s.trace(L**3).expand() == 0
    U = N + L
    assert s.expand(s.trace(U**3) - s.trace(N**3) - 3*(linear-savings)) == 0
    # Block parity and the universal fallback score.
    H = s.Matrix(4, 4, lambda i, j: N[i, j] if i//2 == j//2 else 0)
    assert s.expand(s.trace((H+L)**3)-s.trace(H**3)-3*s.trace(H*L*L)) == 0
    m, g, c = s.symbols('m g c', positive=True)
    t = m/(m+g)
    assert s.cancel((1-t)*m*(s.Rational(1, 2)-c)+t*g/2-m*g*(1-c)/(m+g)) == 0
    # Check the exact KKT-eliminated cost in (3). T_N = T - 3m t_v
    # + 3m^2 Pvv/2 - m^3/8, sum pi*d = m(t_v + a h - T - h/2).
    h, D, T, tv, P, clip = s.symbols('h D T tv P clip')
    a = (1+h)/3
    ext = T - 3*m*tv + 3*m*m*P/2 - m**3/8
    bill = m*m*(s.Rational(1, 4)+h-3*P) - (1-3*m)*D - (1-m)*clip
    kappa6 = (1-m)*((h-m/2)**2-clip)-2*ext
    assert s.expand((kappa6-bill-6*m*(tv+a*h-T-h/2)).subs(D, 2*T-h*h)) == 0
    # (17) compares the best deletion price with the minimum insertion price.
    I, J = s.symbols('I J')
    Dstar = 2*ext + 6*I - h*h
    child = 2*ext + 6*J - (1-m)*((h-m/2)**2-clip)
    assert s.expand(6*(J-I)-((1-m)*((h-m/2)**2-clip)-h*h-Dstar)-child) == 0
    # For (12a) a cubic restricted to a line has affine second derivative.
    # Its endpoint gradient difference equals the mean of the curvatures.
    z = s.Symbol('z')
    line = sum(coef*z**i for i, coef in enumerate(s.symbols('u0:4')))
    grad = s.diff(line, z)
    curv = s.diff(grad, z)
    assert s.expand(grad.subs(z, 1)-grad.subs(z, 0)
                    - (curv.subs(z, 0)+curv.subs(z, 1))/2) == 0
    print("PROVED signed deletion cost, quadratic saving, block parity and fallback.")


def symbolic_resolvent():
    R, a, h, tau, gamma, p, q, d, f, K = s.symbols('R a h tau gamma p q d f K')
    # First-return determinant with an arbitrary nonsymmetric exterior.
    N = s.Matrix(2, 2, s.symbols('n0:4'))
    eye = s.eye(2)
    one = s.ones(2, 1)
    col = a*one-N*one
    row = s.Matrix([[p, a-gamma-p]])
    M = s.Matrix([[gamma]]).row_join(row).col_join(col.row_join(N))
    E = eye-R*N
    det, adj = E.det(), E.adjugate()
    schur = (1-R*gamma)*det - R**2*(row*adj*col)[0]
    assert s.expand((s.eye(3)-R*M).det()-schur) == 0
    assert s.expand(schur-(1-a*R)*(det+R*(row*adj*one)[0])) == 0
    assert s.expand(s.trace(M*M)-s.trace(N*N)-gamma**2-2*(row*col)[0]) == 0
    # Treat logs of 1-K and tau independently, log u = log tau + log(1-K).
    log1, logt, low = s.symbols('log1 logt low')
    u = tau*(1-K)
    actual = -log1-gamma*R-gamma**2*R**2/2-R**2*d
    bound = 1-tau+logt+(tau-1)*gamma*R-gamma**2*R**2/2+R**2*low
    slack = u-1-logt-log1+R**2*(tau*f-d-low)
    assert s.expand((actual-bound-slack).subs(K, gamma*R+R**2*f)) == 0
    print("PROVED Schur determinant, survival identity and resolvent tangent slack.")


def cutoff_algebra():
    # Coefficients are ordinary polynomial coefficients through order seven.
    gamma, H = s.symbols('gamma H')
    t = s.symbols('t0:6')
    def mul(x, y):
        return [s.expand(sum(x[j]*y[i-j] for j in range(i+1))) for i in range(8)]
    def powers(K):
        out = [[s.Integer(1)]+[0]*7]
        for _ in range(7):
            out.append(mul(out[-1], K))
        return out
    expH = [H**i/factorial(i) for i in range(8)]
    def log_terms(P):
        a = [sum(P[j][i]*s.Rational(1, j) for j in range(1, 8)) for i in range(8)]
        a[1] = a[2] = 0
        return mul(a, expH)
    full = powers([0, gamma, *t])
    cost = log_terms(full)
    assert s.expand(cost[3]-gamma**3/3-gamma*t[0]-t[1]) == 0
    second = mul(expH, [sum((j+1)*full[j][i] for j in range(8)) for i in range(8)])
    for q in range(3, 8):
        k = q//2 - 1
        assert 2*(k+2) > q
        lo = powers([0, gamma, *t[:k]]+[0]*(6-k))
        price = mul(expH, [sum(line[i] for line in lo) for i in range(8)])
        val = log_terms(lo)[q] + sum(t[j]*price[q-2-j] for j in range(k, q-1))
        if k == 0:
            val -= t[0]*expH[q-2]
        assert s.expand(cost[q]-val) == 0
        size = q-3
        Hess = s.Matrix(size, size, lambda i, j: s.diff(cost[q], t[i], t[j]))
        for i, j in product(range(size), repeat=2):
            u = q-4-i-j
            assert s.expand(Hess[i, j]-(second[u] if u >= 0 else 0)) == 0
        assert s.expand(Hess.det()) == (-1)**(size*(size-1)//2)
        assert k == (size+1)//2
    print("PROVED exact cutoff linearization and sharp Hessian counts 0, 1, 1, 2, 2.")


if __name__ == '__main__':
    separation()
    symbolic_deletion()
    symbolic_resolvent()
    cutoff_algebra()
    print("PASS. Scalar coffee-drop and full PSD triangle sign remain OPEN.")

