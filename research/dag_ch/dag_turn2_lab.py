"""Turn 2 exact checks. Run with python -B dag_turn2_lab.py in this directory."""
from fractions import Fraction as Q
from math import gcd, lcm
from pathlib import Path
import json

import numpy as np
from dag_controls import controls, interval, masks, lex
from dag_lab import equalizers, free, sweep, solve
from dag_search import prime, saturated


def cross(A, X, Y):
    return A[np.ix_(X, Y)]


def check_cut(A, i, acyclic=False):
    n = len(A)
    d = (n-1)//3
    c = A.sum(0)-d
    assert n == 3*d+1 and np.all(A.sum(1) == d) and c[i] == 0
    U, W = np.flatnonzero(A[i]), np.flatnonzero(A[:, i])
    Z = np.flatnonzero((A[i]+A[:, i]+(np.arange(n) == i)) == 0)
    assert len(U) == len(W) == len(Z) == d and not cross(A, U, W).any()
    X, Y, T = cross(A, U, Z), cross(A, Z, W), cross(A, W, U)
    assert not ((X @ Y)*T.T).any()
    assert not ((Y @ T)*X.T).any()
    assert not ((T @ X)*Y.T).any()
    g, h, k = [d*(d-1)//2 - cross(A, S, S).sum() for S in (U, W, Z)]
    t, b = cross(A, Z, U).sum(), cross(A, W, Z).sum()
    assert c[U].sum() == d + T.sum() + t - X.sum() == h-g+t-b
    assert c[W].sum() == Y.sum() - d - T.sum() - b == k-h-t
    assert c[Z].sum() == g-k+b
    if acyclic:
        assert t <= g and c[U].sum() <= 2*t-g-k <= g-k
    return c[U].sum(), (g, h, k)


def barrier(k):
    d, n = 12*k, 36*k+1
    z = d+2*k+1
    J = list(range(k+1, 2*k+1))
    T = list(range(2*d+1, 2*d+k+1))
    A = interval(n, d)
    A[z, T], A[z, J] = 0, 1
    p, r = equalizers(A, 3)
    assert set(p) == {Q(1, n)} and min(r) > 0
    roots = [x % n for x in range(2*k+1-d, 1)]
    assert 4*len(roots) > n
    assert max(abs(A.sum(0)-d)) == 1
    assert all(check_cut(A, i) == (k, (0, 0, 0)) for i in roots)
    triangles = int((A @ A * A.T).sum())//3
    assert triangles == k*(23*k+1)//2
    A[z, T] = 1
    assert int((A @ A * A.T).sum()) == 3*triangles
    print('projection', n, 'roots', len(roots), 'excess', k,
          'triangles', triangles, 'min left', min(r))


def imbalance(C, w, q):
    return ((C.T-C) @ w) / Q(q)


def verify(C, w, y, marked, q):
    assert min(w) > 0 and min(y) > 0 and sum(w) == sum(y) == 1
    assert all(v == 1 for v in C @ w) and all(v == 1 for v in C.T @ y)
    assert all(0 < t < 1 for t in C.diagonal())
    assert all(0 <= t < q for t in C.flat)
    assert all(gcd(q, t.denominator) == 1 for t in w)
    for i in range(len(w)):
        for j in np.flatnonzero(C[i]):
            if i != j:
                assert gcd(q, (C[i, j]/q).denominator) == 1
    c = imbalance(C, w, q)
    assert sum(w*c) == 0 and max(c) > 0
    D = (C @ (w*c)) / Q(q)
    for i in marked:
        assert c[i] == 0 and w[i] == y[i] and D[i] > 0
    return c, D


def expand(C, w, y, marked, q, e):
    """Exact light/heavy recursion. C includes the diagonal."""
    H, L = (1+2*e)/(q+1), (1-(q-1)*e)/(q+1)
    lam, tau = 1-e*e, e*e/2
    flow = lam*H*L
    a, b = (1-q*lam*H)/L, (1-q*lam*L)/H
    c, D = verify(C, w, y, marked, q)
    light = {0, 2}
    m = [L if i in light else H for i in range(q+1)]
    blocks, size = [], 0
    for i in range(q+1):
        width = 1 if i in light else len(w)
        blocks.append(slice(size, size+width))
        size += width
    M = np.full((size, size), Q(0), dtype=object)
    x, r = np.empty(size, dtype=object), np.empty(size, dtype=object)
    new = []
    for i, I in enumerate(blocks):
        j = (i+1) % (q+1)
        J = blocks[j]
        if i in light:
            x[I], r[I], M[I, I] = L, L, a
            new.append(I.start)
            M[I, J] = q*(lam+tau*c)
        else:
            t = tau if i-1 in light else Q(0)
            x[I], r[I], M[I, I] = H*w, H*y+(L*t/b)*(y-w), b*C
            M[I, J] = q*flow/(H*m[j])
            new.extend(I.start+h for h in marked)
    cc, DD = verify(M, x, r, new, q)
    for i, I in enumerate(blocks):
        if i in light:
            assert DD[I.start] == H*(b*H+L*tau)*tau*sum(w*c*c)
        else:
            s = b*H + (L*tau if i-1 in light else Q(0))
            assert np.all(cc[I] == s*c)
            for h in marked:
                assert DD[I.start+h] == b*H*s*D[h]
    assert 1-sum(x[new]) == (q-1)*H*(1-sum(w[marked]))
    return M, x, r, new


def demo(q, depth):
    # C3 and C8 are deliberate negative controls. Each short cycle survives.
    if q == 3:
        A, w, lam = interval(3), [Q(32,100), Q(33,100), Q(35,100)], Q(3,4)
    else:
        A, lam = interval(8, 2), Q(8,9)
        w = [Q(125,1001)]*7+[Q(126,1001)]
    w = np.array(w, dtype=object)
    C = q*lam*A.astype(object)
    np.fill_diagonal(C, (1-C @ w)/w)
    den = lcm(*(x.denominator for x in C.flat))
    y = np.array(solve([[int(den*t) for t in row] for row in C.T],
                       [den]*len(w)), dtype=object)
    marked = []
    for j in range(depth):
        e = Q(q, (10 if q == 3 else 5)**(5*3**j))
        C, w, y, marked = expand(C, w, y, marked, q, e)
        supp = (C > 0).astype(np.int64)
        np.fill_diagonal(supp, 0)
        assert not free(supp, q)
        print('template q', q, 'level', j+1, 'types', len(w),
              'marked millionths rounded down', 10**6*sum(w[marked])//1)
    assert sum(w[marked]) > Q(937 if q == 3 else 639, 1000)


def discrete_demo():
    # The original support is a directed triangle.
    sizes, q = [36, 40, 48], 3
    n = sum(sizes)
    d = (n-1)//q
    A = np.zeros((n, n), dtype=np.int64)
    off = np.cumsum([0]+sizes)
    parts = [np.arange(off[i], off[i+1]) for i in range(3)]
    for i, I in enumerate(parts):
        J = parts[(i+1) % 3]
        k = d-3*len(J)//4
        A[np.ix_(I, I)] = interval(len(I), k)
        A[np.ix_(I, J)] = ((I[:, None]-J[None, :]) % 4 != 0)
    p, r = equalizers(A, q)
    assert set(p) == {Q(1,n)} and min(r) > 0 and prime(A)
    assert not free(A, 3)
    print('integer lift', n, 'prime, positive left, short cycle retained')


def payment(A, q, p):
    """Deficit and termination on the first high label, holding loops summed."""
    h, P = q-2, sum(p)
    z = [q*P-1-p[j]-q*sum(p[i] for i in np.flatnonzero(A[:, j]))
         for j in range(len(A))]
    L = [i for i, t in enumerate(z) if t <= h]
    H = [j for j, t in enumerate(z) if t > h]
    debt = sum(p[i]*(1-z[i]/h) for i in L)
    pay = sum(p[j]*(z[j]-h)/(z[j]-h*p[j]) *
              q*sum(p[i] for i in L if A[i, j]) for j in H)
    return debt, pay


def experiments():
    from collections import Counter
    from dag_search import search
    seen = set()
    stats = Counter()
    worst = {}
    def check(A, q, group):
        p, r = equalizers(A, q)
        assert free(A, q) == (group != 'negative')
        if group in ('archive', 'new'):
            assert p != r and prime(A) and saturated(A, q)
        debt, pay = payment(A, q, p)
        stats[group, q, ('kill' if debt > pay else 'live' if debt else 'zero')] += 1
        if debt and group != 'negative':
            part = rectangle(A, q, p)
            assert 0 <= part <= pay
            stats[group, q, 'single_rectangle_pass' if part >= debt else
                  'single_rectangle_kill'] += 1
        if debt:
            ratio = pay/debt
            if group not in worst or worst[group][0] > ratio:
                worst[group] = (ratio, len(A))
        if group == 'negative':
            print('negative q', q, len(A), 'margin', pay-debt)
        elif pay < debt:
            print('KILL', q, [sum(1 << int(j) for j in np.flatnonzero(a)) for a in A],
                  'debt', debt, 'pay', pay)
    for i, (name, q, A) in enumerate(controls()):
        check(A, q, 'negative' if i < 5 else 'named')
    for q, rows in json.loads(Path('dag_search.json').read_text())['keys']:
        A = masks(rows)
        seen.add((q, len(A), np.packbits(A).tobytes()))
        check(A, q, 'archive')
    def score(A, p, r):
        z = 3*p.sum()-1-p-3*A.T @ p
        L, H = z <= 1+1e-11, z > 1+1e-11
        debt = p[L] @ (1-z[L])
        if debt <= 1e-12:
            return -2.0-z.min()
        pay = 3*(p[L] @ A[np.ix_(L, H)]) @ (p[H]*(z[H]-1)/(z[H]-p[H]))
        return -pay/(pay+debt)
    def visit(A, p, r):
        key = (3, len(A), np.packbits(A).tobytes())
        if key not in seen:
            seen.add(key)
            check(A, 3, 'new')
    for n in (10, 11, 12, 14, 15, 16, 17, 19, 22, 25, 31):
        search(3, n, 75263+n, 2500, score, visit)
    print('exact counts', sorted(stats.items()))
    for key, (ratio, n) in worst.items():
        print(key, 'min pay/debt times 1000, rounded down', int(1000*ratio), 'n', n)


def rectangle(A, q, p):
    """Use only the largest single forced predecessor-gap set at each successor."""
    n, h = len(A), q-2
    V = set(range(n))
    def mass(S):
        return sum((p[j] for j in S), Q(0))
    O = [set(np.flatnonzero(a)) for a in A]
    I = [set(np.flatnonzero(a)) for a in A.T]
    F = [V - O[i] - I[i] - {i} for i in range(n)]
    x, g = [mass(S) for S in O], [mass(S) for S in F]
    value = Q(0)
    for i in V:
        if g[i] > h*x[i]:
            continue
        for j in O[i]:
            m = max((mass(O[z] & I[i]) for z in O[j] & F[i]), default=Q(0))
            G = mass(F[j]-I[i]) + m
            if G > h*x[j]:
                value += q*p[i]*p[j]*(1-h*x[j]/G)
    return value


def green(A, q, p):
    den = lcm(*(x.denominator for x in p))
    w = [int(den*x) for x in p]
    B = (np.eye(len(A), dtype=int)+q*A).tolist()
    Z = [q*sum(w)-den-sum(b*x for b,x in zip(row, w)) for row in zip(*B)]
    low = [i for i,z in enumerate(Z) if z <= (q-2)*den]
    res, _ = sweep(B, w, Z, q-2, low)
    return sum(p[i]*x/den for i, x in zip(low, res)), low, Z, den


def substitution_checks():
    trials = killed = positive = 0
    for name, q, A in controls()[5:]:
        if q != 3:
            continue
        for m in (4, 7, 10, 13):
            G = lex(interval(m, (m-1)//3), [A]+[interval(1,0)]*(m-1))
            assert free(G, 3)
            p, r = equalizers(G, 3)
            debt, pay = payment(G, 3, p)
            trials += 1
            positive += int(debt > 0)
            if pay < debt:
                killed += 1
                value, L, Z, den = green(G, 3, p)
                assert value > 0 and rectangle(G, 3, p) <= pay
                if name == 'Inverse10' and m == 7:
                    assert L == [0,1,2,3,4,12] and den not in Z
                    assert sum(p) == Q(1261099,1253488)
                    assert saturated(G, 3) and not prime(G)
                    print('Inverse10 in 7', 'debt', debt, 'first', pay, 'green', value)
                    prime_limit(G, p)
    print('single-block substitutions', trials, 'positive debt', positive, 'kills', killed)
    assert (trials, positive, killed) == (60, 40, 17)
    _, q, A = controls()[-1]
    p, _ = equalizers(A, q)
    assert rectangle(A, q, p) == 0
    print('q=5 rectangle kill', payment(A, q, p))


def prime_limit(A, p):
    # Exact finite compressed witness for primeness after further lifting.
    e = Q(3,10**7)
    P = sum(p)
    w = np.array(p, dtype=object)/P
    beta = 1/P-e
    a = (1-e*e)*A.astype(object)
    C = 3*a
    np.fill_diagonal(C, (beta-C @ w)/w)
    assert min(C.diagonal()) > 0 and max(C.diagonal()) < 1
    den = lcm(*(x.denominator for x in C.flat), beta.denominator)
    y = solve([[int(den*t) for t in row] for row in C.T],
              [int(den*beta)]*len(A))
    assert sum(y) == 1 and min(y) > 0
    m = lcm(*(t.denominator for t in w))
    s = lcm(*(t.denominator for t in a.flat))
    n = m*s*beta.denominator
    assert gcd(n, 3) == 1
    n *= 1 if n % 3 == 1 else 2
    assert (n*beta-1) % 3 == 0
    assert all((t*n) % s == 0 for t in w)
    assert all((alpha*t*n-1) % 3 == 0 and alpha*t*n >= 4
               for alpha,t in zip(C.diagonal(), w))
    z = 3/beta-1-(C.T @ w)/beta
    L = [i for i,t in enumerate(z) if t <= 1]
    H = [i for i,t in enumerate(z) if t > 1]
    debt = sum(w[i]*(1-z[i])/beta for i in L)
    pay = sum(3*a[i,j]*w[i]*w[j]*(z[j]-1)/(z[j]-1/(n*beta))/beta**2
              for i in L for j in H)
    assert pay < debt
    assert pay*100 < 94*debt
    print('compressed prime witness', 'order', n, 'pay/debt below 94%')


def rank_two_control():
    # This C3 control has a positive inverse. The perturbed edges meet.
    # Disjointness in Theorem E handles possible zero diagonal entries.
    import sympy as sp
    A = sp.Matrix(interval(3))
    K = sp.eye(3) + 3*A - sp.ones(3)
    H0 = K.inv()
    s = sp.Rational(1,4)
    F = K.copy()
    F[1,2] -= s
    H = F.inv()
    t = 1/H[1,0]
    F[0,1] -= t
    C = F + sp.ones(3)
    x = H[:,0]/sum(H[:,0])
    y = H[1,:].T/sum(H[1,:])
    assert C*x == C.T*y == sp.ones(3,1) and min(x)>0 and min(y)>0 and x!=y
    assert x == s*x[2]*H0[:,1] + t*x[1]*H0[:,0]
    assert y == s*y[1]*H0[2,:].T + t*y[0]*H0[1,:].T
    D = sp.ones(3,1)-C.T*x
    N = sp.eye(3)+sp.diag(*D)-C*sp.diag(*x)
    U = [j for j,v in enumerate(D) if v>0]
    u = sp.zeros(3,1)
    u[:2,0] = N.extract(U,U).inv()*D.extract(U,[0])
    energy = (x.T*N*(sp.ones(3,1)-u))[0]
    assert U == [0,1] and energy == -sp.Rational(511,8125)
    print('C3 rank two', s, t, 'energy', energy)


if __name__ == '__main__':
    rank_two_control()
    for k in (1, 2, 3, 5):
        barrier(k)
    for d in (1, 4, 10, 21):
        A = interval(3*d+1, d)
        for i in range(len(A)):
            assert check_cut(A, i, True)[0] == 0
    demo(3, 4)
    demo(4, 2)
    discrete_demo()
    substitution_checks()
    experiments()
