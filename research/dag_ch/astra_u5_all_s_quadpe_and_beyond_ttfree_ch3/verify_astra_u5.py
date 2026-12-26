#!/usr/bin/env python3
"""Exact algebra and regression tests for the accompanying all-order proofs."""
from fractions import Fraction as Q
from itertools import product
from importlib.util import find_spec
import os
import sys

sys.dont_write_bytecode = True
if __name__ == "__main__" and find_spec("sympy") is None:
    # The system python3 in this workspace lacks SymPy. Preserve the requested
    # command line when dispatching to the supplied scientific environment.
    venv_python = "/home/brielms/.venvs/dag_ch/bin/python"
    if not os.path.isfile(venv_python) or sys.executable == venv_python:
        raise RuntimeError("This verifier requires SymPy")
    os.execv(venv_python, [venv_python, "-u", "-B", "-W", "error", *sys.argv])

import sympy as sp


def check_zero(expr):
    assert sp.cancel(expr) == 0, expr


def algebra():
    s, x, y, d, a, b, c, e, t, r, h = sp.symbols("s x y d a b c e t r h")
    k = (s**2+1)/(2*s)
    alpha = (k-1)/2
    u, v = a+b/s, c+e/s
    i, j = a-b, c-e
    arc = s*u*v-s*i*v+j*u
    pair = -s*u*v+(s-1)*(i*v+j*u)/2
    check_zero(arc-(a*c+b*e-a*e+(1+2*k)*b*c))
    check_zero(pair+a*c+b*e+k*(a*e+b*c))
    check_zero(arc-((a+b)*(c+e)-i*(c+e)+j*(a+b))-4*alpha*b*c)
    check_zero(pair+(a+b)*(c+e)+2*alpha*(a*e+b*c))
    check_zero(arc-i*j-(u-i)*(s*v+j))
    # F1 middle-vertex estimate. P(z) stands for (z-t)_+^2.
    check_zero(2*a*d/t + (d*(t-d)+b)/t + (a*(t-a)+c)/t
               - (a+d-((d-a)**2-b-c)/t))
    check_zero((d-a)**2*(2/h-t/h**2)
               - ((d-a)**2-(1-t/h)**2*(d-a)**2)/t)
    check_zero((d-t)**2-(1-t/d)**2*(d-a)**2
               - (d-t)**2*a*(2*d-a)/d**2)
    check_zero(a**2-4*t*(a-t)-(a-2*t)**2)
    # Correct sign for the path potential in the first check follows from
    # d phi(t,d) = (d(t-d)+(d-t)_+^2)/t.
    # Huber certificate, two complementary cases for a single incidence.
    check_zero((a**2-(a-s*t)**2)/(2*t*a)+
               ((s*t)**2)/(2*a*t)-s)
    # Prefix identity after substituting the two counting equalities.
    eps, hv, hy, kv, ky, rr, bb, mm, ell = sp.symbols(
        "eps hv hy kv ky rr bb mm ell")
    n = 3*d+eps
    L = n-1-(d+hv)-(d+kv)
    S = d+hy-rr
    U = d+ky-1-(d+hv-1-rr-bb)-L+S+ell
    sigma = n-1-(d+hv)-S-U+mm-d
    check_zero(sigma-(2*eps-(2+hv+2*hy+ky+kv+bb-rr-mm+ell)))
    # Collision integral and stationary distortion estimates.
    z = h**2*r/(h**2*r+(1-h)**2)
    check_zero(z**2/h**2+r*(1-z)**2/(1-h)**2-r/(h**2*r+(1-h)**2))
    check_zero((a-1)/(2*a)-(a-1)*(1-a/2)-(a-1)**3/(2*a))
    assert Q(2, 3)*Q(20, 19)/(1-Q(1, 3)*Q(20, 19)) == Q(40, 37)
    assert Q(40, 37)*Q(20, 19) == Q(800, 703)
    assert 1-Q(800, 703)/20 == Q(663, 703)
    assert Q(40, 37)/(Q(40, 41)*Q(663, 703)) == Q(779, 663) < Q(6, 5)
    # The two-block family.
    M = 3*r+3
    deg = M+r
    check_zero(4*(M-1)*(M+1)/(2*M)+4*r*(r+1)/(2*r+1)
               - (2*deg+1-2/M-1/(2*r+1)))
    check_zero(2*M+r*(2*M)/(M+1)-(2*deg-2*r/(M+1)))
    check_zero(2*r+1+(M-1)*(2*r+1)/(r+1)-deg*(2*r+1)/(r+1))
    # Three-layer excess algebra and the sink alternative in (5).
    check_zero((d-a)*(1-1/(d+a))-(d-1+a*(2/(d+a)-1)))
    check_zero((s*d-t)**2-4*s*t*(s-1)*(d-t)-(s*(d-t)-(s-1)*t)**2)
    check_zero((s+1)*x-2*s*x/((s-1)*d)*(s+1)*d/2+(s+1)*x/(s-1))
    print("PASS  symbolic tilt, telescope, incidence, prefix, collision and DV identities")


def make(n, edges):
    A = [set() for _ in range(n)]
    for i, j in edges:
        A[i].add(j)
    return A


def reverse(A):
    return make(len(A), ((j, i) for i, row in enumerate(A) for j in row))


def two(A):
    return [set().union(*(A[j] for j in row))-row-{i}
            for i, row in enumerate(A)]


def mv(A, w):
    return [sum((w[j] for j in row), Q(0)) for row in A]


def dot(u, v):
    return sum((a*b for a, b in zip(u, v)), Q(0))


def data(A, w, s):
    N = two(A)
    d, l = mv(A, w), mv(reverse(A), w)
    p, q = mv(N, w), mv(reverse(N), w)
    D = [s*i-j-(s-1)*(k+m)/2 for i, j, k, m in zip(d, l, p, q)]
    return s*(dot(w, d)-dot(w, p)), D


def f(A, w, s, y=None):
    base, D = data(A, w, s)
    if y is None:
        y = [max(-s*x, min(x, h)) for x, h in zip(w, D)]
    return base-dot(y, D)+dot(y, y)/2


def overlap(A, w, c):
    d, l = mv(A, w), mv(reverse(A), w)
    y = [x*(u-v)/(max(x, u+c*v, v+c*u) or Q(1)) for x, u, v in zip(w, d, l)]
    b = dot([x-z for x, z in zip(w, y)], mv(A, [x+z for x, z in zip(w, y)]))
    N = two(A)
    b += dot(y, mv(N, y))-dot(w, mv(N, w))
    return f(A, w, Q(1), y), b, y


def counterexample():
    K = sp.symbols("K", positive=True)
    e = 3/(5*K)
    # After grouping equal sinks the diagonal uses their individual weight.
    w = [1, sp.Rational(2, 5), e, sp.Rational(3, 5)]
    R = [sp.Rational(2, 5), (e-1)/(e+1), sp.Rational(1, 5), -1]
    B = (sum(w[i]*w[i+1]*(1-R[i])*(1+R[i+1]) for i in range(3))
         -sum(w[i]*w[i+2]*(1-R[i]*R[i+2]) for i in range(2)))
    check_zero(B-e*(1-23*e)/(25*(1+e)))
    for k in (14, 20, 30, 50):
        e = Q(3, 5*k)
        A = make(k+3, [(0, 1), (1, 2)]+[(2, j) for j in range(3, k+3)])
        w = [Q(1), Q(2, 5)]+[e]*(k+1)
        F, b, y = overlap(A, w, 1)
        assert b == e*(1-23*e)/(25*(1+e)) > 0
        if k == 14:
            assert b == Q(3, 127750)
        if k == 30:
            assert (F, b) == (Q(-74639249, 325125000), Q(9, 21250))
            for c in (1, Q(4095, 4097)):
                s = Q(4096)
                F, b, y = overlap(A, w, c)
                original = [((s+1)*x+(s-1)*z)/(2*s) for x, z in zip(w, y)]
                assert F+(s-1)**2/(4*s)*b == f(A, original, s, y) > 0
                assert f(A, original, s) <= 0
                print(f"PASS  k=30, s=4096, c={c}, F_s(witness)={f(A, original, s, y)} > 0")
    print("PASS  W17-Q1(iii) refuted symbolically for k >= 14")


def path(n, cyclic=False):
    return make(n, ((i, (i+1) % n) for i in range(n if cyclic else n-1)))


def path_rows():
    k = sp.symbols("k")
    for cyclic in (False, True):
        for n in range(3 if cyclic else 2, 12):
            A = path(n, cyclic)
            I, N = reverse(A), two(A)
            J = reverse(N)
            a = [1]*n
            b = [1]*n
            if not cyclic:
                a[0], b[0], a[-1], b[-1] = k+1, 0, 0, k+1
            for i in range(n):
                ra = (a[i]-b[i]+sum(a[j]-b[j] for j in A[i])
                      +sum(a[j]+(1+2*k)*b[j] for j in I[i])
                      -sum(a[j]+k*b[j] for row in (N[i], J[i]) for j in row))
                rb = (b[i]-a[i]+sum(b[j]-a[j] for j in I[i])
                      +sum(b[j]+(1+2*k)*a[j] for j in A[i])
                      -sum(k*a[j]+b[j] for row in (N[i], J[i]) for j in row))
                check_zero(ra-(1-k**2 if not cyclic and i == n-3 else 0))
                check_zero(rb-(1-k**2 if not cyclic and i == 2 else 0))
    print("PASS  symbolic endpoint and bulk rows including overlaps, path and cycle")


def peel(A, w, s, target):
    # Recursion works on disjoint directed paths and cycles.
    total = sum(w)
    assert -s*total <= target <= total
    if target == total or target == -s*total:
        return w[:] if target == total else [-s*x for x in w]
    I = reverse(A)
    k = (s*s+1)/(2*s)
    a = [Q(0)]*len(w)
    b = a[:]
    for i, x in enumerate(w):
        if not x:
            continue
        incoming = any(w[j] for j in I[i])
        outgoing = any(w[j] for j in A[i])
        if incoming and outgoing:
            a[i] = b[i] = Q(1)
        elif outgoing:
            a[i] = 1+k
        elif incoming:
            b[i] = 1+k
        else:
            a[i] = b[i] = Q(1)
    q = [u+v/s for u, v in zip(a, b)]
    t = min((total-max(target, -target/s))/sum(q),
            min(x/z for x, z in zip(w, q) if z))
    assert t > 0
    rem = [x-t*z for x, z in zip(w, q)]
    y = peel(A, rem, s, target)
    return [z+t*(u-v) for z, u, v in zip(y, a, b)]


def path_tests():
    count = 0
    for n in (2, 3, 4, 5, 6, 9, 17, 31):
        for cyc in (False, True):
            if cyc and n < 3:
                continue
            A = path(n, cyc)
            for s, q in product((Q(1), Q(5, 3), Q(11)), (Q(0), Q(3, 5), Q(-2, 7))):
                w = [Q((j*j+3*j+5) % 13, j % 4+1) for j in range(n)]
                T = q*sum(w)
                y = peel(A, w, s, T)
                assert sum(y) == T and all(-s*x <= z <= x for x, z in zip(w, y))
                assert f(A, w, s, y) <= T*T/2
                count += 1
    print(f"PASS  {count} prescribed-sum rational path/cycle regressions")


def layers():
    A = make(8, [(0, 7), (0, 2), (0, 3), (1, 3), (1, 4), (2, 5),
                 (2, 6), (3, 5), (3, 6), (4, 6), (4, 7)])
    for j in range(37):
        w = [Q((j*j+11*j*i+i**3+1) % 31, (i+j) % 5+1) for i in range(8)]
        for c in (Q(0), Q(1, 3), Q(1)):
            F, b, _ = overlap(A, w, c)
            assert b <= 0 and F+b/2 <= 0
            if not c:
                assert F <= 0
        for s in (Q(1), Q(12, 7), Q(50)):
            cost, D = data(A, w, s)
            assert f(A, w, s) <= 0
            # Unshifted witness also works on these three layers.
            d, l = mv(A, w), mv(reverse(A), w)
            z = [min(x, max(-s*x, s*i-k)) for x, i, k in zip(w, d, l)]
            assert cost-dot(D, z)+dot(z, z)/2 <= 0
    print("PASS  three layers with diamonds and direct arcs")


def branching():
    # Three pure-to-pure routes, including independent twins and a shortcut.
    A = make(10, [(0, 1), (1, 2), (2, 3), (3, 9), (0, 4), (4, 9),
                  (0, 5), (5, 9), (0, 9), (6, 7), (7, 8), (8, 9)])
    for s in (Q(1), Q(4, 3), Q(5), Q(73)):
        for j in range(13):
            w = [Q(1+(i*7+j*i*i) % 23, i+1) for i in range(10)]
            w[1], w[2] = Q(1, 10), Q(10)
            assert f(A, w, s) <= 0 and f(reverse(A), w, s) <= 0
    print("PASS  shared pure endpoints, twins, negative source contributions and shortcut")


def huber_checks():
    # Rational endpoint evaluation of the averaged clipping correction.
    def gain(x, D, s):
        y = max(-s*x, min(x, D))
        return y*D-y*y/2

    for A in [path(7, True), path(9), escape_graph(2)[0]]:
        N = two(A)
        for s, j in product((Q(1), Q(8, 5), Q(4), Q(19)), range(4)):
            w = [Q(1) if not j else Q(1+(i*j*7+11*i*i) % 17, i % 7+1)
                 for i in range(len(A))]
            d, l = mv(A, w), mv(reverse(A), w)
            n = [x+y for x, y in zip(mv(N, w), mv(reverse(N), w))]
            z, avg = [], []
            for x, a, b, v in zip(w, d, l, n):
                D = s*a-b
                drop = (s-1)*v/2
                z.append(max(-s, min(Q(1), D/x)))
                avg.append((gain(x, D, s)-gain(x, D-drop, s))/(drop*x)
                           if drop else z[-1])
            fixed = f(A, w, s, [x*r for x, r in zip(w, z)])
            optimum = f(A, w, s)
            assert all(-s <= a <= b <= 1 for a, b in zip(avg, z))
            for ratios, cost in ((z, fixed), (avg, optimum)):
                paid = [Q(0)]*len(A)
                rhs = Q(0)
                for i, row in enumerate(A):
                    for u in row:
                        a, b = l[u], d[u]
                        for k in A[u]:
                            t = min(d[i], l[k])
                            mass = w[i]*w[u]*w[k]/t
                            paid[i] += mass
                            paid[k] += mass
                            B = (max(0, s*b-t)**2+max(0, a-s*t)**2
                                 -max(0, s*b-a-t)**2-max(0, a-s*b-s*t)**2)
                            rhs += mass*(B/(a*b)-(s-1)*(ratios[i]+ratios[k]))
                rhs += sum((s-(s-1)*r)*(x*v-p)
                           for r, x, v, p in zip(ratios, w, n, paid))
                assert 2*cost <= -rhs
                if len(A) == 7 and not j:
                    assert rhs == (-7*z[0]**2 if ratios is z else 0)
    print("PASS  both forms of the local test and exact cycle correction")


def masks(A):
    return [sum(1 << j for j in row) for row in A]


def certify_graph(A, prime=True, period=1):
    n = len(A)
    full = (1 << n)-1
    I = reverse(A)
    for i in range(n):
        assert i not in A[i] and not (I[i] & A[i])
        assert all(not (A[j] & I[i]) for j in A[i])
    for G in (A, I):
        reach, todo = {0}, [0]
        while todo:
            v = todo.pop()
            todo.extend(G[v]-reach)
            reach.update(G[v])
        assert len(reach) == n
    if prime:
        # When a simultaneous translation is verified, each pair can be
        # translated until its first vertex is first in its block.
        assert n % period == 0
        if period > 1:
            shift = [i-i % period+(i+1) % period for i in range(n)]
            assert all({shift[j] for j in row} == A[shift[i]] for i, row in enumerate(A))
        out, inc = masks(A), masks(I)
        for i in range(0, n, period):
            diff = [(out[i] ^ out[j]) | (inc[i] ^ inc[j]) for j in range(n)]
            for j in range(i+1, n):
                seen = (1 << i) | (1 << j)
                todo = 1 << j
                while todo and seen != full:
                    v = todo & -todo
                    extra = diff[v.bit_length()-1] & ~seen
                    seen |= extra
                    todo = (todo ^ v) | extra
                assert seen == full, (i, j)
    return I


def ranges(sizes):
    return [list(range(sum(sizes[:i]), sum(sizes[:i+1]))) for i in range(len(sizes))]


def escape_graph(r):
    M = 3*r+3
    B = ranges([M, M, M+1, M-1])
    A = [set() for _ in range(4*M)]
    for a, block in enumerate(B):
        radius = r + (a == 2)
        for i, x in enumerate(block):
            A[x].update(B[(a+1) % 4])
            A[x].update(block[(i+j) % len(block)] for j in range(1, radius+1))
    for i in range(-2*r-1, -r):
        A[B[0][i]].add(B[0][i+r+1])
    A[B[3][0]].add(B[3][r+1])
    A[B[3][0]].remove(B[0][-r-1])
    A[B[1][0]].remove(B[2][0])
    return A, B


def prefixes(A, I):
    d = min(map(len, A))
    n = len(A)
    V = set(range(n))
    for v in V:
        L = V-{v}-I[v]-A[v]
        for y in I[v]:
            S, U = I[y]-I[v], A[y] & A[v]
            assert S <= L
            m = min((len(U & A[z]) for z in U), default=0)
            b = len(I[v]-{y}-A[y]-I[y])
            leak = len(L)-len(S)-len(A[y] & L)
            sigma = n-1-len(I[v])-len(S)-len(U)+m-d
            assert min(leak, sigma) >= 0
            assert 2*(n-3*d) == (2+(len(I[v])-d)+2*(len(I[y])-d)
                                  +len(A[y])-d+len(A[v])-d+b
                                  -len(I[y] & I[v])-m+leak+sigma)


def escape_checks():
    for r in (1, 2, 3, 5, 9, 13):
        A, B = escape_graph(r)
        I = certify_graph(A)
        prefixes(A, I)
        M = 3*r+3
        d = M+r
        assert len(A) == 3*d+3 and min(map(len, A)) == len(A[0]) == d < max(map(len, A))
        inner = {B[0][-j] for j in range(1, r+2)}
        small = {B[0][-r-1-t] for t in range(1, r+1)}
        assert I[0] == inner | set(B[3])
        assert two(I)[0] == small | set(B[2])
        assert all(A[x] & I[0] == set(B[3]) for x in B[2])
        for t in range(1, r+1):
            assert A[B[0][-r-1-t]] & I[0] == {B[0][-j] for j in range(t, r+2)}
        blocks = [(M-1, M+1), (r+1, r)]
        # Uniform inner marginals, then the optimizing two-block mixture.
        law = {(t, j): Q(r if j == t else 1, r*(r+1))
               for t in range(1, r+1) for j in (t, r+1)}
        assert all(sum(z for (a, _), z in law.items() if a == t) == Q(1, r)
                   for t in range(1, r+1))
        assert all(sum(z for (_, a), z in law.items() if a == j) == Q(1, r+1)
                   for j in range(1, r+2))
        inf = max(sum(min(i/z, j/(1-z)) for i, j in blocks)
                  for z in [Q(i, i+j) for i, j in blocks])
        col = sum(Q(4*i*j, i+j) for i, j in blocks)
        masses = [Q(4*i*j, i+j)/col for i, j in blocks]
        assert sum(masses) == 1
        assert sum(p*p*(Q(1, i)+Q(1, j))/4
                   for p, (i, j) in zip(masses, blocks)) == 1/col
        assert inf < 2*d < col
    print("PASS  prime order 3d+3, prefix equality at every arc, Renyi infinity < 2d < Renyi 2")


def omega(A):
    I = reverse(A)
    return [{i} | A[i] | I[i] | set().union(*(A[j] | I[j] for j in A[i]))
            | set().union(*(A[j] for j in I[i])) for i in range(len(A))]


def prime_lift(H, t, several):
    r, m = 4*t+1, 12*t+4
    d, D = min(map(len, H)), max(map(len, H))
    B = ranges([m]*len(H))
    A = [set() for _ in range(m*len(H))]
    gens = set(range(1, m, 4)) | set(range(4, 4*t+1, 4))
    E = []
    for a, row in enumerate(H):
        if several:
            h = (d*m-4*(1+a % 2)*D**2)//len(row)
            assert h >= 4
            S = set(range(h)) | set(range(h, m, h))
        else:
            S = set(range(1, m-a % 2))
        E.append(len(row)*len(S))
        for i, u in enumerate(B[a]):
            A[u].update(B[a][(i+j) % m] for j in gens)
            A[u].update(B[b][(i+j) % m] for b in row for j in S)
            assert len(A[u]) == r+E[-1]
    I = certify_graph(A, period=m)
    O, OH = omega(A), omega(H)
    for a, block in enumerate(B):
        expanded = set().union(*(set(B[b]) for b in OH[a]))
        assert all(O[i] == expanded for i in block)
    pi = [Q(2, 11), Q(1, 11)]+[Q(2, 11)]*4 if several else [Q(1, len(H))]*len(H)
    p = [x*(1+Q(r, e)) for x, e in zip(pi, E)]
    total = sum(p)
    stat = [x/(m*total) for x in p for _ in range(m)]
    assert mv(I, [x/len(row) for x, row in zip(stat, A)]) == stat
    assert min(E) < max(E)
    if not several:
        assert min(E)+r >= m*d
    assert all(isinstance(x, Q) for x in stat)
    print(f"PASS  prime lift n={len(A)}, quotient exit counts={E}, exact stationary law and Omega")


def variable_join():
    m, r = 20, 6
    A = make(5*m, [])
    for a in range(5):
        for i in range(m):
            A[m*a+i].update(m*a+(i+j) % m for j in range(1, r+1))
            A[m*a+i].update(m*((a+1) % 5)+j for j in range(m) if (i, j) != (0, 1))
    I = certify_graph(A)
    # Symmetry gives a stationary calculation of order m. Use flows pi_i/d_i.
    M = sp.zeros(m, m)
    for i in range(m):
        for j in A[i]:
            M[j % m, i] += 1
        M[i, i] -= len(A[i])
    vec, = M.nullspace()
    p = [Q(int(x.p), int(x.q))*len(A[i]) for i, x in enumerate(vec)]*5
    norm = sum(p)
    p = [x/norm for x in p]
    assert min(p) > 0 and mv(I, [x/len(row) for x, row in zip(p, A)]) == p
    O = omega(A)
    assert {len(row) for row in O} == {80} and {len(row) for row in A} == {25, 26}
    # Jensen applied to -log(pi_i / (Omega pi)_i) gives a rational certificate.
    assert sum(x*x/y for x, y in zip(p, mv(O, p))) < Q(1, 76)
    print("PASS  prime variable-degree n=100, 80-entry twin rows, strict rational DV bound")


def dv_checks():
    variable_join()
    G = make(7, ((i, (i+j) % 7) for i in range(7) for j in (1, 2)))
    prime_lift(G, 2, False)
    H = path(6, True)
    H[0].add(2)
    prime_lift(H, 7, True)
    # Proper control for the deleted-join and symmetry claims.
    B = ranges([3]*4)
    A = make(12, ((i, j) for a in range(4) for i in B[a] for j in B[(a+1) % 4]))
    A[0].remove(3)
    certify_graph(A, prime=False)
    assert 3 not in omega(A)[0] and 0 not in omega(A)[3]
    O = omega(path(5, True))
    assert 2 in O[0] and 0 not in O[2]
    print("PASS  missing adjacent pair and asymmetric-kernel controls")


def main():
    if not __debug__:
        raise RuntimeError("Run without -O so certificates are checked")
    algebra()
    counterexample()
    path_rows()
    path_tests()
    layers()
    branching()
    huber_checks()
    escape_checks()
    dv_checks()
    print("All exact certificates passed.")


if __name__ == "__main__":
    main()
