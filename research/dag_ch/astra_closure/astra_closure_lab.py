#!/usr/bin/env python3
"""Exact checks for the cubic reduction in astra_closure_report.md.

No external modules, optimizers or files are needed. With -o PATH the script
writes the accompanying report after all assertions have passed. The checks
are regression tests, not an exhaustive search or a proof of CH.
"""
from __future__ import annotations

import argparse
from fractions import Fraction as F
from itertools import product, permutations
from pathlib import Path
from random import Random

ZERO, ONE, HALF = F(0), F(1), F(1, 2)
RNG = Random(230106)


def pos(a):
    return max(ZERO, a)


def dot(a, b):
    return sum((v * w for v, w in zip(a, b, strict=True)), ZERO)


def mv(a, x):
    return [dot(row, x) for row in a]


def outer(a, b):
    return [[v * w for w in b] for v in a]


def inner(a, b):
    return sum(dot(v, w) for v, w in zip(a, b, strict=True))


def add(a, b):
    return [u + v for u, v in zip(a, b, strict=True)]


def border(a, b, d):
    return [row + [z] for row, z in zip(a, b, strict=True)] + [b + [d]]


def psd(a, strict=False):
    """Exact Schur elimination, including zero pivots."""
    assert a == [list(t) for t in zip(*a)]
    while a:
        p, *r = a[0]
        if p < 0 or (not p and (strict or any(r))):
            return False
        a = [[a[i + 1][j + 1] - (u * v / p if p else ZERO)
              for j, v in enumerate(r)] for i, u in enumerate(r)]
    return True


def probability(n):
    t = [RNG.randint(1, 7) for _ in range(n)]
    return [F(v, sum(t)) for v in t]


def sample(n, soft=False):
    a = [[ZERO] * n for _ in range(n)]
    for i in range(n):
        a[i][i] = HALF if soft else ZERO
        for j in range(i):
            if soft:
                p, q = sorted(RNG.sample(range(6), 2))
                a[i][j], a[j][i] = F(p, 5), F(5 - q, 5)
            else:
                a[i][j], a[j][i] = RNG.choice([(ONE, ZERO), (ZERO, ONE),
                                                (ZERO, ZERO)])
    return a


def cycle(n, steps, diag=ZERO):
    return [[diag if i == j else F(int((j - i) % n in steps))
             for j in range(n)] for i in range(n)]


def tri(a, x):
    # Trace with all ordered roots, including repeated indices.
    return sum((x[i] * x[j] * x[k] * u * v * a[k][i]
                for i, row in enumerate(a) for j, u in enumerate(row) if u
                for k, v in enumerate(a[j]) if v and a[k][i]), ZERO)


def phi(a, x):
    s = mv(a, x)
    mu = dot(x, s)
    return 2 * tri(a, x) + 3 * dot(x, [(v - mu)**2 for v in s]) - (3 * mu - 1)**2


def gap(a):
    return [[1 - u - a[j][i] for j, u in enumerate(row)]
            for i, row in enumerate(a)]


def phi_gap(a, x):
    g = gap(a)
    d = mv(g, x)
    s_out = sum(x[i] * x[j] * x[k] * a[i][j] * a[i][k] * g[j][k]
                for i, j, k in product(range(len(x)), repeat=3))
    return 3 * (s_out + dot(x, [v*v for v in d]) - dot(x, d)**2) - tri(g, x)


def loss(a, x, b):
    return 8 * tri(a, x) + F(4, 3) * dot(x, [(b - 3*t)**2 for t in mv(a, x)])


def harden(a, x):
    """Orient each pair, then split target columns at incoming rates."""
    c = [row[:] for row in a]
    n = len(x)
    for i in range(n):
        for j in range(i):
            w = c[i][j] + c[j][i]
            if not w:
                continue
            p, before = c[i][j] / w, phi(c, x)
            c[i][j], c[j][i] = w, ZERO
            left = phi(c, x)
            c[i][j], c[j][i] = ZERO, w
            right = phi(c, x)
            assert before == p * left + (1 - p) * right
            if left < right:
                c[i][j], c[j][i] = w, ZERO
    pieces = []
    for j in range(n):
        ends = sorted({ZERO, ONE} | {c[i][j] for i in range(n) if i != j})
        pieces += [(j, r, x[j] * (r-l)) for l, r in zip(ends, ends[1:])]
    y = [z for _, _, z in pieces]
    d = [[HALF if i == j else F(int(t <= c[i][j])) for j, t, _ in pieces]
         for i, _, _ in pieces]
    assert sum(y) == 1 and len(y) <= n*n
    assert mv(d, y) == [mv(c, x)[i] for i, _, _ in pieces]
    assert tri(c, x) == tri(d, y)
    # Replace the all-half tournaments on each target family by total orders.
    for i, (u, _, _) in enumerate(pieces):
        for j, (v, _, _) in enumerate(pieces):
            if i != j and u == v:
                d[i][j] = F(int(i < j))
    assert phi(d, y) == phi(c, x) <= phi(a, x)
    assert dot(x, mv(c, x)) == dot(y, mv(d, y))
    return d, y


def J(w, b):
    return w * (pos(b - w)**2 + pos(b - 3*w)**2 / 3)


def best(w, b):
    """Minimizing internal score, after clipping excessive external rows."""
    if b <= 0:
        return ZERO
    return min(b / 3, (3*w + b) / 12, w / 2)


def defect(a, x, b):
    return (8 * tri(a, x) + sum(J(w, b - 3*t) for w, t in zip(x, mv(a, x)))
            - J(sum(x), b))


def substitute(a, blocks):
    ids = [(i, j) for i, block in enumerate(blocks) for j in range(len(block))]
    return [[a[i][k] if i != k else blocks[i][j][l] for k, l in ids] for i, j in ids]


def check_envelope():
    for w in [F(2, 9), ONE, F(7, 3)]:
        for k in range(-5, 41):
            b = w*k/10
            r = best(w, b)
            def value(u):
                return 4*w * (pos(3*u - w)**2 + (pos(b) - 3*u)**2 / 3)
            assert value(r) == J(w, b)
            assert all(value(w*j/60) >= value(r) for j in range(31))
    for n in (1, 4, 7, 9, 13, 16):
        for k in range((n - 1)//2 + 1):
            a = cycle(n, range(1, k+1), HALF)
            x = [F(1, n)] * n
            excess = F(3*(2*k+1), 2*n) - 1
            assert 2 * tri(a, x) == (F(1, 4) + pos(F(3*k-n+1))*pos(F(3*k-n+2))) / n**2
            assert ZERO <= 2 * tri(a, x) - pos(excess)**2 <= F(1, 4*n*n)
    for n in (3, 4, 5):
        a, x = sample(n, True), probability(n)
        assert phi(a, x) == phi_gap(a, x)
        c, y = harden(a, x)
        mu = dot(y, mv(c, y))
        plain = [row[:] for row in c]
        for i in range(len(y)):
            plain[i][i] = ZERO
        for b in (ONE, F(7, 5), 3*ONE, 12*mu-3):
            assert loss(c, y, b) - (b - 1)**2 == 4*phi(c, y) + (b-12*mu+3)**2 / 3
            assert defect(plain, y, b) + J(ONE, b) <= loss(c, y, b)
    print("PASS  Scalar envelope, circular fillings, exact purification and score identity")


def check_filling():
    # Unequal weights exercise clipping an external score and both interior regimes.
    a = cycle(3, (1,))
    x = [F(1, 9), F(5, 9), F(1, 3)]
    for b in (F(6, 5), F(3, 2), F(11, 6), F(5, 2)):
        s = mv(a, x)
        external = [[p * min(ONE, b/(3*t)) for p in row] for t, row in zip(s, a)]
        target = defect(a, x, b) - 8*(tri(a, x) - tri(external, x))
        for n in (3, 9, 17):
            u = [best(w, b-3*t) for w, t in zip(x, s)]
            k = [int(n*r/w) for r, w in zip(u, x)]
            blocks = [cycle(n, range(1, j+1), HALF) for j in k]
            y = [w/n for w in x for _ in range(n)]
            filled = substitute(external, blocks)
            val = loss(filled, y, b) - (b-1)**2
            exact = 8 * tri(external, x) - (b-1)**2
            for w, t, block in zip(x, mv(external, x), blocks):
                exact += 8 * tri(block, [w/n]*n)
                exact += F(4, 3)*w*(b-3*t-3*sum(block[0])*w/n)**2
            assert val == exact and ZERO <= val-target <= F(19, n)
    print("PASS  Finite unequal circular fillings, external trimming and trace decomposition")


def check_modules():
    for n in (3, 4, 5, 6):
        x, a = probability(n), sample(n)
        blocks = [sample(1 + i % 4) for i in range(n)]
        ys = [[w * t for t in probability(len(block))] for w, block in zip(x, blocks)]
        z = sum(ys, [])
        c = substitute(a, blocks)
        for b in (F(-1), ONE, F(7, 6), F(11, 7), F(5, 2), 3*ONE, 5*ONE):
            assert defect(c, z, b) == defect(a, x, b) + sum(
                defect(block, y, b - 3*s) for block, y, s in zip(blocks, ys, mv(a, x)))
        assert defect(a, x, F(5)) - defect(a, x, F(3)) == 8 * (
            1 - dot(x, x) - 2*dot(x, mv(a, x)))
    print("PASS  Heterogeneous substitution at all threshold regimes and upper ray slope")


def affine_terms(a, x, h):
    """Terms (coefficient, affine factor, affine factor, affine factor).
    Each affine form stores its constant last. z=(x[:-1],h).
    """
    n = len(x)
    unit = [[F(int(i == j)) for j in range(n+1)] for i in range(n+1)]
    one, dh = unit[n], unit[n-1]
    w = unit[:n-1] + [[-ONE]*(n-1) + [ZERO, ONE]]
    yield -ONE, one, dh, dh
    for i, j, k in product(range(n), repeat=3):
        if a[i][j] and a[j][k] and a[k][i]:
            yield F(8), w[i], w[j], w[k]
    for i in range(n):
        for scale in (1, 3):
            t = [one[k] + dh[k] - scale*w[i][k] -
                 3 * dot(a[i], [r[k] for r in w]) for k in range(n+1)]
            if dot(t, x[:-1] + [h, ONE]) >= 0:
                yield F(1, scale), w[i], t, t


def polynomial(a, x, h):
    """Symmetric tensor of the cell polynomial, with one homogeneous slot."""
    n = len(x)
    k = n + 1
    raw = [[[ZERO] * k for _ in range(k)] for _ in range(k)]
    for scale, *forms in affine_terms(a, x, h):
        parts = [[(i, u) for i, u in enumerate(v) if u] for v in forms]
        for (i, u), (j, v), (l, t) in product(*parts):
            raw[i][j][l] += scale*u*v*t
    def sym(i, j, l):
        return sum(raw[r][s][t] for r, s, t in permutations((i, j, l))) / 6
    I = range(n)
    T = [[[sym(i, j, l) for l in I] for j in I] for i in I]
    B = [[sym(i, j, n) for j in I] for i in I]
    d = [sym(i, n, n) for i in I]
    return T, B, d, sym(n, n, n)


def system(poly, z, Y):
    T, B, d, c = poly
    M = [add(mv(t, z), row) for t, row in zip(T, B)]
    u = add(mv(B, z), d)
    ell = [inner(t, Y) + 2*s - r for t, s, r in zip(T, u, d)]
    P = border(M, u, -inner(B, Y) - dot(d, z))
    Q = border(Y, z, ONE)
    L = border(M, u, c + dot(d, z))
    val = c + inner(B, Y) + 2*dot(d, z)
    assert inner(P, Q) == dot(ell, z)
    assert inner(L, Q) == val + dot(ell, z)
    return ell, P, Q, L, val


def check_cells():
    for n in (3, 4, 5, 6):
        a, x = sample(n), probability(n)
        for h in [F(1, 10), F(7, 9), F(5, 3)] + [
                3*mv(a, x)[0] + scale*x[0]-1 for scale in (1, 3)]:
            if not 0 <= h <= 2:
                continue
            z = x[:-1] + [h]
            poly = polynomial(a, x, h)
            ell, P, Q, L, val = system(poly, z, outer(z, z))
            assert val + dot(ell, z) == defect(a, x, 1+h)
            p = [pos(1+h-3*s-w) for s, w in zip(mv(a, x), x)]
            q = [pos(1+h-3*s-3*w) for s, w in zip(mv(a, x), x)]
            assert 3*ell[-1] == 2*(dot(x, add(p, [v/3 for v in q])) - h)
            u = probability(n)
            Y = [add(r, s) for r, s in zip(outer(z, z), outer(u, u))]
            assert psd(system(poly, z, Y)[2])
    print("PASS  Polynomial expansion, derivative, trace and bordered identities")


def check_stationary():
    for n, steps, expected in [(6, (1, 2), ZERO), (9, (1, 3, 4), F(8, 27))]:
        x, h = [F(1, n)]*n, F(6, n)
        a = cycle(n, steps)
        poly = polynomial(a, x, h)
        z = x[:-1] + [h]
        ell, P, Q, L, val = system(poly, z, outer(z, z))
        assert not any(ell)
        assert psd([r[:-1] for r in P[:-1]], strict=True)
        assert psd(P) and psd(Q) and psd(L, strict=bool(expected))
        assert all(not any(mv(P, row)) for row in Q)
        assert val == defect(a, x, 1+h) == expected
        assert dot(z + [ONE], mv(L, z + [ONE])) == val
    print("PASS  Exact positive definite Hessians, complementary PSD pairs, values 0 and 8/27")


def ch_data(a, q):
    """The homogeneous cubic for CH(q). Coordinates are (x,h)."""
    n = len(a)
    coeff = F(1, 4*(q-1))
    u = [ONE]*n + [ZERO]
    # Rows r_i satisfy r_i z = h - (K x)_i, K = I+qA-J.
    rows = [[1 - int(i == j) - q*s for j, s in enumerate(row)] + [ONE]
            for i, row in enumerate(a)]
    def slice_at(v):
        R = [[ZERO]*(n+1) for _ in range(n+1)]
        for i, row in enumerate(rows):
            t = dot(row, v)
            for j, w in enumerate(row):
                if not w:
                    continue
                R[i][j] += t*w
                R[j][i] += t*w
                for k, b in enumerate(row):
                    if b:
                        R[j][k] += v[i]*w*b
        R[n][n] -= 3*coeff*v[n]
        return [[entry/3 for entry in r] for r in R]
    return coeff, u, rows, slice_at


def check_ch():
    # The coefficients are identities even on supports with short cycles.
    for q in range(3, 8):
        n = q + 2
        for a in (cycle(n, (1,)), sample(n)):
            coeff, u, rows, sl = ch_data(a, q)
            x = probability(n)
            h = F(q-1, 3)
            z = x + [h]
            p = mv(rows, z)
            f = dot(x, [t*t for t in p]) - coeff*h**3
            assert dot(z, mv(sl(z), z)) == f
            y = [w*pos(v) for w, v in zip(x, p)]
            g = [pos(t)**2 + 2*dot(y, col) for t, col in zip(p, zip(*rows))]
            g.append(2*sum(y) - 3*coeff*h*h)
            assert dot(g, z) == 3*(dot(y, p) - coeff*h**3)
            # The first n components include 2*(-K)^T y.
            for i in range(n):
                assert pos(p[i])**2-g[i] == 2*sum(
                    y[j]*(int(i == j)+q*a[j][i]-1) for j in range(n))
            ends = mv(rows, x + [F(q-1)])
            assert dot(x, [pos(t)**2 for t in ends]) - coeff*(q-1)**3 >= F(2*q-1, 4)
            v = probability(n+1)
            Z = [add(r, s) for r, s in zip(outer(z, z), outer(v, v))]
            w = mv(Z, u)
            eye = [[F(int(i == j)) for j in range(n+1)] for i in range(n+1)]
            tz = [inner(sl(e), Z) for e in eye]
            assert inner(sl(w), Z) == dot(w, tz)
            assert inner(sl(v), outer(z, z)) == dot(v, mv(sl(z), z))
    # An ineligible tournament with triangles exercises the strict negative
    # branch of the equivalence. It is deliberately outside the CH test class.
    n, q = 25, 3
    a = cycle(n, range(1, 13))
    coeff, u, rows, sl = ch_data(a, q)
    z = [F(1, n)]*n + [F(8, 15)]
    assert tri(a, z[:-1]) > 0
    assert mv(rows, z) == [F(4, 75)]*n
    Tz = sl(z)
    lam = dot(z, mv(Tz, z))
    assert lam == F(4, 75)**2 - coeff*F(8, 15)**3 < 0
    Z = outer(z, z)
    P = [[v - lam*u[i]*u[j] for j, v in enumerate(row)] for i, row in enumerate(Tz)]
    assert mv(Z, u) == z and mv(Tz, z) == [lam*v for v in u]
    assert psd(P) and psd(Z) and inner(P, Z) == 0 and not any(mv(P, z))
    assert psd([[P[i][j] for j in range(1, n+1)] for i in range(1, n+1)], strict=True)
    print("PASS  CH cubic, clipped gradient, endpoint and polarization identities")
    print("PASS  Strict negative control with directed triangles (excluded support)")


def main():
    if not __debug__:
        raise RuntimeError("Run without -O, since exact assertions are required")
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("-o", "--output", type=Path, help="write the report after verification")
    args = ap.parse_args()
    check_envelope()
    check_filling()
    check_modules()
    check_cells()
    check_stationary()
    check_ch()
    if args.output:
        args.output.write_text(REPORT.strip() + "\n", encoding="utf-8")
        print("WROTE", args.output)
    print("PASS  All exact checks completed. Universal sign and CH(3) remain OPEN.")


REPORT = r"""
# A global cubic test for Caccetta–Häggkvist

**OPEN.** I have no proof of unrestricted CH(3) or all-cutoff CH. I obtained an exact reduction to one affine semidefinite feasibility problem per prime saturated oriented graph at each cutoff. The missing step is a universal positivity statement in §3. The same matrix argument gives an exact test for Target C after the substitution reduction in §4. Neither reduction establishes its required sign.

**PROVED** labels mathematical arguments below. These arguments have not been formalized in Lean. All sums and matrices are finite.

## 1. PROVED — A cubic equivalent to CH at any fixed cutoff

Fix an integer \(q\ge3\). Call a loopless oriented graph with adjacency matrix \(A\) legal if it has no directed cycle of length at most \(q\). Rows are tails. Put
\[
 K=I+qA-J,\qquad \gamma=\frac1{4(q-1)}.
\]
Here \(J\) is the all-ones matrix. For a probability vector \(x\) and \(0\le h\le q-1\), put
\[
 p=(h\mathbf1-Kx)_+,\qquad
 f=\sum_i x_i p_i^2-\gamma h^3.                                      \tag{1}
\]
Then CH at cutoff \(q\) is equivalent to \(f\ge0\) on every legal graph. A failure can be taken on a **prime saturated** legal graph with \(x_i,p_i>0\) for every \(i\), at a stationary point of the single polynomial obtained by removing the positive parts.

**Weighted bridge.** A literal failure gives \(Kx>0\) at uniform weights. Conversely, restrict a strict witness to its positive support. Round large multiples of its weights to integers \(m_i\equiv1\bmod q\) with bounded errors. Strictness persists. Make the old arcs complete joins and within class \(i\) send to the next \((m_i-1)/q\) cyclic positions. Every outdegree multiplied by \(q\) is at least \(\sum_i m_i\), since the integral strict margin absorbs one. Internal steps cannot wrap in at most \(q\) moves. A mixed short cycle would project, after suppressing stationary steps, to a nonempty closed walk of length at most \(q\), hence contain a forbidden cycle in the quotient. This is the weighted reduction used in [Turn 60, §1](../dag_turn60_global_datg.md).

**Reverse witness.** A strict witness gives \(f<0\) for all sufficiently small positive \(h\). Conversely minimize any negative instance over the closed simplex and the stated interval. Remove zero weights. At zero the objective is nonnegative. At \(h=q-1\), orientation gives \(x^TKx\le q/2-1\), so \(\sum x_i p_i^2\ge q^2/4>\gamma(q-1)^3\). At the interior minimum set \(v_i=x_i p_i\), \(\ell=\sum v_i\). Differentiating in \(h\) gives \(2\ell=3\gamma h^2>0\). The weight gradient \(p^{\circ2}-2K^Tv\) is constant. Pairing with \(x\) gives the constant \(3\sum x_i p_i^2-2h\ell=3f\). Consequently
\[
              K^T(v/\ell)=\frac{p^{\circ2}-3f\mathbf1}{2\ell}>0.       \tag{2}
\]
Reversal preserves legality, proving the equivalence. The derivative at a clipping point is valid because \(t_+^2\) is continuously differentiable.

**Minimality.** Take the fewest vertices admitting a strict witness over all legal graphs. Add arcs until no further legal addition is possible. A module is a set whose vertices have identical incidences in both directions to each exterior vertex. A proper module \(S\) with at least two vertices has some \(i\in S\) with
\[
 x_i+q\,x(O_i\cap S)\le x(S),
\]
or its restriction gives a smaller strict witness. Merge \(S\) into that representative carrying mass \(x(S)\). Exterior scores are unchanged and the merged score is at least the old score at \(i\). The resulting induced graph is legal, a contradiction. Thus the graph is prime. Minimize (1) on this graph. A zero \(x_i\) or \(p_i\) would give a smaller strict witness by (2) on its support. This proves the claims, without a regularity assumption.

## 2. PROVED — Exact semidefinite formulation

Write \(z=(x,h)\), \(a=(\mathbf1,0)\) and \(a^Tz=1\). Let \(T\) be the symmetric trilinear form given by polarization of
\[
             T[z,z,z]=\sum_i x_i(h-(Kx)_i)^2-\gamma h^3.             \tag{3}
\]
Write \(T[z]_{ij}=\sum_k T_{ijk}z_k\) and \(T[Z]_i=\sum_{jk}T_{ijk}Z_{jk}\).

At a least failure one can require \(T[z]\) **positive definite on \(a^\perp\)**. The Hessian is \(6T[z]\) and is nonnegative there by minimality. A nonzero null direction tangent to the simplex has vanishing linear and quadratic coefficients. The cubic coefficient must vanish too, since both signs are locally feasible. Continue on this constant line to the first boundary of the simplex, the interval, or \(p>0\). Compactness ensures an endpoint. Each possibility contradicts §1. There is at most one stationary point with positive definite tangent Hessian for this polynomial. Between two distinct such points the Hessian stays positive definite on the tangent space by affinity, so the directional derivative cannot vanish at both ends.

For each prime saturated legal \(A\), consider the following system in \(Z=Z^T,z,\lambda\).
\[
\begin{gathered}
 Z\succeq0,\quad Za=z,\quad a^T z=1,\quad T[Z]=\lambda a,\quad
 P=T[z]-\lambda aa^T\succeq0,\\
 x>0,\quad 0<h<q-1,\quad h\mathbf1-Kx>0,\quad \lambda<0 .             \tag{4}
\end{gathered}
\]
One may also require \(T[z]|_{a^\perp}\succ0\). All these constraints are affine equalities, inequalities or linear matrix inequalities.

**Exactness.** A minimum as above supplies \(Z=zz^T,\lambda=f\). Stationarity and homogeneity give \(T[z]z=\lambda a\). Splitting each vector into a multiple of \(z\) and a tangent vector proves \(P\succeq0\). Conversely every feasible point satisfies
\[
 \operatorname{tr}(PZ)=z^T T[Z]-\lambda a^TZa=0 .
\]
For positive semidefinite matrices this implies \(PZ=0\), by the squared Frobenius norm of the product of their square roots. Thus \(Pz=0\), and \(T[z,z,z]=\lambda<0\). With strict tangent positivity \(\ker P=\mathbb R z\), so \(Z=zz^T\) is forced. Equation (2) recovers an actual weighted witness. No rank constraint is needed.

## 3. OPEN — The one missing lemma

For every prime saturated legal \(A\) admitting a normalized stationary \(z\) of (3) in the strict region of (4) **without the sign condition on \(\lambda\)**, with positive definite tangent Hessian, prove there is a real vector \(w\) with
\[
                      a^T w=1,\qquad T[w]\succeq0.                    \tag{5}
\]
No coordinate sign constraint on \(w\) is needed. This is the precise missing certificate. It would settle CH(3) at \(q=3\). The same proof would apply separately at any \(q\).

**PROVED.** For such a critical point the certificate exists exactly when its value is nonnegative. Indeed \(z^TT[w]z=w^TT[z]z=\lambda\). Conversely for \(\lambda\ge0\) take \(w=z\) and use \(T[z]=P+\lambda aa^T\). Thus the issue is constructing (5) from the forbidden-cycle hypothesis. The positivity of \(P\) alone leaves the normal direction uncontrolled.

## 4. PROVED — A substitution formula and exact test for Target C

For an arbitrary hard oriented \(A\) with zero diagonal, allow nonnegative masses \(y\) of total \(m\), put \(o=Ay\), and write \(T_3(A,y)=\operatorname{tr}((A\operatorname{diag}y)^3)\). For real \(b\) set
\[
 J_0(w,b)=w\left((b-w)_+^2+\tfrac13(b-3w)_+^2\right),
\quad
 D_A(y,b)=8T_3(A,y)+\sum_i J_0(y_i,b-3o_i)-J_0(m,b).                 \tag{6}
\]
Target C is equivalent to universal nonnegativity of (6). The graph here may have directed triangles.

**Composition.** Substitute arbitrary oriented graphs \(B_i\) with mass vectors \(y^{(i)}\) of totals \(y_i\) into \(A\), using complete external joins. Then
\[
 D_{A[B_i]}((y^{(i)})_i,b)
 =D_A(y,b)+\sum_i D_{B_i}(y^{(i)},b-3o_i).                          \tag{7}
\]
A triangle is internal or uses three distinct blocks. The external scores shift each inner parameter by \(3o_i\), and the intermediate \(J_0\) terms cancel. This proves (7) directly, including shifts of either sign. For \(b\le m\) the sign is immediate. For \(b\ge3m\) the slope is \(4(m^2-\sum_i y_i^2-2y^TAy)\ge0\), by expansion. Thus it suffices to use \(m=1,\ b=1+h,\ 0\le h\le2\), by homogeneity.

**From Target C to (6).** For a probability kernel \(C\) with scores \(s\) and mean \(\mu\), write
\[
 L_b=8T_3(C,x)+\tfrac43\sum_i x_i(b-3s_i)^2 .
\]
For \(1\le b\le3\) one has
\[
 L_b-(b-1)^2=4\Phi+\tfrac13(b-12\mu+3)^2.                            \tag{8}
\]
For \(\mu<1/3\), Jensen directly gives \(L_b\ge(b-1)^2\). Otherwise use Target C.

For each outer vertex of mass \(w\), write \(t=b-3o_i\). If \(t<0\), trim that external row proportionally to score \(b/3\). This decreases or preserves the external triangle term and changes no other row score. The best internal cost is
\[
 \min_{0\le u\le w/2}4w\left[(3u-w)_+^2+(t_+-3u)^2/3\right]=J_0(w,t).
\]
Differentiation on the two pieces gives the minimizer
\(\min(t_+/3,(3w+t_+)/12,w/2)\).
This cost is approached by finite half-diagonal cyclic intervals on \(N\) equal positions, with \(N\) odd and \(k=\lfloor Nu/w\rfloor\) forward steps for \(w>0\). Their normalized score is \((k+1/2)/N\) and twice their normalized trace is
\[
 [1/4+(3k-N+1)_+(3k-N+2)_+]/N^2 .
\]
The diagonal contributes \(1/4\) in numerator units. Any other return has three positive increments summing to \(N\), counted by their three deficits from \(k\) summing to \(3k-N<k\). Hence the claimed limit follows. Mixed triangles using exactly two blocks are impossible. Applying (8) to each finite filling and taking the limit proves (6).

**From (6) to Target C.** It suffices to consider hard off-diagonal orientations with half diagonal. Indeed for fixed \(W=C+C^T\), the identity \(\Phi=3S_{\rm out}+3\operatorname{Var}(Gx)-Z\) is affine in each orientation split because \(G_{ii}=0\). Choose a cheaper endpoint for each pair. Then split each target class \(j\) at its incoming rates on a unit interval. An outside source \(i\) hits exactly the initial fraction \(C_{ij}\), and all within-class rates stay half. Scores are preserved. Three distinct classes use independent target coordinates, and a two-class triangle is impossible, so the trace is preserved too. Orient each within-class pair by the same affine argument. Mean score stays fixed throughout. Arbitrary smaller diagonals can first be replicated into \(N\) copies, changing only individual copy diagonals to half. The mean cannot decrease and all quantities converge to the originals.

For hard \(C=A+I/2\), choosing \(u=w/2\) in the scalar comparison gives \(D_A(x,b)\le L_b-(b-1)^2\) for \(1\le b\le3\), also when \(t<0\) since \(J_0(w,t)=0\). At \(\mu\ge1/3\), take \(b=12\mu-3\in[1,3]\) in (8). This proves the converse.

**Finite matrix test.** A smallest negative (6) must be prime by (7). Minimize at that order on the normalized compact domain, choosing a minimizer with the most zero hinge arguments. All weights are positive and \(0<h<2\). At \(h=2\) every term equals the half-diagonal cost and (8) is nonnegative since at \(b=3\) the original gap identity gives \(L_3-4=4(3S_{\rm out}+3\mathbb E d^2-Z)\ge0\), using \(Z\le\mathbb E d^2\).

Keep the squares for nonnegative hinge arguments and use zero for negative ones. Homogenize the last term as \(-h^2\sum x_i\). This gives a cubic tensor as in §2. At a knot the selected polynomial is a local upper bound touching the objective. A null tangent direction would again give a constant line for the polynomial. Every zero argument must stay zero along that line, since a sign change would strictly lower the true objective on one side. Continuing would reach a new knot or a forbidden boundary. Thus the strict tangent test applies. In (4) use this tensor, \(0<h<2\) and the corresponding linear hinge signs in place of the CH positivity region. This gives an exact finite family of tests per prime support for Target C. Its universal sign remains **OPEN**.

## 5. PROVED — Verification scope

[astra_closure_lab.py](astra_closure_lab.py) uses exact rational arithmetic and the Python standard library. It checks the identities, finite fillings, hardening, substitution, and matrix calculations, including stationary Target C values \(0\) and \(8/27\). The negative control deliberately has directed triangles and is excluded from the CH test. No finite check here proves (5). The command below completed with all assertions enabled and exit code 0.

~~~bash
OPENBLAS_NUM_THREADS=1 python3 -B astra_closure_lab.py -o astra_closure_report.md
~~~

**OPEN.** The remaining step is (5) for legal supports. No proof of CH or a counterexample to it is claimed.
"""

if __name__ == "__main__":
    main()
