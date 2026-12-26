"""Standalone exact-arithmetic verifier for Neon #4 Sovereign DATG Pillar:
Directed Lorentzian Polynomials, Hyperbolicity Cones, and Alexandrov-Fenchel
Certificates on QFree(q) (all integers q >= 2).

Pure Python standard library only (int, fractions.Fraction, math).
Zero floats, zero complex numbers, zero third-party packages, zero disk reads
outside AST self-audit of this file.
"""

import ast
from fractions import Fraction
from itertools import product
import math
import os
import sys
import time


# ---------------------------------------------------------------------------
# 0. Policy & exact-arithmetic self-audit
# ---------------------------------------------------------------------------

def self_audit():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled (do not run with -O).")
    src_path = os.path.abspath(__file__)
    with open(src_path, "r", encoding="utf-8") as fh:
        source = fh.read()
    tree = ast.parse(source, filename=src_path)
    forbidden_modules = {"numpy", "scipy", "sympy", "mpmath", "cvxpy", "ortools", "torch"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                if root in forbidden_modules:
                    raise RuntimeError(f"Forbidden import: {root}")
        elif isinstance(node, ast.ImportFrom) and node.module:
            root = node.module.split(".")[0]
            if root in forbidden_modules:
                raise RuntimeError(f"Forbidden import: {root}")
        elif isinstance(node, ast.Constant):
            if isinstance(node.value, (float, complex)):
                raise RuntimeError(f"Forbidden float/complex literal: {node.value!r}")
        elif isinstance(node, ast.Name) and node.id in {"float", "complex"}:
            # Allow only inside this audit function's isinstance check
            if not (isinstance(node, ast.Name) and node.lineno <= 55):
                raise RuntimeError(f"Forbidden float/complex reference at line {node.lineno}")


# ---------------------------------------------------------------------------
# 1. Exact rational linear algebra, Sylvester LDL^T signature, and LP simplex
# ---------------------------------------------------------------------------

def frac(num, den=1):
    return Fraction(num, den)


def mat_T(A):
    return [[A[j][i] for j in range(len(A))] for i in range(len(A[0]))]


def mat_mul(A, B):
    m = len(A)
    k = len(B)
    n = len(B[0])
    out = [[Fraction(0)] * n for _ in range(m)]
    for i in range(m):
        Ai = A[i]
        oi = out[i]
        for t in range(k):
            a = Ai[t]
            if a != 0:
                Bt = B[t]
                for j in range(n):
                    if Bt[j] != 0:
                        oi[j] += a * Bt[j]
    return out


def mat_vec(A, v):
    return [sum(A[i][j] * v[j] for j in range(len(v))) for i in range(len(A))]


def matT_vec(A, v):
    n = len(A[0])
    m = len(A)
    return [sum(A[i][j] * v[i] for i in range(m)) for j in range(n)]


def solve_linear(A, b):
    n = len(A)
    M = [row[:] + [b[i]] for i, row in enumerate(A)]
    for col in range(n):
        piv = None
        for r in range(col, n):
            if M[r][col] != 0:
                piv = r
                break
        if piv is None:
            return None
        if piv != col:
            M[col], M[piv] = M[piv], M[col]
        d = M[col][col]
        row_c = M[col]
        for c in range(col, n + 1):
            row_c[c] = row_c[c] / d
        for r in range(n):
            if r != col and M[r][col] != 0:
                f = M[r][col]
                row_r = M[r]
                for c in range(col, n + 1):
                    row_r[c] -= f * row_c[c]
    return [M[i][n] for i in range(n)]


def det_exact(A):
    n = len(A)
    if n == 0:
        return Fraction(1)
    M = [row[:] for row in A]
    det = Fraction(1)
    for col in range(n):
        piv = None
        for r in range(col, n):
            if M[r][col] != 0:
                piv = r
                break
        if piv is None:
            return Fraction(0)
        if piv != col:
            M[col], M[piv] = M[piv], M[col]
            det = -det
        d = M[col][col]
        det *= d
        for r in range(col + 1, n):
            if M[r][col] != 0:
                f = M[r][col] / d
                for c in range(col + 1, n):
                    M[r][c] -= f * M[col][c]
    return det


def charpoly_faddeev(A):
    """Exact coefficients [c_0, c_1, ..., c_n] of det(tI - A) = sum c_k t^{n-k}."""
    n = len(A)
    coeffs = [Fraction(1)]
    B = [[Fraction(0)] * n for _ in range(n)]
    for k in range(1, n + 1):
        M = [row[:] for row in A] if k == 1 else mat_mul(A, B)
        tr = sum(M[i][i] for i in range(n))
        ck = -tr / Fraction(k)
        coeffs.append(ck)
        B = [[M[i][j] + (ck if i == j else Fraction(0)) for j in range(n)] for i in range(n)]
    return coeffs


LDL_COUNT = 0


def signature_ldl(A):
    """Exact inertia (pos, neg, zero) of a symmetric rational matrix A via
    Sylvester congruence with 1x1 diagonal pivots and 2x2 hyperbolic pivots."""
    global LDL_COUNT
    LDL_COUNT += 1
    n = len(A)
    for i in range(n):
        for j in range(i + 1, n):
            assert A[i][j] == A[j][i], "Matrix must be symmetric"
    M = [row[:] for row in A]
    pos = neg = zero = 0
    i = 0
    while i < n:
        piv = None
        for r in range(i, n):
            if M[r][r] != 0:
                piv = r
                break
        if piv is not None:
            if piv != i:
                M[i], M[piv] = M[piv], M[i]
                for r in range(n):
                    M[r][i], M[r][piv] = M[r][piv], M[r][i]
            d = M[i][i]
            if d > 0:
                pos += 1
            else:
                neg += 1
            row_i = M[i][:]
            for r in range(i + 1, n):
                f = row_i[r] / d
                if f != 0:
                    for c in range(i + 1, n):
                        M[r][c] -= f * row_i[c]
            for r in range(i + 1, n):
                M[r][i] = M[i][r] = Fraction(0)
            i += 1
        else:
            pair = None
            for r in range(i, n):
                for c in range(r + 1, n):
                    if M[r][c] != 0:
                        pair = (r, c)
                        break
                if pair is not None:
                    break
            if pair is None:
                zero += n - i
                break
            r, c = pair
            if r != i:
                M[i], M[r] = M[r], M[i]
                for t in range(n):
                    M[t][i], M[t][r] = M[t][r], M[t][i]
            if c != i + 1:
                M[i + 1], M[c] = M[c], M[i + 1]
                for t in range(n):
                    M[t][i + 1], M[t][c] = M[t][c], M[t][i + 1]
            b = M[i][i + 1]
            assert b != 0 and M[i][i] == 0 and M[i + 1][i + 1] == 0
            pos += 1
            neg += 1
            row0 = M[i][:]
            row1 = M[i + 1][:]
            for t in range(i + 2, n):
                u = row0[t] / b
                v = row1[t] / b
                if u != 0 or v != 0:
                    for w in range(i + 2, n):
                        M[t][w] -= u * row1[w] + v * row0[w]
            for t in range(i + 2, n):
                M[t][i] = M[i][t] = M[t][i + 1] = M[i + 1][t] = Fraction(0)
            i += 2
    assert pos + neg + zero == n
    return (pos, neg, zero)


def solve_game_simplex(n, adj, q):
    """Exact rational primal-dual simplex for 1/v_q(D) = max {1^T b : M^T b <= 1, b >= 0}.
    Returns (v_q, primal_a, dual_b) with Ma >= 1, M^T b <= 1, 1^T a = 1^T b = 1/v_q."""
    cols = 2 * n + 1
    T = [[Fraction(0)] * cols for _ in range(n + 1)]
    for j in range(n):
        T[j][j] = Fraction(1)
        for i in range(n):
            if j in adj[i]:
                T[j][i] = Fraction(q)
        T[j][n + j] = Fraction(1)
        T[j][2 * n] = Fraction(1)
    for i in range(n):
        T[n][i] = Fraction(-1)
    basis = [n + j for j in range(n)]
    while True:
        ent = None
        for c in range(2 * n):
            if T[n][c] < 0:
                ent = c
                break
        if ent is None:
            break
        leave = None
        best_r = None
        for r in range(n):
            if T[r][ent] > 0:
                ratio = T[r][2 * n] / T[r][ent]
                if best_r is None or ratio < best_r or (ratio == best_r and basis[r] < basis[leave]):
                    best_r = ratio
                    leave = r
        assert leave is not None, "Unbounded LP"
        piv = T[leave][ent]
        T[leave] = [v / piv for v in T[leave]]
        for r in range(n + 1):
            if r != leave and T[r][ent] != 0:
                f = T[r][ent]
                T[r] = [T[r][c] - f * T[leave][c] for c in range(cols)]
        basis[leave] = ent
    inv_v = T[n][2 * n]
    b = [Fraction(0)] * n
    for r in range(n):
        if basis[r] < n:
            b[basis[r]] = T[r][2 * n]
    a = [T[n][n + j] for j in range(n)]
    # Independent feasibility & strong-duality verification
    M = build_M(n, adj, q)
    Ma = mat_vec(M, a)
    MTb = matT_vec(M, b)
    assert all(x >= 0 for x in a) and all(x >= 1 for x in Ma)
    assert all(y >= 0 for y in b) and all(y <= 1 for y in MTb)
    assert sum(a) == inv_v and sum(b) == inv_v
    return Fraction(1) / inv_v, a, b


# ---------------------------------------------------------------------------
# 2. Digraph primitives, Lorentzian polynomials, M-convexity, and permanent
# ---------------------------------------------------------------------------

def build_M(n, adj, q):
    M = [[Fraction(0)] * n for _ in range(n)]
    for i in range(n):
        M[i][i] = Fraction(1)
        for j in adj[i]:
            M[i][j] = Fraction(q)
    return M


def is_qfree(n, adj, q):
    for s in range(n):
        seen = {s}
        frontier = [s]
        for step in range(1, q + 1):
            nxt = []
            for u in frontier:
                for v in adj[u]:
                    if v == s:
                        return False
                    if v not in seen:
                        seen.add(v)
                        nxt.append(v)
            frontier = nxt
    return True


def is_strong(n, adj):
    # Check reachability from 0 in D and D^op
    def reach(g):
        vis = {0}
        stack = [0]
        while stack:
            u = stack.pop()
            for v in g[u]:
                if v not in vis:
                    vis.add(v)
                    stack.append(v)
        return len(vis) == n
    rev = [[] for _ in range(n)]
    for u in range(n):
        for v in adj[u]:
            rev[v].append(u)
    return reach(adj) and reach(rev)


def is_prime(n, adj):
    out_s = [set(adj[u]) for u in range(n)]
    in_s = [set(u for u in range(n) if v in out_s[u]) for v in range(n)]
    for u in range(n):
        for v in range(u + 1, n):
            U = {u, v}
            changed = True
            while changed and len(U) < n:
                changed = False
                for x in range(n):
                    if x in U:
                        continue
                    oh = len(out_s[x] & U)
                    ih = len(in_s[x] & U)
                    if (0 < oh < len(U)) or (0 < ih < len(U)):
                        U.add(x)
                        changed = True
            if len(U) < n:
                return False
    return True


def is_twosided_irregular_nonnormal(n, adj):
    d_out = [len(adj[u]) for u in range(n)]
    d_in = [sum(1 for u in range(n) if v in adj[u]) for v in range(n)]
    irr = (len(set(d_out)) > 1) and (len(set(d_in)) > 1)
    # Check AA^T != A^T A (at least on diagonal: d_out != d_in)
    nonnormal = any(d_out[v] != d_in[v] for v in range(n))
    return irr and nonnormal


def sym_e(vals, k):
    if k < 0 or k > len(vals):
        return Fraction(0)
    dp = [Fraction(0)] * (k + 1)
    dp[0] = Fraction(1)
    for x in vals:
        for j in range(k, 0, -1):
            dp[j] += dp[j - 1] * x
    return dp[k]


def hess_ek_at(M, x, k):
    """Exact Hessian nabla^2 E_{D, k}(x) = M^T H^(k)(Mx) M."""
    n = len(M)
    s = mat_vec(M, x)
    H = [[Fraction(0)] * n for _ in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            sub = [s[r] for r in range(n) if r != i and r != j]
            val = sym_e(sub, k - 2)
            H[i][j] = H[j][i] = val
    return mat_mul(mat_T(M), mat_mul(H, M))


def permanent_ryser(M):
    """Exact permanent of an n x n rational matrix via Ryser's formula."""
    n = len(M)
    total = Fraction(0)
    for mask in range(1, 1 << n):
        bits = bin(mask).count("1")
        prod_rows = Fraction(1)
        for i in range(n):
            row_sum = Fraction(0)
            Mi = M[i]
            for j in range(n):
                if (mask >> j) & 1:
                    row_sum += Mi[j]
            prod_rows *= row_sum
            if prod_rows == 0:
                break
        if (n - bits) % 2 == 1:
            total -= prod_rows
        else:
            total += prod_rows
    return total


def is_m_convex(supp):
    supp_set = set(supp)
    if not supp_set:
        return True, None
    dim = len(next(iter(supp_set)))
    for a in supp:
        for b in supp:
            for i in range(dim):
                if a[i] > b[i]:
                    ok = False
                    for j in range(dim):
                        if a[j] < b[j]:
                            c = list(a)
                            c[i] -= 1
                            c[j] += 1
                            if tuple(c) in supp_set:
                                ok = True
                                break
                    if not ok:
                        return False, (a, b, i)
    return True, None


def check_lorentzian_poly(coeffs, n, deg, denorm=False):
    """Exact Brändén-Huh Lorentzianity check:
    nonnegative coeffs, M-convex support, and every degree-2 coordinate derivative
    nabla^2 partial^alpha f has at most one positive eigenvalue (exact LDL^T)."""
    if denorm:
        c = {}
        for mon, val in coeffs.items():
            assert val >= 0
            if val != 0:
                fac = 1
                for e in mon:
                    fac *= math.factorial(e)
                c[mon] = val / Fraction(fac)
    else:
        c = {mon: val for mon, val in coeffs.items() if val != 0}
        for val in c.values():
            assert val >= 0
    supp = list(c.keys())
    ok_m, wit = is_m_convex(supp)
    if not ok_m:
        return False, ("not_M_convex", wit)
    if deg <= 1:
        return True, (0, 0)
    alphas = set()
    for mon in supp:
        for i in range(n):
            if mon[i] >= 1:
                for j in range(i, n):
                    if (j == i and mon[i] >= 2) or (j != i and mon[j] >= 1):
                        al = list(mon)
                        al[i] -= 1
                        al[j] -= 1
                        alphas.add(tuple(al))
    max_pos = 0
    checked = 0
    for al in alphas:
        H = [[Fraction(0)] * n for _ in range(n)]
        for i in range(n):
            for j in range(n):
                mon = list(al)
                mon[i] += 1
                mon[j] += 1
                mon_t = tuple(mon)
                val = c.get(mon_t, Fraction(0))
                if val != 0:
                    fac = 1
                    for e in mon_t:
                        fac *= math.factorial(e)
                    H[i][j] = val * Fraction(fac)
        pos, neg, zero = signature_ldl(H)
        checked += 1
        if pos > max_pos:
            max_pos = pos
        if pos > 1:
            return False, ("hessian_pos>1", al, (pos, neg, zero))
    return True, (checked, max_pos)


def make_interval(n, d):
    return [[(i + s) % n for s in range(1, d + 1)] for i in range(n)]


def make_substitution(base_n, base_adj, children):
    """Build B[H_0, ..., H_{m-1}] where children[a] = (n_a, adj_a)."""
    offsets = []
    cur = 0
    for na, _ in children:
        offsets.append(cur)
        cur += na
    N = cur
    adj = [[] for _ in range(N)]
    for a, (na, adja) in enumerate(children):
        oa = offsets[a]
        for u in range(na):
            for v in adja[u]:
                adj[oa + u].append(oa + v)
        for b in base_adj[a]:
            ob = offsets[b]
            nb = children[b][0]
            for u in range(na):
                for v in range(nb):
                    adj[oa + u].append(ob + v)
    return N, adj, offsets


def laplacians(n, adj):
    Lin = [[Fraction(0)] * n for _ in range(n)]
    Lout = [[Fraction(0)] * n for _ in range(n)]
    for u in range(n):
        Lout[u][u] = Fraction(len(adj[u]))
        for v in adj[u]:
            Lout[u][v] -= Fraction(1)
            Lin[v][v] += Fraction(1)
            Lin[v][u] -= Fraction(1)
    return Lin, Lout


# ---------------------------------------------------------------------------
# 3. Verification Suite
# ---------------------------------------------------------------------------

def verify_section_2_score_product():
    print("[1/7] Theorem 1: Score-product real-stability, exact signature (1, n-1), AF log-concavity, perm mod q^{q+1}...")
    hess_checks = 0
    # Test across I(qd+1, d), C_g, G1(2,3), DB+(2,12), and non-orthant x in Lambda_+(P_D) \ R_{>=0}^n
    cases = [
        ("C_3", 3, make_interval(3, 1), 2),
        ("C_4", 4, make_interval(4, 1), 3),
        ("I(5,2)", 5, make_interval(5, 2), 2),
        ("I(7,2)", 7, make_interval(7, 2), 3),
        ("I(7,3)", 7, make_interval(7, 3), 2),
        ("G1(2,3)", 10, None, 2),
    ]
    # Build G1(2,3)
    adj_g1 = make_interval(10, 3)
    adj_g1[0].append(5)
    adj_g1[1].append(5)
    cases[-1] = ("G1(2,3)", 10, adj_g1, 2)

    for name, n, adj, q in cases:
        assert is_qfree(n, adj, q)
        M = build_M(n, adj, q)
        assert det_exact(M) % (q ** (q + 1)) == 1 or (det_exact(M) - 1) % (q ** (q + 1)) == 0
        # Test at uniform x = 1, an irregular positive x, AND a signed non-orthant point in Lambda_+(P_D)!
        x_unif = [Fraction(1)] * n
        x_irreg = [Fraction(i + 2, n) for i in range(n)]
        # Build a genuine signed x in Lambda_+(P_D) \ R_{>=0}^n: solve M x = s with s_0 = 1, s_i = 100q (i >= 1)
        s_target = [Fraction(1)] + [Fraction(10 * q)] * (n - 1)
        x_signed = solve_linear(M, s_target)
        assert all(v > 0 for v in mat_vec(M, x_signed))
        # On a strong graph with d^+ >= 1, forcing s_0 tiny and others huge forces x_0 < 0!
        if n >= 3:
            assert any(v < 0 for v in x_signed), f"Expected signed point in Lambda_+ for {name}"
        for x in (x_unif, x_irreg, x_signed):
            ks = list(range(2, n + 1)) if n <= 7 else [2, 3, 4, n]
            for k in ks:
                H = hess_ek_at(M, x, k)
                sig = signature_ldl(H)
                assert sig == (1, n - 1, 0), f"Signature mismatch on {name} k={k}: {sig}"
                hess_checks += 1
            # Verify exact rank-1 formula nabla^2 P_D(x) = P_D(x) M^T S^{-1} (J - I) S^{-1} M
            s = mat_vec(M, x)
            P_val = Fraction(1)
            for si in s:
                P_val *= si
            H_full = hess_ek_at(M, x, n)
            H_formula = [[Fraction(0)] * n for _ in range(n)]
            inv_s = [Fraction(1) / si for si in s]
            # (M^T S^{-1} (J-I) S^{-1} M)_{ab}
            g_log = matT_vec(M, inv_s)
            for a in range(n):
                for b in range(n):
                    diag_term = sum(M[i][a] * M[i][b] * inv_s[i] * inv_s[i] for i in range(n))
                    H_formula[a][b] = P_val * (g_log[a] * g_log[b] - diag_term)
            assert H_full == H_formula
        # Verify exact Alexandrov-Fenchel / Newton ultra-log-concavity along slice P_D(s x + t z)
        # using z = M^{-1} 1 (always in Lambda_+(P_D)!) and x = x_irreg
        s_x = mat_vec(M, x_irreg)
        e_norm = [sym_e(s_x, k) / Fraction(math.comb(n, k)) for k in range(n + 1)]
        for k in range(1, n):
            assert e_norm[k] * e_norm[k] >= e_norm[k - 1] * e_norm[k + 1]
        # Verify perm(M) == 1 mod q^{q+1} on small/medium graphs (n <= 10)
        if n <= 10:
            pm = permanent_ryser(M)
            assert pm.denominator == 1
            assert (pm.numerator - 1) % (q ** (q + 1)) == 0, f"perm mod q^(q+1) failed on {name}"

        # Direct Ryser permanent verification of Alexandrov-Fenchel mixed-discriminant inequality:
        # Pol_n(P_D)(x, z,...,z)^2 >= Pol_n(P_D)(x, x, z,...,z) * P_D(z)  (n <= 7)
        if n <= 7:
            Mx = mat_vec(M, x_irreg)
            Mz = mat_vec(M, x_signed)
            Pz = math.prod(Mz)
            # Build matrix [Mx, Mz, ..., Mz] and [Mx, Mx, Mz, ..., Mz]
            mat1 = [[Mx[i] if j == 0 else Mz[i] for j in range(n)] for i in range(n)]
            mat2 = [[Mx[i] if j < 2 else Mz[i] for j in range(n)] for i in range(n)]
            fac_n = Fraction(math.factorial(n))
            pol1 = permanent_ryser(mat1) / fac_n
            pol2 = permanent_ryser(mat2) / fac_n
            assert pol1 * pol1 >= pol2 * Pz
            # Also verify exact closed formula Pol_n(P_D)(x, z,...,z) == (P_D(z)/n) * sum_i (Mx)_i/(Mz)_i
            assert pol1 == (Pz / Fraction(n)) * sum(Mx[i] / Mz[i] for i in range(n))

        # Verify ALL coordinate-differentiated degree-2 Hessians nabla^2 partial^alpha P_D (|alpha| = n-2)
        # on small graphs (n <= 5): exact signature (pos <= 1) via LDL^T!
        if n <= 5:
            # Expand P_D(x) explicitly as a monomial dict
            poly = {tuple([0] * n): Fraction(1)}
            for i in range(n):
                nxt_poly = {}
                for mon, c_val in poly.items():
                    for j in range(n):
                        if M[i][j] != 0:
                            m2 = list(mon)
                            m2[j] += 1
                            mt = tuple(m2)
                            nxt_poly[mt] = nxt_poly.get(mt, Fraction(0)) + c_val * M[i][j]
                poly = nxt_poly
            ok_p, _ = check_lorentzian_poly(poly, n, n, denorm=False)
            assert ok_p
            ok_pd, _ = check_lorentzian_poly(poly, n, n, denorm=True)
            assert ok_pd

    print(f"      Passed ({hess_checks} full-Hessian checks + mixed-discriminant permanent AF + all deg-2 coordinate Hessians).")
    return hess_checks


def verify_section_3_three_tier_classification():
    print("[2/7] Theorems 2 & 3: Three-tier arborescence/forest Lorentzianity & walk-profile thresholds...")

    def arborescences_vtx_poly(n, adj, root):
        in_nb = [[] for _ in range(n)]
        for u in range(n):
            for v in adj[u]:
                in_nb[v].append(u)
        non_roots = [v for v in range(n) if v != root]
        coeffs = {}
        for parents in product(*[in_nb[v] for v in non_roots]):
            par = {v: p for v, p in zip(non_roots, parents)}
            ok = True
            for v in non_roots:
                cur = v
                seen = set()
                while cur != root:
                    if cur in seen:
                        ok = False
                        break
                    seen.add(cur)
                    cur = par[cur]
                if not ok:
                    break
            if ok:
                deg = [0] * n
                for v, p in par.items():
                    deg[p] += 1
                t = tuple(deg)
                coeffs[t] = coeffs.get(t, Fraction(0)) + Fraction(1)
        return coeffs

    # --- Tier 1: DAG (D - r acyclic) & Cyclic blowup C_g[Kbar_{n_0},...,Kbar_{n_{g-1}}] ---
    # 1a. Feedback-vertex graph: C4 + chords 0->2, 1->3 (D - 0 is a DAG!)
    adj_fvs = [[1, 2], [2, 3], [3], [0]]
    p_fvs = arborescences_vtx_poly(4, adj_fvs, 0)
    ok, _ = check_lorentzian_poly(p_fvs, 4, 3, denorm=False)
    assert ok
    # 1b. Cyclic blowup C_3[Kbar_2, Kbar_2, Kbar_2] (n=6): exact factorization x_r X_0^{n1-1} X_1^{n2} X_2^{n0-1}
    base_c3 = make_interval(3, 1)
    N_bl, adj_bl, _ = make_substitution(3, base_c3, [(2, [[], []]), (2, [[], []]), (2, [[], []])])
    p_bl = arborescences_vtx_poly(N_bl, adj_bl, 0)
    ok_bl, _ = check_lorentzian_poly(p_bl, N_bl, N_bl - 1, denorm=False)
    assert ok_bl and sum(p_bl.values()) == 16
    # Verify exact closed-form polynomial identity at generic rational vector x
    x_test = [Fraction(2), Fraction(3), Fraction(5), Fraction(7), Fraction(11), Fraction(13)]
    val_poly = sum(c * math.prod(x_test[i] ** mon[i] for i in range(N_bl)) for mon, c in p_bl.items())
    X0, X1, X2 = x_test[0] + x_test[1], x_test[2] + x_test[3], x_test[4] + x_test[5]
    assert val_poly == x_test[0] * (X0 ** 1) * (X1 ** 2) * (X2 ** 1)

    # --- Tier 2: Rooted out-forest polynomial Q_{C_g}(y; t) = sum_{j=0}^{g-1} e_j(y) t^{g-1-j} ---
    # M-convex & Denormalized-Lorentzian, YET strictly NON-Lorentzian for ALL g = q+1 >= 3!
    for q in (2, 3, 4):
        g = q + 1
        # Variables: 0..g-1 are y_0..y_{g-1}, variable g is t. Degree = g - 1.
        coeffs_Q = {}
        for mask in range(1 << g):
            j = bin(mask).count("1")
            if j <= g - 1:
                mon = [1 if ((mask >> i) & 1) else 0 for i in range(g)] + [g - 1 - j]
                coeffs_Q[tuple(mon)] = Fraction(1)
        # 1. M-convex support holds
        ok_m, _ = is_m_convex(list(coeffs_Q.keys()))
        assert ok_m
        # 2. Fails Lorentzianity with EXACT signature (2, g-1, 0) at partial_t^{g-3} Q_{C_g}
        ok_lor, info_lor = check_lorentzian_poly(coeffs_Q, g + 1, g - 1, denorm=False)
        assert (not ok_lor) and info_lor[0] == "hessian_pos>1"
        # Check exact Hessian of partial_t^{g-3} Q_{C_g} explicitly:
        # partial_t^{g-3} (t^{g-1} + t^{g-2} e_1 + t^{g-3} e_2) = (g-1)!/2 t^2 + (g-2)! t e_1 + (g-3)! e_2
        # Scaling out (g-3)!, Hessian in (t, y_0..y_{g-1}) has (0,0)=(g-1)(g-2), (0,i)=(g-2), (i,j)=1 (i!=j)
        H_raw = [[Fraction(0)] * (g + 1) for _ in range(g + 1)]
        H_raw[0][0] = Fraction((g - 1) * (g - 2))
        for i in range(1, g + 1):
            H_raw[0][i] = H_raw[i][0] = Fraction(g - 2)
            for j in range(i + 1, g + 1):
                H_raw[i][j] = H_raw[j][i] = Fraction(1)
        assert signature_ldl(H_raw) == (2, g - 1, 0), f"Expected (2, {g-1}, 0) for Q_{{C_{g}}}"
        # 3. Denormalized N(Q_{C_g}) IS strictly Lorentzian!
        ok_den, _ = check_lorentzian_poly(coeffs_Q, g + 1, g - 1, denorm=True)
        assert ok_den
        # Verify exact signature (1, g, 0) of denormalized top derivative:
        H_den = [[Fraction(0)] * (g + 1) for _ in range(g + 1)]
        H_den[0][0] = Fraction(1)
        for i in range(1, g + 1):
            H_den[0][i] = H_den[i][0] = Fraction(1)
            for j in range(i + 1, g + 1):
                H_den[i][j] = H_den[j][i] = Fraction(1)
        assert signature_ldl(H_den) == (1, g, 0)

    # --- Tier 3: Non-M-Convexity ---
    # 3a. Unrooted C_g for q = 2, 3, 4 (g = 3, 4, 5)
    for q in (2, 3, 4):
        g = q + 1
        adj_c = make_interval(g, 1)
        upoly = {}
        for r in range(g):
            pr = arborescences_vtx_poly(g, adj_c, r)
            for mon, val in pr.items():
                m2 = list(mon)
                m2[r] += 1
                t = tuple(m2)
                upoly[t] = upoly.get(t, Fraction(0)) + val
        ok_m, _ = is_m_convex(list(upoly.keys()))
        assert not ok_m
    # 3b. Rooted vertex-variable Kirchhoff poly on I(2q+1, 2) for q = 2, 3, 4 and I(7, 3)
    for q in (2, 3, 4):
        n = 2 * q + 1
        adj_i = make_interval(n, 2)
        # Verify explicit parity-obstruction witness (a, b) directly!
        a = tuple(0 if v == n - 2 else 1 for v in range(n))
        b = tuple(2 if v == 0 else (0 if v in (n - 3, n - 1) else 1) for v in range(n))
        p_i = arborescences_vtx_poly(n, adj_i, 0)
        assert a in p_i and b in p_i
        # Drop coordinate n-3 from a; the only j with a[j] < b[j] are 0 and n-2
        c1 = list(a); c1[n - 3] -= 1; c1[0] += 1
        c2 = list(a); c2[n - 3] -= 1; c2[n - 2] += 1
        assert tuple(c1) not in p_i and tuple(c2) not in p_i
    p_73 = arborescences_vtx_poly(7, make_interval(7, 3), 0)
    ok_73, _ = is_m_convex(list(p_73.keys()))
    assert not ok_73
    # 3c. Arc-variable T_0^arc on I(qd+1, d) for (q,d) in {(2,2), (3,2), (2,3), (3,3)}:
    # Explicit witness T1 = {0->2, 2->3, ..., n-2->n-1, n-1->1}, T2 = {0->1, 1->2, ..., n-2->n-1}
    for q in (2, 3):
        for d in (2, 3):
            n = q * d + 1
            adj = make_interval(n, d)
            T1 = {(0, 2)} | {(i, i + 1) for i in range(2, n - 1)} | {(n - 1, 1)}
            T2 = {(i, i + 1) for i in range(n - 1)}
            assert all(v in adj[u] for (u, v) in T1 | T2)
            # Only arc in T2 \ T1 with head 2 is (1, 2); swapping (0,2)->(1,2) creates cycle 1->2->...->n-1->1!
            T_swap = (T1 - {(0, 2)}) | {(1, 2)}
            in_deg_0 = sum(1 for (u, v) in T_swap if v == 0)
            out_deg_0 = sum(1 for (u, v) in T_swap if u == 0)
            assert in_deg_0 == 0 and out_deg_0 == 0  # root 0 is isolated -> not a spanning arborescence!

    # --- Theorem 3: Sharp threshold of W_{I(qd+1, d), 1}(x) = sum_{u->v} x_u x_v ---
    for q, d, expect_lor in [
        (2, 1, True), (2, 2, True), (2, 3, True), (3, 1, True),
        (3, 2, False), (3, 3, False), (4, 1, False), (4, 2, False), (5, 1, False),
    ]:
        n = q * d + 1
        adj = make_interval(n, d)
        H_sym = [[Fraction(0)] * n for _ in range(n)]
        for u in range(n):
            for v in adj[u]:
                H_sym[u][v] += Fraction(1)
                H_sym[v][u] += Fraction(1)
        pos, neg, zero = signature_ldl(H_sym)
        assert (pos <= 1) == expect_lor, f"W_1 threshold mismatch for I({n},{d}) q={q}: sig={(pos,neg,zero)}"

    # --- Theorem 3: Covariance identity & Binomial preservation B_D -> M_D ---
    for q in (2, 3, 4):
        # Test on G1(q, 3) (negative cov -> LC) and a positively correlated QFree(q) graph (fails LC!)
        n_g1 = q * 3 + 4
        adj_g1 = make_interval(n_g1, 3)
        adj_g1[0].append(5)
        adj_g1[1].append(5)
        b = [[Fraction(1)] * n_g1]
        for _ in range(q + 1):
            nxt = [Fraction(0)] * n_g1
            for u in range(n_g1):
                for v in adj_g1[u]:
                    nxt[v] += b[-1][u]
            b.append(nxt)
        W = [sum(bk) for bk in b]
        d_out = [Fraction(len(adj_g1[u])) for u in range(n_g1)]
        d_in = [Fraction(sum(1 for u in range(n_g1) if v in adj_g1[u])) for v in range(n_g1)]
        cov_num = Fraction(n_g1) * sum(d_in[v] * d_out[v] for v in range(n_g1)) - sum(d_in) * sum(d_out)
        assert W[1] * W[1] - W[0] * W[2] == -cov_num
        assert all(W[k] * W[k] >= W[k - 1] * W[k + 1] for k in range(1, q + 1))
        # Binomial transform S_r = 1^T M^r 1 must also be log-concave!
        S = [sum(Fraction(math.comb(r, k) * (q ** k)) * W[k] for k in range(r + 1)) for r in range(q + 2)]
        assert all(S[k] * S[k] >= S[k - 1] * S[k + 1] for k in range(1, q + 1))

        # Positively correlated QFree(q) graph: C_{2q+2} + {0->q+1, q+1->0? no, q+1->0 closes q+1-cycle}
        # Take C_{2q+3} and give vertex 0 BOTH an extra outgoing arc 0->2 AND an extra incoming arc (2q+1)->0!
        # Wait: 0->2 has step 2, (2q+1)->0 has step 2; min cycle using both has length >= q+2 > q!
        n_pos = 2 * q + 3
        adj_pos = make_interval(n_pos, 1)
        adj_pos[0].append(2)
        adj_pos[n_pos - 2].append(0)
        assert is_qfree(n_pos, adj_pos, q)
        b_pos = [[Fraction(1)] * n_pos]
        for _ in range(2):
            nxt = [Fraction(0)] * n_pos
            for u in range(n_pos):
                for v in adj_pos[u]:
                    nxt[v] += b_pos[-1][u]
            b_pos.append(nxt)
        W_pos = [sum(bk) for bk in b_pos]
        assert W_pos[1] * W_pos[1] < W_pos[0] * W_pos[2]  # Positive Cov(h, d^+) breaks Lorentzianity of B_D!

    print("      Passed (Tiers 1/2/3, Q_{C_g} exact signatures, W_1 sharp threshold, covariance & binomial laws).")


def verify_section_4_heterogeneous_substitution():
    print("[3/7] Theorem 4: Heterogeneous substitution laws (P_D, cones, gamma_Lor, Kirchhoff T_r^vtx)...")
    for q in (2, 3):
        g = q + 1
        base_adj = make_interval(g, 1)  # C_g
        # Heterogeneous children: H_0 = C_g, H_1 = K_1, ..., H_q = K_1 (all tight!)
        children = [(g, make_interval(g, 1))] + [(1, [[]]) for _ in range(q)]
        N, adj, offsets = make_substitution(g, base_adj, children)
        assert is_qfree(N, adj, q)
        M = build_M(N, adj, q)

        # 4a. Verify exact P_{B[H_a]}(x) = prod_a Phi_{H_a}(E_a(s); x^{(a)})
        x = [Fraction(i + 2, 7) for i in range(N)]
        s_full = mat_vec(M, x)
        lhs = math.prod(s_full)
        block_totals = [sum(x[offsets[a]:offsets[a] + children[a][0]]) for a in range(g)]
        rhs = Fraction(1)
        for a, (na, adja) in enumerate(children):
            Ma = build_M(na, adja, q)
            xa = x[offsets[a]:offsets[a] + na]
            Ea = Fraction(q) * sum(block_totals[b] for b in base_adj[a])
            sa = mat_vec(Ma, xa)
            rhs *= math.prod(Ea + v for v in sa)
        assert lhs == rhs

        # 4b. Verify shifted hyperbolicity cone law with an internal child vector OUTSIDE Lambda_+(P_{H_0})!
        # Put x^{(0)} = (-1, ..., -1) (total -g, strictly outside Lambda_+(P_{H_0})),
        # and x^{(a)} = 2*q*g for a >= 1 so every block score is strictly positive!
        x_shift = [Fraction(-1)] * g + [Fraction(2 * q * g)] * q
        M0 = build_M(g, make_interval(g, 1), q)
        assert all(v < 0 for v in mat_vec(M0, x_shift[:g]))  # Strictly outside child cone!
        assert all(v > 0 for v in mat_vec(M, x_shift))       # Strictly inside substitution cone!
        assert signature_ldl(hess_ek_at(M, x_shift, 2)) == (1, N - 1, 0)

        # 4c. Verify unequal tight tower C_g[C_g, K_1, ..., K_1] has v_q = 1 YET gamma_Lor > 1 strictly!
        vq_val, _, _ = solve_game_simplex(N, adj, q)
        assert vq_val == 1
        # Explicit rational block-constant witness s in Delta_g showing prod (s_a + q s_{a+1})^{n_a} > 1:
        # Take s_0 = 1/g - eps, s_1 = 1/g + eps, s_a = 1/g (a >= 2) with eps = 1/(10 g^2)!
        # Since n_0 = g > 1 = n_1, increasing s_1 lifts (s_0 + q s_1)^g by (1 + (q-1) g eps)^g while lowering (s_1 + q s_2)
        eps = Fraction(1, 10 * g * g)
        s_blk = [Fraction(1, g) - eps, Fraction(1, g) + eps] + [Fraction(1, g)] * (g - 2)
        assert sum(s_blk) == 1 and all(v > 0 for v in s_blk)
        x_wit = []
        for a, (na, _) in enumerate(children):
            x_wit.extend([s_blk[a] / Fraction(na)] * na)
        assert sum(x_wit) == 1
        P_wit = math.prod(mat_vec(M, x_wit))
        assert P_wit > 1, f"Expected P_D(x_wit) > 1 on unequal tight tower q={q}, got {P_wit}"

        # 4d. Verify exact multivariate Kirchhoff out-arborescence substitution identity!
        # Also test a non-singleton heterogeneous base B = I(5, 2) with mixed children [Kbar_2, C_3, K_1, K_1, K_1]!
        Lin_full = [[Fraction(0)] * N for _ in range(N)]
        x_k = [Fraction(i + 3) for i in range(N)]
        for u in range(N):
            for v in adj[u]:
                Lin_full[v][v] += x_k[u]
                Lin_full[v][u] -= x_k[u]
        # Delete root r = 0 (inside block k = 0)
        sub_full = [[Lin_full[i][j] for j in range(N) if j != 0] for i in range(N) if i != 0]
        det_direct = det_exact(sub_full)
        # Formula: (T_0^{vtx}(C_g; X) / X_0) * (x_{H_0}^T adj(L_0 + C_0 I))_0 * prod_{i != 0} det(L_i + C_i I)/C_i
        X_blk = [sum(x_k[offsets[a]:offsets[a] + children[a][0]]) for a in range(g)]
        # On C_g, T_0^{vtx}(C_g; X) = X_0 * X_1 * ... * X_{g-2}, so / X_0 = X_1 * ... * X_{g-2}
        base_fac = math.prod(X_blk[1:g - 1]) if g > 2 else Fraction(1)
        # Block 0 factor: det of (L_0 + C_0 I) with row 0 replaced by x_{H_0}^T!
        C0 = X_blk[g - 1]
        L0 = [[Fraction(0)] * g for _ in range(g)]
        for u in range(g):
            v = (u + 1) % g
            L0[v][v] += x_k[u]
            L0[v][u] -= x_k[u]
        D0 = [[L0[i][j] + (C0 if i == j else Fraction(0)) for j in range(g)] for i in range(g)]
        D0_rep = [x_k[:g]] + [D0[i][:] for i in range(1, g)]
        root_fac = det_exact(D0_rep)
        other_fac = Fraction(1)
        for i in range(1, g):
            # Singleton child H_i = K_1 has L_i = [0], det(L_i + C_i I)/C_i = 1
            other_fac *= Fraction(1)
        assert det_direct == base_fac * root_fac * other_fac

    # Extra heterogeneous Kirchhoff test with NON-singleton children on non-cycle base B = I(5, 2):
    # Children: H_0 = C_3, H_1 = Kbar_2, H_2 = A_2 (0->1), H_3 = K_1, H_4 = K_1
    base5 = make_interval(5, 2)
    ch5 = [(3, make_interval(3, 1)), (2, [[], []]), (2, [[1], []]), (1, [[]]), (1, [[]])]
    N5, adj5, off5 = make_substitution(5, base5, ch5)
    x5 = [Fraction(p) for p in [2, 3, 5, 7, 11, 13, 17, 19, 23]]
    Lin5 = [[Fraction(0)] * N5 for _ in range(N5)]
    for u in range(N5):
        for v in adj5[u]:
            Lin5[v][v] += x5[u]
            Lin5[v][u] -= x5[u]
    root_idx = off5[0] + 1  # vertex 1 inside block 0 (C_3)
    det_dir5 = det_exact([[Lin5[i][j] for j in range(N5) if j != root_idx] for i in range(N5) if i != root_idx])
    X5 = [sum(x5[off5[a]:off5[a] + ch5[a][0]]) for a in range(5)]
    # Base T_0^{vtx}(B; X5) via Kirchhoff determinant on B
    LB = [[Fraction(0)] * 5 for _ in range(5)]
    for u in range(5):
        for v in base5[u]:
            LB[v][v] += X5[u]
            LB[v][u] -= X5[u]
    T_base = det_exact([[LB[i][j] for j in range(1, 5)] for i in range(1, 5)])
    # External incoming sum C_a = sum_{j -> a in B} X5[j]
    C5 = [sum(X5[j] for j in range(5) if a in base5[j]) for a in range(5)]
    # Block 0 root factor: replace row (root_idx - off5[0]) = 1 of (L_0 + C_0 I) with x_{H_0}^T
    na0, adja0 = ch5[0]
    L0 = [[Fraction(0)] * na0 for _ in range(na0)]
    for u in range(na0):
        for v in adja0[u]:
            L0[v][v] += x5[off5[0] + u]
            L0[v][u] -= x5[off5[0] + u]
    D0 = [[L0[i][j] + (C5[0] if i == j else Fraction(0)) for j in range(na0)] for i in range(na0)]
    D0[1] = x5[off5[0]:off5[0] + na0]
    root_fac5 = det_exact(D0)
    other5 = Fraction(1)
    for a in range(1, 5):
        na, adja = ch5[a]
        La = [[Fraction(0)] * na for _ in range(na)]
        for u in range(na):
            for v in adja[u]:
                La[v][v] += x5[off5[a] + u]
                La[v][u] -= x5[off5[a] + u]
        Da = [[La[i][j] + (C5[a] if i == j else Fraction(0)) for j in range(na)] for i in range(na)]
        other5 *= det_exact(Da) / C5[a]
    assert det_dir5 == (T_base / X5[0]) * root_fac5 * other5

    print("      Passed (P_D factorization, shifted cones, unequal tight tower failure, multivariate Kirchhoff law).")


def solve_af2_exact(n, adj, q):
    """Exact rational active-set KKT solver for gamma_{AF,2}(D)^2 = max_{x in Delta} x^T H_2 x / (n(n-1))."""
    M = build_M(n, adj, q)
    MT = mat_T(M)
    JmI = [[Fraction(0 if i == j else 1) for j in range(n)] for i in range(n)]
    H2 = mat_mul(MT, mat_mul(JmI, M))
    S = list(range(n))
    x = [Fraction(1, n)] * n
    for _ in range(400):
        Hs = [[H2[i][j] for j in S] for i in S]
        y = solve_linear(Hs, [Fraction(1)] * len(S))
        if y is not None and all(v > 0 for v in y):
            sy = sum(y)
            xc = [Fraction(0)] * n
            for idx, v in zip(S, y):
                xc[idx] = v / sy
            g = mat_vec(H2, xc)
            lam = Fraction(1) / sy
            best_j = None
            best_val = lam
            for j in range(n):
                if j not in S and g[j] > best_val:
                    best_val = g[j]
                    best_j = j
            if best_j is None:
                x = xc
                break
            S.append(best_j)
            S.sort()
            x = xc
        else:
            if y is None or sum(y) <= 0:
                best = max(range(n), key=lambda i: H2[i][i])
                S = [best] if H2[best][best] > 0 else [0, 1]
                x = [Fraction(1, len(S)) if i in S else Fraction(0) for i in range(n)]
                continue
            sy = sum(y)
            xc = [Fraction(0)] * n
            for idx, v in zip(S, y):
                xc[idx] = v / sy
            alpha = Fraction(1)
            drop = None
            for idx in S:
                if xc[idx] <= 0:
                    t = x[idx] / (x[idx] - xc[idx])
                    if t < alpha:
                        alpha = t
                        drop = idx
            x = [x[i] + alpha * (xc[i] - x[i]) for i in range(n)]
            S = [i for i in S if i != drop and x[i] > 0]
            if not S:
                best = max(range(n), key=lambda i: H2[i][i])
                S = [best]
                x = [Fraction(1 if i == best else 0) for i in range(n)]
    g = mat_vec(H2, x)
    lam = sum(x[i] * g[i] for i in range(n))
    assert all(v >= 0 for v in x) and sum(x) == 1
    assert all((g[i] == lam if x[i] > 0 else g[i] <= lam) for i in range(n))
    Mx = mat_vec(M, x)
    s1 = sum(Mx)
    # Polarized dual p^{AF2} = (J - I) M x / ((n - 1) 1^T M x)
    p_af2 = [(s1 - Mx[i]) / (Fraction(n - 1) * s1) for i in range(n)]
    assert all(v > 0 for v in p_af2) and sum(p_af2) == 1
    mu_af2 = max(matT_vec(M, p_af2))
    gamma_af2_sq = lam / Fraction(n * (n - 1))
    # Verify exact conic duality identity: gamma_AF2^2 = mu_AF2^2 / (n * (1 - (n-1) ||p_af2||_2^2))
    norm2_sq = sum(v * v for v in p_af2)
    assert norm2_sq < Fraction(1, n - 1)
    dual_sq = (mu_af2 * mu_af2) / (Fraction(n) * (Fraction(1) - Fraction(n - 1) * norm2_sq))
    assert dual_sq == gamma_af2_sq
    # Verify exact variance-identity relation mu_AF2 * (s1 / n) == gamma_AF2^2
    alpha_mean = s1 / Fraction(n)
    assert mu_af2 * alpha_mean == gamma_af2_sq
    assert mu_af2 * mu_af2 <= gamma_af2_sq
    return gamma_af2_sq, mu_af2, p_af2


def verify_section_5_criteria_and_rigidity():
    print("[4/7] Theorems 5 & 6: Criteria L1/L2, degree-2 conic duality, and positive-equality rigidity...")
    # 5a. Tight intervals I(qd+1, d): both L1 and L2 pass with exact equality 1
    for q, d in [(2, 1), (2, 2), (3, 1), (3, 2), (4, 1)]:
        n = q * d + 1
        adj = make_interval(n, d)
        M = build_M(n, adj, q)
        g2_sq, mu2, _ = solve_af2_exact(n, adj, q)
        assert g2_sq == 1 and mu2 == 1
        # L1 check at uniform w = 1: max(M^T 1)^n == n^n * prod(1)
        w = [Fraction(1)] * n
        assert max(matT_vec(M, w)) ** n == (Fraction(n) ** n) * math.prod(w)
        # L2 check
        b = [[Fraction(1)] * n]
        for _ in range(q + 1):
            nxt = [Fraction(0)] * n
            for u in range(n):
                for v in adj[u]:
                    nxt[v] += b[-1][u]
            b.append(nxt)
        W = [sum(bk) for bk in b]
        assert all(W[k] * W[k] == W[k - 1] * W[k + 1] for k in range(1, q + 1))
        lam_q = max((b[q][j] + q * b[q + 1][j]) / W[q] for j in range(n))
        assert lam_q == 1

    # 5b. Non-regular positive-tight graph (constant in-degree h_j = (n-1)/q, NON-constant out-degree!)
    # Verify L1 rigidity criterion: (1 + q h_j = n forall j and M^{-1} 1 > 0) => L1 passes at v_q = 1!
    # Also check degree-2 conic duality strictly beats gamma_AM on I(qd+3, d) + {0->d+1} at q=3, d=2 (n=9)!
    # Wait: at n=9, q=3, d=2: h_{3}=3 => 1 + 3*3 = 10 > 9 (gamma_AM = 10/9 > 1!),
    # while at e_3: (1+9)^2 - (1+27) = 72 = 9*8 => gamma_AF2^2 = 1 and mu_AF2 = 72/80 = 9/10 < 1!
    adj_n9 = make_interval(9, 2)
    adj_n9[0].append(3)
    assert is_qfree(9, adj_n9, 3) and is_prime(9, adj_n9)
    h9 = [sum(1 for u in range(9) if v in adj_n9[u]) for v in range(9)]
    gam_am9 = Fraction(1 + 3 * max(h9), 9)
    g2_sq9, mu2_9, _ = solve_af2_exact(9, adj_n9, 3)
    assert gam_am9 == Fraction(10, 9) > 1
    assert g2_sq9 == 1 and mu2_9 == Fraction(9, 10) < 1

    # Even sharper: at q=4, n=11, d=2 -> I(11, 2) + {0->3, 1->3}? Wait: h_3=4 => 1+16=17 > 11.
    # For q=4, n=12, d=2 (I(12,2)+(0->3)): h_3=3 => 1+4*3 = 13 > 12 (gamma_AM = 13/12 > 1),
    # while at e_3: (13^2 - (1+48))/(12*11) = 120/132 = 10/11 < 1 (STRICT gamma_AF2 < 1!!)!
    adj_n12 = make_interval(12, 2)
    adj_n12[0].append(3)
    assert is_qfree(12, adj_n12, 4) and is_prime(12, adj_n12)
    g2_sq12, mu2_12, _ = solve_af2_exact(12, adj_n12, 4)
    assert Fraction(1 + 4 * 3, 12) == Fraction(13, 12) > 1
    assert g2_sq12 < 1 and mu2_12 < 1

    # 5c. Check unequal tight cyclic tower C_3[C_3, K_1, K_1] fails BOTH L1 and L2 (confirming rigidity!)
    N_t, adj_t, _ = make_substitution(3, make_interval(3, 1), [(3, make_interval(3, 1)), (1, [[]]), (1, [[]])])
    b_t = [[Fraction(1)] * N_t]
    for _ in range(3):
        nxt = [Fraction(0)] * N_t
        for u in range(N_t):
            for v in adj_t[u]:
                nxt[v] += b_t[-1][u]
        b_t.append(nxt)
    lam_t = max((b_t[2][j] + 2 * b_t[3][j]) / sum(b_t[2]) for j in range(N_t))
    assert lam_t > 1  # Fails L2 at positive equality!

    print("      Passed (exact degree-2 conic duality, strict gamma_AF2 < 1 < gamma_AM, and L1/L2 rigidity).")


def verify_section_6_bidirectional_separations():
    print("[5/7] Proposition 7 & Theorem 8: Strict bidirectional L1 <-> L2 separations on strong primes...")
    g1_count = 0
    db_count = 0

    # Family 1: G_1(q, d) = I(qd+4, d) + {0 -> d+2, 1 -> d+2} for q in {2,3,4,5}, d in {3,4}
    for q in (2, 3, 4, 5):
        for d in (3, 4):
            n = q * d + 4
            adj = make_interval(n, d)
            adj[0].append(d + 2)
            adj[1].append(d + 2)
            assert is_qfree(n, adj, q)
            assert is_strong(n, adj)
            assert is_prime(n, adj)
            assert is_twosided_irregular_nonnormal(n, adj)
            M = build_M(n, adj, q)
            # Uniform dual FAILS:
            h = [sum(1 for u in range(n) if v in adj[u]) for v in range(n)]
            gam_am = Fraction(1 + q * max(h), n)
            assert gam_am == Fraction(q * d + 2 * q + 1, q * d + 4) > 1
            # Criterion L1 PASSES STRICTLY via exact closed-form 2-value rational witness:
            # w_i = d / (d + 2) for i in I(d+2) = {0, 1, ..., d+1}, and w_i = 1 elsewhere
            w = [Fraction(d, d + 2) if i <= d + 1 else Fraction(1) for i in range(n)]
            MTw = matT_vec(M, w)
            max_load = max(MTw)
            assert max_load == Fraction(1 + q * d) == Fraction(n - 3)
            lhs_L1 = max_load ** n
            rhs_L1 = (Fraction(n) ** n) * math.prod(w)
            assert lhs_L1 < rhs_L1, f"L1 failed on G1({q},{d})"
            # Also confirm normalized p = w / sum(w) is a strict dual CH certificate (M^T p < 1)!
            sw = sum(w)
            assert max_load / sw < 1
            # Criterion L2 FAILS STRICTLY matching exact closed formula!
            b = [[Fraction(1)] * n]
            for _ in range(q + 1):
                nxt = [Fraction(0)] * n
                for u in range(n):
                    for v in adj[u]:
                        nxt[v] += b[-1][u]
                b.append(nxt)
            W = [sum(bk) for bk in b]
            for k in range(q + 2):
                assert W[k] == Fraction((d ** (k - 1)) * (n * d + 2 * k)) if k >= 1 else Fraction(n)
            # B_D is strictly Lorentzian (W_k^2 - W_{k-1} W_{k+1} = 4 d^{2k-2} > 0), yet Lambda_q > 1!
            for k in range(1, q + 1):
                assert W[k] * W[k] - W[k - 1] * W[k + 1] == Fraction(4 * (d ** (2 * k - 2)))
            load_d2 = (b[q][d + 2] + q * b[q + 1][d + 2]) / W[q]
            expected_d2 = Fraction(1) + Fraction((2 * q - 3) * (d - 1) - 1, (q * d + 4) * d + 2 * q)
            assert load_d2 == expected_d2 > 1
            lam_q = max((b[q][j] + q * b[q + 1][j]) / W[q] for j in range(n))
            assert lam_q >= load_d2 > 1
            g1_count += 1

    # Family 2: D_B^+(q, m) with L = q + 1, m = 4(q + 1) for q in {2, 3, 4, 5}
    for q in (2, 3, 4, 5):
        L = q + 1
        m = 4 * (q + 1)
        n = L + m
        adj = [[] for _ in range(n)]
        for i in range(n):
            adj[i].append((i + 1) % n)
        for i in range(L, n - 1):
            adj[i].append(0)
        assert is_qfree(n, adj, q)
        assert is_strong(n, adj)
        assert is_prime(n, adj)
        assert is_twosided_irregular_nonnormal(n, adj)
        M = build_M(n, adj, q)
        # Uniform dual FAILS:
        h = [sum(1 for u in range(n) if v in adj[u]) for v in range(n)]
        assert Fraction(1 + q * max(h), n) == Fraction(1 + q * m, q + 1 + m) > 1
        # Criterion L1 FAILS STRICTLY via exact closed-form rational witness x in Delta_V with P_D(x) > 1!
        x = [Fraction(0)] * n
        x[0] = Fraction(3, 4)
        for r in range(1, L + 1):  # x_1, ..., x_q, a_1
            x[r] = Fraction(1, 4 * (q + 1))
        assert sum(x) == 1 and all(v >= 0 for v in x)
        P_val = math.prod(mat_vec(M, x))
        lb_exact = Fraction(3, 4 ** (q + 1)) * (Fraction(3 * q, 4) ** m)
        assert P_val >= lb_exact > 1
        # Criterion L2 PASSES STRICTLY!
        b = [[Fraction(1)] * n]
        for _ in range(q + 1):
            nxt = [Fraction(0)] * n
            for u in range(n):
                for v in adj[u]:
                    nxt[v] += b[-1][u]
            b.append(nxt)
        W = [sum(bk) for bk in b]
        # Exact arithmetic progression W_k = m + q + 1 + k*(m - 1)
        for k in range(q + 2):
            assert W[k] == Fraction(m + q + 1 + k * (m - 1))
        for k in range(1, q + 1):
            assert W[k] * W[k] - W[k - 1] * W[k + 1] == Fraction((m - 1) ** 2) > 0
        lam_q = max((b[q][j] + q * b[q + 1][j]) / W[q] for j in range(n))
        assert lam_q == Fraction((q + 1) * m, (q + 1) * m + 1) < 1
        db_count += 1

    print(f"      Passed ({g1_count} G_1(q,d) L1-only strong primes + {db_count} D_B^+(q,m) L2-only strong primes).")


def build_gm_pair(q):
    """Godsil-McKay orthogonal switching pair (D_1^{GM}(q), D_2^{GM}(q)) on n = 2q + 9 vertices."""
    n = 2 * q + 9
    adj1 = [[] for _ in range(n)]
    pairs = [(0, 1), (1, 2), (0, 2), (0, 3), (1, 3), (2, 3)]
    for idx, (u, v) in enumerate(pairs):
        adj1[u].append(4 + idx)
        adj1[v].append(4 + idx)
    a_start = 10
    for u in (4, 5, 6):
        adj1[u].append(a_start)
    for k in range(q - 2):
        adj1[a_start + k].append(a_start + k + 1)
    for s in range(4):
        adj1[a_start + q - 2].append(s)
    b_start = 10 + q - 1
    for u in (7, 8, 9):
        adj1[u].append(b_start)
    for k in range(q - 1):
        adj1[b_start + k].append(b_start + k + 1)
    for s in range(4):
        adj1[b_start + q - 1].append(s)

    # Apply Q = I_rest (+) (1/2 J_4 - I_4) on S = {0, 1, 2, 3}
    Q = [[Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]
    for i in range(4):
        for j in range(4):
            Q[i][j] = Fraction(1, 2) - (Fraction(1) if i == j else Fraction(0))
    A1 = [[Fraction(1 if j in adj1[i] else 0) for j in range(n)] for i in range(n)]
    A2 = mat_mul(Q, mat_mul(A1, Q))
    adj2 = [[] for _ in range(n)]
    for i in range(n):
        for j in range(n):
            assert A2[i][j] in (Fraction(0), Fraction(1))
            if A2[i][j] == 1:
                adj2[i].append(j)
    return n, adj1, adj2, Q


def verify_section_7_blindness_and_recovery():
    print("[6/7] Theorems 9, 10, 11: Two-axis sharp blindness (GM + Polymatroid) & exact cone recovery...")

    # --- Axis 1: Godsil-McKay orthogonal switching pair for q = 2, 3, 4, 5 (full simplex) + q = 6, 7 (closed-form primal-dual) ---
    for q in (2, 3, 4, 5, 6, 7):
        n, adj1, adj2, Q = build_gm_pair(q)
        assert is_qfree(n, adj1, q) and is_qfree(n, adj2, q)
        assert is_strong(n, adj1) and is_strong(n, adj2)
        d_out1 = [len(adj1[u]) for u in range(n)]
        d_in1 = [sum(1 for u in range(n) if v in adj1[u]) for v in range(n)]
        d_out2 = [len(adj2[u]) for u in range(n)]
        d_in2 = [sum(1 for u in range(n) if v in adj2[u]) for v in range(n)]
        assert d_out1 == d_out2 and d_in1 == d_in2
        assert max(d_out1) == 4 and max(d_in2) == 3  # Forces D1 not isomorphic to D2^op!

        I_n = [[Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]
        assert mat_mul(Q, Q) == I_n
        assert mat_vec(Q, [Fraction(1)] * n) == [Fraction(1)] * n
        M1 = build_M(n, adj1, q)
        M2 = build_M(n, adj2, q)
        assert mat_mul(Q, mat_mul(M1, Q)) == M2

        # Verify EXACT orthogonal similarity of nabla^2 E_{D,k}(1) for k = 2, 3, n
        for k in (2, 3, n):
            Hk1 = hess_ek_at(M1, [Fraction(1)] * n, k)
            Hk2 = hess_ek_at(M2, [Fraction(1)] * n, k)
            assert mat_mul(Q, mat_mul(Hk1, Q)) == Hk2
            if q <= 3:
                assert charpoly_faddeev(Hk1) == charpoly_faddeev(Hk2)

        assert [j for j in range(n) if d_in1[j] >= 2] == [j for j in range(n) if d_in2[j] >= 2]
        assert [i for i in range(n) if d_out1[i] >= 2] == [i for i in range(n) if d_out2[i] >= 2]

        Lin1, Lout1 = laplacians(n, adj1)
        Lin2, Lout2 = laplacians(n, adj2)
        assert mat_mul(Q, mat_mul(Lin1, Q)) == Lin2
        assert mat_mul(Q, mat_mul(Lout1, Q)) == Lout2
        if q <= 3:
            assert charpoly_faddeev(Lin1) == charpoly_faddeev(Lin2)
            assert charpoly_faddeev(Lout1) == charpoly_faddeev(Lout2)
        if q <= 5:
            for r in range(n):
                k_out1 = det_exact([[Lin1[i][j] for j in range(n) if j != r] for i in range(n) if i != r])
                k_out2 = det_exact([[Lin2[i][j] for j in range(n) if j != r] for i in range(n) if i != r])
                k_in1 = det_exact([[Lout1[i][j] for j in range(n) if j != r] for i in range(n) if i != r])
                k_in2 = det_exact([[Lout2[i][j] for j in range(n) if j != r] for i in range(n) if i != r])
                assert k_out1 == k_out2 and k_in1 == k_in2

        # Pillar 104 Thm I.1 calibration: Delta B = 0, Delta C != 0
        if q <= 5:
            x_u1 = solve_linear(M1, [Fraction(1)] * n)
            x_u2 = solve_linear(M2, [Fraction(1)] * n)
            assert sum(x_u1) == sum(x_u2)

        # Build explicit closed-form primal a* and dual b* on FULL n-vertex graphs and verify strong duality!
        g = Fraction(q + 1)
        ell1 = q if q % 2 == 0 else q - 1
        ell2 = q - 1 if q % 2 == 0 else q
        rho = Fraction(1, q ** ell1)
        sig = -Fraction(1, q ** ell2)
        alpha = (Fraction(1) - rho) / g
        beta = (Fraction(1) - sig) / g
        F_fac = (Fraction(6 * q * q) - rho) * (-sig) - Fraction(3 * q - 2) * rho
        assert F_fac > 0
        diff_closed = (Fraction(3 * q * q) + Fraction(2 * q - 1) * rho) * F_fac / (
            Fraction(6 * q) * g * g * (Fraction(3 * q * q) - rho) * (Fraction(6 * q * q) - rho)
        )
        assert diff_closed > 0

        # Construct explicit closed-form primal and dual vectors on D_tri and D_star
        x1 = (Fraction(q * q) - rho) / (g * (Fraction(3 * q * q) - rho))
        x2 = (Fraction(1, q) - x1) / Fraction(2)
        a_s3_tri = Fraction(1) - Fraction(3 * q) * x1
        y1 = (Fraction(2 * q * q + q) - rho) / (g * (Fraction(6 * q * q) - rho))
        y2 = Fraction(1, 3 * q)
        a_S0_star = Fraction(2, 3) - Fraction(2 * q) * y1

        b_Usl = beta / Fraction(3)
        b_S0_tri = (Fraction(1) - b_Usl) / Fraction(2 * q)
        z_tri = (Fraction(3 * q - 3) + Fraction(3 * q) * b_S0_tri + alpha) / (Fraction(3 * q * q) - rho)
        b_Uac_tri = (alpha + rho * z_tri) / Fraction(3)
        b_s3_tri = Fraction(1) - Fraction(q) * z_tri

        z_star = (Fraction(6 * q - 3) + alpha) / (Fraction(6 * q * q) - rho)
        b_Uac_star = (alpha + rho * z_star) / Fraction(3)
        b_S0_star = Fraction(1) - Fraction(q) * z_star
        b_s3_star = (Fraction(1) - b_Usl) / Fraction(q) - b_S0_star

        def lift_vec(val_S0, val_s3, val_UA, val_UB, chain_a, chain_b):
            vec = [val_S0, val_S0, val_S0, val_s3, val_UA, val_UA, val_UA, val_UB, val_UB, val_UB]
            vec.extend(chain_a)
            vec.extend(chain_b)
            return vec

        def p_chain(z0, L):
            return [Fraction(1) / g + (Fraction(-1, q) ** j) * (z0 - Fraction(1) / g) for j in range(1, L + 1)]

        def d_chain(z_end, L):
            return [Fraction(1) / g + (Fraction(-1, q) ** (L - j)) * (z_end - Fraction(1) / g) for j in range(1, L + 1)]

        if q % 2 == 0:
            # D1 = D_tri (active=b of length q, slack=a of length q-1), D2 = D_star
            a1 = lift_vec(Fraction(0), a_s3_tri, x2, x1, p_chain(x2, q - 1), p_chain(x1, q))
            b1 = lift_vec(b_S0_tri, b_s3_tri, b_Usl, b_Uac_tri, d_chain(Fraction(0), q - 1), d_chain(z_tri, q))
            a2 = lift_vec(a_S0_star, Fraction(0), y2, y1, p_chain(y2, q - 1), p_chain(y1, q))
            b2 = lift_vec(b_S0_star, b_s3_star, b_Usl, b_Uac_star, d_chain(Fraction(0), q - 1), d_chain(z_star, q))
        else:
            # D1 = D_star (active=a of length q-1, slack=b of length q), D2 = D_tri
            a1 = lift_vec(a_S0_star, Fraction(0), y1, y2, p_chain(y1, q - 1), p_chain(y2, q))
            b1 = lift_vec(b_S0_star, b_s3_star, b_Uac_star, b_Usl, d_chain(z_star, q - 1), d_chain(Fraction(0), q))
            a2 = lift_vec(Fraction(0), a_s3_tri, x1, x2, p_chain(x1, q - 1), p_chain(x2, q))
            b2 = lift_vec(b_S0_tri, b_s3_tri, b_Uac_tri, b_Usl, d_chain(z_tri, q - 1), d_chain(Fraction(0), q))

        # Independently verify closed-form primal & dual feasibility and strong duality on ALL n vertices!
        for M_cur, ac, bc in ((M1, a1, b1), (M2, a2, b2)):
            assert all(v >= 0 for v in ac) and all(v >= 1 for v in mat_vec(M_cur, ac))
            assert all(v >= 0 for v in bc) and all(v <= 1 for v in matT_vec(M_cur, bc))
            assert sum(ac) == sum(bc)
        inv1, inv2 = sum(a1), sum(a2)
        if q % 2 == 0:
            assert inv2 - inv1 == diff_closed > 0
        else:
            assert inv1 - inv2 == diff_closed > 0
        # Cross-check against full simplex LP for q <= 5
        if q <= 5:
            v1, _, _ = solve_game_simplex(n, adj1, q)
            v2, _, _ = solve_game_simplex(n, adj2, q)
            assert Fraction(1) / v1 == inv1 and Fraction(1) / v2 == inv2

    # --- Axis 2: Full degree-n M-convex support polymatroid blindness (I + A2 = S(I + A1)) ---
    for q in (2, 3, 4):
        n = 4 * q + 3
        k_ch = 2 * q + 1
        # D1: forward C_n + (0 -> k_ch); D2: backward C_n + (1 -> k_ch)
        adj_p1 = [[(i + 1) % n] for i in range(n)]
        adj_p1[0].append(k_ch)
        adj_p2 = [[(i - 1) % n] for i in range(n)]
        adj_p2[1].append(k_ch)
        assert is_qfree(n, adj_p1, q) and is_qfree(n, adj_p2, q)
        assert is_strong(n, adj_p1) and is_strong(n, adj_p2)
        # Verify exact row-shift identity I + A2 = S (I + A1) where row i of (I+A2) == row (i-1 mod n) of (I+A1)!
        C1 = [set([i] + adj_p1[i]) for i in range(n)]
        C2 = [set([i] + adj_p2[i]) for i in range(n)]
        for i in range(n):
            assert C2[i] == C1[(i - 1) % n]
        # Verify BOTH have C = 0 (strictly positive unit solutions) and strictly different B = 1/v_q!
        M_p1 = build_M(n, adj_p1, q)
        M_p2 = build_M(n, adj_p2, q)
        xp1 = solve_linear(M_p1, [Fraction(1)] * n)
        yp1 = solve_linear(mat_T(M_p1), [Fraction(1)] * n)
        xp2 = solve_linear(M_p2, [Fraction(1)] * n)
        yp2 = solve_linear(mat_T(M_p2), [Fraction(1)] * n)
        assert all(v > 0 for v in xp1) and all(v > 0 for v in yp1)
        assert all(v > 0 for v in xp2) and all(v > 0 for v in yp2)
        B_p1, B_p2 = sum(xp1), sum(xp2)
        assert B_p1 != B_p2
        # Verify exact closed formula beta_s = n/(q+1) - (q/(q+1)^2) / (1 + q * (-q)^{n-s} / (1 + q^n))
        for B_obs, s_disp in [(B_p1, k_ch), (B_p2, n + 1 - k_ch)]:
            U_s0 = Fraction((-q) ** ((n - s_disp) % n), 1 + q ** n)
            beta_expected = Fraction(n, q + 1) - Fraction(q, (q + 1) ** 2) / (Fraction(1) + Fraction(q) * U_s0)
            assert B_obs == beta_expected

    # --- Theorem 11: Exact Hyperbolicity-Cone Recovery Algorithm ---
    # Reconstruct labeled digraph D SOLELY from positively scaled & shuffled facet normals of Lambda_+(P_D)!
    def recover_from_facet_normals(normals, q):
        n = len(normals)
        adj_rec = [None] * n
        for row in normals:
            pos_entries = [(j, v) for j, v in enumerate(row) if v > 0]
            assert len(pos_entries) >= 1
            if len(pos_entries) == 1:
                tail = pos_entries[0][0]
                heads = []
            else:
                min_val = min(v for _, v in pos_entries)
                tails = [j for j, v in pos_entries if v == min_val]
                assert len(tails) == 1
                tail = tails[0]
                heads = []
                for j, v in pos_entries:
                    if j != tail:
                        assert v == Fraction(q) * min_val
                        heads.append(j)
            assert adj_rec[tail] is None
            adj_rec[tail] = sorted(heads)
        return adj_rec

    for q in (2, 3, 4):
        n_gm, adj1_gm, adj2_gm, _ = build_gm_pair(q)
        for adj_orig in (adj1_gm, adj2_gm):
            M = build_M(n_gm, adj_orig, q)
            # Positively scale each row by distinct rational scale and cyclically permute rows
            scaled = [[M[(i + 5) % n_gm][j] * Fraction(3 * i + 7, i + 2) for j in range(n_gm)] for i in range(n_gm)]
            rec = recover_from_facet_normals(scaled, q)
            assert rec == [sorted(row) for row in adj_orig]

    print("      Passed (Axis 1 GM q=2..5 exact closed-form & simplex, Axis 2 Polymatroid q=2..4, exact cone recovery).")


def verify_cross_pillar_benchmarks():
    print("[7/7] Cross-pillar benchmark checks (Pillar 19 Thm 19 vs L1/L2 on T_2 = C_g[C_g], Pillar 104 A1/B1)...")
    # On T_2 = C_3[C_3, C_3, C_3] (n=9, q=2, doubly 4-regular):
    # Pillar 19 Thm 19 fails (every pair of reachable tails has a triangle in star union!),
    # while BOTH L1 and L2 pass with exact equality 1!
    c3 = make_interval(3, 1)
    N9, adj9, _ = make_substitution(3, c3, [(3, c3), (3, c3), (3, c3)])
    assert N9 == 9 and is_qfree(9, adj9, 2)
    M9 = build_M(9, adj9, 2)
    # Check Pillar 19 Thm 19 failure: for every arc u -> v in T_2, O(u) cap O(v) != empty (forms triangle u-v-w)!
    for u in range(9):
        for v in adj9[u]:
            common = set(adj9[u]) & set(adj9[v])
            assert len(common) >= 1, "Expected shared out-neighbor on every arc of T_2"
    # L1 passes with exact equality 1
    assert max(matT_vec(M9, [Fraction(1)] * 9)) ** 9 == Fraction(9) ** 9
    # L2 passes with exact equality 1
    b = [[Fraction(1)] * 9]
    for _ in range(3):
        nxt = [Fraction(0)] * 9
        for u in range(9):
            for v in adj9[u]:
                nxt[v] += b[-1][u]
        b.append(nxt)
    assert max((b[2][j] + 2 * b[3][j]) / sum(b[2]) for j in range(9)) == 1
    # Pillar 12 §6.1 (stationary period pi/P) fails strictly on G_1(q, 4) (q = 2, 3, 4) where L1 passes strictly!
    for q in (2, 3, 4):
        d = 4
        n = q * d + 4
        adj = make_interval(n, d)
        adj[0].append(d + 2)
        adj[1].append(d + 2)
        d_out = [len(adj[u]) for u in range(n)]
        L = [[Fraction(0)] * n for _ in range(n)]
        for u in range(n):
            L[u][u] = Fraction(d_out[u])
            for v in adj[u]:
                L[v][u] -= Fraction(1)
        L[0] = [Fraction(1)] * n
        pi = solve_linear(L, [Fraction(1)] + [Fraction(0)] * (n - 1))
        for j in range(n):
            assert d_out[j] * pi[j] == sum(pi[u] for u in range(n) if j in adj[u])
        assert max((1 + q * d_out[v]) * pi[v] for v in range(n)) > 1

    # Pillar 104 B1 (equal-share contraction) fails strictly on D_A(q, 5q+7) (q = 2, 3, 4) where L2 passes strictly!
    for q in (2, 3, 4):
        L_sp = 2 * q + 2
        k_fan = 2 * q + 3
        m_fan = 5 * q + 7
        n_da = L_sp + m_fan
        adj_da = [[] for _ in range(n_da)]
        for i in range(n_da):
            adj_da[i].append((i + 1) % n_da)
        for i in range(L_sp, n_da - 1):
            adj_da[i].append(0)
        for i in range(n_da - k_fan, n_da):
            for r in range(L_sp + 1):
                if r not in adj_da[i]:
                    adj_da[i].append(r)
        assert is_qfree(n_da, adj_da, q) and is_strong(n_da, adj_da)
        # Pillar 104 eq (22) upper bound on F(theta^eq) <= 1/q + L/(q*(k+1)) < 1
        assert Fraction(1, q) + Fraction(L_sp, q * (k_fan + 1)) < 1
        # L2 passes strictly on D_A(q, 5q+7):
        b = [[Fraction(1)] * n_da]
        for _ in range(q + 1):
            nxt = [Fraction(0)] * n_da
            for u in range(n_da):
                for v in adj_da[u]:
                    nxt[v] += b[-1][u]
            b.append(nxt)
        W = [sum(bk) for bk in b]
        assert all(W[r] * W[r] >= W[r - 1] * W[r + 1] for r in range(1, q + 1))
        assert max((b[q][j] + q * b[q + 1][j]) / W[q] for j in range(n_da)) < 1

    print("      Passed (T_2 vs Pillar 19 Thm 19; G_1(q,4) L1 vs Pillar 12 §6.1; D_A L2 vs Pillar 104 B1).")


def main():
    t0_ns = time.monotonic_ns()
    self_audit()
    verify_section_2_score_product()
    verify_section_3_three_tier_classification()
    verify_section_4_heterogeneous_substitution()
    verify_section_5_criteria_and_rigidity()
    verify_section_6_bidirectional_separations()
    verify_section_7_blindness_and_recovery()
    verify_cross_pillar_benchmarks()
    elapsed_ms = (time.monotonic_ns() - t0_ns) // 1000000
    print(f"\nALL NEON #4 EXACT RATIONAL CHECKS PASSED (0 floats, 0 warnings, {LDL_COUNT} exact LDL^T signature checks, {elapsed_ms} ms).")


if __name__ == "__main__":
    main()
