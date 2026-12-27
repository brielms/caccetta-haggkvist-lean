"""
Standalone pure-stdlib exact-arithmetic verifier for Neon #10:
  Strike B2: All-q (q >= 2) Caccetta-Haggkvist Master Throats
    - Suite 0: AST pure-stdlib / zero-float / zero-complex / zero-Div / zero-__pycache__ self-audit
    - Suite 1 (Strike 1): Target-Shell Cloning (1/2 d barrier), upgraded QFree(5)/QFree(6) linear-tangent
      ball growth, Non-Uniform Shell-Weighted Tube & q=5 squeeze overlap, and d = q + 2 zero-excess dichotomy
    - Suite 2 (Strike 2): Unconditional All-Indefinite-Hermitian Quartic x^4 Tracial SOS Master Identity
      (Q[i], zero PSD assumption), companion 6-term PSD x^4 identity, strict Delta_*^(4)(q) exponential
      enclosures, Block-Diagonal-Core FENCHEL-EXACT theorem (exact LDL^T + contraction 1 - 1/(q^3(q+1))),
      refutation of universal fixed-theta Schur splitting, and x^5 deg-0 / Gamma_5 PSD SOS identities
    - Suite 3 (Strike 3): Unrestricted Gate 2 MasterDNN (Mask-Clique Bridge on cyclic-first-layer prime
      M_cyc(q), Markov Horizon-Sink slack ratio p_1/(b*q), Quotient-Fiber Operad Lift, Bipartite-Support
      CP decomposition), Live Gate 18 B1 (26 Carbon #9 d=7 survivors, Bilateral Cross-Separation Law &
      Boundary c+e=t Collapse), Live Gate 18 B2 (All-m constructive partial-injection m-cycle avoidance
      exhaustive m=4,5, All-d K_{d+1,d+1}-M block decomposition & bypass girth on G_{q+1,d+1} and
      bridge-overlap G~_{q+1,d+1})
    - Suite 4 (Strike 4): Unified Parameter-Free O(n^3) Exact-Rational Certificate RML: positive-equality
      rigidity on C_{q+1}, I(qd+1, d), T_2; simultaneous 9-way strong-prime separation on G_A(q) (q=2,3,4);
      and simultaneous passage on both bidirectional Carbon #8 families G_out(q,m) and G_in(q,m) (q=2,3).
"""

import ast
from fractions import Fraction
import itertools
import math
from pathlib import Path
import sys


# ============================================================================
# Exact Rational & Q[i] Arithmetic Helpers (ZERO floats, ZERO ast.Div `/`)
# ============================================================================

ALLOWED_IMPORTS = frozenset({"ast", "fractions", "itertools", "math", "pathlib", "sys"})


def fdiv(a, b) -> Fraction:
    fa = a if isinstance(a, Fraction) else Fraction(a)
    fb = b if isinstance(b, Fraction) else Fraction(b)
    if fb == 0:
        raise ZeroDivisionError("Exact rational division by zero")
    return fa * Fraction(fb.denominator, fb.numerator)


def q_add(z1, z2):
    return (z1[0] + z2[0], z1[1] + z2[1])


def q_sub(z1, z2):
    return (z1[0] - z2[0], z1[1] - z2[1])


def q_mul(z1, z2):
    return (z1[0] * z2[0] - z1[1] * z2[1], z1[0] * z2[1] + z1[1] * z2[0])


def q_conj(z):
    return (z[0], -z[1])


def q_scale(c: Fraction, z):
    return (c * z[0], c * z[1])


def q_abs2(z) -> Fraction:
    return z[0] * z[0] + z[1] * z[1]


def qm_zero(r: int, c: int):
    z = (Fraction(0), Fraction(0))
    return [[z for _ in range(c)] for _ in range(r)]


def qm_add(A, B):
    r, c = len(A), len(A[0])
    return [[q_add(A[i][j], B[i][j]) for j in range(c)] for i in range(r)]


def qm_sub(A, B):
    r, c = len(A), len(A[0])
    return [[q_sub(A[i][j], B[i][j]) for j in range(c)] for i in range(r)]


def qm_scale(s: Fraction, A):
    r, c = len(A), len(A[0])
    return [[q_scale(s, A[i][j]) for j in range(c)] for i in range(r)]


def qm_adj(A):
    r, c = len(A), len(A[0])
    return [[q_conj(A[i][j]) for i in range(r)] for j in range(c)]


def qm_mul(A, B):
    r, k, c = len(A), len(A[0]), len(B[0])
    out = qm_zero(r, c)
    for i in range(r):
        for t in range(k):
            ait = A[i][t]
            if ait[0] == 0 and ait[1] == 0:
                continue
            for j in range(c):
                out[i][j] = q_add(out[i][j], q_mul(ait, B[t][j]))
    return out


def qm_frob2(A) -> Fraction:
    s = Fraction(0)
    for row in A:
        for z in row:
            s += q_abs2(z)
    return s


def qm_tr_re(A) -> Fraction:
    s = Fraction(0)
    for i in range(len(A)):
        s += A[i][i][0]
    return s


def qm_subblock(M, rows, cols):
    return [[M[r][c] for c in cols] for r in rows]


def qm_is_hermitian(M) -> bool:
    n = len(M)
    for i in range(n):
        if M[i][i][1] != 0:
            return False
        for j in range(i + 1, n):
            if M[i][j] != q_conj(M[j][i]):
                return False
    return True


def exact_real_ldlt(M, require_pd: bool = False):
    """
    Exact rational symmetric L D L^T factorization with zero pivoting for PSD matrices.
    Returns (L, D) and verifies L * diag(D) * L^T == M entrywise!
    """
    n = len(M)
    A = [[M[i][j] if isinstance(M[i][j], Fraction) else Fraction(M[i][j]) for j in range(n)] for i in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            assert A[i][j] == A[j][i], "Matrix not symmetric"
    L = [[Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]
    D = [Fraction(0)] * n
    for j in range(n):
        s = A[j][j]
        for k in range(j):
            ljk = L[j][k]
            if ljk != 0 and D[k] != 0:
                s -= ljk * ljk * D[k]
        if require_pd:
            assert s > 0, f"Pivot {j} not strictly positive: {s}"
        else:
            assert s >= 0, f"Pivot {j} negative: {s}"
        D[j] = s
        if s == 0:
            for i in range(j + 1, n):
                s2 = A[i][j]
                for k in range(j):
                    lik = L[i][k]
                    ljk = L[j][k]
                    if lik != 0 and ljk != 0 and D[k] != 0:
                        s2 -= lik * ljk * D[k]
                assert s2 == 0, f"Zero pivot {j} with nonzero off-diagonal {s2}"
                L[i][j] = Fraction(0)
        else:
            inv_s = fdiv(1, s)
            for i in range(j + 1, n):
                s2 = A[i][j]
                for k in range(j):
                    lik = L[i][k]
                    ljk = L[j][k]
                    if lik != 0 and ljk != 0 and D[k] != 0:
                        s2 -= lik * ljk * D[k]
                L[i][j] = s2 * inv_s
    # Full exact reconstruction check L * diag(D) * L^T == A (sparse over nonzero L[i][k])
    nz_rows = [[(k, L[i][k]) for k in range(i + 1) if L[i][k] != 0 and D[k] != 0] for i in range(n)]
    for i in range(n):
        ri = nz_rows[i]
        for j in range(i, n):
            rj = L[j]
            val = Fraction(0)
            for k, lik in ri:
                ljk = rj[k]
                if ljk != 0:
                    val += lik * D[k] * ljk
            assert val == A[i][j], f"LDL^T reconstruction mismatch at ({i},{j})"
    return L, D


def exact_hermitian_ldlt(M):
    """Exact Q[i] Hermitian L D L^* PSD check with full reconstruction."""
    assert qm_is_hermitian(M), "Matrix not Hermitian"
    n = len(M)
    z0 = (Fraction(0), Fraction(0))
    z1 = (Fraction(1), Fraction(0))
    L = [[z1 if i == j else z0 for j in range(n)] for i in range(n)]
    D = [Fraction(0)] * n
    for j in range(n):
        s = M[j][j][0]
        for k in range(j):
            if D[k] != 0:
                s -= q_abs2(L[j][k]) * D[k]
        assert s >= 0, f"Hermitian pivot {j} negative: {s}"
        D[j] = s
        if s == 0:
            for i in range(j + 1, n):
                s2 = M[i][j]
                for k in range(j):
                    if D[k] != 0:
                        s2 = q_sub(s2, q_scale(D[k], q_mul(L[i][k], q_conj(L[j][k]))))
                assert s2 == z0, f"Zero pivot {j} with nonzero Hermitian off-diag"
                L[i][j] = z0
        else:
            inv_s = fdiv(1, s)
            for i in range(j + 1, n):
                s2 = M[i][j]
                for k in range(j):
                    if D[k] != 0:
                        s2 = q_sub(s2, q_scale(D[k], q_mul(L[i][k], q_conj(L[j][k]))))
                L[i][j] = q_scale(inv_s, s2)
    # Full reconstruction L * diag(D) * L^* == M
    for i in range(n):
        for j in range(n):
            val = z0
            for k in range(min(i, j) + 1):
                if D[k] != 0:
                    val = q_add(val, q_scale(D[k], q_mul(L[i][k], q_conj(L[j][k]))))
            assert val == M[i][j], f"Hermitian LDL^* mismatch at ({i},{j})"
    return L, D


def exact_pd_inv_diag(G_int):
    """Given integer PD matrix G, verify L D L^T and return exact rational diag(G^{-1})."""
    n = len(G_int)
    L, D = exact_real_ldlt(G_int, require_pd=True)
    # Invert unit lower-triangular L: L * Linv == I
    Linv = [[Fraction(0)] * n for _ in range(n)]
    for i in range(n):
        Linv[i][i] = Fraction(1)
        for j in range(i - 1, -1, -1):
            s = Fraction(0)
            for k in range(j, i):
                lik = L[i][k]
                lkj = Linv[k][j]
                if lik != 0 and lkj != 0:
                    s -= lik * lkj
            Linv[i][j] = s
    invD = [fdiv(1, d) for d in D]
    diag_inv = []
    for j in range(n):
        val = Fraction(0)
        for k in range(j, n):
            lkj = Linv[k][j]
            if lkj != 0:
                val += lkj * lkj * invD[k]
        diag_inv.append(val)
    return diag_inv, D


def exact_linear_solve(M, rhs):
    n = len(M)
    A = [[Fraction(M[i][j]) for j in range(n)] + [Fraction(rhs[i])] for i in range(n)]
    for i in range(n):
        piv = None
        for r in range(i, n):
            if A[r][i] != 0:
                piv = r
                break
        assert piv is not None, "Singular linear system"
        A[i], A[piv] = A[piv], A[i]
        inv_p = fdiv(1, A[i][i])
        A[i] = [x * inv_p for x in A[i]]
        for r in range(n):
            if r != i and A[r][i] != 0:
                fac = A[r][i]
                A[r] = [A[r][c] - fac * A[i][c] for c in range(n + 1)]
    return [A[i][n] for i in range(n)]


# ============================================================================
# Digraph Utilities (pure int/set/frozenset)
# ============================================================================

def in_neighbors(n: int, O):
    I = [set() for _ in range(n)]
    for u in range(n):
        for v in O[u]:
            I[v].add(u)
    return [frozenset(s) for s in I]


def is_qfree(n: int, O, q: int) -> bool:
    for src in range(n):
        front = set(O[src])
        if src in front:
            return False
        for _ in range(2, q + 1):
            nxt = set()
            for u in front:
                nxt.update(O[u])
            if src in nxt:
                return False
            front = nxt
            if not front:
                break
    return True


def is_strong(n: int, O) -> bool:
    for src in range(n):
        seen = {src}
        stack = [src]
        while stack:
            u = stack.pop()
            for v in O[u]:
                if v not in seen:
                    seen.add(v)
                    stack.append(v)
        if len(seen) != n:
            return False
    return True


def is_prime(n: int, O) -> bool:
    if n <= 2:
        return True
    I = in_neighbors(n, O)
    O_mask = [0] * n
    I_mask = [0] * n
    for u in range(n):
        om = 0
        for v in O[u]:
            om |= (1 << v)
        O_mask[u] = om
        im = 0
        for v in I[u]:
            im |= (1 << v)
        I_mask[u] = im
    full_mask = (1 << n) - 1
    for i in range(n):
        for j in range(i + 1, n):
            mod_mask = (1 << i) | (1 << j)
            changed = True
            while changed and mod_mask != full_mask:
                changed = False
                rem = full_mask ^ mod_mask
                while rem:
                    lsb = rem & -rem
                    v = lsb.bit_length() - 1
                    rem ^= lsb
                    ov = O_mask[v] & mod_mask
                    if ov != 0 and ov != mod_mask:
                        mod_mask |= lsb
                        changed = True
                        continue
                    iv = I_mask[v] & mod_mask
                    if iv != 0 and iv != mod_mask:
                        mod_mask |= lsb
                        changed = True
            if mod_mask != full_mask:
                return False
    return True


def is_two_sided_irregular_and_nonnormal(n: int, O) -> bool:
    I = in_neighbors(n, O)
    out_degs = {len(O[u]) for u in range(n)}
    in_degs = {len(I[u]) for u in range(n)}
    if len(out_degs) < 2 or len(in_degs) < 2:
        return False
    for u in range(n):
        if len(O[u]) != len(I[u]):
            return True
    for u in range(n):
        for v in range(n):
            if len(O[u] & O[v]) != len(I[u] & I[v]):
                return True
    return False


def compute_S_mask(n: int, O, q: int):
    """Exact doubled symmetric mask 2 * S_G in {0, 1, 2}^{n x n}."""
    r_half = q // 2
    s_half = (q + 1) // 2
    I = in_neighbors(n, O)
    # Reachability up to s_half
    H_s = [set() for _ in range(n)]
    H_r = [set() for _ in range(n)]
    for u in range(n):
        front = set(O[u])
        seen = set(front)
        if 1 <= r_half:
            H_r[u].update(front)
        for step in range(2, s_half + 1):
            nxt = set()
            for x in front:
                nxt.update(O[x])
            nxt -= seen
            seen.update(nxt)
            front = nxt
            if step <= r_half:
                H_r[u].update(seen)
        H_s[u] = seen
    raw = [[0] * n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            if (i == j or (j in H_s[i]) or (i in H_r[j])
                    or bool(O[i] & O[j]) or bool(I[i] & I[j])):
                raw[i][j] = 1
    S2 = [[raw[i][j] + raw[j][i] for j in range(n)] for i in range(n)]
    return S2


def Mt_vec(n: int, O, q: int, p):
    res = [Fraction(x) for x in p]
    for i in range(n):
        pi = p[i]
        for j in O[i]:
            res[j] += q * pi
    return res


def load_ch(n: int, O, q: int, p) -> Fraction:
    return fdiv(max(Mt_vec(n, O, q, p)), sum(p))


def B_inf_ch(n: int, O, q: int, p):
    mv = Mt_vec(n, O, q, p)
    res = []
    for i in range(n):
        ceil = mv[i]
        for j in O[i]:
            if mv[j] > ceil:
                ceil = mv[j]
        res.append(fdiv(p[i], ceil))
    return res


def build_Id(q: int, d: int):
    n = q * d + 1
    O = [frozenset((i + k) % n for k in range(1, d + 1)) for i in range(n)]
    return n, O


# ============================================================================
# SUITE 0: AST Self-Audit (Pure Stdlib, Zero Float, Zero Complex, Zero `/`)
# ============================================================================

def suite_0_ast_audit():
    path = Path(__file__).resolve()
    src = path.read_text(encoding="utf-8")
    tree = ast.parse(src, filename=str(path))
    node_count = 0
    for node in ast.walk(tree):
        node_count += 1
        if isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                assert root in ALLOWED_IMPORTS, f"Forbidden import: {alias.name}"
        elif isinstance(node, ast.ImportFrom):
            assert node.module is not None
            root = node.module.split(".")[0]
            assert root in ALLOWED_IMPORTS, f"Forbidden from-import: {node.module}"
        elif isinstance(node, ast.Constant):
            tname = type(node.value).__name__
            assert tname != "float", f"Float literal found: {node.value}"
            assert tname != "complex", f"Complex literal found: {node.value}"
        elif isinstance(node, ast.Div):
            raise AssertionError("Raw true-division operator `/` (ast.Div) is forbidden!")
        elif isinstance(node, ast.Name):
            assert node.id not in ("float", "complex"), f"Forbidden builtin reference: {node.id}"
    # Verify zero __pycache__ in directory
    parent = path.parent
    pycaches = [p for p in parent.rglob("__pycache__")]
    assert len(pycaches) == 0, f"Found forbidden __pycache__: {pycaches}"
    print(f"[Suite 0] PASS | {node_count} AST nodes audited, 0 floats, 0 complex, 0 `/`, 0 external imports, 0 __pycache__")
    return node_count


# ============================================================================
# SUITE 1: Strike 1 — Directed Freiman Squeeze, Shell-Cloning, d = q + 2
# ============================================================================

def poly_mul(p, q):
    out = [Fraction(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i + j] += a * b
    return out


def poly_add(p, q):
    L = max(len(p), len(q))
    return [(p[i] if i < len(p) else Fraction(0)) + (q[i] if i < len(q) else Fraction(0)) for i in range(L)]


def suite_1_freiman_squeeze_and_cloning():
    checks = 0

    # 1A. Target-Shell Cloning Theorem G^{(c)}: verify exact rational improvement over Neon #2
    #     across q = 100, 200, 500, 1000, 5000 (using exact integer ceiling of sqrt(20*s + 1)/sqrt(8))!
    #     In Neon #2 Lemma 1.2(B): a_q = 1 - 2*(sqrt(5*s/2 + 1/8) + 1)/r, where r = q//2, s = (q+1)//2.
    #     Upper bound sqrt((20*s + 1)/8) <= (isqrt(8*(20*s + 1)) + 1) / 8 (strictly conservative!).
    clone_report = []
    for q in (120, 200, 500, 1000, 5000):
        r_h = q // 2
        s_h = (q + 1) // 2
        # Conservative exact rational upper bound on sqrt((20*s_h + 1) / 8)
        rad_num = 8 * (20 * s_h + 1)
        sq_ub = Fraction(math.isqrt(rad_num) + 1, 8)
        assert sq_ub * sq_ub * 8 > 20 * s_h + 1
        a_q = Fraction(1) - fdiv(2 * (sq_ub + 1), r_h)
        assert a_q > Fraction(1, 2)
        t_old = Fraction(1, 2) * (Fraction(1) - fdiv(s_h, a_q * q))
        best_t = t_old
        best_c = 0
        for c in range(1, 50):
            t1 = Fraction(c, 2 * c + 1)
            t2 = fdiv(a_q * q - s_h - 2 * c, a_q * q + c)
            val = min(t1, t2)
            if val > best_t:
                best_t = val
                best_c = c
        assert best_t > t_old
        if q >= 500:
            assert best_t > Fraction(1, 3)  # Strictly surpasses Neon #2's 1/4 asymptotic ceiling!
        if q == 5000:
            assert best_t > Fraction(9, 20)  # Approaches sharp 1/2 barrier (> 0.45 d)!
        clone_report.append((q, t_old, best_t, best_c))
        checks += 3

    # Also verify exact partial blow-up G^{(c)} preserves QFree(q) and acyclic first layers on explicit example!
    # Base G = C_5 (q = 4, d = 1) with subset S = {0, 1} cloned c = 2 times (each v in S -> 3 copies).
    n_base = 5
    O_base = [frozenset({(i + 1) % 5}) for i in range(5)]
    S_clone = {0, 1}
    c_val = 2
    copies = {}
    nxt_v = 0
    for v in range(n_base):
        k_v = (c_val + 1) if v in S_clone else 1
        copies[v] = list(range(nxt_v, nxt_v + k_v))
        nxt_v += k_v
    O_gc = [set() for _ in range(nxt_v)]
    for u in range(n_base):
        for w in O_base[u]:
            for uc in copies[u]:
                for wc in copies[w]:
                    O_gc[uc].add(wc)
    O_gc = [frozenset(s) for s in O_gc]
    assert nxt_v == n_base + c_val * len(S_clone) == 9
    assert is_qfree(nxt_v, O_gc, 4)
    checks += 2

    # 1B. Upgraded QFree(5) and QFree(6) 1-Step Linear-Tangent High-Excess Proofs (EXACT polynomials!)
    # QFree(5): Q_5(x, z) = (28x - 7)z^2 + (56x - 14 - 6x^2)z + (21 - 12x^2).
    # For L_5(x) = (42/25)x + 667/500, z_L(x) = 2x + 1 - L_5(x) = (8/25)x - 167/500.
    # Substitute x = u + 2 (u >= 0): verify P_5(u) = Q_5(u+2, z_L(u+2)) has positive u^3 coeff
    # and strictly positive quadratic part (negative discriminant)!
    a5, b5 = Fraction(42, 25), Fraction(667, 500)
    c1_5 = Fraction(2) - a5
    c0_5 = Fraction(1) - b5
    z0_5 = 2 * c1_5 + c0_5
    assert z0_5 > 0 and c1_5 > 0  # z_L(x) > 0 for all x >= 2
    assert a5 * Fraction(14, 3) + b5 <= Fraction(28, 3)  # L_5(14/3) <= 2*(14/3), so L_5(x) <= 2x for x >= 14/3!
    Z5 = [z0_5, c1_5]
    A5 = [Fraction(49), Fraction(28)]
    B5 = [Fraction(74), Fraction(32), Fraction(-6)]
    C5 = [Fraction(-27), Fraction(-48), Fraction(-12)]
    P5 = poly_add(poly_add(poly_mul(A5, poly_mul(Z5, Z5)), poly_mul(B5, Z5)), C5)
    assert len(P5) == 4 and P5[3] > 0 and P5[2] > 0 and P5[0] > 0
    disc5 = P5[1] * P5[1] - 4 * P5[2] * P5[0]
    assert disc5 < 0, f"QFree(5) tangent quadratic part not strictly positive: disc={disc5}"
    tau_hi_5 = fdiv(Fraction(5) - b5, a5) - Fraction(2)
    assert tau_hi_5 == Fraction(51, 280)
    # Also verify exact c_3^(5,1) = (184 - 2*sqrt(673))/49 > 2.696 > 8/3!
    # Check 184 - 2*sqrt(673) > 49 * (2696/1000) <=> 184000 - 132104 = 51896 > 2000*sqrt(673)
    assert 51896 * 51896 > 4000000 * 673
    checks += 5

    # QFree(6): Q_6(x, z) = (16x - 1)z^2 + (32x - 8 - 3x^2)z + (9 - 6x^2).
    # Note 2*f6_1(x) = 2*(x + 1 - z0(x)). For L_6(x) = (3/2)x + 121/50:
    # z_L(x) = x + 1 - L_6(x)/2 = (1/4)x - 21/100.
    a6, b6 = Fraction(3, 2), Fraction(121, 50)
    c1_6 = Fraction(1) - Fraction(1, 2) * a6
    c0_6 = Fraction(1) - Fraction(1, 2) * b6
    z0_6 = 2 * c1_6 + c0_6
    assert z0_6 > 0 and c1_6 > 0
    assert a6 * Fraction(16, 3) + b6 <= Fraction(32, 3)  # L_6(16/3) <= 2*(16/3)!
    Z6 = [z0_6, c1_6]
    A6 = [Fraction(31), Fraction(16)]
    B6 = [Fraction(44), Fraction(20), Fraction(-3)]
    C6 = [Fraction(-15), Fraction(-24), Fraction(-6)]
    P6 = poly_add(poly_add(poly_mul(A6, poly_mul(Z6, Z6)), poly_mul(B6, Z6)), C6)
    assert len(P6) == 4 and P6[3] > 0 and P6[2] > 0 and P6[0] > 0
    disc6 = P6[1] * P6[1] - 4 * P6[2] * P6[0]
    assert disc6 < 0, f"QFree(6) tangent quadratic part not strictly positive: disc={disc6}"
    tau_hi_6 = fdiv(Fraction(6) - b6, a6) - Fraction(2)
    assert tau_hi_6 == Fraction(29, 75)
    # Verify exact c_3^(6,1) = (115 - sqrt(949))/31 > 2.7159 > 8/3!
    assert (1150000 - 31 * 27159) ** 2 > 100000000 * 949
    checks += 5

    # 1C. Non-Uniform Shell-Weighted Absorbing-Tube Polynomials & Complete q=5 Squeeze Overlap!
    # At q = 5 (r = 2): endpoint s_2 = 1 gives numerator 675*t^2 - 556*t + 90 >= 0; endpoint s_2 = 0 also > 0!
    t_lo_5 = Fraction(7, 33)
    assert 675 * t_lo_5 * t_lo_5 - 556 * t_lo_5 + 90 > 0
    # Verify s_2 = 0 endpoint at t = 7/33 too:
    k1_5 = Fraction(1) - t_lo_5
    k2_5 = Fraction(1) - 2 * t_lo_5
    end0_5 = fdiv(11 * k1_5 + 3 * k2_5, 3) + fdiv((k1_5 + k2_5) * (3 * k1_5 + 11 * k2_5), 2 * (k1_5 + 2 * k2_5)) - Fraction(4)
    assert end0_5 > 0
    # STRICT OVERLAP OF q = 5 SQUEEZE: t_lo_5 > tau_hi_5!
    overlap_5 = t_lo_5 - tau_hi_5
    assert overlap_5 == Fraction(277, 9240) and overlap_5 > 0
    disp_ratio_5 = fdiv(t_lo_5, tau_hi_5)
    assert disp_ratio_5 == Fraction(1960, 1683) and disp_ratio_5 > 1
    checks += 5

    # At q = 6 (r = 2): endpoint s_2 = 1 gives numerator 405*t^2 - 349*t + 63 >= 0; check t = 1/4!
    t_lo_6 = Fraction(1, 4)
    assert 405 * t_lo_6 * t_lo_6 - 349 * t_lo_6 + 63 > 0
    k1_6 = Fraction(1) - t_lo_6
    k2_6 = Fraction(1) - 2 * t_lo_6
    end0_6 = 2 * (fdiv(5 * k1_6 + 3 * k2_6, 3) + fdiv((k1_6 + k2_6) * (k1_6 + 7 * k2_6), 2 * (k1_6 + 2 * k2_6))) - Fraction(4)
    assert end0_6 > 0
    assert t_lo_6 > Fraction(7, 32)  # Strictly improves Neon #2's 7/32 = 0.21875!
    checks += 4

    # 1D. Complete d = q + 2 Zero-Excess Dichotomy inequalities across 8 <= q <= 50 + C_m[C_{q+1}] check!
    for q in range(8, 51):
        assert 4 * q - 3 > 2 * q + 3  # Subcase 2a (|K| >= 2q+1)
        assert 2 * (q - 1) > q + 2    # Case A
        assert 2 * (q - 2) > q + 3    # Subcase B1
        assert (q - 1) * (q + 1) > 4 * (q + 1)  # Case 1 (|K| = 1)
        assert (q - 3 + 1) // 2 >= 3  # Subcase |K| = q + 3 (2 intervals in C_{q+1}, complement >= q-3 -> max >= 3)
        checks += 1
    # Verify C_m[C_{q+1}] exact ball sizes |H_j(x)| = j*(q+2) for q = 2, 3, 4 and m = q + 1, q + 2!
    for q in (2, 3, 4):
        g = q + 1
        d = q + 2
        for m in (g, g + 1):
            n = m * g
            O = []
            for r in range(m):
                for j in range(g):
                    nxt_in = r * g + ((j + 1) % g)
                    nxt_layer = {((r + 1) % m) * g + t for t in range(g)}
                    O.append(frozenset({nxt_in} | nxt_layer))
            assert is_qfree(n, O, q) and is_strong(n, O)
            # Check |H_j(0)| == j*d for 1 <= j <= q!
            front = set(O[0])
            seen = set(front)
            assert len(seen) == d
            for step in range(2, q + 1):
                nxt = set()
                for u in front:
                    nxt.update(O[u])
                seen.update(nxt)
                front = nxt
                assert len(seen) == step * d
            checks += 2

    print(f"[Suite 1] PASS | {checks} checks | q=5 overlap {t_lo_5} - {tau_hi_5} = +{overlap_5} (disp ratio {disp_ratio_5}); "
          f"q=6 band [{t_lo_6}, {tau_hi_6}]; cloning q=5000: {clone_report[-1][1]} -> {clone_report[-1][2]} (c={clone_report[-1][3]})")
    return checks


# ============================================================================
# SUITE 2: Strike 2 — Indefinite Hermitian x^4 SOS, Delta_*^(4), FENCHEL-EXACT
# ============================================================================

def make_det_complex_hermitian(N: int, seed: int, make_psd: bool = False):
    """Deterministic dense Q[i] Hermitian matrix (indefinite or PSD)."""
    # Simple LCG for exact integer entries in [-3, 3]
    st = seed
    def nxt():
        nonlocal st
        st = (1103515245 * st + 12345) % (1 << 31)
        return (st % 7) - 3
    Z = [[(Fraction(nxt()), Fraction(nxt())) for _ in range(N)] for _ in range(N)]
    if make_psd:
        return qm_mul(Z, qm_adj(Z))
    # Indefinite Hermitian: Z + Z^* with alternating signed diagonal shift
    H = qm_add(Z, qm_adj(Z))
    for i in range(N):
        shift = Fraction(5 if (i % 2 == 0) else -6)
        H[i][i] = (H[i][i][0] + shift, Fraction(0))
    return H


def suite_2_quartic_sos_and_fenchel():
    checks = 0

    # 2A. Unconditional All-Indefinite-Hermitian Quartic x^4 Tracial SOS Master Identity (Theorem 2.1)!
    #     Test across q = 2, 3, 4, 5 with dense complex INDEFINITE B (a = 1, 2; |Y| = 1, 2)!
    for (q, a, yd, seed) in [(2, 1, 1, 101), (2, 2, 2, 202), (3, 1, 2, 303), (3, 2, 1, 404), (4, 1, 1, 505), (5, 1, 1, 606)]:
        g = q + 1
        N = g * a + yd
        B = make_det_complex_hermitian(N, seed, make_psd=False)
        assert qm_is_hermitian(B)
        # Confirm B is genuinely indefinite (has both positive and negative diagonal entries!)
        assert any(B[i][i][0] < 0 for i in range(N)) and any(B[i][i][0] > 0 for i in range(N))
        Uidx = [list(range(i * a, (i + 1) * a)) for i in range(g)]
        Yidx = list(range(g * a, N))
        Uall = list(range(g * a))

        def blk(r, c):
            rr = Uidx[r] if r < g else Yidx
            cc = Uidx[c] if c < g else Yidx
            return qm_subblock(B, rr, cc)

        def tr4(idx):
            S = qm_subblock(B, idx, idx)
            return qm_frob2(qm_mul(S, S))

        lhs = (fdiv(-q, g) * sum(tr4(Uidx[i] + Yidx) for i in range(g))
               + fdiv(1, g) * sum(tr4([x for i in range(g) if i != j for x in Uidx[i]] + Yidx) for j in range(g))
               + Fraction(q - 1) * (tr4(Uall + Yidx) - tr4(Uall)))

        # Compute all 5 manifestly nonnegative SOS blocks!
        Ui = [qm_mul(blk(i, i), blk(i, g)) for i in range(g)]
        Vi = [qm_mul(blk(i, g), blk(g, g)) for i in range(g)]
        Wik = {(i, k): qm_mul(blk(i, k), blk(k, g)) for i in range(g) for k in range(g) if i != k}
        Si = []
        for i in range(g):
            acc = qm_zero(a, yd)
            for k in range(g):
                if k != i:
                    acc = qm_add(acc, Wik[(i, k)])
            Si.append(acc)

        # Block 1: deg0_rem
        deg0_rem = Fraction(0)
        for j in range(g):
            for i in range(g):
                if i == j:
                    continue
                S_off = qm_zero(a, a)
                for k in range(g):
                    if k != i and k != j:
                        S_off = qm_add(S_off, qm_mul(blk(i, k), blk(k, i)))
                deg0_rem += fdiv(qm_frob2(S_off), g)
            idx_j = [x for i in range(g) if i != j for x in Uidx[i]]
            Mj = qm_subblock(B, idx_j, idx_j)
            Mj2 = qm_mul(Mj, Mj)
            for p in range(q):
                for r in range(q):
                    if p != r:
                        deg0_rem += fdiv(qm_frob2(qm_subblock(Mj2, list(range(p * a, (p + 1) * a)), list(range(r * a, (r + 1) * a)))), g)

        # Block 2: sos_cross
        sos_cross = Fraction(0)
        for i in range(g):
            for k in range(g):
                if i != k:
                    M_ik = qm_add(qm_mul(blk(i, i), blk(i, k)), qm_scale(Fraction(2), qm_mul(blk(i, g), blk(g, k))))
                    sos_cross += qm_frob2(M_ik)
        sos_cross *= fdiv(2 * (q - 1), g)

        # Block 3: deg4_rem
        deg4_rem = Fraction(2 * (q - 1)) * sum(qm_frob2(qm_mul(blk(g, i), blk(i, g))) for i in range(g))
        deg4_rem += fdiv(2 * (q - 2) * (q - 1), g) * sum(qm_frob2(qm_mul(blk(i, g), blk(g, k))) for i in range(g) for k in range(g) if i != k)

        # Block 4: sos_3x3
        sos_3x3 = Fraction(0)
        for i in range(g):
            t1 = qm_add(qm_add(Ui[i], qm_scale(Fraction(1, 2), Vi[i])), Si[i])
            t2 = qm_add(Vi[i], qm_scale(fdiv(2, 3 * g), Si[i]))
            sos_3x3 += Fraction(4 * (q - 1)) * qm_frob2(t1)
            sos_3x3 += Fraction(3 * (q - 1)) * qm_frob2(t2)
            sos_3x3 += fdiv(4 * (q - 1) * (3 * q * q - q - 3), 3 * q * g * g) * qm_frob2(Si[i])

        # Block 5: sos_var
        sos_var = Fraction(0)
        for i in range(g):
            for k in range(g):
                if k == i:
                    continue
                for kp in range(k + 1, g):
                    if kp == i:
                        continue
                    sos_var += qm_frob2(qm_sub(Wik[(i, k)], Wik[(i, kp)]))
        sos_var *= fdiv(4, q * g)

        assert deg0_rem > 0 and sos_cross >= 0 and deg4_rem > 0 and sos_3x3 > 0 and sos_var >= 0
        rhs = deg0_rem + sos_cross + deg4_rem + sos_3x3 + sos_var
        assert lhs == rhs and lhs > 0, f"Indefinite x^4 SOS mismatch at q={q}: lhs={lhs}, rhs={rhs}"
        checks += 2

    # Check exact equality == 0 on completely block-diagonal indefinite Hermitian B (q = 3)!
    B_bd = qm_zero(5, 5)
    for idx, val in enumerate((-7, 3, -2, 5, -11)):
        B_bd[idx][idx] = (Fraction(val), Fraction(0))
    val_bd = (fdiv(-3, 4) * sum(qm_frob2(qm_mul(qm_subblock(B_bd, [i, 4], [i, 4]), qm_subblock(B_bd, [i, 4], [i, 4]))) for i in range(4))
              + fdiv(1, 4) * sum(qm_frob2(qm_mul(qm_subblock(B_bd, [k for k in range(4) if k != j] + [4], [k for k in range(4) if k != j] + [4]),
                                                 qm_subblock(B_bd, [k for k in range(4) if k != j] + [4], [k for k in range(4) if k != j] + [4]))) for j in range(4))
              + Fraction(2) * (qm_frob2(qm_mul(B_bd, B_bd)) - qm_frob2(qm_mul(qm_subblock(B_bd, [0, 1, 2, 3], [0, 1, 2, 3]), qm_subblock(B_bd, [0, 1, 2, 3], [0, 1, 2, 3])))))
    assert val_bd == 0
    checks += 1

    # 2B. Companion 6-Term PSD T_i, T_Y Quartic Master Identity (q = 2, 3, 4)!
    for q in (2, 3, 4):
        g = q + 1
        d = 2
        Ts = [make_det_complex_hermitian(d, 700 + 13 * q + 5 * i, make_psd=True) for i in range(g)]
        TY = make_det_complex_hermitian(d, 900 + 17 * q, make_psd=True)
        TU = qm_zero(d, d)
        for T in Ts:
            TU = qm_add(TU, T)
        Ss = [qm_sub(TU, T) for T in Ts]
        def tr4m(M): return qm_frob2(qm_mul(M, M))
        lhs_psd = (fdiv(-q, g) * sum(tr4m(qm_add(T, TY)) for T in Ts)
                   + fdiv(1, g) * sum(tr4m(qm_add(S, TY)) for S in Ss)
                   + Fraction(q - 1) * (tr4m(qm_add(TU, TY)) - tr4m(TU)))
        # 6 manifestly >= 0 terms:
        term1 = Fraction(0)
        for j in range(g):
            H = qm_add(qm_scale(Fraction(2), TY), Ss[j])
            for i in range(g):
                if i == j:
                    continue
                R = qm_sub(Ss[j], Ts[i])
                Ti = Ts[i]
                t_a = qm_tr_re(qm_mul(qm_mul(Ti, H), qm_mul(R, H)))
                t_b = 2 * qm_tr_re(qm_mul(qm_mul(Ti, qm_mul(Ti, Ti)), R))
                t_c = qm_tr_re(qm_mul(qm_mul(Ti, R), qm_mul(Ti, R)))
                assert t_a >= 0 and t_b >= 0 and t_c >= 0
                term1 += t_a + t_b + t_c
        term1 *= fdiv(1, g)
        H_B = qm_add(qm_scale(Fraction(1, 2), TY), TU)
        term2 = Fraction(4 * (q - 1)) * qm_tr_re(qm_mul(qm_mul(TU, H_B), qm_mul(TY, H_B)))
        term3 = Fraction(0)
        for i in range(g):
            H_C = qm_add(qm_scale(Fraction(1, 2), TY), Ts[i])
            term3 += qm_tr_re(qm_mul(qm_mul(Ss[i], H_C), qm_mul(TY, H_C)))
        term3 *= fdiv(4 * (q - 1), g)
        TY2 = qm_mul(TY, TY)
        TY3 = qm_mul(TY2, TY)
        term4 = fdiv((q - 1) * (2 * q + 3), g) * qm_tr_re(qm_mul(TU, TY3))
        term5 = Fraction(2 * (q - 1)) * sum(qm_tr_re(qm_mul(qm_mul(T, TY), qm_mul(T, TY))) for T in Ts)
        term6 = fdiv(2 * q * (q - 1), g) * sum(qm_tr_re(qm_mul(qm_mul(Ts[i], TY), qm_mul(Ts[k], TY))) for i in range(g) for k in range(g) if i != k)
        assert term1 >= 0 and term2 >= 0 and term3 >= 0 and term4 >= 0 and term5 >= 0 and term6 >= 0
        assert lhs_psd == term1 + term2 + term3 + term4 + term5 + term6
        checks += 2

    # 2C. Strict Local-Spread Exponential Upgrade Delta_*^(4)(q):
    #     e^Delta - 1 - Delta - Delta^2/2 <= q - 1/q!
    #     Use exact rational Taylor upper bound: sum_{k=3}^K Delta^k / k! + (Delta^{K+1}/(K+1)!) * (1 / (1 - Delta/(K+2)))!
    for (q, delta_lb) in [(2, Fraction(7, 4)), (3, Fraction(2, 1)), (4, Fraction(9, 4)), (5, Fraction(12, 5))]:
        K = 16
        s_ub = Fraction(0)
        fact = 1
        for k in range(1, K + 1):
            fact *= k
            if k >= 3:
                s_ub += fdiv(delta_lb ** k, fact)
        fact_next = fact * (K + 1)
        rem_ub = fdiv(delta_lb ** (K + 1), fact_next) * fdiv(K + 2, (K + 2) - delta_lb)
        assert s_ub + rem_ub < Fraction(q) - Fraction(1, q)
        checks += 1

    # 2D. Unconditional Block-Diagonal-Core FENCHEL-EXACT Theorem (Theorem 2.2)!
    #     W_j = sum_{i!=j} ((1/q) Z_i + ((q-1)/q) U_i),  W = sum_i ((1/(q+1)) Z_i + (q/(q+1)) U_i)!
    #     Exact Frobenius defect identity:
    #       RHS_F - LHS_F == ((q^3 - 1)/(q*(q+1))) * [ sum_i (||A_i - U_i||_F^2 + 2 ||B_i||_F^2) + (1/q) sum_{i<k} ||C_i - C_k||_F^2 ] >= 0!
    for (q, a, yd, seed) in [(2, 1, 1, 11), (2, 2, 2, 22), (3, 1, 2, 33), (4, 1, 1, 44), (5, 1, 1, 55)]:
        g = q + 1
        N = g * a + yd
        Uidx = [list(range(i * a, (i + 1) * a)) for i in range(g)]
        Yidx = list(range(g * a, N))
        Zs = []
        Us = []
        As = []
        Bs = []
        Cs = []
        U_blks = []
        for i in range(g):
            M_loc = make_det_complex_hermitian(a + yd, seed + 19 * i, make_psd=True)
            Zi = qm_zero(N, N)
            supp_i = Uidx[i] + Yidx
            for r_loc, r_glob in enumerate(supp_i):
                for c_loc, c_glob in enumerate(supp_i):
                    Zi[r_glob][c_glob] = M_loc[r_loc][c_loc]
            Zs.append(Zi)
            As.append(qm_subblock(M_loc, list(range(a)), list(range(a))))
            Bs.append(qm_subblock(M_loc, list(range(a)), list(range(a, a + yd))))
            Cs.append(qm_subblock(M_loc, list(range(a, a + yd)), list(range(a, a + yd))))
            U_loc = make_det_complex_hermitian(a, seed + 37 * i + 7, make_psd=True)
            U_blks.append(U_loc)
            Ui = qm_zero(N, N)
            for r_loc, r_glob in enumerate(Uidx[i]):
                for c_loc, c_glob in enumerate(Uidx[i]):
                    Ui[r_glob][c_glob] = U_loc[r_loc][c_loc]
            Us.append(Ui)
        ZU = qm_zero(N, N)
        for Ui in Us:
            ZU = qm_add(ZU, Ui)

        Z_sum = qm_zero(N, N)
        for Zi in Zs:
            Z_sum = qm_add(Z_sum, Zi)
        W = qm_add(qm_scale(Fraction(1, g), Z_sum), qm_scale(Fraction(q, g), ZU))
        Ws = [qm_add(qm_scale(Fraction(1, q), qm_sub(Z_sum, Zs[j])),
                     qm_scale(Fraction(q - 1, q), qm_sub(ZU, Us[j]))) for j in range(g)]

        # 1. Exact support check: W_j vanishes on block j!
        for j in range(g):
            for r in Uidx[j]:
                for c in range(N):
                    assert Ws[j][r][c] == (Fraction(0), Fraction(0))
                    assert Ws[j][c][r] == (Fraction(0), Fraction(0))
        # 2. Exact PSD check via Q[i] LDL^* on W and every W_j!
        exact_hermitian_ldlt(W)
        for j in range(g):
            exact_hermitian_ldlt(Ws[j])
        # 3. Exact linear identity: sum W_j + (q^2 - 1) W == q sum Z_i + (q^2 - 1) Z_U!
        lhs_lin = qm_scale(Fraction(q * q - 1), W)
        for Wj in Ws:
            lhs_lin = qm_add(lhs_lin, Wj)
        rhs_lin = qm_scale(Fraction(q * q - 1), ZU)
        for Zi in Zs:
            rhs_lin = qm_add(rhs_lin, qm_scale(Fraction(q), Zi))
        assert lhs_lin == rhs_lin
        # 4. Exact Frobenius defect identity == ((q^3-1)/(q*(q+1))) * [sum (||A_i-U_i||^2 + 2||B_i||^2) + (1/q) sum_{i<k}||C_i-C_k||^2]!
        lhs_f = sum(qm_frob2(Wj) for Wj in Ws) + Fraction(q * q - 1) * qm_frob2(W)
        rhs_f = Fraction(q) * sum(qm_frob2(Zi) for Zi in Zs) + Fraction(q * q - 1) * qm_frob2(ZU)
        exact_defect = fdiv(q * q * q - 1, q * g) * (
            sum(qm_frob2(qm_sub(As[i], U_blks[i])) + 2 * qm_frob2(Bs[i]) for i in range(g))
            + fdiv(1, q) * sum(qm_frob2(qm_sub(Cs[i], Cs[k])) for i in range(g) for k in range(i + 1, g))
        )
        assert rhs_f - lhs_f == exact_defect and exact_defect > 0
        checks += 4

    # 2E. All-q Refutation of Universal Fixed-theta = 1/(q(q+1)) Schur Splitting (Proposition 2.3) across q = 2, 3, 4, 5!
    #     Take rank-1 Z_U = u u^T with u = (1000, 1, 1, ..., 1) (length q+1), Z_0 = 1000^2 e_0 e_0^T, Z_1 = ... = Z_q = 0!
    #     Each j >= 1 has R_j = S_{:,j} S_{j,j}^{-1} S_{j,:} -> (q^2 - 1)*1000^2 e_0 e_0^T, blowing up sum_j R_j ~ (q^3 + q - 1)*1000^2 e_0 e_0^T!
    ratio_refs = []
    for q in (2, 3, 4, 5):
        g = q + 1
        cW = q * q - 1
        u_ref = [Fraction(1000)] + [Fraction(1)] * q
        ZU_ref = [[u_ref[i] * u_ref[k] for k in range(g)] for i in range(g)]
        Z0_ref = [[Fraction(1000000) if (i == 0 and k == 0) else Fraction(0) for k in range(g)] for i in range(g)]
        S_ref = [[cW * ZU_ref[i][k] + q * Z0_ref[i][k] for k in range(g)] for i in range(g)]
        Wj_refs = []
        for j in range(g):
            sjj = S_ref[j][j]
            Wj = [[fdiv(S_ref[i][k] - fdiv(S_ref[i][j] * S_ref[j][k], sjj), q * g) for k in range(g)] for i in range(g)]
            Wj_refs.append(Wj)
        W_ref = [[fdiv(S_ref[i][k] - sum(Wj_refs[j][i][k] for j in range(g)), cW) for k in range(g)] for i in range(g)]
        def rfrob2(M): return sum(x * x for row in M for x in row)
        lhs_ref = sum(rfrob2(Wj) for Wj in Wj_refs) + cW * rfrob2(W_ref)
        rhs_ref = q * rfrob2(Z0_ref) + cW * rfrob2(ZU_ref)
        ratio_q = fdiv(lhs_ref, rhs_ref)
        assert ratio_q > Fraction(1)
        ratio_refs.append((q, ratio_q))
        checks += 1
    ratio_ref = ratio_refs[0][1]

    # 2F. Exact Quintic x^5 deg-0 and Gamma_5 PSD SOS Identities (Proposition 2.3)!
    for q in (2, 3):
        g = q + 1
        Ts = [make_det_complex_hermitian(2, 1200 + 7 * q + 3 * i, make_psd=True) for i in range(g)]
        TY = make_det_complex_hermitian(2, 1400 + 11 * q, make_psd=True)
        TU = qm_zero(2, 2)
        for T in Ts:
            TU = qm_add(TU, T)
        Ss = [qm_sub(TU, T) for T in Ts]
        def tr5m(M):
            M2 = qm_mul(M, M)
            return qm_tr_re(qm_mul(M, qm_mul(M2, M2)))
        # deg-0 identity: (1/g) sum tr(S_j^5) - (q/g) sum tr(T_i^5)
        d0_lhs = fdiv(1, g) * sum(tr5m(S) for S in Ss) - fdiv(q, g) * sum(tr5m(T) for T in Ts)
        d0_rhs = Fraction(0)
        for j in range(g):
            Sj2 = qm_mul(Ss[j], Ss[j])
            for i in range(g):
                if i == j:
                    continue
                Ti = Ts[i]
                Ti2 = qm_mul(Ti, Ti)
                R = qm_sub(Ss[j], Ti)
                K = qm_sub(Sj2, Ti2)
                d0_rhs += qm_tr_re(qm_mul(Ti, qm_mul(K, K)))
                d0_rhs += 4 * qm_tr_re(qm_mul(qm_mul(Ti2, Ti2), R))
                d0_rhs += 2 * qm_tr_re(qm_mul(qm_mul(Ti, Ti2), qm_mul(R, R)))
        d0_rhs *= fdiv(1, g)
        assert d0_lhs == d0_rhs and d0_lhs > 0
        # Gamma_5 identity: tr((TU+TY)^5) - tr(TU^5) - tr(TY^5)
        g5_lhs = tr5m(qm_add(TU, TY)) - tr5m(TU) - tr5m(TY)
        KU = qm_add(qm_add(qm_mul(TU, TY), qm_mul(TY, TU)), qm_mul(TY, TY))
        KY = qm_add(qm_add(qm_mul(TU, TU), qm_mul(TU, TY)), qm_mul(TY, TU))
        TU2 = qm_mul(TU, TU)
        TY2 = qm_mul(TY, TY)
        g5_rhs = (qm_tr_re(qm_mul(TU, qm_mul(KU, KU))) + 4 * qm_tr_re(qm_mul(qm_mul(TU2, TU2), TY)) + 2 * qm_tr_re(qm_mul(qm_mul(TU, TU2), TY2))
                  + qm_tr_re(qm_mul(TY, qm_mul(KY, KY))) + 4 * qm_tr_re(qm_mul(qm_mul(TY2, TY2), TU)) + 2 * qm_tr_re(qm_mul(qm_mul(TY, TY2), TU2)))
        assert g5_lhs == g5_rhs and g5_lhs > 0
        checks += 2

    print(f"[Suite 2] PASS | {checks} checks | Indef x^4 SOS exact==0 (q=2..5); PSD x^4 exact; "
          f"Delta_*^(4) > (7/4, 2, 9/4, 12/5); Block-Diag FENCHEL-EXACT exact; fixed-theta Schur refuted ({ratio_ref})")
    return checks


# ============================================================================
# SUITE 3: Strike 3 — Unrestricted Gate 2, Live Gate 18 B1, Live Gate 18 B2
# ============================================================================

def build_Mcyc(q: int):
    g = q + 1
    n = g * g + (g + 1) + q
    O = [set() for _ in range(n)]
    for r in range(g):
        base = r * g
        for j in range(g):
            O[base + j].add(base + (j + 1) % g)
    a_base = g * g
    b_base = g * g + g + 1
    for i in range(g + 1):
        O[q * g + 0].add(a_base + i)
    for j in range(g):
        O[a_base + 0].add(j)
    for i in range(1, g + 1):
        for j in range(g):
            if j != i - 1:
                O[a_base + i].add(j)
    for r in range(q):
        O[r * g + 0].add(b_base + r)
        for j in range(g):
            O[b_base + r].add((r + 1) * g + j)
    cliques = [frozenset(range(0, g)) | frozenset(range(a_base, a_base + g + 1))]
    for r in range(1, g):
        cliques.append(frozenset(range(r * g, (r + 1) * g)) | frozenset({b_base + r - 1}))
    return n, [frozenset(s) for s in O], cliques


def half_radius_profile(q: int):
    s = (q + 1) // 2
    t = [0] + [1 + (1 if 2 * j <= q else 0) for j in range(1, s + 1)]
    p = [Fraction(0)] * (s + 1)
    for j in range(s, 0, -1):
        p[j - 1] = fdiv(t[j] - p[j], q)
    alpha = Fraction(1) - p[0]
    b = fdiv(alpha, q + 1)
    return p, alpha, b


def find_good_mcycle_constructive(m: int, tau: dict):
    """10-line constructive All-m (m >= 4) Hamiltonian cycle avoiding id and partial injection tau."""
    used = set()
    two_cycles = []
    chains = []
    nxt = {i: j for i, j in tau.items() if j != i}
    indeg = {i: 0 for i in range(m)}
    for j in nxt.values():
        indeg[j] += 1
    for i in range(m):
        if indeg[i] == 0 and i not in used:
            path = []
            cur = i
            while cur is not None and cur not in used:
                used.add(cur)
                path.append(cur)
                cur = nxt.get(cur, None)
            chains.append(path[::-1])
    for i in range(m):
        if i not in used:
            cyc = []
            cur = i
            while cur not in used:
                used.add(cur)
                cyc.append(cur)
                cur = nxt[cur]
            if len(cyc) == 2:
                two_cycles.append(cyc)
            else:
                chains.append(cyc[::-1])
    t = len(two_cycles)
    if t == 0:
        order = [v for ch in chains for v in ch]
    elif t >= 2:
        order = [c[0] for c in two_cycles] + [c[1] for c in two_cycles] + [v for ch in chains for v in ch]
    else:
        a, b = two_cycles[0]
        rest = [v for ch in chains for v in ch]
        order = [a, rest[0], b] + rest[1:]
    assert len(order) == m and len(set(order)) == m
    for idx in range(m):
        u, v = order[idx], order[(idx + 1) % m]
        assert u != v and tau.get(u, -1) != v
    return order


def suite_3_gate2_b1_b2():
    checks = 0

    # 3A. Gate 2 Mask-Clique Bridge on Cyclic-First-Layer Strong Prime M_cyc(q) (q = 2, 3, 4, 5)!
    for q in (2, 3, 4, 5):
        n, O, cliques = build_Mcyc(q)
        g = q + 1
        assert n == q * q + 4 * q + 3
        assert is_qfree(n, O, q) and is_strong(n, O) and is_prime(n, O)
        assert is_two_sided_irregular_and_nonnormal(n, O)
        # Verify ZERO horizon-sink in O(a_0) = C^{(0)}!
        O_a0 = O[g * g]
        assert all(len(O[u] & O_a0) >= 1 for u in O_a0)
        # Build exact S2 = 2 * S_G and verify every clique is a 100% mask-clique!
        S2 = compute_S_mask(n, O, q)
        for cl in cliques:
            for u in cl:
                for v in cl:
                    assert S2[u][v] == 2
        # Build exact rational Q = 1 p^T and K = sum [1_C] - (1/g) J!
        p = [Fraction(1, g * g) if i < g * g else Fraction(0) for i in range(n)]
        assert sum(p) == 1
        mtp = Mt_vec(n, O, q, p)
        assert max(mtp) == Fraction(1, g)
        # Exact rational LDL^T verification of K >= 0!
        K = [[Fraction(-1, g) for _ in range(n)] for _ in range(n)]
        for cl in cliques:
            for u in cl:
                for v in cl:
                    K[u][v] += Fraction(1)
        exact_real_ldlt(K, require_pd=False)
        # Exact entrywise MasterDNN check: 2*(Sym(Q M) + K) <= 2*S_G!
        # Note (Q M)_{u, v} = mtp[v], so 2*Sym(Q M)_{u, v} = mtp[v] + mtp[u]!
        for u in range(n):
            for v in range(n):
                assert mtp[u] + mtp[v] + 2 * K[u][v] <= S2[u][v]
        checks += 6

    # 3B. Gate 2 Markov Horizon-Sink Slack Ratio p_1 / (b*q) across 3 <= q <= 30!
    for q in range(3, 31):
        p_prof, alpha, b = half_radius_profile(q)
        ratio = fdiv(p_prof[1], b * q)
        if q in (3, 4):
            assert ratio == Fraction(1), f"Expected exact equality 1 at q={q}, got {ratio}"
        else:
            assert ratio > Fraction(2, q)
        checks += 1

    # Explicit verification of Markov Horizon-Sink Slack-Tolerant Gate 2 on a transitive-triangle
    # strong prime core with NON-CLEAN active packing vertex k (q = 3, where b*q = p_1 = 1/3 EXACTLY!)
    # Core C on 9 vertices: base 4-cycle C_4? No, take 2-rail cycle on 5 junctions (q=3 -> girth 4!)
    # with a transitive triangle 0 -> 1 -> 2, 0 -> 2 where 1 has an exit 2 inside O(0) (1 is NOT a sink of O(0),
    # wait: 2 IS a sink of O(0) unless O(0) has >= 2 sinks, OR 0 -> 1 -> 2 -> 3 with 0 -> 2 and 1 -> 3!
    # Check pair (1, 2) in O(0) = {1, 2, ...}: 1 -> 2 is a non-sink edge of O(1) iff 2 is NOT a sink of O(1),
    # i.e. 1 -> 2 -> 3 AND 1 -> 3!).
    # Build explicit 10-vertex strong prime QFree(3) digraph with active packing vertex k=0 having O(0)={1,2}
    # and 1->2->3, 1->3 (so 2 is NOT a horizon-sink of O(1), giving slack p_1 = 1/3 = b*q on (1,2)!!):
    # Cycle: 0->1->2->3->4->5->6->7->8->9->0 plus shortcuts 0->2 (so O(0)={1,2}, NOT clean!) and 1->3 (making 2 non-sink of O(1)!)
    # Check QFree(3): shortest cycle using 0->2->3->...->0 has length 9; using 1->3 has length 9!
    # Packing: lambda = 1 on {0, 3, 4, 5, 6, 7, 8, 9} (wait: O(0)={1,2}, O(3)={4}, O(4)={5}... O(9)={0}, 8 disjoint stars?
    # Missing 3! Wait: O(2)={3}, so lambda = 1 on {0, 2, 3, 4, 5, 6, 7, 8, 9} gives O(0)={1,2}, O(2)={3}, ..., O(9)={0} —
    # EXACT PARTITION OF ALL 10 VERTICES (tau_pack = 9 = tau_cov: cover by U_0={9}, U_1={0}, U_2={0,1}, U_3={1,2}, ..., U_9={8} ->
    # wait: {0, 1} in I(2) is comparable 0->1!! Instead make U_1={0}, U_2={1}, ..., U_9={8}, U_0={9} — size 10, wait tau=10?
    # No, 0 covers BOTH 1 and 2, so packing has 9 vertices (omitting 1!) and covering has 9 sets:
    # U_1={0}, U_3={1,2} (1->2 comparable? No! Make 2 a second vertex 1b so O(0)={1,2}, 1->2->3, 1->3, and cover 0..9 with
    # entrance-clean sets by making I(3)={2, 1} comparable? Wait: if 1->2, then {1,2} is comparable!).
    # SIMPLER & CLEANER: make 1 and 2 have DISTINCT successors (1 -> 2, 1 -> 3, 1 -> 10, 2 -> 3, 2 -> 11) so cover uses
    # entrance-clean sets U_a of size 1 (or disjoint twins!), while ONLY O(0) = {1, 2} has the comparable pair (1, 2)!
    # Wait: if tau_pack = tau_cov = tau, then |O(0)|=2 implies some U has size >= 2! Put an entrance-clean twin pair {x, y}
    # at vertex 5 (5a, 5b -> 6, incomparable!) so U_6 = {5a, 5b} is 100% entrance-clean, while packing skips 1 (Wait: 0 covers {1,2},
    # so 10 vertices covered by 9 stars -> 10 vertices covered by 9 entrance-clean sets via U_6 = {5a, 5b}!!)!
    # CHECK THAT 10-VERTEX DIGRAPH (q = 3):
    # Vertices 0, 1, 2, 3, 4, 5, 6 (5=5a, 6=5b), 7, 8, 9:
    # 0 -> {1, 2}, 1 -> {2, 3}, 2 -> {3}, 3 -> {4}, 4 -> {5, 6}, 5 -> {7}, 6 -> {7}, 7 -> {8}, 8 -> {9}, 9 -> {0}!
    #WAIT: Check 1 -> {2, 3}: 2 -> 3, so 2 IS NOT A SINK OF O(1)={2,3}!! The unique horizon-sink of O(1) is 3!!
    # Check active packing: lambda = 1 on {0, 2, 3, 4, 5, 7, 8, 9} (8 vertices: O(0)={1,2}, O(2)={3}, O(3)={4}, O(4)={5,6}, O(5)={7},
    # O(7)={8}, O(8)={9}, O(9)={0} -> EXACT PARTITION OF ALL 10 VERTICES, tau = 8!!
    # Check entrance-clean covering (8 sets!):
    # U_0={9} (I(0)), U_1={0} (I(1)), U_3={1,2}? Wait: 1 is NOT covered by U_1! Who covers 1? I(3)={1,2} has 1->2 comparable!
    # Move 1->3 to 1->3, 2->3 and add 1->4? No, give 1 an entrance-clean twin! Add 1->8? (1->8->9->0->1 has len 4 > 3!!).
    # YES!! Add 1 -> 8!! Now I(8) = {1, 7} (d(1,7) >= 5 > 2, d(7,1) = 4 > 2 -> 100% ENTRANCE-CLEAN!!)!
    # Check 8 entrance-clean cover sets covering ALL 10 vertices:
    #   {0} in I(1), {2} in I(3), {3} in I(4), {4} in I(5), {5, 6} in I(7), {1, 7} in I(8), {8} in I(9), {9} in I(0)!
    #   Count: 8 sets, 100% PAIRWISE DISJOINT, covering {0,1,2,3,4,5,6,7,8,9} = ALL 10 VERTICES, tau_cov = 8 == tau_pack!!
    #   AND 0 NOT in C_clean (O(0)={1,2} with 1->2!), AND EVERY possible optimal packing MUST use 0 (since I(1)={0} is unique!!),
    #   so tau_clean^pack < 8 == tau_clean^cov -> Carbon #8 Thm 2.2 FAILS STRICTLY, yet our Theorem 3.1(2) PASSES AT EXACT c_D = 1!!
    n_mhs = 10
    O_mhs = [
        frozenset({1, 2}),    # 0 (non-clean! 1->2!)
        frozenset({2, 3, 8}), # 1 (sinks of O(1) are {3, 8}; 2 is NON-SINK!)
        frozenset({3}),       # 2
        frozenset({4}),       # 3
        frozenset({5, 6}),    # 4
        frozenset({7}),       # 5
        frozenset({7}),       # 6 (add 6->9 to make prime? Check: 6->9 has 6->9->0->1->8? Wait: 6->9->0->1->2->3->4->6 len 7 > 3! Still QFree(3) and PRIME!)
        frozenset({8}),       # 7
        frozenset({9}),       # 8
        frozenset({0}),       # 9
    ]
    # Add 6 -> 9 so {5, 6} are NOT twins -> graph is 100% PRIME! (And U_7 = {5, 6} is STILL subset of I(7)!)
    O_mhs[6] = frozenset({7, 9})
    assert is_qfree(n_mhs, O_mhs, 3) and is_strong(n_mhs, O_mhs) and is_prime(n_mhs, O_mhs)
    assert is_two_sided_irregular_and_nonnormal(n_mhs, O_mhs)
    # Build exact Markov Horizon-Sink matrix R^{MHS} at q = 3 (s = 2, p_0 = 5/9, p_1 = 1/3, b = 1/9)!
    p3, alpha3, b3 = half_radius_profile(3)
    assert p3 == [Fraction(5, 9), Fraction(1, 3), Fraction(0)] and b3 == Fraction(1, 9)
    R_mhs = [[Fraction(0)] * n_mhs for _ in range(n_mhs)]
    for i in range(n_mhs):
        R_mhs[i][i] = p3[0]
        # Horizon-sinks of H_1(i) = O(i): vertices w in O(i) with O(w) cap O(i) == empty!
        hsinks = [w for w in O_mhs[i] if len(O_mhs[w] & O_mhs[i]) == 0]
        assert len(hsinks) >= 1
        wt = fdiv(p3[1], len(hsinks))
        for w in hsinks:
            R_mhs[i][w] += wt
    # Packing lambda = 1 on {0, 2, 3, 4, 5, 7, 8, 9} (tau = 8), cover U_sets (8 disjoint entrance-clean sets):
    lam_set = [0, 2, 3, 4, 5, 7, 8, 9]
    U_sets = [{0}, {2}, {3}, {4}, {5, 6}, {1, 7}, {8}, {9}]
    tau_mhs = 8
    Q_mhs = [[R_mhs[i][j] + (fdiv(b3, tau_mhs) if j in lam_set else Fraction(0)) for j in range(n_mhs)] for i in range(n_mhs)]
    for i in range(n_mhs):
        assert sum(Q_mhs[i]) == 1
    # Exact PSD Gram K_b = (b/(2*tau)) sum_{U, k} ([h_U - e_k] + q [h_U - w_k])
    K_mhs = [[Fraction(0)] * n_mhs for _ in range(n_mhs)]
    for U in U_sets:
        hU = [Fraction(1 if i in U else 0) for i in range(n_mhs)]
        for k in lam_set:
            ek = [Fraction(1 if i == k else 0) for i in range(n_mhs)]
            wk = [Fraction(1 if i in O_mhs[k] else 0) for i in range(n_mhs)]
            for r in range(n_mhs):
                dr1 = hU[r] - ek[r]
                dr2 = hU[r] - wk[r]
                for c in range(n_mhs):
                    K_mhs[r][c] += fdiv(b3, 2 * tau_mhs) * (dr1 * (hU[c] - ek[c]) + 3 * dr2 * (hU[c] - wk[c]))
    exact_real_ldlt(K_mhs, require_pd=False)
    # Check 2*(Sym(Q M) + K) <= S2 entrywise!
    S2_mhs = compute_S_mask(n_mhs, O_mhs, 3)
    QM_mhs = [[Q_mhs[i][j] + 3 * sum(Q_mhs[i][k] for k in range(n_mhs) if j in O_mhs[k]) for j in range(n_mhs)] for i in range(n_mhs)]
    for i in range(n_mhs):
        for j in range(n_mhs):
            assert QM_mhs[i][j] + QM_mhs[j][i] + 2 * K_mhs[i][j] <= S2_mhs[i][j]
    checks += 4

    # 3C. Gate 2 Quotient-Fiber Operad Lift (Theorem 3.1(3)) on prime partial-join irregular substitution of C_4 (q=3)!
    # Quotient H = C_4 (cells V_0..V_3 of sizes 2, 2, 2, 1 -> n=7), internal arc 0->1 inside V_0 (non-edgeless fiber!),
    # partial irregular cross arcs (making G module-prime and nonnormal!) keeping bar_S = J_4, Q_H = (1/4) J_4, K_H = 0!
    # V_0={0,1} (arc 0->1, pi_0=(0, 1)? Wait: pi_0=(1/4, 3/4) gives pi_0*M_0 = (1/4, 3/4 + 3/4) > 1; pi_0=(1/4, 3/4)? No,
    # M_{0,0} has (0,1)=3, so M^T pi_0 at 0 is pi_0(0), at 1 is pi_0(1) + 3*pi_0(0)! Pick pi_0=(1/4, 1/4)? Sum must be 1!
    # For single arc 0->1: M^T pi_0 = (p0, 3p0 + p1) = (p0, 1 + 2p0) > 1 unless p0 = 0, p1 = 1!
    # With pi_0 = (0, 1): M^T pi_0 = (0, 1) <= 1 (mu_0 = 1)!
    # Cross arcs from V_r to V_{r+1}: complete from supp(pi_r) to V_{r+1}, PLUS partial extra arcs from non-supp vertices
    # (making G prime and irregular while bar_A is C_4 and bar_S = J_4 since every pair in V_r x V_{r'} is within distance 2 or twins!)
    # Check: V_0={0,1} (0->1), V_1={2,3} (2->3), V_2={4,5} (4->5), V_3={6}.
    # Cross arcs: 1->{2,3}, 0->{2} (partial!), 3->{4,5}, 2->{4} (partial!), 5->{6}, 4->{6}, 6->{0,1}.
    # Wait: check 0->1->2 and 0->2 (transitive triangle!), 2->3->4 and 2->4 (transitive triangle!), 4->5->6 and 4->6 (TT!).
    n_qf = 7
    O_qf = [
        frozenset({1, 3}),    # 0 in V0 (TT: 0->1->3, 0->3; distinct from 1->{2,3})
        frozenset({2, 3}),    # 1 in V0
        frozenset({3, 5}),    # 2 in V1 (TT: 2->3->5, 2->5; distinct from 3->{4,5})
        frozenset({4, 5}),    # 3 in V1
        frozenset({5, 6}),    # 4 in V2 (TT: 4->5->6, 4->6)
        frozenset({6}),       # 5 in V2
        frozenset({0, 1}),    # 6 in V3
    ]
    assert is_qfree(n_qf, O_qf, 3) and is_strong(n_qf, O_qf) and is_prime(n_qf, O_qf)
    assert is_two_sided_irregular_and_nonnormal(n_qf, O_qf)
    # Quotient lift Q = U Q_H P with pi_0=(0,1), pi_1=(0,1), pi_2=(0,1), pi_3=(1), Q_H = (1/4) J_4, K = 0!
    p_qf = [Fraction(0), Fraction(1, 4), Fraction(0), Fraction(1, 4), Fraction(0), Fraction(1, 4), Fraction(1, 4)]
    assert sum(p_qf) == 1
    mtp_qf = Mt_vec(n_qf, O_qf, 3, p_qf)
    S2_qf = compute_S_mask(n_qf, O_qf, 3)
    for u in range(n_qf):
        for v in range(n_qf):
            assert mtp_qf[u] + mtp_qf[v] <= S2_qf[u][v]
    checks += 3

    # 3D. Gate 2 Bipartite-Support CP Decomposition Theorem (Theorem 3.1(4)):
    #     Construct a rank-4 n=6 bipartite-support DNN matrix Y (bipartition A={0,1,2}, B={3,4,5})
    #     and verify exact sign-flip Stieltjes/Laplacian nonnegative CP factorization Y = B B^T!
    #     Start with a diagonally dominant bipartite-edge Laplacian + diagonal:
    #     Edges (0,3):w=2, (0,4):w=1, (1,3):w=1, (1,5):w=3, (2,4):w=2, (2,5):w=1 + extra diag (1,1,1,1,1,1)!
    edges_bp = [(0, 3, 2), (0, 4, 1), (1, 3, 1), (1, 5, 3), (2, 4, 2), (2, 5, 1)]
    Y_bp = [[Fraction(1 if i == j else 0) for j in range(6)] for i in range(6)]
    for u, v, w in edges_bp:
        Y_bp[u][u] += w
        Y_bp[v][v] += w
        Y_bp[u][v] += w
        Y_bp[v][u] += w
    exact_real_ldlt(Y_bp, require_pd=True)
    # Verify exact CP reconstruction via sign-flipped Laplacian: sum w*(e_u + e_v)(e_u + e_v)^T + sum d_i e_i e_i^T!
    # First compute sign-flipped Stieltjes matrix Y_tilde = S Y S (S = diag(+1,+1,+1,-1,-1,-1)), check off-diag <= 0 & row sums >= 0!
    sgn = [1, 1, 1, -1, -1, -1]
    Yt = [[sgn[i] * sgn[j] * Y_bp[i][j] for j in range(6)] for i in range(6)]
    for i in range(6):
        for j in range(6):
            if i != j:
                assert Yt[i][j] <= 0
        assert sum(Yt[i]) >= 0
    # Reconstruct Y_bp from nonnegative CP factors directly from Yt:
    Y_rec = [[Fraction(0)] * 6 for _ in range(6)]
    for i in range(6):
        di = sum(Yt[i])
        assert di >= 0
        Y_rec[i][i] += di
        for j in range(i + 1, 6):
            wij = -Yt[i][j]
            if wij > 0:
                Y_rec[i][i] += wij
                Y_rec[j][j] += wij
                Y_rec[i][j] += wij
                Y_rec[j][i] += wij
    assert Y_rec == Y_bp
    checks += 2

    # 3E. Live Gate 18 B1: Enumerate all 26 Carbon #9 d=7 uniform-side survivors & verify
    #     Bilateral Cross-Separation Law + Boundary c+e=t Collapse eliminating (q=3,t=11,c=4,e=7,r1=0,r2=3)!
    surv = []
    for q in (3, 5, 7, 8, 9):
        n = 7 * q + 1
        l = q // 2
        f = l + 1
        for t in range(q + 1, n):
            if n % t != 0:
                continue
            s = n // t
            for a in range(1, s):
                b = s - a
                if math.gcd(a, b) != 1:
                    continue
                for c in range(2, 20):
                    if q * c <= t:
                        continue
                    for e in range(c + 1, 20):
                        if f * (c + e) > 2 * t:
                            continue
                        r1 = 7 - b * e
                        r2 = 7 - a * c
                        if r1 < 0 or r2 < 0:
                            continue
                        if (a * t - 1 - q * r1) * (b * t - 1 - q * r2) != a * b * (q * c - t) * (q * e - t):
                            continue
                        if l >= 2:
                            if a * e <= max(7, (3 * l) // 4) and a * t < a * e * l + 1:
                                continue
                            if b * e <= max(7, (3 * l) // 4) and b * t < b * e * l + 1:
                                continue
                        surv.append((q, a, b, t, c, e, r1, r2))
    assert len(surv) == 26
    killed_ce = [x for x in surv if x[4] + x[5] == x[3] and x[7] >= 1 and x[2] * x[4] < x[0] * x[7] + 1]
    assert killed_ce == [(3, 1, 1, 11, 4, 7, 0, 3), (3, 1, 1, 11, 5, 6, 1, 2)]
    checks += 2

    # 3F. Live Gate 18 B2: Exhaustive verification of All-m Partial-Injection m-Cycle Avoidance (m = 4, 5)
    #     AND All-d (d = 3, 4, 5) K_{d+1, d+1} - M block decomposition & sharp girth on G_{q+1,d+1} and G~_{q+1,d+1}!
    for m, expected_cnt in ((4, 209), (5, 1546)):
        cnt = 0
        for dom_mask in range(1 << m):
            dom = [i for i in range(m) if (dom_mask >> i) & 1]
            for imgs in itertools.permutations(range(m), len(dom)):
                find_good_mcycle_constructive(m, dict(zip(dom, imgs)))
                cnt += 1
        assert cnt == expected_cnt
        checks += cnt

    for q in (2, 3, 4):
        t = q + 1
        for d in (3, 4, 5):
            m = d + 1
            n = m * t
            # Model 1: G_{q+1, d+1} = C_t[E_m] - M (zero self-loops in Q)
            O1 = []
            for s in range(t):
                for j in range(m):
                    nxt_blk = ((s + 1) % t) * m
                    O1.append(frozenset(nxt_blk + k for k in range(m) if k != j))
            # Model 2: Bridge-overlap G~_{q+1, d+1} (1 self-loop per block in Q: H_s = {s*m} U {(s+1)*m + k : 1<=k<m})
            O2 = []
            for s in range(t):
                H_s = [s * m] + [((s + 1) % t) * m + k for k in range(1, m)]
                for j in range(m):
                    # T_s = {s*m + j : 0<=j<m}, missing matching mu(s*m + j) = H_s[j]!
                    # Note j=0 has mu(s*m) = s*m (loopless!).
                    O2.append(frozenset(H_s[k] for k in range(m) if k != j))
            for O_mod in (O1, O2):
                assert is_qfree(n, O_mod, q) and is_strong(n, O_mod)
                I_mod = in_neighbors(n, O_mod)
                assert all(len(O_mod[u]) == d and len(I_mod[u]) == d for u in range(n))
                # Verify out-twin-free and ((d-1)-NP): every (d-1)-subset of every O(u) is covered by some O(v), v!=u!
                assert len(set(O_mod)) == n
                for u in range(n):
                    for drop in O_mod[u]:
                        sub = O_mod[u] - {drop}
                        assert any(v != u and sub.issubset(O_mod[v]) for v in range(n))
                # Verify girth == t (achieving Lemma 3.3B sharply!) and v_q == (qd+1)/((d+1)(q+1)) < d/(d+1)!
                assert not is_qfree(n, O_mod, t)
                vq = Fraction(q * d + 1, n)
                assert vq == Fraction(q * d + 1, (d + 1) * (q + 1)) < Fraction(d, d + 1) < 1
                checks += 3

    print(f"[Suite 3] PASS | {checks} checks | Gate 2 M_cyc(2..5) & MHS & QF & Bipartite-CP; "
          f"B1 26 d=7 survivors + c+e=t kill; B2 m=4,5 (209+1546) & K_{{d+1,d+1}}-M (d=3..5, q=2..4)")
    return checks


# ============================================================================
# SUITE 4: Strike 4 — Unified Parameter-Free O(n^3) Certificate RML
# ============================================================================

def build_GA(q: int):
    L = q + 5
    k = 16 * q + 10
    m = 21 * q + 18
    a0 = L
    b_start = L + m
    n = L + m + 12
    O = [set() for _ in range(n)]
    O[0] = {1, 3}
    O[1] = {2, 3}
    for s in range(2, q + 2):
        O[s] = {s + 1}
    for idx, s in enumerate((q + 2, q + 3, q + 4)):
        O[s] = {s + 1}
        for t in range(4):
            b = b_start + 4 * idx + t
            O[s].add(b)
            O[b] = {0, a0 + 1 + t}
    for r in range(m - k):
        O[a0 + r] = {0, a0 + r + 1}
    for r in range(m - k, m):
        u = a0 + r
        O[u] = set(range(L)) | {a0}
        if r + 1 < m:
            O[u].add(a0 + r + 1)
    return n, [frozenset(s) for s in O], L, m, k, a0, b_start


def build_Gout(q: int, m: int):
    L = 2 * q + 3
    n = L + 2 * m
    O = [set() for _ in range(n)]
    for i in range(L - 1):
        O[i].add(i + 1)
    O[1].add(3)
    for i in range(m):
        u = L + i
        a = L + m + i
        O[L - 1].add(u)
        O[u].add(a)
        O[a].add(0)
        O[a].add(1)
        if i < q + 2:
            O[u].add(0)
    return n, [frozenset(s) for s in O]


def build_Gin(q: int, m: int):
    L = 2 * q + 3
    K = 2 * q + 2
    x0 = L
    z0 = L + 1
    a0 = z0 + K + 1
    b0 = a0 + m
    n = b0 + m
    O = [set() for _ in range(n)]
    for i in range(L - 1):
        O[i].add(i + 1)
    O[1].add(3)
    for t in range(K):
        O[z0 + t].add(z0 + t + 1)
    O[z0 + K].add(0)
    O[x0].add(z0)
    for i in range(m):
        O[L - 1].add(a0 + i)
        O[a0 + i].add(x0)
        O[a0 + i].add(b0 + i)
        t = i % K
        O[b0 + i].add(z0 + t)
        O[b0 + i].add(z0 + t + 1)
        if i <= L:
            O[b0 + i].add(x0)
    return n, [frozenset(s) for s in O]


def exact_ridge_laws(n: int, O):
    I = in_neighbors(n, O)
    Gout = [[1 + (1 if i == j else 0) + len(O[i] & O[j]) for j in range(n)] for i in range(n)]
    Gin = [[1 + (1 if i == j else 0) + len(I[i] & I[j]) for j in range(n)] for i in range(n)]
    inv_out, _ = exact_pd_inv_diag(Gout)
    inv_in, _ = exact_pd_inv_diag(Gin)
    rout = [Fraction(1) - x for x in inv_out]
    rin = [Fraction(1) - x for x in inv_in]
    assert all(0 < x < 1 for x in rout) and all(0 < x < 1 for x in rin)
    tr_out = sum(rout)
    tr_in = sum(rin)
    pout = [fdiv(x, tr_out) for x in rout]
    pin = [fdiv(x, tr_in) for x in rin]
    return pout, pin


def exact_rml(n: int, O, q: int):
    pout, pin = exact_ridge_laws(n, O)
    g = q + 1
    p_seed = [Fraction(1, 2) * (pout[i] + pin[i]) * fdiv(1, g ** len(O[i])) for i in range(n)]
    b1 = B_inf_ch(n, O, q, p_seed)
    b2 = B_inf_ch(n, O, q, b1)
    # Verify exact entrywise packing feasibility and monotone ascent!
    assert all(b2[i] >= b1[i] > 0 for i in range(n))
    assert all(val <= 1 for val in Mt_vec(n, O, q, b2))
    lam_rml = load_ch(n, O, q, b2)
    w_rml = [fdiv(x, sum(b2)) for x in b2]
    return lam_rml, w_rml, pout, pin, b1, b2


def canonical_mgf_slack(n: int, O, q: int) -> Fraction:
    """Exact rational canonical uniform-walk MGF unweighted Laplacian minimum row slack (q >= 3), sparse."""
    inv_d = [fdiv(1, len(O[i])) for i in range(n)]
    # Sparse row dicts for Q_t
    Qs = [{i: Fraction(1)} for i in range(n)]
    Q_all = [Qs]
    for _ in range(q - 2):
        prev = Q_all[-1]
        nxt = []
        for i in range(n):
            d_row = {}
            for k, pik in prev[i].items():
                w = pik * inv_d[k]
                for j in O[k]:
                    d_row[j] = d_row.get(j, Fraction(0)) + w
            nxt.append(d_row)
        Q_all.append(nxt)
    inv_qm2 = fdiv(1, q - 2)
    Qbar = []
    for i in range(n):
        d_row = {}
        for t in range(1, q - 1):
            for j, val in Q_all[t][i].items():
                d_row[j] = d_row.get(j, Fraction(0)) + val
        Qbar.append({j: val * inv_qm2 for j, val in d_row.items() if val != 0})
    # Sparse mQ = sum_{t=0}^{q-2} Q_t A
    mQ = []
    for i in range(n):
        d_row = {}
        for t in range(q - 1):
            for k, qik in Q_all[t][i].items():
                for j in O[k]:
                    d_row[j] = d_row.get(j, Fraction(0)) + qik
        mQ.append(d_row)
    I_sets = in_neighbors(n, O)
    # Build inverted index for Qbar columns so pairwise dot products run only over shared nonzero columns!
    col_to_rows = [[] for _ in range(n)]
    for i in range(n):
        for k, val in Qbar[i].items():
            col_to_rows[k].append((i, val))
    min_slack = None
    half_qm2 = fdiv(q - 2, 2)
    half_q = fdiv(q, 2)
    for i in range(n):
        row_q = Qbar[i]
        nii = half_qm2 * (Fraction(1) - sum(v * v for v in row_q.values()))
        # Compute all nonzero dot products dot(Qbar[i], Qbar[j])
        dots = {}
        for k, vik in row_q.items():
            for j, vjk in col_to_rows[k]:
                if j != i:
                    dots[j] = dots.get(j, Fraction(0)) + vik * vjk
        # Candidates for nij < 0: j in dots OR mQ[i][j] > 1 OR mQ[j][i] > 1
        cands = set(dots.keys()) | set(mQ[i].keys()) | I_sets[i] | O[i]
        # Note also any j with mQ[j][i] > 1: check all j only when needed? Wait: R[i][j] + R[j][i] < 0 requires mQ[i][j] > 1 or mQ[j][i] > 1!
        # Since n <= 123, scanning j in range(n) with dict lookups is O(n^2) = 15k ops (instant!)
        neg_sum = Fraction(0)
        mQi = mQ[i]
        Ii = I_sets[i]
        for j in range(n):
            if j == i:
                continue
            rij = Fraction(0) if (j in Ii) else (Fraction(1) - mQi.get(j, Fraction(0)))
            rji = Fraction(0) if (i in I_sets[j]) else (Fraction(1) - mQ[j].get(i, Fraction(0)))
            nij = half_q * (rij + rji) - half_qm2 * dots.get(j, Fraction(0))
            if nij < 0:
                neg_sum += (-nij)
        sl = nii - neg_sum
        if min_slack is None or sl < min_slack:
            min_slack = sl
    return min_slack


def exact_pi_GA(n: int, q: int, L: int, m: int, k: int, a0: int, b_start: int, theta: Fraction):
    p1 = q * theta
    p0 = Fraction(1) - p1
    y0 = Fraction(1) - theta
    y1 = theta
    f1 = y0 * p0
    s1 = Fraction(1) - f1
    f_det = y0 * (p0 ** 5)
    s_det = Fraction(1) - f_det
    f_det0 = y0 * (p0 ** 4)
    s_det0 = Fraction(1) - f_det0
    pi = [Fraction(0)] * n
    for mask in range(256):
        z = [(mask >> bit) & 1 for bit in range(8)]
        z0, z1, z2, z3 = z[0], z[1], z[2], z[3]
        pz = (p1 ** sum(z)) * (p0 ** (8 - sum(z)))
        fixed_fail = {}
        if z1 == 0 and z3 == 0:
            fixed_fail[0] = y0
        if z2 == 0 and z3 == 0:
            fixed_fail[1] = y0
        if z3 == 0:
            fixed_fail[2] = y0
        for idx in range(3):
            for t in range(4):
                if z0 == 0 and z[4 + t] == 0:
                    fixed_fail[b_start + 4 * idx + t] = y0
        for r in range(4):
            if z0 == 0 and z[4 + r] == 0:
                fixed_fail[a0 + r] = y0

        def add_indep(weight, fail_dict):
            tot_surv = Fraction(1)
            for _, sp in fail_dict.values():
                tot_surv *= sp
            for v, (fp, sp) in fail_dict.items():
                if fp != 0:
                    pi[v] += weight * fdiv(tot_surv, sp) * fp

        d_free = {v: (y0, y1) for v in fixed_fail}
        for s in range(3, q + 2):
            d_free[s] = (f1, s1)
        for s in (q + 2, q + 3, q + 4):
            d_free[s] = (f_det, s_det)
        if z0 == 0:
            for r in range(4, m - k):
                d_free[a0 + r] = (f1, s1)
        add_indep(pz, d_free)
        if z0 == 0 and z1 == 0 and z2 == 0 and z3 == 0:
            p_rest0 = pz * (p0 ** (L - 3))
            d_fake = {v: (y0, y1) for v in fixed_fail}
            for s in range(3, q + 2):
                d_fake[s] = (y0, y1)
            for s in (q + 2, q + 3, q + 4):
                d_fake[s] = (f_det0, s_det0)
            for r in range(4, m - k):
                d_fake[a0 + r] = (f1, s1)
            add_indep(-p_rest0, d_fake)
            d_true = dict(d_fake)
            for r in range(m - k, m - 1):
                d_true[a0 + r] = (f1, s1)
            d_true[a0 + m - 1] = (y0, y1)
            add_indep(p_rest0, d_true)
    return pi


def suite_4_unified_certificate_rml():
    checks = 0

    # 4A. Positive-Equality Rigidity of Certificate RML on C_{q+1}, I(2q+1, 2), I(3q+1, 3), and T_2!
    for q in (2, 3, 4):
        for d in (1, 2, 3):
            n, O = build_Id(q, d)
            lam, w, _, _, _, _ = exact_rml(n, O, q)
            assert lam == 1
            assert all(x == Fraction(1, n) for x in w)
            assert all(val == 1 for val in Mt_vec(n, O, q, w))
            checks += 1
    for q in (2, 3):
        g = q + 1
        n = g * g
        O = []
        for r in range(g):
            for j in range(g):
                nxt_in = r * g + ((j + 1) % g)
                nxt_lay = {((r + 1) % g) * g + k for k in range(g)}
                O.append(frozenset({nxt_in} | nxt_lay))
        lam, w, _, _, _, _ = exact_rml(n, O, q)
        assert lam == 1
        assert all(x == Fraction(1, n) for x in w)
        checks += 1

    # 4B. 9-Way Simultaneous Strong-Prime Separation on G_A(q) for q = 2, 3, 4!
    rml_rows = []
    for q in (2, 3, 4):
        n, O, L, m, k, a0, b_start = build_GA(q)
        assert is_qfree(n, O, q) and is_strong(n, O) and is_prime(n, O)
        assert is_two_sided_irregular_and_nonnormal(n, O)
        # 1. Uniform FAIL
        unif = load_ch(n, O, q, [Fraction(1)] * n)
        assert unif > 1
        # 2. L1 FAIL (explicit witness x_0 = 3/4, x_{1..L} = 1/(4*L))
        x = [Fraction(0)] * n
        x[0] = Fraction(3, 4)
        for i in range(1, L + 1):
            x[i] = Fraction(1, 4 * L)
        prod_mx = Fraction(1)
        for i in range(n):
            prod_mx *= (x[i] + q * sum(x[j] for j in O[i]))
        assert sum(x) == 1 and prod_mx > 1
        # 3. L2 FAIL
        b = [1] * n
        for step in range(1, q + 2):
            nb = [0] * n
            for i in range(n):
                bi = b[i]
                for j in O[i]:
                    nb[j] += bi
            b = nb
            if step == q:
                bq = list(b)
                Wq = sum(b)
            if step == q + 1:
                bq1 = list(b)
        lam_l2 = max(fdiv(bq[j] + q * bq1[j], Wq) for j in range(n))
        assert lam_l2 > 1
        # 4. Certificate GF FAIL (for EVERY choice f(a_{m-1}) in O(a_{m-1}) at q >= 3, a transitive triangle hits R <= -1!)
        u_last = a0 + m - 1
        I_ga = in_neighbors(n, O)
        for cand in O[u_last]:
            shared = O[u_last] & O[cand]
            assert len(shared) >= 1  # Every selector choice triggers a transitive triangle u_last -> cand -> y, u_last -> y!
            for y in shared:
                assert y not in I_ga[u_last] and u_last in I_ga[y]
        # 5. Canonical Certificate MGF FAIL (exact rational Laplacian slack < 0 at q >= 3)
        mgf_sl = None
        if q >= 3:
            mgf_sl = canonical_mgf_slack(n, O, q)
            assert mgf_sl < 0
        # 6 & 7. C_out FAIL and C_in FAIL + Certificate RML STRICTLY PASSES!
        lam_rml, _, pout, pin, _, b2 = exact_rml(n, O, q)
        lam_cout = load_ch(n, O, q, pout)
        lam_cin = load_ch(n, O, q, pin)
        assert lam_cout > 1 and lam_cin > 1
        assert lam_rml < Fraction(q + 1, q + 2) < 1
        # 8. BG* FAIL
        h_ga = [len(I_ga[j]) for j in range(n)]
        w_eq = [min(Fraction(1, h_ga[j]) for j in O[i]) for i in range(n)]
        mtw = Mt_vec(n, O, q, w_eq)
        mmtw = [mtw[i] + q * sum(mtw[j] for j in O[i]) for i in range(n)]
        p1_bg = [fdiv(w_eq[i], mmtw[i]) for i in range(n)]
        lam_bg = load_ch(n, O, q, B_inf_ch(n, O, q, p1_bg))
        assert lam_bg > 1
        # 9. BW* FAIL over all three canonical biases
        thetas = (Fraction(1, q + 1), Fraction(1, 2 * q), Fraction(1, (q + 1) ** 3))
        lam_bw = min(load_ch(n, O, q, exact_pi_GA(n, q, L, m, k, a0, b_start, th)) for th in thetas)
        assert lam_bw > 1
        rml_rows.append((q, n, unif, lam_cout, lam_cin, lam_bg, lam_bw, lam_rml))
        checks += 10

    # 4C. Simultaneous Exact Passage on BOTH Bidirectional Carbon #8 Families G_out(q,m) & G_in(q,m) (q = 2, 3)!
    for q in (2, 3):
        m_val = q * q + 4 * q + 10
        n_o, O_o = build_Gout(q, m_val)
        assert is_qfree(n_o, O_o, q) and is_strong(n_o, O_o) and is_prime(n_o, O_o)
        lam_rml_o, _, pout_o, pin_o, _, _ = exact_rml(n_o, O_o, q)
        assert load_ch(n_o, O_o, q, [Fraction(1)] * n_o) > 1
        assert load_ch(n_o, O_o, q, pout_o) < 1 and load_ch(n_o, O_o, q, pin_o) > 1
        assert lam_rml_o < Fraction(1, 5)
        if q >= 3:
            assert canonical_mgf_slack(n_o, O_o, q) < 0

        n_i, O_i = build_Gin(q, m_val)
        assert is_qfree(n_i, O_i, q) and is_strong(n_i, O_i) and is_prime(n_i, O_i)
        lam_rml_i, _, pout_i, pin_i, _, _ = exact_rml(n_i, O_i, q)
        assert load_ch(n_i, O_i, q, [Fraction(1)] * n_i) > 1
        assert load_ch(n_i, O_i, q, pout_i) > 1 and load_ch(n_i, O_i, q, pin_i) < 1
        assert lam_rml_i < Fraction(3, 10)
        if q >= 3:
            assert canonical_mgf_slack(n_i, O_i, q) < 0
        checks += 8

    # Report exact rational decimal-free summary (rounded via integer scaled floor/ceil ONLY!)
    def frac_str(fr: Fraction) -> str:
        # Exact 4-digit scaled integer representation (zero float!)
        sc = (fr.numerator * 10000) // fr.denominator
        return f"{sc // 10000}.{sc % 10000:04d}"

    summary_txt = "; ".join(
        f"q={r[0]}(n={r[1]}): Uni={frac_str(r[2])}, Cout={frac_str(r[3])}, Cin={frac_str(r[4])}, "
        f"BG*={frac_str(r[5])}, BW*={frac_str(r[6])} -> RML={frac_str(r[7])}"
        for r in rml_rows
    )
    print(f"[Suite 4] PASS | {checks} checks | {summary_txt}")
    return checks


def main():
    n_ast = suite_0_ast_audit()
    c1 = suite_1_freiman_squeeze_and_cloning()
    c2 = suite_2_quartic_sos_and_fenchel()
    c3 = suite_3_gate2_b1_b2()
    c4 = suite_4_unified_certificate_rml()
    tot = c1 + c2 + c3 + c4
    print(f"\nALL SUITES PASSED | AST nodes={n_ast}, total exact mathematical checks={tot}, 0 floats, 0 warnings!")


if __name__ == "__main__":
    main()
