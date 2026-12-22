"""
neon_hodge_datg_round7_lab.py
=============================
Round 7 (Global Analytic / Resolvent / Operator / Polarization DATG Pivot)
Standalone verification lab for Theorems 34-37 and Barriers 8-9.

Sections:
  1. Theorem 34: Block Upper-Triangularity, Exact sigma^2-Free Global Operator
     Identity D = (3/4)g(1-2g) - (1/4)Z + 3 tr(Gtilde K^T K), and Exact
     Odd/Even Accretive Log-Det Identities (hAccretive on 0 <= R < 1/a).
  2. Barrier 8: Exact 4x4 Normal Hexagonal Pseudo-Spectrum with hAccretive
     at z=3,4, dominant Perron root a=0.36, T_k > 0 for all k>=1, yet D < 0.
  3. Theorem 35: Exact One-Line Global Polarized-Path Identity
       2 T_3 - (3a-1)^2 = (<min(P, P^T), W>_X - (3a-1)^2) + gapU
     (4 equivalent algebraic forms + SymPy verification + C4[H] renormalization
     covariance + All-q q in {3..7} + Real-Axis Polarized Resolvent Wall).
  4. Theorem 36 & Barrier 9: Bilinear Polarization 2L(C) >= (3a-1)^2,
     Global Monotone Frank-Wolfe Matrix Flow dC/dt = F(C) - C, and exact
     failure boundaries (Trilinear polarization, no-antisymmetry, decoupled G').
  5. Theorem 37 & Master Layer-Cake / Subgraph 2-Path Law:
       E[W min(T, P, P^T)] >= T(2(3a-1) - T)  <=>  <E, min(P, P^T)>_X >= (rho/2 - g)_+^2
     including SymPy proof of regular-tournament clique theorem (p in [0, 1]),
     exhaustive circulants n=5..12, hard benchmark suite, and adversarial
     subgradient Frank-Wolfe verification across regular + irregular kernels.
"""

import math
from itertools import product
import numpy as np
import sympy as sp
from scipy.linalg import det, eigvalsh
from scipy.optimize import linprog


# ==============================================================================
# Benchmark Graph & Soft-Kernel Builders
# ==============================================================================
def make_C4_blowup(m: int, d_in: int, half_diag: bool = True):
    n = 4 * m
    C = np.zeros((n, n))
    for b in range(4):
        nb = (b + 1) % 4
        C[b * m:(b + 1) * m, nb * m:(nb + 1) * m] = 1.0
        for i in range(m):
            for s in range(1, d_in + 1):
                C[b * m + i, b * m + (i + s) % m] = 1.0
            if half_diag:
                C[b * m + i, b * m + i] = 0.5
    return C, np.ones(n) / n


def make_circulant(n: int, S_out, half_diag: bool = True):
    C = np.zeros((n, n))
    for i in range(n):
        for s in S_out:
            C[i, (i + s) % n] = 1.0
        if half_diag:
            C[i, i] = 0.5
    return C, np.ones(n) / n


def orient_from_G(G: np.ndarray, x: np.ndarray, seed: int = 0):
    n = len(x)
    d = G @ x
    g = float(x @ d)
    W = 1.0 - G
    np.fill_diagonal(W, 0.0)
    rng = np.random.default_rng(seed)
    U = rng.uniform(-1.0, 1.0, (n, n))
    U = 0.5 * (U - U.T)
    U = np.clip(U, -W, W)
    target = d - g
    for _ in range(3000):
        r = U @ x - target
        U = U - (r[:, None] - r[None, :])
        U = np.clip(U, -W, W)
    C = 0.5 * (W + U)
    np.fill_diagonal(C, 0.5)
    assert np.max(np.abs(C @ x - 0.5 * (1.0 - g))) < 1e-11
    return C, x


def make_18v_6reg_K7():
    n = 18
    G = np.zeros((n, n))
    B, S, E, R = [0, 1], [2, 3, 4, 5, 6], [7, 8, 9, 10], list(range(11, 18))
    G[0, 1] = G[1, 0] = 1.0
    for i in B + E:
        for j in S:
            G[i, j] = G[j, i] = 1.0
    G[7, 8] = G[8, 7] = 1.0
    G[9, 10] = G[10, 9] = 1.0
    for i in R:
        for j in R:
            if i != j:
                G[i, j] = 1.0
    assert np.allclose(G.sum(axis=1), 6.0)
    return G


def make_12v_4reg_K5():
    n = 12
    G = np.zeros((n, n))
    B, S, E, R = [0, 1], [2, 3, 4], [5, 6], [7, 8, 9, 10, 11]
    G[0, 1] = G[1, 0] = 1.0
    G[5, 6] = G[6, 5] = 1.0
    for i in B + E:
        for j in S:
            G[i, j] = G[j, i] = 1.0
    for i in R:
        for j in R:
            if i != j:
                G[i, j] = 1.0
    assert np.allclose(G.sum(axis=1), 4.0)
    return G


def make_K4xK3_union_K6():
    n = 18
    G = np.zeros((n, n))
    for i in range(4):
        for j in range(3):
            u = 3 * i + j
            for i2 in range(4):
                for j2 in range(3):
                    v = 3 * i2 + j2
                    if (i == i2) != (j == j2):
                        G[u, v] = 1.0
    for i in range(12, 18):
        for j in range(12, 18):
            if i != j:
                G[i, j] = 1.0
    assert np.allclose(G.sum(axis=1), 5.0)
    return G


def make_irreg_K9_K6_K3():
    n = 18
    G = np.zeros((n, n))
    for bl in [range(0, 9), range(9, 15), range(15, 18)]:
        for i in bl:
            for j in bl:
                if i != j:
                    G[i, j] = 1.0
    return G


def make_C3_blowup_continuum():
    # 3-block directed 3-cycle C_3 (n=6, 2 vertices per block, zero diagonal inside blocks)
    n = 6
    C = np.zeros((n, n))
    for b in range(3):
        nb = (b + 1) % 3
        C[2 * b:2 * (b + 1), 2 * nb:2 * (nb + 1)] = 1.0
    return C, np.ones(n) / n


def solve_lp_C(n: int, a: float, x: np.ndarray, cost: np.ndarray, diag_mode: str = "half"):
    A_ub = []
    b_ub = []
    for i in range(n):
        for j in range(i + 1, n):
            row = np.zeros(n * n)
            row[i * n + j] = 1.0
            row[j * n + i] = 1.0
            A_ub.append(row)
            b_ub.append(1.0)
    A_eq = np.zeros((n, n * n))
    for i in range(n):
        for j in range(n):
            A_eq[i, i * n + j] = x[j]
    if diag_mode == "half":
        bounds = [(0.5, 0.5) if i == j else (0.0, 1.0) for i in range(n) for j in range(n)]
    elif diag_mode == "zero":
        bounds = [(0.0, 0.0) if i == j else (0.0, 1.0) for i in range(n) for j in range(n)]
    else:
        bounds = [(0.0, 0.5) if i == j else (0.0, 1.0) for i in range(n) for j in range(n)]
    res = linprog(
        cost.ravel(),
        A_ub=np.array(A_ub),
        b_ub=np.array(b_ub),
        A_eq=A_eq,
        b_eq=np.full(n, a),
        bounds=bounds,
        method="highs",
    )
    return None if not res.success else res.x.reshape(n, n)


def F_Cinf_exact(R: float, a: float, K_modes: int = 30000) -> float:
    ks = np.arange(1, K_modes + 1, dtype=float)
    th = 2.0 * np.pi * ks * a
    re_l = np.sin(th) / (2.0 * np.pi * ks)
    im_l = (1.0 - np.cos(th)) / (2.0 * np.pi * ks)
    terms = np.log((1.0 - R * re_l) ** 2 + (R * im_l) ** 2) + 2.0 * R * re_l
    return -math.log(1.0 - R * a) - R * a - float(np.sum(terms))


# ==============================================================================
# SECTION 1: Theorem 34 — Block Triangularity, sigma^2-Free Operator Identity,
#            and Exact Odd/Even Accretive Log-Det Identities (hAccretive)
# ==============================================================================
def run_section_1():
    print("=" * 78)
    print("SECTION 1: Theorem 34 — Accretive Odd/Even Log-Det & sigma^2-Free Operator ID")
    print("=" * 78)

    G18 = make_18v_6reg_K7()
    Girr = make_irreg_K9_K6_K3()
    Grook = make_K4xK3_union_K6()
    suite = [
        ("C16 = C4[C4]", *make_C4_blowup(4, 1)),
        ("C28 = C4[C7]", *make_C4_blowup(7, 2)),
        ("C36 = C4[C9]", *make_C4_blowup(9, 3)),
        ("C200^72", *make_circulant(200, range(1, 73))),
        ("C16_Barrier3", *make_circulant(16, [1, 3, 5, 6, 7, 14])),
        ("K4xK3 U K6 (18v)", *orient_from_G(Grook, np.ones(18) / 18, seed=1)),
        ("18v 6-reg K7", *orient_from_G(G18, np.ones(18) / 18, seed=1)),
        ("Irreg K9+K6+K3", *orient_from_G(Girr, np.ones(18) / 18, seed=2)),
        ("Irreg (0.9G)", *orient_from_G(0.9 * Girr, np.ones(18) / 18, seed=2)),
    ]

    max_tri_err = 0.0
    max_op_err = 0.0
    max_odd_err = 0.0
    max_even_err = 0.0

    for name, C, x in suite:
        n = len(x)
        v = np.sqrt(x)
        M = (v[:, None] * C) * v[None, :]
        G = 1.0 - C - C.T
        Gt = (v[:, None] * G) * v[None, :]
        K = 0.5 * (M - M.T)
        a = float(x @ (C @ x))
        d = G @ x
        g = float(x @ d)
        sig2 = float(x @ ((d - g) ** 2))
        P1 = np.outer(v, v)
        Q1 = np.eye(n) - P1

        # 1a. Block upper-triangularity: Q1 M v = 0, M^T v = a v - u, T_k = a^k + tr(B^k)
        u = (d - g) * v
        err_Mv = float(np.linalg.norm(M @ v - a * v))
        err_MTv = float(np.linalg.norm(M.T @ v - (a * v - u)))
        B = Q1 @ M @ Q1
        B_check = -0.5 * (Q1 @ Gt @ Q1) + (Q1 @ K @ Q1)
        err_B = float(np.linalg.norm(B - B_check))
        Mk, Bk = np.eye(n), np.eye(n)
        for k in range(1, 6):
            Mk = Mk @ M
            Bk = Bk @ B
            err_tk = abs(float(np.trace(Mk)) - (a ** k + float(np.trace(Bk))))
            max_tri_err = max(max_tri_err, err_Mv, err_MTv, err_B, err_tk)

        # 1b. Exact sigma^2-free operator identity: D = (3/4)g(1-2g) - (1/4)Z + 3 tr(Gtilde K^T K)
        Z = float(np.trace(Gt @ Gt @ Gt))
        T3 = float(np.trace(M @ M @ M))
        D = 2.0 * T3 - (3.0 * a - 1.0) ** 2
        rhs_op = 0.75 * g * (1.0 - 2.0 * g) - 0.25 * Z + 3.0 * float(np.trace(Gt @ K.T @ K))
        err_op = abs(D - rhs_op)
        max_op_err = max(max_op_err, err_op)

        # 1c. Exact Odd/Even Accretive Log-Det Identities for R in {0.5, 1.5, 2.0} (< 1/a)
        GP = Q1 @ Gt @ Q1
        KP = Q1 @ K @ Q1
        for R in [0.5, 1.5, 2.0]:
            if R * a >= 0.98:
                continue
            Lm = np.eye(n) - 0.5 * R * GP
            Lp = np.eye(n) + 0.5 * R * GP
            ev_m, Um = np.linalg.eigh(Lm)
            ev_p, Up = np.linalg.eigh(Lp)
            # hAccretive guarantees BOTH Lm > 0 and Lp > 0!
            assert ev_m[0] > 0.0 and ev_p[0] > 0.0
            Lm_isq = (Um * (1.0 / np.sqrt(ev_m))) @ Um.T
            Lp_isq = (Up * (1.0 / np.sqrt(ev_p))) @ Up.T
            AR = R * (Lm_isq @ KP @ Lm_isq)
            ER = R * (Lp_isq @ KP @ Lp_isq)

            ld_plus = math.log(det(np.eye(n) + R * M).real)
            ld_minus = math.log(det(np.eye(n) - R * M).real)
            ld_Lm = math.log(det(Lm).real)
            ld_Lp = math.log(det(Lp).real)
            ld_A = 0.5 * math.log(det(np.eye(n) + AR.T @ AR).real)
            ld_E = 0.5 * math.log(det(np.eye(n) + ER.T @ ER).real)

            lhs_odd = ld_plus - ld_minus
            rhs_odd = math.log((1.0 + a * R) / (1.0 - a * R)) + (ld_Lm - ld_Lp) + (ld_A - ld_E)
            lhs_even = -(ld_plus + ld_minus)
            rhs_even = -(math.log(1.0 - (a * R) ** 2) + (ld_Lm + ld_Lp) + (ld_A + ld_E))
            max_odd_err = max(max_odd_err, abs(lhs_odd - rhs_odd))
            max_even_err = max(max_even_err, abs(lhs_even - rhs_even))
            # Even trace sum = sum_{m>=1} (2 T_{2m} / (2m)) R^{2m} >= 0 => ld_A + ld_E <= -log(1-a^2 R^2) - log det(I - R^2 GP^2 / 4)
            assert lhs_even >= -1e-12

        print(f"  [{name:17s}] a={a:.4f} sig2={sig2:.5f} D={D:+.6f} | op_err={err_op:.1e}")

    assert max_tri_err < 1e-13 and max_op_err < 1e-14 and max_odd_err < 1e-13 and max_even_err < 1e-13
    print(f"  PASS Section 1: max_tri_err={max_tri_err:.2e}, max_op_err={max_op_err:.2e}, "
          f"max_odd_err={max_odd_err:.2e}, max_even_err={max_even_err:.2e}\n")


# ==============================================================================
# SECTION 2: Barrier 8 — Exact 4x4 Normal Hexagonal Pseudo-Spectrum Barrier
# ==============================================================================
def run_section_2():
    print("=" * 78)
    print("SECTION 2: Barrier 8 — Exact 4x4 Normal Hexagonal Pseudo-Spectrum Barrier")
    print("=" * 78)

    # Symbolic + exact rational verification at a = 9/25 = 0.36, g = 7/25 = 0.28
    a_s = sp.Rational(9, 25)
    g_s = 1 - 2 * a_s  # 7/25
    target_T3 = sp.Rational(1, 4) * (3 * a_s - 1) ** 2  # (1/2) * (3a-1)^2 / 2
    beta_sq = (a_s ** 3 + g_s ** 3 / 8 - target_T3) / (3 * g_s)
    # T1 = a + g/2 = 1/2; T2 = a^2 + 3 g^2 / 4 - 2 beta^2; T3 = target_T3
    T1_s = sp.simplify(a_s + g_s / 2)
    T2_s = sp.simplify(a_s ** 2 + sp.Rational(3, 4) * g_s ** 2 - 2 * beta_sq)
    T3_s = sp.simplify(a_s ** 3 + g_s ** 3 / 8 - 3 * g_s * beta_sq)
    sub_mod_sq = sp.simplify(g_s ** 2 / 4 + beta_sq)
    D_s = sp.simplify(2 * T3_s - (3 * a_s - 1) ** 2)

    assert T1_s == sp.Rational(1, 2)
    assert T2_s > 0 and T3_s > 0 and D_s < 0
    assert sub_mod_sq < a_s ** 2  # strictly dominant Perron root a > |mu_{1,2}| > |mu_3| = g/2!
    # Check Sym(I + 4 M) >= (1 - 2 g) I = 11/25 I > 0!
    acc4_min = sp.simplify(1 - 2 * g_s)
    assert acc4_min == sp.Rational(11, 25) > 0

    # Numerical check of T_k > 0 for all k = 1..60 (and since 2|mu_1|^k + (g/2)^k < a^k for k >= 6, T_k > 0 for ALL k >= 1!)
    a_f, g_f, beta_f = float(a_s), float(g_s), math.sqrt(float(beta_sq))
    M_h = np.array([
        [a_f, 0.0, 0.0, 0.0],
        [0.0, 0.5 * g_f, beta_f, 0.0],
        [0.0, -beta_f, 0.5 * g_f, 0.0],
        [0.0, 0.0, 0.0, -0.5 * g_f],
    ])
    S_h = 0.5 * (M_h + M_h.T)
    min_acc3 = float(np.min(eigvalsh(np.eye(4) + 3.0 * S_h)))
    min_acc4 = float(np.min(eigvalsh(np.eye(4) + 4.0 * S_h)))
    Mk = np.eye(4)
    Ts = []
    for k in range(1, 61):
        Mk = Mk @ M_h
        Ts.append(float(np.trace(Mk)))
    assert min(Ts) > 0.0
    # Verify rigorous tail dominance for all k >= 6: 2 |mu_1|^k + (g/2)^k < a^k!
    r1 = math.sqrt(float(sub_mod_sq))
    assert 2.0 * (r1 ** 6) + (0.5 * g_f) ** 6 < a_f ** 6
    assert r1 < a_f and 0.5 * g_f < a_f

    gqs = []
    for q in range(3, 8):
        h = max(0.0, q * a_f - 1.0)
        lhs = sum((h ** (q - j) / math.factorial(q - j)) * (Ts[j - 1] / j) for j in range(3, q + 1))
        rhs = h ** (q - 1) / math.factorial(q)
        gqs.append(lhs - rhs)
    assert gqs[0] < 0 and gqs[1] < 0

    print(f"  Exact rational M_hex: a={a_s}, g={g_s}, beta^2={beta_sq} (beta={beta_f:.6f})")
    print(f"  T1={T1_s}, T2={T2_s} ({float(T2_s):.6f}), T3={T3_s} ({float(T3_s):.6f}), D={D_s} ({float(D_s):+.6f}) < 0")
    print(f"  Perron dominance: |mu_1|={r1:.6f} < a={a_f:.4f}; 2|mu_1|^6+(g/2)^6 < a^6 => T_k > 0 for ALL k >= 1!")
    print(f"  Accretivity: min eig Sym(I+3M)={min_acc3:.4f}, Sym(I+4M)={min_acc4:.4f} (= {acc4_min}) > 0")
    print(f"  Fredholm-Binomial G_q(3..7) = {[round(v, 6) for v in gqs]}")
    print("  PASS Section 2: Pure-spectrum / pure-hAccretive / all-T_k>0 barrier rigorously verified!\n")


# ==============================================================================
# SECTION 3: Theorem 35 — Exact One-Line Polarized-Path & All-q Resolvent Reduction
# ==============================================================================
def run_section_3():
    print("=" * 78)
    print("SECTION 3: Theorem 35 — Exact Global Polarized-Path & All-q Resolvent Reduction")
    print("=" * 78)

    # 3a. Symbolic identity verification of the algebraic equivalence of forms (1)-(4)
    a_s, g_s, sig2_s, Z_s, Sin_s, minFW_s, minPW_s = sp.symbols("a g sig2 Z Sin minFW minPW")
    # Using g = 1 - 2a: verify a(1 - g) - a^2 - 2 a g + g^2 = (3a - 1)^2!
    poly_diff = sp.simplify(a_s * (1 - (1 - 2 * a_s)) - a_s ** 2 - 2 * a_s * (1 - 2 * a_s) + (1 - 2 * a_s) ** 2 - (3 * a_s - 1) ** 2)
    assert poly_diff == 0
    print("  SymPy check: a(1-g) - a^2 - 2ag + g^2 - (3a-1)^2 == 0 (EXACT!)")

    # 3b. Numerical verification of all 4 forms of N_self AND renormalization covariance N_self(C4[H]) = N_self(H)/16
    G18 = make_18v_6reg_K7()
    G12 = make_12v_4reg_K5()
    Grook = make_K4xK3_union_K6()
    Girr = make_irreg_K9_K6_K3()
    suite = [
        ("C16 = C4[C4]", *make_C4_blowup(4, 1)),
        ("C28 = C4[C7]", *make_C4_blowup(7, 2)),
        ("C36 = C4[C9]", *make_C4_blowup(9, 3)),
        ("C200^72", *make_circulant(200, range(1, 73))),
        ("C3_cont (a=1/3)", *make_C3_blowup_continuum()),
        ("C16_Barrier3", *make_circulant(16, [1, 3, 5, 6, 7, 14])),
        ("K4xK3 U K6", *orient_from_G(Grook, np.ones(18) / 18, seed=1)),
        ("12v 4-reg K5", *orient_from_G(G12, np.ones(12) / 12, seed=1)),
        ("18v 6-reg K7", *orient_from_G(G18, np.ones(18) / 18, seed=1)),
        ("18v K7 (0.9G)", *orient_from_G(0.9 * G18, np.ones(18) / 18, seed=1)),
        ("Irreg K9+K6+K3", *orient_from_G(Girr, np.ones(18) / 18, seed=2)),
        ("Irreg (0.9G)", *orient_from_G(0.9 * Girr, np.ones(18) / 18, seed=2)),
    ]

    max_id_err = 0.0
    for name, C, x in suite:
        n = len(x)
        v = np.sqrt(x)
        a = float(x @ (C @ x))
        G = 1.0 - C - C.T
        W = C + C.T
        U = C - C.T
        d = G @ x
        g = float(x @ d)
        sig2 = float(x @ ((d - g) ** 2))
        P = C @ (x[:, None] * C)
        A = C @ (x[:, None] * C.T)
        F = C @ (x[:, None] * G)
        Gt = (v[:, None] * G) * v[None, :]
        Ut = (v[:, None] * U) * v[None, :]
        Z = float(np.trace(Gt @ Gt @ Gt))
        Sin = float(x @ (G * A) @ x)
        T3 = float(np.trace((C * x[None, :]) @ (C * x[None, :]) @ (C * x[None, :])))
        D = 2.0 * T3 - (3.0 * a - 1.0) ** 2

        # Form 1: <min(P, P^T), W>_X - (3a - 1)^2
        f1 = float(x @ (W * np.minimum(P, P.T)) @ x) - (3.0 * a - 1.0) ** 2
        # Form 3: S_in + <min(F, F^T), W>_X + 2 sig2 - Z
        f3 = Sin + float(x @ (W * np.minimum(F, F.T)) @ x) + 2.0 * sig2 - Z
        # Form 4 (exact general Lyapunov / L1-anticommutator form!):
        # Note 2*(F_ij - F_ji) = (d_j - d_i) + (U X G + G X U)_ij
        anticomm = U @ (x[:, None] * G) + G @ (x[:, None] * U)
        l1_term = float(x @ (W * np.abs((d[None, :] - d[:, None]) + anticomm)) @ x)
        f4 = 0.75 * g * (1.0 - 2.0 * g) - 0.25 * Z + 0.5 * sig2 + 0.25 * float(np.trace(Gt @ Ut.T @ Ut)) - 0.25 * l1_term
        # gapU >= 0
        P_skew = 0.5 * (P - P.T)
        gapU = float(x @ (np.abs(P_skew) * W - P_skew * U) @ x)
        assert gapU >= -1e-15
        err1 = abs(f1 - f3)
        err2 = abs(f1 - f4)
        err3 = abs(D - (f1 + gapU))
        max_id_err = max(max_id_err, err1, err2, err3)
        assert f1 >= -1e-13, f"Violation on {name}: {f1}"

        # All-q q in {3..7} exact identity check: 2 G_q = (<min(Q_q, Q_q^T), W>_X - 2 h^(q-1)/q!) + gapU_q
        C_pows = [None, C.copy()]
        Mj = C * x[None, :]
        Ts = [0.0, float(np.trace(Mj))]
        for j in range(2, 8):
            C_pows.append(C_pows[-1] @ (x[:, None] * C))
            Mj = Mj @ (C * x[None, :])
            Ts.append(float(np.trace(Mj)))
        q_slacks = []
        for q in (3, 4, 5, 6, 7):
            h = max(0.0, q * a - 1.0)
            Q = sum(((h ** (q - j) / math.factorial(q - j)) / j) * C_pows[j - 1] for j in range(3, q + 1))
            true_lhs = sum(((h ** (q - j) / math.factorial(q - j)) / j) * Ts[j] for j in range(3, q + 1))
            lb = 0.5 * float(x @ (W * np.minimum(Q, Q.T)) @ x)
            Q_skew = 0.5 * (Q - Q.T)
            gapU_q = 0.5 * float(x @ (np.abs(Q_skew) * W - Q_skew * U) @ x)
            assert abs(true_lhs - (lb + gapU_q)) < 1e-13 and gapU_q >= -1e-15
            rhs = (h ** (q - 1)) / math.factorial(q)
            q_slacks.append(lb - rhs)
            if q == 3:
                assert lb - rhs >= -1e-13, f"q=3 N_self violation on {name}: {lb - rhs}"
            elif name != "C3_cont (a=1/3)":
                assert lb - rhs >= -1e-13, f"All-q violation on {name} q={q}: {lb - rhs}"
        if name == "C3_cont (a=1/3)":
            # Exact Barrier 9(3): on continuum C_3 (a=1/3), q=4 polarized bound = -1/648 exactly!
            assert abs(q_slacks[1] - (-1.0 / 648.0)) < 1e-14

        print(f"  [{name:15s}] a={a:.4f} N_self={f1:+.6f} gapU={gapU:.5f} | q3..7={[round(v, 5) for v in q_slacks]}")

    # 3c. Verify exact renormalization covariance N_self(C4[H]) = N_self(H) / 16 on random irregular H!
    rng = np.random.default_rng(77)
    xH = rng.dirichlet(np.ones(5) * 2.0)
    H = solve_lp_C(5, 0.41, xH, rng.normal(0, 1, (5, 5)), "continuum")
    # Build C4[H] on 20 vertices with weights kron([1/4,1/4,1/4,1/4], xH)
    m = len(xH)
    x4 = np.concatenate([0.25 * xH for _ in range(4)])
    C4H = np.zeros((4 * m, 4 * m))
    for b in range(4):
        nb = (b + 1) % 4
        C4H[b * m:(b + 1) * m, nb * m:(nb + 1) * m] = 1.0
        C4H[b * m:(b + 1) * m, b * m:(b + 1) * m] = H
    aH = float(xH @ (H @ xH))
    PH = H @ (xH[:, None] * H)
    NH = float(xH @ ((H + H.T) * np.minimum(PH, PH.T)) @ xH) - (3.0 * aH - 1.0) ** 2
    a4 = float(x4 @ (C4H @ x4))
    P4 = C4H @ (x4[:, None] * C4H)
    N4 = float(x4 @ ((C4H + C4H.T) * np.minimum(P4, P4.T)) @ x4) - (3.0 * a4 - 1.0) ** 2
    renorm_err = abs(N4 - NH / 16.0)
    assert renorm_err < 1e-15

    # 3d. Verify Real-Axis Polarized Resolvent Wall (1/2)<min(P_R, P_R^T), W>_X >= F_{C_inf^a}(R) on C16, C28, C16_Barrier3
    for name, (C, x) in [
        ("C16 = C4[C4]", make_C4_blowup(4, 1)),
        ("C28 = C4[C7]", make_C4_blowup(7, 2)),
        ("C16_Barrier3", make_circulant(16, [1, 3, 5, 6, 7, 14])),
    ]:
        a = float(x @ (C @ x))
        W = C + C.T
        for R in [0.5, 1.0, 1.5, 2.0]:
            if R * a >= 0.95:
                continue
            PR = np.zeros_like(C)
            Cm = C @ (x[:, None] * C)
            for j in range(3, 85):
                PR += (R ** j / j) * Cm
                Cm = Cm @ (x[:, None] * C)
            pol_R = 0.5 * float(x @ (W * np.minimum(PR, PR.T)) @ x)
            FC = F_Cinf_exact(R, a)
            assert pol_R >= FC - 1e-7, f"Resolvent wall dip on {name} R={R}: {pol_R - FC}"

    # 3e. Stress test All-q q in {3..7} on 120 random regular + irregular extreme kernels (half & continuum)
    for diag_mode in ["half", "continuum"]:
        mins = {q: 1e9 for q in (3, 4, 5, 6, 7)}
        for trial in range(60):
            n = int(rng.integers(5, 10))
            x = np.ones(n) / n if trial % 2 == 0 else rng.dirichlet(np.ones(n) * 1.5)
            a = float(rng.uniform(1.0 / 3.0 + 0.002, 0.48))
            C = solve_lp_C(n, a, x, rng.normal(0, 1, (n, n)), diag_mode)
            if C is None:
                continue
            W = C + C.T
            C_pows = [None, C.copy()]
            for j in range(2, 8):
                C_pows.append(C_pows[-1] @ (x[:, None] * C))
            for q in (3, 4, 5, 6, 7):
                h = max(0.0, q * a - 1.0)
                Q = sum(((h ** (q - j) / math.factorial(q - j)) / j) * C_pows[j - 1] for j in range(3, q + 1))
                val = 0.5 * float(x @ (W * np.minimum(Q, Q.T)) @ x) - (h ** (q - 1)) / math.factorial(q)
                assert val >= -1e-12
                mins[q] = min(mins[q], val)
        print(f"  Random extreme ({diag_mode:9s}, 60 trials) q=3..7 mins: { {q: round(mins[q], 6) for q in (3,4,5,6,7)} }")

    assert max_id_err < 1e-14
    print(f"  PASS Section 3: max_4form_id_err={max_id_err:.2e}, renorm_err={renorm_err:.2e}, "
          f"0 violations at q=3 (and C3_cont q=4 barrier = -1/648 verified)!\n")


# ==============================================================================
# SECTION 4: Theorem 36 & Barrier 9 — Bilinear Polarization L(C), Global
#            Monotone Frank-Wolfe Flow, and Exact Polarization Failure Boundaries
# ==============================================================================
def run_section_4():
    print("=" * 78)
    print("SECTION 4: Theorem 36 & Barrier 9 — Global FW Flow & Polarization Boundaries")
    print("=" * 78)

    rng = np.random.default_rng(99)

    # 4a. Verify exact theorem: on ANY regular tournament (a=1/2), P = P^T = (1/2)J - A,
    #     so 2 tr(C X C X C' X) == 1/4 == (3a-1)^2 identically for ANY tournament C'!
    n_t = 9
    x_t = np.ones(n_t) / n_t
    C_t1 = solve_lp_C(n_t, 0.5, x_t, rng.normal(0, 1, (n_t, n_t)), "half")
    C_t2 = solve_lp_C(n_t, 0.5, x_t, rng.normal(0, 1, (n_t, n_t)), "half")
    P_t1 = C_t1 @ (x_t[:, None] * C_t1)
    A_t1 = C_t1 @ (x_t[:, None] * C_t1.T)
    assert np.max(np.abs(P_t1 - P_t1.T)) < 1e-13
    assert np.max(np.abs(P_t1 - (0.5 - A_t1))) < 1e-13
    pol_t = 2.0 * float(np.trace((C_t1 * x_t[None, :]) @ (C_t1 * x_t[None, :]) @ (C_t2 * x_t[None, :])))
    assert abs(pol_t - 0.25) < 1e-13
    print(f"  Regular tournament identity (n={n_t}): ||P - P^T||={np.max(np.abs(P_t1 - P_t1.T)):.1e}, 2 tr(C^2 C') = {pol_t:.12f} == 1/4")

    # 4b. Global Monotone Frank-Wolfe Flow dC/dt = F(C) - C on irregular n=8, a=0.38
    n = 8
    x = rng.dirichlet(np.ones(n) * 2.0)
    a = 0.38
    C = solve_lp_C(n, a, x, rng.normal(0, 1, (n, n)), "half")
    D_hist = []
    for step in range(8):
        P = C @ (x[:, None] * C)
        T3 = float(np.trace((C * x[None, :]) @ (C * x[None, :]) @ (C * x[None, :])))
        D = 2.0 * T3 - (3.0 * a - 1.0) ** 2
        C_fw = solve_lp_C(n, a, x, np.outer(x, x) * P.T, "half")
        L = float(np.trace((C * x[None, :]) @ (C * x[None, :]) @ (C_fw * x[None, :])))
        assert L <= T3 + 1e-12
        assert 2.0 * L - (3.0 * a - 1.0) ** 2 >= -1e-12
        D_hist.append(D)
        # Verify exact directional derivative d/ds T3((1-s)C + s C_fw)|_{s=0} = 3(L - T3) <= 0!
        eps = 1e-6
        C_eps = (1.0 - eps) * C + eps * C_fw
        T3_eps = float(np.trace((C_eps * x[None, :]) @ (C_eps * x[None, :]) @ (C_eps * x[None, :])))
        deriv_err = abs((T3_eps - T3) / eps - 3.0 * (L - T3))
        assert deriv_err < 1e-5
        # Monotone line search
        best_s, best_T3 = 0.0, T3
        for s in np.linspace(0.01, 1.0, 100):
            Cs = (1.0 - s) * C + s * C_fw
            t3s = float(np.trace((Cs * x[None, :]) @ (Cs * x[None, :]) @ (Cs * x[None, :])))
            if t3s < best_T3:
                best_T3, best_s = t3s, s
        if best_s == 0.0:
            break
        C = (1.0 - best_s) * C + best_s * C_fw
    assert all(D_hist[i + 1] <= D_hist[i] + 1e-12 for i in range(len(D_hist) - 1))
    print(f"  Global FW flow (n=8 irreg, a=0.38): D monotone {[round(v, 5) for v in D_hist]} -> fixed point!")

    # 4c. Barrier 9(1): Trilinear Polarization 2 tr(C1 X C2 X C3 X) >= (3a-1)^2 FAILS!
    n3 = 9
    x3 = np.ones(n3) / n3
    a3 = 0.48
    C1 = solve_lp_C(n3, a3, x3, rng.normal(0, 1, (n3, n3)), "half")
    C2 = solve_lp_C(n3, a3, x3, rng.normal(0, 1, (n3, n3)), "half")
    C3 = solve_lp_C(n3, a3, x3, rng.normal(0, 1, (n3, n3)), "half")
    for _ in range(10):
        P12 = C1 @ (x3[:, None] * C2)
        C3 = solve_lp_C(n3, a3, x3, np.outer(x3, x3) * P12.T, "half")
        P23 = C2 @ (x3[:, None] * C3)
        C1 = solve_lp_C(n3, a3, x3, np.outer(x3, x3) * P23.T, "half")
        P31 = C3 @ (x3[:, None] * C1)
        C2 = solve_lp_C(n3, a3, x3, np.outer(x3, x3) * P31.T, "half")
    trilin_val = 2.0 * float(np.trace((C1 * x3[None, :]) @ (C2 * x3[None, :]) @ (C3 * x3[None, :]))) - (3.0 * a3 - 1.0) ** 2
    assert trilin_val < -0.01, f"Expected trilinear violation, got {trilin_val}"

    # 4d. Barrier 9(2): Dropping antisymmetry C + C^T = W in N_self FAILS on G(C16)!
    C16, x16 = make_C4_blowup(4, 1)
    G16 = 1.0 - C16 - C16.T
    W16 = 1.0 - G16
    a16 = 0.5 * (1.0 - float(x16 @ G16 @ x16))
    # Construct simple non-antisymmetric C_noanti with 0 <= C <= W16, C x = a16 by FW on N_self_decoupled
    C_na = np.zeros_like(C16)
    for i in range(16):
        ord_j = np.argsort(rng.normal(0, 1, 16))
        rem = a16
        for j in ord_j:
            cap = x16[j] * W16[i, j]
            take = min(cap, rem)
            C_na[i, j] = take / x16[j]
            rem -= take
            if rem <= 1e-15:
                break
    Gt16 = (np.sqrt(x16)[:, None] * G16) * np.sqrt(x16)[None, :]
    Z16 = float(np.trace(Gt16 @ Gt16 @ Gt16))
    for _ in range(25):
        F = C_na @ (x16[:, None] * G16)
        M_F = np.zeros((16, 16))
        for i in range(16):
            for j in range(16):
                wij = x16[i] * x16[j] * W16[i, j]
                if F[i, j] < F[j, i] - 1e-12:
                    M_F[i, j] += wij
                elif F[j, i] < F[i, j] - 1e-12:
                    M_F[j, i] += wij
                else:
                    M_F[i, j] += 0.5 * wij
                    M_F[j, i] += 0.5 * wij
        grad = 2.0 * np.outer(x16, x16) * (G16 @ (x16[:, None] * C_na)) + (M_F @ G16) * x16[None, :]
        C_fw = np.zeros_like(C16)
        for i in range(16):
            ord_j = np.argsort(grad[i] / x16)
            rem = a16
            for j in ord_j:
                cap = x16[j] * W16[i, j]
                take = min(cap, rem)
                C_fw[i, j] = take / x16[j]
                rem -= take
                if rem <= 1e-15:
                    break
        C_na = 0.7 * C_na + 0.3 * C_fw
    A_na = C_na @ (x16[:, None] * C_na.T)
    F_na = C_na @ (x16[:, None] * G16)
    N_noanti = float(x16 @ (G16 * A_na) @ x16) + float(x16 @ (W16 * np.minimum(F_na, F_na.T)) @ x16) - Z16
    assert N_noanti < -1e-3, f"Expected no-antisymmetry failure, got {N_noanti}"

    print(f"  Barrier 9(1): Trilinear 2 tr(C1 C2 C3) - (3a-1)^2 = {trilin_val:+.6f} < 0 (n=9, a=0.48)")
    print(f"  Barrier 9(2): No-antisymmetry N_self on G(C16)     = {N_noanti:+.6f} < 0")
    print("  PASS Section 4: Global FW flow and polarization boundaries verified!\n")


# ==============================================================================
# SECTION 5: Theorem 37 & Master Layer-Cake / Subgraph 2-Path Law
# ==============================================================================
def exact_layer_cake_min(C: np.ndarray, x: np.ndarray):
    a = float(x @ (C @ x))
    tmax = max(0.0, 3.0 * a - 1.0)
    if tmax <= 1e-14:
        return 0.0, 0.0, 0.0
    W = C + C.T
    P = C @ (x[:, None] * C)
    minP = np.minimum(P, P.T)
    w_all = (np.outer(x, x) * W).ravel()
    m_all = minP.ravel()
    order = np.argsort(m_all)
    m_s = m_all[order]
    w_s = w_all[order]
    suf_w = np.cumsum(w_s[::-1])[::-1]
    cands = [0.0, tmax]
    T_crit0 = tmax - 0.5 * float(suf_w[0])
    if 0.0 < T_crit0 < min(float(m_s[0]), tmax):
        cands.append(T_crit0)
    for idx in range(len(m_s)):
        if 0.0 < m_s[idx] < tmax:
            cands.append(float(m_s[idx]))
        mu = float(suf_w[idx + 1]) if idx + 1 < len(m_s) else 0.0
        T_crit = tmax - 0.5 * mu
        hi = m_s[idx + 1] if idx + 1 < len(m_s) else tmax
        if m_s[idx] < T_crit < min(hi, tmax):
            cands.append(T_crit)
    best_val = min(float(np.sum(w_s * np.minimum(T, m_s))) - T * (2.0 * tmax - T) for T in cands)
    N_self = float(np.sum(w_s * m_s)) - tmax ** 2
    mu0_slack = float(np.sum(w_s[m_s > 1e-12])) - 2.0 * tmax
    return best_val, N_self, mu0_slack


def run_section_5():
    print("=" * 78)
    print("SECTION 5: Theorem 37 & Master Layer-Cake / Subgraph 2-Path Law")
    print("=" * 78)

    # 5a. SymPy symbolic proof of Theorem 37: Regular-Tournament Clique Subgraph Bound
    #     <1_{S x S}, C X C>_X >= p^4 / 4 for ALL p in [0, 1]!
    p, q = sp.symbols("p q", real=True)
    # Regime 1 (0 <= p <= 1/2): p^3/6 - p^4/4 = p^3 (2 - 3p) / 12 >= 0!
    r1 = sp.factor(p ** 3 / 6 - p ** 4 / 4)
    assert r1 == -p ** 3 * (3 * p - 2) / 12
    # Regime 2 (1/2 <= p <= 1, q = 1 - p in [0, 1/2]):
    # (1/4 - q/2 + q^3/6) - (1-q)^4/4 = q*(6 - 18 q + 14 q^2 - 3 q^3)/12
    poly2 = sp.expand(12 * ((sp.Rational(1, 4) - q / 2 + q ** 3 / 6) - (1 - q) ** 4 / 4))
    assert sp.simplify(poly2 - q * (6 - 18 * q + 14 * q ** 2 - 3 * q ** 3)) == 0
    # Show 6 - 18q + 14q^2 - 3q^3 > 0 on q in [0, 1/2] via exact Bernstein/shifted form in u = 1/2 - q >= 0!
    u = sp.Symbol("u", nonnegative=True)
    shifted = sp.expand((6 - 18 * q + 14 * q ** 2 - 3 * q ** 3).subs(q, sp.Rational(1, 2) - u))
    # shifted = 1/8 + (25/4) u + (19/2) u^2 + 3 u^3 -> ALL COEFFICIENTS STRICTLY POSITIVE!!
    assert sp.simplify(shifted - (sp.Rational(1, 8) + sp.Rational(25, 4) * u + sp.Rational(19, 2) * u ** 2 + 3 * u ** 3)) == 0
    print(f"  SymPy Theorem 37 (p <= 1/2): p^3/6 - p^4/4 = {r1} >= 0")
    print(f"  SymPy Theorem 37 (p >= 1/2, u = 1/2 - q >= 0): 6-18q+14q^2-3q^3 = {shifted} >= 1/8 > 0!")

    # 5b. SymPy exact verification of C3[H] tournament layer-cake renormalization invariance (T in [0, 1/6])
    T_s = sp.Symbol("T")
    c3_inv = sp.simplify(sp.Rational(2, 3) * T_s + sp.Rational(1, 9) * (3 * T_s * (1 - 3 * T_s)) - T_s * (1 - T_s))
    assert c3_inv == 0
    print("  SymPy check: (2/3)T + (1/9)(3T)(1-3T) == T(1-T) (exact C_3[H] layer-cake invariance!)")

    # 5c. Exact min_T Layer-Cake check across exhaustive circulants n = 5..12 (half & zero diag)
    for half_diag in [True, False]:
        min_lc, min_ns, min_mu0 = 1e9, 1e9, 1e9
        cnt = 0
        for n in range(5, 13):
            half_m = (n - 1) // 2
            for choices in product([-1, 0, 1], repeat=half_m):
                S_out = [s if c == 1 else n - s for s, c in zip(range(1, half_m + 1), choices) if c != 0]
                a = (len(S_out) + (0.5 if half_diag else 0.0)) / n
                if a <= 1.0 / 3.0 + 1e-9:
                    continue
                C, x = make_circulant(n, S_out, half_diag=half_diag)
                lc, ns, m0 = exact_layer_cake_min(C, x)
                min_lc = min(min_lc, lc)
                min_ns = min(min_ns, ns)
                min_mu0 = min(min_mu0, m0)
                cnt += 1
        assert min_lc >= -1e-13 and min_ns >= -1e-13 and min_mu0 >= -1e-13
        print(f"  Exhaustive circulants n=5..12 (half={str(half_diag):5s}, {cnt:4d} graphs): "
              f"min_LC={min_lc:+.6f}, min_N={min_ns:+.6f}, min_mu0={min_mu0:+.6f}")

    # 5d. Exact min_T Layer-Cake check on 300 random extreme regular + irregular kernels (half/zero/continuum)
    rng = np.random.default_rng(2028)
    for diag_mode in ["half", "zero", "continuum"]:
        min_lc, min_ns, min_mu0 = 1e9, 1e9, 1e9
        cnt = 0
        for trial in range(100):
            n = int(rng.integers(5, 11))
            x = np.ones(n) / n if trial % 2 == 0 else rng.dirichlet(np.ones(n) * rng.choice([0.6, 2.0]))
            a_max = 0.5 if diag_mode != "zero" else 0.5 * (1.0 - float(np.sum(x ** 2)))
            if a_max <= 1.0 / 3.0 + 0.02:
                continue
            a = float(rng.uniform(1.0 / 3.0 + 0.005, min(0.49, a_max - 0.005)))
            C = solve_lp_C(n, a, x, rng.normal(0, 1, (n, n)), diag_mode)
            if C is None:
                continue
            lc, ns, m0 = exact_layer_cake_min(C, x)
            min_lc = min(min_lc, lc)
            min_ns = min(min_ns, ns)
            min_mu0 = min(min_mu0, m0)
            cnt += 1
        assert min_lc >= -1e-12 and min_ns >= -1e-12 and min_mu0 >= -1e-12
        print(f"  Random extreme ({diag_mode:9s}, {cnt:3d} trials): "
              f"min_LC={min_lc:+.6f}, min_N={min_ns:+.6f}, min_mu0={min_mu0:+.6f}")

    # 5e. Direct subgradient Frank-Wolfe adversarial check of Layer-Cake at T/(3a-1) in {0.2, 0.5, 0.8, 1.0}
    for frac in [0.2, 0.5, 0.8, 1.0]:
        worst = 1e9
        for n in [6, 8, 10]:
            for w_mode in ["uniform", "irreg"]:
                x = np.ones(n) / n if w_mode == "uniform" else rng.dirichlet(np.ones(n) * 1.2)
                a = float(rng.uniform(0.35, 0.47))
                T = frac * (3.0 * a - 1.0)
                C = solve_lp_C(n, a, x, rng.normal(0, 1, (n, n)), "continuum")
                if C is None:
                    continue
                for _ in range(18):
                    W = C + C.T
                    P = C @ (x[:, None] * C)
                    minP = np.minimum(P, P.T)
                    gW = 2.0 * np.outer(x, x) * np.minimum(T, minP)
                    M_P = np.zeros((n, n))
                    for i in range(n):
                        for j in range(n):
                            if minP[i, j] < T - 1e-12:
                                w = x[i] * x[j] * W[i, j]
                                if P[i, j] < P[j, i] - 1e-12:
                                    M_P[i, j] += w
                                elif P[j, i] < P[i, j] - 1e-12:
                                    M_P[j, i] += w
                                else:
                                    M_P[i, j] += 0.5 * w
                                    M_P[j, i] += 0.5 * w
                    grad = gW + (M_P @ C.T) * x[None, :] + x[:, None] * (C.T @ M_P)
                    C_fw = solve_lp_C(n, a, x, grad, "continuum")
                    if C_fw is None:
                        break
                    cur = float(x @ (W * np.minimum(T, minP)) @ x)
                    best_al = 0.0
                    for al in [0.05, 0.2, 0.5, 1.0]:
                        C2 = (1.0 - al) * C + al * C_fw
                        P2 = C2 @ (x[:, None] * C2)
                        v2 = float(x @ ((C2 + C2.T) * np.minimum(T, np.minimum(P2, P2.T))) @ x)
                        if v2 < cur - 1e-12:
                            cur, best_al = v2, al
                    if best_al == 0.0:
                        break
                    C = (1.0 - best_al) * C + best_al * C_fw
                W = C + C.T
                P = C @ (x[:, None] * C)
                sl = float(x @ (W * np.minimum(T, np.minimum(P, P.T))) @ x) - T * (2.0 * (3.0 * a - 1.0) - T)
                worst = min(worst, sl)
        assert worst >= -1e-11
        print(f"  Adversarial FW Layer-Cake at T/(3a-1)={frac:.1f}: min slack = {worst:+.6f}")

    print("  PASS Section 5: Theorem 37 & Master Layer-Cake Law verified with ZERO violations!\n")


if __name__ == "__main__":
    run_section_1()
    run_section_2()
    run_section_3()
    run_section_4()
    run_section_5()
    print("ALL ROUND 7 GLOBAL DATG CHECKS PASSED (EXIT=0).")
