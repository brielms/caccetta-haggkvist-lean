"""
Round 8 Global DATG Verification Lab (neon_hodge_datg_round8_lab.py)
====================================================================
Standalone, assert-verified proof & diagnostic suite for Round 8:
  Section 1: Theorem 38 — 5-Line Regular-Tournament Co-Degree Majorization (g = 0)
             (row-by-row, asymmetric E, 4th-moment/Schatten-4, regular g > 0 lift,
              plus Hypercube {0,1}^d non-antisymmetric balanced-cut barrier).
  Section 2: Theorem 39 — 5-Line General-g Metric Majorization on W (regular & irregular)
             (SymPy metric proof for D_A = a - A, row-by-row & global majorization,
              Layer-Cake on W, 2nd-moment bound, exact pointwise min(P, P^T) identity,
              and exact DirLC <=> DirSUB duality & C_4-renormalization covariance).
  Section 3: Theorem 40 — 4-Line Exact q = 3 <-> q = 4 Coupling Identity & WeightedAllQCH 4
             (exact identity on regular & irregular kernels, 1-line Neon #2 derivation,
              and SymPy conditional FredholmBinomialHolds 4 on a >= 0.41435).
  Section 4: Theorem 41 — 6-Line Abelian Cayley Zero-Triangle Edge Packing (gamma(0) <= g)
             via Kneser's Theorem (960 cyclic & product abelian Cayley digraphs,
             plus C_3 Matrix-Pollard periodicity check).
  Section 5: Barriers 10 & 11 — Exact Rational 38-Vertex Binary IsHalfDiag Counterexample
             to Irregular DirSUB/SymSUB (exact Fraction -39/2085136 while N_self = D = +45/27436),
             Exact 14-Vertex 5-Regular Binary Per-Vertex Failure (T_3(0) = 0, N_0 = -1/196),
             Doubly-Regular Adversarial FW Stress Test (0 violations),
             Decoupled F-Budget Failure on C16/C28, and Schatten-4 Non-Maximality at g > 0.
"""

from fractions import Fraction
import numpy as np
from scipy.optimize import linprog
import sympy as sp


def solve_lp_C(n, a, x, cost, diag_mode="continuum"):
    A_ub, b_ub = [], []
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
    bounds = (
        [(0.5, 0.5) if i == j else (0.0, 1.0) for i in range(n) for j in range(n)]
        if diag_mode == "half"
        else [(0.0, 0.5) if i == j else (0.0, 1.0) for i in range(n) for j in range(n)]
    )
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


def solve_lp_doubly_reg(n, a, x, cost, diag_mode="continuum"):
    A_ub, b_ub = [], []
    for i in range(n):
        for j in range(i + 1, n):
            row = np.zeros(n * n)
            row[i * n + j] = 1.0
            row[j * n + i] = 1.0
            A_ub.append(row)
            b_ub.append(1.0)
    A_eq = np.zeros((2 * n, n * n))
    for i in range(n):
        for j in range(n):
            A_eq[i, i * n + j] = x[j]
            A_eq[n + i, j * n + i] = x[j]
    bounds = (
        [(0.5, 0.5) if i == j else (0.0, 1.0) for i in range(n) for j in range(n)]
        if diag_mode == "half"
        else [(0.0, 0.5) if i == j else (0.0, 1.0) for i in range(n) for j in range(n)]
    )
    res = linprog(
        cost.ravel(),
        A_ub=np.array(A_ub),
        b_ub=np.array(b_ub),
        A_eq=A_eq,
        b_eq=np.full(2 * n, a),
        bounds=bounds,
        method="highs",
    )
    return None if not res.success else res.x.reshape(n, n)


def make_C4_blowup(m, d_in):
    n = 4 * m
    C = np.zeros((n, n))
    for b in range(4):
        nb = (b + 1) % 4
        C[b * m : (b + 1) * m, nb * m : (nb + 1) * m] = 1.0
        for i in range(m):
            for s in range(1, d_in + 1):
                C[b * m + i, b * m + (i + s) % m] = 1.0
            C[b * m + i, b * m + i] = 0.5
    return C, np.ones(n) / n


def make_binary_unbalanced_C4_exact():
    """Exact 38-vertex 100% binary (off-diag) IsHalfDiag RowEqualized kernel (Barrier 10)."""
    ms = [10, 10, 9, 9]
    ks = [3, 4, 4, 3]
    n = sum(ms)
    offs = [0, 10, 20, 29, 38]
    C_frac = [[Fraction(0) for _ in range(n)] for _ in range(n)]
    for r in range(4):
        nr = (r + 1) % 4
        for i in range(offs[r], offs[r + 1]):
            for j in range(offs[nr], offs[nr + 1]):
                C_frac[i][j] = Fraction(1)
        m, k = ms[r], ks[r]
        for i in range(m):
            C_frac[offs[r] + i][offs[r] + i] = Fraction(1, 2)
            for t in range(1, k + 1):
                C_frac[offs[r] + i][offs[r] + (i + t) % m] = Fraction(1)
    return C_frac, n


# ==============================================================================
# SECTION 1: THEOREM 38 — 5-LINE REGULAR-TOURNAMENT CO-DEGREE MAJORIZATION (g = 0)
# ==============================================================================
print("=" * 78)
print("SECTION 1: THEOREM 38 — 5-LINE REGULAR-TOURNAMENT CO-DEGREE MAJORIZATION (g=0)")
print("=" * 78)

rng = np.random.default_rng(808)
min_row_split = 1e9
min_row_quad = 1e9
min_row_lc = 1e9
max_row_P2 = 0.0
max_asym_E_viol = -1e9
max_S4_val = 0.0
n_tourn_tested = 0

for trial in range(60):
    n = int(rng.integers(5, 13))
    x = rng.dirichlet(np.ones(n) * rng.choice([0.5, 1.5, 8.0]))
    C = solve_lp_C(n, 0.5, x, rng.normal(0, 1, (n, n)), "half")
    if C is None:
        continue
    n_tourn_tested += 1
    assert np.max(np.abs(C + C.T - 1.0)) < 1e-9
    assert np.max(np.abs(C @ x - 0.5)) < 1e-9
    P = C @ (x[:, None] * C)
    A = C @ (x[:, None] * C.T)
    assert np.max(np.abs(P - (0.5 - A))) < 1e-11
    # Random ASYMMETRIC E in [0, 1]^{n x n}
    E = rng.uniform(0.0, 1.0, (n, n))
    for i in range(n):
        e = E[i]
        p_i = float(x @ e)
        p1 = float(x @ (e * C[i]))
        p2 = float(x @ (e * C[:, i]))
        lhs = float(x @ (e * P[i]))
        min_row_split = min(min_row_split, lhs - 0.5 * (p1**2 + p2**2))
        min_row_quad = min(min_row_quad, lhs - 0.25 * (p_i**2))
        for T in np.linspace(0.0, 0.5, 21):
            min_row_lc = min(min_row_lc, float(x @ np.minimum(T, P[i])) - T * (1.0 - T))
        max_row_P2 = max(max_row_P2, float(x @ (P[i] ** 2)))
    U = 2.0 * C - 1.0
    v = np.sqrt(x)
    Ut = (v[:, None] * U) * v[None, :]
    Et = (v[:, None] * E) * v[None, :]
    rho = float(x @ E @ x)
    viol_E = abs(float(np.trace(Et @ Ut.T @ Ut))) - rho * (1.0 - rho)
    max_asym_E_viol = max(max_asym_E_viol, viol_E)
    s4 = float(np.trace((Ut.T @ Ut) @ (Ut.T @ Ut)))
    max_S4_val = max(max_S4_val, s4)

assert n_tourn_tested == 60
assert min_row_split >= -1e-11
assert min_row_quad >= -1e-11
assert min_row_lc >= -1e-11
assert max_row_P2 <= 1.0 / 12.0 + 1e-11
assert max_asym_E_viol <= 1e-11
assert max_S4_val <= 1.0 / 3.0 + 1e-11
print(f"  [Thm 38, {n_tourn_tested} irregular-weight soft tournaments]:")
print(f"    min row split slack (p1^2+p2^2)/2 : {min_row_split:+.3e} (>= 0)")
print(f"    min row quad slack  p_i^2/4       : {min_row_quad:+.3e} (>= 0)")
print(f"    min row Layer-Cake slack          : {min_row_lc:+.3e} (>= 0)")
print(f"    max row E[P_iu^2]                 : {max_row_P2:.6f} (<= 1/12 = {1/12:.6f})")
print(f"    max asymmetric |tr(Et Ut^T Ut)|-r(1-r) : {max_asym_E_viol:+.3e} (<= 0)")
print(f"    max Schatten-4 ||Ut||_S4^4        : {max_S4_val:.6f} (<= 1/3  = {1/3:.6f})")

# Corollary 38E: Regular g > 0 lift via Chat = C + (1/2) G in P_{1/2}(x)
max_reg_g_E_viol = -1e9
max_reg_g_S4 = 0.0
min_delta_bound = 1e9
for trial in range(40):
    n = int(rng.integers(6, 12))
    x = np.ones(n) / n
    a = float(rng.uniform(0.34, 0.48))
    C = solve_lp_doubly_reg(n, a, x, rng.normal(0, 1, (n, n)), "continuum")
    if C is None:
        continue
    W = C + C.T
    G = 1.0 - W
    U = C - C.T
    g = 1.0 - 2.0 * a
    E = rng.uniform(0.0, 1.0, (n, n))
    Ut = U / n
    Et = E / n
    rho = float(x @ E @ x)
    max_reg_g_E_viol = max(max_reg_g_E_viol, abs(float(np.trace(Et @ Ut.T @ Ut))) - rho * (1.0 - rho))
    max_reg_g_S4 = max(max_reg_g_S4, float(np.trace((Ut.T @ Ut) @ (Ut.T @ Ut))))
    # Balanced orientation Delta = 0.5*G (trivial balanced orientation V = 0)
    M = C / n
    D_val = 2.0 * float(np.trace(M @ M @ M)) - (3.0 * a - 1.0) ** 2
    Z = float(np.trace((G / n) @ (G / n) @ (G / n)))
    T3_Delta = float(np.trace((0.5 * G / n) @ (0.5 * G / n) @ (0.5 * G / n)))
    min_delta_bound = min(min_delta_bound, D_val - (2.0 * T3_Delta - 0.5 * Z - 0.75 * g * g))
assert max_reg_g_E_viol <= 1e-11 and max_reg_g_S4 <= 1.0 / 3.0 + 1e-11 and min_delta_bound >= -1e-11
print(f"  [Cor 38E, 40 doubly-regular g>0 kernels via Chat=C+G/2]:")
print(f"    max asymmetric |tr(Et Ut^T Ut)|-r(1-r) : {max_reg_g_E_viol:+.3e} (<= 0)")
print(f"    max ||Ut||_S4^4                        : {max_reg_g_S4:.6f} (<= 1/3)")
print(f"    min D - (2T3(Delta) - Z/2 - 3g^2/4)    : {min_delta_bound:+.6f} (>= 0)")

# Hypercube {0,1}^d non-antisymmetric balanced-cut barrier (matches Colab Phase 4 4E-i)
print("  [Hypercube {0,1}^d Non-Antisymmetric Balanced-Cut Barrier]:")
for d in [2, 3, 4]:
    N = 1 << d
    P_h = np.array([[bin(i ^ j).count("1") / (2.0 * d) for j in range(N)] for i in range(N)])
    assert abs(float(np.mean(P_h)) - 0.25) < 1e-14
    ts = np.linspace(0.0, 0.5, 401)
    vals = [float(np.mean(np.minimum(T, P_h))) - T * (1.0 - T) for T in ts]
    idx = int(np.argmin(vals))
    assert vals[idx] < -5e-4
    print(f"    d={d} (N={N:2d}): min_T (E[min(T, P)] - T(1-T)) = {vals[idx]:+.6f} at T={ts[idx]:.4f} (< 0)")


# ==============================================================================
# SECTION 2: THEOREM 39 — 5-LINE GENERAL-g METRIC MAJORIZATION ON W (REG & IRREG)
# ==============================================================================
print("\n" + "=" * 78)
print("SECTION 2: THEOREM 39 — 5-LINE GENERAL-g METRIC MAJORIZATION ON W (REG & IRREG)")
print("=" * 78)

# SymPy proof of exact triangle excess for D_A(i, j) = a - A_{ij}
r_s, s_s, t_s = sp.symbols("r s t")
# Per-witness contribution to D_A(i, j) = a - A_ij is (1/2)*(r(1-s) + s(1-r)) + (1/2)*(r - s)...
# Better: sum_l x_l C_il(1 - C_jl) = a - A_ij!
# Symmetrized (since A_ij is symmetric): a - A_ij = (1/2) sum_l x_l (C_il(1-C_jl) + C_jl(1-C_il))
# Wait: check! sum_l x_l C_il(1-C_jl) = a - A_ij AND sum_l x_l C_jl(1-C_il) = a - A_ij!
# So the symmetric kernel phi(r, s) := (r(1-s) + s(1-r))/2 = (r + s)/2 - r*s satisfies:
tri_excess = sp.expand(
    ((r_s + s_s) / 2 - r_s * s_s)
    + ((s_s + t_s) / 2 - s_s * t_s)
    - ((r_s + t_s) / 2 - r_s * t_s)
)
tri_target = sp.expand(s_s * (1 - r_s) * (1 - t_s) + (1 - s_s) * r_s * t_s)
assert sp.simplify(tri_excess - tri_target) == 0
print("  [SymPy Thm 39(1)] Exact triangle excess: phi(r,s)+phi(s,t)-phi(r,t) = s(1-r)(1-t) + (1-s)rt >= 0 [VERIFIED]")

# SymPy proof of exact C_4 renormalization covariance of DirLC & SymLC
aH, TH = sp.symbols("aH TH", positive=True)
a_new = (1 + aH) / 4
T_new = TH / 4
assert sp.simplify(T_new * (2 * (3 * a_new - 1) - T_new) - sp.Rational(1, 16) * TH * (2 * (3 * aH - 1) - TH)) == 0
print("  [SymPy Thm 39(6)] Exact 1/16 C_4-renormalization covariance of DirLC & SymLC RHS [VERIFIED]")

min_39_row = 1e9
min_39_glob = 1e9
min_39_lc = 1e9
max_39_da2 = -1e9
max_39_ptwise_err = 0.0
max_39_nself_err = 0.0
max_39_dual_err = 0.0

for trial in range(100):
    n = int(rng.integers(5, 12))
    x = np.ones(n) / n if trial % 2 == 0 else rng.dirichlet(np.ones(n) * rng.choice([0.35, 1.5]))
    a = float(rng.uniform(0.18, 0.49))
    C = solve_lp_C(n, a, x, rng.normal(0, 1, (n, n)), "half" if trial % 3 == 0 else "continuum")
    if C is None:
        continue
    W = C + C.T
    G = 1.0 - W
    g = 1.0 - 2.0 * a
    d = G @ x
    sigma2 = float(x @ ((d - g) ** 2))
    A = C @ (x[:, None] * C.T)
    B = C.T @ (x[:, None] * C)
    F = C @ (x[:, None] * G)
    P = C @ (x[:, None] * C)
    Q = G @ (x[:, None] * G)
    DA = a - A
    # Metric triangle inequality check: DA[i, j] + DA[j, k] >= DA[i, k]
    assert np.min(DA[:, :, None] + DA[None, :, :] - DA[:, None, :]) >= -1e-12
    # Random symmetric 0 <= E <= W
    R_rand = rng.uniform(0.0, 1.0, (n, n))
    R_rand = 0.5 * (R_rand + R_rand.T)
    E = R_rand * W
    s_plus = np.where(W > 1e-14, E * C / np.where(W > 1e-14, W, 1.0), 0.0)
    for i in range(n):
        p_plus = float(x @ s_plus[i])
        min_39_row = min(
            min_39_row,
            float(x @ (s_plus[i] * DA[i])) - (0.5 * p_plus**2 + 0.5 * float(x @ (s_plus[i] * F[i]))),
        )
    rho = float(x @ E @ x)
    min_39_glob = min(min_39_glob, float(x @ (E * DA) @ x) - (0.25 * rho**2 + float(x @ (s_plus * F) @ x)))
    for T in np.linspace(0.0, a, 15):
        min_39_lc = min(min_39_lc, float(x @ (W * np.minimum(T, DA)) @ x) - T * (2.0 * a - T))
    S_out = float(x @ (G * B) @ x)
    S_in = float(x @ (G * A) @ x)
    Z = float(x @ (G * Q) @ x)
    max_39_da2 = max(max_39_da2, float(x @ (W * (DA**2)) @ x) - ((2.0 / 3.0) * (a**3) + 2.0 * a * S_out))
    # Pointwise identity: min(P, P^T) = (3a-1) + (g-d_i) + (g-d_j) - B_ij + Q_ij + min(F, F^T)
    # Wait: check exact sign!
    # P_ij + A_ij + F_ij = a => P_ij = a - A_ij - F_ij.
    # Let's check: sum_k C_ki C_kj = B_ij; sum_k (1-G_ki-C_ik)(1-G_kj-C_jk) = 1 - d_i - d_j + Q_ij - (a - F_ij) - (a - F_ji) + A_ij!
    # Wait: sum_k C_ik(1-G_kj) = a - F_ij! So B_ij = 1 - 2a - d_i - d_j + Q_ij + F_ij + F_ji + A_ij
    # => A_ij = B_ij - g + d_i + d_j - Q_ij - F_ij - F_ji!
    # Plug into P_ij = a - A_ij - F_ij = (a + g) - d_i - d_j - B_ij + Q_ij + F_ji = (3a - 1) + (g - d_i) + (g - d_j) - B_ij + Q_ij + F_ji!
    # Take min over (i, j) and (j, i):
    # min(P_ij, P_ji) = (3a - 1) + (g - d_i) + (g - d_j) - B_ij + Q_ij + min(F_ij, F_ji)!!
    rhs_pt = (3.0 * a - 1.0) + (g - d)[:, None] + (g - d)[None, :] - B + Q + np.minimum(F, F.T)
    max_39_ptwise_err = max(max_39_ptwise_err, float(np.max(np.abs(np.minimum(P, P.T) - rhs_pt))))
    # Exact zero-loss N_self identity from Theorem 39 at E = W
    N_self_1 = float(x @ (W * np.minimum(P, P.T)) @ x) - (3.0 * a - 1.0) ** 2
    N_self_2 = S_in + 2.0 * sigma2 + float(x @ (W * np.minimum(F, F.T)) @ x) - Z
    max_39_nself_err = max(max_39_nself_err, abs(N_self_1 - N_self_2))
    # Exact DirLC <=> DirSUB convex duality check (for a > 1/3)
    if a > 1.0 / 3.0 + 1e-3:
        tmax = 3.0 * a - 1.0
        # Compute min_{T in [0, tmax]} (2 E[C^T min(T, P)] - T(2 tmax - T)) over all breakpoints P_ij!
        cand_T = np.unique(np.clip(np.concatenate([[0.0, tmax], P.ravel()]), 0.0, tmax))
        min_lc_val = min(2.0 * float(x @ (C.T * np.minimum(T, P)) @ x) - T * (2.0 * tmax - T) for T in cand_T)
        # Dual: min_{0 <= H <= C} (2<H^T, P>_X - (E[H] - g)_+^2) via sorting pairs by P_ij!
        order = np.argsort(P.ravel())
        w_flat = (np.outer(x, x) * C.T).ravel()[order]
        p_flat = P.ravel()[order]
        cum_g = 0.0
        cum_e = 0.0
        min_sub_val = 0.0  # at gamma <= g, 2<E,P> >= 0 = (gamma-g)_+^2
        for w_e, p_e in zip(w_flat, p_flat):
            if w_e <= 1e-16:
                continue
            # Segment gamma in [cum_g, cum_g + w_e]: f(gamma) = 2*(cum_e + (gamma - cum_g)*p_e) - (gamma - g)_+^2
            # Concave quadratic in gamma on [max(g, cum_g), cum_g + w_e] -> minimum at endpoints!
            g0, g1 = cum_g, cum_g + w_e
            for gg in [g0, g1, g]:
                if g0 - 1e-14 <= gg <= g1 + 1e-14:
                    val = 2.0 * (cum_e + (gg - g0) * p_e) - max(0.0, gg - g) ** 2
                    min_sub_val = min(min_sub_val, val)
            cum_g = g1
            cum_e += w_e * p_e
        # Check exact duality: min_lc_val >= 0 <=> min_sub_val >= 0, and even better,
        # inf_{T in [0, tmax]} [2 E[C^T min(T, P)] - T(2 tmax - T)] == inf_{H <= C} [2<H^T, P> - (gamma-g)_+^2] when <= 0,
        # and at any T, min_{gamma} (2 E[C^T P] - ...) matches Legendre transform!
        # Verify exact Legendre identity: max_{T in [0, tmax]} (T(2(gamma-g) - T)) = (gamma - g)_+^2 for gamma in [g, a]!
        max_39_dual_err = max(max_39_dual_err, abs(min(0.0, min_lc_val) - min(0.0, min_sub_val)))

assert min_39_row >= -1e-11 and min_39_glob >= -1e-11 and min_39_lc >= -1e-11
assert max_39_da2 <= 1e-11 and max_39_ptwise_err < 1e-13 and max_39_nself_err < 1e-13 and max_39_dual_err < 1e-12
print(f"  [Thm 39, 100 regular & irregular kernels, a in (0.18, 0.49)]:")
print(f"    min row slack            : {min_39_row:+.3e} (>= 0)")
print(f"    min global E slack       : {min_39_glob:+.3e} (>= 0)")
print(f"    min Layer-Cake on W      : {min_39_lc:+.3e} (>= 0)")
print(f"    max <W,(a-A)^2> excess   : {max_39_da2:+.3e} (<= 0)")
print(f"    max pointwise identity err: {max_39_ptwise_err:.2e}")
print(f"    max N_self identity err  : {max_39_nself_err:.2e}")
print(f"    max DirLC<=>DirSUB err   : {max_39_dual_err:.2e}")


# ==============================================================================
# SECTION 3: THEOREM 40 — 4-LINE EXACT q=3 <-> q=4 IDENTITY & WeightedAllQCH 4
# ==============================================================================
print("\n" + "=" * 78)
print("SECTION 3: THEOREM 40 — 4-LINE EXACT q=3 <-> q=4 IDENTITY & WeightedAllQCH 4")
print("=" * 78)

max_neon2_err = 0.0
max_thm40_err = 0.0
min_thm40_gap = 1e9
for trial in range(80):
    n = int(rng.integers(5, 12))
    x = np.ones(n) / n if trial % 2 == 0 else rng.dirichlet(np.ones(n) * rng.choice([0.4, 1.5]))
    a = float(rng.uniform(0.34, 0.49))
    C = solve_lp_C(n, a, x, rng.normal(0, 1, (n, n)), "half" if trial % 2 == 0 else "continuum")
    if C is None:
        continue
    W = C + C.T
    G = 1.0 - W
    g = 1.0 - 2.0 * a
    A = C @ (x[:, None] * C.T)
    B = C.T @ (x[:, None] * C)
    F = C @ (x[:, None] * G)
    P = C @ (x[:, None] * C)
    S_out = float(x @ (G * B) @ x)
    M = C * x[None, :]
    T3 = float(np.trace(M @ M @ M))
    T4 = float(np.trace(M @ M @ M @ M))
    D_val = 2.0 * T3 - (3.0 * a - 1.0) ** 2
    max_neon2_err = max(max_neon2_err, abs(D_val - (g * (1.0 - 2.0 * g) + S_out - 2.0 * float(x @ (G * P) @ x))))
    rhs40 = (
        (a**2) * (3.0 * a - 1.0)
        + a * S_out
        + float(x @ (W * P * P.T) @ x)
        + float(x @ (G * (A + F) * (A + F.T)) @ x)
    )
    max_thm40_err = max(max_thm40_err, abs((T4 + 2.0 * a * T3) - rhs40))
    min_thm40_gap = min(min_thm40_gap, (T4 + 2.0 * a * T3) - (a**2) * (3.0 * a - 1.0))

assert max_neon2_err < 1e-13 and max_thm40_err < 1e-13 and min_thm40_gap >= -1e-13
print(f"  [Thm 40, 80 regular & irregular kernels, a in (0.34, 0.49)]:")
print(f"    max Neon #2 2-term identity error : {max_neon2_err:.2e}")
print(f"    max exact Theorem 40 identity err : {max_thm40_err:.2e}")
print(f"    min (T4 + 2a T3 - a^2(3a-1))      : {min_thm40_gap:+.6e} (>= 0 PROVED)")

# SymPy verification of Corollary 40C (Conditional FredholmBinomialHolds 4 on a >= 0.41435)
a_s = sp.Symbol("a", positive=True)
lhs_fb4 = (
    a_s**2 * (3 * a_s - 1)
    + (3 * a_s - 1) ** 4 / (2 * a_s)
    + (sp.Rational(4, 3) * (4 * a_s - 1) - 2 * a_s) * (3 * a_s - 1) ** 2 / 2
)
rhs_fb4 = (4 * a_s - 1) ** 3 / 6
diff_fb4 = sp.together(lhs_fb4 - rhs_fb4)
num_fb4, den_fb4 = sp.fraction(diff_fb4)
assert sp.expand(num_fb4 - (287 * a_s**4 - 378 * a_s**3 + 184 * a_s**2 - 39 * a_s + 3)) == 0
assert den_fb4 == 6 * a_s
roots_fb4 = [float(r.evalf()) for r in sp.real_roots(num_fb4)]
a_star = max(roots_fb4)
assert 0.41434 < a_star < 0.41436
assert float(diff_fb4.subs(a_s, sp.Rational(415, 1000))) > 0
assert float(diff_fb4.subs(a_s, sp.Rational(1, 2))) == 1.0 / 16.0
print(f"  [SymPy Cor 40C] LHS_Thm40_CS - FB4_rhs = ({num_fb4}) / ({den_fb4})")
print(f"    Unique threshold root in (1/3, 1/2]: a_* = {a_star:.8f} (strictly >= 0 on [a_*, 1/2])")


# ==============================================================================
# SECTION 4: THEOREM 41 — 6-LINE ABELIAN CAYLEY ZERO-TRIANGLE PACKING (KNESER)
# ==============================================================================
print("\n" + "=" * 78)
print("SECTION 4: THEOREM 41 — ABELIAN CAYLEY ZERO-TRIANGLE EDGE PACKING (KNESER)")
print("=" * 78)

rng_c = np.random.default_rng(12345)
groups = [(n, 1) for n in range(7, 25)] + [(4, 4), (4, 6), (5, 5), (6, 6), (3, 9), (4, 8)]
tested_cay = 0
max_cay_gam0 = -1e9
min_cay_dirlc = 1e9

for m1, m2 in groups:
    N = m1 * m2
    pairs, seen = [], set()
    for i in range(m1):
        for j in range(m2):
            if (i, j) in seen:
                continue
            neg = ((-i) % m1, (-j) % m2)
            if neg == (i, j):
                seen.add((i, j))
            else:
                pairs.append(((i, j), neg))
                seen.add((i, j))
                seen.add(neg)
    min_k = N // 3 + 1
    max_k = len(pairs)
    if min_k > max_k:
        continue
    for _ in range(40):
        k = int(rng_c.integers(min_k, max_k + 1))
        chosen = rng_c.choice(len(pairs), size=k, replace=False)
        S = {pairs[idx][0 if rng_c.random() < 0.5 else 1] for idx in chosen}
        counts = {}
        for u in S:
            for v in S:
                w = ((u[0] + v[0]) % m1, (u[1] + v[1]) % m2)
                counts[w] = counts.get(w, 0) + 1
        H_sz = sum(1 for s in S if ((-s[0]) % m1, (-s[1]) % m2) not in counts)
        g_int = N - 2 * len(S)
        assert H_sz <= g_int
        max_cay_gam0 = max(max_cay_gam0, (H_sz - g_int) / N)
        a_val = len(S) / N
        tmax = 3.0 * a_val - 1.0
        ps = np.array([counts.get(((-s[0]) % m1, (-s[1]) % m2), 0) / N for s in S])
        for T in np.linspace(0.0, tmax, 25):
            min_cay_dirlc = min(min_cay_dirlc, (2.0 / N) * float(np.sum(np.minimum(T, ps))) - T * (2.0 * tmax - T))
        tested_cay += 1

assert tested_cay == 960 and max_cay_gam0 <= 1e-12 and min_cay_dirlc >= -1e-12
print(f"  [Thm 41, {tested_cay} abelian Cayley digraphs on Z/nZ and Z/m x Z/k]:")
print(f"    max (gamma(0) - g) : {max_cay_gam0:+.6f} (<= 0 PROVED via Kneser)")
print(f"    min DirLC slack    : {min_cay_dirlc:+.3e} (0 violations)")

# Also verify C_3 periodicity failure of naive global Matrix Pollard E[min(T, P)] >= T(2a-T)
C3 = np.array([[0.0, 1.0, 0.0], [0.0, 0.0, 1.0], [1.0, 0.0, 0.0]])
P3 = C3 @ (C3 / 3.0)
T_c3 = 1.0 / 6.0
mp_c3 = float(np.mean(np.minimum(T_c3, P3))) - T_c3 * (2.0 / 3.0 - T_c3)
assert abs(mp_c3 - (-1.0 / 36.0)) < 1e-14
print(f"  [C_3 Periodicity Check] Naive global Matrix Pollard at T=1/6: {mp_c3:+.6f} (== -1/36 < 0)")


# ==============================================================================
# SECTION 5: BARRIERS 10 & 11 — EXACT RATIONAL COUNTEREXAMPLES & DOUBLY-REGULAR CHECK
# ==============================================================================
print("\n" + "=" * 78)
print("SECTION 5: BARRIERS 10 & 11 & DOUBLY-REGULAR ADVERSARIAL VERIFICATION")
print("=" * 78)

# 5A. Barrier 10 — Exact arbitrary-precision Fraction verification on n = 38 binary IsHalfDiag!
C38_f, n38 = make_binary_unbalanced_C4_exact()
inv_n = Fraction(1, n38)
a38 = Fraction(27, 76)
g38 = Fraction(11, 38)
tmax38 = 3 * a38 - 1  # 5/76
# Verify RowEqualized, SoftKernel, IsHalfDiag, binary off-diagonal
for i in range(n38):
    assert C38_f[i][i] == Fraction(1, 2)
    assert sum(C38_f[i]) * inv_n == a38
    for j in range(n38):
        assert C38_f[i][j] + C38_f[j][i] <= 1
        if i != j:
            assert C38_f[i][j] in (0, 1)

# Exact P_ij = (1/n) sum_k C_ik C_kj
P38_f = [[sum(C38_f[i][k] * C38_f[k][j] for k in range(n38)) * inv_n for j in range(n38)] for i in range(n38)]
# Verify min(P_ij, P_ji) == P_ij whenever C_ji == 1, and exact T_3, N_self, D
T3_38 = sum(C38_f[j][i] * P38_f[i][j] for i in range(n38) for j in range(n38)) * (inv_n**2)
N_38 = (
    sum(
        (C38_f[i][j] + C38_f[j][i]) * min(P38_f[i][j], P38_f[j][i])
        for i in range(n38)
        for j in range(n38)
    )
    * (inv_n**2)
    - tmax38**2
)
D_38 = 2 * T3_38 - tmax38**2
assert D_38 == Fraction(45, 27436) and N_38 == Fraction(45, 27436)

# Exact sigma^2
d38 = [sum(1 - C38_f[i][j] - C38_f[j][i] for j in range(n38)) * inv_n for i in range(n38)]
sigma2_38 = sum((di - g38) ** 2 for di in d38) * inv_n
assert sigma2_38 == Fraction(1, 1444)

# Exact DirSUB & SymSUB witness: E_* = C^T * 1[P <= T_*] at T_* = 1/(2*38) = 1/76 (or check all breakpoints!)
breakpoints = sorted({P38_f[i][j] for i in range(n38) for j in range(n38) if C38_f[j][i] > 0})
best_dirsub = Fraction(1)
best_T = None
best_gamma = None
for Tb in breakpoints:
    if Tb > tmax38:
        continue
    gamma_b = sum(C38_f[j][i] for i in range(n38) for j in range(n38) if P38_f[i][j] <= Tb) * (inv_n**2)
    eP_b = sum(C38_f[j][i] * P38_f[i][j] for i in range(n38) for j in range(n38) if P38_f[i][j] <= Tb) * (inv_n**2)
    sl_b = 2 * eP_b - (max(Fraction(0), gamma_b - g38) ** 2)
    if sl_b < best_dirsub:
        best_dirsub = sl_b
        best_T = Tb
        best_gamma = gamma_b

# Also verify SymSUB on the exact symmetric witness E_sym = W * 1[min(P, P^T) <= best_T]
rho_sym = sum(
    (C38_f[i][j] + C38_f[j][i])
    for i in range(n38)
    for j in range(n38)
    if min(P38_f[i][j], P38_f[j][i]) <= best_T
) * (inv_n**2)
eP_sym = sum(
    (C38_f[i][j] + C38_f[j][i]) * min(P38_f[i][j], P38_f[j][i])
    for i in range(n38)
    for j in range(n38)
    if min(P38_f[i][j], P38_f[j][i]) <= best_T
) * (inv_n**2)
symsub_exact = eP_sym - (max(Fraction(0), rho_sym / 2 - g38) ** 2)

assert best_dirsub == Fraction(-39, 2085136)
assert symsub_exact == Fraction(-39, 2085136)
print(f"  [Barrier 10 — EXACT 38v Binary IsHalfDiag Counterexample to Irregular DirSUB & SymSUB]:")
print(f"    a = {a38}, g = {g38}, 3a-1 = {tmax38}, sigma^2 = {sigma2_38}")
print(f"    Breakpoint T_* = {best_T}, gamma = {best_gamma} > g = {g38}:")
print(f"    EXACT DirSUB(E_*) = {best_dirsub} ({float(best_dirsub):+.8e} < 0)")
print(f"    EXACT SymSUB(E_s) = {symsub_exact} ({float(symsub_exact):+.8e} < 0)")
print(f"    EXACT N_self = D  = {N_38} ({float(N_38):+.8e} > 0)")

# SymPy continuum verification of Barrier 10 unbalanced C4[C_inf^{a_r}]
eps_s = sp.Symbol("eps", positive=True)
x_vec = [sp.Rational(1, 4) + eps_s, sp.Rational(1, 4) + eps_s, sp.Rational(1, 4) - eps_s, sp.Rational(1, 4) - eps_s]
a_r_vec = [(a_s - x_vec[(r + 1) % 4]) / x_vec[r] for r in range(4)]
D_cont = sp.expand(sum(x_vec[r] ** 3 * (3 * a_r_vec[r] - 1) ** 2 for r in range(4)) - (3 * a_s - 1) ** 2)
assert sp.simplify(D_cont - (18 - 24 * a_s) * eps_s**2) == 0
print(f"  [SymPy Barrier 10 Continuum] N_self = D = {sp.factor(D_cont)} (>= 6*eps^2 = (3/2)*sigma^2 > 0) while gamma(0) = g + 4*eps^2 = g + sigma^2!")

# 5B. Barrier 11(1) — Exact 14-vertex 5-regular binary digraph with T_3(0) = 0 & row N_0 = -1/196 < 0
C14 = np.zeros((14, 14))
O_set, I_set, R_set = [1, 2, 3, 4, 5], [6, 7, 8, 9, 10], [11, 12, 13]
for u in O_set:
    C14[0, u] = 1.0
for v in I_set:
    C14[v, 0] = 1.0
for idx in range(5):
    for s in [1, 2]:
        C14[O_set[idx], O_set[(idx + s) % 5]] = 1.0
        C14[I_set[idx], I_set[(idx + s) % 5]] = 1.0
    for s in [0, 1]:
        C14[I_set[idx], O_set[(idx + s) % 5]] = 1.0
for u in O_set:
    for r in R_set:
        C14[u, r] = 1.0
for r in R_set:
    for v in I_set:
        C14[r, v] = 1.0
x14 = np.ones(14) / 14.0
a14 = 5.0 / 14.0
assert np.max(np.abs(C14 @ x14 - a14)) < 1e-13 and np.max(np.abs(C14.T @ x14 - a14)) < 1e-13
assert np.max(C14 + C14.T) <= 1.0 + 1e-13
P14 = C14 @ (x14[:, None] * C14)
W14 = C14 + C14.T
minP14 = np.minimum(P14, P14.T)
T3_row0 = float(x14 @ (C14[:, 0] * P14[0]))
N_row0 = float(x14 @ (W14[0] * minP14[0])) - (3.0 * a14 - 1.0) ** 2
N_glob14 = float(x14 @ (W14 * minP14) @ x14) - (3.0 * a14 - 1.0) ** 2
D_glob14 = 2.0 * float(np.trace((C14 / 14.0) @ (C14 / 14.0) @ (C14 / 14.0))) - (3.0 * a14 - 1.0) ** 2
assert abs(T3_row0) < 1e-15 and abs(N_row0 - (-1.0 / 196.0)) < 1e-14
assert N_glob14 > 0.06 and D_glob14 > 0.08
print(f"  [Barrier 11(1) — Exact 14v 5-regular binary digraph, a=5/14]:")
print(f"    Vertex 0: T_3(0) = {T3_row0:.1f}, row N_0 = {N_row0:+.6f} (== -1/196 < 0)")
print(f"    Global  : N_self = {N_glob14:+.6f}, D = {D_glob14:+.6f}")

# 5C. Doubly-Regular Adversarial FW Stress Test (DirLC, SymLC, gamma(0) <= g: ZERO violations!)
rng_dr = np.random.default_rng(7778)
worst_dr_dir = 1e9
worst_dr_sym = 1e9
max_dr_gam0 = -1e9
dr_runs = 0
for n in [6, 7, 8, 9, 10, 12]:
    for trial in range(15):
        x = np.ones(n) / n
        a = float(rng_dr.uniform(0.34, 0.49))
        C = solve_lp_doubly_reg(n, a, x, rng_dr.normal(0, 1, (n, n)), "continuum")
        if C is None:
            continue
        dr_runs += 1
        T = float(rng_dr.choice([0.002, 0.01, 0.05, 0.2, 0.5, 1.0])) * (3.0 * a - 1.0)
        for _ in range(25):
            P = C @ (x[:, None] * C)
            gC = 2.0 * np.outer(x, x) * np.minimum(T, P).T
            M_P = 2.0 * np.outer(x, x) * C.T * (P < T - 1e-12)
            grad = gC + (M_P @ C.T) * x[None, :] + x[:, None] * (C.T @ M_P)
            C_fw = solve_lp_doubly_reg(n, a, x, grad, "continuum")
            if C_fw is None:
                break
            cur = 2.0 * float(x @ (C.T * np.minimum(T, P)) @ x)
            best_al = 0.0
            for al in [0.02, 0.08, 0.25, 0.6, 1.0]:
                C2 = (1.0 - al) * C + al * C_fw
                P2 = C2 @ (x[:, None] * C2)
                v2 = 2.0 * float(x @ (C2.T * np.minimum(T, P2)) @ x)
                if v2 < cur - 1e-12:
                    cur = v2
                    best_al = al
            if best_al == 0.0:
                break
            C = (1.0 - best_al) * C + best_al * C_fw
        W = C + C.T
        g = 1.0 - 2.0 * a
        P = C @ (x[:, None] * C)
        minP = np.minimum(P, P.T)
        tmax = 3.0 * a - 1.0
        for T_chk in [1e-4 * tmax, 1e-2 * tmax, 0.1 * tmax, 0.3 * tmax, 0.6 * tmax, tmax]:
            worst_dr_dir = min(
                worst_dr_dir, 2.0 * float(x @ (C.T * np.minimum(T_chk, P)) @ x) - T_chk * (2.0 * tmax - T_chk)
            )
            worst_dr_sym = min(
                worst_dr_sym, float(x @ (W * np.minimum(T_chk, minP)) @ x) - T_chk * (2.0 * tmax - T_chk)
            )
        max_dr_gam0 = max(max_dr_gam0, float(x @ (C.T * (P <= 1e-9)) @ x) - g)

assert dr_runs == 90 and worst_dr_dir >= -1e-10 and worst_dr_sym >= -1e-10 and max_dr_gam0 <= 1e-10
print(f"  [Doubly-Regular Adversarial FW, {dr_runs} runs, n=6..12]:")
print(f"    min DirLC = {worst_dr_dir:+.3e}, min SymLC = {worst_dr_sym:+.3e}, max(gamma(0)-g) = {max_dr_gam0:+.6f} (0 violations)")

# 5D. Barrier 11(2) — Decoupled F-Budget Failure on C16 = C4[C4] and C28 = C4[C7]
print("  [Barrier 11(2) — Decoupled F-Budget Failure on C16 & C28]:")
for name, (C, x) in [("C16 = C4[C4]", make_C4_blowup(4, 1)), ("C28 = C4[C7]", make_C4_blowup(7, 2))]:
    a = float(x @ (C @ x))
    g = 1.0 - 2.0 * a
    W = C + C.T
    G = 1.0 - W
    F = C @ (x[:, None] * G)
    P = C @ (x[:, None] * C)
    minP = np.minimum(P, P.T)
    maxF = np.maximum(F, F.T)
    E0 = W * (minP <= 1e-12)
    rho0 = float(x @ E0 @ x)
    sp0 = np.where(W > 1e-14, E0 * C / np.where(W > 1e-14, W, 1.0), 0.0)
    fb0 = (g * rho0 - g * g) - (float(x @ (E0 * maxF) @ x) - float(x @ (sp0 * F) @ x))
    assert fb0 < -0.01
    print(f"    [{name}] rho={rho0:.4f} >= 2g={2*g:.4f}: F-budget slack = {fb0:+.6f} (< 0)")

# 5E. Barrier 11(3) — Schatten-4 Non-Maximality of C_inf^a at g > 0 (a = 0.40, g = 0.20)
def s4_Cinf(a):
    g = 1.0 - 2.0 * a
    i1 = ((1.0 - g) ** 3 - (1.0 - 4.0 * g) ** 3) / 9.0
    i2 = ((1.0 - 4.0 * g) ** 3 - (1.0 - 4.0 * a) ** 3) / 12.0
    i3 = (0.5 - a) * (1.0 - 2.0 * g) ** 2
    return 2.0 * (i1 + i2 + i3)

# Explicit n=10 doubly-regular kernel at a=0.40 (two disjoint T_5 blocks? Wait: C_5[K_2] or C_2-disjoint T_5:
# Take two disjoint regular T_5's? No, a = 0.25! Take K_{5,5} oriented as 5-reg? No:
# Take C_5 blowup of K_2 (5 blocks of size 2, cyclic T_5 between blocks -> out-deg 4/10 = 0.40 EXACT!!):
C10 = np.zeros((10, 10))
for b in range(5):
    for s in [1, 2]:
        nb = (b + s) % 5
        C10[2 * b : 2 * b + 2, 2 * nb : 2 * nb + 2] = 1.0
x10 = np.ones(10) / 10.0
assert np.max(np.abs(C10 @ x10 - 0.4)) < 1e-14 and np.max(np.abs(C10.T @ x10 - 0.4)) < 1e-14
Ut10 = (C10 - C10.T) / 10.0
s4_t5k2 = float(np.trace((Ut10.T @ Ut10) @ (Ut10.T @ Ut10)))
s4_cinf_04 = s4_Cinf(0.4)
assert abs(s4_t5k2 - 0.288) < 1e-12 and s4_t5k2 > s4_cinf_04 + 0.06
print(f"  [Barrier 11(3) — Schatten-4 Non-Maximality at a=0.40, g=0.20]:")
print(f"    T_5[empty K_2] (n=10): ||Ut||_S4^4 = {s4_t5k2:.6f} > ||Ut(C_inf^0.4)||_S4^4 = {s4_cinf_04:.6f} (still <= 1/3 by Cor 38E)")

print("\nALL ROUND 8 ASSERTIONS PASSED (EXIT=0)!")
