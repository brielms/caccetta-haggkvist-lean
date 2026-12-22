r"""
Round 15 Standalone Verification Lab (Neon #1 — Hodge-DATG Coffee Drop + OAI + Astra #2).

Independently verifies (with strict asserts and zero warnings under `-W error`):
  1. BARRIER 18: Exact rational & direct Capstone.lean matrix falsification of ALL FOUR
     unequalized relaxations (Psi_CX >= 0, Psi_CX^sym >= 0, VSG-Tri, VSG-Tri-CX) at
     supercritical g < 1/3 — both 4-block continuum C_4[T_inf, C_inf^{1/3}, T_inf, C_inf^{1/3}]
     (a = 37/200) and smallest exact finite binary oriented graph D_60 = C_4[T_11, C_19^{1..6}, T_11, C_19^{1..6}]
     (n = 60, T_3 = 0, g = 149/450 < 1/3, Psi_CX = -19/405000 < 0, while Phi_USC = +10203/810000 > 0).
  2. BARRIER 19: Exact 3-vertex weighted (x = (1/10, 1/10, 4/5), G_{01}=1) and 10-vertex uniform
     (G = K_{1,1} U K_bar_8, g = 1/50, Z = 0) rank-2 120-deg gap-wedge falsification of unequalized
     VSG-Tri-USC WITHOUT gap-wedge nonnegativity cuts (exact (4/3)Phi_USC = -1/625 < 0, min L_ijk = 0),
     and exact repair by adding gap-wedge cuts K^{(k,+-)}_{ij} >= 0 (jumping to exact +4 sig2 = +4/625).
  3. THEOREM 61 (OAI + Astra #2 §5 Equalizer & Coffee-Drop Symmetrization Laws):
     Exact symmetric/skew equalizer split, equal forward/backward gap energy x^T(I+3G)x = p^T(I+3G)p = 3 - 2 lam,
     lifted symmetrized gap energy m^T(I+3G)m = (3 - 2 lam) - (1/4) d^T(I+3G)d, exact OAI operator evaluations
     C_0 m, C_0^T m, m^T C_0 m = lam + (1/8) d^T(I+3G)d, and Triangle-Free Variance Laws verified on Astra 11v.
  4. THEOREM 63 (Universal PSD-Gap Closure — 4-Line Bessel + Cauchy-Schwarz + SymPy SOS Proof):
     Verified symbolically in SymPy and numerically across 400 random PSD gap kernels (0 <= G <= J, G >= 0,
     arbitrary rank, arbitrary irregular x, unconstrained skew V) with g <= 5/12 -> strictly positive!
  5. THEOREM 62 (Unified Cut-Polytope Vector Coffee Drop VSG-TriWedge-USC^+):
     Exact Hodge & S_out^vec identities + exact convex PDHG SDP verification with rigorous
     eigenvalue-shifted dual lower bounds across 12 hard regular/irregular/eclipse/rook/continuum
     benchmarks + 6 random supercritical high-Z irregular graphs (0 violations everywhere!).
"""

from fractions import Fraction
import time
import numpy as np
import sympy as sp


def build_vsg_triwedge_usc_sdp(G, x, continuum_kbar=False, add_wedge_cuts=True):
    """Build exact convex SDP matrices for (4/3) Phi_USC^+(V, x) over {e_0} U {u_e : e in E_W}."""
    n = G.shape[0]
    G_eff = G.copy().astype(float)
    np.fill_diagonal(G_eff, 1.0 if continuum_kbar else 0.0)
    W_off = 1.0 - G - np.eye(n)
    edges = [(i, j) for i in range(n) for j in range(i + 1, n) if W_off[i, j] > 0.5]
    e_map = {e: idx for idx, e in enumerate(edges)}
    m = len(edges)

    tris = []
    for i in range(n):
        for j in range(i + 1, n):
            if W_off[i, j] < 0.5:
                continue
            for k in range(j + 1, n):
                if W_off[j, k] > 0.5 and W_off[k, i] > 0.5:
                    tris.append((e_map[(i, j)] + 1, e_map[(j, k)] + 1, e_map[(i, k)] + 1))

    wedges = []
    if add_wedge_cuts:
        for k in range(n):
            for i in range(n):
                if i == k or W_off[k, i] < 0.5:
                    continue
                for j in range(i + 1, n):
                    if j == k or W_off[k, j] < 0.5 or G_eff[i, j] < 0.5:
                        continue
                    e1 = e_map[(min(k, i), max(k, i))] + 1
                    s1 = 1.0 if k < i else -1.0
                    e2 = e_map[(min(k, j), max(k, j))] + 1
                    s2 = 1.0 if k < j else -1.0
                    wedges.append((e1, s1, e2, s2, +1.0))
                    wedges.append((e1, s1, e2, s2, -1.0))

    d = G_eff @ x
    g = float(x @ d)
    sig2 = float(np.sum(x * (d - g) ** 2))
    Z = float(np.einsum("i,j,k,ij,jk,ki->", x, x, x, G_eff, G_eff, G_eff))
    sub_bonus = (1.0 / 3.0) * max(0.0, 3.0 * g - 1.0) ** 2
    const_term = g * (1.0 - 2.0 * g) + 2.0 * sig2 - (1.0 / 3.0) * Z + sub_bonus

    Q = np.zeros((m, m))
    for k in range(n):
        inc = []
        for idx, (u, v) in enumerate(edges):
            if u == k:
                inc.append((idx, v, 1.0))
            elif v == k:
                inc.append((idx, u, -1.0))
        for e1, i1, s1 in inc:
            for e2, i2, s2 in inc:
                if G_eff[i1, i2] > 0.5:
                    Q[e1, e2] += x[k] * x[i1] * x[i2] * s1 * s2

    Q_aug = np.zeros((m + 1, m + 1))
    Q_aug[1:, 1:] = Q
    for idx, (u, v) in enumerate(edges):
        c_e = -2.0 * x[u] * x[v] * (d[u] - d[v])
        Q_aug[0, idx + 1] = 0.5 * c_e
        Q_aug[idx + 1, 0] = 0.5 * c_e

    return {
        "n": n, "m": m, "edges": edges, "tris": tris, "wedges": wedges,
        "Q_aug": Q_aug, "const": const_term, "g": g, "sig2": sig2, "Z": Z,
    }


def solve_sdp_pdhg(data, max_iter=1500):
    """Exact convex Chambolle-Pock PDHG SDP solver returning (primal_val, certified_dual_lb)."""
    m = data["m"]
    N = m + 1
    Q_aug = data["Q_aug"]
    tris = data["tris"]
    wedges = data["wedges"]
    nt = len(tris)
    nw = len(wedges)

    t_e1 = np.array([t[0] for t in tris], dtype=int) if nt else np.array([], dtype=int)
    t_e2 = np.array([t[1] for t in tris], dtype=int) if nt else np.array([], dtype=int)
    t_e3 = np.array([t[2] for t in tris], dtype=int) if nt else np.array([], dtype=int)

    w_e1 = np.array([w[0] for w in wedges], dtype=int) if nw else np.array([], dtype=int)
    w_s1 = np.array([w[1] for w in wedges], dtype=float) if nw else np.array([], dtype=float)
    w_e2 = np.array([w[2] for w in wedges], dtype=int) if nw else np.array([], dtype=int)
    w_s2 = np.array([w[3] for w in wedges], dtype=float) if nw else np.array([], dtype=float)
    w_sg = np.array([w[4] for w in wedges], dtype=float) if nw else np.array([], dtype=float)
    w_z = np.zeros(nw, dtype=int) if nw else np.array([], dtype=int)

    deg = np.ones(N)
    if nt:
        np.add.at(deg, t_e1, 1.0)
        np.add.at(deg, t_e2, 1.0)
        np.add.at(deg, t_e3, 1.0)
    if nw:
        np.add.at(deg, w_e1, 1.0)
        np.add.at(deg, w_e2, 1.0)
        deg[0] += 0.25 * nw
    L_op = np.sqrt(1.0 + 3.0 * float(np.max(deg)))
    q_scale = max(1e-6, float(np.linalg.norm(Q_aug, "fro")) / max(1.0, np.sqrt(N)))
    Qs = Q_aug / q_scale

    Y = np.eye(N)
    tau = 0.0
    gamma = np.zeros(m)
    mu = np.zeros(nt)
    nu = np.zeros(nw)
    sigma_Y = 0.85 / L_op
    sigma_d = 0.85 / L_op
    best_dual = -1e9

    for it in range(max_iter):
        S = Qs.copy()
        S[0, 0] += tau
        S[np.arange(1, N), np.arange(1, N)] += gamma
        if nt:
            hm = 0.5 * mu
            np.add.at(S, (t_e1, t_e2), -hm)
            np.add.at(S, (t_e2, t_e1), -hm)
            np.add.at(S, (t_e2, t_e3), +hm)
            np.add.at(S, (t_e3, t_e2), +hm)
            np.add.at(S, (t_e3, t_e1), +hm)
            np.add.at(S, (t_e1, t_e3), +hm)
        if nw:
            hn = 0.5 * nu
            np.add.at(S, (w_z, w_e1), -hn * w_sg * w_s1)
            np.add.at(S, (w_e1, w_z), -hn * w_sg * w_s1)
            np.add.at(S, (w_z, w_e2), -hn * w_sg * w_s2)
            np.add.at(S, (w_e2, w_z), -hn * w_sg * w_s2)
            np.add.at(S, (w_e1, w_e2), -hn * w_s1 * w_s2)
            np.add.at(S, (w_e2, w_e1), -hn * w_s1 * w_s2)

        if it % 250 == 0 or it == max_iter - 1:
            lmin = float(np.linalg.eigvalsh(S)[0])
            shift = max(0.0, -lmin)
            # Rigorous lower bound valid for EVERY Y >= 0 with Y[0,0]=1, diag(Y)[1:]<=1, L_t>=0, K_w>=0!
            dual_val = data["const"] - q_scale * (
                tau + float(np.sum(gamma)) + float(np.sum(mu)) + float(np.sum(nu)) + N * shift
            )
            if dual_val > best_dual:
                best_dual = dual_val

        W_mat = 0.5 * ((Y - sigma_Y * S) + (Y - sigma_Y * S).T)
        evals, evecs = np.linalg.eigh(W_mat)
        Y_new = (evecs * np.maximum(0.0, evals)[None, :]) @ evecs.T
        Y_bar = 2.0 * Y_new - Y
        Y = Y_new

        tau = tau + sigma_d * (Y_bar[0, 0] - 1.0)
        gamma = np.maximum(0.0, gamma + sigma_d * (np.diag(Y_bar)[1:] - 1.0))
        if nt:
            L_bar = 1.0 + Y_bar[t_e1, t_e2] - Y_bar[t_e2, t_e3] - Y_bar[t_e3, t_e1]
            mu = np.maximum(0.0, mu - sigma_d * L_bar)
        if nw:
            K_bar = (
                1.0
                + w_sg * w_s1 * Y_bar[0, w_e1]
                + w_sg * w_s2 * Y_bar[0, w_e2]
                + w_s1 * w_s2 * Y_bar[w_e1, w_e2]
            )
            nu = np.maximum(0.0, nu - sigma_d * K_bar)

    pval = data["const"] + float(np.sum(Q_aug * Y))
    return pval, best_dual


def section_1_barrier_18():
    print("=" * 78)
    print("SECTION 1: BARRIER 18 — EXACT FALSIFICATION OF UNEQUALIZED Psi_CX / VSG-Tri-CX")
    print("=" * 78)

    # 1A. Continuum 4-block witness C_4[T_inf, C_inf^{1/3}, T_inf, C_inf^{1/3}] at a = 37/200, b = 63/200
    a = Fraction(37, 200)
    b = Fraction(63, 200)
    assert a + b == Fraction(1, 2)
    d0 = a
    d1 = Fraction(4, 3) * b
    g_c = 2 * a * a + Fraction(8, 3) * b * b
    sig2_c = 4 * a * b * (d1 - d0) ** 2
    div_c = Fraction(2, 3) * a ** 3
    psi43_c = div_c - Fraction(1, 3) * (1 - 3 * g_c) ** 2 - Fraction(1, 3) * sig2_c
    s_bar_c = (1 - g_c) / 2
    Es2_c = 2 * a * ((b + a / 2) ** 2 + a ** 2 / 12) + 2 * b * (a + b / 3) ** 2
    phi_usc_c = 3 * (Es2_c - s_bar_c ** 2) - (3 * s_bar_c - 1) ** 2
    assert g_c == Fraction(6661, 20000) and g_c < Fraction(1, 3)
    assert psi43_c == Fraction(-3507, 50000000) and psi43_c < 0
    assert phi_usc_c > 0
    print(f"  [Continuum a=37/200, b=63/200] g = {g_c} = {float(g_c):.7f} (< 1/3), sig2 = {float(sig2_c):.7f}")
    print(f"    EXACT (4/3)Psi_CX = (4/3)Psi_CX^sym = {psi43_c} = {float(psi43_c):+.8e} < 0")
    print(f"    EXACT Phi_USC                       = {phi_usc_c} = {float(phi_usc_c):+.8f} > 0")

    # 1B. Smallest exact finite binary oriented witness D_60 = C_4[T_11, C_19^{1..6}, T_11, C_19^{1..6}]
    m, k = 11, 6
    M = 3 * k + 1  # 19
    n = 2 * m + 2 * M  # 60
    d0_f = Fraction(m, n)
    d1_f = Fraction(k + M, n)
    g_f = Fraction(2 * m, n) * d0_f + Fraction(2 * M, n) * d1_f
    sig2_f = Fraction(2 * m, n) * (d0_f - g_f) ** 2 + Fraction(2 * M, n) * (d1_f - g_f) ** 2
    div_f = Fraction(2, n) * Fraction(m * (m * m - 1), 3 * n * n)
    diag_f = Fraction(1, 3 * n * n)
    psi43_f = div_f + diag_f - Fraction(1, 3) * (1 - 3 * g_f) ** 2 - Fraction(1, 3) * sig2_f
    psi_f = Fraction(3, 4) * psi43_f
    assert g_f == Fraction(149, 450) and g_f < Fraction(1, 3)
    assert psi_f == Fraction(-19, 405000) and psi_f < 0

    # Construct explicit 60x60 adjacency matrix A and verify Capstone.lean §5.5's exact formulas!
    A = np.zeros((n, n), dtype=float)
    offs = [0, m, m + M, 2 * m + M, n]
    for r in range(4):
        A[offs[r]:offs[r + 1], offs[(r + 1) % 4]:offs[(r + 1) % 4 + 1]] = 1.0
    for blk in [0, 2]:
        s0 = offs[blk]
        for i in range(m):
            for j in range(i + 1, m):
                A[s0 + i, s0 + j] = 1.0
    for blk in [1, 3]:
        s0 = offs[blk]
        for i in range(M):
            for step in range(1, k + 1):
                A[s0 + i, s0 + (i + step) % M] = 1.0

    # Verify oriented, triangle-free, half-diag C = A + (1/2)I
    assert np.max(np.abs(A * A.T)) == 0.0
    assert int(round(float(np.trace(A @ A @ A)))) == 0
    C = A + 0.5 * np.eye(n)
    x = np.ones(n) / n
    G = 1.0 - (C + C.T)
    assert np.max(np.abs(np.diag(G))) == 0.0
    assert np.min(G) == 0.0 and np.max(G) == 1.0

    g_mat = float(x @ G @ x)
    CX = C * x[None, :]
    GX = G * x[None, :]
    S_out = float(x @ ((C.T @ (x[:, None] * C)) * G) @ x)
    T_ccg = float(np.trace(CX @ CX @ GX))
    psi_cx_mat = g_mat * (1.0 - 2.0 * g_mat) + S_out - 2.0 * T_ccg

    # Verify symmetry: <d - g, Ux>_x = 0 => psiCX == psiCXSym!
    U = C - C.T
    d_vec = G @ x
    ux_vec = U @ x
    cx_cross = float(np.sum(x * (d_vec - g_mat) * ux_vec))
    assert abs(cx_cross) < 1e-16
    assert abs(psi_cx_mat - float(psi_f)) < 1e-14

    # Verify scalar Phi_USC(D_60) > 0!
    T3_C = float(np.trace(CX @ CX @ CX))
    s_vec = C @ x
    s_bar = float(x @ s_vec)
    var_s = float(np.sum(x * (s_vec - s_bar) ** 2))
    phi_usc_mat = 2.0 * T3_C + 3.0 * var_s - (3.0 * s_bar - 1.0) ** 2
    # Exact rational Phi_USC(D_60): 3 Var(s) + 1/(4 n^2) - (1-3g)^2/4
    s_vals = []
    for blk in [0, 2]:
        for t in range(m):
            s_vals.append(Fraction(2 * (m - 1 - t + M) + 1, 2 * n))
    for blk in [1, 3]:
        for _ in range(M):
            s_vals.append(Fraction(2 * (k + m) + 1, 2 * n))
    s_bar_f = sum(s_vals) / n
    var_s_f = sum((sv - s_bar_f) ** 2 for sv in s_vals) / n
    phi_usc_f = 3 * var_s_f + Fraction(1, 4 * n * n) - (3 * s_bar_f - 1) ** 2
    assert abs(phi_usc_mat - float(phi_usc_f)) < 1e-14
    assert phi_usc_f == Fraction(10203, 810000) and phi_usc_f > 0

    print(f"  [Finite Binary D_60 = C_4[T_11, C_19^{{1..6}}, T_11, C_19^{{1..6}}]] n = {n}, T_3(A) = 0")
    print(f"    g = {g_f} = {float(g_f):.7f} (< 1/3), s_bar = {s_bar_f} = {float(s_bar_f):.7f} (> 1/3)")
    print(f"    EXACT Psi_CX = Psi_CX^sym = {psi_f} = {psi_cx_mat:+.8e} < 0  (err={abs(psi_cx_mat-float(psi_f)):.2e})")
    print(f"    EXACT Phi_USC             = {phi_usc_f} = {phi_usc_mat:+.8f} > 0  (s_min={s_vec.min():.5f} < 1/3)")


def section_2_barrier_19():
    print("\n" + "=" * 78)
    print("SECTION 2: BARRIER 19 — EXACT 3v/10v RANK-2 FALSIFICATION OF VSG-Tri-USC (NO WEDGE)")
    print("=" * 78)

    # Exact rational witness: n = 3 weighted (1/10, 1/10, 4/5) OR n = 10 uniform G = K_{1,1} U K_bar_8!
    a, b, c = Fraction(1, 10), Fraction(1, 10), Fraction(4, 5)
    g = 2 * a * b
    sig2 = a * (b - g) ** 2 + b * (a - g) ** 2 + c * (0 - g) ** 2
    s_out4 = 2 * c * a * b * Fraction(-1, 2)  # <e_0 + u_1, e_0 + u_2> = -1/2 at 120 degrees!
    phi43_exact = s_out4 + 4 * sig2
    assert g == Fraction(1, 50)
    assert sig2 == Fraction(1, 625)
    assert phi43_exact == Fraction(-1, 625)

    # Direct matrix verification on uniform n = 10 (G = K_{1,1} U K_bar_8, ZERO triangles broken!)
    n = 10
    x = np.ones(n) / n
    G = np.zeros((n, n))
    G[0, 1] = G[1, 0] = 1.0
    W_off = 1.0 - G - np.eye(n)
    u1 = np.array([-0.5, np.sqrt(3.0) / 2.0])
    u2 = np.array([-0.5, -np.sqrt(3.0) / 2.0])
    e0 = np.array([1.0, 0.0])
    V = np.zeros((n, n, 2))
    V[2:, 0] = u1
    V[0, 2:] = -u1
    V[2:, 1] = u2
    V[1, 2:] = -u2

    # Check ALL active triangle cuts L_ijk >= 0 and norm bounds ||V_ij|| <= W_ij!
    assert np.max(np.linalg.norm(V, axis=2) - W_off) < 1e-15
    min_L = 1e9
    for i in range(n):
        for j in range(i + 1, n):
            if W_off[i, j] < 0.5:
                continue
            for k in range(j + 1, n):
                if W_off[j, k] > 0.5 and W_off[k, i] > 0.5:
                    L_val = 1.0 + float(
                        np.dot(V[i, j], V[j, k]) + np.dot(V[j, k], V[k, i]) + np.dot(V[k, i], V[i, j])
                    )
                    min_L = min(min_L, L_val)
    assert min_L >= -1e-15

    # Verify ALL THREE equivalent forms of (4/3) Phi_USC(V, x) match -1/625 to < 1e-15!
    d = G @ x
    g_n = float(x @ d)
    sig2_n = float(np.sum(x * (d - g_n) ** 2))
    Z_n = float(np.einsum("i,j,k,ij,jk,ki->", x, x, x, G, G, G))
    quad_n = float(np.einsum("k,i,j,ij,kid,kjd->", x, x, x, G, V, V))
    lin_n = float(-np.einsum("i,j,i,ij->", x, x, d, V[:, :, 0]) + np.einsum("i,j,j,ij->", x, x, d, V[:, :, 0]))
    f1 = g_n * (1.0 - 2.0 * g_n) + 2.0 * sig2_n - (1.0 / 3.0) * Z_n + quad_n + lin_n

    W_full = 1.0 - G
    S_out_vec = 0.0
    for k_i in range(n):
        for i in range(n):
            for j in range(n):
                if G[i, j] > 0.5:
                    S_out_vec += 0.25 * x[k_i] * x[i] * x[j] * float(
                        np.dot(W_full[k_i, i] * e0 + V[k_i, i], W_full[k_i, j] * e0 + V[k_i, j])
                    )
    f2 = 4.0 * S_out_vec + 4.0 * sig2_n - (4.0 / 3.0) * Z_n

    assert abs(f1 - float(phi43_exact)) < 1e-15
    assert abs(f2 - float(phi43_exact)) < 1e-15

    # Verify exact repair by adding gap-wedge cuts on n=4 compressed witness (0.1, 0.1, 0.4, 0.4)
    G4 = np.zeros((4, 4))
    G4[0, 1] = G4[1, 0] = 1.0
    x4 = np.array([0.1, 0.1, 0.4, 0.4])
    pv_no, dv_no = solve_sdp_pdhg(build_vsg_triwedge_usc_sdp(G4, x4, add_wedge_cuts=False), max_iter=1500)
    pv_yes, dv_yes = solve_sdp_pdhg(build_vsg_triwedge_usc_sdp(G4, x4, add_wedge_cuts=True), max_iter=1500)
    assert abs(pv_no - (-0.0016)) < 1e-5 and dv_no < 0.0
    assert abs(pv_yes - 0.0064) < 1e-5 and dv_yes > 0.0063

    print(f"  [n=10 uniform G=K_{{1,1}} U K_bar_8] g = {g}, Z = 0, min L_ijk = {min_L:+.2e} (>= 0)")
    print(f"    EXACT (4/3)Phi_USC(V, x) = {phi43_exact} = {f1:+.8f} < 0  (F1-F2 err = {abs(f1-f2):.2e})")
    print(f"  [n=4 compressed SDP] WITHOUT wedge cuts: P = {pv_no:+.6f}, D = {dv_no:+.6f}")
    print(f"  [n=4 compressed SDP] WITH    wedge cuts: P = {pv_yes:+.6f}, D = {dv_yes:+.6f} (= +4 sig2 = +4/625!)")


def section_3_theorem_61_oai_astra():
    print("\n" + "=" * 78)
    print("SECTION 3: THEOREM 61 — EXACT OAI + ASTRA #2 §5 EQUALIZER & VARIANCE LAWS")
    print("=" * 78)

    # Astra #2's 11-vertex prime triangle-free witness (C_8^{1,3} + directed 3-path 8->9->10)
    A = np.zeros((11, 11), dtype=float)
    for i in range(8):
        A[i, (i + 1) % 8] = 1.0
        A[i, (i + 3) % 8] = 1.0
    A[:8, 8] = 1.0
    A[8, 9] = 1.0
    A[9, 10] = 1.0
    A[10, :8] = 1.0
    assert int(round(float(np.trace(A @ A @ A)))) == 0
    G = 1.0 - (A + A.T) - np.eye(11)
    U = A - A.T
    C = A + 0.5 * np.eye(11)
    C0 = np.eye(11) + 2.0 * A + A.T
    I3G = np.eye(11) + 3.0 * G

    max_err = 0.0
    for t in [0.0, 0.25, 0.5, 0.75, 1.0]:
        Ct = np.eye(11) + (2.0 + t) * A + (1.0 - t) * A.T
        xr = np.linalg.solve(Ct, np.ones(11))
        pr = np.linalg.solve(Ct.T, np.ones(11))
        assert np.min(xr) > 0 and np.min(pr) > 0
        x = xr / xr.sum()
        p = pr / pr.sum()
        lam = 1.0 / xr.sum()
        m = 0.5 * (x + p)
        d = p - x

        # (61A) Symmetric/Skew Equalizer Split
        e1 = float(np.max(np.abs(I3G @ m + 0.5 * (1.0 + 2.0 * t) * (U @ d) - (3.0 - 2.0 * lam) * np.ones(11))))
        e2 = float(np.max(np.abs((1.0 + 2.0 * t) * (U @ m) + 0.5 * (I3G @ d))))

        # (61B) Identical Forward/Backward Gap Energy & Lifted Symmetrized Energy
        ex_g = float(x @ I3G @ x)
        ep_g = float(p @ I3G @ p)
        em_g = float(m @ I3G @ m)
        qd = float(d @ I3G @ d)
        e3 = abs(ex_g - (3.0 - 2.0 * lam))
        e4 = abs(ep_g - (3.0 - 2.0 * lam))
        e5 = abs(em_g - ((3.0 - 2.0 * lam) - 0.25 * qd))
        e6 = abs(float(m @ I3G @ d))

        # (61C) Exact OAI operator evaluations at m
        c0m_rhs = lam * np.ones(11) + 0.25 * (1.0 + 2.0 * t) * (U @ d) - (0.25 / (1.0 + 2.0 * t)) * (I3G @ d)
        c0tm_rhs = lam * np.ones(11) + 0.25 * (1.0 + 2.0 * t) * (U @ d) + (0.25 / (1.0 + 2.0 * t)) * (I3G @ d)
        e7 = float(np.max(np.abs(C0 @ m - c0m_rhs)))
        e8 = float(np.max(np.abs(C0.T @ m - c0tm_rhs)))
        e9 = abs(float(m @ C0 @ m) - (lam + 0.125 * qd))

        # (61D) Exact Triangle-Free Variance Laws on m, x, p
        for w in [m, x, p]:
            s_v = C @ w
            st_v = C.T @ w
            sb = float(w @ s_v)
            var_s = float(np.sum(w * (s_v - sb) ** 2))
            cov_s = float(np.sum(w * (s_v - sb) * (st_v - sb)))
            CW = C * w[None, :]
            GW = G * w[None, :]
            T3 = float(np.trace(CW @ CW @ CW))
            S_out = float(w @ ((C.T @ (w[:, None] * C)) * G) @ w)
            g_w = float(w @ G @ w)
            phi_def = 2.0 * T3 + 3.0 * var_s - (3.0 * sb - 1.0) ** 2
            phi_law = 3.0 * var_s + 0.25 * float(np.sum(w ** 3)) - (3.0 * sb - 1.0) ** 2
            psi_def = g_w * (1.0 - 2.0 * g_w) + S_out - 2.0 * float(np.trace(CW @ CW @ GW))
            psi_law = var_s - 2.0 * cov_s + 0.25 * float(np.sum(w ** 3)) - (3.0 * sb - 1.0) ** 2
            max_err = max(max_err, abs(phi_def - phi_law), abs(psi_def - psi_law))

        max_err = max(max_err, e1, e2, e3, e4, e5, e6, e7, e8, e9)
        assert qd < 0.0  # Rising failure signature d^T (I + 3G) d < 0 on Astra 11v!
        print(
            f"  [Astra11 t={t:.2f}] lam={lam:.6f} d^T(I+3G)d={qd:+.6f} | "
            f"m^T C_0 m={float(m @ C0 @ m):.6f} (< lam), min(C_0 m)={float(np.min(C0 @ m)):.5f} (<= 1)"
        )

    assert max_err < 1e-14
    print(f"  ALL Theorem 61A-61D exact identities verified across t in [0, 1]: max_err = {max_err:.2e}")


def section_4_theorem_63_psd_gap():
    print("\n" + "=" * 78)
    print("SECTION 4: THEOREM 63 — UNIVERSAL PSD-GAP CLOSURE (4-LINE BESSEL + CS + SOS)")
    print("=" * 78)

    # 4A. Exact SymPy algebraic proof verification!
    g_s, s_s = sp.symbols("g s", positive=True)
    lb_expr = sp.Rational(5, 3) * s_s - 4 * g_s ** 2 + g_s ** 3 / s_s
    sos_form = (5 * (s_s - sp.Rational(6, 5) * g_s ** 2) ** 2 + sp.Rational(3, 5) * g_s ** 3 * (5 - 12 * g_s)) / (3 * s_s)
    assert sp.simplify(lb_expr - sos_form) == 0
    print(f"  SymPy SOS Identity: (5/3)s - 4g^2 + g^3/s == [5(s - 6g^2/5)^2 + (3/5)g^3(5 - 12g)] / (3s)  [EXACT!]")

    # 4B. Numerical verification across 400 random PSD gap kernels (0 <= G <= J, G >= 0, unconstrained skew V)
    rng = np.random.default_rng(152034)
    n_checked = 0
    max_spec_err = 0.0
    min_lb_512 = 1e9
    min_phi_512 = 1e9

    for trial in range(400):
        n = int(rng.choice([4, 6, 8, 10]))
        r = int(rng.choice([1, 2, 3, 5, n]))
        if trial % 3 == 0:
            B = np.abs(rng.normal(0, 1.0, (n, r)))
            B = B / np.maximum(np.linalg.norm(B, axis=1, keepdims=True), 1e-12) * rng.uniform(0.3, 1.0, (n, 1))
            G = B @ B.T
        elif trial % 3 == 1:
            m_clq = int(rng.choice([3, 4, 5]))
            lbl = rng.integers(0, m_clq, n)
            G = (lbl[:, None] == lbl[None, :]).astype(float)
        else:
            G = np.zeros((n, n))
            ws = 0.0
            for _ in range(4):
                wt = rng.uniform(0.1, 1.0)
                lbl = rng.integers(0, int(rng.choice([2, 3, 4])), n)
                G += wt * (lbl[:, None] == lbl[None, :]).astype(float)
                ws += wt
            G /= ws

        x = rng.dirichlet(np.ones(n) * rng.uniform(0.4, 3.0))
        d = G @ x
        g = float(x @ d)
        if g < 1e-9:
            continue
        sig2 = float(np.sum(x * (d - g) ** 2))
        s = g * g + sig2
        Z = float(np.einsum("i,j,k,ij,jk,ki->", x, x, x, G, G, G))
        assert Z <= s + 1e-12

        # Unconstrained random skew vector cochain V (NO ||V_ij|| <= W_ij, NO triangle cuts!)
        V = rng.normal(0, 1.0, (n, n, 3))
        V = 0.5 * (V - np.transpose(V, (1, 0, 2)))
        quad = float(np.einsum("k,i,j,ij,kid,kjd->", x, x, x, G, V, V))
        lin = float(-np.einsum("i,j,i,ij->", x, x, d, V[:, :, 0]) + np.einsum("i,j,j,ij->", x, x, d, V[:, :, 0]))
        phi43 = g * (1.0 - 2.0 * g) + 2.0 * sig2 - (1.0 / 3.0) * Z + quad + lin

        sx = np.sqrt(x)
        GX = (sx[:, None] * G) * sx[None, :]
        evals, evecs = np.linalg.eigh(GX)
        pos = evals > 1e-11
        lam = evals[pos]
        c = evecs[:, pos].T @ sx
        w_a = lam * c * c
        max_spec_err = max(max_spec_err, abs(g - float(np.sum(w_a))), abs(s - float(np.sum(lam * w_a))))
        harm = float(np.sum(2.0 * np.outer(w_a, w_a) / (lam[:, None] + lam[None, :])))
        lb_spec = 2.0 * s - 4.0 * g * g + harm - (1.0 / 3.0) * Z
        lb_pure = (5.0 / 3.0) * s - 4.0 * g * g + (g ** 3) / s
        lb_sos = (g ** 3) * (5.0 - 12.0 * g) / (5.0 * s)

        assert phi43 >= lb_spec - 1e-10
        assert lb_spec >= lb_pure - 1e-10
        if g <= 5.0 / 12.0:
            n_checked += 1
            assert lb_pure >= lb_sos - 1e-12 and lb_pure > 0.0
            min_lb_512 = min(min_lb_512, lb_pure)
            min_phi_512 = min(min_phi_512, phi43)

    print(f"  400 PSD gap kernels tested ({n_checked} with g <= 5/12): max_spec_err = {max_spec_err:.2e}")
    print(f"  For g <= 5/12: min closed-form bound = {min_lb_512:+.8f} (> 0), min unconstrained (4/3)Phi_USC = {min_phi_512:+.8f} (> 0)")


def section_5_theorem_62_sdp_suite():
    print("\n" + "=" * 78)
    print("SECTION 5: THEOREM 62 — EXACT CONVEX SDP VERIFICATION OF VSG-TriWedge-USC^+")
    print("=" * 78)

    rng = np.random.default_rng(152035)
    cases = []

    # 1. Astra 11v
    A11 = np.zeros((11, 11))
    for i in range(8):
        A11[i, (i + 1) % 8] = 1.0
        A11[i, (i + 3) % 8] = 1.0
    A11[:8, 8] = 1.0
    A11[8, 9] = 1.0
    A11[9, 10] = 1.0
    A11[10, :8] = 1.0
    w11 = np.array([20] * 8 + [167, 158, 161], dtype=float) / 646.0
    cases.append(("Astra_11v_w", 1.0 - (A11 + A11.T) - np.eye(11), w11, False))

    # 2. C_7^{1,2} skewed
    A7 = np.zeros((7, 7))
    for i in range(7):
        A7[i, (i + 1) % 7] = 1.0
        A7[i, (i + 2) % 7] = 1.0
    cases.append(("C7_12_skew", 1.0 - (A7 + A7.T) - np.eye(7), np.array([0.22, 0.08, 0.22, 0.08, 0.20, 0.10, 0.10]), False))

    # 3. Barrier 18 compressed 10v
    G_b18 = np.zeros((10, 10))
    G_b18[0, 5] = G_b18[5, 0] = 1.0
    for u in [1, 2, 3, 4]:
        for v in [6, 7, 8, 9]:
            G_b18[u, v] = G_b18[v, u] = 1.0
    for u, v in [(1, 3), (2, 4), (6, 8), (7, 9)]:
        G_b18[u, v] = G_b18[v, u] = 1.0
    x_b18 = np.array([0.185] + [0.315 / 4] * 4 + [0.185] + [0.315 / 4] * 4)
    cases.append(("B18_10v_small", G_b18, x_b18, False))

    # 4. Barrier 19 compressed n=4 & asymmetric n=4 & n=8 K_4 U K_{1,1} U C_2
    G4 = np.zeros((4, 4))
    G4[0, 1] = G4[1, 0] = 1.0
    cases.append(("B19_n4_sym", G4, np.array([0.1, 0.1, 0.4, 0.4]), False))
    cases.append(("B19_n4_asym", G4, np.array([0.05, 0.25, 0.35, 0.35]), False))

    G8 = np.zeros((8, 8))
    for i in range(4):
        for j in range(i + 1, 4):
            G8[i, j] = G8[j, i] = 1.0
    G8[4, 5] = G8[5, 4] = 1.0
    cases.append(("K4_U_K11_U_C2", G8, np.array([0.12] * 4 + [0.08, 0.08, 0.18, 0.18]), False))

    # 5. High-negative-eigenvalue irregular graphs (bipartite, rook+iso, C6+K6)
    G_bip = np.zeros((10, 10))
    for i in range(4):
        for j in range(4, 8):
            G_bip[i, j] = G_bip[j, i] = 1.0
    cases.append(("Irreg_K44_U_2iso", G_bip, np.array([0.12] * 4 + [0.06] * 4 + [0.14, 0.14]), False))

    G_r15 = np.zeros((15, 15))
    for i in range(12):
        r1, c1 = divmod(i, 3)
        for j in range(i + 1, 12):
            r2, c2 = divmod(j, 3)
            if r1 == r2 or c1 == c2:
                G_r15[i, j] = G_r15[j, i] = 1.0
    cases.append(("Rook4x3_U_3iso", G_r15, np.array([0.85 / 12] * 12 + [0.05] * 3), False))

    G_c6 = np.zeros((12, 12))
    for i in range(6):
        G_c6[i, (i + 1) % 6] = G_c6[(i + 1) % 6, i] = 1.0
    for i in range(6, 12):
        for j in range(i + 1, 12):
            G_c6[i, j] = G_c6[j, i] = 1.0
    cases.append(("Irreg_C6_U_K6", G_c6, np.array([0.45 / 6] * 6 + [0.55 / 6] * 6), False))

    # 6. 18v 6-regular huge eclipse (regular & skewed)
    G_ecl18 = np.zeros((18, 18))
    G_ecl18[0, 1] = G_ecl18[1, 0] = 1.0
    for u in [0, 1]:
        for v in range(2, 7):
            G_ecl18[u, v] = G_ecl18[v, u] = 1.0
    for u in range(2, 7):
        for v in range(7, 11):
            G_ecl18[u, v] = G_ecl18[v, u] = 1.0
    G_ecl18[7, 8] = G_ecl18[8, 7] = 1.0
    G_ecl18[9, 10] = G_ecl18[10, 9] = 1.0
    for u in range(11, 18):
        for v in range(u + 1, 18):
            G_ecl18[u, v] = G_ecl18[v, u] = 1.0
    x_ecl_s = np.array([0.07, 0.07] + [0.045] * 5 + [0.06] * 4 + [0.05642857] * 7)
    x_ecl_s /= x_ecl_s.sum()
    cases.append(("18v_Eclipse_reg", G_ecl18, np.ones(18) / 18.0, False))
    cases.append(("18v_Eclipse_skew", G_ecl18, x_ecl_s, False))

    # 7. Continuum G[K_infty] disjoint 4K3 skewed
    G_c12 = np.zeros((12, 12))
    for blk in range(4):
        for i in range(3 * blk, 3 * blk + 3):
            for j in range(i + 1, 3 * blk + 3):
                G_c12[i, j] = G_c12[j, i] = 1.0
    x_c12 = np.array([0.11] * 3 + [0.10] * 3 + [0.07] * 3 + [0.0533333] * 3)
    x_c12 /= x_c12.sum()
    cases.append(("Cont_4K3_skew", G_c12, x_c12, True))

    # 8. 6 random supercritical high-Z irregular graphs (3 finite + 3 continuum G[K_infty])
    added = 0
    while added < 6:
        cont = added >= 3
        n = 10 if not cont else 12
        G = np.zeros((n, n))
        c1 = 4 if not cont else 3
        for i in range(c1):
            for j in range(i + 1, c1):
                G[i, j] = G[j, i] = 1.0
        for i in range(c1, n):
            for j in range(i + 1, n):
                if rng.random() < (0.55 if not cont else 0.16):
                    G[i, j] = G[j, i] = 1.0
        for i in range(c1):
            for j in range(c1, n):
                if rng.random() < 0.14:
                    G[i, j] = G[j, i] = 1.0
        x = rng.dirichlet(np.ones(n) * (1.8 if not cont else 3.0))
        G_chk = G.copy()
        np.fill_diagonal(G_chk, 1.0 if cont else 0.0)
        if float(x @ G_chk @ x) <= 0.332:
            cases.append((f"Rand{'Cont' if cont else 'Fin'}_{added}", G, x, cont))
            added += 1

    min_p = 1e9
    min_d = 1e9
    for name, G, x, cont in cases:
        data = build_vsg_triwedge_usc_sdp(G, x, continuum_kbar=cont, add_wedge_cuts=True)
        pv, dv = solve_sdp_pdhg(data, max_iter=1500)
        assert pv > 0.0 and dv > 0.0, f"Failed on {name}: P={pv}, D={dv}"
        min_p = min(min_p, pv)
        min_d = min(min_d, dv)
        print(
            f"  [{name:17s}] cont={str(cont):5s} g={data['g']:.4f} sig2={data['sig2']:.5f} "
            f"Z={data['Z']:.5f} | P={pv:+.6f} CERT_D={dv:+.6f}"
        )

    print(f"  ALL {len(cases)}/{len(cases)} VSG-TriWedge-USC^+ benchmarks CERTIFIED POSITIVE: min P = {min_p:+.6f}, min CERT_D = {min_d:+.6f}")


def main():
    t0 = time.time()
    section_1_barrier_18()
    section_2_barrier_19()
    section_3_theorem_61_oai_astra()
    section_4_theorem_63_psd_gap()
    section_5_theorem_62_sdp_suite()
    print(f"\nROUND 15 LAB PASSED ALL ASSERTIONS IN {time.time() - t0:.2f}s (EXIT=0)")


if __name__ == "__main__":
    main()
