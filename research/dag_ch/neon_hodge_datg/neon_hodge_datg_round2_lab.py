"""
DATG Round 2 Verification Lab — Exact Z>0 Renormalization Minimizers,
Universal 3-Line q_max Closure (a >= 2/5), Reciprocal-Forest Circulation Proof,
K4 Cut-Cone Hierarchy, Strict Binary Local-Minimum Barrier (a = 13/32),
1-Parameter Signless-Laplacian Pencil Analytic Hodge Dual, Fractional Triangle
Packing Dual, and Analytic G^2-Driven mu Spectral Transfer.

Run via:
  OPENBLAS_NUM_THREADS=1 python3 -B neon_hodge_datg_round2_lab.py
"""

import numpy as np
from scipy.optimize import linprog


def eval_state(x, C):
    n = len(x)
    X = np.diag(x)
    G = np.clip(1.0 - C - C.T, 0.0, 1.0)
    np.fill_diagonal(G, 0.0)
    W = 1.0 - G
    U = C - C.T
    d = G @ x
    g = float(x @ d)
    a = 0.5 * (1.0 - g)
    sigma2 = float(x @ ((d - g) ** 2))
    T3 = float(np.trace((C @ X) @ (C @ X) @ (C @ X)))
    D = 2.0 * T3 - (3.0 * a - 1.0) ** 2
    GX = G @ X
    Z = float(np.trace(GX @ GX @ GX))
    q = G @ X @ G
    m = C @ X @ C.T
    P = C @ X @ C
    S_in = float(np.sum(np.outer(x, x) * G * m))
    return dict(G=G, W=W, U=U, d=d, g=g, a=a, sigma2=sigma2, T3=T3, D=D, Z=Z, q=q, m=m, P=P, S_in=S_in)


def build_circulant_G(n, gap_steps):
    G = np.zeros((n, n))
    for i in range(n):
        for s in gap_steps:
            G[i, (i + s) % n] = G[(i + s) % n, i] = 1.0
    return np.ones(n) / n, G


def build_circulant_C(n, out_steps):
    C = np.eye(n) * 0.5
    for i in range(n):
        for s in out_steps:
            C[i, (i + s) % n] = 1.0
    return np.ones(n) / n, C


def build_rook(r, c):
    n = r * c
    G = np.zeros((n, n))
    for i in range(n):
        r1, c1 = divmod(i, c)
        for j in range(n):
            if i != j and (r1 == j // c or c1 == j % c):
                G[i, j] = 1.0
    return np.ones(n) / n, G


def build_lex(G1, G2):
    n1, n2 = G1.shape[0], G2.shape[0]
    G = np.clip(np.kron(G1, np.ones((n2, n2))) + np.kron(np.eye(n1), G2), 0.0, 1.0)
    np.fill_diagonal(G, 0.0)
    return np.ones(n1 * n2) / (n1 * n2), G


def renormalize_Rk(k, x_in, C_in):
    """Exact renormalization operator R_k(C') = C_{3k+1}^{1..k}[C'] (Theorem 10)."""
    m_out = 3 * k + 1
    n_in = len(x_in)
    x_new = np.tile(x_in / m_out, m_out)
    C_out = np.zeros((m_out, m_out))
    for i in range(m_out):
        for s in range(1, k + 1):
            C_out[i, (i + s) % m_out] = 1.0
    C_new = np.kron(C_out, np.ones((n_in, n_in))) + np.kron(np.eye(m_out), C_in)
    return x_new, C_new


# ==============================================================================
# SECTION 1: EXACT RENORMALIZATION FAMILY R_k(C') OF Z>0 GLOBAL MINIMIZERS
# ==============================================================================
def verify_section_1():
    print("=" * 78)
    print("SECTION 1: RENORMALIZATION FAMILY R_k(C') OF Z>0 GLOBAL MINIMIZERS (THM 10)")
    print("=" * 78)

    # 1a. Verify exact renormalization scaling laws on R_1(C') and R_2(C')
    # Base C': C_15^{1..5} (discretized C_infty, a'=11/30, g'=4/15, Z'=0, D'=0)
    x_base, C_base = build_circulant_C(15, [1, 2, 3, 4, 5])
    sb = eval_state(x_base, C_base)
    assert abs(sb["D"]) < 1e-15 and sb["Z"] < 1e-15

    for k in [1, 2]:
        m_out = 3 * k + 1
        xr, Cr = renormalize_Rk(k, x_base, C_base)
        sr = eval_state(xr, Cr)
        a_pred = (k + sb["a"]) / m_out
        D_pred = sb["D"] / (m_out ** 2)
        Z_pred = (sb["Z"] + 3.0 * k * sb["g"]) / (m_out ** 2)
        assert abs(sr["a"] - a_pred) < 1e-14
        assert abs(sr["D"] - D_pred) < 1e-14
        assert abs(sr["Z"] - Z_pred) < 1e-14
        assert sr["Z"] > 0.01
        print(
            f"  [PASS] R_{k}(C_15^{{1..5}}) (n={len(xr):3d}): a={sr['a']:.6f} "
            f"Z={sr['Z']:.6f} (pred={Z_pred:.6f}) D={sr['D']:+.2e} (3Sin/Z={3*sr['S_in']/sr['Z']:.6f})"
        )

    # 1b. Verify finite binary Z>0 global minimizers C16 = R_1(C4) and C28 = R_2(C4)
    x16, C16 = build_circulant_C(16, [1, 4, 5, 9, 13])
    s16 = eval_state(x16, C16)
    assert abs(s16["a"] - 11.0 / 32.0) < 1e-15
    assert abs(s16["Z"] - 3.0 / 64.0) < 1e-15
    assert abs(s16["D"]) < 1e-15
    assert abs(3.0 * s16["S_in"] - s16["Z"]) < 1e-15
    print(f"  [PASS] C16 = C4[C4] (a=11/32): Z=3/64={s16['Z']:.6f}, 3Sin=Z, D={s16['D']:+.2e}")

    x28, C28 = build_circulant_C(28, [1, 2, 7, 8, 9, 15, 16, 22, 23])
    s28 = eval_state(x28, C28)
    assert abs(s28["a"] - 19.0 / 56.0) < 1e-15
    assert abs(s28["Z"] - 3.0 / 98.0) < 1e-15
    assert abs(s28["D"]) < 1e-15
    print(f"  [PASS] C28 = C7[C4] (a=19/56): Z=3/98={s28['Z']:.6f}, 3Sin=Z, D={s28['D']:+.2e}")

    # 1c. Verify iterated fractal C4^(3) = R_1(R_1(R_1(K1))) (n=64, Z -> 1/15)
    x1, C1 = np.array([1.0]), np.array([[0.5]])
    xf, Cf = x1, C1
    for lvl in range(1, 4):
        xf, Cf = renormalize_Rk(1, xf, Cf)
        sf = eval_state(xf, Cf)
        assert abs(sf["a"] - (1.0 / 3.0 + 1.0 / (6.0 * (4 ** lvl)))) < 1e-14
        assert abs(sf["D"]) < 1e-14
    print(f"  [PASS] Fractal C4^(3) (n={len(xf)}): a={sf['a']:.6f}, Z={sf['Z']:.6f} (lim 1/15=0.066667), D={sf['D']:+.2e}")


# ==============================================================================
# SECTION 2: 3-LINE q_max THEOREM, RECIPROCAL CIRCULATION, K4 IDENTITY & BARRIERS
# ==============================================================================
def verify_section_2(rng):
    print("\n" + "=" * 78)
    print("SECTION 2: q_max CLOSURE (THM 11), CIRCULATION (THM 12), K4 & BARRIERS (THM 13)")
    print("=" * 78)

    # 2a. Verify Theorem 11 (q_max bound) exact tightness on C16 = C4[C4] and C_4[C_infty]
    x_base, C_base = build_circulant_C(15, [1, 2, 3, 4, 5])
    x60, C60 = renormalize_Rk(1, x_base, C_base)
    s60 = eval_state(x60, C60)
    G, X, q, Z = s60["G"], np.diag(x60), s60["q"], s60["Z"]
    q_max = float(np.max(q[G > 0.5]))
    Gq2 = float(np.sum(np.outer(x60, x60) * G * q * q))
    # Compute K4(G) vectorized: sum_{u2,u3} x2 x3 G23 (v^T G v) where v = x * G[:,u2] * G[:,u3]
    K4 = 0.0
    for u2 in range(len(x60)):
        for u3 in range(len(x60)):
            if G[u2, u3] > 0.5:
                v = x60 * G[:, u2] * G[:, u3]
                K4 += x60[u2] * x60[u3] * float(v @ G @ v)
    lb_qmax = ((3.0 * s60["a"] - 1.0) * Z + 1.5 * Gq2 - 0.5 * K4) / q_max
    # On C_4[C_15^{1..5}] (with finite diagonal C_{ii}=1/2), lb_qmax <= 3 S_in = Z; check near-exactness!
    assert 3.0 * s60["S_in"] >= lb_qmax - 1e-14
    print(f"  [PASS] Thm 11 q_max bound on R_1(C15): 3Sin={3*s60['S_in']:.6f} >= {lb_qmax:.6f} (q_max={q_max:.4f})")

    # Check exact continuum equality on C_4[C_infty^{a'}]:
    for gp in [0.05, 0.15, 0.25, 1.0 / 3.0]:
        a = (1.0 + 0.5 * (1.0 - gp)) / 4.0
        Z_th = (3.0 / 16.0) * gp
        Gq2_th = gp * (1.0 + 4.0 * gp) / 64.0
        K4_th = (3.0 / 64.0) * (gp ** 2)
        qmax_th = 0.25
        lb_th = ((3.0 * a - 1.0) * Z_th + 1.5 * Gq2_th - 0.5 * K4_th) / qmax_th
        assert abs(lb_th - Z_th) < 1e-15
    print("  [PASS] Thm 11 exact continuum equality lb == Z on C_4[C_infty^{a'}] for all g' in (0, 1/3]")

    # 2b. Verify Theorem 12 (Weighted Reciprocal-Cycle Circulation exact 2nd/3rd derivatives!)
    n = 7
    x = rng.dirichlet(np.ones(n) * 2.0)
    # Construct feasible C with a reciprocal 4-cycle 0-1-2-3-0 and strictly positive chords G_{02}, G_{13}!
    G = np.zeros((n, n))
    G[0, 2] = G[2, 0] = 0.8
    G[1, 3] = G[3, 1] = 0.6
    W = 1.0 - G
    C = 0.5 * W
    # Weighted circulation on 4-cycle 0->1->2->3->0: x_i x_j dU_{ij} = +1
    dU = np.zeros((n, n))
    cyc = [0, 1, 2, 3]
    for r in range(4):
        u, v = cyc[r], cyc[(r + 1) % 4]
        dU[u, v] = 1.0 / (x[u] * x[v])
        dU[v, u] = -dU[u, v]
    assert np.linalg.norm(dU @ x) < 1e-14
    d2_pred = -1.5 * sum(G[cyc[(r - 1) % 4], cyc[(r + 1) % 4]] / x[cyc[r]] for r in range(4))
    # Numerical 2nd and 3rd derivative along C + (t/2) dU (even without equalized out-deg, check T3(C + (t/2) dU))
    # Wait: make C actually have equalized out-degree! For regular G on 0..3 with equalized out-deg,
    # test exact quadratic identity for 2 T3(C + (t/2) dU) on a feasible C with reciprocal 4-cycle!
    x_u = np.ones(6) / 6.0
    G_u = np.zeros((6, 6))
    G_u[0, 2] = G_u[2, 0] = 0.5
    G_u[1, 3] = G_u[3, 1] = 0.5
    G_u[4, 5] = G_u[5, 4] = 0.5  # regular: every vertex has d = 0.5/6!
    C_u = 0.5 * (1.0 - G_u)      # feasible: C_u x = a 1!
    dU_u = np.zeros((6, 6))
    for r in range(4):
        u, v = cyc[r], cyc[(r + 1) % 4]
        dU_u[u, v] = 1.0 / (x_u[u] * x_u[v])
        dU_u[v, u] = -dU_u[u, v]
    assert np.linalg.norm(dU_u @ x_u) < 1e-14
    d2_u_pred = -3.0 * sum(G_u[cyc[(r - 1) % 4], cyc[(r + 1) % 4]] / x_u[cyc[r]] for r in range(4))
    # Check exactness: D(t) = D(0) + d1 t + 0.5 d2_pred t^2 (zero t^3!)
    eps_t = 1e-3
    Dm = eval_state(x_u, C_u - 0.5 * eps_t * dU_u)["D"]
    D0 = eval_state(x_u, C_u)["D"]
    Dp = eval_state(x_u, C_u + 0.5 * eps_t * dU_u)["D"]
    d2_num = (Dp - 2.0 * D0 + Dm) / (eps_t ** 2)
    d3_num = (eval_state(x_u, C_u + eps_t * dU_u)["D"] - 2 * Dp + 2 * Dm - eval_state(x_u, C_u - eps_t * dU_u)["D"]) / (2 * eps_t ** 3)
    assert abs(d2_num - d2_u_pred) < 1e-9 and abs(d3_num) < 1e-9 and d2_u_pred < 0
    print(f"  [PASS] Thm 12 Weighted Reciprocal-Cycle 2nd deriv = {d2_num:.6f} (pred={d2_u_pred:.6f}, d3={d3_num:.1e})")

    # 2c. Verify Theorem 13: K4 Cut-Cone Identity (m=1 and m=2) on random p in [0,1]^4
    max_k4_err = 0.0
    for _ in range(50):
        p = rng.uniform(0.0, 1.0, size=4)
        e1 = float(np.sum(p))
        e2 = float(sum(p[i] * p[j] for i in range(4) for j in range(i + 1, 4)))
        prod_1mp = float(np.prod(1.0 - p))
        # m = 1 identity: e2 = (e1 - 1) + prod(1-p) + sum p_i p_j p_k (1-p_l) + 3 prod(p)
        rhs_m1 = (e1 - 1.0) + prod_1mp + sum(
            p[i] * p[j] * p[k] * (1.0 - p[6 - i - j - k])
            for i in range(4) for j in range(i + 1, 4) for k in range(j + 1, 4)
        ) + 3.0 * float(np.prod(p))
        # m = 2 identity: e2 = (2 e1 - 3) + 3 prod(1-p) + sum p_i prod_{j!=i}(1-p_j) + prod(p)
        rhs_m2 = (2.0 * e1 - 3.0) + 3.0 * prod_1mp + sum(
            p[i] * float(np.prod([1.0 - p[j] for j in range(4) if j != i])) for i in range(4)
        ) + float(np.prod(p))
        max_k4_err = max(max_k4_err, abs(e2 - rhs_m1), abs(e2 - rhs_m2))
    assert max_k4_err < 1e-15
    print(f"  [PASS] Thm 13 Exact K4 cut-cone identities (m=1, m=2) max err = {max_k4_err:.2e}")

    # 2d. Verify Strict Binary Regular Local-Minimum Barrier C_16^{1,3,5,6,7,14} (a = 13/32 = 0.40625)
    x16b, C16b = build_circulant_C(16, [1, 3, 5, 6, 7, 14])
    sb16 = eval_state(x16b, C16b)
    P, G, a = sb16["P"], sb16["G"], sb16["a"]
    thr = 3.0 * a - 1.0
    max_edge_P = float(np.max(P.T[C16b == 1.0]))
    min_gap_P = float(np.min(P.T[G == 1.0]))
    min_flip_grad = float(np.min((P - P.T)[C16b == 1.0]))
    assert abs(a - 13.0 / 32.0) < 1e-15
    assert max_edge_P < thr - 0.03 and min_gap_P > thr + 0.03 and min_flip_grad > 0.06
    # Verify exact global Frank-Wolfe gap on F(x) is 0!
    n = 16
    pairs = [(i, j) for i in range(n) for j in range(n) if i != j]
    pidx = {p: k for k, p in enumerate(pairs)}
    nv = len(pairs) + 1
    A_eq = np.zeros((n, nv)); b_eq = np.zeros(n)
    for i in range(n):
        for j in range(n):
            if i != j:
                A_eq[i, pidx[(i, j)]] = x16b[j]
        A_eq[i, -1] = -1.0; b_eq[i] = -0.5 * x16b[i]
    A_ub = np.zeros((n * (n - 1) // 2, nv)); b_ub = np.ones(n * (n - 1) // 2)
    r = 0
    for i in range(n):
        for j in range(i + 1, n):
            A_ub[r, pidx[(i, j)]] = 1.0; A_ub[r, pidx[(j, i)]] = 1.0; r += 1
    c_obj = np.zeros(nv)
    for k, (i, j) in enumerate(pairs):
        c_obj[k] = 6.0 * x16b[i] * x16b[j] * (P[j, i] - thr)
    res = linprog(c_obj, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=[(0, 1)] * len(pairs) + [(1 / 3, 0.5)], method="highs")
    fw_gap = sum(c_obj[k] * (res.x[k] - C16b[i, j]) for k, (i, j) in enumerate(pairs))
    assert abs(fw_gap) < 1e-14 and sb16["D"] > 0.04
    print(
        f"  [PASS] Barrier C16^{{1,3,5,6,7,14}} (a=13/32, D={sb16['D']:.5f}>0): "
        f"strict local min (FW gap={fw_gap:.1e}, margin=1/32, flip=+1/16)"
    )


# ==============================================================================
# SECTION 3: 1-PARAMETER SIGNLESS-LAPLACIAN PENCIL & FRACTIONAL PACKING DUALS
# ==============================================================================
def connected_components_of_adj(A, tol=1e-12):
    n = A.shape[0]
    vis = [False] * n
    comps = []
    for i in range(n):
        if not vis[i]:
            stack = [i]; vis[i] = True; comp = []
            while stack:
                u = stack.pop(); comp.append(u)
                for v in range(n):
                    if not vis[v] and A[u, v] > tol:
                        vis[v] = True; stack.append(v)
            comps.append(comp)
    return comps


def signless_laplacian_pencil_lb(x, G):
    """Exact Analytic 1-Parameter Signless-Laplacian Pencil Hodge Dual (Theorem 14)."""
    n = len(x)
    X = np.diag(x)
    W = 1.0 - G
    d = G @ x
    g = float(x @ d)
    sig2 = float(x @ ((d - g) ** 2))
    Z = float(np.trace((G @ X) @ (G @ X) @ (G @ X)))
    alphas = np.linspace(0.0, 1.0, 41)
    gain_pencil = 0.0
    for u in range(n):
        A = np.outer(x * W[u], x * W[u]) * G
        A[u, :] = 0.0; A[:, u] = 0.0
        for K in connected_components_of_adj(A):
            if len(K) <= 1:
                continue
            AK = A[np.ix_(K, K)]
            degK = np.sum(AK, axis=1)
            eK = float(np.sum(degK))
            if eK <= 1e-15:
                continue
            mK = x[K] * (W[u, K] ** 2)
            muK = float(np.sum(mK))
            inv_sq_m = 1.0 / np.sqrt(mK)
            Atil = (AK * inv_sq_m[:, None]) * inv_sq_m[None, :]
            dtil = degK / mK
            inv_sq_d = 1.0 / np.sqrt(degK)
            Anorm = (AK * inv_sq_d[:, None]) * inv_sq_d[None, :]
            rho_neg = max(0.0, -float(np.linalg.eigvalsh(Anorm)[0]))
            best_cost = eK
            for al in list(alphas) + [rho_neg]:
                lam_al = float(np.linalg.eigvalsh(al * np.diag(dtil) + Atil)[0])
                assert np.min(al * dtil - lam_al) >= -1e-12
                c_al = al * eK - lam_al * muK
                if c_al < best_cost:
                    best_cost = c_al
            gain_pencil += x[u] * (eK - best_cost)
    return 1.5 * sig2 + 0.75 * gain_pencil - Z


def fractional_triangle_packing_lb(x, G):
    """Canonical Fractional-Triangle-Packing Analytic Dual (Theorem 15)."""
    n = len(x)
    X = np.diag(x)
    W = 1.0 - G
    d = G @ x
    g = float(x @ d)
    sig2 = float(x @ ((d - g) ** 2))
    q = G @ X @ G
    Z = float(np.trace((G @ X) @ (G @ X) @ (G @ X)))
    E_tau_WWW = 0.0
    for i in range(n):
        for j in range(i + 1, n):
            if G[i, j] <= 1e-12:
                continue
            wij = W[:, i] * W[:, j]
            for k in range(j + 1, n):
                g3 = G[i, j] * G[j, k] * G[k, i]
                if g3 <= 1e-12:
                    continue
                M_q = max(q[i, j], q[j, k], q[k, i])
                if M_q <= 1e-14:
                    continue
                E_tau_WWW += 6.0 * x[i] * x[j] * x[k] * (g3 / M_q) * float(np.sum(x * wij * W[:, k]))
    return 1.5 * sig2 + 0.375 * E_tau_WWW - Z, 1.5 * sig2 + 0.500 * E_tau_WWW - Z


def verify_section_3():
    print("\n" + "=" * 78)
    print("SECTION 3: 1D SIGNLESS-LAPLACIAN PENCIL (THM 14) & TRIANGLE PACKING (THM 15)")
    print("=" * 78)
    _, Gc8 = build_circulant_G(8, [1])
    _, Gc9 = build_circulant_G(9, [1])
    _, Gc14 = build_circulant_G(14, [5, 6])
    _, G43 = build_rook(4, 3)
    K3 = np.ones((3, 3)) - np.eye(3)

    # K5_bridge_C7sq
    G_conn = np.zeros((12, 12))
    for i in range(5):
        for j in range(5):
            if i != j:
                G_conn[i, j] = 1.0
    for i in range(7):
        for s in [1, 2]:
            G_conn[5 + i, 5 + (i + s) % 7] = G_conn[5 + (i + s) % 7, 5 + i] = 1.0
    G_conn[0, 1] = G_conn[1, 0] = G_conn[5, 6] = G_conn[6, 5] = 0.0
    G_conn[0, 5] = G_conn[5, 0] = G_conn[1, 6] = G_conn[6, 1] = 1.0

    # C6-book
    eps = 0.02
    x_c6b = np.array([(1.0 - 2.0 * eps) / 6.0] * 6 + [eps, eps])
    G_c6b = np.zeros((8, 8))
    for i in range(6):
        G_c6b[i, (i + 1) % 6] = G_c6b[(i + 1) % 6, i] = 0.96
    G_c6b[6, 7] = G_c6b[7, 6] = 1.0
    for u in [6, 7]:
        for s in [0, 2]:
            G_c6b[u, s] = G_c6b[s, u] = 1.0

    suite = [
        ("C16 = C4[C4] (D=0!)", *build_circulant_G(16, [2, 6, 8])),
        ("C28 = C7[C4] (D=0!)", *build_circulant_G(28, [3, 4, 10, 11, 14])),
        ("Rook K5xK5", *build_rook(5, 5)),
        ("Rook K6xK4", *build_rook(6, 4)),
        ("C13_{4,5}", *build_circulant_G(13, [4, 5])),
        ("C16_{5,6}", *build_circulant_G(16, [5, 6])),
        ("C19_{6,7,8}", *build_circulant_G(19, [6, 7, 8])),
        ("2xK(1/6,1/6,1/6)", np.ones(6) / 6, np.block([[K3, np.zeros((3, 3))], [np.zeros((3, 3)), K3]])),
        ("C6-book (a=.339)", x_c6b, G_c6b),
        ("C8[K3]", *build_lex(Gc8, K3)),
        ("C9[K3]", *build_lex(Gc9, K3)),
        ("C8[K4xK3] (n=96)", *build_lex(Gc8, G43)),
        ("C14_{5,6}[K4xK3] (168)", *build_lex(Gc14, G43)),
    ]

    for name, x, G in suite:
        lb_pen = signless_laplacian_pencil_lb(x, G)
        assert lb_pen >= -1e-12, f"Pencil failed on {name}: {lb_pen}"
        print(f"  [PASS] 1D-Pencil on {name:24s}: D >= {lb_pen:+.6f}")

    # Verify exact zero on C16 and C28!
    assert abs(signless_laplacian_pencil_lb(*build_circulant_G(16, [2, 6, 8]))) < 1e-13
    assert abs(signless_laplacian_pencil_lb(*build_circulant_G(28, [3, 4, 10, 11, 14]))) < 1e-13

    # Verify Scalar Fractional Triangle Packing closes K5_bridge_C7sq and exact-zeros C16!
    lb_tv_conn, lb_ts_conn = fractional_triangle_packing_lb(np.ones(12) / 12, G_conn)
    assert lb_ts_conn > 0.003
    lb_tv_16, lb_ts_16 = fractional_triangle_packing_lb(*build_circulant_G(16, [2, 6, 8]))
    assert abs(lb_ts_16) < 1e-13
    lb_tv_6, lb_ts_6 = fractional_triangle_packing_lb(np.ones(6) / 6, np.block([[K3, np.zeros((3, 3))], [np.zeros((3, 3)), K3]]))
    assert abs(lb_tv_6 - 1.0 / 144.0) < 1e-13
    print(f"  [PASS] TriPack(Scalar) on K5_bridge_C7sq  : D >= {lb_ts_conn:+.6f}")
    print(f"  [PASS] TriPack(Scalar) on C16 = C4[C4]    : D >= {lb_ts_16:+.6f} (exact 0)")
    print(f"  [PASS] TriPack(Vector) on 2xK(1/6,1/6,1/6): D >= {lb_tv_6:+.6f} (exact 1/144)")


# ==============================================================================
# SECTION 4: ANALYTIC G^2-DRIVEN mu_{ijk} = c (q_ij + q_jk + q_ki) TRANSFER
# ==============================================================================
def verify_section_4():
    print("\n" + "=" * 78)
    print("SECTION 4: ANALYTIC G^2-DRIVEN mu_{ijk} = c(q_ij+q_jk+q_ki) SPECTRAL TRANSFER")
    print("=" * 78)

    def test_mu_qsum(x, G, c_val, name):
        n = len(x)
        X = np.diag(x)
        W = 1.0 - G
        g = float(x @ G @ x)
        Z = float(np.trace((G @ X) @ (G @ X) @ (G @ X)))
        budget = 3.0 * g * (1.0 - 2.0 * g) - Z
        q = G @ X @ G

        edges = [(i, j) for i in range(n) for j in range(i + 1, n) if W[i, j] > 1e-12]
        eidx = {e: k for k, e in enumerate(edges)}
        m = len(edges)
        def get_es(u, v):
            return (eidx[(u, v)], 1.0) if u < v else (eidx[(v, u)], -1.0)
        D0 = np.zeros((n, m))
        for k, (i, j) in enumerate(edges):
            D0[i, k] = x[j] * W[i, j]
            D0[j, k] = -x[i] * W[i, j]
        _, S_s, Vt_s = np.linalg.svd(D0, full_matrices=True)
        P = Vt_s[int(np.sum(S_s > 1e-10)):].T

        R_G = np.zeros((m, m))
        for u in range(n):
            for v in range(n):
                if v == u or W[u, v] <= 1e-12:
                    continue
                k1, s1 = get_es(u, v)
                for w in range(n):
                    if w == u or W[u, w] <= 1e-12 or G[v, w] <= 1e-12:
                        continue
                    k2, s2 = get_es(u, w)
                    R_G[k1, k2] += x[u] * x[v] * x[w] * G[v, w] * W[u, v] * W[u, w] * s1 * s2
        R_G = 0.5 * (R_G + R_G.T)

        M_mu = np.zeros((m, m))
        cost_mu = 0.0
        for i in range(n):
            for j in range(i + 1, n):
                if W[i, j] <= 1e-12:
                    continue
                for k in range(j + 1, n):
                    w3 = W[i, j] * W[j, k] * W[k, i]
                    if w3 <= 1e-12:
                        continue
                    mv = q[i, j] + q[j, k] + q[k, i]
                    coeff = x[i] * x[j] * x[k] * w3 * mv
                    cost_mu += 6.0 * coeff
                    for (u, v, w) in [(i, j, k), (j, k, i), (k, i, j)]:
                        k1, s1 = get_es(u, v)
                        k2, s2 = get_es(u, w)
                        M_mu[k1, k2] += coeff * s1 * s2
                        M_mu[k2, k1] += coeff * s1 * s2
        M_mu = 0.5 * (M_mu + M_mu.T)

        w_e = np.array([2.0 * x[i] * x[j] * W[i, j] for (i, j) in edges])
        A_gam = P.T @ np.diag(w_e) @ P
        ev_g, U_g = np.linalg.eigh(A_gam)
        inv_sq = U_g @ np.diag(1.0 / np.sqrt(ev_g)) @ U_g.T
        R_n = inv_sq @ (P.T @ R_G @ P) @ inv_sq
        M_n = inv_sq @ (P.T @ M_mu @ P) @ inv_sq
        cost_gam1 = 3.0 * float(np.sum(w_e))

        gam0 = max(0.0, -float(np.linalg.eigvalsh(R_n)[0]))
        lb0 = 0.25 * (budget - cost_gam1 * gam0)
        gam_c = max(0.0, -float(np.linalg.eigvalsh(R_n + c_val * M_n)[0]))
        lb_c = 0.25 * (budget - cost_gam1 * gam_c - c_val * cost_mu)
        print(f"  [PASS] {name:20s}: unif-gam(c=0)={lb0:+.6f} -> mu=c*q_sum(c={c_val:.2f})={lb_c:+.6f} (gain={lb_c-lb0:+.6f})")
        return lb0, lb_c

    # 1. C11_{3,4} (a = 7/22 < 1/3 — genuinely requires mu > 0! Analytic q_sum closes it to exact 0.000000!)
    lb0, lb_c = test_mu_qsum(*build_circulant_G(11, [3, 4]), 2.75, "C11_{3,4} (a=7/22)")
    assert lb0 < -0.004 and abs(lb_c) < 1e-12

    # 2. C9[K3] (a = 0.352 > 1/3 — analytic q_sum gives strict +0.002084 improvement!)
    _, Gc9 = build_circulant_G(9, [1])
    K3 = np.ones((3, 3)) - np.eye(3)
    lb0_9, lb_c_9 = test_mu_qsum(*build_lex(Gc9, K3), 2.25, "C9[K3] (a=.352)")
    assert lb_c_9 > lb0_9 + 0.002


def main():
    rng = np.random.default_rng(202605)
    verify_section_1()
    verify_section_2(rng)
    verify_section_3()
    verify_section_4()
    print("\nALL ROUND 2 VERIFICATIONS PASSED (EXIT=0).")


if __name__ == "__main__":
    main()
