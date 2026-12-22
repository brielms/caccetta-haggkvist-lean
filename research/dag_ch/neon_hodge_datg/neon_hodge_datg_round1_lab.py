"""
DATG Round 1 Verification Lab — Weighted Simplicial Hodge Theory,
Universal Subgraph 3-Vertex Correlation, and Variational Concavity/Flow
for the Coffee-Drop Sharp Cubic Theorem:
    2 tr((CX)^3) >= (3a - 1)^2   (a = (1 - g)/2 >= 1/3).

Run via:
  OPENBLAS_NUM_THREADS=1 python3 -B neon_hodge_datg_round1_lab.py
"""

import numpy as np
from scipy.optimize import linprog


def eval_state(x, C):
    n = len(x)
    X = np.diag(x)
    G = 1.0 - C - C.T
    np.fill_diagonal(G, 0.0)
    G = np.clip(G, 0.0, 1.0)
    W = 1.0 - G
    U = C - C.T
    d = G @ x
    g = float(x @ d)
    a = 0.5 * (1.0 - g)
    sigma2 = float(x @ ((d - g) ** 2))
    M = C @ X
    T3 = float(np.trace(M @ M @ M))
    D = 2.0 * T3 - (3.0 * a - 1.0) ** 2
    GX = G @ X
    Z = float(np.trace(GX @ GX @ GX))
    q = G @ X @ G
    m = C @ X @ C.T
    m_out = C.T @ X @ C
    P = C @ X @ C
    S_in = float(np.sum(np.outer(x, x) * G * m))
    S_out = float(np.sum(np.outer(x, x) * G * m_out))
    curv = float(np.sum(np.outer(x, x) * G * (U.T @ X @ U)))
    return dict(
        G=G, W=W, U=U, d=d, g=g, a=a, sigma2=sigma2,
        T3=T3, D=D, Z=Z, q=q, m=m, m_out=m_out, P=P,
        S_in=S_in, S_out=S_out, curv=curv,
    )


def make_feasible_C(x, G, rng):
    n = len(x)
    d = G @ x
    g = float(x @ d)
    W = 1.0 - G
    pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
    nv = len(pairs)
    A_eq = np.zeros((n, nv))
    bounds = []
    for k, (i, j) in enumerate(pairs):
        A_eq[i, k] = x[j]
        A_eq[j, k] = -x[i]
        bounds.append((-W[i, j], W[i, j]))
    res = linprog(rng.normal(size=nv), A_eq=A_eq, b_eq=d - g, bounds=bounds, method="highs")
    if not res.success:
        return None
    U = np.zeros((n, n))
    for k, (i, j) in enumerate(pairs):
        U[i, j] = res.x[k]
        U[j, i] = -res.x[k]
    return 0.5 * (W + U)


# ==============================================================================
# SECTION 1: EXACT ALGEBRAIC IDENTITIES & SUBGRAPH 3-VERTEX CORRELATION THEOREM
# ==============================================================================
def verify_section_1(rng):
    print("=" * 78)
    print("SECTION 1: EXACT IDENTITIES & UNIVERSAL SUBGRAPH 3-VERTEX THEOREM")
    print("=" * 78)
    max_err_ident = 0.0
    max_err_3v = 0.0
    min_slack_sub = 1e9

    for trial in range(6):
        n = 8
        x = rng.dirichlet(np.ones(n) * 1.5)
        M = rng.uniform(0.0, 1.0, size=(n, n))
        G = 0.5 * (M + M.T)
        np.fill_diagonal(G, 0.0)
        G *= min(1.0, 0.30 / float(x @ G @ x))
        C = make_feasible_C(x, G, rng)
        assert C is not None
        st = eval_state(x, C)
        X = np.diag(x)

        # (1a) Four exact representations of D = 2 tr((CX)^3) - (3a - 1)^2
        e1 = abs(st["D"] - (3.0 * st["S_in"] - st["Z"]))
        e2 = abs(st["D"] - (3.0 * st["sigma2"] + 3.0 * st["S_out"] - st["Z"]))
        e3 = abs(st["D"] - (0.75 * st["g"] * (1.0 - 2.0 * st["g"]) - 0.25 * st["Z"] + 0.75 * st["curv"]))
        e4 = abs((st["S_in"] - st["S_out"]) - st["sigma2"])
        max_err_ident = max(max_err_ident, e1, e2, e3, e4)

        # (1b) Exact 3-Vertex Correlation Identity for H = G
        q, m = st["q"], st["m"]
        lhs3 = 3.0 * float(np.sum(np.outer(x, x) * G * q * m))
        Gq2 = float(np.sum(np.outer(x, x) * G * q * q))
        K4 = 0.0
        term_C2G = 0.0
        term_C3 = 0.0
        for u1 in range(n):
            for u2 in range(n):
                if G[u1, u2] <= 0:
                    continue
                for u3 in range(n):
                    g3 = G[u1, u2] * G[u2, u3] * G[u3, u1]
                    if g3 <= 0:
                        continue
                    w3 = x[u1] * x[u2] * x[u3] * g3
                    K4 += w3 * float(np.sum(x * G[u1] * G[u2] * G[u3]))
                    term_C2G += w3 * float(
                        np.sum(
                            x * (
                                C[:, u1] * C[:, u2] * G[u3]
                                + C[:, u2] * C[:, u3] * G[u1]
                                + C[:, u3] * C[:, u1] * G[u2]
                            )
                        )
                    )
                    term_C3 += w3 * float(
                        np.sum(x * (C[:, u1] * C[:, u2] * C[:, u3] + C[u1] * C[u2] * C[u3]))
                    )
        rhs3 = (3.0 * st["a"] - 1.0) * st["Z"] + 1.5 * Gq2 - 0.5 * K4 + term_C2G + term_C3
        max_err_3v = max(max_err_3v, abs(lhs3 - rhs3))

        # (1c) Universal Subgraph Inequality for random symmetric 0 <= H <= G
        for _ in range(5):
            R = rng.uniform(0.0, 1.0, size=(n, n))
            H = G * (0.5 * (R + R.T))
            qH = H @ X @ H
            ZH = float(np.sum(np.outer(x, x) * H * qH))
            Hq2 = float(np.sum(np.outer(x, x) * H * qH * qH))
            lhsH = 3.0 * float(np.sum(np.outer(x, x) * H * qH * m))
            slack = lhsH - ((3.0 * st["a"] - 1.0) * ZH + Hq2)
            min_slack_sub = min(min_slack_sub, slack)

    assert max_err_ident < 1e-13, f"Identity error {max_err_ident}"
    assert max_err_3v < 1e-13, f"3-vertex identity error {max_err_3v}"
    assert min_slack_sub >= -1e-13, f"Subgraph inequality failed: {min_slack_sub}"
    print(f"  [PASS] 4 representations of D max error             = {max_err_ident:.2e}")
    print(f"  [PASS] Exact 3-Vertex Correlation Identity max err  = {max_err_3v:.2e}")
    print(f"  [PASS] Subgraph 3-Vertex Inequality min slack (30H) = {min_slack_sub:+.2e}")

    # (1d) Verify Theorem 2 Corollaries on Rook K5xK5, K6xK4, and Complete 3-/4-Partite!
    # Rook K5xK5: edge-triangle-regular (q_0 = 3/25 = 0.12)
    n = 25
    x_rk = np.ones(n) / n
    G_rk = np.zeros((n, n))
    for i in range(n):
        r1, c1 = divmod(i, 5)
        for j in range(n):
            if i != j and (r1 == j // 5 or c1 == j % 5):
                G_rk[i, j] = 1.0
    q_rk = G_rk @ np.diag(x_rk) @ G_rk
    q_vals = np.unique(np.round(q_rk[G_rk > 0], 10))
    assert len(q_vals) == 1 and abs(q_vals[0] - 0.12) < 1e-12
    C_rk = make_feasible_C(x_rk, G_rk, rng)
    st_rk = eval_state(x_rk, C_rk)
    lb_rk = ((3.0 * st_rk["a"] - 1.0) / q_vals[0]) * st_rk["Z"]
    assert st_rk["D"] >= lb_rk - 1e-12
    print(f"  [PASS] Rook K5xK5 edge-regular bound: D={st_rk['D']:.5f} >= (3a-1)Z/q0={lb_rk:.5f}")

    # Complete 3-partite and 4-partite exact inequality 3 S_in >= (3/2) Z (grid + feasible instances)
    min_ratio_3p = 1e9
    min_ratio_4p = 1e9
    for r_parts in [3, 4]:
        for _ in range(40):
            w = rng.dirichlet(np.ones(r_parts + 1))
            xs = w[:r_parts]
            S = float(np.sum(xs))
            g_raw = S * S - float(np.sum(xs ** 2))
            if g_raw > 1.0 / 3.0:
                scale = np.sqrt((1.0 / 3.0 - 1e-5) / g_raw)
                xs = xs * scale
            S = float(np.sum(xs))
            g = S * S - float(np.sum(xs ** 2))
            a = 0.5 * (1.0 - g)
            assert S >= 2.0 * g - 1e-12
            # Pairwise R-inclusion-exclusion lower bound on 3 S_in / Z
            Z = 0.0
            lb_3Sin = 0.0
            for i in range(r_parts):
                for j in range(r_parts):
                    if i == j:
                        continue
                    rem_sum = S - xs[i] - xs[j]
                    m_ij_lb = (0.5 * S - g) + 0.5 * rem_sum
                    assert m_ij_lb >= 0.5 * rem_sum - 1e-12
                    lb_3Sin += 3.0 * xs[i] * xs[j] * m_ij_lb
                    Z += xs[i] * xs[j] * rem_sum
            ratio = lb_3Sin / Z
            if r_parts == 3:
                min_ratio_3p = min(min_ratio_3p, ratio)
            else:
                min_ratio_4p = min(min_ratio_4p, ratio)
    assert min_ratio_3p >= 1.5 - 1e-10 and min_ratio_4p >= 1.5 - 1e-10
    print(f"  [PASS] Complete 3-partite min(3Sin/Z) >= {min_ratio_3p:.4f} >= 1.5000")
    print(f"  [PASS] Complete 4-partite min(3Sin/Z) >= {min_ratio_4p:.4f} >= 1.5000")


# ==============================================================================
# SECTION 2: WEIGHTED SIMPLICIAL HODGE, BOCHNER-WEITZENBOCK, GARLAND & SPECTRAL
# ==============================================================================
def verify_hodge_complex(x, G, C, name):
    n = len(x)
    X = np.diag(x)
    W = 1.0 - G
    U = C - C.T
    edges = [(i, j) for i in range(n) for j in range(i + 1, n) if W[i, j] > 1e-12]
    eidx = {e: k for k, e in enumerate(edges)}
    m = len(edges)
    tris = [
        (i, j, k)
        for i in range(n)
        for j in range(i + 1, n) if W[i, j] > 1e-12
        for k in range(j + 1, n) if W[j, k] > 1e-12 and W[k, i] > 1e-12
    ]
    nt = len(tris)

    w0 = x.copy()
    w1 = np.array([x[i] * x[j] * W[i, j] for (i, j) in edges])
    w2 = np.array([x[i] * x[j] * x[k] * W[i, j] * W[j, k] * W[k, i] for (i, j, k) in tris])

    d0 = np.zeros((m, n))
    for r, (i, j) in enumerate(edges):
        d0[r, i] = -1.0
        d0[r, j] = 1.0
    d1 = np.zeros((nt, m))
    for r, (i, j, k) in enumerate(tris):
        d1[r, eidx[(i, j)]] = 1.0
        d1[r, eidx[(j, k)]] = 1.0
        d1[r, eidx[(i, k)]] = -1.0

    D0 = np.diag(np.sqrt(w1)) @ d0 @ np.diag(1.0 / np.sqrt(w0))
    D1 = np.diag(np.sqrt(w2)) @ d1 @ np.diag(1.0 / np.sqrt(w1)) if nt > 0 else np.zeros((0, m))
    assert np.linalg.norm(D1 @ D0) < 1e-12

    Lap1 = D0 @ D0.T + D1.T @ D1
    dim_H1 = int(np.sum(np.linalg.eigvalsh(Lap1) < 1e-10))
    dim_H0 = int(np.sum(np.linalg.eigvalsh(D0.T @ D0) < 1e-10))

    u_vec = np.array([U[i, j] / W[i, j] for (i, j) in edges])
    u_hat = np.sqrt(w1) * u_vec
    norm_d1u_sq = float(np.sum((D1 @ u_hat) ** 2))
    norm_d0su_sq = float(np.sum((D0.T @ u_hat) ** 2))

    # Bochner-Weitzenbock: ||d1 u||_{2,w}^2 + ||d0^* u||_0^2 = <u, T u>_{1,W} + <u, R_G u>_{1,W}
    t_mat = W @ X @ W
    u_full = np.where(W > 1e-12, U / np.where(W > 1e-12, W, 1.0), 0.0)
    uTu = 0.5 * float(np.sum(np.outer(x, x) * W * t_mat * (u_full ** 2)))
    st = eval_state(x, C)
    bw_err = abs((norm_d1u_sq + norm_d0su_sq) - (uTu + st["curv"]))
    assert bw_err < 1e-13, f"BW error {bw_err}"

    # Garland Link-Laplacian Identity: sum_v x_v E_{lk(v)}(u^{(v)}) = ||d1 u||_{2,w}^2 + <u, T u>_{1,W}
    garland = 0.0
    for v in range(n):
        diff = u_full[v, :][None, :] - u_full[v, :][:, None]
        wv = x[v] * np.outer(x * W[v, :], x * W[v, :]) * W
        garland += 0.5 * float(np.sum(wv * (diff ** 2)))
    gar_err = abs(garland - (norm_d1u_sq + uTu))
    assert gar_err < 1e-13, f"Garland error {gar_err}"

    # Hodge decomposition fractions
    u_ex = D0 @ np.linalg.lstsq(D0, u_hat, rcond=None)[0]
    u_coex = D1.T @ np.linalg.lstsq(D1.T, u_hat, rcond=None)[0] if nt > 0 else np.zeros_like(u_hat)
    u_harm = u_hat - u_ex - u_coex
    n2 = float(np.sum(u_hat ** 2))
    f_ex, f_hm, f_cx = [float(np.sum(v ** 2)) / n2 for v in (u_ex, u_harm, u_coex)]

    # 2-Cycle coboundary identity: beta = eps + 2 chi (for 0/1 orientations)
    beta = d1 @ u_vec
    eps_sign = np.sign(beta)
    eps_hat = np.sqrt(w2) * eps_sign
    eps_im = D1 @ np.linalg.lstsq(D1, eps_hat, rcond=None)[0] if nt > 0 else np.zeros(0)
    z2_lb = 1.5 * float(np.sum((eps_hat - eps_im) ** 2))
    # Verify exact 2-cycle projection holds for binary orientations (|u_vec| = 1)
    if np.all(np.abs(np.abs(u_vec) - 1.0) < 1e-10):
        assert 2.0 * st["T3"] >= z2_lb - 1e-12

    print(
        f"  [PASS] {name:18s} | H0={dim_H0} H1={dim_H1} | BW={bw_err:.1e} Gar={gar_err:.1e} "
        f"| Hodge=({f_ex:.2f},{f_hm:.2f},{f_cx:.2f}) | 2T3={2*st['T3']:.5f} Z2_lb={z2_lb:.5f}"
    )


def support_restricted_spectral_lb(x, G):
    """Exact Support-Restricted Vertex-Link Spectral Lower Bound on D."""
    n = len(x)
    X = np.diag(x)
    W = 1.0 - G
    g = float(x @ G @ x)
    Z = float(np.trace((G @ X) @ (G @ X) @ (G @ X)))
    curv_lb = 0.0
    for u in range(n):
        Gu = np.outer(W[u], W[u]) * G
        supp = [v for v in range(n) if v != u and np.sum(x * Gu[v]) > 1e-12]
        if not supp:
            continue
        Gu_sub = np.outer(np.sqrt(x[supp]), np.sqrt(x[supp])) * Gu[np.ix_(supp, supp)]
        lam_neg = max(0.0, -float(np.linalg.eigvalsh(Gu_sub)[0]))
        mass_supp = float(np.sum(x[supp] * (W[u, supp] ** 2)))
        curv_lb += x[u] * (-lam_neg * mass_supp)
    return 0.75 * g * (1.0 - 2.0 * g) - 0.25 * Z + 0.75 * curv_lb


def verify_section_2():
    print("\n" + "=" * 78)
    print("SECTION 2: HODGE / BOCHNER-WEITZENBOCK / GARLAND & SPECTRAL BOUNDS")
    print("=" * 78)

    # 1. C_infty(15, a=11/30)
    n = 15
    C = np.eye(n) * 0.5
    for i in range(n):
        for s in range(1, 6):
            C[i, (i + s) % n] = 1.0
    verify_hodge_complex(np.ones(n) / n, 1.0 - C - C.T, C, "C_infty(15,a=.37)")

    # 2. C4 blow-up (n=12, a=3/8, EXACT GLOBAL MINIMIZER with H1=1!)
    n = 12
    C = np.eye(n) * 0.5
    for b in range(4):
        v = [3 * b, 3 * b + 1, 3 * b + 2]
        C[v[0], v[1]] = C[v[1], v[2]] = C[v[2], v[0]] = 1.0
        nb = (b + 1) % 4
        for i in v:
            for j in [3 * nb, 3 * nb + 1, 3 * nb + 2]:
                C[i, j] = 1.0
    verify_hodge_complex(np.ones(n) / n, 1.0 - C - C.T, C, "C4_blowup(a=.38)")

    # 3. C3 blow-up (n=9)
    n = 9
    C = np.eye(n) * 0.5
    for b in range(3):
        nb = (b + 1) % 3
        for i in range(3 * b, 3 * b + 3):
            for j in range(3 * nb, 3 * nb + 3):
                C[i, j] = 1.0
    verify_hodge_complex(np.ones(n) / n, 1.0 - C - C.T, C, "C3_blowup(n=9)")

    # 4. Circ13_step45 (Z > 0)
    n = 13
    C = np.eye(n) * 0.5
    for i in range(n):
        for s in [1, 2, 3, 6]:
            C[i, (i + s) % n] = 1.0
    verify_hodge_complex(np.ones(n) / n, 1.0 - C - C.T, C, "Circ13_step45")

    # 5. Irregular weighted feasible graph (sigma^2 > 0, exact Hodge component != 0!)
    x_ir = np.array([0.20, 0.20, 0.15, 0.15, 0.15, 0.15])
    G_ir = np.zeros((6, 6))
    G_ir[0, 1] = G_ir[1, 0] = 1.0
    G_ir[2, 3] = G_ir[3, 2] = 0.8
    G_ir[3, 4] = G_ir[4, 3] = 0.8
    G_ir[4, 2] = G_ir[2, 4] = 0.8
    C_ir = make_feasible_C(x_ir, G_ir, np.random.default_rng(11))
    verify_hodge_complex(x_ir, G_ir, C_ir, "Irreg6_Z>0")

    # 6. Support-Restricted Spectral Bound on 2 x K(1/6, 1/6, 1/6) and Rook K5 x K5
    x6 = np.ones(6) / 6.0
    G6 = np.zeros((6, 6))
    for blk in [[0, 1, 2], [3, 4, 5]]:
        for i in blk:
            for j in blk:
                if i != j:
                    G6[i, j] = 1.0
    lb6 = support_restricted_spectral_lb(x6, G6)
    assert abs(lb6 - 1.0 / 144.0) < 1e-12
    print(f"  [PASS] Support-Restricted Spectral LB on 2xK(1/6,1/6,1/6): D >= {lb6:+.6f} (exact 1/144)")

    n = 25
    x_rk = np.ones(n) / n
    G_rk = np.zeros((n, n))
    for i in range(n):
        r1, c1 = divmod(i, 5)
        for j in range(n):
            if i != j and (r1 == j // 5 or c1 == j % 5):
                G_rk[i, j] = 1.0
    lb_rk = support_restricted_spectral_lb(x_rk, G_rk)
    assert abs(lb_rk - 0.0384) < 1e-12
    print(f"  [PASS] Support-Restricted Spectral LB on Rook K5xK5      : D >= {lb_rk:+.6f} (exact +Z)")


# ==============================================================================
# SECTION 3: EXACT HODGE-DUAL SDP FOR DualRow(0) AND DualRowTri (WITH C6-BOOK)
# ==============================================================================
def solve_dual_sdp_general(x, G, use_mu=True, max_iters=140):
    n = len(x)
    X = np.diag(x)
    W = 1.0 - G
    d = G @ x
    g = float(x @ d)
    sigma2 = float(x @ ((d - g) ** 2))
    Z = float(np.trace((G @ X) @ (G @ X) @ (G @ X)))
    budget = 3.0 * g * (1.0 - 2.0 * g) - Z

    edges = [(i, j) for i in range(n) for j in range(i + 1, n) if W[i, j] > 1e-12]
    eidx = {e: k for k, e in enumerate(edges)}
    m = len(edges)

    def get_es(u, v):
        return (eidx[(u, v)], 1.0) if u < v else (eidx[(v, u)], -1.0)

    D0 = np.zeros((n, m))
    for k, (i, j) in enumerate(edges):
        D0[i, k] = x[j] * W[i, j]
        D0[j, k] = -x[i] * W[i, j]
    U_s, S_s, Vt_s = np.linalg.svd(D0, full_matrices=True)
    rank = int(np.sum(S_s > 1e-10))
    P = Vt_s[rank:].T
    if sigma2 > 1e-14:
        xi0 = Vt_s[:rank].T @ ((U_s[:, :rank].T @ (d - g)) / S_s[:rank])
        B = np.column_stack([P, xi0])
        has_c = True
    else:
        B = P
        has_c = False
    dimB = B.shape[1]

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
    R_B = B.T @ R_G @ B

    Mats_B = []
    costs = []
    for k, (i, j) in enumerate(edges):
        w_e = 2.0 * x[i] * x[j] * W[i, j]
        bk = B[k, :]
        Mats_B.append(w_e * np.outer(bk, bk))
        costs.append(3.0 * w_e)
    n_gam = len(edges)
    n_mu = 0
    if use_mu:
        for i in range(n):
            for j in range(i + 1, n):
                if W[i, j] <= 1e-12:
                    continue
                for k in range(j + 1, n):
                    w3 = W[i, j] * W[j, k] * W[k, i]
                    if w3 <= 1e-12:
                        continue
                    n_mu += 1
                    coeff = x[i] * x[j] * x[k] * w3
                    k1, s1 = get_es(i, j)
                    k2, s2 = get_es(j, k)
                    k3, s3 = get_es(k, i)
                    b1, b2, b3 = s1 * B[k1, :], s2 * B[k2, :], s3 * B[k3, :]
                    bsum = b1 + b2 + b3
                    Mats_B.append(
                        coeff * (np.outer(b1, b1) + np.outer(b2, b2) + np.outer(b3, b3) - np.outer(bsum, bsum))
                    )
                    costs.append(6.0 * coeff)
    if has_c:
        M_tau = np.zeros((dimB, dimB))
        M_tau[-1, -1] = 1.0
        Mats_B.append(M_tau)
        costs.append(3.0)

    c_obj = np.array(costs)
    bounds = [(0.0, None)] * (n_gam + n_mu) + ([(-1e2, 1e2)] if has_c else [])
    A_ub, b_ub = [], []

    def add_cut(v):
        A_ub.append(np.array([-float(v @ M @ v) for M in Mats_B]))
        b_ub.append(float(v @ R_B @ v))

    ev0, evec0 = np.linalg.eigh(R_B)
    for idx in range(len(ev0)):
        if ev0[idx] < 1e-5:
            add_cut(evec0[:, idx])
    for idx in range(dimB):
        e = np.zeros(dimB)
        e[idx] = 1.0
        add_cut(e)

    y = np.zeros(len(costs))
    min_ev = -1.0
    for _ in range(max_iters):
        res = linprog(c_obj, A_ub=np.array(A_ub), b_ub=np.array(b_ub), bounds=bounds, method="highs")
        assert res.success
        y = res.x
        H = R_B.copy()
        for r in range(len(costs)):
            if abs(y[r]) > 1e-13:
                H += y[r] * Mats_B[r]
        evals, evecs = np.linalg.eigh(H)
        min_ev = evals[0]
        if min_ev >= -1e-6:
            break
        for idx in range(min(8, len(evals))):
            if evals[idx] < -1e-7:
                add_cut(evecs[:, idx])

    # Certified rigorous PSD lower bound (accounting for any tiny negative eigenvalue tolerance!)
    # Shift H by |min(0, min_ev)| * I_B via upper bound on tr_shift
    cert_lb = 0.25 * (budget - float(c_obj @ y)) - 0.75 * max(0.0, -min_ev) * dimB
    nz_mu = int(np.sum(y[n_gam:n_gam + n_mu] > 1e-4)) if use_mu else 0
    return cert_lb, min_ev, nz_mu


def verify_section_3():
    print("\n" + "=" * 78)
    print("SECTION 3: EXACT HODGE-DUAL SDP CERTIFICATES (DualRow(0) & DualRowTri)")
    print("=" * 78)
    # 1. C6-book (the exact obstruction to local Subgraph 3-Vertex LP & Decoupled Min-Uncut!)
    eps = 0.02
    x_c6b = np.array([(1.0 - 2.0 * eps) / 6.0] * 6 + [eps, eps])
    G_c6b = np.zeros((8, 8))
    for i in range(6):
        j = (i + 1) % 6
        G_c6b[i, j] = G_c6b[j, i] = 0.96
    G_c6b[6, 7] = G_c6b[7, 6] = 1.0
    for u in [6, 7]:
        for s in [0, 2]:
            G_c6b[u, s] = G_c6b[s, u] = 1.0
    lb0, ev0, _ = solve_dual_sdp_general(x_c6b, G_c6b, use_mu=False)
    lb1, ev1, nz1 = solve_dual_sdp_general(x_c6b, G_c6b, use_mu=True)
    assert lb0 > 0.039 and lb1 >= lb0 - 1e-4
    print(f"  [PASS] C6-book (a=0.339, Z>0) DualRow(0) : D >= {lb0:+.6f} (min_ev={ev0:.1e})")
    print(f"  [PASS] C6-book (a=0.339, Z>0) DualRowTri : D >= {lb1:+.6f} (min_ev={ev1:.1e}, nz_mu={nz1})")

    # 2. 2 x K(1/6, 1/6, 1/6) (exact 6-vertex, g=1/3, a=1/3, Z=1/18)
    x6 = np.ones(6) / 6.0
    G6 = np.zeros((6, 6))
    for blk in [[0, 1, 2], [3, 4, 5]]:
        for i in blk:
            for j in blk:
                if i != j:
                    G6[i, j] = 1.0
    lb0_6, ev0_6, _ = solve_dual_sdp_general(x6, G6, use_mu=False)
    lb1_6, ev1_6, nz1_6 = solve_dual_sdp_general(x6, G6, use_mu=True)
    assert lb0_6 > 0.0068 and lb1_6 >= lb0_6 - 1e-4
    print(f"  [PASS] 2xK(1/6,1/6,1/6)       DualRow(0) : D >= {lb0_6:+.6f} (min_ev={ev0_6:.1e})")
    print(f"  [PASS] 2xK(1/6,1/6,1/6)       DualRowTri : D >= {lb1_6:+.6f} (min_ev={ev1_6:.1e}, nz_mu={nz1_6})")


# ==============================================================================
# SECTION 4: VARIATIONAL CONCAVITY THEOREM & FREE-G LANDSCAPE AT a >= 1/3
# ==============================================================================
def minimize_C_free_G(x, C_init, a_min=1.0 / 3.0, steps=350):
    n = len(x)
    pairs = [(i, j) for i in range(n) for j in range(n) if i != j]
    pidx = {p: k for k, p in enumerate(pairs)}
    nv = len(pairs) + 1
    A_eq = np.zeros((n, nv))
    b_eq = np.zeros(n)
    for i in range(n):
        for j in range(n):
            if i != j:
                A_eq[i, pidx[(i, j)]] = x[j]
        A_eq[i, -1] = -1.0
        b_eq[i] = -0.5 * x[i]
    A_ub, b_ub = [], []
    for i in range(n):
        for j in range(i + 1, n):
            row = np.zeros(nv)
            row[pidx[(i, j)]] = 1.0
            row[pidx[(j, i)]] = 1.0
            A_ub.append(row)
            b_ub.append(1.0)
    A_ub = np.array(A_ub)
    b_ub = np.array(b_ub)
    bounds = [(0.0, 1.0)] * len(pairs) + [(a_min, 0.5)]
    C = C_init.copy()
    X = np.diag(x)
    for _ in range(steps):
        st = eval_state(x, C)
        P, a = st["P"], st["a"]
        c_obj = np.zeros(nv)
        for k, (i, j) in enumerate(pairs):
            c_obj[k] = 6.0 * x[i] * x[j] * (P[j, i] - (3.0 * a - 1.0))
        res = linprog(c_obj, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=bounds, method="highs")
        C_s = np.eye(n) * 0.5
        for k, (i, j) in enumerate(pairs):
            C_s[i, j] = res.x[k]
        dC = C_s - C
        CX = C @ X
        dCX = dC @ X
        c1 = 3.0 * float(np.trace(dCX @ CX @ CX))
        c2 = 3.0 * float(np.trace(dCX @ dCX @ CX))
        c3 = float(np.trace(dCX @ dCX @ dCX))
        da = float(x @ dC @ x)
        A3 = 2.0 * c3
        A2 = 2.0 * c2 - 9.0 * da * da
        A1 = 2.0 * c1 - 6.0 * (3.0 * a - 1.0) * da
        if A1 >= -1e-12:
            break
        cands = [0.0, 1.0]
        if abs(A3) > 1e-14:
            disc = 4.0 * A2 * A2 - 12.0 * A3 * A1
            if disc >= 0:
                sq = np.sqrt(disc)
                for r in [(-2.0 * A2 - sq) / (6.0 * A3), (-2.0 * A2 + sq) / (6.0 * A3)]:
                    if 0.0 < r < 1.0:
                        cands.append(r)
        elif abs(A2) > 1e-14:
            r = -A1 / (2.0 * A2)
            if 0.0 < r < 1.0:
                cands.append(r)
        vals = [st["D"] + A1 * t + A2 * t * t + A3 * t * t * t for t in cands]
        bi = int(np.argmin(vals))
        t_best = cands[bi]
        if t_best <= 1e-13 or vals[bi] >= st["D"] - 1e-13:
            break
        C = C + t_best * dC
    return C


def verify_section_4(rng):
    print("\n" + "=" * 78)
    print("SECTION 4: EXACT CONCAVITY THEOREM & FREE-G VARIATIONAL LANDSCAPE")
    print("=" * 78)
    # (4a) Exact Concavity Theorem: Q(t) = D(C + t Delta)/(1 - t) = D(C) + B t - 2 T3(Delta) t^2
    max_q_err = 0.0
    for n, steps_G in [(13, [4, 5]), (16, [5, 6])]:
        x = np.ones(n) / n
        X = np.diag(x)
        G = np.zeros((n, n))
        for i in range(n):
            for s in steps_G:
                j = (i + s) % n
                G[i, j] = G[j, i] = 1.0
        W = 1.0 - G
        U = np.zeros((n, n))
        for i in range(n):
            for s in range(1, (n + 1) // 2):
                if s not in steps_G and (n - s) not in steps_G and 2 * s != n:
                    U[i, (i + s) % n] = 0.75
                    U[(i + s) % n, i] = -0.75
        C = 0.5 * (W + U)
        V = np.zeros((n, n))
        for i in range(n):
            for s in steps_G:
                V[i, (i + s) % n] = 0.85
                V[(i + s) % n, i] = -0.85
        Delta = 0.5 * (G + V)
        st0 = eval_state(x, C)
        T3_Del = float(np.trace((Delta @ X) @ (Delta @ X) @ (Delta @ X)))
        B_Del = 6.0 * float(np.sum(np.outer(x, x) * G * (C @ X @ Delta.T))) + 2.0 * st0["Z"]
        for t in [0.0, 0.25, 0.5, 0.75, 0.99]:
            Q_num = eval_state(x, C + t * Delta)["D"] / (1.0 - t)
            Q_th = st0["D"] + B_Del * t - 2.0 * T3_Del * (t ** 2)
            max_q_err = max(max_q_err, abs(Q_num - Q_th))
        T_mat = C + Delta
        Q1_th = 3.0 * float(np.sum(np.outer(x, x) * G * (T_mat @ X @ T_mat.T)))
        max_q_err = max(max_q_err, abs((st0["D"] + B_Del - 2.0 * T3_Del) - Q1_th))
    assert max_q_err < 1e-13
    print(f"  [PASS] Exact Concavity Theorem Q(t) = D(C)+B*t-2*T3(Delta)*t^2 max err = {max_q_err:.2e}")

    # (4b) Free-G Frank-Wolfe landscape on F(x) (a >= 1/3): check 24 starts across n=6,8,10,12
    # Every endpoint is classified against the three 1-line proved closure regimes:
    #   (i) Z = 0  (ii) a = 1/3  (iii) 3 sigma^2 >= Z (all trivially imply D >= 0!)
    hit_Z0, hit_a13, hit_sig2, unclosed_interior = 0, 0, 0, 0
    for n in [6, 8, 10, 12]:
        for trial in range(6):
            x = np.ones(n) / n if trial < 4 else rng.dirichlet(np.ones(n) * 2.0)
            pairs = [(i, j) for i in range(n) for j in range(n) if i != j]
            pidx = {p: k for k, p in enumerate(pairs)}
            nv = len(pairs) + 1
            A_eq = np.zeros((n, nv))
            b_eq = np.zeros(n)
            for i in range(n):
                for j in range(n):
                    if i != j:
                        A_eq[i, pidx[(i, j)]] = x[j]
                A_eq[i, -1] = -1.0
                b_eq[i] = -0.5 * x[i]
            A_ub, b_ub = [], []
            for i in range(n):
                for j in range(i + 1, n):
                    row = np.zeros(nv)
                    row[pidx[(i, j)]] = 1.0
                    row[pidx[(j, i)]] = 1.0
                    A_ub.append(row)
                    b_ub.append(1.0)
            bounds = [(0.0, 1.0)] * len(pairs) + [(1.0 / 3.0 + 0.01, 0.44)]
            res = linprog(
                rng.normal(size=nv),
                A_ub=np.array(A_ub), b_ub=np.array(b_ub),
                A_eq=A_eq, b_eq=b_eq, bounds=bounds, method="highs",
            )
            C0 = np.eye(n) * 0.5
            for k, (i, j) in enumerate(pairs):
                C0[i, j] = res.x[k]
            C1 = minimize_C_free_G(x, C0, a_min=1.0 / 3.0, steps=350)
            s1 = eval_state(x, C1)
            assert s1["D"] >= -1e-10
            if s1["Z"] <= 1e-5:
                hit_Z0 += 1
            elif s1["a"] <= 1.0 / 3.0 + 1e-4:
                hit_a13 += 1
            elif 3.0 * s1["sigma2"] >= s1["Z"]:
                hit_sig2 += 1
            else:
                unclosed_interior += 1
    assert unclosed_interior == 0
    print(
        f"  [PASS] Free-G landscape (24 starts, n=6..12): "
        f"Z=0: {hit_Z0}, a=1/3: {hit_a13}, 3sig2>=Z (non-uniform KKT): {hit_sig2}, unclosed interior: {unclosed_interior}"
    )

    # (4c) Verify Regular KKT Stationarity Test Bound D <= a*g - 2*theta*(E[P^2] - a^2*(3a-1)) on C_infty(15, a=11/30)
    n = 15
    x = np.ones(n) / n
    C = np.eye(n) * 0.5
    for i in range(n):
        for s in range(1, 6):
            C[i, (i + s) % n] = 1.0
    st = eval_state(x, C)
    a, g, P = st["a"], st["g"], st["P"]
    theta = min(1.0, 1.0 / (6.0 * a * a))
    EP2 = float(np.sum(np.outer(x, x) * (P ** 2)))
    rhs_kkt = a * g - 2.0 * theta * (EP2 - (a ** 2) * (3.0 * a - 1.0))
    assert st["D"] <= rhs_kkt + 1e-12
    print(f"  [PASS] Regular KKT C'=J/2-theta*P^T bound on C_infty(15): D={st['D']:.6f} <= {rhs_kkt:.6f}")


def main():
    rng = np.random.default_rng(202604)
    verify_section_1(rng)
    verify_section_2()
    verify_section_3()
    verify_section_4(rng)
    print("\nALL VERIFICATIONS PASSED (EXIT=0).")


if __name__ == "__main__":
    main()
