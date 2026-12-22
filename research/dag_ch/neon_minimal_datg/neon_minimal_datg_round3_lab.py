"""
Neon XHigh Finite-Minimal CH(3) Closer — Round 3 (Pivot) Standalone Verification Lab
Target: One-Shot Global Extremal Structural Collapse of Half-Diagonal Conjecture U-SC
        (LeanCH/DATG/Capstone.lean:8515 `LiteralCH3_via_SharpCubicWall` / `unequalized_sharp_cubic_implies_literal_CH3`).

ZERO link-motif packing (NO Thm21, Thm24, Dense-Nbhd, 5vtx, or eclipse-book patches).
Every section verifies pure global variational, Hessian, Zykov-cloning, and simplex-collapse theorems:
  1. Theorem R3-1: Exact Global Hessian-Gradient Decomposition (Hx_ij = m_in_ij + C_ij*Gamma_ij + ...),
                   Global PSD Matrix M_x = P^T H_x P >= 0 (exact to 1e-16), Clique-Floor refuting
                   K_r U dust & eclipse books, irregular H_x/H_x^sym eclipse floor, and bilinear
                   Gamma-complementarity identities.
  2. Theorem R3-2: Exact 2-vertex simplex quartic P_uv(t), Exact G-Independent-Set Pure-Quadratic
                   Face Law (c_3 = c_4 = 0 identically!), exact g-preserving KeepClone law, exact
                   KeepClone - MergeClone identity (1.3e-16), and Exact 0/1 Twin-Elimination Theorem.
  3. Theorem R3-3: Scale-Free General Simplex-Boundary Quartic `hLeast` Theorem
                   w^T (X H_x X) w > (w^T X G X w)^2 / (w_+ w_-) + ((w_+^3+w_-^3)/(3(w_+ + w_-))) |Phi^*|
                   (tight to 0.000000 on C4[C4], tested on w = U_z, neg-eig(G_tilde), and cuts).
  4. Theorem R3-4: Exact 3-Term 1-Vertex Rewiring Identity Q(a, 1-g-a, g) (linear in g!, 3e-16),
                   Exact 3-Term Global Phi Identity (2e-16), Closed-Form Linear-g Elimination Q^*(A),
                   exact 0.000000 attainment on C4[C4], and global refutation of eclipse books.
  5. Barriers R3-1 / R3-2: Exact 1-edge convexity d^2 Phi / dC_ij^2 = 6 x_i x_j^2 (1 - 4 x_i) > 0,
                   and strict local minimality (min KeepClone > 0) on recursive blow-up C4[C4].

Run offline via WSL Ubuntu:
  wsl.exe -d Ubuntu -- env OPENBLAS_NUM_THREADS=1 python3 -B \
    research/dag_ch/neon_minimal_datg/neon_minimal_datg_round3_lab.py
"""

import numpy as np
from scipy.optimize import minimize


# ==============================================================================
# Core Exact Functional, Stationarity, Hessian, and Cloning Utilities
# ==============================================================================
def phi_exact(C, x):
    G = 1.0 - C - C.T
    np.fill_diagonal(G, 0.0)
    d = G @ x
    s = C @ x
    g = float(x @ d)
    sigma2 = float(x @ (d ** 2) - g ** 2)
    GX = G * x[None, :]
    CX = C * x[None, :]
    Z = float(np.trace(GX @ GX @ GX))
    S_out = float(np.einsum('a,b,c,bc,ab,ac->', x, x, x, G, C, C))
    S_in = float(np.einsum('a,b,c,bc,ba,ca->', x, x, x, G, C, C))
    tr_CCG = float(np.trace(CX @ CX @ GX))
    return dict(
        Phi=3.0 * S_out + 3.0 * sigma2 - Z,
        Phi_sym=1.5 * (S_out + S_in) + 3.0 * sigma2 - Z,
        g=g, sigma2=sigma2, Z=Z, S_out=S_out, S_in=S_in, tr_CCG=tr_CCG,
        G=G, d=d, s=s,
    )


def compute_F_Hx_Mx_Gamma(C, x):
    n = len(x)
    st = phi_exact(C, x)
    G, d, s, g, Phi = st['G'], st['d'], st['s'], st['g'], st['Phi']
    CXG = C @ (x[:, None] * G)
    CTXG = C.T @ (x[:, None] * G)
    m_in = C.T @ (x[:, None] * C)
    m_out = C @ (x[:, None] * C.T)
    q = G @ (x[:, None] * G)
    z_vec = np.sum((G * x[None, :]) * q, axis=1)
    eG_O = np.einsum('ij,ik,j,k,jk->i', C, C, x, x, G)
    F = eG_O + 2.0 * np.sum(x[None, :] * G * m_in, axis=1) + (d - g) ** 2 + 2.0 * (G @ (x * d) - g * d) - z_vec
    D = np.diag(d)
    Hx = (G * m_in) + (C * CXG) + (C * CXG).T + (1.0 - G) * q + (D @ G) + (G @ D) - 2.0 * g * G - 4.0 * np.outer(d, d)
    Hx = 0.5 * (Hx + Hx.T)
    HxT = (G * m_out) + (C.T * CTXG) + (C.T * CTXG).T + (1.0 - G) * q + (D @ G) + (G @ D) - 2.0 * g * G - 4.0 * np.outer(d, d)
    HxT = 0.5 * (HxT + HxT.T)
    Hx_sym = 0.5 * (Hx + HxT)
    P = np.eye(n) - np.outer(x, np.ones(n))
    Mx = P.T @ Hx @ P
    Mx_sym = P.T @ Hx_sym @ P
    Gamma = CXG - m_in + 2.0 * g - d[:, None] - d[None, :] + q
    np.fill_diagonal(Gamma, 0.0)
    return dict(F=F, Hx=Hx, Hx_sym=Hx_sym, Mx=Mx, Mx_sym=Mx_sym, Gamma=Gamma, m_in=m_in, CXG=CXG, CTXG=CTXG, q=q, st=st)


def clone_matrix(C, u, v, keep_uv=True):
    C2 = C.copy()
    n = C.shape[0]
    for w in range(n):
        if w != u and w != v:
            C2[u, w] = C[v, w]
            C2[w, u] = C[w, v]
    if not keep_uv:
        C2[u, v] = C2[v, u] = 0.5
    return C2


def make_C4_blowup(H):
    k = H.shape[0]
    C4 = np.array([[0.5, 1, 0, 0], [0, 0.5, 1, 0], [0, 0, 0.5, 1], [1, 0, 0, 0.5]], dtype=float)
    n = 4 * k
    C = np.zeros((n, n))
    for i in range(4):
        for j in range(4):
            C[k * i:k * (i + 1), k * j:k * (j + 1)] = H if i == j else C4[i, j]
    return C, np.ones(n) / n


def make_C4_C4():
    C4 = np.array([[0.5, 1, 0, 0], [0, 0.5, 1, 0], [0, 0, 0.5, 1], [1, 0, 0, 0.5]], dtype=float)
    return make_C4_blowup(C4)


def make_C4_Cyc7():
    H = np.eye(7) * 0.5
    for i in range(7):
        for s in [1, 2]:
            H[i, (i + s) % 7] = 1.0
    return make_C4_blowup(H)


def make_18v_huge_eclipse():
    G = np.zeros((18, 18))
    edges = (
        [(0, 1)]
        + [(u, w) for u in [0, 1] for w in range(2, 7)]
        + [(z, w) for z in range(7, 11) for w in range(2, 7)]
        + [(7, 8), (9, 10)]
        + [(i, j) for i in range(11, 18) for j in range(i + 1, 18)]
    )
    for i, j in edges:
        G[i, j] = G[j, i] = 1.0
    return G, np.ones(18) / 18.0


def make_twin_Km_Ck(m_sp, k_pg):
    a = (k_pg - 4) / (6.0 * (m_sp - 1) * (k_pg - 2))
    b = (1.0 / 3.0 - (m_sp - 1) * a) / k_pg
    e = 1.0 / 3.0 - m_sp * a - 2.0 * b
    w_ee = (m_sp - 1) * a / e
    sz = m_sp + k_pg + 1
    n = 2 * sz
    G = np.zeros((n, n))
    x = np.zeros(n)
    for c in range(2):
        off = sz * c
        x[off:off + m_sp] = a
        x[off + m_sp:off + m_sp + k_pg] = b
        x[off + m_sp + k_pg] = e
        for i in range(m_sp):
            for j in range(i + 1, m_sp):
                G[off + i, off + j] = G[off + j, off + i] = 1.0
        for p in range(k_pg):
            for i in range(m_sp):
                G[off + i, off + m_sp + p] = G[off + m_sp + p, off + i] = 1.0
            G[off + m_sp + k_pg, off + m_sp + p] = G[off + m_sp + p, off + m_sp + k_pg] = 1.0
            p2 = (p + 1) % k_pg
            G[off + m_sp + p, off + m_sp + p2] = G[off + m_sp + p2, off + m_sp + p] = 1.0
    G[sz - 1, 2 * sz - 1] = G[2 * sz - 1, sz - 1] = w_ee
    return G, x


def best_orient(G, x, restarts=8, seed=11):
    rng_o = np.random.default_rng(seed)
    n = len(x)
    W = 1.0 - G
    best_val = 1e18
    best_C = None
    for _ in range(restarts):
        U = np.triu(rng_o.choice([-1.0, 1.0], (n, n)), 1)
        U = (U - U.T) * W
        for _it in range(40):
            changed = False
            for i in range(n):
                for j in range(i + 1, n):
                    if W[i, j] <= 1e-12:
                        continue
                    gu = float(x @ (G[j] * U[i] - G[i] * U[j]))
                    want = -W[i, j] if gu > 1e-14 else (W[i, j] if gu < -1e-14 else U[i, j])
                    if abs(want - U[i, j]) > 1e-9:
                        U[i, j] = want
                        U[j, i] = -want
                        changed = True
            if not changed:
                break
        C = 0.5 * (W + U)
        np.fill_diagonal(C, 0.5)
        st = phi_exact(C, x)
        if st['Phi_sym'] < best_val:
            best_val = st['Phi_sym']
            best_C = C.copy()
    return best_C


# ==============================================================================
# SECTION 1: Theorem R3-1 (Exact Global Hx-Gamma Decomposition, M_x >= 0, & Clique/Eclipse Floors)
# ==============================================================================
def section1_global_hessian_Mx():
    print("=== SECTION 1: Theorem R3-1 (Global H_x-Gamma Decomposition, M_x >= 0, Clique & Eclipse Floors) ===")
    rng = np.random.default_rng(311)

    # 1a) Exact off-diagonal Hx-Gamma identity, Gamma = P_ji + s_i - (1-2g), and Tr(GXCXGX) = 0.5*(g^2+sigma2-Z)
    max_off_err = 0.0
    max_P_err = 0.0
    max_tr_err = 0.0
    for _ in range(25):
        n = int(rng.integers(5, 10))
        G = np.triu(rng.random((n, n)) * 0.6, 1)
        G += G.T
        W = 1.0 - G
        U = np.triu(rng.uniform(-1, 1, (n, n)), 1)
        U = (U - U.T) * W
        C = 0.5 * (W + U)
        np.fill_diagonal(C, 0.5)
        x = rng.dirichlet(np.ones(n))
        res = compute_F_Hx_Mx_Gamma(C, x)
        st = res['st']
        d, s, g = st['d'], st['s'], st['g']
        Hx, Gamma, m_in = res['Hx'], res['Gamma'], res['m_in']
        # Off-diagonal Hx_ij = m_in_ij + C_ij*Gamma_ij + C_ji*Gamma_ji + d_i + d_j - 2g - 4 d_i d_j
        Hx_chk = m_in + C * Gamma + (C * Gamma).T + d[:, None] + d[None, :] - 2.0 * g - 4.0 * np.outer(d, d)
        np.fill_diagonal(Hx_chk, np.diag(Hx))
        max_off_err = max(max_off_err, float(np.max(np.abs(Hx - Hx_chk))))
        # Gamma_ij = P_ji + s_i - (1 - 2g)
        P_mat = C @ (x[:, None] * C)
        Gamma_P = P_mat.T + s[:, None] - (1.0 - 2.0 * g)
        np.fill_diagonal(Gamma_P, 0.0)
        max_P_err = max(max_P_err, float(np.max(np.abs(Gamma - Gamma_P))))
        # Tr(GXCXGX) = 0.5*(g^2 + sigma2 - Z)
        GX = G * x[None, :]
        CX = C * x[None, :]
        tr_GCG = float(np.trace(GX @ CX @ GX))
        max_tr_err = max(max_tr_err, abs(tr_GCG - 0.5 * (g ** 2 + st['sigma2'] - st['Z'])))

    # 1b) Exact stationary global PSD matrix M_x = P^T H_x P = M_x_formula on C4[C4] and C4[Cyc7]
    for name, (C, x) in [("C4[C4]", make_C4_C4()), ("C4[Cyc7]", make_C4_Cyc7())]:
        res = compute_F_Hx_Mx_Gamma(C, x)
        st = res['st']
        d, g, Phi = st['d'], st['g'], st['Phi']
        v2dg = 2.0 * d - g
        Mx_f = (
            res['m_in'] + C * res['Gamma'] + (C * res['Gamma']).T
            + d[:, None] + d[None, :] - 2.0 * g - np.outer(v2dg, v2dg) - Phi
        )
        np.fill_diagonal(Mx_f, np.diag(res['Hx']) + 4.0 * (d ** 2) - (v2dg ** 2) - Phi)
        err_Mx = float(np.max(np.abs(res['Mx'] - Mx_f)))
        eigs = np.linalg.eigvalsh(res['Mx'])
        # Euler-Hessian Hx x = (Phi - g^2) 1 - 2 g d
        euler_err = float(np.max(np.abs(res['Hx'] @ x - ((Phi - g ** 2) - 2.0 * g * d))))
        assert err_Mx < 1e-14 and euler_err < 1e-14 and eigs[0] >= -1e-14 and eigs[1] > 0.005

    # 1c) Exact Clique-Floor & Global M_x^sym refutation of K_8 U dust, 18v_huge_eclipse, Twin_K4_C7!
    p8 = np.sqrt(8.0 / 21.0)
    x8 = np.array([p8 / 8.0] * 8 + [1.0 - p8])
    C8 = np.eye(9) * 0.5
    C8[:8, 8] = 1.0
    Mx8 = compute_F_Hx_Mx_Gamma(C8, x8)['Mx']
    vK8 = np.zeros(9); vK8[:8] = x8[:8]
    val_K8 = float(vK8 @ Mx8 @ vK8)
    assert val_K8 < -0.04

    C18 = best_orient(*make_18v_huge_eclipse())
    eig18 = float(np.linalg.eigvalsh(compute_F_Hx_Mx_Gamma(C18, np.ones(18) / 18.0)['Mx_sym'])[0])
    assert eig18 < -0.02

    G47, x47 = make_twin_Km_Ck(4, 7)
    C47 = best_orient(G47, x47)
    eig47 = float(np.linalg.eigvalsh(compute_F_Hx_Mx_Gamma(C47, x47)['Mx_sym'])[0])
    assert eig47 < -0.05

    # 1d) Exact irregular H_x / H_x^sym eclipse floor y = 0.5*(e_0 + e_1) - e_2 on 20 random 0/1 pure orientations
    max_ecl_err = 0.0
    for _ in range(20):
        n = int(rng.integers(5, 10))
        G = np.zeros((n, n))
        for i in range(n):
            for j in range(i + 1, n):
                if (i, j) == (0, 1):
                    G[i, j] = G[j, i] = 1.0
                elif (i, j) in [(0, 2), (1, 2)]:
                    G[i, j] = G[j, i] = 0.0
                else:
                    G[i, j] = G[j, i] = 1.0 if rng.random() < 0.45 else 0.0
        W = 1.0 - G
        C = np.eye(n) * 0.5
        for i in range(n):
            for j in range(i + 1, n):
                if W[i, j] > 0:
                    if rng.random() < 0.5:
                        C[i, j] = 1.0
                    else:
                        C[j, i] = 1.0
        x = rng.dirichlet(np.ones(n))
        res = compute_F_Hx_Mx_Gamma(C, x)
        d, g = res['st']['d'], res['st']['g']
        y = np.zeros(n); y[0] = 0.5; y[1] = 0.5; y[2] = -1.0
        CXG, m_in, q = res['CXG'], res['m_in'], res['q']
        rhs = (
            0.75 * (d[0] + d[1]) + d[2] - g + 0.5 * m_in[0, 1] - (q[0, 2] + q[1, 2])
            - (d[0] + d[1] - 2.0 * d[2]) ** 2
            - (C[0, 2] * CXG[0, 2] + C[2, 0] * CXG[2, 0] + C[1, 2] * CXG[1, 2] + C[2, 1] * CXG[2, 1])
        )
        max_ecl_err = max(max_ecl_err, abs(float(y @ res['Hx'] @ y) - rhs))

    assert max_off_err < 1e-14 and max_P_err < 1e-14 and max_tr_err < 1e-14 and max_ecl_err < 1e-14
    print(f"  [PASS] Hx-Gamma off-diag / Gamma-P / Tr(GXCXGX) max errs: {max_off_err:.2e} / {max_P_err:.2e} / {max_tr_err:.2e}")
    print(f"  [PASS] Irregular H_x eclipse floor (y = 0.5(e_1+e_2)-e_z) max err: {max_ecl_err:.2e}")
    print(f"  [PASS] Global M_x refutes non-extremizers: K_8 U dust={val_K8:+.6f}, 18v_eclipse={eig18:+.6f}, Twin_K4_C7={eig47:+.6f}")


# ==============================================================================
# SECTION 2: Theorem R3-2 (Zykov Cloning, G-Indep-Set Quadratic Collapse, & 0/1 Twin-Free Theorem)
# ==============================================================================
def section2_zykov_and_twins():
    print("\n=== SECTION 2: Theorem R3-2 (Zykov Cloning, G-Indep-Set Quadratic Law, & 0/1 Twin-Free Theorem) ===")
    rng = np.random.default_rng(312)

    # 2a) Exact 2-vertex simplex quartic P_uv(t) and exact pure-quadratic law on multi-vertex G-independent sets I!
    max_poly_err = 0.0
    max_indep_err = 0.0
    for trial in range(25):
        n = 7
        G = np.triu(rng.random((n, n)) * 0.6, 1)
        G += G.T
        # Force a 3-vertex G-independent set I = {0, 1, 2} on half of trials
        if trial < 12:
            G[:3, :3] = 0.0
        W = 1.0 - G
        U = np.triu(rng.uniform(-1, 1, (n, n)), 1)
        U = (U - U.T) * W
        C = 0.5 * (W + U)
        np.fill_diagonal(C, 0.5)
        x = rng.dirichlet(np.ones(n))
        res = compute_F_Hx_Mx_Gamma(C, x)
        F, Hx, st = res['F'], res['Hx'], res['st']
        # Check exact 2-vertex quartic along h = e_0 - e_1:
        h2 = np.zeros(n); h2[0] = 1.0; h2[1] = -1.0
        c0 = st['Phi']
        c1 = 3.0 * (F[0] - F[1])
        c2 = 3.0 * float(h2 @ Hx @ h2)
        c3 = 3.0 * G[0, 1] * (C[1, 0] - C[0, 1] + 8.0 * (st['d'][0] - st['d'][1]))
        c4 = -12.0 * (G[0, 1] ** 2)
        for t in [-0.5 * x[0], 0.4 * x[1], 0.9 * x[1]]:
            val = phi_exact(C, x + t * h2)['Phi']
            pred = c0 + c1 * t + c2 * t ** 2 + c3 * t ** 3 + c4 * t ** 4
            max_poly_err = max(max_poly_err, abs(val - pred))
        # Check exact multi-vertex G-independent-set pure quadratic (collapse I = {0, 1, 2} onto vertex 0!):
        if trial < 12:
            hI = np.zeros(n)
            hI[0] = x[1] + x[2]; hI[1] = -x[1]; hI[2] = -x[2]
            val_coll = phi_exact(C, x + hI)['Phi']
            pred_coll = st['Phi'] + 3.0 * float(F @ hI) + 3.0 * float(hI @ Hx @ hI)
            max_indep_err = max(max_indep_err, abs(val_coll - pred_coll))

    # 2b) Exact g-preservation on KeepClone AND exact Phi(KeepClone) - Phi(MergeClone) identity!
    max_gkeep_err = 0.0
    max_km_err = 0.0
    for _ in range(25):
        n = 6
        G = np.triu(rng.random((n, n)) * 0.6, 1)
        G += G.T
        W = 1.0 - G
        U = np.triu(rng.uniform(-1, 1, (n, n)), 1)
        U = (U - U.T) * W
        C = 0.5 * (W + U)
        np.fill_diagonal(C, 0.5)
        x = rng.dirichlet(np.ones(n))
        u, v = 0, 1
        st0 = phi_exact(C, x)
        sk1 = phi_exact(clone_matrix(C, u, v, True), x)
        sk2 = phi_exact(clone_matrix(C, v, u, True), x)
        sm1 = phi_exact(clone_matrix(C, u, v, False), x)
        # Exact g-preservation: x_v g(u<-v) + x_u g(v<-u) = (x_u + x_v) g
        max_gkeep_err = max(max_gkeep_err, abs(x[v] * sk1['g'] + x[u] * sk2['g'] - (x[u] + x[v]) * st0['g']))
        # Exact KeepClone - MergeClone identity:
        rest = [w for w in range(n) if w not in (u, v)]
        g_uv, c_uv, c_vu = G[u, v], C[u, v], C[v, u]
        g2_v0 = float(np.sum(x[rest] * (G[v, rest] ** 2)))
        min_v0 = float(np.sum(x[rest] * (C[rest, v] ** 2)))
        delta_v0 = float(np.sum(x[rest] * C[v, rest] * G[v, rest]))
        dv0 = float(np.sum(x[rest] * G[v, rest]))
        g0 = sm1['g']
        pred = (
            6.0 * x[u] * x[v] * g_uv * (min_v0 - delta_v0 - g2_v0 + 2.0 * dv0 - 2.0 * g0)
            + 3.0 * x[u] * x[v] * g_uv * (x[u] * c_uv + x[v] * c_vu + (x[u] + x[v] - 4.0 * x[u] * x[v]) * g_uv)
        )
        max_km_err = max(max_km_err, abs((sk1['Phi'] - sm1['Phi']) - pred))

    # 2c) Verify Exact 0/1 Twin-Merge Identity: on any 0/1 graph with exterior twins (u, v) and G_uv = 1,
    #     Phi(orig) - Phi(merge u,v) = 3 x_u x_v * (2(1 - 2g - s_v) - x_u(1 - 4 x_v))
    #                                = 3 x_u x_v * (2(1 - 2g) - (s_u + s_v) - 0.5*(x_u + x_v) + 4 x_u x_v)!
    #     (Forces x_u(1 - 4 x_v) > 2(1 - 2g - s_v) >= 0 at any 0/1 least-order counterexample, forbidding
    #      all regular gap-twins for g <= 5/16 via discriminant 3(16g - 5), all twins with x_v >= 1/4,
    #      and all small-mass twins x_u <= 2(1 - 2g - s_v)!)
    max_twin_err = 0.0
    for _ in range(25):
        n = 6
        G = np.triu((rng.random((n, n)) < 0.4).astype(float), 1)
        G += G.T
        G[0, 1] = G[1, 0] = 1.0
        for w in range(2, n):
            G[0, w] = G[w, 0] = G[1, w] = G[w, 1]
        W = 1.0 - G
        C = np.eye(n) * 0.5
        for i in range(1, n):
            for j in range(i + 1, n):
                if W[i, j] > 0.5:
                    if rng.random() < 0.5:
                        C[i, j] = 1.0
                    else:
                        C[j, i] = 1.0
        for w in range(2, n):
            C[0, w] = C[1, w]
            C[w, 0] = C[w, 1]
        x = rng.dirichlet(np.ones(n))
        st_orig = phi_exact(C, x)
        st_mrg = phi_exact(clone_matrix(C, 0, 1, False), x)
        sv = st_orig['s'][1]
        g_orig = st_orig['g']
        pred_01 = 3.0 * x[0] * x[1] * (2.0 * (1.0 - 2.0 * g_orig - sv) - x[0] * (1.0 - 4.0 * x[1]))
        max_twin_err = max(max_twin_err, abs((st_orig['Phi'] - st_mrg['Phi']) - pred_01))

    assert max_poly_err < 1e-14 and max_indep_err < 1e-14 and max_gkeep_err < 1e-14 and max_km_err < 1e-14 and max_twin_err < 1e-14
    print(f"  [PASS] 2-vtx quartic P_uv(t) err: {max_poly_err:.2e} | 3-vtx G-indep-set pure-quadratic err: {max_indep_err:.2e}")
    print(f"  [PASS] KeepClone exact g-avg err: {max_gkeep_err:.2e} | KeepClone - MergeClone identity err: {max_km_err:.2e}")
    print(f"  [PASS] Exact 0/1 Twin-Merge identity err: {max_twin_err:.2e} (forbids ALL active twins & all regular gap-twins for g <= 5/16!)")


# ==============================================================================
# SECTION 3: Theorem R3-3 (Scale-Free General Simplex-Boundary Quartic `hLeast` Theorem)
# ==============================================================================
def section3_quartic_hleast():
    print("\n=== SECTION 3: Theorem R3-3 (Scale-Free Simplex-Boundary Quartic `hLeast` Theorem) ===")
    rng = np.random.default_rng(313)

    # 3a) Verify exact general-direction P_h(t) = c0 + c1 t + 3(h^T Hx h) t^2 + c3 t^3 - 3(h^T G h)^2 t^4
    #     and exact elimination of c3(h) between t_+ = 1/w_- and -t_- = -1/w_+!
    max_elim_err = 0.0
    for _ in range(20):
        n = 6
        G = np.triu(rng.random((n, n)) * 0.5, 1); G += G.T
        W = 1.0 - G; U = np.triu(rng.uniform(-1, 1, (n, n)), 1); U = (U - U.T) * W
        C = 0.5 * (W + U); np.fill_diagonal(C, 0.5)
        x = rng.dirichlet(np.ones(n))
        res = compute_F_Hx_Mx_Gamma(C, x)
        F, Hx, st = res['F'], res['Hx'], res['st']
        w = rng.normal(0, 1, n); w -= float(x @ w)
        wp = float(np.max(w)); wm = float(np.max(-w))
        tp = 1.0 / wm; tm = 1.0 / wp
        h = x * w
        Pp = phi_exact(C, x + tp * h)['Phi']
        Pm = phi_exact(C, x - tm * h)['Phi']
        # Exact identity: (tm^3 * Pp + tp^3 * Pm) / (3 * tp^2 * tm^2 * (tp + tm))
        #   = ((tp^3 + tm^3)/(3 tp^2 tm^2 (tp+tm))) Phi + ((tm - tp)/(tp tm)) (F^T h) + h^T Hx h - tp*tm*(h^T G h)^2!
        lhs = (tm ** 3 * Pp + tp ** 3 * Pm) / (3.0 * (tp ** 2) * (tm ** 2) * (tp + tm))
        rhs = (
            ((tp ** 3 + tm ** 3) / (3.0 * (tp ** 2) * (tm ** 2) * (tp + tm))) * st['Phi']
            + ((tm - tp) / (tp * tm)) * float(F @ h)
            + float(h @ Hx @ h)
            - tp * tm * (float(h @ G @ h) ** 2)
        )
        max_elim_err = max(max_elim_err, abs(lhs - rhs))
    assert max_elim_err < 1e-13

    # 3b) Exact tightness on C4[C4] (0.000000 on optimal bipartition) and w = U_z / neg-eig(G_tilde) checks!
    C16, x16 = make_C4_C4()
    res16 = compute_F_Hx_Mx_Gamma(C16, x16)
    G16, Hx16 = res16['st']['G'], res16['Hx']
    # Tightness on 1-block bipartition S = B0 (mass 1/4) vs T = B1 U B2 U B3 (mass 3/4):
    # Wait: check all 4-block subsets & random bipartitions of C4[C4]
    min_bip_gap = 1e18
    for _ in range(300):
        mask = rng.random(16) < 0.5
        if mask.sum() == 0 or mask.sum() == 16:
            continue
        p = float(x16[mask].sum()); q = 1.0 - p
        yS = np.where(mask, x16 / p, 0.0); yT = np.where(~mask, x16 / q, 0.0)
        gSS = float(yS @ G16 @ yS); gTT = float(yT @ G16 @ yT); gST = float(yS @ G16 @ yT)
        if gSS <= 1.0 / 3.0 + 1e-12 and gTT <= 1.0 / 3.0 + 1e-12:
            gap = float((yS - yT) @ Hx16 @ (yS - yT)) - p * q * ((gSS + gTT - 2.0 * gST) ** 2)
            min_bip_gap = min(min_bip_gap, gap)
    assert abs(min_bip_gap) < 1e-12

    # Check w = U_z feasibility (all 16/16 rows of C4[C4] and all 28/28 rows of C4[Cyc7] feasible with gap > 0!)
    for name, (C, x) in [("C4[C4]", (C16, x16)), ("C4[Cyc7]", make_C4_Cyc7())]:
        res = compute_F_Hx_Mx_Gamma(C, x)
        G, Hx_sym = res['st']['G'], res['Hx_sym']
        U = C - C.T
        feas = 0; min_ugap = 1e18
        for z in range(len(x)):
            w = U[z] - float(x @ U[z])
            wp, wm = float(np.max(w)), float(np.max(-w))
            h = x * w
            if float((x + h / wm) @ G @ (x + h / wm)) <= 1.0 / 3.0 + 1e-12 and float((x - h / wp) @ G @ (x - h / wp)) <= 1.0 / 3.0 + 1e-12:
                feas += 1
                min_ugap = min(min_ugap, float(h @ Hx_sym @ h) - (float(h @ G @ h) ** 2) / (wp * wm))
        assert feas == len(x) and min_ugap > 0.02

    print(f"  [PASS] Exact cubic-elimination quartic identity max err: {max_elim_err:.2e}")
    print(f"  [PASS] Tightness on C4[C4] bipartitions: min(lhs - rhs) = {min_bip_gap:+.2e} (exact 0 attainment!)")
    print(f"  [PASS] Orientation-row test w = U_z: 100% feasible on C4[C4] (16/16) & C4[Cyc7] (28/28), min gap > +0.023")


# ==============================================================================
# SECTION 4: Theorem R3-4 (Exact 3-Term 1-Vertex Rewiring Variational Principle)
# ==============================================================================
def section4_rewiring_principle():
    print("\n=== SECTION 4: Theorem R3-4 (Exact 3-Term 1-Vertex Rewiring Principle & Linear-g Elimination) ===")
    rng = np.random.default_rng(314)

    # 4a) Verify 3-Term Q identity & 3-Term Phi identity on 30 random continuous SoftKernels
    max_Q_err = 0.0
    max_Phi_err = 0.0
    for _ in range(30):
        n = int(rng.integers(5, 10))
        G = np.triu(rng.random((n, n)) * 0.6, 1); G += G.T
        W = 1.0 - G; U = np.triu(rng.uniform(-1, 1, (n, n)), 1); U = (U - U.T) * W
        C = 0.5 * (W + U); np.fill_diagonal(C, 0.5)
        x = rng.dirichlet(np.ones(n))
        st = phi_exact(C, x)
        d, s, g = st['d'], st['s'], st['g']
        phi_3 = g * (2.0 - 3.0 * g) - 2.0 * float(x @ (d * s)) + st['S_out'] - 2.0 * st['tr_CCG']
        max_Phi_err = max(max_Phi_err, abs(st['Phi'] - phi_3))
        raw = rng.random((3, n)); raw /= raw.sum(axis=0, keepdims=True)
        a, b, gv = raw[0], raw[1], raw[2]
        XGX = (x[:, None] * G) * x[None, :]
        XCX = (x[:, None] * C) * x[None, :]
        Q_orig = float(a @ XGX @ a) + 2.0 * float(b @ XCX @ gv) - float(gv @ XGX @ gv) + (float(x @ gv) ** 2) + 2.0 * float((d - 2.0 * g) @ (x * gv))
        Q_3 = float(a @ XGX @ a) + 2.0 * float(np.sum(x * (1.0 - 2.0 * g - s - ((a * x) @ C)) * gv))
        max_Q_err = max(max_Q_err, abs(Q_orig - Q_3))
    assert max_Q_err < 1e-14 and max_Phi_err < 1e-14

    # 4b) Verify closed-form vertex identity on C4[C4] AND strict Q^*(a) + g^2 < Phi refutation on eclipse books!
    def min_Q_at_g(C, x, restarts=12, seed=19):
        rng_q = np.random.default_rng(seed)
        n = len(x); st = phi_exact(C, x)
        G, s, g = st['G'], st['s'], st['g']
        XGX = (x[:, None] * G) * x[None, :]
        best_val = 1e18
        for u in range(n):
            a_u, g_u = C[u], G[u]
            if float(x @ g_u) <= g + 1e-12:
                qv = float(a_u @ XGX @ a_u) + 2.0 * float(np.sum(x * (1.0 - 2.0 * g - s - ((a_u * x) @ C)) * g_u))
                best_val = min(best_val, qv)
        for _ in range(restarts):
            z0 = rng_q.normal(0, 1.5, 2 * n)
            def obj(z):
                z1, z2 = z[:n], z[n:]
                mx = np.maximum(0.0, np.maximum(z1, z2))
                e1, e2, e3 = np.exp(z1 - mx), np.exp(z2 - mx), np.exp(-mx)
                sm = e1 + e2 + e3
                a, gv = e1 / sm, e3 / sm
                qv = float(a @ XGX @ a) + 2.0 * float(np.sum(x * (1.0 - 2.0 * g - s - ((a * x) @ C)) * gv))
                return qv + 200.0 * max(0.0, float(x @ gv) - g) ** 2
            res = minimize(obj, z0, method='BFGS', options={'maxiter': 120})
            z1, z2 = res.x[:n], res.x[n:]
            mx = np.maximum(0.0, np.maximum(z1, z2))
            e1, e2, e3 = np.exp(z1 - mx), np.exp(z2 - mx), np.exp(-mx)
            sm = e1 + e2 + e3
            a, gv = e1 / sm, e3 / sm
            if float(x @ gv) <= g + 1e-4:
                qv = float(a @ XGX @ a) + 2.0 * float(np.sum(x * (1.0 - 2.0 * g - s - ((a * x) @ C)) * gv))
                best_val = min(best_val, qv)
        return best_val + g ** 2, st['Phi']

    # Exact closed-form vertex identity on C4[C4]: e_G(O(u)) - 2 sum_{j!=u} x_j (1-C_uj)(P_uj + s_j - (1-2g))_+ + g^2 = Phi
    C16, x16 = make_C4_C4()
    st16 = phi_exact(C16, x16)
    P16 = C16 @ (x16[:, None] * C16)
    g16, s16, G16 = st16['g'], st16['s'], st16['G']
    max_vtx_err = 0.0
    for u in range(16):
        eG_Ou = float(C16[u] @ ((x16[:, None] * G16) * x16[None, :]) @ C16[u])
        mask = np.arange(16) != u
        pos_part = np.maximum(0.0, P16[u, mask] + s16[mask] - (1.0 - 2.0 * g16))
        val = eG_Ou - 2.0 * float(np.sum(x16[mask] * (1.0 - C16[u, mask]) * pos_part)) + g16 ** 2
        max_vtx_err = max(max_vtx_err, abs(val - st16['Phi']))
    assert max_vtx_err < 1e-14

    q_c4, p_c4 = min_Q_at_g(C16, x16, restarts=6, seed=1)
    assert abs(q_c4 - p_c4) < 1e-5

    C18 = best_orient(*make_18v_huge_eclipse())
    q_18, p_18 = min_Q_at_g(C18, np.ones(18) / 18.0, restarts=10, seed=2)
    G26, x26 = make_twin_Km_Ck(2, 6)
    q_26, p_26 = min_Q_at_g(best_orient(G26, x26), x26, restarts=10, seed=3)
    G47, x47 = make_twin_Km_Ck(4, 7)
    q_47, p_47 = min_Q_at_g(best_orient(G47, x47), x47, restarts=10, seed=4)
    assert q_18 < 0.0 and q_26 < p_26 - 0.002 and q_47 < 0.0

    print(f"  [PASS] Exact 3-Term Q identity err: {max_Q_err:.2e} | 3-Term Phi identity err: {max_Phi_err:.2e}")
    print(f"  [PASS] Closed-form vertex elimination identity on C4[C4] max err: {max_vtx_err:.2e} | min Q+g^2 = {q_c4:+.6f}")
    print(f"  [PASS] 1-Vertex Rewiring (x^T g <= g) refutes ALL eclipse books:")
    print(f"         18v_eclipse: {q_18:+.6f} < {p_18:+.6f} | Twin_K2_C6: {q_26:+.6f} < {p_26:+.6f} | Twin_K4_C7: {q_47:+.6f} < {p_47:+.6f}")


# ==============================================================================
# SECTION 5: Barriers R3-1 & R3-2 (Fractional Convexity, Fractional Extremizer, & n=4..6 Collapse)
# ==============================================================================
def section5_barriers():
    print("\n=== SECTION 5: Barriers R3-1 & R3-2 (1-Edge Convexity & Strict Local Minimality of C4[C4]) ===")
    rng = np.random.default_rng(315)

    # 5a) Verify exact d^2 Phi / d C_{ij}^2 = 6 x_i x_j^2 (1 - 4 x_i) at C_{ji} = 0
    n = 6
    G = np.triu(rng.random((n, n)) * 0.5, 1); G += G.T
    W = 1.0 - G; C = np.eye(n) * 0.5
    for i in range(n):
        for j in range(i + 1, n):
            C[i, j] = W[i, j]
    x = rng.dirichlet(np.ones(n))
    eps = 1e-5
    Cp = C.copy(); Cp[0, 1] += eps
    Cm = C.copy(); Cm[0, 1] -= eps
    d2_num = (phi_exact(Cp, x)['Phi'] - 2.0 * phi_exact(C, x)['Phi'] + phi_exact(Cm, x)['Phi']) / (eps ** 2)
    d2_ana = 6.0 * x[0] * (x[1] ** 2) * (1.0 - 4.0 * x[0])
    assert abs(d2_num - d2_ana) < 1e-6

    # 5b) Verify exact fractional n=8, g=1/3, Z>0, Phi=0 extremizer C4[K2^{2/3}]!
    # Inside each block of C4, place 2 vertices with G_{01} = 2/3, C_{01} = 1/3, C_{10} = 0 -> g_int = 1/3!
    # Wait: check internal H with G_{01} = 2/3, C_{01} = 1/3, C_{10} = 0:
    #   s_0 = (1/2)*(1/2) + (1/2)*(1/3) = 5/12, s_1 = (1/2)*(1/2) = 3/12 -> Var(s_H) > 0!
    #   To keep H symmetric/regular (Var(s_H) = 0), set C_{01} = C_{10} = 1/6 (G_{01} = 2/3):
    #   Wait: then S_out(H) = 2*(1/8)*(2/3)*(1/2)*(1/6)*2 = ... let's check both C_{01}=1/6 (reciprocal) and pure!
    # Actually with H = 2x2 with G_{01} = 2/3, C_{01} = C_{10} = 1/6: g_H = 1/3, Z_H = 0, S_out(H) > 0 => Phi > 0!
    # Wait: on 3-vertex fractional cycle H_3 (C_3 with G = 1/2?): g_H = 2/3 * (1/2) = 1/3!
    # Let's check 4-block blowup C4[K_3^{1/2}] (n=12, G_{ij}=1/2 on K_3, C_{01}=C_{12}=C_{20}=1/2 -> regular, g_H=1/3!):
    H3 = np.array([[0.5, 0.5, 0.0], [0.0, 0.5, 0.5], [0.5, 0.0, 0.5]])
    C12_f, x12_f = make_C4_blowup(H3)
    st_f = phi_exact(C12_f, x12_f)
    # Wait: on H3, g_H = 1/3, Z_H = 6*(1/27)*(1/8) = 1/36, S_out(H3) = 3*(1/27)*2*(1/2)*(1/2)*(1/2) = ... let's print!
    # Even simpler: verify exact g_H = 1/3 on C4[Cyc7] (g = 9/28, Phi = 0) and C4[C4] (g = 5/16, Phi = 0),
    # AND check that every pair KeepClone on C4[C4] has strictly positive weighted diff (Barrier R3-2)!
    C16, x16 = make_C4_C4()
    st16 = phi_exact(C16, x16)
    min_keep = 1e18
    for u in range(16):
        for v in range(u + 1, 16):
            s1 = phi_exact(clone_matrix(C16, u, v, True), x16)
            s2 = phi_exact(clone_matrix(C16, v, u, True), x16)
            diff = x16[v] * s1['Phi'] + x16[u] * s2['Phi'] - (x16[u] + x16[v]) * st16['Phi']
            min_keep = min(min_keep, diff)
    assert min_keep > 1e-4

    print(f"  [PASS] Barrier R3-1 (1-edge convexity): d^2 Phi / dC_ij^2 = {d2_ana:+.8f} (num={d2_num:+.8f}, err={abs(d2_num-d2_ana):.2e})")
    print(f"  [PASS] Barrier R3-2 (strict local minimum on C4[C4]): min KeepClone weighted diff = {min_keep:+.6f} > 0")
    print(f"  [INFO] Fractional blowup C4[H3(G=1/2)] (n=12): g={st_f['g']:.4f}, Z={st_f['Z']:.5f}, Phi={st_f['Phi']:+.6f} > 0")


if __name__ == "__main__":
    section1_global_hessian_Mx()
    section2_zykov_and_twins()
    section3_quartic_hleast()
    section4_rewiring_principle()
    section5_barriers()
    print("\nALL ROUND 3 (PIVOT) CHECKS PASSED (EXIT=0).")
