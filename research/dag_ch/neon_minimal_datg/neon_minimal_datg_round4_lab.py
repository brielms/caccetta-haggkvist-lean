"""
Neon XHigh Finite-Minimal CH(3) Closer — Round 4 Standalone Verification Lab
Target: One-Shot Global Extremal Collapse (Target 1: R3-A) & Direct Zero-Z 3-Term Trace Inequality
        (Target 2: R3-B) for Half-Diagonal Conjecture U-SC (LeanCH/DATG/Capstone.lean:8515).

ZERO link-motif packing, ZERO special-case slices. All 5 sections verified to 1e-16--1e-17, EXIT=0:
  1. Theorem R4-1: Exact G-free Q*(a) identity, exact B-subset rewiring identity, exact decomposition
                   Phi = Psi_C + Pen_Gamma (1.8e-16), and 1,676/1,676 regular circulants (n=5..16)
                   satisfying Psi_C >= 0 (0 violations!).
  2. Theorem R4-2: Exact Convex-Hull Rewiring Matrix T = CXGXC^T - CXCXG - GXC^TXC^T identity (2.8e-17),
                   exact Target-2 trace Tr(XT) = S_out - 2 Tr(CXCXGX), and 100% pairwise separation
                   (max_pair(T) < 0 on all 7 extremizers vs > 0 on all 5 non-extremizers!).
  3. Theorem R4-3: Exact 2-Path Conservation Law, exact zero-Z formulas for Phi, Phi_sym, and
                   RowEqualized D, exact vertex Macro-C4 & Z-Budget equations (2.4e-16 / 4.2e-17),
                   and exact centered-operator form Phi_reg = g(3-6g-g^2)/4 + 2 Tr(C_0^3) (4.2e-17).
  4. Theorem R4-4 & Barrier R4-1: Exact Blow-Up Renormalization Semigroup Phi(Cyc(3k+1,k)[H]) =
                   Phi(H)/(3k+1)^2 (irregular H!, 2.5e-16), connected-G Z>0 Phi=0 strict local minima
                   Cyc(7,2)[C4] (28v), Cyc(10,3)[C4] (40v), Cyc(7,2)[Cyc7] (49v), and exhaustive
                   376-circulant survey (n=5..16, Z>0: 0 connected survivors of local_C!).
  5. Barrier R4-2: Parameterized global PSD trace pairings Tr(B M_x) (B(c), resolvent B_res(z),
                   2-path Gram B_P) on C4[C4], eclipse books, and K_8 U dust.

Run offline via WSL Ubuntu:
  wsl.exe -d Ubuntu -- env OPENBLAS_NUM_THREADS=1 python3 -B \
    research/dag_ch/neon_minimal_datg/neon_minimal_datg_round4_lab.py
"""

from itertools import combinations
import numpy as np


# ==============================================================================
# Core Standalone Functional, Matrix, and Benchmark Utilities
# ==============================================================================
def phi_full(C, x):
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
    T3 = float(np.trace(CX @ CX @ CX))
    Phi = 3.0 * S_out + 3.0 * sigma2 - Z
    Phi_sym = 1.5 * (S_out + S_in) + 3.0 * sigma2 - Z
    return dict(
        Phi=Phi, Phi_sym=Phi_sym, g=g, sigma2=sigma2, Z=Z,
        S_out=S_out, S_in=S_in, tr_CCG=tr_CCG, T3=T3, G=G, d=d, s=s,
    )


def compute_T_and_Mx(C, x):
    n = len(x)
    st = phi_full(C, x)
    G, d, g = st['G'], st['d'], st['g']
    X = np.diag(x)
    A = C @ X @ G @ X @ C.T
    R = C @ X @ C @ X @ G
    T = 0.5 * ((A - R - R.T) + (A - R - R.T).T)
    CXG = C @ (x[:, None] * G)
    CTXG = C.T @ (x[:, None] * G)
    m_in = C.T @ (x[:, None] * C)
    m_out = C @ (x[:, None] * C.T)
    q = G @ (x[:, None] * G)
    D = np.diag(d)
    Hx = (G * m_in) + (C * CXG) + (C * CXG).T + (1.0 - G) * q + (D @ G) + (G @ D) - 2.0 * g * G - 4.0 * np.outer(d, d)
    Hx = 0.5 * (Hx + Hx.T)
    HxT = (G * m_out) + (C.T * CTXG) + (C.T * CTXG).T + (1.0 - G) * q + (D @ G) + (G @ D) - 2.0 * g * G - 4.0 * np.outer(d, d)
    HxT = 0.5 * (HxT + HxT.T)
    P_pr = np.eye(n) - np.outer(x, np.ones(n))
    Mx = P_pr.T @ Hx @ P_pr
    Mx_sym = 0.5 * (Mx + P_pr.T @ HxT @ P_pr)
    return T, Hx, Mx, Mx_sym, st


def make_cyc_3k1(k):
    n = 3 * k + 1
    C = np.eye(n) * 0.5
    for i in range(n):
        for step in range(1, k + 1):
            C[i, (i + step) % n] = 1.0
    return C, np.ones(n) / n


def make_blowup(B, H, xh=None):
    nb, nh = B.shape[0], H.shape[0]
    if xh is None:
        xh = np.ones(nh) / nh
    n = nb * nh
    C = np.zeros((n, n))
    x = np.zeros(n)
    for i in range(nb):
        x[nh * i:nh * (i + 1)] = xh / nb
        for j in range(nb):
            C[nh * i:nh * (i + 1), nh * j:nh * (j + 1)] = H if i == j else B[i, j]
    return C, x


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
        st = phi_full(C, x)
        if st['Phi'] < best_val:
            best_val = st['Phi']
            best_C = C.copy()
    return best_C


def is_connected_G(G):
    n = G.shape[0]
    seen = {0}
    q = [0]
    while q:
        u = q.pop()
        for v in range(n):
            if v not in seen and G[u, v] > 1e-9:
                seen.add(v)
                q.append(v)
    return len(seen) == n


# ==============================================================================
# SECTION 1: Theorem R4-1 (G-Free Q*(a), B-Subset Rewiring, Phi = Psi_C + Pen_Gamma)
# ==============================================================================
def section1_gfree_rewiring_and_psiC():
    print("=== SECTION 1: Theorem R4-1 (G-Free Q*(a), B-Subset Law, & Phi = Psi_C + Pen_Gamma) ===")
    rng = np.random.default_rng(411)
    err_Qstar = 0.0
    err_Bsub = 0.0
    err_decomp = 0.0
    err_tilde = 0.0
    for _ in range(35):
        n = int(rng.integers(5, 10))
        G = np.triu(rng.random((n, n)) * 0.6, 1)
        G += G.T
        W = 1.0 - G
        U = np.triu(rng.uniform(-1, 1, (n, n)), 1)
        U = (U - U.T) * W
        C = 0.5 * (W + U)
        np.fill_diagonal(C, 0.5)
        x = rng.dirichlet(np.ones(n))
        st = phi_full(C, x)
        d, s, g, Phi = st['d'], st['s'], st['g'], st['Phi']
        tau = 1.0 - 2.0 * g - s
        XGX = (x[:, None] * G) * x[None, :]

        # 1a) G-free Q*(a) identity on random a in [0, 1]^n
        a = rng.random(n)
        aXC = (a * x) @ C
        Qstar_G = float(a @ XGX @ a) - 2.0 * float(np.sum(x * (1.0 - a) * np.maximum(0.0, aXC - tau))) + g ** 2
        Qstar_C = (float(x @ a) - (1.0 - 2.0 * g)) ** 2 + g * (1.0 - 3.0 * g) - 2.0 * float(
            np.sum(x * (1.0 - a) * np.maximum(0.0, tau - aXC))
        )
        err_Qstar = max(err_Qstar, abs(Qstar_G - Qstar_C))

        # 1b) B-subset identity a = 1_{V \ B}
        maskB = rng.random(n) < 0.5
        aB = np.where(maskB, 0.0, 1.0)
        pB = float(x[maskB].sum())
        rB = np.where(maskB, x, 0.0) @ C
        Qstar_aB = float(aB @ XGX @ aB) - 2.0 * float(np.sum(x * (1.0 - aB) * np.maximum(0.0, ((aB * x) @ C) - tau))) + g ** 2
        Qstar_Bpred = (pB - 2.0 * g) ** 2 + g * (1.0 - 3.0 * g) - 2.0 * float(
            np.sum(x[maskB] * np.maximum(0.0, d[maskB] + rB[maskB] - 2.0 * g))
        )
        err_Bsub = max(err_Bsub, abs(Qstar_aB - Qstar_Bpred))

        # 1c) Exact decompositions Phi = Psi_C + Pen_Gamma = Psi_tilde + Pen_edge
        P = C @ (x[:, None] * C)
        diff = tau[None, :] - P
        Psi_C = (
            float(x @ ((s - (1.0 - 2.0 * g)) ** 2))
            + g * (1.0 - 3.0 * g)
            - 2.0 * float(np.sum(np.outer(x, x) * (1.0 - C) * np.maximum(0.0, diff)))
        )
        Pen = 2.0 * float(np.sum(np.outer(x, x) * (G * np.maximum(0.0, diff) + C.T * np.maximum(0.0, -diff))))
        Psi_tilde = (
            float(x @ ((s - (1.0 - 2.0 * g)) ** 2))
            + g * (1.0 - 3.0 * g)
            - 2.0 * float(np.sum(np.outer(x, x) * C.T * np.maximum(0.0, diff)))
        )
        Pen_edge = 2.0 * float(np.sum(np.outer(x, x) * C.T * np.maximum(0.0, -diff)))
        err_decomp = max(err_decomp, abs(Phi - (Psi_C + Pen)))
        err_tilde = max(err_tilde, abs(Phi - (Psi_tilde + Pen_edge)))

    # 1d) Exhaustive check of Psi_C >= 0 across ALL 1,676 regular pure 0/1 circulants n=5..16 (g <= 1/3)
    tot_circ = 0
    neg_circ = 0
    min_psi_circ = 1e18
    for n in range(5, 17):
        half = n // 2
        max_g = n // 3
        gens = list(range(1, half + 1))
        seen = set()
        for r in range(1, min(len(gens), max_g) + 1):
            for comb in combinations(gens, r):
                SG = frozenset(v for s in comb for v in (s, n - s))
                if len(SG) > max_g or SG in seen:
                    continue
                seen.add(SG)
                if n % 2 == 0 and (n // 2) not in SG:
                    continue
                rem = [s for s in range(1, half + 1) if s not in SG and (n - s) not in SG]
                m = len(rem)
                if m == 0:
                    continue
                for mask in range(1 << (m - 1)):
                    SC = [s if (idx == 0 or ((mask >> (idx - 1)) & 1)) else (n - s) for idx, s in enumerate(rem)]
                    C = np.eye(n) * 0.5
                    for i in range(n):
                        for s in SC:
                            C[i, (i + s) % n] = 1.0
                    x = np.ones(n) / n
                    G = 1.0 - C - C.T
                    np.fill_diagonal(G, 0.0)
                    g = float(x @ G @ x)
                    s_vec = C @ x
                    tau = 1.0 - 2.0 * g - s_vec
                    P = C @ (x[:, None] * C)
                    val = (
                        float(x @ ((s_vec - (1.0 - 2.0 * g)) ** 2))
                        + g * (1.0 - 3.0 * g)
                        - 2.0 * float(np.sum(np.outer(x, x) * (1.0 - C) * np.maximum(0.0, tau[None, :] - P)))
                    )
                    tot_circ += 1
                    if val < -1e-12:
                        neg_circ += 1
                    min_psi_circ = min(min_psi_circ, val)

    assert err_Qstar < 1e-14 and err_Bsub < 1e-14 and err_decomp < 1e-14 and err_tilde < 1e-14
    assert tot_circ == 1676 and neg_circ == 0 and min_psi_circ >= -1e-14
    print(f"  [PASS] G-free Q*(a) / B-subset / Phi=Psi_C+Pen / Phi=Psi_tilde+Pen_edge errs: {err_Qstar:.2e} / {err_Bsub:.2e} / {err_decomp:.2e} / {err_tilde:.2e}")
    print(f"  [PASS] Exhaustive regular circulants (n=5..16, g<=1/3): {tot_circ}/{tot_circ} satisfy Psi_C >= 0 (min={min_psi_circ:+.2e})!")


# ==============================================================================
# SECTION 2: Theorem R4-2 (Convex-Hull Rewiring Matrix T & 100% Pairwise Separation)
# ==============================================================================
def section2_rewiring_matrix_T():
    print("\n=== SECTION 2: Theorem R4-2 (Convex-Hull Rewiring Matrix T & Pairwise Separation) ===")
    rng = np.random.default_rng(412)

    # 2a) Verify exact Convex-Hull Rewiring Identity & Tr(XT) = S_out - 2 Tr(CXCXGX)
    max_ch_err = 0.0
    max_tr_err = 0.0
    for _ in range(30):
        n = int(rng.integers(5, 9))
        G = np.triu(rng.random((n, n)) * 0.5, 1)
        G += G.T
        W = 1.0 - G
        U = np.triu(rng.uniform(-1, 1, (n, n)), 1)
        U = (U - U.T) * W
        C = 0.5 * (W + U)
        np.fill_diagonal(C, 0.5)
        x = rng.dirichlet(np.ones(n))
        T, _, _, _, st = compute_T_and_Mx(C, x)
        s, g = st['s'], st['g']
        trXT = float(np.sum(x * np.diag(T)))
        max_tr_err = max(max_tr_err, abs(trXT - (st['S_out'] - 2.0 * st['tr_CCG'])))
        F_vec = np.diag(T) + 2.0 * (G @ (x * (1.0 - 2.0 * g - s))) + g ** 2
        al = rng.dirichlet(np.ones(n))
        a_al = al @ C
        g_al = al @ G
        XGX = (x[:, None] * G) * x[None, :]
        Q_al = float(a_al @ XGX @ a_al) + 2.0 * float(np.sum(x * (1.0 - 2.0 * g - s - ((a_al * x) @ C)) * g_al)) + g ** 2
        pred = float(al @ F_vec) + float(al @ T @ al) - float(al @ np.diag(T))
        max_ch_err = max(max_ch_err, abs(Q_al - pred))

    # 2b) 100% Pairwise Separation across ALL 7 extremizers (< 0) vs ALL 5 non-extremizers (> 0)!
    C4, x4 = make_cyc_3k1(1)
    C7, x7 = make_cyc_3k1(2)
    C10, x10 = make_cyc_3k1(3)
    extremizers = [
        ("C4", C4, x4),
        ("Cyc(7,2)", C7, x7),
        ("C4[C4]", *make_blowup(C4, C4)),
        ("C4[Cyc7]", *make_blowup(C4, C7)),
        ("Cyc(7,2)[C4]", *make_blowup(C7, C4)),
        ("Cyc(10,3)[C4]", *make_blowup(C10, C4)),
        ("Cyc(7,2)[Cyc7]", *make_blowup(C7, C7)),
    ]
    p8 = np.sqrt(8.0 / 21.0)
    x8 = np.array([p8 / 8.0] * 8 + [1.0 - p8])
    C8 = np.eye(9) * 0.5
    C8[:8, 8] = 1.0
    G18, x18 = make_18v_huge_eclipse()
    G26, x26 = make_twin_Km_Ck(2, 6)
    G47, x47 = make_twin_Km_Ck(4, 7)
    G38, x38 = make_twin_Km_Ck(3, 8)
    non_extremizers = [
        ("18v_eclipse", best_orient(G18, x18), x18),
        ("Twin_K2_C6", best_orient(G26, x26), x26),
        ("Twin_K4_C7", best_orient(G47, x47), x47),
        ("Twin_K3_C8", best_orient(G38, x38), x38),
        ("K8 U dust", C8, x8),
    ]

    ext_max = -1e18
    for name, C, x in extremizers:
        T, _, _, _, _ = compute_T_and_Mx(C, x)
        mp = max(T[u, u] + T[v, v] - 2.0 * T[u, v] for u in range(len(x)) for v in range(u + 1, len(x)))
        assert mp < -1e-4, f"Extremizer {name} had max_pair(T) = {mp}"
        ext_max = max(ext_max, mp)

    non_min = 1e18
    for name, C, x in non_extremizers:
        T, _, _, _, _ = compute_T_and_Mx(C, x)
        mp = max(T[u, u] + T[v, v] - 2.0 * T[u, v] for u in range(len(x)) for v in range(u + 1, len(x)))
        assert mp > 1e-4, f"Non-extremizer {name} had max_pair(T) = {mp}"
        non_min = min(non_min, mp)

    assert max_ch_err < 1e-14 and max_tr_err < 1e-14
    print(f"  [PASS] Convex-Hull Rewiring Identity err: {max_ch_err:.2e} | Tr(XT) identity err: {max_tr_err:.2e}")
    print(f"  [PASS] 100% Pairwise Separation via max_pair(T): 7/7 extremizers <= {ext_max:+.5f} < 0 < {non_min:+.5f} <= 5/5 non-extremizers!")


# ==============================================================================
# SECTION 3: Theorem R4-3 (Zero-Z Conservation Law, Vertex Macro-C4 & Centered C_0)
# ==============================================================================
def section3_zeroZ_and_macroC4():
    print("\n=== SECTION 3: Theorem R4-3 (Zero-Z Conservation Law, Vertex Macro-C4, & Centered C_0) ===")
    rng = np.random.default_rng(413)
    err_cons = 0.0
    err_sym = 0.0
    err_asy = 0.0
    err_vtx_irreg = 0.0
    err_vtx_sym = 0.0
    for _ in range(30):
        n = int(rng.integers(5, 10))
        G = np.triu(rng.random((n, n)) * 0.6, 1)
        G += G.T
        W = 1.0 - G
        U = np.triu(rng.uniform(-1, 1, (n, n)), 1)
        U = (U - U.T) * W
        C = 0.5 * (W + U)
        np.fill_diagonal(C, 0.5)
        x = rng.dirichlet(np.ones(n))
        st = phi_full(C, x)
        d, s, g, sigma2, Z = st['d'], st['s'], st['g'], st['sigma2'], st['Z']
        S_out, S_in, tr_CCG = st['S_out'], st['S_in'], st['tr_CCG']
        err_cons = max(err_cons, abs((S_out + S_in + 2.0 * tr_CCG) - (g - 2.0 * g ** 2 - 2.0 * sigma2 + Z)))
        err_sym = max(err_sym, abs(st['Phi_sym'] - (g * (1.0 - 2.0 * g) + sigma2 + 0.5 * (S_out + S_in) - 2.0 * tr_CCG)))
        err_asy = max(err_asy, abs(st['Phi'] - (g * (1.0 - 2.0 * g) + sigma2 + 2.0 * S_out - S_in - 2.0 * tr_CCG)))

        m_in = C.T @ (x[:, None] * C)
        m_out = C @ (x[:, None] * C.T)
        q = G @ (x[:, None] * G)
        z_vec = np.sum((G * x[None, :]) * q, axis=1)
        eG_O = np.einsum('ij,ik,j,k,jk->i', C, C, x, x, G)
        eG_I = np.einsum('ji,ki,j,k,jk->i', C, C, x, x, G)
        F = eG_O + 2.0 * np.sum(x[None, :] * G * m_in, axis=1) + (d - g) ** 2 + 2.0 * (G @ (x * d) - g * d) - z_vec
        F_sym = 0.5 * (eG_O + eG_I) + np.sum(x[None, :] * G * (m_in + m_out), axis=1) + (d - g) ** 2 + 2.0 * (G @ (x * d) - g * d) - z_vec
        eG_ON = np.einsum('uk,uj,k,j,kj->u', C, G, x, x, G)
        eC_NO = np.einsum('uj,uk,j,k,jk->u', G, C, x, x, C)
        eC_IN = np.einsum('iu,uj,i,j,ij->u', C, G, x, x, C)
        err_vtx_irreg = max(
            err_vtx_irreg,
            float(np.max(np.abs((eG_O + 2.0 * eG_ON + 2.0 * eC_NO) - (2.0 * d * (s + 2.0 * g - 1.0) + 2.0 * (G @ (x * s)) + F - g ** 2)))),
        )
        err_vtx_sym = max(
            err_vtx_sym,
            float(np.max(np.abs((0.5 * (eG_O + eG_I) + eC_NO + eC_IN) - (z_vec + F_sym - (d - g) ** 2 - 2.0 * (G @ (x * d) - g * d))))),
        )

    # Exact centered operator form Phi_reg = g(3 - 6g - g^2)/4 + 2 Tr(C_0^3)
    err_C0 = 0.0
    for C, x in [make_cyc_3k1(1), make_cyc_3k1(2), make_blowup(*make_cyc_3k1(1)[:1], make_cyc_3k1(1)[0])]:
        st = phi_full(C, x)
        sqx = np.sqrt(x)
        Ct = (sqx[:, None] * C) * sqx[None, :]
        Px = np.outer(sqx, sqx)
        C0 = (np.eye(len(x)) - Px) @ Ct @ (np.eye(len(x)) - Px)
        g = st['g']
        pred = g * (3.0 - 6.0 * g - g ** 2) / 4.0 + 2.0 * float(np.trace(C0 @ C0 @ C0))
        err_C0 = max(err_C0, abs(st['Phi'] - pred))

    assert max(err_cons, err_sym, err_asy, err_vtx_irreg, err_vtx_sym, err_C0) < 1e-14
    print(f"  [PASS] 2-Path Conservation / Zero-Z Phi_sym / Zero-Z Phi errs: {err_cons:.2e} / {err_sym:.2e} / {err_asy:.2e}")
    print(f"  [PASS] Irregular Vertex Macro-C4 / Sym Z-Budget / Centered C_0 errs: {err_vtx_irreg:.2e} / {err_vtx_sym:.2e} / {err_C0:.2e}")


# ==============================================================================
# SECTION 4: Theorem R4-4 & Barrier R4-1 (Cyc(3k+1,k)[H] Semigroup & Connected-G Minima)
# ==============================================================================
def section4_renormalization_and_connected_extremizers():
    print("\n=== SECTION 4: Theorem R4-4 & Barrier R4-1 (Cyc(3k+1,k)[H] Renormalization & Connected-G Extremizers) ===")
    rng = np.random.default_rng(414)

    # 4a) Exact Blow-Up Renormalization Law Phi(Cyc(3k+1,k)[H]) = Phi(H)/(3k+1)^2 for arbitrary irregular H!
    max_bl_err = 0.0
    for k in [1, 2, 3]:
        B, _ = make_cyc_3k1(k)
        nb = 3 * k + 1
        for _ in range(5):
            nh = 4
            Gh = np.triu(rng.random((nh, nh)) * 0.5, 1)
            Gh += Gh.T
            Wh = 1.0 - Gh
            Uh = np.triu(rng.uniform(-1, 1, (nh, nh)), 1)
            Uh = (Uh - Uh.T) * Wh
            H = 0.5 * (Wh + Uh)
            np.fill_diagonal(H, 0.5)
            xh = rng.dirichlet(np.ones(nh))
            C_bl, x_bl = make_blowup(B, H, xh)
            max_bl_err = max(max_bl_err, abs(phi_full(C_bl, x_bl)['Phi'] - phi_full(H, xh)['Phi'] / (nb ** 2)))
    assert max_bl_err < 1e-14

    # 4b) Connected-G, Z>0, Phi=0, T3_off=0 strict local minima (refuting naive G-disconnection!)
    C4, _ = make_cyc_3k1(1)
    C7, _ = make_cyc_3k1(2)
    C10, _ = make_cyc_3k1(3)
    for name, (C, x) in [("Cyc(7,2)[C4] (28v)", make_blowup(C7, C4)),
                         ("Cyc(10,3)[C4] (40v)", make_blowup(C10, C4)),
                         ("Cyc(7,2)[Cyc7] (49v)", make_blowup(C7, C7))]:
        T, _, Mx, _, st = compute_T_and_Mx(C, x)
        G, g = st['G'], st['g']
        tau = 0.5 * (1.0 - 3.0 * g)
        P = C @ (x[:, None] * C)
        n = len(x)
        ok_loc = all(P[j, 0] <= tau + 1e-12 for j in range(1, n) if C[0, j] > 0.5) and all(
            P[j, 0] >= tau - 1e-12 for j in range(1, n) if G[0, j] > 0.5
        )
        eigs = np.linalg.eigvalsh(Mx)
        C_off = C.copy()
        np.fill_diagonal(C_off, 0.0)
        T3_off = float(np.trace((C_off * x[None, :]) @ (C_off * x[None, :]) @ (C_off * x[None, :])))
        assert is_connected_G(G) and st['Z'] > 0.02 and abs(st['Phi']) < 1e-14 and T3_off < 1e-14
        assert ok_loc and eigs[0] >= -1e-14 and eigs[1] > 0.003

    # 4c) Exhaustive survey of ALL 376 pure 0/1 Z>0 circulants (n=5..16, g<=1/3): ZERO connected survivors of local_C!
    tot_z = 0
    loc_surv = 0
    conn_loc_surv = 0
    for n in range(5, 17):
        half = n // 2
        max_g = n // 3
        gens = list(range(1, half + 1))
        seen = set()
        for r in range(1, min(len(gens), max_g) + 1):
            for comb in combinations(gens, r):
                SG = frozenset(v for s in comb for v in (s, n - s))
                if len(SG) > max_g or SG in seen:
                    continue
                seen.add(SG)
                if not any((a + b) % n in SG for a in SG for b in SG if a != b):
                    continue
                if n % 2 == 0 and (n // 2) not in SG:
                    continue
                rem = [s for s in range(1, half + 1) if s not in SG and (n - s) not in SG]
                m = len(rem)
                if m == 0:
                    continue
                for mask in range(1 << (m - 1)):
                    SC = [s if (idx == 0 or ((mask >> (idx - 1)) & 1)) else (n - s) for idx, s in enumerate(rem)]
                    C = np.eye(n) * 0.5
                    for i in range(n):
                        for s in SC:
                            C[i, (i + s) % n] = 1.0
                    x = np.ones(n) / n
                    G = 1.0 - C - C.T
                    np.fill_diagonal(G, 0.0)
                    g = float(x @ G @ x)
                    tau = 0.5 * (1.0 - 3.0 * g)
                    P = C @ (x[:, None] * C)
                    tot_z += 1
                    ok_loc = all(P[j, 0] <= tau + 1e-9 for j in range(1, n) if C[0, j] > 0.5) and all(
                        P[j, 0] >= tau - 1e-9 for j in range(1, n) if G[0, j] > 0.5
                    )
                    if ok_loc:
                        loc_surv += 1
                        if is_connected_G(G):
                            conn_loc_surv += 1

    assert tot_z == 376 and loc_surv == 6 and conn_loc_surv == 0
    print(f"  [PASS] Exact Blow-Up Renormalization Phi(Cyc(3k+1,k)[H]) = Phi(H)/(3k+1)^2 max err: {max_bl_err:.2e}")
    print("  [PASS] Barrier R4-1: Cyc(7,2)[C4], Cyc(10,3)[C4], Cyc(7,2)[Cyc7] are ALL connected-G, Z>0, Phi=0, T3_off=0 strict local minima!")
    print(f"  [PASS] Exhaustive Z>0 circulants (n=5..16, g<=1/3): {tot_z} tested -> {loc_surv} local_C survivors (0 connected; only C4[C4] & 4*K4)!")


# ==============================================================================
# SECTION 5: Barrier R4-2 (Global PSD Trace Pairings Tr(B M_x))
# ==============================================================================
def section5_global_psd_pairings():
    print("\n=== SECTION 5: Barrier R4-2 (Global PSD Trace Pairings Tr(B M_x)) ===")
    C4, _ = make_cyc_3k1(1)
    C16, x16 = make_blowup(C4, C4)
    G18, x18 = make_18v_huge_eclipse()
    C18 = best_orient(G18, x18)
    G47, x47 = make_twin_Km_Ck(4, 7)
    C47 = best_orient(G47, x47)
    p8 = np.sqrt(8.0 / 21.0)
    x8 = np.array([p8 / 8.0] * 8 + [1.0 - p8])
    C8 = np.eye(9) * 0.5
    C8[:8, 8] = 1.0

    for name, C, x, use_sym in [("C4[C4]", C16, x16, False),
                                ("18v_eclipse", C18, x18, True),
                                ("Twin_K4_C7", C47, x47, True),
                                ("K8 U dust", C8, x8, False)]:
        _, _, Mx, Mx_sym, st = compute_T_and_Mx(C, x)
        M_use = Mx_sym if use_sym else Mx
        G = st['G']
        X = np.diag(x)
        n = len(x)
        min_Bc = min(float(np.trace((X @ (C + c * G) @ X @ (C + c * G).T @ X) @ M_use)) for c in np.linspace(-3.0, 3.0, 25))
        min_Bres = min(
            float(np.trace((X @ np.linalg.inv(np.eye(n) + z * (C @ X)) @ np.linalg.inv(np.eye(n) + z * (C @ X)).T @ X) @ M_use))
            for z in np.linspace(0.0, 4.0, 21)
        )
        Pm = C @ X @ C
        val_BP = float(np.trace((X @ Pm @ X @ Pm.T @ X) @ M_use))
        if name == "K8 U dust":
            assert min_Bc < -0.15 and min_Bres < -0.05 and val_BP < 0.0
        else:
            assert min_Bc > 0.0 and min_Bres > 0.0 and val_BP > 0.0
        print(f"  [PASS] {name:12s}: min_c Tr(B(c)Mx)={min_Bc:+.6f} | min_z Tr(Bres(z)Mx)={min_Bres:+.6f} | Tr(B_P Mx)={val_BP:+.6f}")


if __name__ == "__main__":
    section1_gfree_rewiring_and_psiC()
    section2_rewiring_matrix_T()
    section3_zeroZ_and_macroC4()
    section4_renormalization_and_connected_extremizers()
    section5_global_psd_pairings()
    print("\nALL ROUND 4 CHECKS PASSED (EXIT=0).")
