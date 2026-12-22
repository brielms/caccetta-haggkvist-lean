"""
DATG Round 4 Verification Lab —
  Section 1: Theorem 23 (Exact Degree-Free Coffee-Drop Identity without Cx = a*1,
             Regular g=1/3 Instant Closure of Conjecture S, Irregular Divergence Necessity,
             and Pure-Skew vs Divergence-Coupled Anatomy on Eclipse Graphs).
  Section 2: Theorem 24 (Signed Gap-Wedge Graph G_wedge(G), Exact C6 Frustration Eigenvalue
             1 - sqrt(3)/2, Universal Active-(2k+1)-Cycle Frustration Bound >= 2, and Pure
             Algebraic Gap-Triangle + Active-Triangle Frustrated-6-Cycle Packing).
  Section 3: Theorem 25 (Exact Weighted Diagonal Retention W_{zz}=1, Multi-Stage Residual
             Link-Local Packing, Combined Thm 24 + Remaining 1D Pencil, and 200-Graph Stress Test).
  Section 4: Theorem 26 (Exact Feasibility Cap d_i <= (1+g)/2, 3-Line Irregular Balanced-Triangle
             Closure for All g <= 1/5 & (g <= 1/4, max d_i <= 3/8), Exact Variance-Packing Identity,
             and Irregular g <= 1/4 Theorem 20 Verification).

Run via:
  OPENBLAS_NUM_THREADS=1 python3 -B neon_hodge_datg_round4_lab.py
"""

import numpy as np
from scipy.linalg import eigh


# ==============================================================================
# SELF-CONTAINED GRAPH & MATRIX HELPERS
# ==============================================================================
def build_circulant_G(n, gap_steps):
    G = np.zeros((n, n))
    for i in range(n):
        for s in gap_steps:
            G[i, (i + s) % n] = G[(i + s) % n, i] = 1.0
    np.fill_diagonal(G, 0.0)
    return np.ones(n) / n, G


def build_rook(r, c):
    n = r * c
    G = np.zeros((n, n))
    for i in range(n):
        r1, c1 = divmod(i, c)
        for j in range(n):
            if i != j and (r1 == j // c or c1 == j % c):
                G[i, j] = 1.0
    return np.ones(n) / n, G


def build_K5_bridge_C7sq():
    G = np.zeros((12, 12))
    for i in range(5):
        for j in range(5):
            if i != j:
                G[i, j] = 1.0
    for i in range(7):
        for s in [1, 2]:
            G[5 + i, 5 + (i + s) % 7] = G[5 + (i + s) % 7, 5 + i] = 1.0
    G[0, 1] = G[1, 0] = G[5, 6] = G[6, 5] = 0.0
    G[0, 5] = G[5, 0] = G[1, 6] = G[6, 1] = 1.0
    return np.ones(12) / 12.0, G


def build_exact_reg_C6_book(eps=0.02):
    w0 = (1.0 / 3.0 - eps) / 2.0
    w2 = w0
    w4 = (1.0 / 9.0 + (2.0 / 3.0) * eps - 2.0 * eps * eps) / (2.0 / 3.0)
    mass_R = 1.0 - 2.0 * eps - w0 - w2 - w4
    w1 = 0.13
    w3 = 0.5 * (mass_R - w1)
    w5 = w3
    x = np.array([w0, w1, w2, w3, w4, w5, eps, eps])
    G = np.zeros((8, 8))
    G[6, 7] = G[7, 6] = 1.0
    for u in [6, 7]:
        for s in [0, 2]:
            G[u, s] = G[s, u] = 1.0
    G[0, 1] = G[1, 0] = G[2, 1] = G[1, 2] = 1.0
    b_sum = (1.0 / 3.0 - 2.0 * eps - w1) / w3
    b03 = min(1.0, b_sum)
    b05 = b_sum - b03
    G[0, 3] = G[3, 0] = G[2, 5] = G[5, 2] = b03
    G[0, 5] = G[5, 0] = G[2, 3] = G[3, 2] = b05
    b41 = (1.0 / 3.0 - w0 - w2) / w4
    b43 = (1.0 / 3.0 - w0 * b_sum) / w4
    G[4, 1] = G[1, 4] = b41
    G[4, 3] = G[3, 4] = G[4, 5] = G[5, 4] = b43
    assert np.min(G) >= -1e-12 and np.max(G) <= 1.0 + 1e-12
    assert np.max(np.abs(G @ x - 1.0 / 3.0)) < 1e-14
    return x, G


def build_C12_15_book(eps=0.03):
    x = np.array([(1.0 - 2.0 * eps) / 12.0] * 12 + [eps, eps])
    G = np.zeros((14, 14))
    for i in range(12):
        for s in [1, 5]:
            G[i, (i + s) % 12] = G[(i + s) % 12, i] = 1.0
    G[12, 13] = G[13, 12] = 1.0
    for s in [1, 5, 7, 11]:
        G[12, s] = G[s, 12] = G[13, s] = G[s, 13] = 1.0
    G *= (1.0 / 3.0) / float(x @ G @ x)
    return x, G


def build_Kbip_book_Km(m_k=10, eps=0.02):
    x = np.array([eps, eps, 1.0 / 3.0 - 2.0 * eps, 1.0 / 3.0] + [1.0 / (3.0 * m_k)] * m_k)
    n = len(x)
    G = np.zeros((n, n))
    G[0, 1] = G[1, 0] = 1.0
    for i in [0, 1, 2]:
        G[i, 3] = G[3, i] = 1.0
    for i in range(4, n):
        for j in range(4, n):
            if i != j:
                G[i, j] = 1.0
    return x, G


def connected_components_of_adj(A, tol=1e-12):
    n = A.shape[0]
    vis = [False] * n
    comps = []
    for i in range(n):
        if not vis[i]:
            stack = [i]
            vis[i] = True
            comp = []
            while stack:
                u = stack.pop()
                comp.append(u)
                for v in range(n):
                    if not vis[v] and A[u, v] > tol:
                        vis[v] = True
                        stack.append(v)
            comps.append(comp)
    return comps


def pencil_cost_of_link(A, m_vec, alphas):
    cost = 0.0
    for K in connected_components_of_adj(A):
        if len(K) <= 1:
            continue
        AK = A[np.ix_(K, K)]
        degK = np.sum(AK, axis=1)
        eK = float(np.sum(degK))
        if eK <= 1e-15:
            continue
        mK = m_vec[K]
        muK = float(np.sum(mK))
        inv_m = 1.0 / np.sqrt(mK)
        Atil = (AK * inv_m[:, None]) * inv_m[None, :]
        dtil = degK / mK
        inv_d = 1.0 / np.sqrt(degK)
        Anorm = (AK * inv_d[:, None]) * inv_d[None, :]
        rho_neg = max(0.0, -float(eigh(Anorm, eigvals_only=True)[0]))
        best_c = eK
        for al in list(alphas) + [rho_neg]:
            lam_al = float(eigh(al * np.diag(dtil) + Atil, eigvals_only=True)[0])
            assert np.min(al * dtil - lam_al) >= -1e-12
            c_al = al * eK - lam_al * muK
            if c_al < best_c:
                best_c = c_al
        cost += best_c
    return cost


def min_pure_skew_binary(x, G, restarts=30, seed=0):
    """Coordinate-descent binary upper bound on Conjecture S: 1.5*sig2 + 1.5*(S_in+S_out) - Z."""
    rng = np.random.default_rng(seed)
    n = len(x)
    W = 1.0 - G
    d = G @ x
    g = float(x @ d)
    sig2 = float(x @ ((d - g) ** 2))
    GX = G * x[None, :]
    Z = float(np.sum((GX @ GX) * GX.T))
    XG = x[:, None] * G
    e_total = float(
        np.sum(x[:, None, None] * x[None, :, None] * x[None, None, :] * W[:, :, None] * W[:, None, :] * G[None, :, :])
    )
    edges = [(i, j) for i in range(n) for j in range(i + 1, n) if W[i, j] > 1e-12]
    best_Q = 1e100
    for r in range(restarts):
        if r == 0:
            u = np.triu(np.ones((n, n)), 1)
            u = u - u.T
        elif r == 1:
            u = np.zeros((n, n))
            for i in range(n):
                for j in range(i + 1, n):
                    u[i, j] = 1.0 if (j - i) <= n // 2 else -1.0
                    u[j, i] = -u[i, j]
        else:
            M = rng.choice([-1.0, 1.0], size=(n, n))
            u = np.triu(M, 1)
            u = u - u.T
        U = u * W
        np.fill_diagonal(U, 0.0)
        for _ in range(40):
            changed = False
            UXG = U @ XG
            for (a, b) in edges:
                coeff = UXG[a, b] - UXG[b, a]
                new_s = -1.0 if coeff > 1e-15 else (1.0 if coeff < -1e-15 else u[a, b])
                if new_s != u[a, b]:
                    delta = (new_s - u[a, b]) * W[a, b]
                    u[a, b] = new_s
                    u[b, a] = -new_s
                    U[a, b] += delta
                    U[b, a] -= delta
                    UXG[a, :] += delta * XG[b, :]
                    UXG[b, :] -= delta * XG[a, :]
                    changed = True
            if not changed:
                break
        Q = float(np.sum(x[:, None] * (U * x[None, :]) * ((U * x[None, :]) @ G)))
        if Q < best_Q:
            best_Q = Q
    return 1.5 * sig2 + 0.75 * (e_total + best_Q) - Z


# ==============================================================================
# SECTION 1: THEOREM 23 (EXACT DEGREE-FREE IDENTITY & SKEW VS DIVERGENCE ANATOMY)
# ==============================================================================
def verify_section_1(rng):
    print("=" * 80)
    print("SECTION 1: THEOREM 23 (DEGREE-FREE IDENTITY & SKEW VS DIVERGENCE ANATOMY)")
    print("=" * 80)

    # 1a. Verify Theorem 23 on arbitrary UNCONSTRAINED orientations C (NO Cx = a*1!)
    max_err = 0.0
    for _ in range(25):
        n = 9
        x = rng.dirichlet(np.ones(n) * 1.5)
        G = rng.uniform(0.0, 0.7, (n, n))
        G = 0.5 * (G + G.T)
        np.fill_diagonal(G, 0.0)
        W = 1.0 - G
        U = rng.uniform(-1.0, 1.0, (n, n))
        U = 0.5 * (U - U.T) * W
        C = 0.5 * (W + U)
        d = G @ x
        g = float(x @ d)
        a = 0.5 * (1.0 - g)
        sig2 = float(x @ ((d - g) ** 2))
        GX = G * x[None, :]
        Z = float(np.sum((GX @ GX) * GX.T))
        CX = C * x[None, :]
        T3 = float(np.sum((CX @ CX) * CX.T))
        m = CX @ C.T
        mo = (C.T * x[None, :]) @ C
        Sin = float(np.sum(np.outer(x, x) * G * m))
        Sout = float(np.sum(np.outer(x, x) * G * mo))
        Ux_norm2 = float(x @ ((U @ x) ** 2))
        lhs = 1.5 * sig2 + 1.5 * (Sin + Sout) - Z
        rhs = 2.0 * T3 - (3.0 * a - 1.0) ** 2 + 0.75 * (Ux_norm2 - sig2)
        max_err = max(max_err, abs(lhs - rhs))
    assert max_err < 1e-14
    print(f"  [PASS] Thm 23 Exact Degree-Free Identity (25 unconstrained irregular C): max err = {max_err:.2e}")

    # 1b. Verify Corollary 23B (Irregular divergence necessity at g = 1/3):
    # Take 4 blocks B0, B1, B2, B3 of unequal masses (p, q, p, q) with p + q = 1/2,
    # cross-block C4 orientation B0 -> B1 -> B2 -> B3 -> B0, cross-block gaps B0<->B2 and B1<->B3,
    # and inside EACH block put a binary directed C4 (4 vertices, opposite pairs are gaps)!
    # Then G, C are 100% BINARY off-diagonal, Ux = 0 IDENTICALLY, C has ZERO off-diagonal 3-cycles,
    # d_0 = (5/4)p, d_1 = (5/4)q, and g = (5/2)(p^2 + q^2) = 1/3 <=> p^2 + q^2 = 2/15 <=> (p-q)^2 = 1/60!
    diff = np.sqrt(1.0 / 60.0)
    p_f = 0.25 + 0.5 * diff
    q_f = 0.25 - 0.5 * diff
    x_ex = np.concatenate([[p_f / 4.0] * 4, [q_f / 4.0] * 4, [p_f / 4.0] * 4, [q_f / 4.0] * 4])
    N_ex = 16
    G_ex = np.zeros((N_ex, N_ex))
    C_ex = np.zeros((N_ex, N_ex))
    blk = [slice(r * 4, (r + 1) * 4) for r in range(4)]
    for r in range(4):
        G_ex[blk[r], blk[(r + 2) % 4]] = 1.0
        C_ex[blk[r], blk[(r + 1) % 4]] = 1.0
        base = r * 4
        for s in range(4):
            C_ex[base + s, base + (s + 1) % 4] = 1.0
            G_ex[base + s, base + (s + 2) % 4] = 1.0
    np.fill_diagonal(G_ex, 0.0)
    np.fill_diagonal(C_ex, 0.5)
    assert np.max(np.abs(C_ex + C_ex.T + G_ex - 1.0)) < 1e-15
    U_ex = C_ex - C_ex.T
    d_ex = G_ex @ x_ex
    g_ex = float(x_ex @ d_ex)
    sig2_ex = float(x_ex @ ((d_ex - g_ex) ** 2))
    assert abs(g_ex - 1.0 / 3.0) < 1e-14 and sig2_ex > 0.006
    assert np.linalg.norm(U_ex @ x_ex) < 1e-14
    CX_ex = C_ex * x_ex[None, :]
    T3_ex = float(np.sum((CX_ex @ CX_ex) * CX_ex.T))
    GX_ex = G_ex * x_ex[None, :]
    Z_ex = float(np.sum((GX_ex @ GX_ex) * GX_ex.T))
    m_ex = CX_ex @ C_ex.T
    mo_ex = (C_ex.T * x_ex[None, :]) @ C_ex
    Sin_ex = float(np.sum(np.outer(x_ex, x_ex) * G_ex * m_ex))
    Sout_ex = float(np.sum(np.outer(x_ex, x_ex) * G_ex * mo_ex))
    conjS_ir = 1.5 * sig2_ex + 1.5 * (Sin_ex + Sout_ex) - Z_ex
    assert conjS_ir < -0.003 and abs(conjS_ir - (2.0 * T3_ex - 0.75 * sig2_ex)) < 1e-14
    print(f"  [PASS] Cor 23B Binary 16-v Irregular Conj S Counterexample (g=1/3, sig2={sig2_ex:.5f}, Ux=0): ConjS={conjS_ir:+.6f} = 2T3 - 3/4 sig2!")

    # 1c. Compare Coupling Levels on Regular g=1/3 C6-book & C12^{1,5}-book:
    #     Level 0 (Decoupled Thm 21) vs Level 1 (Pure-Skew D_res spectral, NO delta_0^* u=0)
    #     vs Level 2 (Divergence-Coupled Thm 19 on ker(delta_0^*)) vs Pure-Skew Conj S UB!
    def coupled_dres_comparison(x, G):
        lb21, R_tens = thm21_fixed_lb(x, G, stages=1)
        n = len(x)
        W = 1.0 - G
        edges = [(i, j) for i in range(n) for j in range(i + 1, n) if W[i, j] > 1e-12]
        eidx = {e: k for k, e in enumerate(edges)}
        m = len(edges)
        R_mat = np.zeros((m, m))
        w_D = np.zeros(m)
        res_const = 0.0
        for z in range(n):
            wz = x * W[z]
            wz[z] = 0.0
            act = np.where(wz > 1e-15)[0]
            if len(act) <= 1:
                continue
            Ra = np.outer(wz[act], wz[act]) * R_tens[z][np.ix_(act, act)]
            res_const += x[z] * float(np.sum(Ra))
            e_ids = np.array([eidx[(z, int(v))] if z < v else eidx[(int(v), z)] for v in act])
            e_sgns = np.array([1.0 if z < v else -1.0 for v in act])
            R_mat[np.ix_(e_ids, e_ids)] += x[z] * (Ra * np.outer(e_sgns, e_sgns))
            degR = np.sum(Ra, axis=1)
            for a_i, k in enumerate(e_ids):
                w_D[k] += x[z] * degR[a_i]
        R_mat = 0.5 * (R_mat + R_mat.T)
        nz = w_D > 1e-15 * max(1.0, float(np.max(w_D)))
        inv_sq = 1.0 / np.sqrt(w_D[nz])
        M_pure = (R_mat[np.ix_(nz, nz)] * inv_sq[:, None]) * inv_sq[None, :]
        lam_pure = float(eigh(0.5 * (M_pure + M_pure.T), eigvals_only=True)[0])
        lb_pure = lb21 + 0.75 * (res_const - max(0.0, -lam_pure) * float(np.sum(w_D[nz])))
        # Divergence-coupled on ker(delta_0^*) (exact homogeneous ker(B) when regular d_i == g):
        d_vec = G @ x
        is_reg = float(np.max(np.abs(d_vec - float(x @ d_vec)))) < 1e-12
        lb_div = None
        if is_reg:
            B = np.zeros((n, m))
            for k, (i, j) in enumerate(edges):
                B[i, k] = x[j] * W[i, j]
                B[j, k] = -x[i] * W[i, j]
            B_nz = B[:, nz] * inv_sq[None, :]
            _, s_sv, Vt = np.linalg.svd(B_nz, full_matrices=True)
            rank = int(np.sum(s_sv > 1e-12 * max(1.0, s_sv[0])))
            Q_ker = Vt[rank:].T
            M_div = Q_ker.T @ (0.5 * (M_pure + M_pure.T)) @ Q_ker
            lam_div = float(eigh(0.5 * (M_div + M_div.T), eigvals_only=True)[0])
            lb_div = lb21 + 0.75 * (res_const - max(0.0, -lam_div) * float(np.sum(w_D[nz])))
        return lb21, lb_pure, lb_div

    x_rb, G_rb = build_exact_reg_C6_book(0.02)
    v_rb = min_pure_skew_binary(x_rb, G_rb, restarts=40, seed=1)
    l0_rb, l1_rb, l2_rb = coupled_dres_comparison(x_rb, G_rb)
    assert l0_rb < -1e-4 and l1_rb > 0.010 and l2_rb > 0.019 and v_rb > 0.027
    print(f"  [PASS] Cor 23A Reg g=1/3 C6-book: Decoupled={l0_rb:+.6f} -> PureSkew D_res={l1_rb:+.6f} -> DivCoupled Thm19={l2_rb:+.6f} | ConjS UB={v_rb:+.6f}")
    x_c12, G_c12 = build_C12_15_book(0.03)
    l0_12, l1_12, _ = coupled_dres_comparison(x_c12, G_c12)
    v_12 = min_pure_skew_binary(x_c12, G_c12, restarts=30, seed=2)
    assert l1_12 > 0.0018 and v_12 >= l1_12 - 1e-12
    print(f"  [PASS] C12^{{1,5}}-book (2 eclipses): Decoupled={l0_12:+.6f} -> PureSkew D_res={l1_12:+.6f} | ConjS UB={v_12:+.6f}")


# ==============================================================================
# SECTION 2: THEOREM 24 (SIGNED GAP-WEDGE GRAPH & ACTIVE-ODD-CYCLE PACKING)
# ==============================================================================
def thm21_fixed_lb(x, G, stages=1):
    """Theorem 21 + Theorem 25 (Exact Weighted Diagonal Retention W_{zz}=1 & Multi-Stage Residual Packing)."""
    n = len(x)
    W = 1.0 - G
    d = G @ x
    g = float(x @ d)
    sig2 = float(x @ ((d - g) ** 2))
    GX = G * x[None, :]
    Z = float(np.sum((GX @ GX) * GX.T))
    if Z < 1e-15:
        return 1.5 * sig2, np.broadcast_to(G, (n, n, n)).copy()
    R = np.zeros((n, n, n))
    pack_sum = 0.0
    for z in range(n):
        wz = x * W[z]  # Retain z (W[z, z] = 1, u_{zz} = 0 => 3 + u_{12} u_{13} >= 2!)
        active = np.where(wz > 1e-15)[0]
        if len(active) <= 2:
            R[z] = G
            continue
        Ga = G[np.ix_(active, active)].copy()
        wa = wz[active]
        na = len(active)
        Ra = Ga.copy()
        total_phi = np.zeros((na, na))
        for _ in range(stages):
            qr = (Ra * wa[None, :]) @ Ra
            nbrs_a = [np.where(Ra[i] > 1e-12)[0] for i in range(na)]
            phi_s = np.zeros((na, na))
            for i in range(na):
                for j in nbrs_a[i]:
                    if j <= i:
                        continue
                    common = np.intersect1d(nbrs_a[i], nbrs_a[j], assume_unique=True)
                    if len(common) == 0:
                        continue
                    f_vals = 1.0 / np.maximum(qr[i, j], np.maximum(qr[common, i], qr[common, j]))
                    phi_ij = min(float(np.sum(wa[common] * f_vals * Ra[common, i] * Ra[common, j] * Ra[i, j])), Ra[i, j])
                    phi_s[i, j] = phi_s[j, i] = phi_ij
            total_phi += phi_s
            Ra = np.maximum(Ra - phi_s, 0.0)
        pack_sum += x[z] * float(np.sum(np.outer(wa, wa) * total_phi))
        R[z][np.ix_(active, active)] = Ra
    return 1.5 * sig2 + 0.5 * pack_sum - Z, R


def thm24_pure_algebraic_lb(x, G, stages=1, add_rem_pencil=False, verify_packing=False):
    """
    Theorem 24: Pure Algebraic Gap-Triangle Packing (Thm 21/25) + Active-Triangle
    Frustrated-6-Cycle Packing on Residual R^{(z)} (ZERO eigenvalues, ZERO SDP, ZERO Cx=a*1!).
    """
    lb21, R = thm21_fixed_lb(x, G, stages=stages)
    n = len(x)
    W = 1.0 - G
    W_nd = W.copy()
    np.fill_diagonal(W_nd, 0.0)
    K_corner = np.zeros((n, n, n))
    H_store = {}
    for a in range(n):
        Wa = W[a].copy()
        Wa[a] = 0.0
        Ra = R[a]
        if np.max(Ra) <= 1e-15:
            continue
        d_res_a = (W_nd * (x * Wa)[None, :]) @ Ra
        denom = d_res_a + d_res_a.T
        ratio_a = np.where(d_res_a > 1e-15, 2.0 / np.maximum(denom, 1e-15), 0.0)
        act = np.where(Wa > 1e-15)[0]
        if len(act) <= 1:
            continue
        used_a = np.zeros((n, n)) if verify_packing else None
        for ib in range(len(act)):
            b = act[ib]
            for ic in range(ib + 1, len(act)):
                c = act[ic]
                w3 = W[a, b] * W[b, c] * W[c, a]
                if w3 <= 1e-15:
                    continue
                H_r = w3 * Wa * Ra[b] * Ra[c] * np.minimum(ratio_a[b], ratio_a[c])
                val = float(np.sum(x * H_r))
                if val > 1e-15:
                    K_corner[a, b, c] = K_corner[a, c, b] = val
                    if add_rem_pencil:
                        H_store[(a, b, c)] = H_r
                    if verify_packing:
                        used_a[b] += x[c] * H_r
                        used_a[c] += x[b] * H_r
        if verify_packing:
            theta_a = np.where(denom > 1e-15, 2.0 * d_res_a / np.maximum(denom, 1e-15), 1.0)
            cap = theta_a * (Wa[:, None] * Wa[None, :]) * Ra
            assert np.max(used_a - cap) <= 1e-12

    used_ordered = np.zeros((n, n, n)) if add_rem_pencil else None
    cyc6_sum = 0.0
    for a in range(n):
        for b in range(a + 1, n):
            if W[a, b] <= 1e-15:
                continue
            for c in range(b + 1, n):
                if W[b, c] <= 1e-15 or W[c, a] <= 1e-15:
                    continue
                k_a, k_b, k_c = K_corner[a, b, c], K_corner[b, c, a], K_corner[c, a, b]
                mK = min(k_a, k_b, k_c)
                if mK > 1e-15:
                    cyc6_sum += 2.0 * x[a] * x[b] * x[c] * mK
                    if add_rem_pencil:
                        for (cor, u1, u2, kv) in [(a, b, c, k_a), (b, a, c, k_b), (c, a, b, k_c)]:
                            u_lo, u_hi = (u1, u2) if u1 < u2 else (u2, u1)
                            Hr = H_store[(cor, u_lo, u_hi)] * (mK / kv)
                            used_ordered[cor, u_lo] += x[u_hi] * Hr
                            used_ordered[cor, u_hi] += x[u_lo] * Hr

    rem_pen = 0.0
    if add_rem_pencil:
        alphas = np.linspace(0.0, 1.0, 11)
        for a in range(n):
            Wa = W[a].copy()
            Wa[a] = 0.0
            Ra = R[a]
            if np.max(Ra) <= 1e-15:
                continue
            rem_kern = (Wa[:, None] * Wa[None, :]) * Ra - 0.5 * (used_ordered[a] + used_ordered[a].T)
            assert np.min(rem_kern) >= -1e-11
            A_rem = np.outer(x, x) * np.maximum(rem_kern, 0.0)
            A_rem[a, :] = 0.0
            A_rem[:, a] = 0.0
            e_rem = float(np.sum(A_rem))
            if e_rem > 1e-15:
                rem_pen += x[a] * (e_rem - pencil_cost_of_link(A_rem, x * (Wa ** 2), alphas))

    return lb21 + 0.75 * cyc6_sum + 0.75 * rem_pen, lb21, 0.75 * cyc6_sum, 0.75 * rem_pen


def verify_section_2(rng):
    print("\n" + "=" * 80)
    print("SECTION 2: SIGNED GAP-WEDGE GRAPH & ACTIVE-ODD-CYCLE PACKING (THM 24)")
    print("=" * 80)

    # 2a. Verify exact C6 Signed Gap-Wedge frustration eigenvalue = 1 - sqrt(3)/2!
    x6, G6 = build_circulant_G(6, [1])
    W6 = 1.0 - G6
    edges6 = [(i, j) for i in range(6) for j in range(i + 1, 6) if W6[i, j] > 0.5]
    eidx6 = {e: k for k, e in enumerate(edges6)}
    m6 = len(edges6)
    R6 = np.zeros((m6, m6))
    D6 = np.zeros(m6)
    for z in range(6):
        act = [v for v in range(6) if v != z and W6[z, v] > 0.5]
        for v in act:
            for w in act:
                if G6[v, w] > 0.5:
                    k1, s1 = (eidx6[(z, v)], 1.0) if z < v else (eidx6[(v, z)], -1.0)
                    k2, s2 = (eidx6[(z, w)], 1.0) if z < w else (eidx6[(w, z)], -1.0)
                    wt = x6[z] * x6[v] * x6[w]
                    R6[k1, k2] += wt * s1 * s2
                    D6[k1] += wt
    inv_sq6 = 1.0 / np.sqrt(D6)
    L6_norm = np.eye(m6) + (R6 * inv_sq6[:, None]) * inv_sq6[None, :]
    lam_c6 = float(eigh(0.5 * (L6_norm + L6_norm.T), eigvals_only=True)[0])
    pred_c6 = 1.0 - np.sqrt(3.0) / 2.0
    assert abs(lam_c6 - pred_c6) < 1e-14
    print(f"  [PASS] Exact C6 Signed Gap-Wedge frustration eigenvalue = {lam_c6:.10f} (1 - sqrt(3)/2 = {pred_c6:.10f})")

    # 2b. Verify universal Active-(2k+1)-Cycle frustration bound >= 2 for k = 1, 2, 3!
    for k in [1, 2, 3]:
        L_cyc = 2 * k + 1
        min_val = 1e9
        for _ in range(500):
            u = rng.uniform(-1.0, 1.0, size=L_cyc)
            r = rng.uniform(-1.0, 1.0, size=L_cyc)
            val = sum((1.0 + u[i] * r[i]) + (1.0 - u[(i - 1) % L_cyc] * r[i]) for i in range(L_cyc))
            min_val = min(min_val, val)
        assert min_val >= 2.0 - 1e-12
    print("  [PASS] Universal Active-(2k+1)-Cycle frustration bound >= 2 verified for k=1,2,3 (1500 random trials)")

    # 2c. Verify Theorem 24 (pure algebra, zero eig/SDP/div) on C6, Reg C6-book, C12^{1,5}-book, etc.!
    x_rb, G_rb = build_exact_reg_C6_book(0.02)
    x_rb005, G_rb005 = build_exact_reg_C6_book(0.005)
    tests = [
        ("C6 (bipartite, Z=0)", x6, G6, 1.0 / 36.0 - 1e-12, True),
        ("Reg C6-book (g=1/3, eps=.02)", x_rb, G_rb, 0.019, True),
        ("Reg C6-book (g=1/3, eps=.005)", x_rb005, G_rb005, 0.020, True),
        ("Reg C6-book scaled (g=0.31)", x_rb, G_rb * (0.31 * 3.0), 0.017, True),
        ("C12^{1,5}-book (2 eclipses!)", *build_C12_15_book(0.03), 0.012, True),
        ("K_(1/3,1/3)-book + K10", *build_Kbip_book_Km(10, 0.02), 0.006, True),
        ("C16 = C4[C4] (D=0!)", *build_circulant_G(16, [2, 6, 8]), -1e-12, False),
        ("C28 = C7[C4] (D=0!)", *build_circulant_G(28, [3, 4, 10, 11, 14]), -1e-12, False),
        ("K5_bridge_C7sq", *build_K5_bridge_C7sq(), 0.006, True),
        ("C11_{3,4} (a=7/22<1/3)", *build_circulant_G(11, [3, 4]), -1e-12, False),
        ("K4xK3 (a=7/24<1/3)", *build_rook(4, 3), -1.0 / 72.0 - 1e-12, False),
    ]
    for name, xb, Gb, min_lb, ver_p in tests:
        lb24, lb21, g6, _ = thm24_pure_algebraic_lb(xb, Gb, stages=1, add_rem_pencil=False, verify_packing=ver_p)
        assert lb24 >= min_lb, f"Thm24 failed on {name}: {lb24} < {min_lb}"
        print(f"  [PASS] Thm 24 on {name:29s}: Thm21={lb21:+.6f} +6cyc={g6:+.6f} -> Total={lb24:+.6f}")


# ==============================================================================
# SECTION 3: THEOREM 25 (WEIGHTED DIAGONAL RETENTION, MULTI-STAGE & 200-GRAPH TEST)
# ==============================================================================
def verify_section_3():
    print("\n" + "=" * 80)
    print("SECTION 3: THEOREM 25 (WEIGHTED RETENTION, MULTI-STAGE & 200-GRAPH SUITE)")
    print("=" * 80)

    # 3a. Verify exact 7-v weighted graph (previously -0.0022 without W_{zz}=1!) is crushed by Thm 25!
    def exact_min_uncut_small(A):
        m = A.shape[0]
        if m <= 1:
            return 0.0
        best = 1e100
        for mask in range(1 << (m - 1)):
            s = np.ones(m)
            for b in range(m - 1):
                if (mask >> b) & 1:
                    s[b] = -1.0
            val = 0.5 * (float(np.sum(A)) + float(s @ A @ s))
            if val < best:
                best = val
        return best

    rng7 = np.random.default_rng(202607)
    found_w7 = False
    for n in [6, 7]:
        for trial in range(80):
            mode = trial % 4
            if mode == 0:
                x = np.ones(n) / n
                M = (rng7.uniform(size=(n, n)) < rng7.uniform(0.15, 0.45)).astype(float)
                G = np.triu(M, 1); G = G + G.T
            elif mode == 1:
                x = rng7.dirichlet(np.ones(n) * rng7.uniform(0.3, 3.0))
                M = (rng7.uniform(size=(n, n)) < rng7.uniform(0.15, 0.5)).astype(float)
                G = np.triu(M, 1); G = G + G.T
            elif mode == 2:
                x = rng7.dirichlet(np.ones(n) * 1.5)
                G = rng7.uniform(0.0, 1.0, (n, n)) ** 2
                G = 0.5 * (G + G.T); np.fill_diagonal(G, 0.0)
            else:
                x = rng7.dirichlet(np.ones(n) * 0.8)
                k = rng7.integers(3, max(4, n - 1))
                G = np.zeros((n, n)); G[:k, :k] = 1.0
                for i in range(k, n):
                    for j in range(k):
                        if rng7.random() < 0.3: G[i, j] = G[j, i] = 1.0
                np.fill_diagonal(G, 0.0)
            g = float(x @ G @ x)
            if g > 1.0 / 3.0:
                if mode == 2: G *= (1.0 / 3.0) / g
                else:
                    edges = [(i, j) for i in range(n) for j in range(i + 1, n) if G[i, j] > 0.5]
                    rng7.shuffle(edges)
                    for (i, j) in edges:
                        if g <= 1.0 / 3.0: break
                        G[i, j] = G[j, i] = 0.0; g = float(x @ G @ x)
            if n == 7 and mode == 2:
                W = 1.0 - G; d = G @ x; g_cur = float(x @ d); sig2 = float(x @ ((d - g_cur) ** 2))
                GX = G * x[None, :]; Z_cur = float(np.sum((GX @ GX) * GX.T))
                eu_no_diag = sum(
                    x[z] * exact_min_uncut_small(np.outer(x * W[z] * (np.arange(n) != z), x * W[z] * (np.arange(n) != z)) * G)
                    for z in range(n)
                )
                old_conju = 1.5 * sig2 + 1.5 * eu_no_diag - Z_cur
                if old_conju < -1e-6:
                    lb24_1, lb21_1, _, _ = thm24_pure_algebraic_lb(x, G, stages=1)
                    lb24_3, lb21_3, _, _ = thm24_pure_algebraic_lb(x, G, stages=3)
                    assert lb21_1 > 0.018 and lb24_1 > 0.019 and lb24_3 > 0.025 and lb21_3 >= lb21_1 - 1e-13
                    print(f"  [PASS] 7-v Weighted Graph (old no-diag ConjU={old_conju:+.6f}): Thm25 1-stage Thm21={lb21_1:+.6f}, Thm24={lb24_1:+.6f}, 3-stage Thm24={lb24_3:+.6f}")
                    found_w7 = True
                    break
        if found_w7:
            break
    assert found_w7

    # 3b. Verify combined Thm 24 + Remaining 1D Pencil on K5_bridge_C7sq
    xk5, Gk5 = build_K5_bridge_C7sq()
    lt, l21, g6, gp = thm24_pure_algebraic_lb(xk5, Gk5, stages=1, add_rem_pencil=True)
    assert lt > 0.0072 and gp > 0.001
    print(f"  [PASS] Thm 24 + RemPencil on K5_bridge_C7sq: Thm21={l21:+.6f} +6cyc={g6:+.6f} +remPen={gp:+.6f} -> {lt:+.6f}")

    # 3c. 200-graph diverse stress test (regular, irregular, planted-eclipse, weighted, g <= 1/3) -> 200/200!
    rng = np.random.default_rng(202612)
    passed = 0
    for idx in range(200):
        n = int(rng.choice([6, 7, 8, 9, 10, 12]))
        mode = idx % 4
        if mode == 0:
            x = np.ones(n) / n
            M = (rng.uniform(size=(n, n)) < rng.uniform(0.15, 0.5)).astype(float)
            G = np.triu(M, 1); G = G + G.T
        elif mode == 1:
            x = rng.dirichlet(np.ones(n) * rng.uniform(0.4, 2.5))
            M = (rng.uniform(size=(n, n)) < rng.uniform(0.15, 0.5)).astype(float)
            G = np.triu(M, 1); G = G + G.T
        elif mode == 2:
            x = rng.dirichlet(np.ones(n) * 1.0)
            G = np.zeros((n, n)); G[0, 1] = G[1, 0] = 1.0
            sc = max(1, n // 3); ec = max(1, n // 4)
            for s_i in range(2, 2 + sc):
                G[0, s_i] = G[s_i, 0] = G[1, s_i] = G[s_i, 1] = 1.0
                for e_i in range(2 + sc, min(n, 2 + sc + ec)):
                    G[e_i, s_i] = G[s_i, e_i] = 1.0
            for i in range(2, n):
                for j in range(i + 1, n):
                    if G[i, j] == 0 and rng.random() < 0.25:
                        G[i, j] = G[j, i] = 1.0
        else:
            x = rng.dirichlet(np.ones(n) * 1.5)
            G = rng.uniform(0.0, 1.0, (n, n)) ** 2
            G = 0.5 * (G + G.T); np.fill_diagonal(G, 0.0)
        g = float(x @ G @ x)
        if g > 1.0 / 3.0:
            if mode == 3: G *= (1.0 / 3.0) / g
            else:
                edges = [(i, j) for i in range(n) for j in range(i + 1, n) if G[i, j] > 0.5]
                rng.shuffle(edges)
                for (i, j) in edges:
                    if g <= 1.0 / 3.0: break
                    G[i, j] = G[j, i] = 0.0; g = float(x @ G @ x)
        lb24, lb21, _, _ = thm24_pure_algebraic_lb(x, G, stages=1, verify_packing=(idx < 10))
        if lb24 >= -1e-12:
            passed += 1
    assert passed == 200
    print(f"  [PASS] Pure-Algebraic Thm 24 Stress Test (200 regular/irregular/eclipse/weighted, g<=1/3): {passed}/200 (100%)!")


# ==============================================================================
# SECTION 4: THEOREM 26 (IRREGULAR BALANCED-TRIANGLE CLOSURE g <= 1/5 & g <= 1/4)
# ==============================================================================
def verify_section_4(rng):
    print("\n" + "=" * 80)
    print("SECTION 4: THEOREM 26 (IRREGULAR CLOSURE g <= 1/5 & VARIANCE-PACKING IDENTITY)")
    print("=" * 80)

    # 4a. Verify exact Variance-Packing Identity:
    #     3*sig2 + E[tau_{123}(1 - d1 - d2 - d3)] = 3*Var(s) + 3*E[r*s] + Phi*(1 - 6g + 3*Phi)
    #     and verify h((1+g)/2) = (1 - 5g)/2 >= 0 for all g <= 1/5!
    max_id_err = 0.0
    for trial in range(50):
        n = 8
        x = rng.dirichlet(np.ones(n) * 1.2)
        G = rng.uniform(0.0, 0.8, (n, n)) ** 1.5
        G = 0.5 * (G + G.T); np.fill_diagonal(G, 0.0)
        g = float(x @ G @ x)
        if g > 0.2:
            G *= 0.2 / g
        d = G @ x; g = float(x @ d); sig2 = float(x @ ((d - g) ** 2))
        q = (G * x[None, :]) @ G
        tri = G[:, :, None] * G[None, :, :] * G[:, None, :]
        qmax = np.maximum(q[:, :, None], np.maximum(q[None, :, :], q[:, None, :]))
        tau = np.where(tri > 1e-15, tri / np.maximum(qmax, 1e-15), 0.0)
        phi = np.einsum("k,ijk->ij", x, tau)
        r = phi @ x
        s = d - r
        Phi = float(x @ r)
        var_s = float(x @ ((s - (g - Phi)) ** 2))
        w3 = x[:, None, None] * x[None, :, None] * x[None, None, :]
        dsum = d[:, None, None] + d[None, :, None] + d[None, None, :]
        lhs = 3.0 * sig2 + float(np.sum(w3 * tau * (1.0 - dsum)))
        rhs = 3.0 * var_s + 3.0 * float(x @ (r * s)) + Phi * (1.0 - 6.0 * g + 3.0 * Phi)
        max_id_err = max(max_id_err, abs(lhs - rhs))
        # Verify pointwise 3-line bound for all feasible d_i <= (1+g)/2 when g <= 1/5:
        if float(np.max(d)) <= 0.5 * (1.0 + g) + 1e-12:
            pt_lb = float(np.sum(x * (3.0 * (d - g) ** 2 + r * (1.0 - 3.0 * d))))
            assert pt_lb >= -1e-14 and lhs >= -1e-14
    assert max_id_err < 1e-14
    print(f"  [PASS] Exact Variance-Packing Identity (50 irregular g <= 1/5 graphs): max err = {max_id_err:.2e}")

    # 4b. Verify 3-line boundary cancellation h((1+g)/2) = (1 - 5g)/2 and (g <= 1/4, max d_i <= 3/8) closure!
    for g in [0.05, 0.12, 0.18, 0.20]:
        d_cap = 0.5 * (1.0 + g)
        h_cap = 3.0 * (d_cap - g) ** 2 - d_cap * (3.0 * d_cap - 1.0)
        assert abs(h_cap - 0.5 * (1.0 - 5.0 * g)) < 1e-15 and h_cap >= -1e-15
    for d in np.linspace(1.0 / 3.0, 3.0 / 8.0, 50):
        assert 3.0 * (d - 0.25) ** 2 - d * (3.0 * d - 1.0) >= -1e-15
    print("  [PASS] Exact boundary h((1+g)/2) == (1-5g)/2 >= 0 (g<=1/5) & h(d) >= 0 (g<=1/4, d<=3/8)")

    # 4c. Verify full irregular Theorem 20 on 200 random irregular g <= 1/4 graphs -> 200/200!
    for trial in range(200):
        n = int(rng.choice([5, 6, 7, 8, 10]))
        x = rng.dirichlet(np.ones(n) * rng.uniform(0.15, 2.0))
        G = rng.uniform(0.0, 1.0, (n, n)) ** 2
        G = 0.5 * (G + G.T); np.fill_diagonal(G, 0.0)
        g = float(x @ G @ x)
        if g > 0.25:
            G *= 0.25 / g
        W = 1.0 - G; d = G @ x; g = float(x @ d); sig2 = float(x @ ((d - g) ** 2))
        GX = G * x[None, :]; q = GX @ G; Z = float(np.sum(np.outer(x, x) * G * q))
        W123 = np.einsum("z,zi,zj,zk->ijk", x, W, W, W)
        tri = G[:, :, None] * G[None, :, :] * G[:, None, :]
        qmax = np.maximum(q[:, :, None], np.maximum(q[None, :, :], q[:, None, :]))
        tau = np.where(tri > 1e-15, tri / np.maximum(qmax, 1e-15), 0.0)
        w3 = x[:, None, None] * x[None, :, None] * x[None, None, :]
        lb20 = 1.5 * sig2 + 0.5 * float(np.sum(w3 * tau * W123)) - Z
        assert lb20 >= -1e-12
    print("  [PASS] Full Irregular Theorem 20 (200 irregular g <= 1/4 graphs): 200/200 passed!")


def main():
    rng = np.random.default_rng(202615)
    verify_section_1(rng)
    verify_section_2(rng)
    verify_section_3()
    verify_section_4(rng)
    print("\nALL ROUND 4 VERIFICATIONS PASSED (EXIT=0).")


if __name__ == "__main__":
    main()
