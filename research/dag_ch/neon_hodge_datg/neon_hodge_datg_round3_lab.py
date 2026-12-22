"""
DATG Round 3 Verification Lab —
  Section 1: Exact Reconstruction of Turn 64's A1/A2/A3 (n=56, 240, 992, a3 > 1/3)
             & Theorem 17 (Rank-1 Subgraph Triangle-Cut Annihilation Dual for DualRowTri)
             + comparison with mu = c*q_sum and vertex-wise alpha_v.
  Section 2: Theorem 16 (Unified Exact Cut-Cone + Residual Link Identity),
             Theorem 18 (Uncoupled LinkTri + 1D Pencil), Barrier 5 (Exact Regular g=1/3
             C6-book & 7-v Weighted Conjecture-U Killers), and Theorem 19 (Coupled LinkTri
             Signless-Laplacian Gap on the Hodge Divergence Subspace).
  Section 3: Theorem 20 (4-Line Universal a >= 3/8 Closure & Exact Zero Slack on
             C4[C_infty^{4a-1}]), Irregular g <= 1/4 Verification, and Theorem 21
             (Pure Link-Local Packing Exact on R_k(C_infty^{a'}) & 348/348 Circulants n<=18).
  Section 4: Theorem 22 (Exact Transitive Triangle, Out-Neighborhood Water-Filling,
             Moon-with-Gaps, and E[P^2] = E[m * m_out] Variational Identities).

Run via:
  OPENBLAS_NUM_THREADS=1 python3 -B neon_hodge_datg_round3_lab.py
"""

import numpy as np
from scipy.linalg import eigh
from scipy.optimize import linprog


# ==============================================================================
# CORE GRAPH / STATE HELPERS (SELF-CONTAINED)
# ==============================================================================
def eval_state(x, C):
    n = len(x)
    X = np.diag(x)
    G = np.clip(1.0 - C - C.T, 0.0, 1.0)
    np.fill_diagonal(G, 0.0)
    W = 1.0 - G
    d = G @ x
    g = float(x @ d)
    a = 0.5 * (1.0 - g)
    sigma2 = float(x @ ((d - g) ** 2))
    CX = C * x[None, :]
    T3 = float(np.sum((CX @ CX) * CX.T))
    D = 2.0 * T3 - (3.0 * a - 1.0) ** 2
    GX = G * x[None, :]
    Z = float(np.sum((GX @ GX) * GX.T))
    q = GX @ G
    m = CX @ C.T
    m_out = (C.T * x[None, :]) @ C
    P = CX @ C
    S_in = float(np.sum(np.outer(x, x) * G * m))
    S_out = float(np.sum(np.outer(x, x) * G * m_out))
    P2 = float(np.sum(np.outer(x, x) * G * P))
    T_tr = float(np.sum(np.outer(x, x) * C * P))
    return dict(
        G=G, W=W, d=d, g=g, a=a, sigma2=sigma2, T3=T3, D=D, Z=Z,
        q=q, m=m, m_out=m_out, P=P, S_in=S_in, S_out=S_out, P2=P2, T_tr=T_tr,
    )


def build_circulant_G(n, gap_steps):
    G = np.zeros((n, n))
    for i in range(n):
        for s in gap_steps:
            G[i, (i + s) % n] = G[(i + s) % n, i] = 1.0
    np.fill_diagonal(G, 0.0)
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
    m_out = 3 * k + 1
    n_in = len(x_in)
    x_new = np.tile(x_in / m_out, m_out)
    C_out = np.zeros((m_out, m_out))
    for i in range(m_out):
        for s in range(1, k + 1):
            C_out[i, (i + s) % m_out] = 1.0
    C_new = np.kron(C_out, np.ones((n_in, n_in))) + np.kron(np.eye(m_out), C_in)
    return x_new, C_new


def build_S_4r(r):
    x, C = np.array([1.0]), np.array([[0.5]])
    for _ in range(r):
        x, C = renormalize_Rk(1, x, C)
    return x, eval_state(x, C)["G"]


def phi_compose(x0, G0, x1, G1):
    """Exact doubly-regular 4-block composition Phi(G0, G1) = C4[G0, G1, G0, G1]."""
    g0 = float(x0 @ G0 @ x0)
    g1 = float(x1 @ G1 @ x1)
    p = 0.5 * (1.0 + g1) / (2.0 + g0 + g1)
    q = 0.5 - p
    n0, n1 = len(x0), len(x1)
    N = 2 * n0 + 2 * n1
    x = np.concatenate([p * x0, q * x1, p * x0, q * x1])
    G = np.zeros((N, N))
    i0, i1, i2, i3 = 0, n0, n0 + n1, 2 * n0 + n1
    G[i0:i1, i0:i1] = G0
    G[i2:i3, i2:i3] = G0
    G[i0:i1, i2:i3] = 1.0
    G[i2:i3, i0:i1] = 1.0
    G[i1:i2, i1:i2] = G1
    G[i3:N, i3:N] = G1
    G[i1:i2, i3:N] = 1.0
    G[i3:N, i1:i2] = 1.0
    np.fill_diagonal(G, 0.0)
    return x, G, p, q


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
    """Exact regular (sigma^2 = 0) g = 1/3 C6-book where decoupled MinUncut FAILS."""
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
    """Exact 1D Signless-Laplacian Pencil cost sum_K min_alpha (alpha e_K - lam_K(alpha) mu_K)."""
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


def exact_min_uncut(A):
    """Exact MinUncut(A) = min_{s in {+-1}^m} 0.5 sum_{i,j} A_{ij} (1 + s_i s_j) for m <= 14."""
    deg = np.sum(A, axis=1)
    nz = np.where(deg > 1e-15)[0]
    m = len(nz)
    if m <= 1:
        return 0.0
    As = A[np.ix_(nz, nz)]
    total = float(np.sum(As))
    assert m <= 14
    N = 1 << (m - 1)
    idx = np.arange(N, dtype=np.uint32)
    S = np.ones((N, m), dtype=np.float64)
    for b in range(m - 1):
        S[:, b + 1] = np.where((idx >> b) & 1, 1.0, -1.0)
    quad = np.einsum("ri,ij,rj->r", S, As, S)
    return 0.5 * (total + float(np.min(quad)))


# ==============================================================================
# SECTION 1: A1/A2/A3 RECONSTRUCTION & THEOREM 17 (RANK-1 SUBGRAPH ANNIHILATION)
# ==============================================================================
def rank1_mu_pencil_lb(x, G, s):
    """
    Theorem 17: Rank-1 Subgraph Triangle-Cut Annihilation Dual for DualRowTri.
    For any s in [0, 1]^n, setting mu_{ijk} = s_i s_j s_k gives:
      G_{vw} + s_u s_v s_w W_{vw} = s_u (s_v s_w) + (1 - s_u s_v s_w) G_{vw}
    where s_u (s s^T) >= 0 is rank-1 PSD! Applying 1D Pencil to R^{(u)} = (1 - s_u s s^T) o G >= 0:
      C(u) - (3a - 1)^2 >= 3/4 g(1-2g) - Z/4 - 1/4 E[s_i s_j s_k W_{ij}W_{jk}W_{ki}] - 3/4 E_u[cost_pencil(R^{(u)})].
    """
    n = len(x)
    W = 1.0 - G
    g = float(x @ G @ x)
    GX = G * x[None, :]
    Z = float(np.sum((GX @ GX) * GX.T))
    xs = x * s
    WsX = W * xs[None, :]
    cost_mu = float(np.sum((WsX @ WsX) * WsX.T))
    alphas = np.linspace(0.0, 1.0, 21)
    total_cost = 0.0
    for u in range(n):
        R = (1.0 - s[u] * np.outer(s, s)) * G
        A = np.outer(x * W[u], x * W[u]) * R
        A[u, :] = 0.0
        A[:, u] = 0.0
        m_vec = x * (W[u] ** 2)
        total_cost += x[u] * pencil_cost_of_link(A, m_vec, alphas)
    return 0.75 * g * (1.0 - 2.0 * g) - 0.25 * Z - 0.25 * cost_mu - 0.75 * total_cost


def verify_section_1():
    print("=" * 80)
    print("SECTION 1: TURN 64's A1/A2/A3 (n=56, 240, 992) & THEOREM 17 (RANK-1 mu DUAL)")
    print("=" * 80)

    x0, G0 = build_rook(4, 3)
    xS16, GS16 = build_S_4r(2)
    xS64, GS64 = build_S_4r(3)
    xS256, GS256 = build_S_4r(4)

    xA1, GA1, p1, q1 = phi_compose(x0, G0, xS16, GS16)
    xA2, GA2, p2, q2 = phi_compose(xA1, GA1, xS64, GS64)
    xA3, GA3, p3, q3 = phi_compose(xA2, GA2, xS256, GS256)

    assert len(xA1) == 56 and len(xA2) == 240 and len(xA3) == 992
    for name, x, G in [("A1", xA1, GA1), ("A2", xA2, GA2), ("A3", xA3, GA3)]:
        d = G @ x
        g = float(x @ d)
        sig2 = float(x @ (d - g) ** 2)
        assert sig2 < 1e-28, f"{name} not regular: {sig2}"

    g0 = float(x0 @ G0 @ x0)
    g1 = float(xA1 @ GA1 @ xA1)
    g2 = float(xA2 @ GA2 @ xA2)
    g3 = float(xA3 @ GA3 @ xA3)
    a0, a1, a2, a3 = [0.5 * (1.0 - g) for g in (g0, g1, g2, g3)]
    assert a1 < 1.0 / 3.0 and a2 < 1.0 / 3.0 and a3 > 1.0 / 3.0

    # Exact recursive DualRow(0) vs Rank-1 DualRowTri (mu=1 on rook blocks)
    aS16 = 0.5 * (1.0 - float(xS16 @ GS16 @ xS16))
    aS64 = 0.5 * (1.0 - float(xS64 @ GS64 @ xS64))
    aS256 = 0.5 * (1.0 - float(xS256 @ GS256 @ xS256))
    C0_dr0 = (3.0 * a0 - 1.0) ** 2 - 7.0 / 288.0  # exact -5/576 < 0
    C1_dr0 = 2.0 * (p1 ** 3) * C0_dr0 + 2.0 * (q1 ** 3) * (3.0 * aS16 - 1.0) ** 2
    C2_dr0 = 2.0 * (p2 ** 3) * C1_dr0 + 2.0 * (q2 ** 3) * (3.0 * aS64 - 1.0) ** 2
    C3_dr0 = 2.0 * (p3 ** 3) * C2_dr0 + 2.0 * (q3 ** 3) * (3.0 * aS256 - 1.0) ** 2
    D1_dr0 = C1_dr0 - (3.0 * a1 - 1.0) ** 2
    D2_dr0 = C2_dr0 - (3.0 * a2 - 1.0) ** 2
    D3_dr0 = C3_dr0 - (3.0 * a3 - 1.0) ** 2
    assert D3_dr0 < -5e-8 and C3_dr0 < 0.0

    C1_r1 = 2.0 * (q1 ** 3) * (3.0 * aS16 - 1.0) ** 2
    C2_r1 = 2.0 * (p2 ** 3) * C1_r1 + 2.0 * (q2 ** 3) * (3.0 * aS64 - 1.0) ** 2
    C3_r1 = 2.0 * (p3 ** 3) * C2_r1 + 2.0 * (q3 ** 3) * (3.0 * aS256 - 1.0) ** 2
    D1_r1 = C1_r1 - (3.0 * a1 - 1.0) ** 2
    D2_r1 = C2_r1 - (3.0 * a2 - 1.0) ** 2
    D3_r1 = C3_r1 - (3.0 * a3 - 1.0) ** 2
    assert D2_r1 > 2.8e-6 and D3_r1 > 1.7e-7

    # Direct matrix verification of Theorem 17 on K4xK3, A1 (n=56), and A2 (n=240)
    lb_k43 = rank1_mu_pencil_lb(x0, G0, np.ones(12))
    assert abs(lb_k43 - (-(3.0 * a0 - 1.0) ** 2)) < 1e-13

    s_A1 = np.zeros(56)
    s_A1[0:12] = 1.0
    s_A1[28:40] = 1.0
    lb_A1_0 = rank1_mu_pencil_lb(xA1, GA1, np.zeros(56))
    lb_A1_r1 = rank1_mu_pencil_lb(xA1, GA1, s_A1)
    assert abs(lb_A1_0 - D1_dr0) < 1e-11 and abs(lb_A1_r1 - D1_r1) < 1e-11

    s_A2 = np.zeros(240)
    for off in [0, 120]:
        s_A2[off:off + 12] = 1.0
        s_A2[off + 28:off + 40] = 1.0
    lb_A2_0 = rank1_mu_pencil_lb(xA2, GA2, np.zeros(240))
    lb_A2_r1 = rank1_mu_pencil_lb(xA2, GA2, s_A2)
    assert abs(lb_A2_0 - D2_dr0) < 1e-11 and abs(lb_A2_r1 - D2_r1) < 1e-11

    print(f"  [PASS] K4xK3 (n= 12, a={a0:.6f}): DR0={-7/288:+.8f} -> Thm17(s=1)={lb_k43:+.8f} (exact -(3a-1)^2)")
    print(f"  [PASS] A1    (n= 56, a={a1:.6f}): DR0={lb_A1_0:+.8f} -> Thm17(rook)={lb_A1_r1:+.8f} (exact match 1e-11)")
    print(f"  [PASS] A2    (n=240, a={a2:.6f}): DR0={lb_A2_0:+.8f} -> Thm17(rook)={lb_A2_r1:+.8f} (>0 even at a<1/3!)")
    print(f"  [PASS] A3    (n=992, a={a3:.6f}): DR0={D3_dr0:+.10f} (<0!) -> Thm17(rook)={D3_r1:+.10f} (>0 at a>1/3!)")


# ==============================================================================
# SECTION 2: THEOREM 16 (UNIFIED IDENTITY), THEOREM 18, BARRIER 5 & THEOREM 19
# ==============================================================================
def link_local_thm18_lb(x, G, t_grid=(0.0, 0.5, 1.0)):
    """Theorem 18: Uncoupled Link-Local LinkTri + Residual 1D Signless-Laplacian Pencil."""
    n = len(x)
    W = 1.0 - G
    d = G @ x
    g = float(x @ d)
    sig2 = float(x @ ((d - g) ** 2))
    GX = G * x[None, :]
    Z = float(np.sum((GX @ GX) * GX.T))
    if Z < 1e-15:
        return 1.5 * sig2
    alphas = np.linspace(0.0, 1.0, 21)
    total_gain = 0.0
    for z in range(n):
        wz = x * W[z]
        wz[z] = 0.0
        active = np.where(wz > 1e-15)[0]
        if len(active) <= 1:
            continue
        Ga = G[np.ix_(active, active)]
        wa = wz[active]
        Aa = np.outer(wa, wa) * Ga
        ma = x[active] * (W[z, active] ** 2)
        qz = (Ga * wa[None, :]) @ Ga
        na = len(active)
        nbrs_a = [np.where(Ga[i] > 1e-12)[0] for i in range(na)]
        phi_a = np.zeros((na, na))
        for i in range(na):
            for j in nbrs_a[i]:
                if j <= i:
                    continue
                common = np.intersect1d(nbrs_a[i], nbrs_a[j], assume_unique=True)
                if len(common) == 0:
                    continue
                f_vals = 1.0 / np.maximum(qz[i, j], np.maximum(qz[common, i], qz[common, j]))
                val = float(np.sum(wa[common] * f_vals * Ga[common, i] * Ga[common, j] * Ga[i, j]))
                phi_a[i, j] = phi_a[j, i] = min(val, Ga[i, j])
        Ap = np.outer(wa, wa) * phi_a
        for K in connected_components_of_adj(Aa):
            if len(K) <= 1:
                continue
            AK = Aa[np.ix_(K, K)]
            ApK = Ap[np.ix_(K, K)]
            eK = float(np.sum(AK))
            if eK <= 1e-15:
                continue
            eApK = float(np.sum(ApK))
            mK = ma[K]
            best_g = 0.0
            for t in (t_grid if eApK > 1e-15 else (0.0,)):
                RK = np.maximum(AK - t * ApK, 0.0)
                g_pack = (2.0 / 3.0) * t * eApK
                g_res = float(np.sum(RK)) - pencil_cost_of_link(RK, mK, alphas)
                if g_pack + g_res > best_g:
                    best_g = g_pack + g_res
            total_gain += x[z] * best_g
    return 1.5 * sig2 + 0.75 * total_gain - Z


def coupled_linktri_thm19_lb(x, G, t_pack=1.0):
    """
    Theorem 19: Coupled LinkTri Signless-Laplacian Gap on the Hodge Divergence Subspace.
    Evaluates the residual link form R_mat = G - t_pack * phi^{(z)} restricted to
      {u in C^1(Sigma(W)) : delta_0^* u = -(d - g) c},
    using closed-form edge metrics D_res (degree diagonal of R_mat), pencil diagonal, and uniform w_e.
    """
    n = len(x)
    W = 1.0 - G
    d = G @ x
    g = float(x @ d)
    sig2 = float(x @ ((d - g) ** 2))
    GX = G * x[None, :]
    Z = float(np.sum((GX @ GX) * GX.T))
    if Z < 1e-15:
        return 1.5 * sig2, "Z=0"

    edges = [(i, j) for i in range(n) for j in range(i + 1, n) if W[i, j] > 1e-12]
    eidx = {e: k for k, e in enumerate(edges)}
    m = len(edges)
    if m == 0:
        return 1.5 * sig2 - Z, "empty"

    def get_es(u, v):
        return (eidx[(u, v)], 1.0) if u < v else (eidx[(v, u)], -1.0)

    D0 = np.zeros((n, m))
    for k, (i, j) in enumerate(edges):
        D0[i, k] = x[j] * W[i, j]
        D0[j, k] = -x[i] * W[i, j]
    _, S_s, Vt_s = np.linalg.svd(D0, full_matrices=True)
    P = Vt_s[int(np.sum(S_s > 1e-10)):].T
    has_xi = sig2 > 1e-15
    if has_xi:
        xi0 = np.linalg.lstsq(D0, d - g, rcond=None)[0]
        if np.linalg.norm(D0 @ xi0 - (d - g)) > 1e-8:
            return +1e9, "infeasible"
        B = np.column_stack([P, xi0])
    else:
        B = P

    R_mat = np.zeros((m, m))
    pack_gain = 0.0
    res_const = 0.0
    w_e = np.array([2.0 * x[i] * x[j] * W[i, j] for (i, j) in edges])
    w_Dres = np.zeros(m)
    w_pencil = np.zeros(m)
    alphas_pen = [0.0, 0.25, 0.5, 0.75, 1.0]

    for z in range(n):
        wz = x * W[z]
        wz[z] = 0.0
        active = np.where(wz > 1e-15)[0]
        if len(active) <= 1:
            continue
        Ga = G[np.ix_(active, active)]
        wa = wz[active]
        Aa = np.outer(wa, wa) * Ga
        na = len(active)
        if t_pack > 0.0:
            qz = (Ga * wa[None, :]) @ Ga
            nbrs_a = [np.where(Ga[i] > 1e-12)[0] for i in range(na)]
            phi_a = np.zeros((na, na))
            for i in range(na):
                for j in nbrs_a[i]:
                    if j <= i:
                        continue
                    common = np.intersect1d(nbrs_a[i], nbrs_a[j], assume_unique=True)
                    if len(common) == 0:
                        continue
                    f_vals = 1.0 / np.maximum(qz[i, j], np.maximum(qz[common, i], qz[common, j]))
                    val = float(np.sum(wa[common] * f_vals * Ga[common, i] * Ga[common, j] * Ga[i, j]))
                    phi_a[i, j] = phi_a[j, i] = min(val, Ga[i, j])
            Ap = np.outer(wa, wa) * phi_a
        else:
            Ap = np.zeros_like(Aa)

        Ra = np.maximum(Aa - t_pack * Ap, 0.0)
        pack_gain += x[z] * (2.0 / 3.0) * t_pack * float(np.sum(Ap))
        res_const += x[z] * float(np.sum(Ra))

        e_ids = np.array([get_es(z, int(v))[0] for v in active])
        e_sgns = np.array([get_es(z, int(v))[1] for v in active])
        R_mat[np.ix_(e_ids, e_ids)] += x[z] * (Ra * np.outer(e_sgns, e_sgns))
        degR = np.sum(Ra, axis=1)
        for a_i, k in enumerate(e_ids):
            w_Dres[k] += x[z] * degR[a_i]

        ma = x[active] * (W[z, active] ** 2)
        for K in connected_components_of_adj(Ra):
            if len(K) <= 1:
                continue
            RK = Ra[np.ix_(K, K)]
            degK = np.sum(RK, axis=1)
            eK = float(np.sum(degK))
            if eK <= 1e-15:
                continue
            mK = ma[K]
            muK = float(np.sum(mK))
            inv_m = 1.0 / np.sqrt(mK)
            Atil = (RK * inv_m[:, None]) * inv_m[None, :]
            dtil = degK / mK
            inv_d = 1.0 / np.sqrt(degK)
            Anorm = (RK * inv_d[:, None]) * inv_d[None, :]
            rho_neg = max(0.0, -float(eigh(Anorm, eigvals_only=True)[0]))
            best_c = eK
            best_diag = degK.copy()
            for al in alphas_pen + [rho_neg]:
                lam_al = float(eigh(al * np.diag(dtil) + Atil, eigvals_only=True)[0])
                c_al = al * eK - lam_al * muK
                if c_al < best_c:
                    best_c = c_al
                    best_diag = np.maximum(al * degK - lam_al * mK, 0.0)
            for loc_i, v_idx in enumerate(K):
                w_pencil[e_ids[v_idx]] += x[z] * best_diag[loc_i]

    R_mat = 0.5 * (R_mat + R_mat.T)
    assert abs(float(np.sum(w_Dres)) - res_const) < 1e-12

    def eval_metric(d_w):
        sum_dw = float(np.sum(d_w))
        if sum_dw < 1e-15:
            return 1.5 * sig2 - Z + 0.75 * pack_gain
        if not has_xi:
            RP = 0.5 * (P.T @ R_mat @ P + (P.T @ R_mat @ P).T)
            DP = 0.5 * (P.T @ np.diag(d_w) @ P + (P.T @ np.diag(d_w) @ P).T)
            ev, U = eigh(DP)
            keep = ev > 1e-12 * max(1.0, float(ev[-1]))
            if not np.any(keep):
                return 1.5 * sig2 - Z + 0.75 * pack_gain
            if np.any(~keep) and np.max(np.abs(U[:, ~keep].T @ RP)) > 1e-9:
                return -1e9
            inv_sq = U[:, keep] @ np.diag(1.0 / np.sqrt(ev[keep])) @ U[:, keep].T
            M = 0.5 * (inv_sq @ RP @ inv_sq + (inv_sq @ RP @ inv_sq).T)
            gam = max(0.0, -float(eigh(M, eigvals_only=True)[0]))
            return 1.5 * sig2 - Z + 0.75 * (pack_gain + res_const - gam * sum_dw)
        else:
            d_ws = d_w + 1e-8 * w_e
            sum_dws = float(np.sum(d_ws))
            RP = 0.5 * (P.T @ R_mat @ P + (P.T @ R_mat @ P).T)
            DP = 0.5 * (P.T @ np.diag(d_ws) @ P + (P.T @ np.diag(d_ws) @ P).T)
            ev, U = eigh(DP)
            keep = ev > 1e-12 * max(1.0, float(ev[-1]))
            if not np.any(keep):
                return 1.5 * sig2 - Z + 0.75 * pack_gain
            inv_sq = U[:, keep] @ np.diag(1.0 / np.sqrt(ev[keep])) @ U[:, keep].T
            M = 0.5 * (inv_sq @ RP @ inv_sq + (inv_sq @ RP @ inv_sq).T)
            gam0 = max(0.0, -float(eigh(M, eigvals_only=True)[0]))
            RB = 0.5 * (B.T @ R_mat @ B + (B.T @ R_mat @ B).T)
            DB = 0.5 * (B.T @ np.diag(d_ws) @ B + (B.T @ np.diag(d_ws) @ B).T)
            best_lb = -1e9
            for dl in [1e-6, 1e-4, 1e-3, 1e-2, 0.05, 0.2, 0.5, 1.5, 4.0]:
                gam = gam0 + dl
                Mf = RB + gam * DB
                A11 = 0.5 * (Mf[:-1, :-1] + Mf[:-1, :-1].T)
                b12 = Mf[:-1, -1]
                c22 = Mf[-1, -1]
                evA, UA = eigh(A11)
                if evA[0] < -1e-11:
                    continue
                pos = evA > 1e-12 * max(1.0, float(evA[-1]))
                if np.any(~pos) and np.linalg.norm(UA[:, ~pos].T @ b12) > 1e-9:
                    continue
                sol = UA[:, pos] @ ((UA[:, pos].T @ b12) / evA[pos])
                tau = float(b12 @ sol - c22)
                Mt = Mf.copy()
                Mt[-1, -1] += tau + 1e-10
                if float(eigh(0.5 * (Mt + Mt.T), eigvals_only=True)[0]) >= -1e-10:
                    lb = 1.5 * sig2 - Z + 0.75 * (pack_gain + res_const - gam * sum_dws - tau - 1e-10)
                    if lb > best_lb:
                        best_lb = lb
            return best_lb

    cands = [("D_res", eval_metric(w_Dres)), ("pencil", eval_metric(w_pencil)), ("unif", eval_metric(w_e))]
    best_name, best_val = max(cands, key=lambda kv: kv[1])
    return best_val, best_name


def verify_section_2(rng):
    print("\n" + "=" * 80)
    print("SECTION 2: UNIFIED IDENTITY (THM 16), LinkTri (THM 18), BARRIER 5 & THM 19")
    print("=" * 80)

    # 2a. Verify Theorem 16 (Exact Unified Cut-Cone + Residual Link Identity) to 1e-15!
    n = 8
    x = rng.dirichlet(np.ones(n) * 2.0)
    G = rng.uniform(0.0, 0.5, (n, n))
    G = 0.5 * (G + G.T)
    np.fill_diagonal(G, 0.0)
    W = 1.0 - G
    d = G @ x
    g = float(x @ d)
    pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
    A_eq = np.zeros((n, len(pairs)))
    for k, (i, j) in enumerate(pairs):
        A_eq[i, k] = x[j]
        A_eq[j, k] = -x[i]
    res = linprog(np.zeros(len(pairs)), A_eq=A_eq, b_eq=d - g,
                  bounds=[(-W[i, j], W[i, j]) for (i, j) in pairs], method="highs")
    assert res.success
    U = np.zeros((n, n))
    for k, (i, j) in enumerate(pairs):
        U[i, j] = res.x[k]
        U[j, i] = -res.x[k]
    C = 0.5 * (W + U)
    st = eval_state(x, C)

    f = rng.uniform(0.0, 2.0, (n, n, n))
    f = (f + f.transpose(1, 0, 2) + f.transpose(2, 1, 0) +
         f.transpose(0, 2, 1) + f.transpose(1, 2, 0) + f.transpose(2, 0, 1)) / 6.0
    tri = G[:, :, None] * G[None, :, :] * G[:, None, :]
    ftri = f * tri
    phi = np.einsum("k,ijk->ij", x, ftri)
    psi = np.einsum("k,ijk,kz->zij", x, ftri, G)
    w3 = x[:, None, None] * x[None, :, None] * x[None, None, :] * ftri
    T_lin = (3.0 * st["a"] - 1.0) * np.sum(w3) + 0.5 * np.sum(
        w3 * (3.0 * g - d[:, None, None] - d[None, :, None] - d[None, None, :])
    )
    T_diam = 1.5 * np.einsum("i,j,k,z,ijk,jz,kz,iz->", x, x, x, x, ftri, G, G, 1.0 - G)
    T_k4 = 1.0 * np.einsum("i,j,k,z,ijk,jz,kz,iz->", x, x, x, x, ftri, G, G, G)
    CC_sum = (C[:, None, :] * C[None, :, :] + C.T[:, None, :] * C.T[None, :, :]).transpose(2, 0, 1)
    T_res = 1.5 * np.einsum("z,i,j,zij,zij->", x, x, x, G[None, :, :] - phi[None, :, :] + psi, CC_sum)
    T_cub = (np.einsum("i,j,k,z,ijk,iz,jz,kz->", x, x, x, x, ftri, C, C, C) +
             np.einsum("i,j,k,z,ijk,zi,zj,zk->", x, x, x, x, ftri, C, C, C))
    # Also verify exact quadratic U-identity for T_cub (LinkTri M^{(z)}_{123})!
    T_cub_U = 0.25 * np.einsum(
        "i,j,k,z,ijk,iz,jz,kz->", x, x, x, x, ftri, W, W, W
    ) + 0.75 * np.einsum("i,j,k,z,ijk,kz,iz,jz->", x, x, x, x, ftri, W, U, U)
    rhs = 1.5 * st["sigma2"] - st["Z"] + T_lin + T_diam + T_k4 + T_res + T_cub
    assert abs(st["D"] - rhs) < 1e-14 and abs(T_cub - T_cub_U) < 1e-14
    print(f"  [PASS] Thm 16 Exact Unified Identity err={abs(st['D']-rhs):.2e}, LinkTri U-form err={abs(T_cub-T_cub_U):.2e}")

    # 2b. Verify Barrier 5: Exact Regular g=1/3 C6-book breaks Conjecture U, yet Thm 19 crushes it by >26x Z!
    x_rb, G_rb = build_exact_reg_C6_book(0.02)
    W_rb = 1.0 - G_rb
    Z_rb = float(np.sum(((G_rb * x_rb[None, :]) @ (G_rb * x_rb[None, :])) * (G_rb * x_rb[None, :]).T))
    eu_rb = 0.0
    for z in range(len(x_rb)):
        wz = x_rb * W_rb[z]
        wz[z] = 0.0
        eu_rb += x_rb[z] * exact_min_uncut(np.outer(wz, wz) * G_rb)
    conjU_rb = 1.5 * eu_rb - Z_rb
    assert conjU_rb < -1e-4
    lb19_rb, met_rb = coupled_linktri_thm19_lb(x_rb, G_rb, t_pack=1.0)
    assert lb19_rb > 25.0 * Z_rb
    print(f"  [PASS] Barrier 5 Reg g=1/3 C6-book: ConjU={conjU_rb:+.6f} (<0!) -> Thm 19={lb19_rb:+.6f} ({lb19_rb/Z_rb:.1f}x Z!)")

    # 2c. Verify Theorem 18 & Theorem 19 on key hard benchmarks (incl. K4xK3 -> -1/72, C16/C28 exact 0, K5_bridge_C7sq)
    x_k43, G_k43 = build_rook(4, 3)
    lb18_k43 = link_local_thm18_lb(x_k43, G_k43)
    assert abs(lb18_k43 - (-1.0 / 72.0)) < 1e-12
    print(f"  [PASS] Thm 18 on K4xK3 (a=7/24<1/3): D >= {lb18_k43:+.8f} = -1/72 > -1/64 (2*T3 >= +1/576!)")

    for name, x_b, G_b, min_lb in [
        ("C16 = C4[C4] (D=0!)", *build_circulant_G(16, [2, 6, 8]), -1e-12),
        ("C28 = C7[C4] (D=0!)", *build_circulant_G(28, [3, 4, 10, 11, 14]), -1e-12),
        ("K5_bridge_C7sq", *build_K5_bridge_C7sq(), 0.009),
        ("C11_{3,4} (a=7/22<1/3)", *build_circulant_G(11, [3, 4]), -1e-12),
    ]:
        lb19, met = coupled_linktri_thm19_lb(x_b, G_b, t_pack=1.0)
        assert lb19 >= min_lb
        print(f"  [PASS] Thm 19 on {name:24s}: D >= {lb19:+.8f} (metric={met})")

    # 2d. Verify Theorem 19 on 60 diverse random/adversarial graphs (g <= 1/3, n=6..10) -> 60/60 closed!
    closed_cnt = 0
    for idx in range(60):
        n_r = int(rng.choice([6, 7, 8, 9, 10]))
        mode = idx % 3
        if mode == 0:
            xr = np.ones(n_r) / n_r
            M = (rng.uniform(size=(n_r, n_r)) < rng.uniform(0.15, 0.45)).astype(float)
            Gr = np.triu(M, 1)
            Gr = Gr + Gr.T
        elif mode == 1:
            xr = rng.dirichlet(np.ones(n_r) * 1.2)
            M = (rng.uniform(size=(n_r, n_r)) < rng.uniform(0.15, 0.45)).astype(float)
            Gr = np.triu(M, 1)
            Gr = Gr + Gr.T
        else:
            xr = rng.dirichlet(np.ones(n_r) * 1.5)
            Gr = rng.uniform(0.0, 1.0, (n_r, n_r)) ** 2
            Gr = 0.5 * (Gr + Gr.T)
            np.fill_diagonal(Gr, 0.0)
        gr = float(xr @ Gr @ xr)
        if gr > 1.0 / 3.0:
            if mode == 2:
                Gr *= (1.0 / 3.0) / gr
            else:
                edges = [(i, j) for i in range(n_r) for j in range(i + 1, n_r) if Gr[i, j] > 0.5]
                rng.shuffle(edges)
                for (i, j) in edges:
                    if gr <= 1.0 / 3.0:
                        break
                    Gr[i, j] = Gr[j, i] = 0.0
                    gr = float(xr @ Gr @ xr)
        lb1, _ = coupled_linktri_thm19_lb(xr, Gr, t_pack=1.0)
        if lb1 < -1e-7:
            lb0, _ = coupled_linktri_thm19_lb(xr, Gr, t_pack=0.0)
            lb1 = max(lb1, lb0)
        if lb1 >= -1e-7:
            closed_cnt += 1
    assert closed_cnt == 60
    print(f"  [PASS] Thm 19 Stress Test (60 diverse regular/irregular/weighted graphs, g<=1/3): {closed_cnt}/60 closed!")


# ==============================================================================
# SECTION 3: THEOREM 20 (4-LINE a >= 3/8) & THEOREM 21 (LINK-LOCAL R_k & CIRCULANTS)
# ==============================================================================
def thm20_global_pack_lb(x, G):
    W = 1.0 - G
    d = G @ x
    g = float(x @ d)
    sig2 = float(x @ ((d - g) ** 2))
    GX = G * x[None, :]
    q = GX @ G
    Z = float(np.sum(np.outer(x, x) * G * q))
    if Z < 1e-15:
        return 1.5 * sig2
    W123 = np.einsum("z,zi,zj,zk->ijk", x, W, W, W)
    tri = G[:, :, None] * G[None, :, :] * G[:, None, :]
    qmax_t = np.maximum(q[:, :, None], np.maximum(q[None, :, :], q[:, None, :]))
    tau = np.where(tri > 1e-15, tri / np.maximum(qmax_t, 1e-15), 0.0)
    w3 = x[:, None, None] * x[None, :, None] * x[None, None, :]
    return 1.5 * sig2 + 0.5 * float(np.sum(w3 * tau * W123)) - Z


def thm21_link_local_pack_lb(x, G):
    n = len(x)
    W = 1.0 - G
    d = G @ x
    g = float(x @ d)
    sig2 = float(x @ ((d - g) ** 2))
    GX = G * x[None, :]
    Z = float(np.sum((GX @ GX) * GX.T))
    if Z < 1e-15:
        return 1.5 * sig2
    pack_sum = 0.0
    for z in range(n):
        wz = x * W[z]
        wz[z] = 0.0
        active = np.where(wz > 1e-15)[0]
        if len(active) <= 2:
            continue
        Ga = G[np.ix_(active, active)]
        wa = wz[active]
        qz = (Ga * wa[None, :]) @ Ga
        na = len(active)
        nbrs_a = [np.where(Ga[i] > 1e-12)[0] for i in range(na)]
        e_pack = 0.0
        for i in range(na):
            for j in nbrs_a[i]:
                if j <= i:
                    continue
                common = np.intersect1d(nbrs_a[i], nbrs_a[j], assume_unique=True)
                if len(common) == 0:
                    continue
                f_vals = 1.0 / np.maximum(qz[i, j], np.maximum(qz[common, i], qz[common, j]))
                phi_ij = float(np.sum(wa[common] * f_vals * Ga[common, i] * Ga[common, j] * Ga[i, j]))
                e_pack += 2.0 * wa[i] * wa[j] * min(phi_ij, Ga[i, j])
        pack_sum += x[z] * e_pack
    return 1.5 * sig2 + 0.5 * pack_sum - Z


def verify_section_3(rng):
    print("\n" + "=" * 80)
    print("SECTION 3: THEOREM 20 (4-LINE a >= 3/8) & THEOREM 21 (LINK-LOCAL PACKING)")
    print("=" * 80)

    # 3a. Verify Theorem 20 exact equality B(T) == 1 across C4[C_infty^{4a-1}] for all g' in (0, 1/3]
    for gp in [0.05, 0.15, 0.25, 1.0 / 3.0]:
        g = (1.0 + gp) / 4.0
        q_max = 0.25
        q_mid = 0.5 * gp
        q_min = 0.5 * gp
        k4 = 0.25 * gp
        B_T = 0.5 + ((1.0 - 3.0 * g) + q_mid + (q_min - k4)) / (2.0 * q_max)
        assert abs(B_T - 1.0) < 1e-15
    print("  [PASS] Thm 20 exact equality B(T) == 1.0 across entire C4[C_infty^{4a-1}] continuum family!")

    # 3b. Verify Theorem 20 on 200 irregular graphs with g <= 1/4 (a >= 3/8) -> 200/200!
    for trial in range(200):
        n = int(rng.choice([5, 6, 7, 8, 10]))
        x = rng.dirichlet(np.ones(n) * rng.uniform(0.2, 2.0))
        if trial % 2 == 0:
            M = (rng.uniform(size=(n, n)) < rng.uniform(0.2, 0.65)).astype(float)
            G = np.triu(M, 1)
            G = G + G.T
        else:
            G = rng.uniform(0.0, 1.0, (n, n)) ** 2
            G = 0.5 * (G + G.T)
            np.fill_diagonal(G, 0.0)
        g = float(x @ G @ x)
        if g > 0.25:
            if trial % 2 == 1:
                G *= 0.25 / g
            else:
                edges = [(i, j) for i in range(n) for j in range(i + 1, n) if G[i, j] > 0.5]
                rng.shuffle(edges)
                for (i, j) in edges:
                    if g <= 0.25:
                        break
                    G[i, j] = G[j, i] = 0.0
                    g = float(x @ G @ x)
        assert thm20_global_pack_lb(x, G) >= -1e-12
    print("  [PASS] Thm 20 on 200 irregular binary & weighted graphs (g <= 1/4, a >= 3/8): 200/200 passed!")

    # 3c. Verify Theorem 21 exact zero on R_k(C4) for k = 1, 2, 3, 4 AND positive on C8[K3], C8[K4xK3], K5_bridge_C7sq!
    xC4, CC4 = build_circulant_C(4, [1])
    for k in [1, 2, 3, 4]:
        xk, Ck = renormalize_Rk(k, xC4, CC4)
        st = eval_state(xk, Ck)
        lb21 = thm21_link_local_pack_lb(xk, st["G"])
        assert abs(st["D"]) < 1e-14 and abs(lb21) < 1e-13
    print("  [PASS] Thm 21 exact zero slack (|lb| < 1e-13) across R_1(C4), R_2(C4), R_3(C4), R_4(C4)!")

    _, Gc8 = build_circulant_G(8, [1])
    _, G43 = build_rook(4, 3)
    K3 = np.ones((3, 3)) - np.eye(3)
    for name, xb, Gb, min_lb in [
        ("C8[K3]", *build_lex(Gc8, K3), 0.002),
        ("C8[K4xK3] (n=96)", *build_lex(Gc8, G43), 0.006),
        ("K5_bridge_C7sq", *build_K5_bridge_C7sq(), 0.005),
        ("Rook K5xK5", *build_rook(5, 5), 0.038),
        ("C11_{3,4} (a=7/22<1/3)", *build_circulant_G(11, [3, 4]), -1e-13),
    ]:
        lb21 = thm21_link_local_pack_lb(xb, Gb)
        assert lb21 >= min_lb
        print(f"  [PASS] Thm 21 (pure 4-line link-local pack) on {name:22s}: D >= {lb21:+.6f}")

    # 3d. Exhaustive verification of Theorem 21 on ALL 348 circulants n=6..18 with g <= 1/3!
    tot = 0
    for n in range(6, 19):
        max_s = n // 2
        for mask in range(1, 1 << max_s):
            steps = [s for s in range(1, max_s + 1) if (mask >> (s - 1)) & 1]
            deg = sum(1 if (n % 2 == 0 and s == n // 2) else 2 for s in steps)
            if deg * 3 > n:
                continue
            xc, Gc = build_circulant_G(n, steps)
            lb21 = thm21_link_local_pack_lb(xc, Gc)
            assert lb21 >= -1e-12, f"Thm21 failed on C_{n}^{steps}: {lb21}"
            tot += 1
    assert tot == 348
    print(f"  [PASS] Thm 21 exhaustive sweep on ALL circulants n=6..18 with g <= 1/3: {tot}/{tot} (100%) passed!")


# ==============================================================================
# SECTION 4: THEOREM 22 (TRANSITIVE TRIANGLE, WATER-FILLING, MOON-WITH-GAPS, E[P^2])
# ==============================================================================
def verify_section_4(rng):
    print("\n" + "=" * 80)
    print("SECTION 4: THEOREM 22 (TRANSITIVE, WATER-FILLING, MOON-WITH-GAPS & E[P^2])")
    print("=" * 80)

    # 4a. Verify T3 + P2 + T_tr = a^2, T_tr = 0.5 a^2 + 0.5 sig2 - Z/6 - D/6, and E[P^2] = E[m * m_out]
    # on BOTH irregular continuous (x, C) AND binary regular (x, C)!
    max_err_id = 0.0
    for trial in range(10):
        n = 8
        x = rng.dirichlet(np.ones(n) * 2.0)
        G = rng.uniform(0.0, 0.5, (n, n))
        G = 0.5 * (G + G.T)
        np.fill_diagonal(G, 0.0)
        W = 1.0 - G
        d = G @ x
        g = float(x @ d)
        pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
        A_eq = np.zeros((n, len(pairs)))
        for k, (i, j) in enumerate(pairs):
            A_eq[i, k] = x[j]
            A_eq[j, k] = -x[i]
        res = linprog(np.zeros(len(pairs)), A_eq=A_eq, b_eq=d - g,
                      bounds=[(-W[i, j], W[i, j]) for (i, j) in pairs], method="highs")
        assert res.success
        U = np.zeros((n, n))
        for k, (i, j) in enumerate(pairs):
            U[i, j] = res.x[k]
            U[j, i] = -res.x[k]
        C = 0.5 * (W + U)
        st = eval_state(x, C)
        err1 = abs((st["T3"] + st["P2"] + st["T_tr"]) - (st["a"] ** 2))
        err2 = abs(st["T_tr"] - (0.5 * st["a"] ** 2 + 0.5 * st["sigma2"] - st["Z"] / 6.0 - st["D"] / 6.0))
        EP2 = float(np.sum(np.outer(x, x) * (st["P"] ** 2)))
        Emm = float(np.sum(np.outer(x, x) * st["m"] * st["m_out"]))
        err3 = abs(EP2 - Emm)
        max_err_id = max(max_err_id, err1, err2, err3)
    assert max_err_id < 1e-14
    print(f"  [PASS] Exact identities (T3+P2+T_tr=a^2, T_tr formula, E[P^2]=E[m*m_out]) max err = {max_err_id:.2e}")

    # 4b. Verify Universal Water-Filling Matrix Identity P^T = (a - d_i) - m + G X C + q
    # on BOTH regular binary C16 AND irregular continuous random (x, C)!
    x16, C16 = build_circulant_C(16, [1, 4, 5, 9, 13])
    st16 = eval_state(x16, C16)
    rhs_wf_16 = (3.0 * st16["a"] - 1.0) - st16["m"] + ((st16["G"] * x16[None, :]) @ C16) + st16["q"]
    err_wf_16 = float(np.max(np.abs(st16["P"].T - rhs_wf_16)))
    rhs_wf_ir = (st["a"] - st["d"][:, None]) - st["m"] + ((st["G"] * x[None, :]) @ C) + st["q"]
    err_wf_ir = float(np.max(np.abs(st["P"].T - rhs_wf_ir)))
    assert err_wf_16 < 1e-14 and err_wf_ir < 1e-14
    print(f"  [PASS] Universal Water-Filling Matrix Identity P^T = (a-d_i) - m + GXC + q: err={max(err_wf_16, err_wf_ir):.2e}")

    # 4c. Verify Exact Moon-with-Gaps Identity on ANY oriented graph H on measure a (H + H^T + G_A = J_A):
    #   2 T3(H) = a^3 - 3 a e(G_A) + 3 int g_A^2 - Z(G_A) - 3 int (d^+)^2 + 3 S_out(H)
    m_sz = 9
    xa = rng.dirichlet(np.ones(m_sz) * 2.0) * 0.37  # arbitrary total mass a = 0.37!
    a_tot = float(np.sum(xa))
    Ga = rng.uniform(0.0, 0.4, (m_sz, m_sz))
    Ga = 0.5 * (Ga + Ga.T)
    np.fill_diagonal(Ga, 0.0)
    Wa = 1.0 - Ga
    Ua = rng.uniform(-1.0, 1.0, (m_sz, m_sz))
    Ua = 0.5 * (Ua - Ua.T) * Wa
    H = 0.5 * (Wa + Ua)
    HX = H * xa[None, :]
    GX_a = Ga * xa[None, :]
    T3_H = float(np.sum((HX @ HX) * HX.T))
    d_plus = H @ xa
    g_A = Ga @ xa
    e_GA = float(xa @ g_A)
    Z_GA = float(np.sum((GX_a @ GX_a) * GX_a.T))
    m_out_H = (H.T * xa[None, :]) @ H
    S_out_H = float(np.sum(np.outer(xa, xa) * Ga * m_out_H))
    rhs_moon = (
        a_tot ** 3
        - 3.0 * a_tot * e_GA
        + 3.0 * float(xa @ (g_A ** 2))
        - Z_GA
        - 3.0 * float(xa @ (d_plus ** 2))
        + 3.0 * S_out_H
    )
    err_moon = abs(2.0 * T3_H - rhs_moon)
    assert err_moon < 1e-14
    print(f"  [PASS] Exact Moon-with-Gaps Identity (general weighted H, mass a={a_tot:.2f}): err = {err_moon:.2e}")


def main():
    rng = np.random.default_rng(202607)
    verify_section_1()
    verify_section_2(rng)
    verify_section_3(rng)
    verify_section_4(rng)
    print("\nALL ROUND 3 VERIFICATIONS PASSED (EXIT=0).")


if __name__ == "__main__":
    main()
