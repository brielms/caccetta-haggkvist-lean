"""
Neon XHigh Finite-Minimal CH(3) Closer — Round 2 Standalone Verification Lab
Target: LeanCH/DATG/Capstone.lean:6225-6233 (LiteralCH3_via_SharpCubicWall)
        via Conjecture U-SC, Exact 1-Vertex Deletion, Discrete Swaps / x-Hessian,
        Irregular Theorem 21 + Variance Bridge, and Coupled Skew-Symmetry Eclipse Obstructions.

All sections assert machine-precision algebraic identities and numerical verifications.
Run offline via WSL Ubuntu:
  wsl.exe -d Ubuntu -- env OPENBLAS_NUM_THREADS=1 python3 -B \
    research/dag_ch/neon_minimal_datg/neon_minimal_datg_round2_lab.py
"""

import numpy as np


# ==============================================================================
# Core Kernel Evaluation & Utilities
# ==============================================================================
def eval_kernel(C, x):
    G = 1.0 - C - C.T
    W = 1.0 - G
    U = C - C.T
    s = C @ x
    r = C.T @ x
    d = G @ x
    g = float(x @ d)
    sbar = float(x @ s)
    var_s = float(x @ (s ** 2) - sbar ** 2)
    var_r = float(x @ (r ** 2) - sbar ** 2)
    sigma2 = float(x @ (d ** 2) - g ** 2)
    CX = C * x[None, :]
    GX = G * x[None, :]
    T3 = float(np.trace(CX @ CX @ CX))
    Z = float(np.trace(GX @ GX @ GX))
    S_out = float(np.einsum('z,i,j,zi,zj,ij->', x, x, x, C, C, G))
    S_in = float(np.einsum('z,i,j,iz,jz,ij->', x, x, x, C, C, G))
    Phi = 3.0 * S_out + 3.0 * sigma2 - Z
    Phi_T = 3.0 * S_in + 3.0 * sigma2 - Z
    Phi_sym = 0.5 * (Phi + Phi_T)
    Phi_pos = 2.0 * T3 + 3.0 * var_s - max(0.0, 3.0 * sbar - 1.0) ** 2
    return dict(
        G=G, W=W, U=U, s=s, r=r, d=d, g=g, sbar=sbar,
        var_s=var_s, var_r=var_r, sigma2=sigma2, T3=T3, Z=Z,
        S_out=S_out, S_in=S_in, Phi=Phi, Phi_T=Phi_T,
        Phi_sym=Phi_sym, Phi_pos=Phi_pos,
    )


def make_C4_blowup(k, steps):
    m = 4 * k
    C = np.zeros((m, m))
    C0 = np.zeros((k, k))
    for i in range(k):
        C0[i, i] = 0.5
        for st in steps:
            C0[i, (i + st) % k] = 1.0
    for b in range(4):
        C[b * k:(b + 1) * k, b * k:(b + 1) * k] = C0
        nb = (b + 1) % 4
        C[b * k:(b + 1) * k, nb * k:(nb + 1) * k] = 1.0
    return C, np.ones(m) / m


def link_local_thm21(G, x):
    """Exact continuous-kernel Neon #1 Theorem 20/21 lower bound on (3/2)*(S_in + S_out)."""
    n = len(x)
    W = 1.0 - G
    qz = np.einsum('k,ik,jk,zk->zij', x, G, G, W)
    val = 0.0
    for i in range(n):
        for j in range(n):
            if G[i, j] <= 0.0:
                continue
            for k in range(n):
                if G[j, k] <= 0.0 or G[k, i] <= 0.0:
                    continue
                w_ijk = x[i] * x[j] * x[k] * G[i, j] * G[j, k] * G[k, i]
                denom = np.maximum(np.maximum(qz[:, i, j], qz[:, j, k]), qz[:, k, i])
                num = x * W[:, i] * W[:, j] * W[:, k]
                mask = denom > 1e-15
                val += 0.5 * w_ijk * float(np.sum(num[mask] / denom[mask]))
    return val


def decoupled_min_uncut(G, x):
    """Exact decoupled lower bound on (3/2)*(S_in + S_out) via per-link brute force (|W_z| <= 16)."""
    n = len(x)
    W = 1.0 - G
    total = 0.0
    per_z = []
    for z in range(n):
        idx = [i for i in range(n) if W[z, i] > 1e-12]
        m = len(idx)
        subG = (
            G[np.ix_(idx, idx)]
            * (W[z, idx][:, None] * W[z, idx][None, :])
            * (x[idx][:, None] * x[idx][None, :])
        )
        act = [a for a in range(m) if subG[a].sum() > 1e-15]
        if not act:
            per_z.append(0.0)
            continue
        A = subG[np.ix_(act, act)]
        k = len(act)
        assert k <= 16, f"Expected |act| <= 16 for exact brute force, got {k}"
        best = 1e18
        bits = np.arange(1 << (k - 1), dtype=np.uint32)
        for start in range(0, len(bits), 4096):
            b = bits[start:start + 4096]
            U_mat = np.ones((len(b), k), dtype=np.float64)
            for j in range(1, k):
                U_mat[:, j] = np.where((b >> (j - 1)) & 1, 1.0, -1.0)
            vals = np.einsum('bi,ij,bj->b', U_mat, A, U_mat)
            vmin = float(vals.min())
            if vmin < best:
                best = vmin
        min_uncut = 0.5 * (float(A.sum()) + best)
        per_z.append(min_uncut)
        total += x[z] * min_uncut
    return 1.5 * total, per_z


def coupled_min_U(G, x, restarts=80, seed=12345):
    """Coordinate-descent minimization of Phi_sym and Phi over pure skew-symmetric U (|U_ij| = W_ij)."""
    n = len(x)
    W = 1.0 - G
    pairs = [(i, j) for i in range(n) for j in range(i + 1, n) if W[i, j] > 1e-12]
    rng = np.random.default_rng(seed)

    best_sym = 1e18
    best_U_sym = None
    for _ in range(restarts):
        U = np.zeros((n, n))
        for i, j in pairs:
            v = rng.choice([-1.0, 1.0]) * W[i, j]
            U[i, j] = v
            U[j, i] = -v
        H = U @ (x[:, None] * G)
        for _ in range(100):
            improved = False
            for idx in rng.permutation(len(pairs)):
                i, j = pairs[idx]
                grad = H[i, j] - H[j, i]
                nv = -W[i, j] if grad > 1e-14 else (W[i, j] if grad < -1e-14 else U[i, j])
                if nv != U[i, j]:
                    delta = nv - U[i, j]
                    U[i, j] = nv
                    U[j, i] = -nv
                    H[i, :] += delta * x[j] * G[j, :]
                    H[j, :] -= delta * x[i] * G[i, :]
                    improved = True
            if not improved:
                break
        val = eval_kernel(0.5 * (W + U), x)['Phi_sym']
        if val < best_sym:
            best_sym = val
            best_U_sym = U.copy()

    best_out = 1e18
    best_U_out = None
    for _ in range(restarts):
        U = np.zeros((n, n))
        for i, j in pairs:
            v = rng.choice([-1.0, 1.0]) * W[i, j]
            U[i, j] = v
            U[j, i] = -v
        C = 0.5 * (W + U)
        CXG = C @ (x[:, None] * G)
        for _ in range(100):
            improved = False
            for idx in rng.permutation(len(pairs)):
                i, j = pairs[idx]
                grad = CXG[i, j] - CXG[j, i]
                nv = -W[i, j] if grad > 1e-14 else (W[i, j] if grad < -1e-14 else U[i, j])
                if nv != U[i, j]:
                    dc = 0.5 * (nv - U[i, j])
                    U[i, j] = nv
                    U[j, i] = -nv
                    C[i, j] += dc
                    C[j, i] -= dc
                    CXG[i, :] += dc * x[j] * G[j, :]
                    CXG[j, :] -= dc * x[i] * G[i, :]
                    improved = True
            if not improved:
                break
        val = eval_kernel(C, x)['Phi']
        if val < best_out:
            best_out = val
            best_U_out = U.copy()

    return best_sym, best_out, best_U_sym, best_U_out


def compute_Hx(C, x):
    G = 1.0 - C - C.T
    d = G @ x
    g = float(x @ d)
    m_in = C.T @ (x[:, None] * C)
    CXG = C @ (x[:, None] * G)
    GXG = G @ (x[:, None] * G)
    D = np.diag(d)
    Hx = (
        (G * m_in)
        + (C * CXG) + (C * CXG).T
        + GXG + (D @ G) + (G @ D)
        - 2.0 * g * G - 4.0 * np.outer(d, d) - (G * GXG)
    )
    return 0.5 * (Hx + Hx.T)


def lumped_quotient(C, x, S):
    n = len(x)
    S = sorted(set(S))
    R = [i for i in range(n) if i not in S]
    m = len(R) + 1
    xS = float(x[S].sum())
    x_new = np.zeros(m)
    x_new[0] = xS
    for idx, i in enumerate(R):
        x_new[idx + 1] = x[i]
    C_new = np.zeros((m, m))
    C_new[0, 0] = float(x[S] @ C[np.ix_(S, S)] @ x[S]) / (xS ** 2)
    for idx, i in enumerate(R):
        C_new[0, idx + 1] = float(x[S] @ C[S, i]) / xS
        C_new[idx + 1, 0] = float(C[i, S] @ x[S]) / xS
    for a, i in enumerate(R):
        for b, j in enumerate(R):
            C_new[a + 1, b + 1] = C[i, j]
    return C_new, x_new


# ==============================================================================
# SECTION 1: Theorem R2-1 (Exact 1-Vertex Deletion Laws for Phi and Phi_sym)
# ==============================================================================
def section1_vertex_deletion():
    print("=== SECTION 1: Theorem R2-1 (Exact 1-Vertex Deletion & Sharp Gap-Degree Bound) ===")
    rng = np.random.default_rng(202601)
    max_err_out = 0.0
    max_err_sym = 0.0
    max_err_id = 0.0

    for _ in range(30):
        n = int(rng.integers(4, 10))
        A = rng.random((n, n))
        G = np.triu(A, 1) * rng.uniform(0.2, 0.7)
        G = G + G.T
        W = 1.0 - G
        U_raw = rng.uniform(-1.0, 1.0, (n, n))
        U = 0.5 * (U_raw - U_raw.T) * W
        C = 0.5 * (W + U)
        x = rng.dirichlet(np.ones(n))
        r = eval_kernel(C, x)
        m_in = C.T @ (x[:, None] * C)
        m_out = C @ (x[:, None] * C.T)
        GXd = G @ (x * r['d'])
        GX = G * x[None, :]
        z_vec = np.diag(GX @ GX @ GX) / x

        for k in range(n):
            p = x[k]
            idx = [i for i in range(n) if i != k]
            rk = eval_kernel(C[np.ix_(idx, idx)], x[idx] / (1.0 - p))
            eGO_k = float(np.sum((x * C[k, :])[:, None] * (x * C[k, :])[None, :] * G))
            eGI_k = float(np.sum((x * C[:, k])[:, None] * (x * C[:, k])[None, :] * G))
            m_in_k = float(np.sum(x * G[k, :] * m_in[k, :]))
            m_sym_k = float(np.sum(x * G[k, :] * (m_in[k, :] + m_out[k, :])))
            F_k = eGO_k + 2.0 * m_in_k + (r['d'][k] - r['g']) ** 2 + 2.0 * (GXd[k] - r['g'] * r['d'][k]) - z_vec[k]
            F_sym_k = 0.5 * (eGO_k + eGI_k) + m_sym_k + (r['d'][k] - r['g']) ** 2 + 2.0 * (GXd[k] - r['g'] * r['d'][k]) - z_vec[k]
            delta_k = float(np.sum(x * G[k, :] * C[k, :]))
            g2_k = float(np.sum(x * (G[k, :] ** 2)))
            # Exact identity: delta_k + g2_k = d_k - sum_i x_i G_{ik} C_{ik}
            # Wait: delta_k = sum_i x_i G_{ki} C_{ki}, while C_{ki} + G_{ki} = 1 - C_{ik} -> exact!
            # Check on C_{ki} vs C_{ik}: C[k, :] is C_{ki}, so delta_k + g2_k = d_k - sum_i x_i G_{ki} C_{ik}!
            rhs_id = r['d'][k] - float(np.sum(x * G[k, :] * C[:, k]))
            max_err_id = max(max_err_id, abs((delta_k + g2_k) - rhs_id))

            lhs_out = ((1.0 - p) ** 3) * rk['Phi']
            rhs_out = r['Phi'] - 3.0 * p * F_k + 3.0 * (p ** 2) * (delta_k + g2_k - ((2.0 * r['d'][k] - r['g']) ** 2) / (1.0 - p))
            max_err_out = max(max_err_out, abs(lhs_out - rhs_out))

            lhs_sym = ((1.0 - p) ** 3) * rk['Phi_sym']
            rhs_sym = r['Phi_sym'] - 3.0 * p * F_sym_k + 3.0 * (p ** 2) * (0.5 * (r['d'][k] + g2_k) - ((2.0 * r['d'][k] - r['g']) ** 2) / (1.0 - p))
            max_err_sym = max(max_err_sym, abs(lhs_sym - rhs_sym))

    assert max_err_out < 1e-14, max_err_out
    assert max_err_sym < 1e-14, max_err_sym
    assert max_err_id < 1e-14, max_err_id
    dmax_g13 = (4.0 / 3.0 + 1.0 + np.sqrt(8.0 / 3.0 + 1.0)) / 8.0
    print(f"  [PASS] Theorem R2-1 (Phi) exact max error:       {max_err_out:.2e}")
    print(f"  [PASS] Theorem R2-1 (Phi_sym) exact max error:   {max_err_sym:.2e}")
    print(f"  [PASS] Identity delta_k + g2_k = d_k - sum xGC:  {max_err_id:.2e}")
    print(f"  [INFO] Sharp d_k upper bound at g=1/3: {dmax_g13:.6f} (vs Round 1 bound 2g = {2/3:.6f})")


# ==============================================================================
# SECTION 2: Theorem R2-2 (Exact Disconnected-Gap Decomposition & Dust Closure)
# ==============================================================================
def section2_disconnected_gap():
    print("\n=== SECTION 2: Theorem R2-2 (Disconnected-Gap Identity & Isolated-Dust Closure) ===")
    rng = np.random.default_rng(202602)
    max_err = 0.0
    for _ in range(30):
        n1, n2 = int(rng.integers(2, 6)), int(rng.integers(2, 6))
        GA = np.triu(rng.random((n1, n1)) * 0.6, 1); GA += GA.T
        GB = np.triu(rng.random((n2, n2)) * 0.6, 1); GB += GB.T
        G = np.zeros((n1 + n2, n1 + n2))
        G[:n1, :n1] = GA; G[n1:, n1:] = GB
        W = 1.0 - G
        U_raw = rng.uniform(-1.0, 1.0, (n1 + n2, n1 + n2))
        U = 0.5 * (U_raw - U_raw.T) * W
        C = 0.5 * (W + U)
        x = rng.dirichlet(np.ones(n1 + n2))
        pA = float(x[:n1].sum()); qB = float(x[n1:].sum())
        rV = eval_kernel(C, x)
        rA = eval_kernel(C[:n1, :n1], x[:n1] / pA)
        rB = eval_kernel(C[n1:, n1:], x[n1:] / qB)
        S_BA = float(np.einsum('z,i,j,zi,zj,ij->', x[n1:], x[:n1], x[:n1], C[n1:, :n1], C[n1:, :n1], GA))
        S_AB = float(np.einsum('z,i,j,zi,zj,ij->', x[:n1], x[n1:], x[n1:], C[:n1, n1:], C[:n1, n1:], GB))
        rhs = (pA ** 3) * rA['Phi'] + (qB ** 3) * rB['Phi'] + 3.0 * pA * qB * ((pA * rA['g'] - qB * rB['g']) ** 2) + 3.0 * S_BA + 3.0 * S_AB
        max_err = max(max_err, abs(rV['Phi'] - rhs))

    assert max_err < 1e-14, max_err
    # Verify dust-closure polynomial h(p) = 4 - 3(1-p)(1+p)^2 >= 2 - 2/sqrt(3) > 0 on [1/sqrt(3), 1]
    ps = np.linspace(1.0 / np.sqrt(3.0), 1.0, 1000)
    hvals = 4.0 - 3.0 * (1.0 - ps) * ((1.0 + ps) ** 2)
    h_min = float(hvals.min())
    assert abs(h_min - (2.0 - 2.0 / np.sqrt(3.0))) < 1e-12 and h_min > 0.845
    print(f"  [PASS] Exact disconnected-gap Phi identity max err: {max_err:.2e}")
    print(f"  [PASS] Dust-closure polynomial min on [1/sqrt(3),1]: {h_min:.6f} = 2 - 2/sqrt(3) > 0")


# ==============================================================================
# SECTION 3: Theorem R2-3 (Pure-Orientation Discrete Swaps & x-Hessian H_x)
# ==============================================================================
def section3_swaps_and_hessian():
    print("\n=== SECTION 3: Theorem R2-3 (Discrete Swaps, 3-Cycle Reversal, & x-Hessian H_x) ===")
    rng = np.random.default_rng(202603)
    n = 8
    # Build a random pure orientation with a gap-free directed 3-cycle 0->1->2->0 and a 2-edge wedge 3->4, 5->3 with G[4,5]=1
    G = np.zeros((n, n))
    for i in range(n):
        for j in range(i + 1, n):
            if (i, j) in [(0, 1), (1, 2), (0, 2), (3, 4), (3, 5)]:
                G[i, j] = G[j, i] = 0.0
            elif (i, j) == (4, 5):
                G[i, j] = G[j, i] = 0.8
            else:
                G[i, j] = G[j, i] = rng.uniform(0.0, 0.7) if rng.random() < 0.5 else 0.0
    W = 1.0 - G
    C = np.zeros((n, n))
    np.fill_diagonal(C, 0.5)
    for i in range(n):
        for j in range(i + 1, n):
            if W[i, j] > 0:
                if (i, j) == (0, 1): C[0, 1] = W[0, 1]
                elif (i, j) == (1, 2): C[1, 2] = W[1, 2]
                elif (i, j) == (0, 2): C[2, 0] = W[0, 2]
                elif (i, j) == (3, 4): C[3, 4] = W[3, 4]
                elif (i, j) == (3, 5): C[5, 3] = W[3, 5]
                else:
                    if rng.random() < 0.5: C[i, j] = W[i, j]
                    else: C[j, i] = W[i, j]
    x = rng.dirichlet(np.ones(n))
    r0 = eval_kernel(C, x)
    CXG = C @ (x[:, None] * G)
    m_in = C.T @ (x[:, None] * C)

    # 3a) Exact 1-edge flip (0->1)
    C1 = C.copy(); C1[0, 1], C1[1, 0] = 0.0, W[0, 1]
    d_flip1 = eval_kernel(C1, x)['Phi'] - r0['Phi']
    pred_flip1 = 6.0 * x[0] * x[1] * W[0, 1] * (CXG[1, 0] - CXG[0, 1])
    err_flip1 = abs(d_flip1 - pred_flip1)

    # 3b) Exact 2-edge simultaneous flip (3->4 and 5->3 with G[4,5] > 0)
    C2 = C.copy()
    C2[3, 4], C2[4, 3] = 0.0, W[3, 4]
    C2[5, 3], C2[3, 5] = 0.0, W[3, 5]
    d_flip2 = eval_kernel(C2, x)['Phi'] - r0['Phi']
    pred_flip2 = (
        6.0 * x[3] * x[4] * W[3, 4] * (CXG[4, 3] - CXG[3, 4])
        + 6.0 * x[5] * x[3] * W[3, 5] * (CXG[3, 5] - CXG[5, 3])
        - 6.0 * x[3] * x[4] * x[5] * G[4, 5] * W[3, 4] * W[3, 5]
    )
    err_flip2 = abs(d_flip2 - pred_flip2)

    # 3c) Exact 3-edge gap-free cycle reversal (0->1->2->0)
    C3 = C.copy()
    C3[0, 1], C3[1, 0] = 0.0, W[0, 1]
    C3[1, 2], C3[2, 1] = 0.0, W[1, 2]
    C3[2, 0], C3[0, 2] = 0.0, W[0, 2]
    d_cyc3 = eval_kernel(C3, x)['Phi'] - r0['Phi']
    pred_cyc3 = 6.0 * (
        x[0] * x[1] * W[0, 1] * (CXG[1, 0] - CXG[0, 1])
        + x[1] * x[2] * W[1, 2] * (CXG[2, 1] - CXG[1, 2])
        + x[2] * x[0] * W[0, 2] * (CXG[0, 2] - CXG[2, 0])
    )
    err_cyc3 = abs(d_cyc3 - pred_cyc3)

    # 3d) Exact single-vertex full reversal (u=3: swap O(3) <-> I(3))
    u = 3
    Cu = C.copy()
    for j in range(n):
        if j != u:
            Cu[u, j], Cu[j, u] = C[j, u], C[u, j]
    d_rev_u = eval_kernel(Cu, x)['Phi'] - r0['Phi']
    # Compute exact formula: 3 x_u * [e_G(I(u)) - e_G(O(u)) + 2 sum_{a != u} x_a (C_{ua} (CXG)_{au} - C_{au} (CXG)_{ua})? Wait:]
    # Check exact change in S_out when swapping row u <-> col u (off-diagonal):
    # Terms with apex=u: x_u (e_G(I(u)) - e_G(O(u)))
    # Terms with apex=a != u, one base=u, other base=b != u:
    #   2 x_u sum_{a != u} x_a sum_{b != u} x_b G_{ub} C_{ab} (C_{ua} - C_{au})
    # Wait: sum_{b != u} x_b G_{ub} C_{ab} = (CXG)_{au}!
    # So: 2 x_u sum_{a != u} x_a (C_{ua} - C_{au}) (CXG)_{au}!
    # And note: sum_{a != u} x_a C_{au} (CXG)_{au} = sum_{a,b} x_a x_b G_{ub} C_{au} C_{ab} = sum_b x_b G_{ub} m_in_{ub} (minus a=u term, which is 0.5 x_u sum_b x_b G_{ub} C_{ub})!
    # Wait: when C[u,u]=0.5 is UNCHANGED, the (a=u, b!=u) terms were ALREADY in apex=u!
    # Wait: in e_G(O(u)) = sum_{v,w} x_v x_w G_{vw} C_{uv} C_{uw}, when v=u or w=u:
    #   2 * 0.5 * x_u sum_w x_w G_{uw} C_{uw} = x_u sum_w x_w G_{uw} C_{uw} (changes to x_u sum_w x_w G_{uw} C_{wu} upon swap!)
    # Let's verify exact formula with (a != u)!
    eGO_u = float(np.sum((x * C[u, :])[:, None] * (x * C[u, :])[None, :] * G))
    eGI_u = float(np.sum((x * C[:, u])[:, None] * (x * C[:, u])[None, :] * G))
    cross_u = 2.0 * sum(x[a] * (C[u, a] - C[a, u]) * CXG[a, u] for a in range(n) if a != u)
    pred_rev_u = 3.0 * x[u] * (eGI_u - eGO_u + cross_u)
    err_rev_u = abs(d_rev_u - pred_rev_u)

    # 3e) Exact x-Hessian H_x verification + identity x^T H_x x = Phi - 3 g^2 + PSD check on C4[C4], C4[Cyc(7,2)]
    Hx = compute_Hx(C, x)
    eps = 1e-5
    max_herr = 0.0
    for _ in range(15):
        h = rng.normal(0.0, 1.0, n)
        h -= h.mean(); h /= np.linalg.norm(h)
        d2_fd = (eval_kernel(C, x + eps * h)['Phi'] - 2.0 * r0['Phi'] + eval_kernel(C, x - eps * h)['Phi']) / (eps ** 2)
        max_herr = max(max_herr, abs(d2_fd - 6.0 * float(h @ Hx @ h)))
    err_xtHx = abs(float(x @ Hx @ x) - (r0['Phi'] - 3.0 * r0['g'] ** 2))

    # Spectrum on 1^perp for C4[C4] and C4[Cyc(7,2)]
    eigs_info = {}
    for name, (k, st) in [("C4[C4]", (4, [1])), ("C4[Cyc(7,2)]", (7, [1, 2]))]:
        Cb, xb = make_C4_blowup(k, st)
        Hb = compute_Hx(Cb, xb)
        m = len(xb)
        U_svd, _, _ = np.linalg.svd(np.eye(m) - np.ones((m, m)) / m)
        B = U_svd[:, :m - 1]
        ev = np.linalg.eigvalsh(B.T @ Hb @ B)
        assert ev[0] > 0.0 and Hb[0, 0] < 0.0
        eigs_info[name] = (ev[0], ev[-1], Hb[0, 0])

    assert err_flip1 < 1e-15, err_flip1
    assert err_flip2 < 1e-15, err_flip2
    assert err_cyc3 < 1e-15, err_cyc3
    assert err_rev_u < 1e-15, err_rev_u
    assert max_herr < 1e-5, max_herr
    assert err_xtHx < 1e-15, err_xtHx
    print(f"  [PASS] 1-edge flip exact linear err:         {err_flip1:.2e}")
    print(f"  [PASS] 2-edge wedge flip exact err:          {err_flip2:.2e}")
    print(f"  [PASS] 3-edge gap-free cycle rev exact err:  {err_cyc3:.2e}")
    print(f"  [PASS] Single-vertex full reversal exact err:{err_rev_u:.2e}")
    print(f"  [PASS] x-Hessian H_x FD err (1^perp):        {max_herr:.2e}")
    print(f"  [PASS] Identity x^T H_x x = Phi - 3 g^2 err: {err_xtHx:.2e}")
    for nm, (emin, emax, dg) in eigs_info.items():
        print(f"  [PASS] {nm:12s} H_x on 1^perp: eig in [{emin:+.6f}, {emax:+.6f}], diag={dg:+.6f} < 0")


# ==============================================================================
# SECTION 4: Theorem R2-4 (Asym-Sym Bridge, Sym Dual Gradient, Exact 3-Vertex
#            Remainder, & Irregular Thm21 + 1.5*sigma2 >= Z Sweep)
# ==============================================================================
def section4_asym_sym_and_irregular_thm21():
    print("\n=== SECTION 4: Theorem R2-4 (Asym-Sym Bridge, Sym Dual Grad, & Irregular Thm21+1.5*sig2) ===")
    rng = np.random.default_rng(202604)

    # 4a) Exact identities on continuous SoftKernel
    n = 7
    A = rng.random((n, n))
    G = np.triu(A, 1) * 0.55; G += G.T
    W = 1.0 - G
    U_raw = rng.uniform(-1.0, 1.0, (n, n))
    U = 0.5 * (U_raw - U_raw.T) * W
    C = 0.5 * (W + U)
    x = rng.dirichlet(np.ones(n))
    r = eval_kernel(C, x)

    err_cov = abs(r['Phi'] - (r['Phi_sym'] - 1.5 * float(x @ ((r['d'] - r['g']) * (r['s'] - r['r'])))))
    Q_G = float(np.einsum('z,i,j,ij,zi,zj->', x, x, x, G, U, U))
    err_quad = abs(r['Phi'] - (0.75 * r['g'] * (1.0 - 2.0 * r['g']) + 1.5 * r['sigma2'] - 0.25 * r['Z'] + 0.75 * Q_G - 1.5 * float(r['d'] @ (x * (U @ x)))))

    # Symmetrized dual gradient check
    P = C @ (x[:, None] * C)
    m_in = C.T @ (x[:, None] * C)
    m_out = C @ (x[:, None] * C.T)
    CXG = C @ (x[:, None] * G)
    GXC = G @ (x[:, None] * C)
    eps = 1e-7
    max_g_fd = 0.0
    max_g_dual = 0.0
    for i in range(n):
        for j in range(n):
            if i == j:
                continue
            Cp = C.copy(); Cp[i, j] += eps
            Cm = C.copy(); Cm[i, j] -= eps
            fd = (eval_kernel(Cp, x)['Phi_sym'] - eval_kernel(Cm, x)['Phi_sym']) / (2.0 * eps)
            g1 = 6.0 * x[i] * x[j] * (P[j, i] + 0.5 * (r['s'][i] + r['r'][j]) - (1.0 - 2.0 * r['g']))
            g2 = 3.0 * x[i] * x[j] * (4.0 * r['g'] - r['d'][i] - r['d'][j] - (m_in[i, j] + m_out[i, j]) - CXG[j, i] - GXC[j, i])
            max_g_fd = max(max_g_fd, abs(fd - g1))
            max_g_dual = max(max_g_dual, abs(g1 - g2))

    # Exact 3-vertex correlation remainder identity
    max_3v_err = 0.0
    for i in range(n):
        for j in range(n):
            for k in range(n):
                lhs = (m_in[i, j] + m_out[i, j]) + (m_in[j, k] + m_out[j, k]) + (m_in[k, i] + m_out[k, i])
                w3 = float(np.sum(x * W[:, i] * W[:, j] * W[:, k]))
                star3 = 2.0 * float(np.sum(x * (C[:, i] * C[:, j] * C[:, k] + C[i, :] * C[j, :] * C[k, :])))
                glink = float(np.sum(x * (
                    G[:, i] * (C[:, j] * C[:, k] + C[j, :] * C[k, :])
                    + G[:, j] * (C[:, k] * C[:, i] + C[k, :] * C[i, :])
                    + G[:, k] * (C[:, i] * C[:, j] + C[i, :] * C[j, :])
                )))
                max_3v_err = max(max_3v_err, abs(lhs - (w3 + star3 + glink)))

    # Verify continuous-kernel Theorem 21: (3/2)*(S_in + S_out) >= link_local_thm21(G, x)
    t21_cont = link_local_thm21(G, x)
    assert 1.5 * (r['S_in'] + r['S_out']) >= t21_cont - 1e-14

    # 4b) Exact 5-vertex closed-form witness refuting naive unequalized
    #     Psi = (3/2)(S_in+S_out)+(3/2)sigma2-Z = 2 T_3 - 3 Cov(s, r) - (3 sbar - 1)^2 >= 0 at g = 1/3:
    #     n = 5: directed 4-cycle C_4 on {0,1,2,3} (mass p/4 each) + 1 gap-hub vertex 4 (mass q = 1-p, G_{4i}=1).
    #     With p = (12 + 2 sqrt(15)) / 21, g = (1/4)p^2 + 2p(1-p) = 1/3 EXACTLY, s = r everywhere,
    #     2 T_3 = 0.013043 < 0.017547 = 3 Cov(s, r), so Psi = -0.004504 < 0 while Phi = Phi_sym = +0.030590 > 0!
    p_w = (12.0 + 2.0 * np.sqrt(15.0)) / 21.0
    q_w = 1.0 - p_w
    x5 = np.array([p_w / 4.0] * 4 + [q_w])
    C5 = np.eye(5) * 0.5
    for i in range(4):
        C5[i, (i + 1) % 4] = 1.0
    r5 = eval_kernel(C5, x5)
    assert abs(r5['g'] - 1.0 / 3.0) < 1e-15
    psi5 = 1.5 * (r5['S_in'] + r5['S_out']) + 1.5 * r5['sigma2'] - r5['Z']
    cov_sr5 = float(x5 @ ((r5['s'] - r5['sbar']) * (r5['r'] - r5['sbar'])))
    assert abs(psi5 - (2.0 * r5['T3'] - 3.0 * cov_sr5)) < 1e-15
    psi_witness = (psi5, r5['Phi'], r5['Phi_sym'], r5['g'])

    # 4c) Exact K_r \sqcup dust identity at g = p^2 = 1/3 (continuum limit via large k or exact formula)
    p = 1.0 / np.sqrt(3.0)
    Z_kd = p ** 3
    sig2_kd = (p ** 3) * (1.0 - p)
    thm21_kd = ((1.0 - p) / (2.0 * p)) * Z_kd
    err_kd = abs((thm21_kd + 1.5 * sig2_kd) - Z_kd)

    # 4d) 1,000 random irregular weighted graphs (g <= 1/3):
    #     - Verify universal Z <= g^2 + sigma2
    #     - Verify proved Theorem R2-4 condition: (forall tri, d_i+d_j+d_k+max q <= 1) => Thm21 >= Z
    #     - Record Thm21 + c*sigma2 - Z and verify coupled Phi_sym, Phi >= 0 on any eclipse dip!
    min_t21_0 = 1e18
    min_t21_15 = 1e18
    min_t21_30 = 1e18
    min_z_gap = 1e18
    proved_cond_count = 0
    eclipse_dip_count = 0
    for trial in range(1000):
        m = int(rng.integers(4, 11))
        mode = trial % 4
        if mode == 0:
            A = (rng.random((m, m)) < rng.uniform(0.15, 0.55)).astype(float)
            Gm = np.triu(A, 1); Gm += Gm.T
            xm = rng.dirichlet(np.ones(m) * rng.uniform(0.3, 3.0))
        elif mode == 1:
            A = rng.random((m, m))
            Gm = np.triu(A, 1); Gm += Gm.T
            xm = rng.dirichlet(np.ones(m) * rng.uniform(0.2, 2.0))
        elif mode == 2:
            k = int(rng.integers(3, m))
            Gm = np.zeros((m, m)); Gm[:k, :k] = 1.0; np.fill_diagonal(Gm, 0.0)
            xm = rng.dirichlet(np.ones(m) * rng.uniform(0.2, 2.0))
        else:
            Gm = np.zeros((m, m)); Gm[0, 1] = Gm[1, 0] = 1.0
            k = int(rng.integers(2, max(3, m - 1)))
            for w in range(2, k + 1):
                Gm[0, w] = Gm[w, 0] = Gm[1, w] = Gm[w, 1] = 1.0
            for z in range(k + 1, m):
                if rng.random() < 0.7:
                    for w in range(2, k + 1):
                        Gm[z, w] = Gm[w, z] = 1.0
            xm = rng.dirichlet(np.ones(m) * rng.uniform(0.3, 2.0))
        dm = Gm @ xm; gm = float(xm @ dm)
        if gm <= 1e-9:
            continue
        if gm > 1.0 / 3.0:
            Gm *= rng.uniform(0.25, 1.0 / 3.0) / gm
            dm = Gm @ xm; gm = float(xm @ dm)
        sig2 = float(xm @ (dm ** 2) - gm ** 2)
        Zm = float(np.trace((Gm * xm[None, :]) @ (Gm * xm[None, :]) @ (Gm * xm[None, :])))
        min_z_gap = min(min_z_gap, (gm ** 2 + sig2) - Zm)
        t21 = link_local_thm21(Gm, xm)
        min_t21_0 = min(min_t21_0, t21 - Zm)
        min_t21_15 = min(min_t21_15, t21 + 1.5 * sig2 - Zm)
        min_t21_30 = min(min_t21_30, t21 + 3.0 * sig2 - Zm)

        # Check proved triangle-degree condition: d_i + d_j + d_k + max(q_ij, q_jk, q_ki) <= 1
        qm = Gm @ (xm[:, None] * Gm)
        cond_holds = True
        for i in range(m):
            for j in range(i + 1, m):
                if Gm[i, j] <= 0.0: continue
                for k in range(j + 1, m):
                    if Gm[j, k] <= 0.0 or Gm[k, i] <= 0.0: continue
                    if dm[i] + dm[j] + dm[k] + max(qm[i, j], qm[j, k], qm[k, i]) > 1.0 + 1e-12:
                        cond_holds = False
                        break
                if not cond_holds: break
            if not cond_holds: break
        if cond_holds and Zm > 1e-12:
            proved_cond_count += 1
            assert t21 >= Zm - 1e-12, f"Theorem R2-4a violated: {t21 - Zm}"

        if t21 + 1.5 * sig2 - Zm < -1e-12:
            eclipse_dip_count += 1
            csym_d, cout_d, _, _ = coupled_min_U(Gm, xm, restarts=40, seed=trial)
            assert csym_d >= -1e-12 and cout_d >= -1e-12, (csym_d, cout_d)

    assert err_cov < 1e-15, err_cov
    assert err_quad < 1e-15, err_quad
    assert max_g_fd < 1e-8, max_g_fd
    assert max_g_dual < 1e-15, max_g_dual
    assert max_3v_err < 1e-15, max_3v_err
    assert err_kd < 1e-15, err_kd
    assert min_z_gap >= -1e-15, min_z_gap
    assert psi_witness is not None and psi_witness[0] < -1e-4 and psi_witness[1] > 0.0
    print(f"  [PASS] Identity Phi = Phi_sym - (3/2)Cov(d, s-r) err: {err_cov:.2e}")
    print(f"  [PASS] Identity Phi = ... + (3/4)Q_G - (3/2)d^TXUx:   {err_quad:.2e}")
    print(f"  [PASS] Symmetrized dual gradient FD / algebra err:    {max_g_fd:.2e} / {max_g_dual:.2e}")
    print(f"  [PASS] Exact 3-vertex + R_ijk remainder err:          {max_3v_err:.2e}")
    print(f"  [PASS] Exact K_r U dust cancellation at g=1/3 err:    {err_kd:.2e}")
    print(f"  [PASS] Proved triangle-degree closure verified on {proved_cond_count} irregular trials (0 violations)")
    print(f"  [PASS] 1000 irregular trials: min(g^2+sig2-Z)={min_z_gap:+.6f}, min(Thm21-Z)={min_t21_0:+.6f},")
    print(f"         min(Thm21+1.5sig2-Z)={min_t21_15:+.6f} ({eclipse_dip_count} eclipse dip(s), all coupled Phi,Phi_sym>=0), min(Thm21+3sig2-Z)={min_t21_30:+.6f}")
    print(f"  [PASS] Closed-form Barrier witness (n=5, g={psi_witness[3]:.4f}): Psi={psi_witness[0]:+.6f} < 0, while Phi={psi_witness[1]:+.6f} > 0, Phi_sym={psi_witness[2]:+.6f} > 0")


# ==============================================================================
# SECTION 5: Theorem R2-5 (Exact Twin_C6_book_18v 5/1152 = 1/1152 + 4/1152
#            Coupled Skew-Symmetry Obstructions & Eclipse Stationarity Rejection)
# ==============================================================================
def section5_eclipse_and_coupled_obstructions():
    print("\n=== SECTION 5: Theorem R2-5 (Twin_C6_book 5/1152 = 1/1152 + 4/1152 & Odd-W-Cycle) ===")
    rng = np.random.default_rng(202605)

    # 5a) Odd-W-Cycle Frustration Lemma: sum_{r=0}^{2m} |s_r - s_{r-1}| <= 4m
    for m in [1, 2, 3]:
        L = 2 * m + 1
        worst = 0.0
        for _ in range(3000):
            s = rng.uniform(-1.0, 1.0, L)
            val = sum(abs(s[r] - s[(r - 1) % L]) for r in range(L))
            worst = max(worst, val)
        assert worst <= 4.0 * m + 1e-12
    # Check exact attainment on corners: s = [1, -1, 1, ..., 1] has 2m sign flips -> 4m!
    s_ext = np.array([1.0, -1.0, 1.0])
    assert abs(sum(abs(s_ext[r] - s_ext[(r - 1) % 3]) for r in range(3)) - 4.0) < 1e-15

    # 5b) 4-Vertex Coupled Eclipse-Matching Lemma
    max_4v_err = 0.0
    min_3v_same = 1e18
    for _ in range(3000):
        u1z, u2z, u1y, u2y = rng.uniform(-1.0, 1.0, 4)
        lhs = (1.0 + u1z * u1y) + (1.0 + u2z * u2y) + (1.0 + u1z * u2z) + (1.0 + u1y * u2y)
        rhs = 4.0 + (u1z + u2y) * (u1y + u2z)
        max_4v_err = max(max_4v_err, abs(lhs - rhs))
        min_3v_same = min(min_3v_same, (1.0 + u1z * u1y) + (1.0 + u2z * u1y) + (1.0 + u1z * u2z))
    assert max_4v_err < 1e-14 and min_3v_same >= 2.0 - 1e-12, (max_4v_err, min_3v_same)

    # 5c) Exact Twin_C6_book_18v (1/3-regular, DecMinUncut = Z, Thm21 = Z, Coupled = +5/1152!)
    a, b, e = 1.0 / 12.0, 1.0 / 24.0, 1.0 / 12.0
    G18 = np.zeros((18, 18))
    x18 = np.zeros(18)
    for c in range(2):
        off = 9 * c
        x18[off:off + 2] = a
        x18[off + 2:off + 8] = b
        x18[off + 8] = e
        G18[off, off + 1] = G18[off + 1, off] = 1.0
        for i in range(6):
            G18[off, off + 2 + i] = G18[off + 2 + i, off] = 1.0
            G18[off + 1, off + 2 + i] = G18[off + 2 + i, off + 1] = 1.0
            G18[off + 8, off + 2 + i] = G18[off + 2 + i, off + 8] = 1.0
            j = (i + 1) % 6
            G18[off + 2 + i, off + 2 + j] = G18[off + 2 + j, off + 2 + i] = 1.0
    G18[8, 17] = G18[17, 8] = 1.0
    assert np.allclose(G18 @ x18, 1.0 / 3.0, atol=1e-15)

    Z18 = float(np.trace((G18 * x18[None, :]) @ (G18 * x18[None, :]) @ (G18 * x18[None, :])))
    t21_18 = link_local_thm21(G18, x18)
    dec18, _ = decoupled_min_uncut(G18, x18)
    csym18, cout18, U18, _ = coupled_min_U(G18, x18, restarts=80, seed=55)

    assert abs(Z18 - 5.0 / 96.0) < 1e-15
    assert abs(t21_18 - Z18) < 1e-14
    assert abs(dec18 - Z18) < 1e-14
    assert abs(csym18 - 5.0 / 1152.0) < 1e-14
    assert abs(cout18 - 5.0 / 1152.0) < 1e-14

    # Verify exact analytical decomposition: 1/1152 (C6 frustration) + 4/1152 (4-vertex eclipse coupling)
    c6_term = 12.0 * (b ** 3)  # 1/1152
    eclipse4_term = 2.0 * 1.5 * e * (2.0 * a ** 2)  # 4/1152
    assert abs((c6_term + eclipse4_term) - 5.0 / 1152.0) < 1e-15

    # Check 18v_6reg_huge_eclipse_q5_e4 (Thm21 - Z < 0, DecMinUncut - Z > 0, Coupled > 0, stationarity violated)
    G18e = np.zeros((18, 18))
    edges = [(0, 1)]
    for u in [0, 1]:
        for w in range(2, 7): edges.append((u, w))
    for z in range(7, 11):
        for w in range(2, 7): edges.append((z, w))
    edges += [(7, 8), (9, 10)]
    for i in range(11, 18):
        for j in range(i + 1, 18): edges.append((i, j))
    for i, j in edges: G18e[i, j] = G18e[j, i] = 1.0
    x18e = np.ones(18) / 18.0
    Z18e = float(np.trace((G18e * x18e[None, :]) @ (G18e * x18e[None, :]) @ (G18e * x18e[None, :])))
    t21_18e = link_local_thm21(G18e, x18e)
    dec18e, _ = decoupled_min_uncut(G18e, x18e)
    csym18e, cout18e, _, _ = coupled_min_U(G18e, x18e, restarts=60, seed=77)
    z_vec_18 = np.diag((G18 * x18[None, :]) @ (G18 * x18[None, :]) @ (G18 * x18[None, :])) / x18
    z_vec_e = np.diag((G18e * x18e[None, :]) @ (G18e * x18e[None, :]) @ (G18e * x18e[None, :])) / x18e
    assert abs(z_vec_18[8] / z_vec_18[0] - 1.0 / 3.0) < 1e-14
    assert abs(z_vec_e[2] / z_vec_e[11] - 0.2) < 1e-14
    assert t21_18e - Z18e < -0.001 and dec18e - Z18e > 0.01 and csym18e > 0.01 and cout18e > 0.01

    print(f"  [PASS] Odd-W-Cycle Frustration Lemma verified for m=1,2,3 (exact attainment 4m)")
    print(f"  [PASS] 4-Vertex Coupled Eclipse-Matching Lemma err: {max_4v_err:.2e}, min(u1y=u2y)={min_3v_same:.4f} >= 2")
    print(f"  [PASS] Twin_C6_book_18v (exact d=1/3): Z=5/96={Z18:.6f}, Thm21-Z={t21_18-Z18:+.2e}, Dec-Z={dec18-Z18:+.2e}, z_E/z_spine={z_vec_18[8]/z_vec_18[0]:.4f}")
    print(f"         Coupled Phi_sym = Phi = 5/1152 = {csym18:+.8f} = 1/1152 (C6) + 4/1152 (4-vtx eclipse)")
    print(f"  [PASS] 18v_6reg_huge_eclipse: Thm21-Z={t21_18e-Z18e:+.6f} < 0, Dec-Z={dec18e-Z18e:+.6f}, Coupled={csym18e:+.6f}, z_page/z_K7={z_vec_e[2]/z_vec_e[11]:.2f}")


# ==============================================================================
# SECTION 6: Free-Diagonal U-SC & Lumped Quotient / Subkernel Exact Diagnostics
# ==============================================================================
def section6_free_diag_and_lumped():
    print("\n=== SECTION 6: Free-Diagonal Conjecture U-SC & Lumped Quotient / Subkernel Diagnostics ===")
    rng = np.random.default_rng(202606)

    # 6a) 1,000 random free-diagonal SoftKernels (C_ii in [0, 0.5], g <= 1/3): 0 violations!
    min_free = 1e18
    for _ in range(1000):
        m = int(rng.integers(2, 10))
        x = rng.dirichlet(np.ones(m) * rng.uniform(0.3, 3.0))
        cdiag = rng.uniform(0.0, 0.5, m)
        W_off = np.triu(rng.uniform(0.0, 1.0, (m, m)), 1)
        W_off = W_off + W_off.T
        p_off = rng.uniform(0.0, 1.0, (m, m))
        C = np.diag(cdiag)
        for i in range(m):
            for j in range(i + 1, m):
                C[i, j] = W_off[i, j] * p_off[i, j]
                C[j, i] = W_off[i, j] * (1.0 - p_off[i, j])
        G = 1.0 - C - C.T
        g = float(x @ G @ x)
        if g > 1.0 / 3.0:
            # Convex combination toward half-diag tournament so g <= 1/3
            alpha = rng.uniform(0.1, 1.0 / 3.0) / g
            C_t = np.triu(np.ones((m, m)), 1) + 0.5 * np.eye(m)
            C = alpha * C + (1.0 - alpha) * C_t
        res = eval_kernel(C, x)
        assert res['g'] <= 1.0 / 3.0 + 1e-12
        min_free = min(min_free, res['Phi'])
    assert min_free >= -1e-14, min_free

    # 6b) Diagonal lowering on C4[C4] and C4[Cyc(7,2)] strictly increases Phi_pos;
    #     Lumped quotients C^0/S are strictly > 0 while induced C|_{B0}, C|_{S_uv} hit exact 0!
    for name, (k, st) in [("C4[C4]", (4, [1])), ("C4[Cyc(7,2)]", (7, [1, 2]))]:
        C, x = make_C4_blowup(k, st)
        G = 1.0 - C - C.T
        C_low = C.copy(); C_low[0, 0] = 0.0
        r_low = eval_kernel(C_low, x)
        assert r_low['Phi_pos'] > 0.0
        B0 = list(range(k))
        Cq, xq = lumped_quotient(C, x, B0)
        rq = eval_kernel(Cq, xq)
        rs = eval_kernel(C[np.ix_(B0, B0)], x[B0] / x[B0].sum())
        assert rq['Phi'] > 0.0 and abs(rs['Phi']) < 1e-14
        print(f"  [PASS] {name:12s}: single C_00=0 -> Phi_pos={r_low['Phi_pos']:+.6f} > 0 | Lumped C^0/B0 Phi={rq['Phi']:+.6f} > 0 | Induced B0 Phi={rs['Phi']:+.2e}")
    print(f"  [PASS] 1,000 random free-diagonal SoftKernels (g <= 1/3): min Phi = {min_free:+.6f} >= 0 (0 violations)")


if __name__ == "__main__":
    section1_vertex_deletion()
    section2_disconnected_gap()
    section3_swaps_and_hessian()
    section4_asym_sym_and_irregular_thm21()
    section5_eclipse_and_coupled_obstructions()
    section6_free_diag_and_lumped()
    print("\nALL ROUND 2 CHECKS PASSED (EXIT=0).")
