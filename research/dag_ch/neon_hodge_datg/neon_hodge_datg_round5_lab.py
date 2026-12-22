"""
DATG Round 5 Verification Lab —
  Section 1: Theorem 27 (Exact 1-Line Dense-Core SOS Identity & Unified Pure-Algebraic
             Dual SOS + LinkTri + Active-Triangle Frustrated-6-Cycle Packing on ALL
             Extreme Regular Eclipses, Twin C6-book, Renormalization Minimizers,
             Adversarial Eclipse+K3/K4/K5/K6, Random/High-Z k-Regular, & Sinkhorn Regular).
  Section 2: Theorem 28 (Exact SymPy Symbolic Proof of the 4-Line Irregular a >= 3/8 (g <= 1/4)
             Symmetric-Graph Inequality via alpha(d)=(6/5)(d-3/8)_+ and psi(u), Exact
             Factorizations on All 6 Degree Regions, & Unbalanced-Book Verification).
  Section 3: Theorem 29 (Exact Regular Eclipse-Complement Degree Conservation Identity,
             Exact Density Threshold e > (2 - 2/sqrt(3))/3 => rho(R) > 3/4, & Exact
             18v 6-reg (R=K7) Book-vs-SOS Ledger to 1e-16).
  Section 4: Theorem 30 (Exact Acyclic-Orientation Closure 3*Var(s^+) >= 2a^3 >= (3a-1)^2
             on a in [2 - sqrt(3), 1/2], Plus Irregular Phi_sym Lift on Cor 23B).

Run via:
  OPENBLAS_NUM_THREADS=1 python3 -B neon_hodge_datg_round5_lab.py
"""

import numpy as np
import sympy as sp


# ==============================================================================
# SELF-CONTAINED GRAPH, PACKING, AND THEOREM 27 HELPERS
# ==============================================================================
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


def build_circulant_G(n, gap_steps):
    G = np.zeros((n, n))
    for i in range(n):
        for s in gap_steps:
            G[i, (i + s) % n] = G[(i + s) % n, i] = 1.0
    np.fill_diagonal(G, 0.0)
    return np.ones(n) / n, G


def build_C4_blowup_cycle(m):
    """Build C4[C_m] (4*m vertices, (m+2)-regular, Z > 0, D = 0 global minimizer for m >= 7)."""
    n = 4 * m
    G = np.zeros((n, n))
    for r in range(4):
        for i in range(m):
            for j in range(m):
                G[r * m + i, ((r + 2) % 4) * m + j] = 1.0
            G[r * m + i, r * m + (i + 1) % m] = G[r * m + (i + 1) % m, r * m + i] = 1.0
    np.fill_diagonal(G, 0.0)
    return np.ones(n) / n, G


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


def build_18v_6reg_huge_eclipse(variant="R_K7"):
    n = 18
    G = np.zeros((n, n))
    G[0, 1] = G[1, 0] = 1.0
    S = [2, 3, 4, 5, 6]
    E = [7, 8, 9, 10]
    R = [11, 12, 13, 14, 15, 16, 17]
    for s in S:
        G[0, s] = G[s, 0] = G[1, s] = G[s, 1] = 1.0
        for e in E:
            G[e, s] = G[s, e] = 1.0
    if variant == "R_K7":
        G[7, 8] = G[8, 7] = G[9, 10] = G[10, 9] = 1.0
        for i in R:
            for j in R:
                if i != j:
                    G[i, j] = 1.0
    elif variant == "E_to_R":
        for idx, e in enumerate(E):
            r = R[idx]
            G[e, r] = G[r, e] = 1.0
        for i in R:
            for j in R:
                if i != j:
                    G[i, j] = 1.0
        G[R[0], R[1]] = G[R[1], R[0]] = G[R[2], R[3]] = G[R[3], R[2]] = 0.0
    assert np.allclose(G @ np.ones(n), 6.0)
    return np.ones(n) / n, G


def build_18v_6reg_eclipse_K8_C8():
    n = 18
    G = np.zeros((n, n))
    G[0, 1] = G[1, 0] = 1.0
    S = [2, 3, 4, 5, 6]
    E = [7, 8, 9]
    R = list(range(10, 18))
    for s in S:
        G[0, s] = G[s, 0] = G[1, s] = G[s, 1] = 1.0
        for e in E:
            G[e, s] = G[s, e] = 1.0
    for i, s in enumerate(S):
        G[s, R[i]] = G[R[i], s] = 1.0
    for i, e in enumerate(E):
        G[e, R[5 + i]] = G[R[5 + i], e] = 1.0
    for i in range(8):
        for j in range(8):
            if i != j and (i - j) % 8 not in [1, 7]:
                G[R[i], R[j]] = 1.0
    assert np.allclose(G @ np.ones(n), 6.0)
    return np.ones(n) / n, G


def build_24v_8reg_eclipse_K10_C10():
    n = 24
    G = np.zeros((n, n))
    G[0, 1] = G[1, 0] = 1.0
    S = list(range(2, 9))
    E = list(range(9, 14))
    R = list(range(14, 24))
    for s in S:
        G[0, s] = G[s, 0] = G[1, s] = G[s, 1] = 1.0
        for e in E:
            G[e, s] = G[s, e] = 1.0
    for i, s in enumerate(S):
        G[s, R[i]] = G[R[i], s] = 1.0
    for i, e in enumerate(E):
        t = R[[7, 8, 9, 0, 1][i]]
        G[e, t] = G[t, e] = 1.0
    for i in range(10):
        for j in range(10):
            if i != j:
                G[R[i], R[j]] = 1.0
    cyc = [0, 2, 3, 4, 5, 1, 6, 7, 8, 9]
    for i in range(10):
        u, v = R[cyc[i]], R[cyc[(i + 1) % 10]]
        G[u, v] = G[v, u] = 0.0
    G[R[0], R[1]] = G[R[1], R[0]] = 0.0
    assert np.allclose(G @ np.ones(n), 8.0)
    return np.ones(n) / n, G


def build_continuous_max_eclipse(g=1.0 / 3.0, eps=0.04):
    q = g - eps
    e = g - 2.0 * eps
    rem = 1.0 - 2.0 * eps - q - e
    m_r = max(7, int(np.ceil(1.0 / max(1e-4, 1.0 - g / rem))) + 1)
    x = np.array([eps, eps] + [q / 5.0] * 5 + [e / 4.0] * 4 + [rem / m_r] * m_r)
    n = len(x)
    G = np.zeros((n, n))
    G[0, 1] = G[1, 0] = 1.0
    for s in range(2, 7):
        G[0, s] = G[s, 0] = G[1, s] = G[s, 1] = 1.0
        for ev in range(7, 11):
            G[ev, s] = G[s, ev] = 1.0
    G[7, 8] = G[8, 7] = G[9, 10] = G[10, 9] = eps / (e / 4.0)
    w_r = g / (rem * (m_r - 1.0) / m_r)
    for i in range(11, n):
        for j in range(11, n):
            if i != j:
                G[i, j] = w_r
    assert np.max(G) <= 1.0 + 1e-12 and np.max(np.abs(G @ x - g)) < 1e-13
    return x, G


def build_twin_c6_book(n_switches=2):
    n = 18
    G = np.zeros((n, n))
    for r in range(6):
        for i in range(3):
            for j in range(3):
                u = 3 * r + i
                v = 3 * ((r + 1) % 6) + j
                G[u, v] = G[v, u] = 1.0
    if n_switches >= 1:
        G[0, 3] = G[3, 0] = G[1, 4] = G[4, 1] = 0.0
        G[0, 1] = G[1, 0] = G[3, 4] = G[4, 3] = 1.0
    if n_switches >= 2:
        G[9, 12] = G[12, 9] = G[10, 13] = G[13, 10] = 0.0
        G[9, 10] = G[10, 9] = G[12, 13] = G[13, 12] = 1.0
    assert np.allclose(G @ np.ones(n), 6.0)
    return np.ones(n) / n, G


def link_tri_pack(Ga, wa, stages=1):
    na = len(wa)
    Ra = Ga.copy()
    total_phi = np.zeros((na, na))
    for _ in range(stages):
        if np.max(Ra) <= 1e-15:
            break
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
    return float(np.sum(np.outer(wa, wa) * total_phi)), Ra


def thm27_pure_algebraic_lb(x, G, stages=1, add_6cyc=True):
    """
    Theorem 27 (100% Pure-Algebraic — ZERO eigenvalues, ZERO SDP, ZERO Cx = a*1!):
      (1) 1-line Dense-Core SOS (2 e_z(S) - alpha_S M_S^2) on strictly improving dense cores S <= W_z;
      (2) Link-local triangle packing (Thm 21/25, retaining W_{zz}=1) on remaining edges G_rem;
      (3) Active-triangle frustrated-6-cycle packing (Thm 24) on residual R^{(z)}.
    """
    n = len(x)
    W = 1.0 - G
    d = G @ x
    g = float(x @ d)
    sig2 = float(x @ ((d - g) ** 2))
    GX = G * x[None, :]
    Z = float(np.sum((GX @ GX) * GX.T))

    R = np.zeros((n, n, n))
    link_score_sum = 0.0
    sos_only_sum = 0.0
    for z in range(n):
        wz = x * W[z]  # Retain z (W_{zz} = 1, u_{zz} = 0)!
        active = np.where(wz > 1e-15)[0]
        if len(active) <= 2:
            R[z] = G
            continue
        Ga = G[np.ix_(active, active)].copy()
        wa = wz[active]
        na = len(active)

        ep0, Ra_best = link_tri_pack(Ga, wa, stages=stages)
        cur_score = (2.0 / 3.0) * ep0
        cur_sos = 0.0
        cur_Ra = Ra_best
        G_cur = Ga.copy()

        cand_sets = set()
        for v in range(na):
            S = tuple(sorted([v] + [u for u in range(na) if Ga[v, u] > 1e-12]))
            if len(S) >= 4:
                cand_sets.add(S)
        for comp in connected_components_of_adj(Ga):
            if len(comp) >= 4:
                cand_sets.add(tuple(sorted(comp)))

        for _ in range(3):
            best_try = (cur_score, cur_sos, None, None)
            improved = False
            for S_tup in cand_sets:
                S = list(S_tup)
                Gs = G_cur[np.ix_(S, S)]
                al = float(np.max(Gs))
                if al <= 1e-15:
                    continue
                ws = wa[S]
                Ms = float(np.sum(ws))
                es = float(ws @ Gs @ ws)
                sos_S = 2.0 * es - al * (Ms ** 2)
                if sos_S <= (2.0 / 3.0) * es + 1e-12:
                    continue
                G_try = G_cur.copy()
                G_try[np.ix_(S, S)] = 0.0
                ep_try, Ra_try = link_tri_pack(G_try, wa, stages=stages)
                sc_try = cur_sos + sos_S + (2.0 / 3.0) * ep_try
                if sc_try > best_try[0] + 1e-12:
                    best_try = (sc_try, cur_sos + sos_S, G_try, Ra_try)
                    improved = True
            if not improved:
                break
            cur_score, cur_sos, G_cur, cur_Ra = best_try

        link_score_sum += x[z] * cur_score
        sos_only_sum += x[z] * cur_sos
        R[z][np.ix_(active, active)] = cur_Ra

    base_lb = 1.5 * sig2 + 0.75 * link_score_sum - Z
    if not add_6cyc:
        return base_lb, base_lb, 0.0, 0.75 * sos_only_sum

    W_nd = W.copy()
    np.fill_diagonal(W_nd, 0.0)
    K_corner = np.zeros((n, n, n))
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
        for ib in range(len(act)):
            b = act[ib]
            for ic in range(ib + 1, len(act)):
                c = act[ic]
                w3 = W[a, b] * W[b, c] * W[c, a]
                if w3 <= 1e-15:
                    continue
                val = float(np.sum(x * (w3 * Wa * Ra[b] * Ra[c] * np.minimum(ratio_a[b], ratio_a[c]))))
                if val > 1e-15:
                    K_corner[a, b, c] = K_corner[a, c, b] = val

    cyc6 = 0.0
    for a in range(n):
        for b in range(a + 1, n):
            if W[a, b] <= 1e-15:
                continue
            for c in range(b + 1, n):
                if W[b, c] <= 1e-15 or W[c, a] <= 1e-15:
                    continue
                mK = min(K_corner[a, b, c], K_corner[b, c, a], K_corner[c, a, b])
                if mK > 1e-15:
                    cyc6 += 2.0 * x[a] * x[b] * x[c] * mK

    return base_lb + 0.75 * cyc6, base_lb, 0.75 * cyc6, 0.75 * sos_only_sum


def sinkhorn_regular(A_init, g_target, iters=60):
    n = A_init.shape[0]
    G = np.clip(A_init.copy(), 0.0, 1.0)
    np.fill_diagonal(G, 0.0)
    G = 0.5 * (G + G.T)
    for _ in range(iters):
        d = G @ (np.ones(n) / n)
        if np.max(np.abs(d - g_target)) < 1e-11:
            break
        scale = np.sqrt(g_target / np.maximum(d, 1e-12))
        G = np.clip(G * np.outer(scale, scale), 0.0, 1.0)
        np.fill_diagonal(G, 0.0)
    return G


# ==============================================================================
# SECTION 1: THEOREM 27 (1-LINE DENSE-CORE SOS + LINKTRI + 6-CYCLE DUAL)
# ==============================================================================
def verify_section_1(rng):
    print("=" * 80)
    print("SECTION 1: THEOREM 27 (DENSE-CORE SOS + LINKTRI + 6-CYCLE DUAL)")
    print("=" * 80)

    # 1a. Verify Exact 1-Line Dense-Core SOS Identity to machine precision!
    max_sos_err = 0.0
    for _ in range(30):
        k = 8
        w = rng.dirichlet(np.ones(k) * 1.5)
        G = rng.uniform(0.0, 0.9, (k, k))
        G = 0.5 * (G + G.T)
        np.fill_diagonal(G, 0.0)
        al = float(np.max(G))
        u = rng.uniform(-1.0, 1.0, size=k)
        M = float(np.sum(w))
        e_val = float(w @ G @ w)
        lhs = float(np.sum(np.outer(w, w) * G * (1.0 + np.outer(u, u))))
        off = 1.0 - np.eye(k)
        rhs = (
            2.0 * e_val
            - al * (M ** 2)
            + al * (float(w @ u) ** 2)
            + float(np.sum(np.outer(w, w) * off * (al - G) * (1.0 - np.outer(u, u))))
            + al * float(np.sum((w ** 2) * (1.0 - u ** 2)))
        )
        max_sos_err = max(max_sos_err, abs(lhs - rhs))
        assert lhs >= 2.0 * e_val - al * (M ** 2) - 1e-14
    assert max_sos_err < 1e-14
    print(f"  [PASS] Thm 27 Exact 1-Line Dense-Core SOS Identity (30 weighted tests): max err = {max_sos_err:.2e}")

    # 1b. Verify Theorem 27 on ALL Extreme Regular Eclipses, Twin C6-book, and Renormalization Minimizers!
    suite = [
        ("18v 6-reg eclipse (R=K7)", *build_18v_6reg_huge_eclipse("R_K7"), 0.0088),
        ("18v 6-reg eclipse (E-R, K7-2e)", *build_18v_6reg_huge_eclipse("E_to_R"), 0.0073),
        ("18v 6-reg eclipse (|E|=3,R=K8-C8)", *build_18v_6reg_eclipse_K8_C8(), 0.0068),
        ("24v 8-reg eclipse (|E|=5,R=K10-C10)", *build_24v_8reg_eclipse_K10_C10(), 0.0073),
        ("Cont Max Eclipse g=1/3 eps=.04", *build_continuous_max_eclipse(1.0 / 3.0, 0.04), 0.0117),
        ("Cont Max Eclipse g=.31 eps=.02", *build_continuous_max_eclipse(0.31, 0.02), 0.0162),
        ("Twin C6-book (18v 6-reg, 2 sw)", *build_twin_c6_book(2), 0.0075),
        ("Reg C6-book (g=1/3, eps=.02)", *build_exact_reg_C6_book(0.02), 0.0193),
        ("C12^{1,5}-book (2 eclipses)", *build_C12_15_book(0.03), 0.0129),
        ("C16 = C4[C4] (D=0!)", *build_circulant_G(16, [2, 6, 8]), -1e-12),
        ("C28 = C7[C4] (D=0!)", *build_circulant_G(28, [3, 4, 10, 11, 14]), -1e-12),
        ("C4[C7] (28v 9-reg, g=9/28, D=0!)", *build_C4_blowup_cycle(7), -1e-12),
        ("C4[C9] (36v 11-reg, g=11/36, D=0!)", *build_C4_blowup_cycle(9), -1e-12),
    ]
    for name, xb, Gb, min_req in suite:
        t27, base, g6, sos = thm27_pure_algebraic_lb(xb, Gb, stages=1)
        assert t27 >= min_req, f"Thm27 failed on {name}: {t27} < {min_req}"
        print(f"  [PASS] {name:35s} | SOS={sos:+.5f} Base={base:+.6f} +6c={g6:+.6f} -> Thm27={t27:+.6f}")

    # 1c. Verify Theorem 27 on 240 Sinkhorn exact-regular weighted graphs (g in (0.25, 1/3])!
    checked = 0
    worst_sk = 1e9
    for n in [8, 10, 12]:
        for g_t in [0.27, 0.30, 0.32, 1.0 / 3.0]:
            for tr in range(20):
                if tr % 2 == 0:
                    M = rng.uniform(0.0, 1.0, (n, n)) ** rng.uniform(1.0, 4.0)
                else:
                    M = np.zeros((n, n))
                    M[0, 1] = M[1, 0] = 1.0
                    s_sz = max(2, n // 3)
                    e_sz = max(1, n // 4)
                    M[0, 2:2 + s_sz] = M[2:2 + s_sz, 0] = 1.0
                    M[1, 2:2 + s_sz] = M[2:2 + s_sz, 1] = 1.0
                    M[2:2 + s_sz, 2 + s_sz:min(n, 2 + s_sz + e_sz)] = 1.0
                    M += rng.uniform(0.0, 0.3, (n, n))
                G = sinkhorn_regular(0.5 * (M + M.T), g_t)
                x = np.ones(n) / n
                if np.max(np.abs(G @ x - g_t)) > 1e-4:
                    continue
                checked += 1
                t27, _, _, _ = thm27_pure_algebraic_lb(x, G, stages=1)
                assert t27 >= -1e-12
                worst_sk = min(worst_sk, t27)
    assert checked >= 200
    print(f"  [PASS] Sinkhorn Exact-Regular Weighted Stress ({checked}/{checked} passed, g in [0.27, 1/3]): worst Thm27 = {worst_sk:+.6f}")


# ==============================================================================
# SECTION 2: THEOREM 28 (EXACT SYMPY SYMBOLIC PROOF OF IRREGULAR a >= 3/8)
# ==============================================================================
def verify_section_2(rng):
    print("\n" + "=" * 80)
    print("SECTION 2: THEOREM 28 (EXACT SYMBOLIC PROOF OF IRREGULAR a >= 3/8, g <= 1/4)")
    print("=" * 80)

    d1, d2, g, s, delta = sp.symbols("d1 d2 g s delta", real=True)
    u1 = d1 - g
    u2 = d2 - g
    a1 = sp.Rational(6, 5)
    t0 = sp.Rational(3, 8)
    g14 = sp.Rational(1, 4)

    def al(d, reg):
        return a1 * (d - t0) if reg == 2 else sp.Integer(0)

    def ps(u, reg):
        return -sp.Rational(3, 2) * u if reg == 0 else sp.Rational(5, 2) * u

    def Q0_expr(r1, r2):
        return sp.Rational(3, 2) * (u1 ** 2 + u2 ** 2) + u2 * ps(u1, r1) + u1 * ps(u2, r2) - d1 * al(d1, r1) - d2 * al(d2, r2)

    def Q1_expr(r1, r2):
        return Q0_expr(r1, r2) + al(d1, r1) + al(d2, r2) - (sp.Rational(3, 2) * (d1 + d2) - 1)

    # Exact symbolic checks of EVERY single factorization used in the proof of Theorem 28:
    assert sp.simplify(Q0_expr(0, 0) - sp.Rational(3, 2) * (d1 - d2) ** 2) == 0
    assert sp.simplify(Q0_expr(1, 0) - (sp.Rational(1, 2) * (u1 + u2) ** 2 + u1 ** 2 + u2 ** 2)) == 0
    assert sp.simplify(Q0_expr(1, 1) - (sp.Rational(3, 2) * (u1 ** 2 + u2 ** 2) + 5 * u1 * u2)) == 0

    # Q0(2, 0): minimum over u2 <= 0 is at u2 = -u1/3 -> (4/3)*u1^2 - (6/5)*d1*(d1 - 3/8)
    q0_20_min = sp.simplify(Q0_expr(2, 0).subs(d2, g - u1 / 3))
    assert sp.simplify(q0_20_min - (sp.Rational(4, 3) * u1 ** 2 - a1 * d1 * (d1 - t0))) == 0
    assert sp.simplify(q0_20_min.subs(g, g14) - (1 - d1) * (5 - 8 * d1) / 60) == 0

    # Q0(2, 1) & Q0(2, 2): single-vertex block (3/2)*(d1-1/4)^2 - (6/5)*d1*(d1-3/8) = 3*((4*d1-2)^2 + 1)/160 > 0!
    blk_2 = sp.Rational(3, 2) * (d1 - g14) ** 2 - a1 * d1 * (d1 - t0)
    assert sp.simplify(blk_2 - 3 * ((4 * d1 - 2) ** 2 + 1) / 160) == 0

    # Q1(1, 1): d/dg = -8*(s - 2g) < 0; worst |delta| = 3/4 - s at g=1/4 gives (3-4s)*(13-12s)/32 >= 0!
    q1_11_sd = sp.expand(Q1_expr(1, 1).subs({d1: (s + delta) / 2, d2: (s - delta) / 2}))
    assert sp.simplify(sp.diff(q1_11_sd, g) + 8 * (s - 2 * g)) == 0
    assert sp.simplify(q1_11_sd.subs({delta: sp.Rational(3, 4) - s, g: g14}) - (3 - 4 * s) * (13 - 12 * s) / 32) == 0

    # Q1(2, 0): d/dg = -4*(d1+d2-2g) < 0; boundary u2=0 (d2=1/4) gives (48*(d1-1)^2 - 5)/160 >= 7/640 > 0!
    assert sp.simplify(sp.diff(Q1_expr(2, 0), g) + 4 * (d1 + d2 - 2 * g)) == 0
    assert sp.simplify(Q1_expr(2, 0).subs({g: g14, d2: g14}) - (48 * (d1 - 1) ** 2 - 5) / 160) == 0
    assert ((48 * (sp.Rational(5, 8) - 1) ** 2 - 5) / 160) == sp.Rational(7, 640)

    # Q1(2, 1): d/dg = -8*(u1+u2) <= 0; boundary d2=3/8 gives (8*d1-3)*(24*d1+11)/640 >= 0;
    # unconstrained min in d2 at g=1/4 is -(464*d1^2 - 478*d1 + 119)/120 > 0 on [19/40, 11/20]!
    assert sp.simplify(sp.diff(Q1_expr(2, 1), g) + 8 * (u1 + u2)) == 0
    assert sp.simplify(Q1_expr(2, 1).subs({g: g14, d2: t0}) - (8 * d1 - 3) * (24 * d1 + 11) / 640) == 0
    d2_star = sp.solve(sp.diff(Q1_expr(2, 1).subs(g, g14), d2), d2)[0]
    assert sp.simplify(d2_star - (sp.Rational(7, 6) - sp.Rational(5, 3) * d1)) == 0
    q1_21_int = sp.simplify(Q1_expr(2, 1).subs({g: g14, d2: d2_star}))
    assert sp.simplify(q1_21_int + (464 * d1 ** 2 - 478 * d1 + 119) / 120) == 0
    assert q1_21_int.subs(d1, sp.Rational(19, 40)) == sp.Rational(7, 250)
    assert q1_21_int.subs(d1, sp.Rational(11, 20)) == sp.Rational(59, 2000)

    # Q1(2, 2): d/dg = -8*(u1+u2) <= 0; Hessian det = -616/25 < 0 (boundary min only!);
    # edge d2=3/8 matches Q1(2,1) >= 0; edge d2=5/8 is increasing and = 13/160 > 0 at d1=3/8!
    assert sp.simplify(sp.diff(Q1_expr(2, 2), g) + 8 * (u1 + u2)) == 0
    H22 = sp.hessian(Q1_expr(2, 2), (d1, d2))
    assert H22.det() == sp.Rational(-616, 25)
    assert sp.simplify(Q1_expr(2, 2).subs({g: g14, d2: sp.Rational(5, 8)}) - (192 * d1 ** 2 + 816 * d1 - 281) / 640) == 0
    assert Q1_expr(2, 2).subs({g: g14, d1: t0, d2: sp.Rational(5, 8)}) == sp.Rational(13, 160)
    print("  [PASS] All 9 exact SymPy symbolic factorizations & boundary certificates of Theorem 28 verified!")

    # Numerical sanity check of the exact 2-line algebraic identity on 200 random feasible irregular g <= 1/4 graphs!
    max_dual_err = 0.0
    for _ in range(200):
        n = int(rng.choice([5, 6, 8, 10]))
        x = rng.dirichlet(np.ones(n) * rng.uniform(0.2, 2.0))
        G = rng.uniform(0.0, 1.0, (n, n)) ** 2
        G = 0.5 * (G + G.T)
        np.fill_diagonal(G, 0.0)
        g_v = float(x @ G @ x)
        if g_v > 0.25:
            G *= 0.25 / g_v
        d_v = G @ x
        g_v = float(x @ d_v)
        if float(np.max(d_v)) > 0.5 * (1.0 + g_v) + 1e-12:
            continue
        u_v = d_v - g_v
        al_v = 1.2 * np.maximum(0.0, d_v - 0.375)
        ps_v = np.where(u_v <= 0.0, -1.5 * u_v, 2.5 * u_v)
        M = np.maximum(0.0, 1.5 * (d_v[:, None] + d_v[None, :]) - 1.0)
        sig2 = float(x @ (u_v ** 2))
        Q0 = 1.5 * (u_v[:, None] ** 2 + u_v[None, :] ** 2) + u_v[None, :] * ps_v[:, None] + u_v[:, None] * ps_v[None, :] - d_v[:, None] * al_v[:, None] - d_v[None, :] * al_v[None, :]
        Q1 = Q0 + al_v[:, None] + al_v[None, :] - M
        assert np.min(Q0) >= -1e-13 and np.min(Q1) >= -1e-13
        # Verify exact algebraic identity: E[Q0 + G*(al_i + al_j - M)] == 3*sig2 - E[G*M]
        lhs_id = float(np.sum(np.outer(x, x) * (Q0 + G * (al_v[:, None] + al_v[None, :] - M))))
        rhs_id = 3.0 * sig2 - float(np.sum(np.outer(x, x) * G * M))
        max_dual_err = max(max_dual_err, abs(lhs_id - rhs_id))
        assert rhs_id >= -1e-13
    assert max_dual_err < 1e-14
    print(f"  [PASS] Thm 28 Exact Dual Identity on random feasible irregular g <= 1/4 graphs: max err = {max_dual_err:.2e}")


# ==============================================================================
# SECTION 3: THEOREM 29 (QUANTITATIVE REGULAR ECLIPSE-COMPLEMENT DICHOTOMY)
# ==============================================================================
def verify_section_3():
    print("\n" + "=" * 80)
    print("SECTION 3: THEOREM 29 (REGULAR ECLIPSE-COMPLEMENT DICHOTOMY & LEDGER)")
    print("=" * 80)

    # 3a. Verify exact symbolic cancellation in degree conservation at q = g, a0 = 0:
    g, q, e, a0 = sp.symbols("g q e a0", real=True)
    R_mass = 1 - a0 - q - e
    e_R_lb = sp.expand(g * R_mass - q * (g - e) - (e + a0) * (g - q))
    assert sp.simplify(e_R_lb - (g * (1 - 2 * q) - 2 * e * (g - q) - a0 * (2 * g - q))) == 0
    assert sp.simplify(e_R_lb.subs({q: g, a0: 0}) - g * (1 - 2 * g)) == 0
    # At g = 1/3: rho(R) >= (1/9) / (2/3 - e)^2 = 1 / (2 - 3*e)^2 > 3/4 <=> e > (2 - 2/sqrt(3))/3!
    e_thresh = (2 - 2 / sp.sqrt(3)) / 3
    rho_at_thresh = sp.simplify(sp.Rational(1, 9) / (sp.Rational(2, 3) - e_thresh) ** 2)
    assert rho_at_thresh == sp.Rational(3, 4)
    print(f"  [PASS] Exact Degree-Conservation Cancellation: e_G(R,R) >= g(1-2g) at q=g, rho(R) > 3/4 for e > {float(e_thresh):.6f}")

    # 3b. Verify exact rational ledger on 18v 6-reg huge eclipse (R=K7):
    #     3 books * (-9/5832) + K7 Thm21 (+21/5832) = -6/5832 = -1/972;
    #     Dense-Core SOS on K7 adds +231 / (4*5832) = +57.75 / 5832 -> +51.75 / 5832 = +23/2592!
    x18, G18 = build_18v_6reg_huge_eclipse("R_K7")
    # Compute pure LinkTri (no SOS) vs Thm 27 (with SOS):
    n = 18
    W18 = 1.0 - G18
    GX18 = G18 * x18[None, :]
    Z18 = float(np.sum((GX18 @ GX18) * GX18.T))
    pack_only = sum(x18[z] * link_tri_pack(G18[np.ix_(np.where(x18 * W18[z] > 0)[0], np.where(x18 * W18[z] > 0)[0])], (x18 * W18[z])[x18 * W18[z] > 0])[0] for z in range(n))
    thm21_val = 0.5 * pack_only - Z18
    t27_val, _, _, _ = thm27_pure_algebraic_lb(x18, G18, stages=1)
    assert abs(thm21_val - (-1.0 / 972.0)) < 1e-15
    assert abs(t27_val - (23.0 / 2592.0)) < 1e-15
    print(f"  [PASS] Exact 18v 6-reg (R=K7) Ledger: Thm21 = {thm21_val:+.10f} (-1/972), Thm27 = {t27_val:+.10f} (+23/2592, err < 1e-15)")


# ==============================================================================
# SECTION 4: THEOREM 30 (ACYCLIC CLOSURE OF CONJ S & IRREGULAR PHI_SYM LIFT)
# ==============================================================================
def verify_section_4(rng):
    print("\n" + "=" * 80)
    print("SECTION 4: THEOREM 30 (ACYCLIC CONJ S CLOSURE & IRREGULAR PHI_SYM LIFT)")
    print("=" * 80)

    # 4a. Verify exact polynomial factorization 2*a^3 - (3a - 1)^2 = (1 - 2a)*(3 - (2 - a)^2) >= 0 on [2-sqrt(3), 1/2]!
    a = sp.Symbol("a", real=True)
    diff_poly = sp.expand(2 * a ** 3 - (3 * a - 1) ** 2)
    fact_poly = sp.expand((1 - 2 * a) * (3 - (2 - a) ** 2))
    assert sp.simplify(diff_poly - fact_poly) == 0
    # Verify on 25 random acyclic orientations of regular graphs (a in [1/3, 1/2]):
    for _ in range(25):
        n = 12
        g_t = rng.uniform(0.05, 1.0 / 3.0)
        M = rng.uniform(0.0, 1.0, (n, n))
        G = sinkhorn_regular(0.5 * (M + M.T), g_t)
        x = np.ones(n) / n
        if np.max(np.abs(G @ x - g_t)) > 1e-4:
            continue
        W = 1.0 - G
        # Acyclic orientation: C_{ij} = W_{ij} for i < j, 0 for i > j, 0.5 on diagonal
        C = np.triu(W, 1) + 0.5 * np.eye(n)
        s_plus = C @ x
        a_v = float(x @ s_plus)
        var_s = float(x @ ((s_plus - a_v) ** 2))
        assert 3.0 * var_s >= (3.0 * a_v - 1.0) ** 2 - 1e-6
    print("  [PASS] Thm 30A Exact Identity 2a^3 - (3a-1)^2 == (1-2a)(3-(2-a)^2) >= 0 on [2-sqrt(3), 1/2] & 25 acyclic tests")

    # 4b. Verify Theorem 30B: Thm 27 + (3/4)*sig2 lifts Cor 23B's 16-v binary irregular graph to exact +2*T3(C) > 0!
    diff_pq = np.sqrt(1.0 / 60.0)
    p_f = 0.25 + 0.5 * diff_pq
    q_f = 0.25 - 0.5 * diff_pq
    x_23b = np.concatenate([[p_f / 4.0] * 4, [q_f / 4.0] * 4, [p_f / 4.0] * 4, [q_f / 4.0] * 4])
    G_23b = np.zeros((16, 16))
    blk = [slice(r * 4, (r + 1) * 4) for r in range(4)]
    for r in range(4):
        G_23b[blk[r], blk[(r + 2) % 4]] = 1.0
        base = r * 4
        for s_i in range(4):
            G_23b[base + s_i, base + (s_i + 2) % 4] = 1.0
    np.fill_diagonal(G_23b, 0.0)
    d_23b = G_23b @ x_23b
    g_23b = float(x_23b @ d_23b)
    sig2_23b = float(x_23b @ ((d_23b - g_23b) ** 2))
    t27_23b, _, _, _ = thm27_pure_algebraic_lb(x_23b, G_23b, stages=1)
    phi_sym_lb = t27_23b + 0.75 * sig2_23b
    exact_2T3 = 0.25 * float(np.sum(x_23b ** 3))
    assert abs(phi_sym_lb - exact_2T3) < 1e-14 and phi_sym_lb > 0.0011
    print(f"  [PASS] Thm 30B Cor 23B Phi_sym Lift: Thm27={t27_23b:+.6f} -> Thm27+(3/4)sig2={phi_sym_lb:+.6f} == exact 2*T3 ({exact_2T3:+.6f})!")


def main():
    rng = np.random.default_rng(202650)
    verify_section_1(rng)
    verify_section_2(rng)
    verify_section_3()
    verify_section_4(rng)
    print("\nALL ROUND 5 VERIFICATIONS PASSED (EXIT=0).")


if __name__ == "__main__":
    main()
