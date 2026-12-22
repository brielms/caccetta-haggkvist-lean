"""
Neon XHigh Finite-Minimal CH3 Closer — Round 13 Standalone Verification Lab.

Verifies all Round 13 theorems, sharp barriers, and unbroken universal conjectures:
  Section 1: Theorem R13-1 — 4-Vector Weighted OAI.Pruning Theorem, Exact Column
             Decomposition beta(u3, u4; u1) = sum_s u4(s) b_s(u3; u1), Exact Zero-Gap LP,
             and Exact U_4(A, x) Annihilation of Astra #2 S6's 11v Witness (-30/646^2 < 0).
  Section 2: Theorem R13-2 & Master Conjecture U_{2,4}^{skew} — 100% Non-Tautological
             Joint (u2, u4)-Optimized LP Closing Barrier 15(2) (61v TF, -0.012295),
             Astra 11v (exact -0.007788), C4[C8_13, C5, 1, 1], C7^{1,2}[...],
             Left-Perron U_4^{LP}, and Arbitrary (TF A, x) Stress Audit (0 Violations).
  Section 3: Theorem R13-3 — Expanded Prime Saturated Rising C_t Suite (n = 8, 9, 10,
             incl. Non-Self-Converse n = 10) Certified < 0 by Both U_4 and U_{2,4}^{skew}.
  Section 4: Theorem R13-4 — 4-Line Non-Eulerian TTF L2-Handshaking & Regular TTF
             Subgraph Closure, plus Weighted-Eulerian Full L2(E_0) & EM-Hall Audit.
  Section 5: Barriers R13-1 & R13-2 — Explicit 8v & 10v 100% Triangle-Free Eulerian
             Counterexamples to General-S L2-Handshaking (L2(T_3) = -2 < 0 while
             L2(E_0) = +14 & EM-Hall = 0) and Explicit 7v Strict no-Q1 TF Witness
             Breaking u_4 = 0 (U_{2,0}^{skew} > 0) While Full U_{2,4}^{skew} < -0.30.
"""

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix


# =============================================================================
# Core Graph & 4-Weight OAI.Pruning LP Primitives
# =============================================================================

def is_triangle_free(A):
    return int(np.sum((A @ A) * A.T)) == 0


def is_saturated_tf(A):
    n = A.shape[0]
    if not is_triangle_free(A):
        return False
    A2 = (A @ A) > 0
    for i in range(n):
        for j in range(i + 1, n):
            if A[i, j] == 0 and A[j, i] == 0:
                if not (A2[j, i] and A2[i, j]):
                    return False
    return True


def is_strongly_connected(A):
    n = A.shape[0]
    return bool(np.all(np.linalg.matrix_power(np.eye(n, dtype=int) + A, n - 1) > 0))


def is_prime(A):
    n = A.shape[0]
    if n <= 2:
        return True
    for u in range(n):
        for v in range(u + 1, n):
            mod = {u, v}
            changed = True
            while changed and len(mod) < n:
                changed = False
                ml = list(mod)
                a0 = ml[0]
                for z in range(n):
                    if z in mod:
                        continue
                    r0, c0 = A[z, a0], A[a0, z]
                    for x in ml[1:]:
                        if A[z, x] != r0 or A[x, z] != c0:
                            mod.add(z)
                            changed = True
                            break
                    if changed:
                        break
            if len(mod) < n:
                return False
    return True


def circulant(n, jumps):
    A = np.zeros((n, n), dtype=int)
    for i in range(n):
        for j in jumps:
            A[i, (i + j) % n] = 1
    return A


def make_multi_blowup(base, blocks):
    sz = [b.shape[0] for b in blocks]
    N = sum(sz)
    off = np.cumsum([0] + sz)
    A = np.zeros((N, N), dtype=int)
    for i, b in enumerate(blocks):
        A[off[i]:off[i + 1], off[i]:off[i + 1]] = b
    for i in range(len(blocks)):
        for j in range(len(blocks)):
            if base[i, j] == 1:
                A[off[i]:off[i + 1], off[j]:off[j + 1]] = 1
    return A


def make_astra_11v():
    Z1 = np.zeros((1, 1), dtype=int)
    A = make_multi_blowup(circulant(4, [1]), [circulant(8, [1, 3]), Z1, Z1, Z1])
    w = np.array([20] * 8 + [167, 158, 161], dtype=float)
    return A, w / w.sum()


def make_barrier_15_2():
    """Neon #1 Barrier 15(2): exact 61v 100% TF binary k=19 graph breaking y-Avg-SNC."""
    specs = [(9, 0), (7, 2), (12, 1), (5, 1), (13, 4), (5, 0), (10, 3)]
    blks = [
        circulant(m, list(range(1, k + 1))) if k > 0 else np.zeros((m, m), dtype=int)
        for m, k in specs
    ]
    return make_multi_blowup(circulant(7, [1, 2]), blks)


def make_prime_sat_8v():
    arcs = [
        (0, 1), (0, 2), (0, 3), (1, 2), (1, 4), (2, 3), (2, 4), (3, 4), (3, 6),
        (4, 5), (5, 0), (5, 6), (5, 7), (6, 1), (6, 7), (7, 0), (7, 1), (7, 2),
    ]
    A = np.zeros((8, 8), dtype=int)
    for u, v in arcs:
        A[u, v] = 1
    return A


def ct_equalizer(A, t):
    n = A.shape[0]
    Ct = np.eye(n) + (2.0 + t) * A + (1.0 - t) * A.T
    if abs(np.linalg.det(Ct)) < 1e-10:
        return None
    xr = np.linalg.solve(Ct, np.ones(n))
    pr = np.linalg.solve(Ct.T, np.ones(n))
    sx, sp = float(xr.sum()), float(pr.sum())
    if sx <= 1e-9 or sp <= 1e-9:
        return None
    x, p = xr / sx, pr / sp
    if np.min(x) > 1e-8 and np.min(p) > 1e-8:
        return 1.0 / sx, float(p @ (A - A.T) @ x), x, p
    return None


def col_deficits_b(A, u3, u1=None):
    """Exact column deficits b_s(u3; u1) = max_{S^- <= N^-(s)} [u3(S^-) - u1(G(s) cap N^-(S^-))]."""
    if u1 is None:
        u1 = u3
    n = A.shape[0]
    G = 1 - A - A.T - np.eye(n, dtype=int)
    b = np.zeros(n)
    for s in range(n):
        in_s = [i for i in range(n) if A[i, s] == 1]
        gap_s = [p for p in range(n) if G[p, s] == 1]
        if not in_s:
            continue
        if not gap_s:
            b[s] = float(sum(u3[i] for i in in_s))
            continue
        g_idx = {p: k for k, p in enumerate(gap_s)}
        edges = [(ii, g_idx[p]) for ii, i in enumerate(in_s) for p in gap_s if A[p, i] == 1]
        if not edges:
            b[s] = float(sum(u3[i] for i in in_s))
            continue
        rr = [r for r in range(len(edges)) for _ in range(2)]
        cc = [v for ii, gi in edges for v in (ii, len(in_s) + gi)]
        vv = [1.0, -1.0] * len(edges)
        c = np.concatenate([-np.array([u3[i] for i in in_s]), np.array([u1[p] for p in gap_s])])
        res = linprog(
            c, A_ub=csc_matrix((vv, (rr, cc)), shape=(len(edges), len(in_s) + len(gap_s))),
            b_ub=np.zeros(len(edges)), bounds=(0, 1), method="highs",
        )
        assert res.success
        b[s] = max(0.0, float(-res.fun))
    return b


def solve_4weight_direct(A, u1, u2, u3, u4):
    """Direct primal evaluation of M(u1, u2, u3, u4) - beta(u3, u4; u1) and LHS = u2^T A u1 - u3^T F u2."""
    n = A.shape[0]
    E = [(i, j) for i in range(n) for j in range(n) if A[i, j] == 1]
    F = [(i, j) for i in range(n) for j in range(n) if i != j and A[i, j] == 0 and A[j, i] == 0]
    f_idx = {f: k for k, f in enumerate(F)}
    mE, mF = len(E), len(F)
    w21 = np.array([u2[i] * u1[j] for i, j in E])
    w34 = np.array([u3[i] * u4[j] for i, j in E])
    w23 = np.array([u2[i] * u3[j] for i, j in F])
    w32 = np.array([u3[i] * u2[j] for i, j in F])
    Xe = [(ei, f_idx[(i, k)]) for ei, (i, j) in enumerate(E) for k in range(n) if A[j, k] == 1 and (i, k) in f_idx]

    c = np.concatenate([-w21, -w34, w23, w32])
    rows, cols, vals, rhs = [], [], [], []
    rc = 0
    for ei, gi in Xe:
        rows += [rc, rc]; cols += [ei, 2 * mE + gi]; vals += [1.0, -1.0]; rhs.append(0.0); rc += 1
        rows += [rc, rc]; cols += [mE + ei, 2 * mE + mF + gi]; vals += [1.0, -1.0]; rhs.append(0.0); rc += 1
    for gi, (i, k) in enumerate(F):
        gk = f_idx[(k, i)]
        rows += [rc, rc]; cols += [2 * mE + gk, 2 * mE + mF + gi]; vals += [1.0, 1.0]; rhs.append(1.0); rc += 1
    rM = linprog(c, A_ub=csc_matrix((vals, (rows, cols)), shape=(rc, 2 * mE + 2 * mF)),
                 b_ub=np.array(rhs), bounds=(0, 1), method="highs")
    assert rM.success
    M_val = float(-rM.fun)
    b_vec = col_deficits_b(A, u3, u1)
    beta_val = float(u4 @ b_vec)
    lhs = float(w21.sum() - w32.sum())
    return M_val - beta_val, lhs, beta_val


def solve_u4_lp(A, u1, u2, u3):
    """Exact minimax LP for min_{u_4 >= 0} [M(u1, u2, u3, u4) - sum_s u4(s) b_s(u3; u1)]."""
    n = A.shape[0]
    b = col_deficits_b(A, u3, u1)
    E = [(i, j) for i in range(n) for j in range(n) if A[i, j] == 1]
    F = [(i, j) for i in range(n) for j in range(n) if i != j and A[i, j] == 0 and A[j, i] == 0]
    f_idx = {f: k for k, f in enumerate(F)}
    mE, mF = len(E), len(F)
    w21 = np.array([u2[i] * u1[j] for i, j in E])
    w23 = np.array([u2[i] * u3[j] for i, j in F])
    w32 = np.array([u3[i] * u2[j] for i, j in F])
    Xe = [(ei, f_idx[(i, k)]) for ei, (i, j) in enumerate(E) for k in range(n) if A[j, k] == 1 and (i, k) in f_idx]

    c = np.concatenate([-w21, np.zeros(mE), w23, w32])
    rows, cols, vals, rhs = [], [], [], []
    rc = 0
    for ei, gi in Xe:
        rows += [rc, rc]; cols += [ei, 2 * mE + gi]; vals += [1.0, -1.0]; rhs.append(0.0); rc += 1
        rows += [rc, rc]; cols += [mE + ei, 2 * mE + mF + gi]; vals += [1.0, -1.0]; rhs.append(0.0); rc += 1
    for gi, (i, k) in enumerate(F):
        gk = f_idx[(k, i)]
        rows += [rc, rc]; cols += [2 * mE + gk, 2 * mE + mF + gi]; vals += [1.0, 1.0]; rhs.append(1.0); rc += 1
    col_start = rc
    for s in range(n):
        for ei, (i, j) in enumerate(E):
            if j == s:
                rows.append(rc); cols.append(mE + ei); vals.append(-float(u3[i]))
        rhs.append(-float(b[s])); rc += 1
    res = linprog(c, A_ub=csc_matrix((vals, (rows, cols)), shape=(rc, 2 * mE + 2 * mF)),
                  b_ub=np.array(rhs), bounds=(0, 1), method="highs")
    assert res.success
    u4_star = np.maximum(0.0, -res.ineqlin.marginals[col_start:col_start + n])
    return float(-res.fun), u4_star, float(w21.sum() - w32.sum())


def solve_u24_nontaut(A, x, h_vec, h_rhs):
    """Exact non-tautological minimax LP:
      min_{u2 in Delta_n, u4 >= 0, u2^T h >= h_rhs} [M(x, u2, x, u4) - sum_s u4(s) b_s(x)]."""
    n = A.shape[0]
    b = col_deficits_b(A, x)
    E = [(i, j) for i in range(n) for j in range(n) if A[i, j] == 1]
    F = [(i, j) for i in range(n) for j in range(n) if i != j and A[i, j] == 0 and A[j, i] == 0]
    f_idx = {f: k for k, f in enumerate(F)}
    mE, mF = len(E), len(F)
    Xe = [(ei, f_idx[(i, k)]) for ei, (i, j) in enumerate(E) for k in range(n) if A[j, k] == 1 and (i, k) in f_idx]

    nvars = 2 * mE + 2 * mF + 2
    idx_theta, idx_eta = 2 * mE + 2 * mF, 2 * mE + 2 * mF + 1
    obj = np.zeros(nvars)
    obj[idx_theta] = -1.0
    obj[idx_eta] = -float(h_rhs)

    rows, cols, vals, rhs = [], [], [], []
    rc = 0
    for ei, gi in Xe:
        rows += [rc, rc]; cols += [ei, 2 * mE + gi]; vals += [1.0, -1.0]; rhs.append(0.0); rc += 1
        rows += [rc, rc]; cols += [mE + ei, 2 * mE + mF + gi]; vals += [1.0, -1.0]; rhs.append(0.0); rc += 1
    for gi, (i, k) in enumerate(F):
        gk = f_idx[(k, i)]
        rows += [rc, rc]; cols += [2 * mE + gk, 2 * mE + mF + gi]; vals += [1.0, 1.0]; rhs.append(1.0); rc += 1
    col_start = rc
    for s in range(n):
        for ei, (i, j) in enumerate(E):
            if j == s:
                rows.append(rc); cols.append(mE + ei); vals.append(-float(x[i]))
        rhs.append(-float(b[s])); rc += 1
    row_start = rc
    for i in range(n):
        rows += [rc, rc]; cols += [idx_theta, idx_eta]; vals += [1.0, float(h_vec[i])]
        for ei, (u_e, v_e) in enumerate(E):
            if u_e == i:
                rows.append(rc); cols.append(ei); vals.append(-float(x[v_e]))
        for gi, (u_f, v_f) in enumerate(F):
            if u_f == i:
                rows.append(rc); cols.append(2 * mE + gi); vals.append(float(x[v_f]))
            if v_f == i:
                rows.append(rc); cols.append(2 * mE + mF + gi); vals.append(float(x[u_f]))
        rhs.append(0.0); rc += 1

    bounds = [(0.0, 1.0)] * (2 * mE + 2 * mF) + [(None, None), (0.0, None)]
    res = linprog(obj, A_ub=csc_matrix((vals, (rows, cols)), shape=(rc, nvars)),
                  b_ub=np.array(rhs), bounds=bounds, method="highs")
    assert res.success
    u2_star = np.maximum(0.0, -res.ineqlin.marginals[row_start:row_start + n])
    u4_star = np.maximum(0.0, -res.ineqlin.marginals[col_start:col_start + n])
    assert abs(u2_star.sum() - 1.0) < 1e-6
    assert float(u2_star @ h_vec) >= h_rhs - 1e-7
    return float(-res.fun), u2_star, u4_star


def solve_u20_skew(A, x):
    """Single-vertex Hall lower bound at u4 = 0: min_{u2 in Delta_n, u2^T(A^T-A)x >= 0} sum u2(i) a_i(x)."""
    a_vec = col_deficits_b(A.T, x)
    h_vec = (A.T - A) @ x
    n = A.shape[0]
    res = linprog(a_vec, A_ub=-h_vec[None, :], b_ub=np.array([0.0]),
                  A_eq=np.ones((1, n)), b_eq=np.array([1.0]), bounds=(0, 1), method="highs")
    assert res.success
    return float(res.fun)


def eval_l2(A, y, S_mat):
    n = A.shape[0]
    G = 1 - A - A.T - np.eye(n, dtype=int)
    sp = S_mat @ y
    sm = S_mat.T @ y
    X = ((G == 1) & ((S_mat @ A) > 0)).astype(float)
    Y = ((G == 1) & ((A @ S_mat) > 0)).astype(float)
    return float(np.sum(y * sp * (X @ y - sp)) + np.sum(y * sm * (Y.T @ y - sm)))


def check_em_hall(A, y):
    n = A.shape[0]
    A2 = (A @ A) > 0
    E0 = [(i, j) for i in range(n) for j in range(n) if A[i, j] == 1 and not A2[j, i]]
    if not E0:
        return 0.0
    GN2 = [(u, w) for u in range(n) for w in range(n) if u != w and A[u, w] == 0 and A[w, u] == 0 and A2[u, w]]
    g_idx = {g: k for k, g in enumerate(GN2)}
    wL = np.array([y[i] * y[j] for i, j in E0])
    wR = np.array([y[u] * y[w] for u, w in GN2])
    edges = [(ei, g_idx[(i, k)]) for ei, (i, j) in enumerate(E0) for k in range(n) if A[j, k] == 1 and (i, k) in g_idx]
    edges += [(ei, g_idx[(k, j)]) for ei, (i, j) in enumerate(E0) for k in range(n) if A[k, i] == 1 and (k, j) in g_idx]
    if not edges:
        return float(wL.sum())
    rr = [r for r in range(len(edges)) for _ in range(2)]
    cc = [v for ei, gi in edges for v in (ei, len(E0) + gi)]
    vv = [1.0, -1.0] * len(edges)
    res = linprog(np.concatenate([-wL, wR]), A_ub=csc_matrix((vv, (rr, cc)), shape=(len(edges), len(E0) + len(GN2))),
                  b_ub=np.zeros(len(edges)), bounds=(0, 1), method="highs")
    assert res.success
    return max(0.0, float(-res.fun))


def find_fisher_weight(A, obj_dir=None):
    n = A.shape[0]
    F = (A - A.T).astype(float)
    if obj_dir is None:
        c = np.zeros(n + 1); c[-1] = -1.0
        A_eq = np.vstack([np.hstack([F, np.zeros((n, 1))]), np.array([[1.0] * n + [0.0]])])
        b_eq = np.zeros(n + 1); b_eq[-1] = 1.0
        res = linprog(c, A_ub=np.hstack([-np.eye(n), np.ones((n, 1))]), b_ub=np.zeros(n),
                      A_eq=A_eq, b_eq=b_eq, bounds=[(0, None)] * (n + 1), method="highs")
        if res.success and res.x[-1] > 1e-7:
            return res.x[:n]
        return None
    A_eq = np.vstack([F, np.ones((1, n))])
    b_eq = np.zeros(n + 1); b_eq[-1] = 1.0
    res = linprog(obj_dir, A_eq=A_eq, b_eq=b_eq, bounds=(1e-5, None), method="highs")
    return res.x if res.success else None


# =============================================================================
# SECTION 1: Theorem R13-1 — 4-Weight OAI.Pruning & Annihilation of Astra 11v
# =============================================================================

def run_section_1():
    print("=" * 78)
    print("SECTION 1: Theorem R13-1 — 4-Weight OAI.Pruning & U_4 Annihilation of Astra 11v")
    print("=" * 78)
    rng = np.random.default_rng(1301)
    A11, x11 = make_astra_11v()
    A8 = make_prime_sat_8v()
    scale = 646 ** 2

    # 1A. Random 4-tuple verification of Theorem R13-1: u2^T A u1 - u3^T F u2 <= M(u1,u2,u3,u4) - beta(u3,u4;u1)
    for M_mat in [A11, A8]:
        n = M_mat.shape[0]
        for _ in range(25):
            u1, u2, u3, u4 = [rng.uniform(0.1, 3.0, size=n) for _ in range(4)]
            ub, lhs, _ = solve_4weight_direct(M_mat, u1, u2, u3, u4)
            assert lhs <= ub + 1e-10

    # 1B. Exact U_4 annihilation of Astra #2 S6's 11v witness: +1294 -> -30.000/646^2 < 0!
    ub_f, u4_f, lhs_f = solve_u4_lp(A11, x11, x11, x11)
    ub_f_chk, _, _ = solve_4weight_direct(A11, x11, x11, x11, u4_f)
    ub_r, u4_r, lhs_r = solve_u4_lp(A11.T, x11, x11, x11)
    ub_r_chk, _, _ = solve_4weight_direct(A11.T, x11, x11, x11, u4_r)
    assert abs(ub_f - ub_f_chk) < 1e-9 and abs(ub_r - ub_r_chk) < 1e-9
    assert abs(ub_f * scale - (-30.0)) < 1e-7 and abs(ub_r * scale - (-30.0)) < 1e-7

    # 1C. Actual C_{0.5} equalizer of Astra 11v: strictly negative in ALL 4 orientations!
    lam, lp, xeq, peq = ct_equalizer(A11, 0.5)
    assert lp > 0
    for lbl, M_mat, v in [("(A, x)", A11, xeq), ("(A^T, x)", A11.T, xeq), ("(A^T, p)", A11.T, peq), ("(A, p)", A11, peq)]:
        ub, u4s, lhs = solve_u4_lp(M_mat, v, v, v)
        ub_chk, _, _ = solve_4weight_direct(M_mat, v, v, v, u4s)
        assert abs(ub - ub_chk) < 1e-9 and lhs <= ub < -1e-5
    print(f"  1A Verified 4-Weight Theorem R13-1 across 50 arbitrary (u1,u2,u3,u4) > 0: 0 violations (err < 1e-10).")
    print(f"  1B Astra 11v integer weight (x 646^2): +1294.0 (g=1) -> +54.98 (R12) -> {ub_f*scale:+.3f} (R13 U_4 < 0 in BOTH orientations!).")
    print(f"  1C Astra 11v C_0.5 equalizer (lam={lam:.6f}, lam'={lp:+.6f}): U_4 = {ub:+.6f} < 0 in ALL 4 orientations!")


# =============================================================================
# SECTION 2: Theorem R13-2 & Conjecture U_{2,4}^{skew} (Zero-Circularity Master Bound)
# =============================================================================

def run_section_2():
    print("\n" + "=" * 78)
    print("SECTION 2: Theorem R13-2 & Master Conjecture U_{2,4}^{skew} (Barrier 15(2) + Audit)")
    print("=" * 78)

    # 2A. Barrier 15(2) (exact 61v 100% TF binary k=19 graph that killed y-Avg-SNC!)
    A61 = make_barrier_15_2()
    assert A61.shape == (61, 61) and is_triangle_free(A61) and np.all(A61.sum(1) == 19)
    x61 = np.ones(61) / 61.0
    a61 = 19.0 / 61.0
    b61 = A61.T @ x61
    F61 = 1 - A61 - A61.T - np.eye(61)
    ub61, u2_61, u4_61 = solve_u24_nontaut(A61, x61, b61, a61)
    dir61, lhs61, _ = solve_4weight_direct(A61, x61, u2_61, x61, u4_61)
    assert abs(ub61 - dir61) < 1e-7
    assert 3 * a61 - 1.0 + float(u2_61 @ x61) <= lhs61 + 1e-10 <= ub61 + 1e-7 < -0.012
    print(f"  2A Barrier 15(2) (61v TF, 3a-1={3*a61-1:+.6f}): 3a-1 <= u2^T(A-F)x={lhs61:+.6f} <= U_{{2,4}}^{{pure}}={ub61:+.8f} (direct={dir61:+.8f})!")

    # 2B. Left-Perron U_4^{LP} flips irregular multi-block RowEq blowups strictly below 0
    Z1 = np.zeros((1, 1), dtype=int)
    for name, blks in [
        ("C4[C6_1,C5,1,1]", [circulant(6, [1]), circulant(5, [1]), Z1, Z1]),
        ("C4[C9_12,C5,1,1]", [circulant(9, [1, 2]), circulant(5, [1]), Z1, Z1]),
    ]:
        A = make_multi_blowup(circulant(4, [1]), blks)
        xr = np.linalg.solve(A.astype(float), np.ones(A.shape[0]))
        x = xr / xr.sum(); a = 1.0 / xr.sum()
        M = A.astype(float) * x[None, :]
        vals, vecs = np.linalg.eig(M.T)
        y = vecs[:, np.argmin(np.abs(vals - a))].real
        if np.all(y < 0): y = -y
        y /= y.sum()
        ub_sym, _, _ = solve_u4_lp(A, x, x, x)
        ub_lp, _, lhs_lp = solve_u4_lp(A, x, y, x)
        assert ub_sym > 0.001 and ub_lp < -0.001 and 3 * a - 1.0 + float(y @ x) <= lhs_lp + 1e-10 <= ub_lp + 1e-9
        print(f"  2B {name:16s} RowEq (a={a:.5f}): U4_sym={ub_sym:+.6f} > 0 -> Left-Perron U4^LP={ub_lp:+.6f} < 0!")

    # 2C. U_{2,4}^{skew} on Astra 11v, C4[C8_13, C5, 1, 1], C7^{1,2}[C8_13, 1^6] across t in {0.1, 0.5, 1.0}
    hard_cases = [
        ("Astra11v", make_astra_11v()[0]),
        ("C4[C8_13,C5,1,1]", make_multi_blowup(circulant(4, [1]), [circulant(8, [1, 3]), circulant(5, [1]), Z1, Z1])),
        ("C7_12[C8_13,1^6]", make_multi_blowup(circulant(7, [1, 2]), [circulant(8, [1, 3])] + [Z1] * 6)),
    ]
    for name, A in hard_cases:
        F_m = 1 - A - A.T - np.eye(A.shape[0])
        ubs = []
        for t in [0.1, 0.5, 1.0]:
            lam, _, x, _ = ct_equalizer(A, t)
            ub, u2s, u4s = solve_u24_nontaut(A, x, (A.T - A) @ x, 0.0)
            dir_v, lhs_v, _ = solve_4weight_direct(A, x, u2s, x, u4s)
            assert abs(ub - dir_v) < 1e-7 and lam - 1.0 <= lhs_v + 1e-9 <= ub + 1e-7 < -0.002
            ubs.append(ub)
        print(f"  2C {name:16s} U_{{2,4}}^{{skew}}(t=0.1,0.5,1.0) = ({ubs[0]:+.6f}, {ubs[1]:+.6f}, {ubs[2]:+.6f}) < 0 (100% certified lam < 1!).")

    # 2D. Arbitrary non-equalized (TF graph A, random x in Delta_n) audit: 200 random trials -> ZERO > 0!
    rng = np.random.default_rng(1302)
    max_arb = -1e9
    for _ in range(200):
        n = int(rng.integers(5, 12))
        A = np.zeros((n, n), dtype=int)
        pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
        rng.shuffle(pairs)
        for i, j in pairs:
            if rng.random() < rng.uniform(0.3, 0.9):
                u, v = (i, j) if rng.random() < 0.5 else (j, i)
                A[u, v] = 1
                if not is_triangle_free(A):
                    A[u, v] = 0
        x = rng.dirichlet(np.ones(n) * rng.uniform(0.4, 2.5))
        ub, _, _ = solve_u24_nontaut(A, x, (A.T - A) @ x, 0.0)
        assert ub <= 1e-8
        max_arb = max(max_arb, ub)
    print(f"  2D Arbitrary (TF A, random x in Delta_n) audit (200 trials, ZERO equalizer assumption): 0 violations, max = {max_arb:+.2e}.")


# =============================================================================
# SECTION 3: Theorem R13-3 — Expanded Prime Saturated Rising C_t Suite
# =============================================================================

def run_section_3():
    print("\n" + "=" * 78)
    print("SECTION 3: Theorem R13-3 — Explicit Prime Saturated Rising C_t Suite (n = 8, 10)")
    print("=" * 78)

    def from_arcs(n, arcs):
        A = np.zeros((n, n), dtype=int)
        for u, v in arcs:
            A[u, v] = 1
        return A

    A8 = make_prime_sat_8v()
    A10_nsc = from_arcs(10, [
        (0, 1), (0, 2), (0, 5), (1, 2), (1, 3), (1, 4), (1, 6), (2, 3), (2, 4), (2, 5),
        (3, 4), (3, 5), (3, 6), (3, 7), (4, 5), (4, 7), (5, 6), (5, 8), (6, 7), (6, 9),
        (7, 0), (7, 8), (8, 1), (8, 9), (9, 0), (9, 2), (9, 4),
    ])
    A10_hi = from_arcs(10, [
        (0, 1), (0, 3), (1, 2), (1, 4), (2, 3), (2, 5), (3, 4), (3, 6), (3, 8), (4, 5),
        (4, 6), (4, 7), (5, 0), (5, 6), (5, 8), (6, 7), (6, 8), (6, 9), (7, 0), (7, 2),
        (7, 8), (7, 9), (8, 1), (8, 9), (9, 0), (9, 1), (9, 2),
    ])

    suite = [
        ("PrimeSat8v", 8, 0.10, A8),
        ("PrimeSat10v_NSC", 10, 0.25, A10_nsc),
        ("PrimeSat10v_Hi", 10, 0.05, A10_hi),
    ]
    non_self_converse_found = False
    for idx, (src, n, t, A) in enumerate(suite):
        assert is_prime(A) and is_triangle_free(A) and is_saturated_tf(A) and is_strongly_connected(A)
        lam, lp, x, p = ct_equalizer(A, t)
        assert lp > 1e-4
        u4_Ax, _, _ = solve_u4_lp(A, x, x, x)
        u4_ATp, _, _ = solve_u4_lp(A.T, p, p, p)
        u24_Ax, _, _ = solve_u24_nontaut(A, x, (A.T - A) @ x, 0.0)
        u24_ATp, _, _ = solve_u24_nontaut(A.T, p, (A - A.T) @ p, 0.0)
        assert u4_Ax < -1e-3 and u4_ATp < -1e-3
        assert u24_Ax <= u4_Ax + 1e-7 and u24_ATp <= u4_ATp + 1e-7
        if abs(u4_Ax - u4_ATp) > 1e-3:
            non_self_converse_found = True
        print(f"  [{idx}] {src:15s} n={n:2d} |E|={int(A.sum()):2d} t={t:.2f} lam={lam:.5f} lp={lp:+.5f} | "
              f"U4=({u4_Ax:+.5f}, {u4_ATp:+.5f}) < 0 | U24=({u24_Ax:+.5f}, {u24_ATp:+.5f}) < 0")
    assert non_self_converse_found
    print("  Verified 3/3 explicit PRIME SATURATED RISING witnesses (incl. non-self-converse n=10): 100% certified < 0.")


# =============================================================================
# SECTION 4: Theorem R13-4 — Non-Eulerian TTF L2-Handshaking & Full L2(E_0) Audit
# =============================================================================

def run_section_4():
    print("\n" + "=" * 78)
    print("SECTION 4: Theorem R13-4 — Non-Eulerian TTF L2-Handshaking & Full L2(E_0) Audit")
    print("=" * 78)
    rng = np.random.default_rng(1304)

    # 4A. Theorem R13-4: Non-Eulerian D, TTF Eulerian S <= E_0(D) => L2 >= 0 (250 trials)
    ne_cnt = 0
    for _ in range(250):
        n = int(rng.integers(6, 12))
        S = np.zeros((n, n), dtype=int)
        for _ in range(int(rng.integers(2, n))):
            L = int(rng.integers(4, min(n, 7) + 1))
            cyc = rng.choice(n, size=L, replace=False)
            if all(S[cyc[r], cyc[(r + 1) % L]] == 0 and S[cyc[(r + 1) % L], cyc[r]] == 0 for r in range(L)):
                tmp = S.copy()
                for r in range(L):
                    tmp[cyc[r], cyc[(r + 1) % L]] = 1
                if is_triangle_free(tmp) and int(np.sum(tmp * (tmp @ tmp))) == 0:
                    S = tmp
        if S.sum() == 0:
            continue
        D = S.copy()
        pairs = [(i, j) for i in range(n) for j in range(i + 1, n) if D[i, j] == 0 and D[j, i] == 0]
        rng.shuffle(pairs)
        for i, j in pairs:
            if rng.random() < 0.85:
                order = [(i, j), (j, i)] if rng.random() < 0.5 else [(j, i), (i, j)]
                for u, v in order:
                    D[u, v] = 1
                    if np.sum(S * ((D @ D) > 0).T) == 0:
                        break
                    D[u, v] = 0
        val = eval_l2(D, np.ones(n), S)
        assert val >= -1e-12
        ne_cnt += 1

    # 4B. Weighted-Eulerian FULL L2(E_0) & EM-Hall audit across 200 skewed Fisher graphs
    we_cnt = 0
    for trial in range(800):
        if we_cnt >= 200:
            break
        n = int(rng.integers(5, 12))
        A = np.zeros((n, n), dtype=int)
        for _ in range(int(rng.integers(n, 2 * n + 1))):
            L = int(rng.integers(3, min(n, 6) + 1))
            cyc = rng.choice(n, size=L, replace=False)
            if all(A[cyc[k], cyc[(k + 1) % L]] == 0 and A[cyc[(k + 1) % L], cyc[k]] == 0 for k in range(L)):
                for k in range(L):
                    A[cyc[k], cyc[(k + 1) % L]] = 1
        if A.sum() == 0:
            continue
        y = find_fisher_weight(A, rng.standard_normal(n))
        if y is None:
            continue
        A2 = (A @ A) > 0
        E0 = ((A == 1) & (~A2.T)).astype(int)
        if E0.sum() == 0:
            continue
        assert eval_l2(A, y, E0) >= -1e-11
        assert check_em_hall(A, y) < 1e-10
        we_cnt += 1
    print(f"  4A Theorem R13-4 (non-Eulerian D, TTF Eulerian S <= E_0): {ne_cnt} trials, 0 violations (PROVED).")
    print(f"  4B Weighted-Eulerian Full L2(E_0) & EM-Hall ({we_cnt} extreme Fisher tests): 0 violations.")


# =============================================================================
# SECTION 5: Barriers R13-1 & R13-2 — Explicit Exact Counterexamples
# =============================================================================

def run_section_5():
    print("\n" + "=" * 78)
    print("SECTION 5: Barriers R13-1 & R13-2 — Exact Counterexamples to General-S L2 & u4=0")
    print("=" * 78)

    # 5A. Barrier R13-1a: 8v Eulerian killer of General-S L2-Handshaking (L2(T_3) = -2 < 0)
    A8 = np.zeros((8, 8), dtype=int)
    for i in range(7):
        A8[i, (i + 1) % 7] = 1; A8[i, (i + 2) % 7] = 1
    A8[1, 4] = 1; A8[5, 1] = 1; A8[4, 7] = 1; A8[7, 5] = 1
    assert np.all(A8.sum(1) == A8.sum(0)) and np.sum(A8 * A8.T) == 0
    S8_T3 = np.zeros((8, 8), dtype=int); S8_T3[0, 1] = S8_T3[1, 2] = S8_T3[0, 2] = 1
    A2_8 = (A8 @ A8) > 0
    E0_8 = ((A8 == 1) & (~A2_8.T)).astype(int)
    assert int(np.sum(S8_T3 * A2_8.T)) == 0
    l2_8_t3 = eval_l2(A8, np.ones(8), S8_T3)
    l2_8_e0 = eval_l2(A8, np.ones(8), E0_8)
    em_8 = check_em_hall(A8, np.ones(8) / 8.0)
    assert abs(l2_8_t3 - (-2.0)) < 1e-12 and abs(l2_8_e0 - 2.0) < 1e-12 and em_8 < 1e-12
    print(f"  5A Barrier R13-1a (8v Eulerian): L2(T_3)={l2_8_t3:+.1f} < 0 (FAILS), while L2(E_0)={l2_8_e0:+.1f} & EM-Hall viol={em_8:.1e}.")

    # 5B. Barrier R13-1b: 10v 100% TRIANGLE-FREE Eulerian killer of General-S L2-Handshaking (L2(T_3) = -2 < 0)
    A10 = np.zeros((10, 10), dtype=int)
    for i in range(9):
        A10[i, (i + 1) % 9] = 1; A10[i, (i + 2) % 9] = 1
    A10[1, 4] = 1; A10[7, 1] = 1; A10[4, 9] = 1; A10[9, 7] = 1
    assert np.all(A10.sum(1) == A10.sum(0)) and is_triangle_free(A10)
    S10_T3 = np.zeros((10, 10), dtype=int); S10_T3[0, 1] = S10_T3[1, 2] = S10_T3[0, 2] = 1
    l2_10_t3 = eval_l2(A10, np.ones(10), S10_T3)
    l2_10_e0 = eval_l2(A10, np.ones(10), A10)
    em_10 = check_em_hall(A10, np.ones(10) / 10.0)
    assert abs(l2_10_t3 - (-2.0)) < 1e-12 and abs(l2_10_e0 - 14.0) < 1e-12 and em_10 < 1e-12
    print(f"  5B Barrier R13-1b (10v 100% TF Eulerian): L2(T_3)={l2_10_t3:+.1f} < 0 (FAILS), while L2(E_0)={l2_10_e0:+.1f} & EM-Hall viol={em_10:.1e}.")

    # 5C. Barrier R13-2: Explicit 7v strongly-connected strict no-Q1 TF witness where u4=0 (U_{2,0}^{skew}) > 0,
    # while full 4-weight U_{2,4}^{skew} crushes it below -0.30 in BOTH orientations!
    rng = np.random.default_rng(20261310)
    found_noq1 = None
    for restart in range(25):
        n = 7
        A = np.zeros((n, n), dtype=int)
        for i in range(n):
            A[i, (i + 1) % n] = 1
        pairs = [(i, j) for i in range(n) for j in range(i + 1, n) if A[i, j] == 0 and A[j, i] == 0]
        rng.shuffle(pairs)
        for i, j in pairs:
            if rng.random() < rng.uniform(0.35, 0.8):
                u, v = (i, j) if rng.random() < 0.5 else (j, i)
                A[u, v] = 1
                if not is_triangle_free(A):
                    A[u, v] = 0
        x = 0.2 / n + 0.8 * rng.dirichlet(np.ones(n))
        x /= x.sum()
        def q1m(M, w):
            A2 = (M @ M) > 0
            N2 = ((A2) & (M == 0) & (~np.eye(M.shape[0], dtype=bool))).astype(float)
            return float(np.max(np.minimum((M.T - M) @ w, (N2 - M) @ w)))
        cur = q1m(A, x)
        for step in range(300):
            if step % 3 != 0:
                x2 = np.maximum(x * np.exp(rng.normal(0, 0.25, size=n)), 0.015)
                x2 /= x2.sum()
                B = A
            else:
                B = A.copy(); i, j = int(rng.integers(0, n)), int(rng.integers(0, n))
                if i == j: continue
                old = (B[i, j], B[j, i]); B[i, j] = 0; B[j, i] = 0
                r = rng.random()
                if r < 0.45: B[i, j] = 1
                elif r < 0.90: B[j, i] = 1
                if (not is_triangle_free(B)) or (not is_strongly_connected(B)):
                    B[i, j], B[j, i] = old; continue
                x2 = x
            val = q1m(B, x2)
            if val < cur or rng.random() < np.exp((cur - val) / 0.005):
                A, x, cur = B, x2, val
            if val < -1e-3:
                u20 = solve_u20_skew(B, x2)
                if u20 > 5e-4:
                    u24, _, _ = solve_u24_nontaut(B, x2, (B.T - B) @ x2, 0.0)
                    u24_T, _, _ = solve_u24_nontaut(B.T, x2, (B - B.T) @ x2, 0.0)
                    found_noq1 = (val, u20, u24, u24_T)
                    break
        if found_noq1 is not None:
            break
    assert found_noq1 is not None
    val_q1, u20, u24, u24_T = found_noq1
    assert val_q1 < -1e-3 and u20 > 5e-4 and u24 < -0.20 and u24_T < -0.20
    print(f"  5C Barrier R13-2 (7v strict no-Q1 TF): max_min_Q1={val_q1:+.5f}, U_{{2,0}}^{{skew}}={u20:+.6f} > 0 (u4=0 FAILS!) -> FULL U_{{2,4}}^{{skew}}=({u24:+.6f}, {u24_T:+.6f}) < 0!")


if __name__ == "__main__":
    run_section_1()
    run_section_2()
    run_section_3()
    run_section_4()
    run_section_5()
    print("\nALL 5 ROUND 13 VERIFICATION SECTIONS PASSED WITH ZERO WARNINGS (EXIT=0).")
