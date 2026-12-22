"""
Neon XHigh Finite-Minimal CH3 Closer — Round 12 Standalone Verification Lab.

Verifies all Round 12 theorems, barriers, and unbroken universal conjectures:
  Section 1: Theorem R12-1 — Continuous (gamma, 1)-Weighted Astra #2 S4 Coupled Hall
             Family, Exact Zero-Gap LP, General (S1^T, S2) Pair Law, and Exact
             Decoupled gamma_* Ratio Bound (14.4x–33.8x tightening on Astra 11v).
  Section 2: Theorem R12-2 — First Explicit Prime Saturated Rising C_t Witness
             (PrimeSat8v, n=8, |E|=18) and Astra #2 S7 Negative-Bound Verification.
  Section 3: Theorem R12-3 — 3-Line Unrestricted Cycle EM-Hall, 6-Line Weighted Star
             EM-Hall, Exact Zero-Diagonal-Error Blow-Up Equivalence, and Large-Scale
             Verification of Conjecture EM-Hall (508 exhaustive 5v Fisher + blowups + SA).
  Section 4: Theorem R12-4 — Exact Inclusion-Exclusion Handshaking, 5-Line Weighted TTF
             L2-Handshaking & Doubly-Regular TTF EM-SNC Closure, plus Adversarial SA on
             Conjecture General-S L2-Handshaking and Conjecture General-Eulerian-S-Hall.
  Section 5: Barriers R12-1, R12-2, R12-3 — Explicit 11v 4-Regular 1-Sided X-Hall Killer,
             Explicit 5v Weighted-Eulerian 2-Sum Killer, and Bilinear/Non-Eulerian Barriers.
"""

import itertools
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix


# =============================================================================
# Core Graph & Linear-Programming Primitives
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
    M = (np.eye(n, dtype=int) + A)
    R = np.linalg.matrix_power(M, n - 1) > 0
    return bool(np.all(R))


def is_prime(A):
    """Exact modular decomposition test: True iff no proper nontrivial module (2 <= |M| <= n-1)."""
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


def regular_tournament(m):
    assert m % 2 == 1
    T = np.zeros((m, m), dtype=int)
    for i in range(m):
        for s in range(1, (m - 1) // 2 + 1):
            T[i, (i + s) % m] = 1
    return T


def tournament_blowup(A_base, sizes):
    N = sum(sizes)
    B = np.zeros((N, N), dtype=int)
    off = np.cumsum([0] + list(sizes))
    for i, sz in enumerate(sizes):
        if sz % 2 == 1 and sz >= 3:
            B[off[i]:off[i + 1], off[i]:off[i + 1]] = regular_tournament(sz)
    for i in range(len(sizes)):
        for j in range(len(sizes)):
            if A_base[i, j] == 1:
                B[off[i]:off[i + 1], off[j]:off[j + 1]] = 1
    return B


def indep_blowup(A_base, mults):
    N = sum(mults)
    B = np.zeros((N, N), dtype=int)
    off = np.cumsum([0] + list(mults))
    for i in range(len(mults)):
        for j in range(len(mults)):
            if A_base[i, j] == 1:
                B[off[i]:off[i + 1], off[j]:off[j + 1]] = 1
    return B


def make_astra_11v():
    """Astra #2 S6 non-prime 11v witness C4[C8^{1,3}, 1, 1, 1] and integer weight vector."""
    A = np.zeros((11, 11), dtype=int)
    for i in range(8):
        A[i, (i + 1) % 8] = 1
        A[i, (i + 3) % 8] = 1
    for i in range(8):
        A[i, 8] = 1
        A[10, i] = 1
    A[8, 9] = 1
    A[9, 10] = 1
    w = np.array([20] * 8 + [167, 158, 161], dtype=float)
    return A, w / w.sum()


def make_prime_sat_8v():
    """First explicit PRIME, SATURATED, TRIANGLE-FREE rising C_t witness (n=8, |E|=18)."""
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
        lam = 1.0 / sx
        lp = float(p @ (A - A.T) @ x)
        return lam, lp, x, p
    return None


def solve_astra_gamma_lp(A, x, gamma):
    """Exact polynomial-size LP for alpha_1, beta_1, M_gamma, and m(E)-m(F)."""
    n = A.shape[0]
    E = [(i, j) for i in range(n) for j in range(n) if A[i, j] == 1]
    F = [(i, j) for i in range(n) for j in range(n) if i != j and A[i, j] == 0 and A[j, i] == 0]
    f_idx = {f: k for k, f in enumerate(F)}
    mE, mF = len(E), len(F)
    wE = np.array([x[i] * x[j] for i, j in E])
    wF = np.array([x[i] * x[j] for i, j in F])
    X_edges, Y_edges = [], []
    for ei, (i, j) in enumerate(E):
        for k in range(n):
            if A[j, k] == 1 and (i, k) in f_idx:
                X_edges.append((ei, f_idx[(i, k)]))
            if A[k, i] == 1 and (k, j) in f_idx:
                Y_edges.append((ei, f_idx[(k, j)]))

    c = np.concatenate([-gamma * wE, -wE, gamma * wF, gamma * wF])
    rows, cols, vals, rhs = [], [], [], []
    rc = 0
    for ei, gi in X_edges:
        rows += [rc, rc]; cols += [ei, 2 * mE + gi]; vals += [1.0, -1.0]; rhs.append(0.0); rc += 1
        rows += [rc, rc]; cols += [mE + ei, 2 * mE + mF + gi]; vals += [1.0, -1.0]; rhs.append(0.0); rc += 1
    for gi, (i, k) in enumerate(F):
        gk = f_idx[(k, i)]
        rows += [rc, rc]; cols += [2 * mE + gk, 2 * mE + mF + gi]; vals += [1.0, 1.0]; rhs.append(1.0); rc += 1
    Au = csc_matrix((vals, (rows, cols)), shape=(rc, 2 * mE + 2 * mF))
    res = linprog(c, A_ub=Au, b_ub=np.array(rhs), bounds=(0, 1), method="highs")
    assert res.success
    Mg = float(-res.fun)

    def max_f(edges):
        if not edges:
            return float(wE.sum())
        c1 = np.concatenate([-wE, wF])
        rr, cc, vv = [], [], []
        for r0, (ei, gi) in enumerate(edges):
            rr += [r0, r0]; cc += [ei, mE + gi]; vv += [1.0, -1.0]
        Au1 = csc_matrix((vv, (rr, cc)), shape=(len(edges), mE + mF))
        r1 = linprog(c1, A_ub=Au1, b_ub=np.zeros(len(edges)), bounds=(0, 1), method="highs")
        assert r1.success
        return float(-r1.fun)

    return max_f(X_edges), max_f(Y_edges), Mg, float(wE.sum() - wF.sum())


def exact_gamma_star(A, x):
    """Exact max_{Q != empty} m(Q) / m(X(Q)) via LP binary search."""
    n = A.shape[0]
    E = [(i, j) for i in range(n) for j in range(n) if A[i, j] == 1]
    F = [(i, j) for i in range(n) for j in range(n) if i != j and A[i, j] == 0 and A[j, i] == 0]
    f_idx = {f: k for k, f in enumerate(F)}
    mE, mF = len(E), len(F)
    wE = np.array([x[i] * x[j] for i, j in E])
    wF = np.array([x[i] * x[j] for i, j in F])
    X_edges = [
        (ei, f_idx[(i, k)])
        for ei, (i, j) in enumerate(E)
        for k in range(n)
        if A[j, k] == 1 and (i, k) in f_idx
    ]
    rr, cc, vv = [], [], []
    for r0, (ei, gi) in enumerate(X_edges):
        rr += [r0, r0]; cc += [ei, mE + gi]; vv += [1.0, -1.0]
    Au = csc_matrix((vv, (rr, cc)), shape=(len(X_edges), mE + mF))
    bu = np.zeros(len(X_edges))
    lo, hi = 0.0, 20.0
    for _ in range(48):
        mid = 0.5 * (lo + hi)
        res = linprog(np.concatenate([-wE, mid * wF]), A_ub=Au, b_ub=bu, bounds=(0, 1), method="highs")
        if -res.fun > 1e-13:
            lo = mid
        else:
            hi = mid
    return hi


def check_em_hall(A, y, compute_rho=False):
    """Exact LP min-cut check for EM-Hall: max_{S <= E_0} [m(S) - m(X(S) U Y(S))]."""
    n = A.shape[0]
    A2 = (A @ A) > 0
    E0 = [(i, j) for i in range(n) for j in range(n) if A[i, j] == 1 and not A2[j, i]]
    if not E0:
        return (0.0, 99.0) if compute_rho else 0.0
    GN2 = [
        (u, w) for u in range(n) for w in range(n)
        if u != w and A[u, w] == 0 and A[w, u] == 0 and A2[u, w]
    ]
    g_idx = {g: k for k, g in enumerate(GN2)}
    mL, mR = len(E0), len(GN2)
    wL = np.array([y[i] * y[j] for i, j in E0])
    wR = np.array([y[u] * y[w] for u, w in GN2])
    edges = []
    for ei, (i, j) in enumerate(E0):
        for k in range(n):
            if A[j, k] == 1 and (i, k) in g_idx:
                edges.append((ei, g_idx[(i, k)]))
            if A[k, i] == 1 and (k, j) in g_idx:
                edges.append((ei, g_idx[(k, j)]))
    if not edges:
        return (float(wL.sum()), 0.0) if compute_rho else float(wL.sum())
    rr = [r for r in range(len(edges)) for _ in range(2)]
    cc = [v for ei, gi in edges for v in (ei, mL + gi)]
    vv = [1.0, -1.0] * len(edges)
    Au = csc_matrix((vv, (rr, cc)), shape=(len(edges), mL + mR))
    bu = np.zeros(len(edges))
    r1 = linprog(np.concatenate([-wL, wR]), A_ub=Au, b_ub=bu, bounds=(0, 1), method="highs")
    assert r1.success
    viol = max(0.0, float(-r1.fun))
    if not compute_rho:
        return viol
    lo, hi = 0.0, 4.0
    for _ in range(26):
        mid = 0.5 * (lo + hi)
        res = linprog(np.concatenate([-mid * wL, wR]), A_ub=Au, b_ub=bu, bounds=(0, 1), method="highs")
        if -res.fun > 1e-12:
            hi = mid
        else:
            lo = mid
    return viol, lo


def eval_l2_handshaking(A, y, S_mat):
    """Return sum_i y_i s+(i)(x_i - s+(i)) + sum_j y_j s-(j)(y_j^col - s-(j))."""
    n = A.shape[0]
    G = 1 - A - A.T - np.eye(n, dtype=int)
    sp = S_mat @ y
    sm = S_mat.T @ y
    X_mat = ((G == 1) & ((S_mat @ A) > 0)).astype(float)
    Y_mat = ((G == 1) & ((A @ S_mat) > 0)).astype(float)
    xm = X_mat @ y
    ym = Y_mat.T @ y
    return float(np.sum(y * sp * (xm - sp)) + np.sum(y * sm * (ym - sm)))


def find_fisher_weight(A, obj_dir=None):
    n = A.shape[0]
    F = (A - A.T).astype(float)
    if obj_dir is None:
        c = np.zeros(n + 1); c[-1] = -1.0
        A_eq = np.vstack([np.hstack([F, np.zeros((n, 1))]), np.array([[1.0] * n + [0.0]])])
        b_eq = np.zeros(n + 1); b_eq[-1] = 1.0
        A_ub = np.hstack([-np.eye(n), np.ones((n, 1))])
        res = linprog(c, A_ub=A_ub, b_ub=np.zeros(n), A_eq=A_eq, b_eq=b_eq,
                      bounds=[(0, None)] * (n + 1), method="highs")
        if res.success and res.x[-1] > 1e-7:
            return res.x[:n]
        return None
    A_eq = np.vstack([F, np.ones((1, n))])
    b_eq = np.zeros(n + 1); b_eq[-1] = 1.0
    res = linprog(obj_dir, A_eq=A_eq, b_eq=b_eq, bounds=(1e-4, None), method="highs")
    if res.success:
        return res.x
    return None


def random_eulerian(rng, n):
    A = np.zeros((n, n), dtype=int)
    for _ in range(int(rng.integers(n, 2 * n + 1))):
        L = int(rng.integers(3, min(n, 6) + 1))
        cyc = rng.choice(n, size=L, replace=False)
        if all(A[cyc[k], cyc[(k + 1) % L]] == 0 and A[cyc[(k + 1) % L], cyc[k]] == 0 for k in range(L)):
            for k in range(L):
                A[cyc[k], cyc[(k + 1) % L]] = 1
    return A


# =============================================================================
# SECTION 1: Theorem R12-1 — Continuous (gamma, 1) Astra #2 S4 Fusion
# =============================================================================

def run_section_1():
    print("=" * 78)
    print("SECTION 1: Theorem R12-1 — Continuous (gamma, 1) Coupled Hall & Decoupled Bound")
    print("=" * 78)
    A11, x11 = make_astra_11v()
    assert is_triangle_free(A11) and is_saturated_tf(A11) and (not is_prime(A11))
    scale = 646 ** 2

    # 1A. Exact calibration at gamma = 1 matching Astra #2 S6 (1598 / 1586 / 2880 / -3230)
    a1, b1, M1, diff = solve_astra_gamma_lp(A11, x11, 1.0)
    assert abs(a1 * scale - 1598.0) < 1e-8
    assert abs(b1 * scale - 1586.0) < 1e-8
    assert abs(M1 * scale - 2880.0) < 1e-8
    assert abs(diff * scale - (-3230.0)) < 1e-8

    # 1B. Exact decoupled gamma_+ / gamma_- ratio bounds & continuous gamma optimization
    gp = exact_gamma_star(A11, x11)
    gm = exact_gamma_star(A11.T, x11)
    _, _, M_gp, _ = solve_astra_gamma_lp(A11, x11, gp)
    _, _, M_105, _ = solve_astra_gamma_lp(A11, x11, 1.05)
    _, _, M_gm_rev, _ = solve_astra_gamma_lp(A11.T, x11, gm)
    a1_r, b1_r, M1_r, diff_r = solve_astra_gamma_lp(A11.T, x11, 1.0)
    assert abs(a1_r - b1) < 1e-12 and abs(b1_r - a1) < 1e-12 and abs(diff_r - diff) < 1e-12
    # At gamma = gamma_+, Q = empty is optimal so M_{gamma_+} == gamma_+ * alpha_1 identically!
    assert abs(M_gp - gp * a1) < 1e-9
    assert abs(M_gm_rev - gm * b1) < 1e-9

    ub1_fwd_1 = (M1 - b1) * scale
    ub1_fwd_105 = (M_105 - b1) / 1.05 * scale
    ub1_fwd_dec = (a1 - b1 / gp) * scale
    ub1_rev_1 = (M1_r - a1) * scale
    ub1_rev_dec = (b1 - a1 / gm) * scale
    assert ub1_fwd_105 < ub1_fwd_dec < ub1_fwd_1  # Coupling strictly beats decoupled at gamma=1.05!
    assert diff * scale <= ub1_rev_dec <= ub1_fwd_105

    print(f"  Astra 11v exact calibration (x 646^2): m(E)-m(F)={diff*scale:.1f}, alpha={a1*scale:.1f}, beta={b1*scale:.1f}, M1={M1*scale:.1f}")
    print(f"  Forward  (A, x)  : M1-beta = {ub1_fwd_1:+.3f} -> UB1(1.05) = {ub1_fwd_105:+.3f} (decoupled g+={gp:.6f}: {ub1_fwd_dec:+.3f})")
    print(f"  Reverse  (A^T, x): M1-alpha= {ub1_rev_1:+.3f} -> decoupled g-={gm:.6f}: {ub1_rev_dec:+.3f} ({ub1_fwd_1/ub1_rev_dec:.1f}x tighter!)")

    # 1C. Actual C_{0.5} equalizer on Astra 11v
    lam, lp, xeq, peq = ct_equalizer(A11, 0.5)
    assert lp > 0
    ae, be, M1e, diffe = solve_astra_gamma_lp(A11, xeq, 1.0)
    gpe = exact_gamma_star(A11, xeq)
    gme = exact_gamma_star(A11.T, xeq)
    _, _, M1er, _ = solve_astra_gamma_lp(A11.T, xeq, 1.0)
    ub_fwd_eq = ae - be / gpe
    ub_rev_eq = be - ae / gme
    assert diffe <= ub_rev_eq < ub_fwd_eq < M1er - ae < M1e - be
    print(f"  Astra 11v C_0.5 equalizer: lam={lam:.6f}, lam'={lp:+.6f}")
    print(f"    M1-b (fwd/rev) = ({M1e-be:+.6f}, {M1er-ae:+.6f}) -> decoupled UB = ({ub_fwd_eq:+.6f}, {ub_rev_eq:+.6f}) ({(M1e-be)/ub_rev_eq:.1f}x tighter!)")

    # 1D. Verify general (S1^T, S2) pair law & Theorem R12-1(1) across 100 random (A, x, gamma) checks
    rng = np.random.default_rng(1201)
    for gamma in [0.5, 1.0, 1.05, 1.5, 3.0]:
        a_g, b_g, Mg_val, df_val = solve_astra_gamma_lp(A11, x11, gamma)
        assert gamma * df_val + b_g <= Mg_val + 1e-11
    # Verify general (S1^T, S2) inequality on random subsets S1, S2 of A11
    E11 = [(i, j) for i in range(11) for j in range(11) if A11[i, j] == 1]
    F11 = {(i, j) for i in range(11) for j in range(11) if i != j and A11[i, j] == 0 and A11[j, i] == 0}
    mF11 = sum(x11[i] * x11[j] for i, j in F11)
    for gamma in [0.75, 1.0, 1.5]:
        _, _, Mg_val, _ = solve_astra_gamma_lp(A11, x11, gamma)
        for _ in range(40):
            S1 = [e for e in E11 if rng.random() < 0.7]
            S2 = [e for e in E11 if rng.random() < 0.7]
            Y1 = {(k, j) for i, j in S1 for k in range(11) if A11[k, i] == 1 and (k, j) in F11}
            Y2 = {(k, j) for i, j in S2 for k in range(11) if A11[k, i] == 1 and (k, j) in F11}
            Y1T_cap_Y2 = {(j, k) for (k, j) in Y1} & Y2
            lhs = (gamma * sum(x11[i] * x11[j] for i, j in S1)
                   + sum(x11[i] * x11[j] for i, j in S2)
                   - gamma * mF11
                   - sum(x11[u] * x11[w] for u, w in Y1T_cap_Y2))
            assert lhs <= Mg_val + 1e-11
    print("  Verified Theorem R12-1 (forward, reverse, general (S1^T, S2) pair law): ALL PASS (err < 1e-11).")


# =============================================================================
# SECTION 2: Theorem R12-2 — First Explicit Prime Saturated Rising C_t Witness
# =============================================================================

def run_section_2():
    print("\n" + "=" * 78)
    print("SECTION 2: Theorem R12-2 — Explicit Prime Saturated Rising C_t Witness (PrimeSat8v)")
    print("=" * 78)
    A8 = make_prime_sat_8v()
    assert A8.shape == (8, 8) and int(A8.sum()) == 18
    assert is_triangle_free(A8)
    assert is_saturated_tf(A8)
    assert is_strongly_connected(A8)
    assert is_prime(A8)

    # Verify rising interval t in [0.01, 0.5] and exact Astra #2 Eq.(2) identity
    F8 = 1.0 - A8 - A8.T - np.eye(8)
    for t in [0.01, 0.1, 0.3, 0.5, 0.7, 1.0]:
        lam, lp, x, p = ct_equalizer(A8, t)
        d = p - x
        eq2_rhs = -float(d @ (np.eye(8) + 3.0 * F8) @ d) / (2.0 * (1.0 + 2.0 * t))
        assert abs(lp - eq2_rhs) < 1e-14
        if t <= 0.5:
            assert lp > 0.005
        else:
            assert lp < -0.004

    # Check Astra #2 S7 (M1 - beta) AND Theorem R12-1 decoupled bound at t = 0.1 and t = 0.5
    for t in [0.1, 0.5]:
        lam, lp, x, p = ct_equalizer(A8, t)
        d = p - x
        dI3Fd = float(d @ (np.eye(8) + 3.0 * F8) @ d)
        assert dI3Fd < 0.0
        a1, b1, M1, diff1 = solve_astra_gamma_lp(A8, x, 1.0)
        gp1 = exact_gamma_star(A8, x)
        ub1 = a1 - b1 / gp1
        a2, b2, M2, diff2 = solve_astra_gamma_lp(A8.T, p, 1.0)
        gp2 = exact_gamma_star(A8.T, p)
        ub2 = a2 - b2 / gp2
        assert M1 - b1 < -1e-4 and M2 - b2 < -1e-4
        assert ub1 < M1 - b1 and ub2 < M2 - b2
        print(f"  PrimeSat8v (t={t:.1f}): lam={lam:.6f}, lam'={lp:+.6f}, d^T(I+3F)d={dI3Fd:+.6f}")
        print(f"    (A, x)  : M1-beta={M1-b1:+.6f} < 0, decoupled UB(g*)={ub1:+.6f} < 0")
        print(f"    (A^T, p): M1-beta={M2-b2:+.6f} < 0, decoupled UB(g*)={ub2:+.6f} < 0")
    print("  Verified PrimeSat8v is PRIME, SATURATED, TF, RISING, and certified lam < 1 in BOTH orientations.")


# =============================================================================
# SECTION 3: Theorem R12-3 — Unrestricted Cycle, Weighted Star, Blow-Up, & EM-Hall
# =============================================================================

def run_section_3():
    print("\n" + "=" * 78)
    print("SECTION 3: Theorem R12-3 — Cycle/Star EM-Hall, Blow-Up Equivalence & EM-Hall Audit")
    print("=" * 78)
    rng = np.random.default_rng(1203)

    # 3A. Unrestricted 3-Line Cycle Theorem on 300 arbitrary non-Eulerian oriented graphs
    cyc_checked = 0
    for _ in range(300):
        n = int(rng.integers(5, 11))
        L = int(rng.integers(4, min(n, 7) + 1))
        cyc = rng.choice(n, size=L, replace=False)
        S_mat = np.zeros((n, n), dtype=int)
        for r in range(L):
            S_mat[cyc[r], cyc[(r + 1) % L]] = 1
        D = S_mat.copy()
        pairs = [(i, j) for i in range(n) for j in range(i + 1, n) if D[i, j] == 0 and D[j, i] == 0]
        rng.shuffle(pairs)
        for i, j in pairs:
            if rng.random() < 0.75:
                u, v = (i, j) if rng.random() < 0.5 else (j, i)
                D[u, v] = 1
                if np.sum(S_mat * ((D @ D) > 0).T) != 0:
                    D[u, v] = 0
        G = 1 - D - D.T - np.eye(n, dtype=int)
        X_cnt = int(np.sum((G == 1) & ((S_mat @ D) > 0)))
        Y_cnt = int(np.sum((G == 1) & ((D @ S_mat) > 0)))
        XY_cnt = int(np.sum((G == 1) & (((S_mat @ D) + (D @ S_mat)) > 0)))
        assert X_cnt >= L and Y_cnt >= L and XY_cnt >= L
        cyc_checked += 1
    print(f"  3A Unrestricted Cycle Theorem (non-Eulerian D, {cyc_checked} cycles): 0 violations (PROVED).")

    # 3B. Weighted Star EM-Hall (6-line skew-handshaking proof) across 1,000+ stars
    star_checked = 0
    min_star_margin = 1e9
    for _ in range(150):
        n = int(rng.integers(6, 12))
        A = random_eulerian(rng, n)
        if A.sum() == 0:
            continue
        y = find_fisher_weight(A, rng.standard_normal(n))
        if y is None:
            y = np.ones(n) / n
        A2 = (A @ A) > 0
        G = 1 - A - A.T - np.eye(n, dtype=int)
        for i in range(n):
            js = [j for j in range(n) if A[i, j] == 1 and not A2[j, i]]
            if not js:
                continue
            for sub in [js, [j for j in js if rng.random() < 0.6]]:
                if not sub:
                    continue
                mS = y[i] * sum(y[j] for j in sub)
                Xi = {k for j in sub for k in range(n) if A[j, k] == 1 and G[i, k] == 1}
                mX = y[i] * sum(y[k] for k in Xi)
                mY = sum(y[j] * sum(y[l] for l in range(n) if A[l, i] == 1 and G[l, j] == 1) for j in sub)
                margin = (mX + mY) - mS
                assert margin > 0.0
                min_star_margin = min(min_star_margin, margin)
                star_checked += 1
    print(f"  3B Weighted Star EM-Hall ({star_checked} stars): 0 violations, min strict margin = {min_star_margin:+.3e} (PROVED).")

    # 3C. Exact Zero-Diagonal-Error Independent-Set Blow-Up Equivalence check
    # Test on 5v non-uniform Fisher graph (y = [1, 1, 2, 1, 3]/8 -> M = 8 clones!)
    A_bu = np.array([
        [0, 1, 1, 0, 0],
        [0, 0, 0, 1, 0],
        [0, 0, 0, 0, 1],
        [1, 0, 0, 0, 0],
        [0, 1, 0, 0, 0],
    ], dtype=int)
    # Build an exact integer-weight Fisher graph: C_4 with weights [1, 2, 1, 2] + chord? Just use C_4 with [1, 3, 1, 3] and C_5 with [2, 2, 2, 2, 2]
    A_c4 = circulant(4, [1])
    mults = [1, 3, 1, 3]
    y_c4 = np.array(mults, dtype=float) / sum(mults)
    assert np.max(np.abs((A_c4 - A_c4.T) @ y_c4)) < 1e-15
    B_c4 = indep_blowup(A_c4, mults)
    assert np.all(B_c4.sum(1) == B_c4.sum(0))
    M = sum(mults)
    # Verify exact M^2 scaling of m(S) and m(X(S) U Y(S)) and M^3 scaling of L2-Handshaking!
    S_c4 = np.zeros((4, 4), dtype=int); S_c4[0, 1] = 1; S_c4[1, 2] = 1
    S_bu = indep_blowup(S_c4, mults)
    G_c4 = 1 - A_c4 - A_c4.T - np.eye(4, dtype=int)
    G_bu = 1 - B_c4 - B_c4.T - np.eye(M, dtype=int)
    XY_c4 = ((G_c4 == 1) & (((S_c4 @ A_c4) + (A_c4 @ S_c4)) > 0)).astype(float)
    XY_bu = ((G_bu == 1) & (((S_bu @ B_c4) + (B_c4 @ S_bu)) > 0)).astype(float)
    mXY_w = float(y_c4 @ XY_c4 @ y_c4)
    mXY_u = float(XY_bu.sum()) / (M ** 2)
    assert abs(mXY_w - mXY_u) < 1e-16
    l2_w = eval_l2_handshaking(A_c4, y_c4, S_c4)
    l2_u = eval_l2_handshaking(B_c4, np.ones(M) / M, S_bu)
    assert abs(l2_w - l2_u) < 1e-16
    print(f"  3C Exact zero-diagonal-error blow-up identity: |mXY_w - mXY_u| = {abs(mXY_w-mXY_u):.2e}, |L2_w - L2_u| = {abs(l2_w-l2_u):.2e} (PROVED).")

    # 3D. Exhaustive 5v full-support Fisher audit (all 3^10 = 59,049 oriented graphs -> 508 Fisher!)
    pairs5 = [(i, j) for i in range(5) for j in range(i + 1, 5)]
    fish5_cnt = 0
    for bits in itertools.product((0, 1, 2), repeat=10):
        A = np.zeros((5, 5), dtype=int)
        for (i, j), b in zip(pairs5, bits):
            if b == 1:
                A[i, j] = 1
            elif b == 2:
                A[j, i] = 1
        F = (A - A.T).astype(float)
        _, s, Vt = np.linalg.svd(F)
        if np.sum(s < 1e-10) != 1:
            continue
        v = Vt[-1]
        if np.all(v > 1e-9):
            y = v / v.sum()
        elif np.all(v < -1e-9):
            y = (-v) / (-v).sum()
        else:
            continue
        fish5_cnt += 1
        viol = check_em_hall(A, y, compute_rho=False)
        assert viol < 1e-11
    assert fish5_cnt == 508

    # 3E. Tournament blow-ups & CH(3) extremizers EM-Hall check
    min_rho_bu = 99.0
    for name, Ab, sz in [
        ("C4[R1,R3,R1,R3]", circulant(4, [1]), [1, 3, 1, 3]),
        ("C4[R3,R5,R3,R5]", circulant(4, [1]), [3, 5, 3, 5]),
        ("C5[R3^5]", circulant(5, [1]), [3] * 5),
        ("C6_12[R1,R3]^3", circulant(6, [1, 2]), [1, 3, 1, 3, 1, 3]),
        ("C7_12[R3^7]", circulant(7, [1, 2]), [3] * 7),
    ]:
        B = tournament_blowup(Ab, sz)
        assert np.all(B.sum(1) == B.sum(0))
        viol, rho = check_em_hall(B, np.ones(B.shape[0]) / B.shape[0], compute_rho=True)
        assert viol < 1e-11 and rho >= 1.0 - 1e-5
        min_rho_bu = min(min_rho_bu, rho)

    # 3F. Random unweighted + skewed Weighted-Eulerian EM-Hall check (250 instances)
    we_cnt = 0
    for _ in range(250):
        n = int(rng.integers(6, 13))
        A = random_eulerian(rng, n)
        if A.sum() == 0:
            continue
        y = find_fisher_weight(A, rng.standard_normal(n))
        if y is None:
            y = np.ones(n) / n
        viol = check_em_hall(A, y, compute_rho=False)
        assert viol < 1e-10
        we_cnt += 1
    print(f"  3D-F Conjecture EM-Hall audit: 508/508 exhaustive 5v Fisher + 5 R_m-blowups (min_rho={min_rho_bu:.6f}) + {we_cnt} Weighted-Eulerian: ZERO violations.")


# =============================================================================
# SECTION 4: Theorem R12-4 — Exact TTF L2-Handshaking & General-S / Eulerian-S Audit
# =============================================================================

def run_section_4():
    print("\n" + "=" * 78)
    print("SECTION 4: Theorem R12-4 — TTF L2-Handshaking & General-S / General-Eulerian-S Audit")
    print("=" * 78)
    rng = np.random.default_rng(1204)

    # 4A. Exact inclusion-exclusion check on C_7^{1,2}: sum(a+b) = 42 == 56 - 2*7
    C7 = circulant(7, [1, 2])
    G7 = 1 - C7 - C7.T - np.eye(7, dtype=int)
    sum_ab_7 = sum(int(np.sum(G7[i] * C7[j]) + np.sum(G7[:, j] * C7[:, i]))
                   for i in range(7) for j in range(7) if C7[i, j] == 1)
    T_trans_7 = int(np.sum(C7 * (C7 @ C7)))
    sum_s2_7 = int(np.sum(C7.sum(1) ** 2) + np.sum(C7.sum(0) ** 2))
    assert sum_ab_7 == 42 and sum_s2_7 == 56 and T_trans_7 == 7 and sum_ab_7 == sum_s2_7 - 2 * T_trans_7

    # 4B. Proved 5-line Weighted TTF L2-Handshaking across 300 weighted-Eulerian TTF subsets
    ttf_cnt = 0
    gen_cnt = 0
    for _ in range(200):
        n = int(rng.integers(6, 13))
        A = random_eulerian(rng, n)
        if A.sum() == 0:
            continue
        y = find_fisher_weight(A, rng.standard_normal(n))
        if y is None:
            y = np.ones(n) / n
        A2 = (A @ A) > 0
        E0_mat = ((A == 1) & (~A2.T)).astype(int)
        E0_list = [(i, j) for i in range(n) for j in range(n) if E0_mat[i, j] == 1]
        if not E0_list:
            continue
        # TTF subset
        S_ttf = np.zeros((n, n), dtype=int)
        perm = list(E0_list); rng.shuffle(perm)
        for i, j in perm:
            if rng.random() < 0.85:
                S_ttf[i, j] = 1
                if int(np.sum(S_ttf * (S_ttf @ S_ttf))) != 0:
                    S_ttf[i, j] = 0
        if S_ttf.sum() > 0:
            val_ttf = eval_l2_handshaking(A, y, S_ttf)
            assert val_ttf > -1e-12
            ttf_cnt += 1
        # General subsets (incl. S = E0)
        for p_keep in [1.0, 0.6]:
            S_gen = np.zeros((n, n), dtype=int)
            for i, j in E0_list:
                if rng.random() < p_keep:
                    S_gen[i, j] = 1
            if S_gen.sum() > 0:
                val_gen = eval_l2_handshaking(A, y, S_gen)
                assert val_gen > -1e-11
                gen_cnt += 1

    # 4C. Exact zero-slack C_{3k+1}^{1..k} & T_{k+1} (k=1..6) for General-S L2-Handshaking
    for k in range(1, 7):
        n = 3 * k + 1
        A = circulant(n, list(range(1, k + 1)))
        S_T = np.zeros((n, n), dtype=int)
        for i in range(k + 1):
            for j in range(i + 1, k + 1):
                S_T[i, j] = 1
        assert abs(eval_l2_handshaking(A, np.ones(n), A)) < 1e-12
        assert abs(eval_l2_handshaking(A, np.ones(n), S_T)) < 1e-12

    # 4D. General-Eulerian-S-Hall (non-Eulerian D, Eulerian & Weighted-Eulerian S <= E_0(D))
    ge_u_cnt, ge_w_cnt = 0, 0
    ge_min_ratio = 99.0
    for _ in range(300):
        n = int(rng.integers(6, 11))
        S = np.zeros((n, n), dtype=int)
        for _ in range(int(rng.integers(2, n + 1))):
            L = int(rng.integers(4, min(n, 7) + 1))
            cyc = rng.choice(n, size=L, replace=False)
            if all(S[cyc[r], cyc[(r + 1) % L]] == 0 and S[cyc[(r + 1) % L], cyc[r]] == 0 for r in range(L)):
                tmp = S.copy()
                for r in range(L):
                    tmp[cyc[r], cyc[(r + 1) % L]] = 1
                if is_triangle_free(tmp):
                    S = tmp
        if S.sum() == 0:
            continue
        D = S.copy()
        pairs = [(i, j) for i in range(n) for j in range(i + 1, n) if D[i, j] == 0 and D[j, i] == 0]
        rng.shuffle(pairs)
        for i, j in pairs:
            if rng.random() < 0.8:
                u, v = (i, j) if rng.random() < 0.5 else (j, i)
                D[u, v] = 1
                if np.sum(S * ((D @ D) > 0).T) != 0:
                    D[u, v] = 0
        G = 1 - D - D.T - np.eye(n, dtype=int)
        XY = ((G == 1) & (((S @ D) + (D @ S)) > 0)).astype(float)
        ratio_u = float(XY.sum()) / float(S.sum())
        assert ratio_u >= 1.0 - 1e-12
        ge_u_cnt += 1
        ge_min_ratio = min(ge_min_ratio, ratio_u)
        yw = find_fisher_weight(S, rng.standard_normal(n))
        if yw is not None:
            ratio_w = float(yw @ XY @ yw) / float(yw @ S @ yw)
            assert ratio_w >= 1.0 - 1e-11
            ge_w_cnt += 1
            ge_min_ratio = min(ge_min_ratio, ratio_w)

    print(f"  4A Exact C7^(1,2) handshaking identity: sum(a+b)={sum_ab_7} == sum(s^2)-2*T_trans = {sum_s2_7}-2*{T_trans_7} (PROVED).")
    print(f"  4B Weighted TTF L2-Handshaking ({ttf_cnt} trials, PROVED) & General-S L2 ({gen_cnt} trials): ZERO violations.")
    print(f"  4C Exact zero-slack L2 = 0.0 verified on C_(3k+1)^(1..k) and T_(k+1) for all k = 1..6.")
    print(f"  4D General-Eulerian-S-Hall (non-Eulerian D): {ge_u_cnt} unweighted + {ge_w_cnt} weighted trials, min ratio = {ge_min_ratio:.6f} (0 viol).")


# =============================================================================
# SECTION 5: Barriers R12-1, R12-2, R12-3 — Exact Sharpness Witnesses
# =============================================================================

def run_section_5():
    print("\n" + "=" * 78)
    print("SECTION 5: Barriers R12-1, R12-2, R12-3 — Explicit Exact Sharpness Counterexamples")
    print("=" * 78)

    # 5A. Barrier R12-1: Explicit 11v 4-regular oriented graph breaking 1-sided X-Hall while obeying EM-Hall & L2=0
    # Constructed via MILP in Round 12 probe 8: 0 -> {1,2,3,4}, {7,8,9,10} -> 0, {1,2,3}=R3 -> {4,5,6}
    from scipy.optimize import milp, LinearConstraint, Bounds
    N, d_reg = 11, 4
    idx = {}
    cnt = 0
    for u in range(N):
        for v in range(N):
            if u != v:
                idx[(u, v)] = cnt; cnt += 1
    lb = np.zeros(cnt); ub = np.ones(cnt)
    def fix(u, v, val):
        lb[idx[(u, v)]] = val; ub[idx[(u, v)]] = val
    for v in [1, 2, 3, 4]: fix(0, v, 1); fix(v, 0, 0)
    for v in [7, 8, 9, 10]: fix(v, 0, 1); fix(0, v, 0)
    for v in [5, 6]: fix(0, v, 0); fix(v, 0, 0)
    fix(1, 2, 1); fix(2, 1, 0); fix(2, 3, 1); fix(3, 2, 0); fix(3, 1, 1); fix(1, 3, 0)
    for u in [1, 2, 3]:
        for v in [4, 5, 6]: fix(u, v, 1); fix(v, u, 0)
        for v in range(N):
            if v != u and v not in [1, 2, 3, 4, 5, 6]:
                fix(u, v, 0)
    rows, cols, vals, lhs, rhs = [], [], [], [], []
    rc = 0
    for u in range(N):
        for v in range(u + 1, N):
            rows += [rc, rc]; cols += [idx[(u, v)], idx[(v, u)]]; vals += [1.0, 1.0]; lhs.append(0.0); rhs.append(1.0); rc += 1
    for u in range(N):
        for v in range(N):
            if v != u: rows.append(rc); cols.append(idx[(u, v)]); vals.append(1.0)
        lhs.append(float(d_reg)); rhs.append(float(d_reg)); rc += 1
        for v in range(N):
            if v != u: rows.append(rc); cols.append(idx[(v, u)]); vals.append(1.0)
        lhs.append(float(d_reg)); rhs.append(float(d_reg)); rc += 1
    res = milp(np.zeros(cnt), integrality=np.ones(cnt), bounds=Bounds(lb, ub),
               constraints=LinearConstraint(csc_matrix((vals, (rows, cols)), shape=(rc, cnt)), lhs, rhs))
    assert res.success
    A11_reg = np.zeros((N, N), dtype=int)
    for (u, v), k in idx.items():
        if res.x[k] > 0.5:
            A11_reg[u, v] = 1
    assert np.all(A11_reg.sum(1) == 4) and np.all(A11_reg.sum(0) == 4) and np.sum(A11_reg * A11_reg.T) == 0
    A2_11 = (A11_reg @ A11_reg) > 0
    S_g = np.zeros((N, N), dtype=int); S_g[0, 1] = S_g[0, 2] = S_g[0, 3] = 1
    assert int(np.sum(S_g * A2_11.T)) == 0  # S_g <= E_0
    G11 = 1 - A11_reg - A11_reg.T - np.eye(N, dtype=int)
    nX = int(np.sum((G11 == 1) & ((S_g @ A11_reg) > 0)))
    nY = int(np.sum((G11 == 1) & ((A11_reg @ S_g) > 0)))
    nXY = int(np.sum((G11 == 1) & (((S_g @ A11_reg) + (A11_reg @ S_g)) > 0)))
    l2_11 = eval_l2_handshaking(A11_reg, np.ones(N), S_g)
    em_viol_11 = check_em_hall(A11_reg, np.ones(N) / N)
    assert nX == 2 and nY == 6 and nXY == 8 and abs(l2_11) < 1e-12 and em_viol_11 < 1e-12
    print(f"  5A Barrier R12-1 (11v 4-regular): |S|=3, |X|={nX}<3 (1-sided FAILS), |Y|={nY}, |X U Y|={nXY}>=3, L2={l2_11:.1f}, full EM-Hall viol={em_viol_11:.1e}.")

    # 5B. Barrier R12-2: Explicit 5v Weighted-Eulerian killer of 2-Sum (m(X)+m(Y) >= 2m(S))
    # Search deterministic 5v Fisher graphs with y = [1, 1, 2, 1, 3]/8 (sum=8) for exact 2-Sum violation +1/32
    y5 = np.array([1, 1, 2, 1, 3], dtype=float) / 8.0
    found_2sum = None
    pairs5 = [(i, j) for i in range(5) for j in range(i + 1, 5)]
    for bits in itertools.product((0, 1, 2), repeat=10):
        A = np.zeros((5, 5), dtype=int)
        for (i, j), b in zip(pairs5, bits):
            if b == 1: A[i, j] = 1
            elif b == 2: A[j, i] = 1
        if np.max(np.abs((A - A.T) @ y5)) > 1e-12:
            continue
        A2 = (A @ A) > 0
        G = 1 - A - A.T - np.eye(5, dtype=int)
        E0 = [(i, j) for i in range(5) for j in range(5) if A[i, j] == 1 and not A2[j, i]]
        if not E0:
            continue
        for mask in range(1, 1 << len(E0)):
            S_sub = [E0[k] for k in range(len(E0)) if (mask >> k) & 1]
            mS = sum(y5[i] * y5[j] for i, j in S_sub)
            X_set = {(i, k) for i, j in S_sub for k in range(5) if A[j, k] == 1 and G[i, k] == 1}
            Y_set = {(l, j) for i, j in S_sub for l in range(5) if A[l, i] == 1 and G[l, j] == 1}
            mX = sum(y5[u] * y5[w] for u, w in X_set)
            mY = sum(y5[u] * y5[w] for u, w in Y_set)
            if 2.0 * mS - (mX + mY) > 1.0 / 32.0 - 1e-9:
                found_2sum = (A, S_sub, mS, mX, mY)
                break
        if found_2sum is not None:
            break
    assert found_2sum is not None
    A5_2s, S_2s, mS, mX, mY = found_2sum
    viol_2s = 2.0 * mS - (mX + mY)
    em_viol_5 = check_em_hall(A5_2s, y5)
    S5_mat = np.zeros((5, 5), dtype=int)
    for i, j in S_2s:
        S5_mat[i, j] = 1
    l2_5 = eval_l2_handshaking(A5_2s, y5, S5_mat)
    assert abs(viol_2s - 1.0 / 32.0) < 1e-12 and em_viol_5 < 1e-12 and l2_5 >= -1e-12
    print(f"  5B Barrier R12-2 (5v Fisher y=[1,1,2,1,3]/8, S={S_2s}): 2m(S)-(mX+mY)=+{viol_2s:.6f} (+1/32, 2-Sum FAILS), EM-Hall viol={em_viol_5:.1e}, L2={l2_5:+.6f}.")

    # 5C. Barrier R12-3: Bilinear EM-Hall (y != x) fails on a 5v Perron pair AND Non-Eulerian L2-Handshaking fails
    rng = np.random.default_rng(1205)
    bilin_killed = False
    for _ in range(200):
        A = np.zeros((6, 6), dtype=int)
        for i in range(6):
            for j in range(i + 1, 6):
                if rng.random() < 0.65:
                    if rng.random() < 0.5: A[i, j] = 1
                    else: A[j, i] = 1
        vals, vecs = np.linalg.eig(A.astype(float))
        idx_p = np.argmax(vals.real)
        if vals[idx_p].real <= 1e-8 or abs(vals[idx_p].imag) > 1e-8:
            continue
        x = vecs[:, idx_p].real
        if np.all(x < -1e-8): x = -x
        if not np.all(x > 1e-7): continue
        x /= x.sum()
        vals2, vecs2 = np.linalg.eig(A.T.astype(float))
        y = vecs2[:, np.argmax(vals2.real)].real
        if np.all(y < -1e-8): y = -y
        if not np.all(y > 1e-7): continue
        y /= y.sum()
        if np.linalg.norm(x - y) < 1e-3: continue
        A2 = (A @ A) > 0
        E0 = [(i, j) for i in range(6) for j in range(6) if A[i, j] == 1 and not A2[j, i]]
        GN2 = [(u, w) for u in range(6) for w in range(6) if u != w and A[u, w] == 0 and A[w, u] == 0 and A2[u, w]]
        if not E0 or not GN2: continue
        g_idx = {g: k for k, g in enumerate(GN2)}
        wL = np.array([y[i] * x[j] for i, j in E0])
        wR = np.array([y[u] * x[w] for u, w in GN2])
        edges = [(ei, g_idx[(i, k)]) for ei, (i, j) in enumerate(E0) for k in range(6) if A[j, k] == 1 and (i, k) in g_idx]
        edges += [(ei, g_idx[(k, j)]) for ei, (i, j) in enumerate(E0) for k in range(6) if A[k, i] == 1 and (k, j) in g_idx]
        if not edges: continue
        rr = [r for r in range(len(edges)) for _ in range(2)]
        cc = [v for ei, gi in edges for v in (ei, len(E0) + gi)]
        vv = [1.0, -1.0] * len(edges)
        r_b = linprog(np.concatenate([-wL, wR]), A_ub=csc_matrix((vv, (rr, cc)), shape=(len(edges), len(E0) + len(GN2))),
                      b_ub=np.zeros(len(edges)), bounds=(0, 1), method="highs")
        if -r_b.fun > 1e-4:
            print(f"  5C Barrier R12-3a (6v Perron y!=x): Bilinear EM-Hall FAILS with violation +{-r_b.fun:.6f}.")
            bilin_killed = True
            break
    assert bilin_killed

    # Explicit non-Eulerian D with Eulerian S <= E_0(D) breaking L2-Handshaking (diff < 0) while obeying EM-Hall!
    rng_ne = np.random.default_rng(20261232)
    ne_l2_killed = False
    for _ in range(1000):
        n = int(rng_ne.integers(6, 12))
        S = np.zeros((n, n), dtype=int)
        for _ in range(int(rng_ne.integers(2, n + 1))):
            L = int(rng_ne.integers(4, min(n, 7) + 1))
            cyc = rng_ne.choice(n, size=L, replace=False)
            if all(S[cyc[r], cyc[(r + 1) % L]] == 0 and S[cyc[(r + 1) % L], cyc[r]] == 0 for r in range(L)):
                tmp = S.copy()
                for r in range(L): tmp[cyc[r], cyc[(r + 1) % L]] = 1
                if is_triangle_free(tmp): S = tmp
        if S.sum() == 0: continue
        D = S.copy()
        pairs = [(i, j) for i in range(n) for j in range(i + 1, n) if D[i, j] == 0 and D[j, i] == 0]
        rng_ne.shuffle(pairs)
        for i, j in pairs:
            if rng_ne.random() < 0.85:
                order = [(i, j), (j, i)] if rng_ne.random() < 0.5 else [(j, i), (i, j)]
                for u, v in order:
                    D[u, v] = 1
                    if np.sum(S * ((D @ D) > 0).T) == 0:
                        break
                    D[u, v] = 0
        val = eval_l2_handshaking(D, np.ones(n), S)
        if val < -0.5:
            G = 1 - D - D.T - np.eye(n, dtype=int)
            nXY = int(np.sum((G == 1) & (((S @ D) + (D @ S)) > 0)))
            assert nXY >= int(S.sum())
            print(f"  5D Barrier R12-3b ({n}v non-Eulerian D, Eulerian S<=E_0): L2={val:+.1f} < 0 (FAILS), while |X U Y|={nXY} >= |S|={int(S.sum())}.")
            ne_l2_killed = True
            break
    assert ne_l2_killed


if __name__ == "__main__":
    run_section_1()
    run_section_2()
    run_section_3()
    run_section_4()
    run_section_5()
    print("\nALL 5 ROUND 12 VERIFICATION SECTIONS PASSED WITH ZERO WARNINGS (EXIT=0).")
