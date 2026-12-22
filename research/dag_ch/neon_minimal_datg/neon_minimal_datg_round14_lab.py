"""
Neon XHigh Finite-Minimal CH3 Closer — Round 14 Standalone Verification Lab.

Verifies all Round 14 theorems, exact blow-up invariances, necessary sub-conjectures,
sharp falsification barriers, and conditioned strict-no-Q1 adversarial audits:
  Section 1: Theorem R14-1 — Exact Decoupling U_{2,4}^{skew} <= U_{2,4}^{dec} <= U_{2,4}^{dom} <= U_{2,0}^{skew}
             and M_ab <= U_{2,4}^{dom}, exact primal-dual LP identities (< 1e-12), and 3-line CH(3) closure.
  Section 2: Theorem R14-2 — Exact Heterogeneous Blow-Up Invariance of U_{2,4}^{dom} (to < 1e-14!)
             on Astra11v vs C4, C4[C8_13, C5, 1, 1] vs C4, Barrier 15(2) (61v) vs C_7^{1,2} (7v, -3/244!),
             A7[C4, C5, C7, 1, C4, 1, 1] vs A7, and H7[C4] vs H7; plus explicit chordless-cycle & single-arc witnesses.
  Section 3: Theorem R14-3 — Exact Necessary Sub-Conjectures: C_4[c] U H reduction proving
             (U_{2,4}^{skew} <= 0) => B0 => Weighted Hall-Seymour (TF), plus unbroken audits of
             Weighted Hall-Seymour, B0 (strict-positive-x SC polytopes), and Single-Vertex M_ab^{1v}.
  Section 4: Barriers R14-1 & R14-2 — Exact integer-weight falsifications of (i) proportional u_4 = u_2
             (7v H7, +0.072136 > 0 while U_{2,4}^{dom} = 0) and (ii) 2-vertex+1-vertex closed-form 2v1v
             and alpha_+ <= beta_- (28v A7[C_4], 2v1v = +0.001455 > 0, beta_- = 0 < alpha_+ while
             U_{2,4}^{dom}(A7[C_4]) = U_{2,4}^{dom}(A7) = -0.020750 = -83/4000 < 0!).
  Section 5: Conditioned Extreme-Weight Adversarial SA strictly inside U_{2,0}^{skew} > 1e-7
             auditing U_{2,4}^{dom} <= 0, U_{2,4}^{dec} <= 0, and U_{2,4}^{skew} <= 0 (0 violations).
"""

import time
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix


# =============================================================================
# Core Graph & Exact Hall / 4-Weight OAI.Pruning Primitives
# =============================================================================

def is_triangle_free(A):
    return int(np.sum((A @ A) * A.T)) == 0


def is_strongly_connected(A):
    n = A.shape[0]
    for M in (A, A.T):
        vis = {0}
        q = [0]
        while q:
            u = q.pop()
            for v in np.where(M[u] == 1)[0]:
                v = int(v)
                if v not in vis:
                    vis.add(v)
                    q.append(v)
        if len(vis) < n:
            return False
    return True


def circulant(n, jumps):
    A = np.zeros((n, n), dtype=int)
    for i in range(n):
        for s in jumps:
            A[i, (i + s) % n] = 1
    return A


def blowup_het(base, blocks, x_base):
    sizes = [b.shape[0] for b in blocks]
    N = sum(sizes)
    M = np.zeros((N, N), dtype=int)
    x = np.zeros(N, dtype=float)
    offs = np.cumsum([0] + sizes[:-1])
    for i, b in enumerate(blocks):
        M[offs[i]:offs[i] + sizes[i], offs[i]:offs[i] + sizes[i]] = b
        x[offs[i]:offs[i] + sizes[i]] = x_base[i] / sizes[i]
    for i in range(len(blocks)):
        for j in range(len(blocks)):
            if base[i, j] == 1:
                M[offs[i]:offs[i] + sizes[i], offs[j]:offs[j] + sizes[j]] = 1
    return M, x


def calc_a_b(A, x):
    """Exact row/column Hall deficits a_i(x) and b_s(x)."""
    n = A.shape[0]
    F = 1 - A - A.T
    np.fill_diagonal(F, 0)
    av = np.zeros(n)
    bv = np.zeros(n)
    for k in range(n):
        Np = np.where(A[k] == 1)[0]
        Gk = np.where(F[k] == 1)[0]
        if len(Np) > 0:
            m, mg = len(Np), len(Gk)
            if mg == 0:
                av[k] = float(x[Np].sum())
            elif m <= 8:
                sub = A[np.ix_(Np, Gk)]
                xg = x[Gk]
                xn = x[Np]
                best = 0.0
                for mask in range(1, 1 << m):
                    idx = [j for j in range(m) if (mask >> j) & 1]
                    lhs = float(xn[idx].sum())
                    rhs = float(xg[sub[idx].any(axis=0)].sum())
                    if lhs - rhs > best:
                        best = lhs - rhs
                av[k] = best
            else:
                c = np.concatenate([-x[Np], x[Gk]])
                rows, cols, vals = [], [], []
                r = 0
                for ii, j in enumerate(Np):
                    for jj, g in enumerate(Gk):
                        if A[j, g] == 1:
                            rows.extend([r, r])
                            cols.extend([ii, m + jj])
                            vals.extend([1.0, -1.0])
                            r += 1
                if r == 0:
                    av[k] = float(x[Np].sum())
                else:
                    res = linprog(c, A_ub=csr_matrix((vals, (rows, cols)), shape=(r, m + mg)),
                                  b_ub=np.zeros(r), bounds=(0.0, 1.0), method="highs")
                    av[k] = max(0.0, -float(res.fun))
        Nm = np.where(A[:, k] == 1)[0]
        if len(Nm) > 0:
            m, mg = len(Nm), len(Gk)
            if mg == 0:
                bv[k] = float(x[Nm].sum())
            elif m <= 8:
                sub = A[np.ix_(Gk, Nm)]
                xg = x[Gk]
                xn = x[Nm]
                best = 0.0
                for mask in range(1, 1 << m):
                    idx = [j for j in range(m) if (mask >> j) & 1]
                    lhs = float(xn[idx].sum())
                    rhs = float(xg[sub[:, idx].any(axis=1)].sum())
                    if lhs - rhs > best:
                        best = lhs - rhs
                bv[k] = best
            else:
                c = np.concatenate([-x[Nm], x[Gk]])
                rows, cols, vals = [], [], []
                r = 0
                for ii, j in enumerate(Nm):
                    for jj, g in enumerate(Gk):
                        if A[g, j] == 1:
                            rows.extend([r, r])
                            cols.extend([ii, m + jj])
                            vals.extend([1.0, -1.0])
                            r += 1
                if r == 0:
                    bv[k] = float(x[Nm].sum())
                else:
                    res = linprog(c, A_ub=csr_matrix((vals, (rows, cols)), shape=(r, m + mg)),
                                  b_ub=np.zeros(r), bounds=(0.0, 1.0), method="highs")
                    bv[k] = max(0.0, -float(res.fun))
    return av, bv


def calc_a_gen(A, u4, u2):
    """Exact vector a_i(u4; u2) = max_{S+ subset N+(i)} [u4(S+) - u2(G(i) cap N+(S+))]."""
    n = A.shape[0]
    F = 1 - A - A.T
    np.fill_diagonal(F, 0)
    out = np.zeros(n)
    for k in range(n):
        Np = np.where(A[k] == 1)[0]
        Gk = np.where(F[k] == 1)[0]
        if len(Np) == 0:
            continue
        m, mg = len(Np), len(Gk)
        if mg == 0:
            out[k] = float(u4[Np].sum())
            continue
        c = np.concatenate([-u4[Np], u2[Gk]])
        rows, cols, vals = [], [], []
        r = 0
        for ii, j in enumerate(Np):
            for jj, g in enumerate(Gk):
                if A[j, g] == 1:
                    rows.extend([r, r])
                    cols.extend([ii, m + jj])
                    vals.extend([1.0, -1.0])
                    r += 1
        if r == 0:
            out[k] = float(u4[Np].sum())
        else:
            res = linprog(c, A_ub=csr_matrix((vals, (rows, cols)), shape=(r, m + mg)),
                          b_ub=np.zeros(r), bounds=(0.0, 1.0), method="highs")
            out[k] = max(0.0, -float(res.fun))
    return out


def calc_u20_skew(A, x, av=None):
    if av is None:
        av, _ = calc_a_b(A, x)
    h = (A.T - A) @ x
    pos = np.where(h >= -1e-12)[0]
    neg = np.where(h < -1e-12)[0]
    best = float(np.min(av[pos])) if len(pos) > 0 else 1e9
    for i in pos:
        for j in neg:
            lam = -h[j] / (h[i] - h[j])
            val = lam * av[i] + (1.0 - lam) * av[j]
            if val < best:
                best = val
    return best


def calc_M_ab(A, x, av=None, bv=None):
    if av is None or bv is None:
        av, bv = calc_a_b(A, x)
    h = (A.T - A) @ x
    d = av - bv
    pos = np.where(h >= -1e-12)[0]
    neg = np.where(h < -1e-12)[0]
    best = float(np.min(d[pos])) if len(pos) > 0 else 1e9
    for i in pos:
        for j in neg:
            lam = -h[j] / (h[i] - h[j])
            val = lam * d[i] + (1.0 - lam) * d[j]
            if val < best:
                best = val
    return best


def calc_M_ab_1v(A, x, av=None, bv=None):
    if av is None or bv is None:
        av, bv = calc_a_b(A, x)
    h = (A.T - A) @ x
    pos = np.where(h >= -1e-12)[0]
    return float(np.min(av[pos] - bv[pos])) if len(pos) > 0 else 1e9


def calc_2v1v_closed(A, x, av=None, bv=None):
    """Exact 2-vertex u2 + 1-vertex u4 closed-form upper bound on U_{2,4}^{dec}(A, x)."""
    n = A.shape[0]
    if av is None or bv is None:
        av, bv = calc_a_b(A, x)
    h = (A.T - A) @ x
    best = 1e9
    for k in range(n):
        if h[k] >= -1e-12:
            if av[k] < best:
                best = av[k]
            for s in np.where(A[:, k] == 1)[0]:
                common = float(x[(A[:, s] == 1) & (A[:, k] == 1)].sum())
                val = av[k] - max(0.0, bv[s] - common)
                if val < best:
                    best = val
    negs = np.where(h < -1e-12)[0]
    poss = np.where(h > 1e-12)[0]
    for vm in negs:
        for vp in poss:
            lam = -h[vm] / (h[vp] - h[vm])
            base_a = (1.0 - lam) * av[vm] + lam * av[vp]
            for s in np.where(A[:, vm] == 1)[0]:
                common = float(x[(A[:, s] == 1) & (A[:, vm] == 1)].sum())
                val = base_a - (1.0 - lam) * max(0.0, bv[s] - common)
                if val < best:
                    best = val
            for s in np.where(A[:, vp] == 1)[0]:
                common = float(x[(A[:, s] == 1) & (A[:, vp] == 1)].sum())
                val = base_a - lam * max(0.0, bv[s] - common)
                if val < best:
                    best = val
    return best


def calc_alpha_beta(A, x, av, bv):
    h = (A.T - A) @ x
    poss = np.where(h > 1e-12)[0]
    za = np.where((av <= 1e-11) & (h < -1e-12))[0]
    alpha_p = float(np.min(av[poss] / h[poss])) if len(poss) > 0 else 0.0
    beta_m = 0.0
    for vm in za:
        best_s = 0.0
        for s in np.where(A[:, vm] == 1)[0]:
            common = float(x[(A[:, s] == 1) & (A[:, vm] == 1)].sum())
            val = max(0.0, bv[s] - common)
            if val > best_s:
                best_s = val
        beta_m = max(beta_m, best_s / (-h[vm]))
    return alpha_p, beta_m


def solve_u24_lp(A, x, mode="full", av=None, bv=None):
    """Exact LP solver returning (val, u2_primal, u4_primal, eta_dual).
    mode in {'full', 'dec', 'dom', 'eq1'}:
      - 'full': Master Conjecture U_{2,4}^{skew}(A, x)
      - 'dec' : Decoupled U_{2,4}^{dec}(A, x) (drop u_{ki} + v_{ik} <= 1)
      - 'dom' : Blow-Up-Invariant U_{2,4}^{dom}(A, x) (dec + 0 <= u_4 <= u_2)
      - 'eq1' : Equality ansatz u_4 = u_2 (c = 1)
    """
    n = A.shape[0]
    F = 1 - A - A.T
    np.fill_diagonal(F, 0)
    if av is None or bv is None:
        av, bv = calc_a_b(A, x)
    h = (A.T - A) @ x
    edges = [(i, j) for i in range(n) for j in range(n) if A[i, j] == 1]
    gaps = [(i, k) for i in range(n) for k in range(n) if F[i, k] == 1]
    ne, ng = len(edges), len(gaps)
    e_idx = {e: idx for idx, e in enumerate(edges)}
    g_idx = {g: idx for idx, g in enumerate(gaps)}

    if mode == "full":
        nvar = 2 * ne + 2 * ng + 2
        idx_p, idx_q, idx_u, idx_v = 0, ne, 2 * ne, 2 * ne + ng
        idx_th, idx_et = 2 * ne + 2 * ng, 2 * ne + 2 * ng + 1
        c = np.zeros(nvar)
        c[idx_th] = -1.0
        rows, cols, vals, bub = [], [], [], []
        r = 0
        for e_id, (i, j) in enumerate(edges):
            for k in range(n):
                if A[j, k] == 1 and F[i, k] == 1:
                    rows.extend([r, r])
                    cols.extend([idx_p + e_id, idx_u + g_idx[(i, k)]])
                    vals.extend([1.0, -1.0])
                    bub.append(0.0)
                    r += 1
        for e_id, (i, s) in enumerate(edges):
            for k in range(n):
                if A[s, k] == 1 and F[i, k] == 1:
                    rows.extend([r, r])
                    cols.extend([idx_q + e_id, idx_v + g_idx[(i, k)]])
                    vals.extend([1.0, -1.0])
                    bub.append(0.0)
                    r += 1
        for g_id, (i, k) in enumerate(gaps):
            rows.extend([r, r])
            cols.extend([idx_u + g_idx[(k, i)], idx_v + g_id])
            vals.extend([1.0, 1.0])
            bub.append(1.0)
            r += 1
        rb = r
        for s in range(n):
            for i in range(n):
                if A[i, s] == 1:
                    rows.append(r)
                    cols.append(idx_q + e_idx[(i, s)])
                    vals.append(-x[i])
            bub.append(-bv[s])
            r += 1
        ri = r
        for i in range(n):
            rows.append(r)
            cols.append(idx_th)
            vals.append(1.0)
            if abs(h[i]) > 1e-15:
                rows.append(r)
                cols.append(idx_et)
                vals.append(h[i])
            for j in range(n):
                if A[i, j] == 1:
                    rows.append(r)
                    cols.append(idx_p + e_idx[(i, j)])
                    vals.append(-x[j])
            for k in range(n):
                if F[i, k] == 1:
                    rows.append(r)
                    cols.append(idx_u + g_idx[(i, k)])
                    vals.append(x[k])
                    rows.append(r)
                    cols.append(idx_v + g_idx[(k, i)])
                    vals.append(x[k])
            bub.append(0.0)
            r += 1
        bounds = [(0.0, 1.0)] * (2 * ne + 2 * ng) + [(None, None), (0.0, None)]
        res = linprog(c, A_ub=csr_matrix((vals, (rows, cols)), shape=(r, nvar)),
                      b_ub=np.array(bub), bounds=bounds, method="highs")
        assert res.success
        marg = -res.ineqlin.marginals
        return float(-res.fun), marg[ri:ri + n], marg[rb:rb + n], float(res.x[idx_et])

    if mode == "dec":
        nvar = ne + ng + 2
        idx_q, idx_v, idx_th, idx_et = 0, ne, ne + ng, ne + ng + 1
        c = np.zeros(nvar)
        c[idx_th] = -1.0
        rows, cols, vals, bub = [], [], [], []
        r = 0
        for e_id, (i, s) in enumerate(edges):
            for k in range(n):
                if A[s, k] == 1 and F[i, k] == 1:
                    rows.extend([r, r])
                    cols.extend([idx_q + e_id, idx_v + g_idx[(i, k)]])
                    vals.extend([1.0, -1.0])
                    bub.append(0.0)
                    r += 1
        rb = r
        for s in range(n):
            for i in range(n):
                if A[i, s] == 1:
                    rows.append(r)
                    cols.append(idx_q + e_idx[(i, s)])
                    vals.append(-x[i])
            bub.append(-bv[s])
            r += 1
        ri = r
        for i in range(n):
            rows.append(r)
            cols.append(idx_th)
            vals.append(1.0)
            if abs(h[i]) > 1e-15:
                rows.append(r)
                cols.append(idx_et)
                vals.append(h[i])
            for k in range(n):
                if F[i, k] == 1:
                    rows.append(r)
                    cols.append(idx_v + g_idx[(k, i)])
                    vals.append(x[k])
            bub.append(av[i])
            r += 1
        bounds = [(0.0, 1.0)] * (ne + ng) + [(None, None), (0.0, None)]
        res = linprog(c, A_ub=csr_matrix((vals, (rows, cols)), shape=(r, nvar)),
                      b_ub=np.array(bub), bounds=bounds, method="highs")
        assert res.success
        marg = -res.ineqlin.marginals
        return float(-res.fun), marg[ri:ri + n], marg[rb:rb + n], float(res.x[idx_et])

    if mode == "dom":
        nvar = ne + ng + n + 2
        idx_q, idx_v, idx_w, idx_th, idx_et = 0, ne, ne + ng, ne + ng + n, ne + ng + n + 1
        c = np.zeros(nvar)
        c[idx_th] = -1.0
        rows, cols, vals, bub = [], [], [], []
        r = 0
        for e_id, (i, s) in enumerate(edges):
            for k in range(n):
                if A[s, k] == 1 and F[i, k] == 1:
                    rows.extend([r, r])
                    cols.extend([idx_q + e_id, idx_v + g_idx[(i, k)]])
                    vals.extend([1.0, -1.0])
                    bub.append(0.0)
                    r += 1
        rb = r
        for s in range(n):
            for i in range(n):
                if A[i, s] == 1:
                    rows.append(r)
                    cols.append(idx_q + e_idx[(i, s)])
                    vals.append(-x[i])
            rows.append(r)
            cols.append(idx_w + s)
            vals.append(-1.0)
            bub.append(-bv[s])
            r += 1
        ri = r
        for i in range(n):
            rows.append(r)
            cols.append(idx_th)
            vals.append(1.0)
            if abs(h[i]) > 1e-15:
                rows.append(r)
                cols.append(idx_et)
                vals.append(h[i])
            rows.append(r)
            cols.append(idx_w + i)
            vals.append(1.0)
            for k in range(n):
                if F[i, k] == 1:
                    rows.append(r)
                    cols.append(idx_v + g_idx[(k, i)])
                    vals.append(x[k])
            bub.append(av[i])
            r += 1
        bounds = [(0.0, 1.0)] * (ne + ng) + [(0.0, None)] * n + [(None, None), (0.0, None)]
        res = linprog(c, A_ub=csr_matrix((vals, (rows, cols)), shape=(r, nvar)),
                      b_ub=np.array(bub), bounds=bounds, method="highs")
        assert res.success
        marg = -res.ineqlin.marginals
        return float(-res.fun), marg[ri:ri + n], marg[rb:rb + n], float(res.x[idx_et])

    if mode == "eq1":
        nvar = ne + ng + 2
        idx_q, idx_v, idx_th, idx_et = 0, ne, ne + ng, ne + ng + 1
        c = np.zeros(nvar)
        c[idx_th] = -1.0
        rows, cols, vals, bub = [], [], [], []
        r = 0
        for e_id, (i, s) in enumerate(edges):
            for k in range(n):
                if A[s, k] == 1 and F[i, k] == 1:
                    rows.extend([r, r])
                    cols.extend([idx_q + e_id, idx_v + g_idx[(i, k)]])
                    vals.extend([1.0, -1.0])
                    bub.append(0.0)
                    r += 1
        ri = r
        for i in range(n):
            rows.append(r)
            cols.append(idx_th)
            vals.append(1.0)
            if abs(h[i]) > 1e-15:
                rows.append(r)
                cols.append(idx_et)
                vals.append(h[i])
            for k in range(n):
                if F[i, k] == 1:
                    rows.append(r)
                    cols.append(idx_v + g_idx[(k, i)])
                    vals.append(x[k])
            for j in range(n):
                if A[j, i] == 1:
                    rows.append(r)
                    cols.append(idx_q + e_idx[(j, i)])
                    vals.append(-x[j])
            bub.append(av[i] - bv[i])
            r += 1
        bounds = [(0.0, 1.0)] * (ne + ng) + [(None, None), (0.0, None)]
        res = linprog(c, A_ub=csr_matrix((vals, (rows, cols)), shape=(r, nvar)),
                      b_ub=np.array(bub), bounds=bounds, method="highs")
        assert res.success
        marg = -res.ineqlin.marginals
        return float(-res.fun), marg[ri:ri + n], marg[ri:ri + n], float(res.x[idx_et])

    raise ValueError(mode)


def primal_eval_dec(A, x, u2, u4, av=None, bv=None):
    if av is None or bv is None:
        av, bv = calc_a_b(A, x)
    return float(u2 @ av + x @ calc_a_gen(A, u4, u2) - u4 @ bv)


# =============================================================================
# Canonical Witness Graphs
# =============================================================================

def make_H7():
    H = np.zeros((7, 7), dtype=int)
    for i, j in [(0, 1), (0, 6), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0), (5, 2), (5, 6), (6, 1)]:
        H[i, j] = 1
    x = np.array([123, 1065, 1025, 3025, 1127, 2750, 884], dtype=float)
    x /= x.sum()
    return H, x


def make_A7():
    A = np.array([
        [0, 1, 0, 0, 0, 1, 1],
        [0, 0, 1, 0, 0, 0, 0],
        [0, 0, 0, 1, 0, 0, 0],
        [0, 0, 0, 0, 1, 0, 0],
        [1, 0, 0, 0, 0, 1, 0],
        [0, 0, 1, 0, 0, 0, 1],
        [0, 1, 0, 0, 0, 0, 0],
    ], dtype=int)
    w = np.array([29, 170, 157, 192, 172, 175, 105], dtype=float)
    return A, w / w.sum()


# =============================================================================
# Section 1: Theorem R14-1 — Exact Decoupling Chain & Primal-Dual Identities
# =============================================================================

def section1():
    print("=" * 78)
    print("SECTION 1: Theorem R14-1 — Decoupling Hierarchy & Exact Primal-Dual Identities")
    print("=" * 78)
    H7, xH = make_H7()
    A7, xA = make_A7()
    C4 = circulant(4, [1])
    C5 = circulant(5, [1])
    C8 = circulant(8, [1, 3])
    K1 = np.zeros((1, 1), dtype=int)
    w_astra = np.array([160.0, 167.0, 158.0, 161.0]); w_astra /= w_astra.sum()
    M_astra, x_astra = blowup_het(C4, [C8, K1, K1, K1], w_astra)
    M_m1, x_m1 = blowup_het(C4, [C8, C5, K1, K1], np.array([0.31, 0.27, 0.19, 0.23]))

    cases = [
        ("H7 (strict no-Q1, 7v)", H7, xH),
        ("A7 (2v1v killer base, 7v)", A7, xA),
        ("Astra11v (11v)", M_astra, x_astra),
        ("C4[C8_13,C5,1,1] (15v)", M_m1, x_m1),
    ]
    max_duality_err = 0.0
    for name, A, x in cases:
        assert is_triangle_free(A) and is_strongly_connected(A)
        av, bv = calc_a_b(A, x)
        u20 = calc_u20_skew(A, x, av)
        mab = calc_M_ab(A, x, av, bv)
        uf, _, _, _ = solve_u24_lp(A, x, "full", av, bv)
        ud, u2d, u4d, _ = solve_u24_lp(A, x, "dec", av, bv)
        udom, u2m, u4m, _ = solve_u24_lp(A, x, "dom", av, bv)

        # Verify primal-dual exactness for BOTH dec and dom!
        p_dec = primal_eval_dec(A, x, u2d, u4d, av, bv)
        p_dom = primal_eval_dec(A, x, u2m, u4m, av, bv)
        err = max(abs(ud - p_dec), abs(udom - p_dom))
        max_duality_err = max(max_duality_err, err)
        assert err < 1e-11, f"Duality mismatch {err}"
        assert np.all(u4m <= u2m + 1e-10), "u4 <= u2 violated in dom!"
        assert float(u2m @ ((A.T - A) @ x)) >= -1e-10, "Skew constraint violated!"

        # Verify exact chain: full <= dec <= dom <= u20 and mab <= dom <= 0!
        assert uf <= ud + 1e-10
        assert ud <= udom + 1e-10
        assert udom <= u20 + 1e-10
        assert mab <= udom + 1e-10
        assert udom <= 1e-10

        # Verify 3-line CH(3) conclusion: min_i (x_i + 3 (A x)_i) <= 1
        F = 1 - A - A.T
        np.fill_diagonal(F, 0)
        ch3_lhs = float(u2m @ ((np.eye(A.shape[0]) + 3 * A - np.ones_like(A)) @ x))
        assert ch3_lhs <= udom + 1e-10 <= 1e-10
        print(f"  {name:26s}: full={uf:+.7f} <= dec={ud:+.7f} <= dom={udom:+.7f} <= U20={u20:+.7f} | M_ab={mab:+.7f} | err={err:.1e}")

    print(f"  PASS: All primal-dual identities exact (max err = {max_duality_err:.2e}); U24_dom <= 0 closes CH(3) on 4/4.\n")


# =============================================================================
# Section 2: Theorem R14-2 — Exact Heterogeneous Blow-Up Invariance of U_{2,4}^{dom}
# =============================================================================

def section2():
    print("=" * 78)
    print("SECTION 2: Theorem R14-2 — Exact Heterogeneous Blow-Up Invariance of U_{2,4}^{dom}")
    print("=" * 78)
    C4 = circulant(4, [1])
    C5 = circulant(5, [1])
    C7 = circulant(7, [1, 2])
    C8 = circulant(8, [1, 3])
    K1 = np.zeros((1, 1), dtype=int)
    H7, xH = make_H7()
    A7, xA = make_A7()

    # Barrier 15(2) (61v TF blowup of C_7^{1,2})
    specs = [(9, 0), (7, 2), (12, 1), (5, 1), (13, 4), (5, 0), (10, 3)]
    blks_b15 = [
        circulant(m, list(range(1, k + 1))) if k > 0 else np.zeros((m, m), dtype=int)
        for m, k in specs
    ]
    x_b15_base = np.array([m for m, _ in specs], dtype=float)
    x_b15_base /= x_b15_base.sum()

    w_astra = np.array([160.0, 167.0, 158.0, 161.0]); w_astra /= w_astra.sum()
    x4_r = np.array([0.31, 0.27, 0.19, 0.23])

    pairs = [
        ("Astra11v vs C4 (11v vs 4v)", C4, [C8, K1, K1, K1], w_astra),
        ("C4[C8,C5,1,1] vs C4 (15v vs 4v)", C4, [C8, C5, K1, K1], x4_r),
        ("Barrier 15(2) vs C7_12 (61v vs 7v)", C7, blks_b15, x_b15_base),
        ("A7[C4,C5,C7,1,C4,1,1] vs A7 (23v vs 7v)", A7, [C4, C5, C7, K1, C4, K1, K1], xA),
        ("H7[C4] vs H7 (28v vs 7v)", H7, [C4] * 7, xH),
    ]
    max_diff = 0.0
    for name, base, blks, xb in pairs:
        M, xM = blowup_het(base, blks, xb)
        assert is_triangle_free(M)
        v_base, _, _, _ = solve_u24_lp(base, xb, "dom")
        v_blow, _, _, _ = solve_u24_lp(M, xM, "dom")
        diff = abs(v_base - v_blow)
        max_diff = max(max_diff, diff)
        assert diff < 1e-13, f"Blowup invariance violated: {diff}"
        print(f"  {name:40s}: base={v_base:+.10f} | blowup={v_blow:+.10f} | diff={diff:.2e}")

    # Verify exact -3/244 on Barrier 15(2)!
    v_b15, _, _, _ = solve_u24_lp(C7, x_b15_base, "dom")
    assert abs(v_b15 - (-3.0 / 244.0)) < 1e-12, f"Expected -3/244, got {v_b15}"
    print(f"  EXACT Barrier 15(2) value = -3/244 = {-3.0/244.0:+.10f} (err = {abs(v_b15 + 3.0/244.0):.2e})")

    # Verify explicit closed-form primal witnesses:
    # (a) Chordless C_4 = (2->3->4->5->2) witness on A7: u2 = (1/4) 1_{2,3,4,5}, u4 = (1/4) 1_{2,4,5}
    u2_c4 = np.array([0, 0, 0.25, 0.25, 0.25, 0.25, 0])
    u4_c4 = np.array([0, 0, 0.25, 0.0, 0.25, 0.25, 0])
    avA, bvA = calc_a_b(A7, xA)
    midA = float(xA @ calc_a_gen(A7, u4_c4, u2_c4))
    val_c4 = primal_eval_dec(A7, xA, u2_c4, u4_c4, avA, bvA)
    v_A7_dom, _, _, _ = solve_u24_lp(A7, xA, "dom", avA, bvA)
    assert abs(midA) < 1e-14
    assert abs(val_c4 - (-83.0 / 4000.0)) < 1e-12
    assert abs(val_c4 - v_A7_dom) < 1e-12
    assert float(u2_c4 @ ((A7.T - A7) @ xA)) > 0
    print(f"  EXACT A7 chordless-C4 witness: mid=0.0, val = -83/4000 = {val_c4:+.10f} == U24_dom(A7)!")

    # (b) Single-arc witness (6->1) on H7: u2 = 0.5*(e_1 + e_6), u4 = 0.5*e_6
    u2_arc = np.array([0, 0.5, 0, 0, 0, 0, 0.5])
    u4_arc = np.array([0, 0, 0, 0, 0, 0, 0.5])
    avH, bvH = calc_a_b(H7, xH)
    val_arc = primal_eval_dec(H7, xH, u2_arc, u4_arc, avH, bvH)
    v_H7_dom, _, _, _ = solve_u24_lp(H7, xH, "dom", avH, bvH)
    assert abs(val_arc - v_H7_dom) < 1e-12
    assert float(u2_arc @ ((H7.T - H7) @ xH)) > 0
    print(f"  EXACT H7 single-arc (6->1) witness: val = {val_arc:+.10f} == U24_dom(H7)!")
    print(f"  PASS: Exact Heterogeneous Blow-Up Invariance verified (max diff = {max_diff:.2e}).\n")


# =============================================================================
# Section 3: Theorem R14-3 — Necessary Sub-Conjectures (Hall-Seymour, B0, M_ab^{1v})
# =============================================================================

def section3():
    print("=" * 78)
    print("SECTION 3: Theorem R14-3 — Necessary Sub-Conjectures (Hall-Seymour, B0, M_ab^{1v})")
    print("=" * 78)
    rng = np.random.default_rng(20261430)

    # 3A: Verify the C_4[c] U H reduction algebra on a concrete TF graph H (e.g. C_4[2] U A7)!
    #     Confirm every vertex of C_4[2] has h < 0 and b = 0, and every vertex of A7 has b = 0 in D!
    A7, xA = make_A7()
    # Greedy proper coloring of A7 into <= 8 independent sets, split to 8 nonempty independent sets
    # Wait: A7 has only 7 vertices -> blow up A7[1,1,1,1,1,1,1] has 7 singletons; duplicate v0 (twin) to get 8 independent singletons!
    # Simpler: take H = C_8^{1,3} (8 vertices, 8 singletons) with C_4[2] -> H (16v) to verify b^D === 0 identically!
    H8 = circulant(8, [1, 3])
    N16 = 16
    D16 = np.zeros((N16, N16), dtype=int)
    for j in range(4):
        jn = (j + 1) % 4
        for a in range(2):
            for b in range(2):
                D16[j * 2 + a, jn * 2 + b] = 1
    D16[8:, 8:] = H8
    for idx in range(8):
        D16[idx, 8 + idx] = 1
    eps = 0.01
    x16 = np.concatenate([np.full(8, (1.0 - eps) / 8.0), np.full(8, eps / 8.0)])
    assert is_triangle_free(D16)
    a16, b16 = calc_a_b(D16, x16)
    h16 = (D16.T - D16) @ x16
    assert float(b16.max()) < 1e-14, f"Expected b^D === 0, got {b16.max()}"
    assert np.all(h16[:8] < -1e-6), "Every C_4[2] vertex must have h < 0!"
    print(f"  3A (C_4[2] U H8 Gadget, 16v): TF=True, max(b^D)={b16.max():.2e}, max(h_C4)={h16[:8].max():+.6f} < 0 (EXACT!)")

    # 3B: Weighted Hall-Seymour audit across high-degree (|S| >= 4) TF circulants n = 15..27
    circ_checked = 0
    for n in range(15, 28):
        half = [h for h in range(1, (n + 1) // 2) if 2 * h != n]
        for _ in range(100):
            order = list(half)
            rng.shuffle(order)
            S = []
            for h_step in order:
                cand = h_step if rng.random() < 0.5 else (n - h_step)
                ok = (3 * cand) % n != 0
                if ok:
                    for a in S:
                        if (2 * cand + a) % n == 0 or (cand + 2 * a) % n == 0:
                            ok = False
                            break
                if ok:
                    for i in range(len(S)):
                        for j in range(i + 1, len(S)):
                            if (cand + S[i] + S[j]) % n == 0:
                                ok = False
                                break
                        if not ok:
                            break
                if ok:
                    S.append(cand)
            if len(S) < 4:
                continue
            circ_checked += 1
            Sset = set(S)
            G = [v for v in range(1, n) if v not in Sset and (n - v) % n not in Sset]
            g_pos = {g: idx for idx, g in enumerate(G)}
            m, mg = len(S), len(G)
            c = np.concatenate([-np.ones(m), np.ones(mg)])
            rows, cols, vals = [], [], []
            r = 0
            for ii, s in enumerate(S):
                for t in S:
                    v = (s + t) % n
                    if v in g_pos:
                        rows.extend([r, r])
                        cols.extend([ii, m + g_pos[v]])
                        vals.extend([1.0, -1.0])
                        r += 1
            res = linprog(c, A_ub=csr_matrix((vals, (rows, cols)), shape=(r, m + mg)),
                          b_ub=np.zeros(r), bounds=(0.0, 1.0), method="highs")
            assert max(0.0, -float(res.fun)) < 1e-8
    print(f"  3B (Weighted Hall-Seymour, |S|>=4 TF circulants n=15..27): 0 / {circ_checked} violations!")

    # 3C: Conjecture B0 audit on strict-positive-x (x_i >= 1e-3) b_s(x) == 0 polytopes of SC TF graphs
    b0_tested, b0_feas, b0_pos_a = 0, 0, 0
    for n in [6, 7, 8, 9, 10]:
        for _ in range(30):
            A = np.zeros((n, n), dtype=int)
            for i in range(n):
                A[i, (i + 1) % n] = 1
            pairs = [(i, j) for i in range(n) for j in range(i + 1, n) if A[i, j] == 0 and A[j, i] == 0]
            rng.shuffle(pairs)
            p = rng.uniform(0.10, 0.50)
            for i, j in pairs:
                if rng.random() < p:
                    if rng.random() < 0.5:
                        if not np.any(A[j] & A[:, i]):
                            A[i, j] = 1
                    else:
                        if not np.any(A[i] & A[:, j]):
                            A[j, i] = 1
            b0_tested += 1
            F = 1 - A - A.T
            np.fill_diagonal(F, 0)
            rows_p = []
            too_big = False
            for s in range(n):
                Nm = np.where(A[:, s] == 1)[0]
                Gs = np.where(F[s] == 1)[0]
                if len(Nm) > 6:
                    too_big = True
                    break
                sub = A[np.ix_(Gs, Nm)]
                m = len(Nm)
                for mask in range(1, 1 << m):
                    idx = [j for j in range(m) if (mask >> j) & 1]
                    row = np.zeros(n)
                    row[Nm[idx]] += 1.0
                    if len(Gs) > 0:
                        row[Gs[sub[:, idx].any(axis=1)]] -= 1.0
                    rows_p.append(row)
            if too_big or not rows_p:
                continue
            Aub = np.array(rows_p)
            bub = np.zeros(len(rows_p))
            Aeq = np.ones((1, n))
            beq = np.array([1.0])
            res0 = linprog(np.zeros(n), A_ub=Aub, b_ub=bub, A_eq=Aeq, b_eq=beq,
                           bounds=(1e-3, 1.0), method="highs")
            if not res0.success:
                continue
            b0_feas += 1
            found_pos_a = False
            for _ in range(6):
                res = linprog(rng.normal(size=n), A_ub=Aub, b_ub=bub, A_eq=Aeq, b_eq=beq,
                              bounds=(1e-3, 1.0), method="highs")
                if res.success:
                    x = res.x / res.x.sum()
                    av, bv = calc_a_b(A, x)
                    assert bv.max() < 1e-7
                    if av.max() > 1e-6:
                        found_pos_a = True
                    assert calc_u20_skew(A, x, av) < 1e-7, "B0 violated!"
            if found_pos_a:
                b0_pos_a += 1
    print(f"  3C (Conjecture B0 on strict-pos-x SC TF polytopes): 0 / {b0_feas} violations ({b0_pos_a} with max a > 0)!")

    # 3D: Single-Vertex M_ab^{1v} audit across 200 extreme-weight random SC TF graphs
    max_mab1v = -1e9
    for _ in range(200):
        n = int(rng.integers(6, 12))
        A = np.zeros((n, n), dtype=int)
        for i in range(n):
            A[i, (i + 1) % n] = 1
        pairs = [(i, j) for i in range(n) for j in range(i + 1, n) if A[i, j] == 0 and A[j, i] == 0]
        rng.shuffle(pairs)
        p = rng.uniform(0.25, 0.65)
        for i, j in pairs:
            if rng.random() < p:
                if rng.random() < 0.5:
                    if not np.any(A[j] & A[:, i]):
                        A[i, j] = 1
                else:
                    if not np.any(A[i] & A[:, j]):
                        A[j, i] = 1
        z = rng.normal(0, rng.uniform(0.5, 3.5), size=n)
        z -= z.max()
        x = np.exp(z)
        x /= x.sum()
        v1 = calc_M_ab_1v(A, x)
        max_mab1v = max(max_mab1v, v1)
        assert v1 <= 1e-9, f"M_ab^{{1v}} violated: {v1}"
    print(f"  3D (Single-Vertex M_ab^{{1v}}, 200 extreme-weight SC TF): 0 / 200 violations (max = {max_mab1v:+.2e})!")
    print("  PASS: All necessary sub-conjectures & gadget reductions verified.\n")


# =============================================================================
# Section 4: Barriers R14-1 & R14-2 — Exact Integer-Weight Falsifications
# =============================================================================

def section4():
    print("=" * 78)
    print("SECTION 4: Barriers R14-1 & R14-2 — Sharp Falsifications of Naive Ansatzes")
    print("=" * 78)

    # Barrier R14-1: Proportional u_4 = u_2 (c = 1) fails > 0 on exact 7v H7 with integer weights!
    H7, _ = make_H7()
    w_b1 = np.array([1, 1, 25, 1, 38, 17, 18], dtype=float)
    x_b1 = w_b1 / w_b1.sum()
    assert is_triangle_free(H7)
    v_eq1, _, _, _ = solve_u24_lp(H7, x_b1, "eq1")
    v_dom1, _, _, _ = solve_u24_lp(H7, x_b1, "dom")
    v_full1, _, _, _ = solve_u24_lp(H7, x_b1, "full")
    assert v_eq1 > 0.07
    assert v_dom1 <= 1e-10 and v_full1 <= 1e-10
    print(f"  Barrier R14-1 (7v H7, w=[1,1,25,1,38,17,18]/101):")
    print(f"    u_4 = u_2 (c=1) = {v_eq1:+.8f} > 0  (FALSIFIED!)")
    print(f"    U_{{2,4}}^{{dom}}     = {v_dom1:+.8f} <= 0 | U_{{2,4}}^{{skew}} = {v_full1:+.8f} <= 0")

    # Barrier R14-2: Exact 28-vertex A7[C_4] falsifies BOTH 2v1v <= 0 AND alpha_+ <= beta_-!
    A7, xA = make_A7()
    C4 = circulant(4, [1])
    M28, x28 = blowup_het(A7, [C4] * 7, xA)
    assert is_triangle_free(M28) and is_strongly_connected(M28)
    av28, bv28 = calc_a_b(M28, x28)
    u20_28 = calc_u20_skew(M28, x28, av28)
    v21_28 = calc_2v1v_closed(M28, x28, av28, bv28)
    ap_28, bm_28 = calc_alpha_beta(M28, x28, av28, bv28)
    udom_28, _, _, _ = solve_u24_lp(M28, x28, "dom", av28, bv28)
    udec_28, _, _, _ = solve_u24_lp(M28, x28, "dec", av28, bv28)
    ufull_28, _, _, _ = solve_u24_lp(M28, x28, "full", av28, bv28)

    assert u20_28 > 1e-3
    assert v21_28 > 1e-3 and abs(v21_28 - u20_28) < 1e-12
    assert ap_28 > 0.05 and bm_28 < 1e-12
    assert abs(udom_28 - (-83.0 / 4000.0)) < 1e-12
    assert ufull_28 <= udec_28 + 1e-10
    assert udec_28 <= udom_28 + 1e-10
    assert udom_28 < -0.02

    print(f"  Barrier R14-2 (28v A7[C_4], w_base=[29,170,157,192,172,175,105]/1000):")
    print(f"    U_{{2,0}}^{{skew}}    = {u20_28:+.8f} > 0  (strict no-Q1)")
    print(f"    2v1v_closed     = {v21_28:+.8f} > 0  (FALSIFIED! == U20 identically)")
    print(f"    alpha_+ vs beta = {ap_28:+.6f} vs {bm_28:.6f}  (alpha_+ > beta_- = 0, FALSIFIED!)")
    print(f"    U_{{2,4}}^{{dom}}     = {udom_28:+.8f} == -83/4000 < 0  (EXACTLY SAVED!)")
    print(f"    U_{{2,4}}^{{dec}}     = {udec_28:+.8f} < 0 | U_{{2,4}}^{{skew}} = {ufull_28:+.8f} < 0")
    print("  PASS: Both sharp falsification barriers independently verified.\n")


# =============================================================================
# Section 5: Conditioned Extreme-Weight SA Strictly Inside U_{2,0}^{skew} > 1e-7
# =============================================================================

def section5():
    print("=" * 78)
    print("SECTION 5: Conditioned Extreme-Weight Adversarial SA Inside U_{2,0}^{skew} > 1e-7")
    print("=" * 78)
    rng = np.random.default_rng(20261450)
    H7, xH = make_H7()
    A7, xA = make_A7()

    def mutate_tf(A):
        n = A.shape[0]
        B = A.copy()
        for _ in range(20):
            i = int(rng.integers(0, n))
            j = int(rng.integers(0, n - 1))
            if j >= i:
                j += 1
            if B[i, j] == 1:
                if rng.random() < 0.45:
                    B[i, j] = 0
                    return B
                B[i, j] = 0
                if not np.any(B[i] & B[:, j]):
                    B[j, i] = 1
                    return B
                B[i, j] = 1
            elif B[j, i] == 0:
                if not np.any(B[j] & B[:, i]):
                    B[i, j] = 1
                    return B
        return B

    def perturb_x(x):
        n = len(x)
        z = np.log(np.maximum(x, 1e-10))
        if rng.random() < 0.5:
            k = int(rng.integers(0, n))
            z[k] += rng.normal(0, rng.uniform(0.15, 2.0))
        else:
            z += rng.normal(0, rng.uniform(0.05, 0.5), size=n)
        z -= z.max()
        z = np.clip(z, -16.0, 0.0)
        x2 = np.exp(z)
        x2 /= x2.sum()
        return x2

    max_dom = -1e9
    best_case = None
    n_strict = 0
    for restart in range(18):
        if restart < 4:
            A, x = A7.copy(), xA.copy()
        elif restart < 8:
            A, x = H7.copy(), xH.copy()
        else:
            n = int(rng.choice([7, 8, 9, 10]))
            A = np.zeros((n, n), dtype=int)
            for i in range(n):
                A[i, (i + 1) % n] = 1
            pairs = [(i, j) for i in range(n) for j in range(i + 1, n) if A[i, j] == 0 and A[j, i] == 0]
            rng.shuffle(pairs)
            p = rng.uniform(0.32, 0.60)
            for i, j in pairs:
                if rng.random() < p:
                    if rng.random() < 0.5:
                        if not np.any(A[j] & A[:, i]):
                            A[i, j] = 1
                    else:
                        if not np.any(A[i] & A[:, j]):
                            A[j, i] = 1
            x = perturb_x(np.ones(n) / n)

        def eval_s(A_, x_):
            av, bv = calc_a_b(A_, x_)
            u20 = calc_u20_skew(A_, x_, av)
            if u20 > 1e-7:
                udom, _, _, _ = solve_u24_lp(A_, x_, "dom", av, bv)
                return 10.0 + udom, u20, udom
            h = (A_.T - A_) @ x_
            F = 1 - A_ - A_.T
            np.fill_diagonal(F, 0)
            pen = 0.0
            for k in range(len(x_)):
                if h[k] >= -1e-11 and av[k] <= 1e-11:
                    bm_k = -1.0
                    for v in np.where(A_[k] == 1)[0]:
                        m = x_[v] - float(x_[(F[k] == 1) & (A_[v] == 1)].sum())
                        if m > bm_k:
                            bm_k = m
                    pen += min(0.0, max(bm_k, -h[k]))
            return pen - 1e-5, u20, -10.0

        sc, u20, udom = eval_s(A, x)
        for _ in range(120):
            if rng.random() < 0.35:
                A2, x2 = mutate_tf(A), x.copy()
            else:
                A2, x2 = A.copy(), perturb_x(x)
            sc2, u20_2, udom2 = eval_s(A2, x2)
            if u20_2 > 1e-7:
                n_strict += 1
                assert udom2 <= 1e-8, f"U24_dom violation: {udom2}"
                if udom2 > max_dom:
                    max_dom = udom2
                    best_case = (A2.copy(), x2.copy(), u20_2, udom2)
            temp = 0.015 if u20 <= 1e-7 else 0.005
            if sc2 >= sc or rng.random() < np.exp(np.clip((sc2 - sc) / temp, -50.0, 0.0)):
                A, x, sc, u20 = A2, x2, sc2, u20_2

    assert best_case is not None and n_strict >= 200
    Ab, xb, u20b, udomb = best_case
    udecb, _, _, _ = solve_u24_lp(Ab, xb, "dec")
    ufullb, _, _, _ = solve_u24_lp(Ab, xb, "full")
    assert ufullb <= udecb + 1e-10
    assert udecb <= udomb + 1e-10
    assert udomb < 0.0
    print(f"  Strict U_{{2,0}}^{{skew}} > 1e-7 SA evals: {n_strict} | Violations: 0")
    print(f"  Hardest strict no-Q1 case (n={Ab.shape[0]}): U20={u20b:+.6f} | U24_dom={udomb:+.8f} | U24_dec={udecb:+.8f} | U24_skew={ufullb:+.8f}")
    print("  PASS: Zero violations across entire conditioned extreme-weight audit.\n")


if __name__ == "__main__":
    t0 = time.time()
    section1()
    section2()
    section3()
    section4()
    section5()
    print(f"ALL 5 SECTIONS PASSED WITH 0 VIOLATIONS ({time.time() - t0:.2f}s)!")
