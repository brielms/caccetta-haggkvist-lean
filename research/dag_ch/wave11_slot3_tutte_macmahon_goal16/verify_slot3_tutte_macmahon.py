"""Wave 11 Slot 3: Tutte-MacMahon Boson-Fermion Out-Forest Duality & ACSV
Contour Geometry for Goal 16 / Goal 17 (Blueprint A Pillar 3).

Standalone verification & quantitative kill-test script.
Zero warnings, exit code 0, exact Fraction / SymPy / NumPy / SciPy checks.

Covers:
  1. Theorem 3.1(1)-(4) symbolic & exact rational verification across 125+
     oriented q-free digraphs (q = 3, 4, 5) and active host antichains in
     G_1..G_5 (q=3), G_1..G_4 (q=4), and G_6 (22,299 vertices, q=3).
  2. Crucial Quantitative Kill-Tests (K1, K2, K3):
       - K1: Forest-to-Boson mass fraction rho_m(A, t) & Eulerian fraction
             eta_m(A, t) for m = 1..8 (and exact m = 1..20 on C_n^{1,2}).
       - K2: Proper-forest blowup test (Blueprint A Section 2.3.4 criterion)
             for unnormalized P_S, normalized Z_S, full forest F_m/det(D_t),
             and exact ACSV saddle decay rates E_bos, E_for, E_Mac.
       - K3: Alternating disjoint cycle-cover breakdown C_r/B_m (r odd vs even,
             spanning vs non-spanning, constrained by (-1)^{h+1} det A > 0)
             on true q-free antichains vs synthetic non-q-free / s < q matrices.
  3. Stage 2 New Theorems (Theorems 3.3, 3.4, 3.5, 3.6):
       - Thm 3.3: Exact Zero-Mean Gamma / Boundary-Localization Identity
                  E[N_W(m/V)] = 0 and exponential decay of rho_m(A, t).
       - Thm 3.4: Exact Nonnegative MacMahon-Forest Convolution
                  B_alpha = sum_{beta+gamma=alpha} M_beta F_gamma and strict
                  irregular separation E_Mac(A, t) > E_bos(A, t).
       - Thm 3.5: Univariate P_t-Slice Bernstein Forest Identity, exact
                  binomial girth-q lock tau_k(P_t) = C(h, k) (0 <= k <= q),
                  and odd-surplus top-sign identity.
       - Thm 3.6: Sharp finite-m proper-face cofactor upper bound with
                  1/sqrt(2*pi*m) bonus factor.
"""

from collections import Counter
from fractions import Fraction as Q
from itertools import product
import math
from random import Random
import time
import warnings

import numpy as np
from scipy.optimize import minimize
import sympy as sp

warnings.simplefilter("error")


def check(cond, *ctx):
    if not cond:
        raise AssertionError(f"CHECK FAILED: {ctx}")


# ---------------------------------------------------------------------------
# Basic Digraph Utilities & Exact Linear Algebra over Q
# ---------------------------------------------------------------------------

def circulant_mat(n, steps):
    A = np.zeros((n, n), dtype=int)
    for i in range(n):
        for s in steps:
            A[i, (i + s) % n] = 1
    return A


def is_qfree(A, q):
    h = A.shape[0]
    P = A.copy()
    for step in range(1, q + 1):
        if int(np.trace(P)) > 0:
            return False
        if step < q:
            P = ((P @ A) > 0).astype(int)
    return True


def is_strongly_connected(A):
    h = A.shape[0]
    for start in range(h):
        vis = {start}
        stack = [start]
        while stack:
            u = stack.pop()
            for v in range(h):
                if A[u, v] and v not in vis:
                    vis.add(v)
                    stack.append(v)
        if len(vis) < h:
            return False
    return True


def rows_cols_incomparable(A):
    h = A.shape[0]
    for i in range(h):
        for j in range(h):
            if i == j:
                continue
            if np.all(A[i] <= A[j]) or np.all(A[:, i] <= A[:, j]):
                return False
    return True


def det_Q(mat):
    """Exact Gaussian-elimination determinant over Q."""
    n = len(mat)
    a = [[Q(x) for x in row] for row in mat]
    ans = Q(1)
    for i in range(n):
        piv = next((r for r in range(i, n) if a[r][i] != 0), None)
        if piv is None:
            return Q(0)
        if piv != i:
            a[i], a[piv] = a[piv], a[i]
            ans = -ans
        pv = a[i][i]
        ans *= pv
        for r in range(i + 1, n):
            fac = a[r][i] / pv
            if fac != 0:
                row_i = a[i]
                row_r = a[r]
                for c in range(i, n):
                    row_r[c] -= fac * row_i[c]
    return ans


def solve_Q(mat, rhs):
    """Exact linear solve M x = rhs over Q."""
    n = len(mat)
    a = [[Q(x) for x in row] + [Q(b)] for row, b in zip(mat, rhs)]
    for i in range(n):
        piv = next((r for r in range(i, n) if a[r][i] != 0), None)
        if piv is None:
            return None
        if piv != i:
            a[i], a[piv] = a[piv], a[i]
        pv = a[i][i]
        for c in range(i, n + 1):
            a[i][c] /= pv
        for r in range(n):
            if r != i and a[r][i] != 0:
                fac = a[r][i]
                for c in range(i, n + 1):
                    a[r][c] -= fac * a[i][c]
    return [a[i][n] for i in range(n)]


def bits(m):
    while m:
        low = m & -m
        yield low.bit_length() - 1
        m -= low


# ---------------------------------------------------------------------------
# Recursive Host Tower G_k = R(G_{k-1}) & Antichain Extraction
# ---------------------------------------------------------------------------

def build_hosts(q, max_level, materialize_last=True):
    """Build active maximal-biclique hosts G_0..G_{max_level}."""
    p = 2 * q + 1
    rows = [sum(1 << ((i + k) % p) for k in (1, 2)) for i in range(p)]
    hosts = [(rows, None)]
    for lvl in range(1, max_level + 1):
        rights = {(1 << len(rows)) - 1}
        for r in rows:
            rights.update({x & r for x in rights})
        pairs = []
        for u in sorted(rights - {0}):
            t = sum(1 << i for i, r in enumerate(rows) if (r & u) == u)
            if t:
                pairs.append((t, u))
        if lvl < max_level or materialize_last:
            members = [0] * len(rows)
            for j, (t, u) in enumerate(pairs):
                for i in bits(t):
                    members[i] |= 1 << j
            new_rows = [0] * len(pairs)
            for i, (t, u) in enumerate(pairs):
                row = 0
                for j in bits(u):
                    row |= members[j]
                new_rows[i] = row
            rows = new_rows
            hosts.append((rows, pairs))
        else:
            hosts.append((None, pairs))
    return hosts


def is_host_antichain(indices, pairs):
    for a in range(len(indices)):
        ta, ua = pairs[indices[a]]
        for b in range(len(indices)):
            if a == b:
                continue
            tb, ub = pairs[indices[b]]
            if (ta & tb) == ta or (ua & ub) == ua:
                return False
    return True


def induced_from_pairs(indices, pairs):
    h = len(indices)
    A = np.zeros((h, h), dtype=int)
    for i, vi in enumerate(indices):
        ui = pairs[vi][1]
        for j, vj in enumerate(indices):
            if ui & pairs[vj][0]:
                A[i, j] = 1
    return A


def sample_host_antichains(rows, pairs, parent_n, rng, target_count=10,
                           lengths=(4, 5, 6, 7), max_inter_cap=6, trials=15000):
    """Sample distinct SC induced antichains with bounded intersection size."""
    n = len(pairs)
    in_T = [[] for _ in range(parent_n)]
    for idx, (t, u) in enumerate(pairs):
        for v in bits(t):
            in_T[v].append(idx)

    found = {}
    for _ in range(trials):
        L = rng.choice(lengths)
        v0 = rng.randrange(n)
        path = [v0]
        ok = True
        for _step in range(L - 1):
            u_list = list(bits(pairs[path[-1]][1]))
            nxt = None
            for _try in range(20):
                w = rng.choice(u_list)
                v = rng.choice(in_T[w])
                if v in path:
                    continue
                tv, uv = pairs[v]
                if any((tv & pairs[x][0]) in (tv, pairs[x][0]) or
                       (uv & pairs[x][1]) in (uv, pairs[x][1]) for x in path):
                    continue
                nxt = v
                break
            if nxt is None:
                ok = False
                break
            path.append(nxt)
        if not ok:
            continue
        if (pairs[path[-1]][1] & pairs[path[0]][0]) == 0:
            continue
        A = induced_from_pairs(path, pairs)
        if not is_strongly_connected(A):
            continue
        det = int(round(np.linalg.det(A)))
        inters = [(pairs[u][1] & pairs[v][0]).bit_count()
                  for u in path for v in path if (pairs[u][1] & pairs[v][0])]
        max_inter = max(inters)
        if max_inter > max_inter_cap:
            continue
        degs = tuple(sorted(A.sum(axis=1).tolist()))
        sign_ok = (det != 0 and ((-1) ** (L + 1)) * det > 0)
        key = (L, det, sign_ok, degs)
        if key not in found or max_inter < found[key][2]:
            found[key] = (list(path), A, max_inter)
        if len(found) >= target_count * 2:
            break
    # Prioritize sign_ok first, then diversity
    items = sorted(found.items(), key=lambda kv: (not kv[0][2], kv[1][2], kv[0][0]))
    return [v for _, v in items[:target_count]]


def canonical_G0_embedding(hosts, lvl):
    """Find a canonical induced copy of G_0 inside G_lvl (lvl >= 1)."""
    rows0 = hosts[0][0]
    p = len(rows0)
    # Track vertex map through levels: v -> maximal biclique containing ({v}, O(v))
    cur = list(range(p))
    for k in range(1, lvl + 1):
        prev_rows = hosts[k - 1][0]
        _, pairs = hosts[k]
        nxt = []
        for v in cur:
            ov = prev_rows[v]
            # Find pair with u == ov and v in t
            match = next(idx for idx, (t, u) in enumerate(pairs)
                         if u == ov and ((t >> v) & 1))
            nxt.append(match)
        cur = nxt
    return cur


# ---------------------------------------------------------------------------
# Out-Forests F(A), Elementary Cycles, & Disjoint Cycle Covers
# ---------------------------------------------------------------------------

def all_out_forests(A):
    """Enumerate all acyclic out-forests F in F(A) (out-degree <= 1 per vertex).
    Returns list of tuples (tails_mask, edges_list).
    """
    h = A.shape[0]
    out_opts = [[None] + [j for j in range(h) if A[i, j]] for i in range(h)]
    forests = []
    # Recursive DFS with cycle check
    choice = [None] * h

    def has_cycle_with(i, j):
        cur = j
        while cur is not None:
            if cur == i:
                return True
            cur = choice[cur]
        return False

    def dfs(i, tails_mask, edges):
        if i == h:
            forests.append((tails_mask, list(edges)))
            return
        for opt in out_opts[i]:
            if opt is None:
                choice[i] = None
                dfs(i + 1, tails_mask, edges)
            else:
                if not has_cycle_with(i, opt):
                    choice[i] = opt
                    edges.append((i, opt))
                    dfs(i + 1, tails_mask | (1 << i), edges)
                    edges.pop()
                    choice[i] = None

    dfs(0, 0, [])
    return forests


def disjoint_cycle_covers(A):
    """All nonempty collections of pairwise vertex-disjoint directed cycles."""
    h = A.shape[0]
    cycles = []
    for start in range(h):
        stack = [(start, [start], 1 << start)]
        while stack:
            u, path, mask = stack.pop()
            for v in range(start, h):
                if A[u, v]:
                    if v == start:
                        cycles.append((mask, list(path)))
                    elif not ((mask >> v) & 1):
                        stack.append((v, path + [v], mask | (1 << v)))
    covers = []

    def dfs(idx, used_mask, cur):
        if cur:
            covers.append((len(cur), used_mask, list(cur)))
        for k in range(idx, len(cycles)):
            cm, cp = cycles[k]
            if (used_mask & cm) == 0:
                cur.append(cp)
                dfs(k + 1, used_mask | cm, cur)
                cur.pop()

    dfs(0, 0, [])
    return covers


# ---------------------------------------------------------------------------
# Exact Series Coefficient Extractors (Fraction & Fast Vectorized Float)
# ---------------------------------------------------------------------------

def exact_B_box_Q(W_Q, max_m):
    """Exact Fraction dictionary / nested list of B_alpha(W) for alpha in [0, max_m]^h."""
    h = len(W_Q)
    size = (max_m + 1) ** h
    strides = [(max_m + 1) ** (h - 1 - j) for j in range(h)]
    g = [Q(0)] * size
    g[0] = Q(1)
    for i in range(h):
        out = [(j, W_Q[i][j]) for j in range(h) if W_Q[i][j] != 0]
        if not out:
            continue
        # In-place lexicographic sweep: g[beta] += sum_{j in out, beta_j >= 1} W[i,j] * g[beta - e_j]
        for idx in range(1, size):
            val = g[idx]
            for j, wij in out:
                # Extract coordinate j
                coord_j = (idx // strides[j]) % (max_m + 1)
                if coord_j > 0:
                    prev = g[idx - strides[j]]
                    if prev != 0:
                        val += wij * prev
            g[idx] = val
    return g, strides


def box_idx(alpha, strides):
    return sum(a * s for a, s in zip(alpha, strides))


def exact_B_box_float(W, max_m):
    """Fast vectorized float64 box of B_alpha(W) for alpha in [0, max_m]^h."""
    h = W.shape[0]
    shape = (max_m + 1,) * h
    g = np.zeros(shape, dtype=np.float64)
    g[(0,) * h] = 1.0
    for i in range(h):
        out = [j for j in range(h) if W[i, j] != 0.0]
        cur = g.copy()
        acc = g.copy()
        for _ in range(len(out) * max_m):
            nxt = np.zeros_like(cur)
            for j in out:
                sl_src = [slice(None)] * h
                sl_dst = [slice(None)] * h
                sl_src[j] = slice(0, max_m)
                sl_dst[j] = slice(1, max_m + 1)
                nxt[tuple(sl_dst)] += W[i, j] * cur[tuple(sl_src)]
            if not np.any(nxt):
                break
            acc += nxt
            cur = nxt
        g = acc
    return g


def exact_M_box_Q(W_Q, max_m):
    """Exact Fraction M_alpha(W) = [z^alpha] prod_i (W z)_i^{alpha_i} for all alpha <= max_m."""
    # Compute via exact series expansion of 1 / N_W(z) on box [0, max_m]^h!
    # Since N_W(z) = 1 + sum_{C != empty} (-1)^{|C|} w_W(C) z^{V(C)},
    # M_alpha = 1_{alpha=0} - sum_{C != empty, V(C) <= alpha} (-1)^{|C|} w_W(C) M_{alpha - 1_{V(C)}}!
    h = len(W_Q)
    A = np.array([[1 if W_Q[i][j] != 0 else 0 for j in range(h)] for i in range(h)], dtype=int)
    covers = disjoint_cycle_covers(A)
    terms = []
    for r, mask, cycs in covers:
        wC = Q(1)
        for cyc in cycs:
            for k in range(len(cyc)):
                wC *= W_Q[cyc[k]][cyc[(k + 1) % len(cyc)]]
        terms.append((((-1) ** (r - 1)) * wC, mask))
    size = (max_m + 1) ** h
    strides = [(max_m + 1) ** (h - 1 - j) for j in range(h)]
    M = [Q(0)] * size
    M[0] = Q(1)
    for idx in range(1, size):
        # decode coords only for check
        tmp = idx
        coords = [0] * h
        for j in range(h - 1, -1, -1):
            coords[j] = tmp % (max_m + 1)
            tmp //= (max_m + 1)
        val = Q(0)
        for coeff, mask in terms:
            ok = True
            prev_idx = idx
            for j in bits(mask):
                if coords[j] == 0:
                    ok = False
                    break
                prev_idx -= strides[j]
            if ok:
                pv = M[prev_idx]
                if pv != 0:
                    val += coeff * pv
        M[idx] = val
    return M, strides


def exact_M_diag_float(W, m):
    """Exact float64 M_{(m,...,m)}(W) = [z^m] prod_i (W z)_i^m."""
    h = W.shape[0]
    shape = (m + 1,) * h
    g = np.zeros(shape, dtype=np.float64)
    g[(0,) * h] = 1.0
    for i in range(h):
        out = [j for j in range(h) if W[i, j] != 0.0]
        for _ in range(m):
            nxt = np.zeros_like(g)
            for j in out:
                sl_src = [slice(None)] * h
                sl_dst = [slice(None)] * h
                sl_src[j] = slice(0, m)
                sl_dst[j] = slice(1, m + 1)
                nxt[tuple(sl_dst)] += W[i, j] * g[tuple(sl_src)]
            g = nxt
    return float(g[(m,) * h])


def circulant_12_B_alpha_Q(n, t_Q, alpha):
    """Exact Fraction B_alpha(W) for C_n^{1,2} in O(n * max(alpha)^3)!"""
    # Row i receives letters i+1 (count alpha_{i+1} - b_i) and i+2 (count b_{i+1})
    # where b_i in {0, ..., alpha_{i+1}}.
    # Transition T_i[b_i, b_{i+1}] = comb(alpha_{i+1} - b_i + b_{i+1}, b_{i+1}).
    d_first = alpha[1 % n] + 1
    # Maintain exact integer matrix product of shape d_first x d_cur
    acc = [[1 if r == c else 0 for c in range(d_first)] for r in range(d_first)]
    for i in range(n):
        a_cur = alpha[(i + 1) % n]
        a_nxt = alpha[(i + 2) % n]
        T = [[math.comb(a_cur - r + c, c) for c in range(a_nxt + 1)]
             for r in range(a_cur + 1)]
        # Multiply acc (d_first x (a_cur+1)) by T ((a_cur+1) x (a_nxt+1))
        nxt_acc = [[0] * (a_nxt + 1) for _ in range(d_first)]
        for r in range(d_first):
            row_r = acc[r]
            for k in range(a_cur + 1):
                v = row_r[k]
                if v:
                    Tk = T[k]
                    for c in range(a_nxt + 1):
                        nxt_acc[r][c] += v * Tk[c]
        acc = nxt_acc
    tr_int = sum(acc[r][r] for r in range(d_first))
    tot = sum(alpha)
    return Q(tr_int) / ((Q(2) + t_Q) ** tot)


def circulant_12_M_diag_Q(n, t_Q, m):
    """Exact closed-form Fraction M_{(m,...,m)}(W) for C_n^{1,2}."""
    s_int = sum(math.comb(m, k) ** n for k in range(m + 1))
    return Q(s_int) / ((Q(2) + t_Q) ** (n * m))


# ---------------------------------------------------------------------------
# Convex ACSV Saddle Rates: E_bos(A, t), E_for(A, t), E_Mac(A, t)
# ---------------------------------------------------------------------------

def saddle_rate_E(A, t, drop_row=None):
    """Compute E_S(A, t) = sup_{z>0, (Az)_i <= d_i+t (i in S)} sum_j log z_j
    via the exact Fenchel dual inf_{u_S>=0} [t sum u_i + sum_j (v_j - 1 - log v_j)].
    Also returns the primal maximizer z* = 1 / v*!
    """
    h = A.shape[0]
    S = [i for i in range(h) if i != drop_row]
    A_S = A[S, :].astype(float)
    if np.any(A_S.sum(axis=0) == 0):
        return float("inf"), None
    u0 = np.ones(len(S), dtype=float) / max(1.0, float(A_S.sum(axis=0).mean()))

    def obj_and_grad(u):
        v = A_S.T @ u
        if np.any(v <= 1e-15):
            return 1e12, np.zeros_like(u)
        val = float(t * np.sum(u) + np.sum(v - 1.0 - np.log(v)))
        grad = t + A_S @ (1.0 - 1.0 / v)
        return val, grad

    res = minimize(
        obj_and_grad, u0, jac=True, method="L-BFGS-B",
        bounds=[(0.0, None)] * len(S),
        options={"ftol": 1e-15, "gtol": 1e-13, "maxiter": 6000},
    )
    v_opt = A_S.T @ res.x
    z_opt = 1.0 / v_opt
    return float(res.fun), z_opt


def macmahon_rate_E(A, t):
    """Compute E_Mac(A, t) = -log cap(W) = sup_{z>0} sum_i log(z_i / (Wz)_i)."""
    h = A.shape[0]
    d = A.sum(axis=1).astype(float)
    W = A / (d[:, None] + t)
    # Parameterize z_j = exp(y_j), minimize sum_i log(sum_j W_ij exp(y_j)) - sum_j y_j (convex!)
    y0 = np.zeros(h, dtype=float)

    def obj_and_grad(y):
        # shift y for numerical stability
        ym = y - np.mean(y)
        ey = np.exp(ym)
        Wy = W @ ey
        val = float(np.sum(np.log(Wy)) - np.sum(ym))
        grad = (W.T @ (1.0 / Wy)) * ey - 1.0
        return val, grad

    res = minimize(
        obj_and_grad, y0, jac=True, method="BFGS",
        options={"gtol": 1e-13, "maxiter": 4000},
    )
    return float(-res.fun)


# ---------------------------------------------------------------------------
# Theorem 3.1(1)-(4) Exact Verification Routines
# ---------------------------------------------------------------------------

def verify_thm31_1_exact(A, t_Q, full_symbolic=False):
    """Verify Theorem 3.1(1):
    det(I - W diag(z)) prod (1 - (Wz)_i)^{-1} == det(I + L_W(z))
      == sum_{F in F(A)} (prod_{(i->j) in F} W_ij z_j) prod_{i in Tails(F)} (1 - (Wz)_i)^{-1},
    with |Tails(F)| <= h - 1 for every F in F(A).
    """
    h = A.shape[0]
    d = [int(A[i].sum()) for i in range(h)]
    W_Q = [[Q(int(A[i, j]), 1) / (Q(d[i]) + t_Q) for j in range(h)] for i in range(h)]
    forests = all_out_forests(A)
    for tails_mask, edges in forests:
        check(tails_mask.bit_count() <= h - 1, "Forest has h tails!", tails_mask, h)

    if full_symbolic:
        # Exact polynomial identity in Q[z_0, ..., z_{h-1}] after clearing denominators:
        # det(I - W diag(z)) == sum_{F in F(A)} (prod_{(i->j) in F} W_ij z_j) prod_{r not in Tails(F)} (1 - (Wz)_r)
        zs = sp.symbols(f"z0:{h}")
        W_sp = sp.Matrix([[sp.Rational(W_Q[i][j].numerator, W_Q[i][j].denominator)
                           for j in range(h)] for i in range(h)])
        M_sp = sp.eye(h) - W_sp * sp.diag(*zs)
        lhs = sp.expand(M_sp.det())
        lin = [1 - sum(W_sp[i, j] * zs[j] for j in range(h)) for i in range(h)]
        rhs = sp.Integer(0)
        for tails_mask, edges in forests:
            term = sp.Integer(1)
            for (i, j) in edges:
                term *= W_sp[i, j] * zs[j]
            for r in range(h):
                if not ((tails_mask >> r) & 1):
                    term *= lin[r]
            rhs += term
        rhs = sp.expand(rhs)
        check(lhs == rhs, "Symbolic Thm 3.1(1) mismatch!", lhs, rhs)
    else:
        # Exact rational evaluation at 3 independent prime-reciprocal points z in Q^h
        primes = [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61]
        for shift in range(3):
            z_Q = [Q(shift + 1, primes[(j + shift) % len(primes)]) for j in range(h)]
            Wz = [sum(W_Q[i][j] * z_Q[j] for j in range(h)) for i in range(h)]
            den = [Q(1) - Wz[i] for i in range(h)]
            # LHS = det(I - W diag(z)) / prod den
            mat1 = [[(Q(1) if i == j else Q(0)) - W_Q[i][j] * z_Q[j]
                     for j in range(h)] for i in range(h)]
            lhs = det_Q(mat1)
            for di in den:
                lhs /= di
            # MID = det(I + L_W(z))
            mat2 = [[(Q(1) + Wz[i] / den[i]) if i == j else (-W_Q[i][j] * z_Q[j] / den[i])
                     for j in range(h)] for i in range(h)]
            mid = det_Q(mat2)
            # RHS = sum over out-forests
            rhs = Q(0)
            for tails_mask, edges in forests:
                term = Q(1)
                for (i, j) in edges:
                    term *= W_Q[i][j] * z_Q[j] / den[i]
                rhs += term
            check(lhs == mid == rhs, "Exact rational Thm 3.1(1) mismatch!", lhs, mid, rhs)
    return len(forests)


def verify_thm31_2_exact(A, q, t_Q, max_m):
    """Verify Theorem 3.1(2) exact nonnegativity & girth-q recurrence on [0, max_m]^h."""
    h = A.shape[0]
    d = [int(A[i].sum()) for i in range(h)]
    W_Q = [[Q(int(A[i, j]), 1) / (Q(d[i]) + t_Q) for j in range(h)] for i in range(h)]
    covers = disjoint_cycle_covers(A)
    for r, mask, cycs in covers:
        for cyc in cycs:
            check(len(cyc) >= q + 1, "Short cycle in q-free digraph!", len(cyc), q)
        check(r <= h // (q + 1), "Too many disjoint cycles!", r, h, q)
    cover_weights = []
    for r, mask, cycs in covers:
        wC = Q(1)
        for cyc in cycs:
            for k in range(len(cyc)):
                wC *= W_Q[cyc[k]][cyc[(k + 1) % len(cyc)]]
        cover_weights.append((r, mask, wC))

    g, strides = exact_B_box_Q(W_Q, max_m)
    size = len(g)
    # Check EVERY multidegree alpha in [0, max_m]^h!
    diag_F = {}
    diag_B = {}
    for idx in range(size):
        tmp = idx
        alpha = [0] * h
        for j in range(h - 1, -1, -1):
            alpha[j] = tmp % (max_m + 1)
            tmp //= (max_m + 1)
        val = g[idx]
        for r, mask, wC in cover_weights:
            ok = True
            pidx = idx
            for j in bits(mask):
                if alpha[j] == 0:
                    ok = False
                    break
                pidx -= strides[j]
            if ok:
                val += ((-1) ** r) * wC * g[pidx]
        if idx == 0:
            check(val == Q(1), "Constant term != 1", val)
        else:
            check(val >= Q(0), "Negative forest coefficient!", alpha, val)
            if sum(alpha) <= q:
                check(val == g[idx], "Girth-q lock failed!", alpha, val, g[idx])
        if len(set(alpha)) == 1 and alpha[0] >= 1:
            m = alpha[0]
            diag_F[m] = val
            diag_B[m] = g[idx]
    return diag_B, diag_F, size


def verify_thm31_3_exact(A, t_Q):
    """Verify Theorem 3.1(3): det(-A) = -|det A| < 0 and N_W(1 + t x) = 0."""
    h = A.shape[0]
    detA = det_Q(A.tolist())
    check(detA != 0, "Singular A in Thm 3.1(3)")
    sign_prod = ((-1) ** (h + 1)) * detA
    check(sign_prod > 0, "Wrong det sign in Thm 3.1(3)", h, detA)
    negA = [[-int(A[i, j]) for j in range(h)] for i in range(h)]
    detNegA = det_Q(negA)
    check(detNegA == -abs(detA) and detNegA < 0, "det(-A) != -|det A|", detNegA, detA)
    x_Q = solve_Q(A.tolist(), [Q(1)] * h)
    check(x_Q is not None, "Solve Ax=1 failed")
    z_star = [Q(1) + t_Q * x_Q[j] for j in range(h)]
    d = [int(A[i].sum()) for i in range(h)]
    W_Q = [[Q(int(A[i, j]), 1) / (Q(d[i]) + t_Q) for j in range(h)] for i in range(h)]
    for i in range(h):
        wzi = sum(W_Q[i][j] * z_star[j] for j in range(h))
        check(wzi == Q(1), "(W z*)_i != 1", i, wzi)
    M_star = [[(Q(1) if i == j else Q(0)) - W_Q[i][j] * z_star[j]
               for j in range(h)] for i in range(h)]
    # Check M_star * 1 == 0 and det(M_star) == 0
    for i in range(h):
        check(sum(M_star[i]) == Q(0), "(I - W diag(z*)) 1 != 0")
    check(det_Q(M_star) == Q(0), "N_W(z*) != 0")
    return detA, x_Q


def verify_thm31_4_nerve(indices, pairs, t_Q, symbolic_cap=16):
    """Verify Theorem 3.1(4):
    A = B_U J_nerve B_T^T and
    N_W(z) = det(I_{N_{U,T}} - J_nerve B_T^T diag(z) D_t^{-1} B_U).
    """
    h = len(indices)
    A = induced_from_pairs(indices, pairs)
    # Build two-sided intersection nerve N_{U,T}
    nerve_set = set()
    for i in range(h):
        ui = pairs[indices[i]][1]
        for j in range(h):
            inter = ui & pairs[indices[j]][0]
            if inter:
                s = inter
                while s:
                    nerve_set.add(s)
                    s = (s - 1) & inter
    nerve = sorted(nerve_set)
    m_nerve = len(nerve)
    # Build B_U (h x m_nerve), B_T (h x m_nerve), J_nerve (diag (-1)^{|S|-1})
    BU = [[1 if (S & pairs[indices[i]][1]) == S else 0 for S in nerve] for i in range(h)]
    BT = [[1 if (S & pairs[indices[j]][0]) == S else 0 for S in nerve] for j in range(h)]
    J_diag = [1 if (S.bit_count() % 2 == 1) else -1 for S in nerve]
    # Check A == B_U J B_T^T
    for i in range(h):
        for j in range(h):
            val = sum(BU[i][k] * J_diag[k] * BT[j][k] for k in range(m_nerve))
            check(val == int(A[i, j]), "Nerve factorization failed!", i, j, val, A[i, j])

    d = [int(A[i].sum()) for i in range(h)]
    W_Q = [[Q(int(A[i, j]), 1) / (Q(d[i]) + t_Q) for j in range(h)] for i in range(h)]

    if m_nerve <= symbolic_cap and h <= 7:
        zs = sp.symbols(f"z0:{h}")
        W_sp = sp.Matrix([[sp.Rational(W_Q[i][j].numerator, W_Q[i][j].denominator)
                           for j in range(h)] for i in range(h)])
        lhs = sp.expand((sp.eye(h) - W_sp * sp.diag(*zs)).det())
        # Build nerve matrix I - J B_T^T diag(z) D_t^{-1} B_U
        scale_i = [zs[i] / sp.Rational((Q(d[i]) + t_Q).numerator, (Q(d[i]) + t_Q).denominator)
                   for i in range(h)]
        K_sp = sp.zeros(m_nerve, m_nerve)
        for a in range(m_nerve):
            for b in range(m_nerve):
                s_val = sum(BT[i][a] * scale_i[i] * BU[i][b] for i in range(h))
                K_sp[a, b] = J_diag[a] * s_val
        rhs = sp.expand((sp.eye(m_nerve) - K_sp).det())
        check(lhs == rhs, "Symbolic Thm 3.1(4) nerve det mismatch!", lhs, rhs)
        mode = "symbolic"
    else:
        primes = [5, 7, 11, 13, 17, 19, 23, 29, 31, 37]
        for shift in range(2):
            z_Q = [Q(shift + 1, primes[(j + shift) % len(primes)]) for j in range(h)]
            M_lhs = [[(Q(1) if i == j else Q(0)) - W_Q[i][j] * z_Q[j]
                      for j in range(h)] for i in range(h)]
            lhs = det_Q(M_lhs)
            scale_i = [z_Q[i] / (Q(d[i]) + t_Q) for i in range(h)]
            M_rhs = [[Q(0)] * m_nerve for _ in range(m_nerve)]
            for a in range(m_nerve):
                for b in range(m_nerve):
                    s_val = sum(scale_i[i] for i in range(h) if BT[i][a] and BU[i][b])
                    M_rhs[a][b] = (Q(1) if a == b else Q(0)) - Q(J_diag[a]) * s_val
            rhs = det_Q(M_rhs)
            check(lhs == rhs, "Exact rational Thm 3.1(4) nerve det mismatch!", lhs, rhs)
        mode = "exact-Q"
    return m_nerve, mode


# ---------------------------------------------------------------------------
# Stage 2 New Theorem Verifications (Thms 3.4, 3.5, 3.6)
# ---------------------------------------------------------------------------

def verify_thm34_convolution_Q(A, t_Q, max_m):
    """Verify exact nonnegative convolution B_alpha = sum_{beta+gamma=alpha} M_beta F_gamma."""
    h = A.shape[0]
    d = [int(A[i].sum()) for i in range(h)]
    W_Q = [[Q(int(A[i, j]), 1) / (Q(d[i]) + t_Q) for j in range(h)] for i in range(h)]
    B, strides = exact_B_box_Q(W_Q, max_m)
    M, _ = exact_M_box_Q(W_Q, max_m)
    covers = disjoint_cycle_covers(A)
    cweights = []
    for r, mask, cycs in covers:
        wC = Q(1)
        for cyc in cycs:
            for k in range(len(cyc)):
                wC *= W_Q[cyc[k]][cyc[(k + 1) % len(cyc)]]
        cweights.append((r, mask, wC))
    size = len(B)
    F = [Q(0)] * size
    for idx in range(size):
        tmp = idx
        alpha = [0] * h
        for j in range(h - 1, -1, -1):
            alpha[j] = tmp % (max_m + 1)
            tmp //= (max_m + 1)
        val = B[idx]
        for r, mask, wC in cweights:
            ok = True
            pidx = idx
            for j in bits(mask):
                if alpha[j] == 0:
                    ok = False
                    break
                pidx -= strides[j]
            if ok:
                val += ((-1) ** r) * wC * B[pidx]
        F[idx] = val
        check(val >= 0 and M[idx] >= 0)
    # Check exact convolution at all diagonal points m = 1..max_m!
    for m in range(1, max_m + 1):
        conv = Q(0)
        for beta in product(range(m + 1), repeat=h):
            gamma = tuple(m - b for b in beta)
            conv += M[box_idx(beta, strides)] * F[box_idx(gamma, strides)]
        check(conv == B[box_idx((m,) * h, strides)], "Convolution mismatch!", m)


def verify_thm35_Pt_slice_Q(A, q, t_Q):
    """Verify Theorem 3.5: det(I - u P_t) = sum_{k=0}^{h-1} tau_k(P_t) u^k (1-u)^{h-k},
    with tau_k(P_t) = comb(h, k) for 0 <= k <= q,
    tau_{q+1}(P_t) = comb(h, q+1) - sum_{|gamma|=q+1} w_{P_t}(gamma),
    and (-1)^{h+1} det(P_t) = sum_{k=0}^{h-1} (-1)^{k-1} tau_k(P_t) > 0.
    """
    h = A.shape[0]
    x_Q = solve_Q(A.tolist(), [Q(1)] * h)
    d = [int(A[i].sum()) for i in range(h)]
    z_star = [Q(1) + t_Q * x_Q[j] for j in range(h)]
    P_Q = [[Q(int(A[i, j]), 1) * z_star[j] / (Q(d[i]) + t_Q) for j in range(h)] for i in range(h)]
    # Check row-stochastic
    for i in range(h):
        check(sum(P_Q[i]) == Q(1), "P_t not row-stochastic!")
    # Compute tau_k(P_t) directly from all out-forests
    forests = all_out_forests(A)
    tau = [Q(0)] * h
    for tails_mask, edges in forests:
        k = len(edges)
        w = Q(1)
        for (i, j) in edges:
            w *= P_Q[i][j]
        tau[k] += w
    # Check binomial lock for 0 <= k <= min(q, h-1)
    for k in range(min(q + 1, h)):
        check(tau[k] == Q(math.comb(h, k)), "Binomial lock failed!", k, tau[k], math.comb(h, k))
    # Check k = q + 1 if q + 1 < h
    if q + 1 < h:
        covers = disjoint_cycle_covers(A)
        c_q1 = Q(0)
        for r, mask, cycs in covers:
            if r == 1 and len(cycs[0]) == q + 1:
                cyc = cycs[0]
                w = Q(1)
                for idx in range(len(cyc)):
                    w *= P_Q[cyc[idx]][cyc[(idx + 1) % len(cyc)]]
                c_q1 += w
        check(tau[q + 1] == Q(math.comb(h, q + 1)) - c_q1, "tau_{q+1} mismatch!")
    # Check polynomial identity det(I - u P_t) == sum_{k=0}^{h-1} tau_k u^k (1-u)^{h-k}
    u = sp.Symbol("u")
    P_sp = sp.Matrix([[sp.Rational(P_Q[i][j].numerator, P_Q[i][j].denominator)
                       for j in range(h)] for i in range(h)])
    lhs = sp.expand((sp.eye(h) - u * P_sp).det())
    rhs = sp.expand(sum(sp.Rational(tau[k].numerator, tau[k].denominator) *
                        (u ** k) * ((1 - u) ** (h - k)) for k in range(h)))
    check(lhs == rhs, "Univariate P_t Bernstein identity failed!", lhs, rhs)
    # Check top-sign identity: det(P_t) == sum_{k=0}^{h-1} (-1)^k tau_k(P_t),
    # equivalently (-1)^{h+1} det(P_t) == sum_{k=0}^{h-1} (-1)^{h-1-k} tau_k(P_t) > 0!
    detP = det_Q(P_Q)
    alt_det = sum(((-1) ** k) * tau[k] for k in range(h))
    check(detP == alt_det, "Top-sign forest det(P_t) sum failed!", detP, alt_det)
    check(((-1) ** (h + 1)) * detP == sum(((-1) ** (h - 1 - k)) * tau[k] for k in range(h)),
          "Top-sign (-1)^{h+1} det(P_t) failed!")
    return tau


def verify_thm36_cofactor_bound(A, t, max_m):
    """Verify Theorem 3.6 sharp finite-m proper-face cofactor upper bound:
    |det A_{S, [h]\\{j0}}| * Z_S(m, t) <= (z*_{j0} / sqrt(2*pi*m)) * exp(-(m+1) E_S(A, t)).
    """
    h = A.shape[0]
    d = A.sum(axis=1).astype(float)
    W = A / (d[:, None] + t)
    g = exact_B_box_float(W, max_m)
    max_ratio = 0.0
    for r in range(h):
        E_S, z_opt = saddle_rate_E(A, t, drop_row=r)
        if math.isinf(E_S):
            continue
        S = [i for i in range(h) if i != r]
        # Pick j0 maximizing |det A_{S, [h]\{j0}}|
        best_j0 = None
        best_det = 0
        for j0 in range(h):
            cols = [j for j in range(h) if j != j0]
            sub = A[np.ix_(S, cols)]
            dv = abs(int(round(np.linalg.det(sub))))
            if dv > best_det:
                best_det = dv
                best_j0 = j0
        check(best_det >= 1, "No invertible (h-1)x(h-1) minor!", r)
        outr = [j for j in range(h) if W[r, j] != 0.0]
        denom_S = float(np.prod(np.delete(d, r) + t))
        for m in range(1, max_m + 1):
            Bm = g[(m,) * h]
            Pr = Bm - sum(W[r, j] * g[tuple(m - (1 if k == j else 0) for k in range(h))]
                          for j in outr)
            Zr = Pr / denom_S
            # Note z_opt is primal maximizer; verify feasibility (Az)_i <= d_i + t up to tol
            # Use exact scaled feasible z_feas to avoid numerical feasibility slack
            ratio_constr = float(np.max((A[S, :] @ z_opt) / (d[S] + t)))
            z_feas = z_opt / max(1.0, ratio_constr)
            rhs = (z_feas[best_j0] / math.sqrt(2.0 * math.pi * m)) * float(
                np.prod(z_feas ** (-(m + 1)))
            )
            lhs = best_det * Zr
            check(lhs <= rhs * (1.0 + 1e-9), "Thm 3.6 bound violated!", r, m, lhs, rhs)
            if rhs > 0:
                max_ratio = max(max_ratio, lhs / rhs)
    return max_ratio


# ---------------------------------------------------------------------------
# Corpus Construction (125+ Oriented q-Free Digraphs + Host Antichains)
# ---------------------------------------------------------------------------

def generate_irregular_min_supports(q, rng, count=4):
    """Generate deterministic irregular q-free SC minimal-support graphs
    (x, p > 0, (-1)^{h+1} det A > 0, rows & cols incomparable).
    """
    found = {}
    if q == 3:
        h_range = [6, 7, 8]
        per_h = 800
    elif q == 4:
        h_range = [8, 9]
        per_h = 1600
    else:
        h_range = [9, 10, 11]
        per_h = 900
    for h in h_range:
        for _ in range(per_h):
            A = np.zeros((h, h), dtype=int)
            for i in range(h):
                A[i, (i + 1) % h] = 1
            edges = [(i, j) for i in range(h) for j in range(h) if i != j and A[i, j] == 0]
            rng.shuffle(edges)
            for (i, j) in edges:
                A[i, j] = 1
                if not is_qfree(A, q):
                    A[i, j] = 0
                elif rng.random() < 0.35:
                    A[i, j] = 0
            det = int(round(np.linalg.det(A)))
            if det == 0 or ((-1) ** (h + 1)) * det <= 0:
                continue
            if not rows_cols_incomparable(A):
                continue
            x = np.linalg.solve(A, np.ones(h))
            p = np.linalg.solve(A.T, np.ones(h))
            if np.all(x > 1e-8) and np.all(p > 1e-8):
                degs = tuple(sorted(A.sum(axis=1).tolist()))
                if len(set(degs)) > 1:
                    key = (h, det, round(float(x.sum()), 4), degs)
                    if key not in found:
                        found[key] = A.copy()
                        if len(found) >= count and (q != 3 or any(k[0] == 8 for k in found)):
                            return [(f"irreg_q{q}_h{k[0]}_det{k[1]}_s{k[2]:.3f}", A)
                                    for k, A in sorted(found.items())]
    return [(f"irreg_q{q}_h{k[0]}_det{k[1]}_s{k[2]:.3f}", A)
            for k, A in sorted(found.items())]


def generate_random_qfree(q, rng, count=20):
    """Generate random oriented q-free digraphs (orders h = q+1 .. q+3)."""
    res = []
    seen = set()
    attempts = 0
    while len(res) < count and attempts < 5000:
        attempts += 1
        h = rng.choice([q + 1, q + 2, min(q + 3, 7)])
        A = np.zeros((h, h), dtype=int)
        # Start with a spanning cycle so strongly connected (most of the time)
        if rng.random() < 0.85:
            for i in range(h):
                A[i, (i + 1) % h] = 1
        edges = [(i, j) for i in range(h) for j in range(h) if i != j and A[i, j] == 0]
        rng.shuffle(edges)
        for (i, j) in edges:
            if rng.random() < 0.5:
                A[i, j] = 1
                if not is_qfree(A, q):
                    A[i, j] = 0
        if np.any(A.sum(axis=1) == 0):
            continue
        sig = (h, A.tobytes())
        if sig not in seen:
            seen.add(sig)
            res.append((f"rand_q{q}_h{h}_{len(res)+1}", A))
    return res


# ---------------------------------------------------------------------------
# Main Stage 1 + Stage 2 Verification & Quantitative Kill-Test Runner
# ---------------------------------------------------------------------------

def main():
    t_start = time.time()
    rng = Random(20261225)
    stats = Counter()

    print("=" * 78)
    print("WAVE 11 SLOT 3: TUTTE-MACMAHON DUALITY & ACSV KILL-TEST / VERIFICATION")
    print("=" * 78)

    # 1. Build recursive host towers G_0..G_6 (q=3) and G_0..G_4 (q=4)
    hosts_q3 = build_hosts(3, 6, materialize_last=False)
    hosts_q4 = build_hosts(4, 4, materialize_last=True)
    check(len(hosts_q3[6][1]) == 22299, "G_6 vertex count mismatch!")
    print(f"[Host Tower] q=3: |V(G_0..G_6)| = {[len(hosts_q3[0][0])] + [len(hosts_q3[k][1]) for k in range(1, 7)]}")
    print(f"[Host Tower] q=4: |V(G_0..G_4)| = {[len(hosts_q4[0][0])] + [len(hosts_q4[k][1]) for k in range(1, 5)]}")

    # 2. Assemble 125+ oriented q-free corpus
    corpus = []  # list of (name, A, q, host_info_or_None)

    # Family A: Base hosts & step-circles (q = 3, 4, 5)
    fam_A = [
        ("G0(3)=C7^{1,2}", circulant_mat(7, [1, 2]), 3),
        ("C4 (q=3)", circulant_mat(4, [1]), 3),
        ("C5 (q=3)", circulant_mat(5, [1]), 3),
        ("C6 (q=3)", circulant_mat(6, [1]), 3),
        ("C8^{1,2} (q=3)", circulant_mat(8, [1, 2]), 3),
        ("F3=C10^{1,2,3} (q=3)", circulant_mat(10, [1, 2, 3]), 3),
        ("C11^{1,2,4} (q=3)", circulant_mat(11, [1, 2, 4]), 3),
        ("G0(4)=C9^{1,2}", circulant_mat(9, [1, 2]), 4),
        ("C5 (q=4)", circulant_mat(5, [1]), 4),
        ("C6 (q=4)", circulant_mat(6, [1]), 4),
        ("C13^{1,2,3} (q=4)", circulant_mat(13, [1, 2, 3]), 4),
        ("G0(5)=C11^{1,2}", circulant_mat(11, [1, 2]), 5),
        ("C6 (q=5)", circulant_mat(6, [1]), 5),
        ("C7 (q=5)", circulant_mat(7, [1]), 5),
    ]
    for name, A, q in fam_A:
        check(is_qfree(A, q), "Fam A not q-free!", name)
        corpus.append((name, A, q, None))

    # Family B: Irregular q-free minimal supports (q = 3, 4, 5)
    irreg_q3 = generate_irregular_min_supports(3, Random(42), count=5)
    irreg_q4 = generate_irregular_min_supports(4, Random(42), count=3)
    irreg_q5 = generate_irregular_min_supports(5, Random(42), count=2)
    for q_val, lst in [(3, irreg_q3), (4, irreg_q4), (5, irreg_q5)]:
        for name, A in lst:
            check(is_qfree(A, q_val), "Irreg not q-free!", name)
            corpus.append((name, A, q_val, None))
    print(f"[Corpus] Family B irregular q-free minimal supports: "
          f"q=3:{len(irreg_q3)}, q=4:{len(irreg_q4)}, q=5:{len(irreg_q5)}")

    # Family C: 66 random oriented q-free digraphs (22 each for q = 3, 4, 5)
    for q_val in (3, 4, 5):
        for name, A in generate_random_qfree(q_val, rng, count=22):
            check(is_qfree(A, q_val), "Rand not q-free!", name)
            corpus.append((name, A, q_val, None))

    # Family D: Active host antichains in G_1..G_6 (q=3) and G_1..G_4 (q=4)
    host_antichains = []
    # Canonical G_0 embeddings in G_1..G_5 (q=3) and G_1..G_4 (q=4)
    for lvl in range(1, 6):
        emb = canonical_G0_embedding(hosts_q3, lvl)
        pairs = hosts_q3[lvl][1]
        check(is_host_antichain(emb, pairs), "G0 emb not antichain", lvl)
        A = induced_from_pairs(emb, pairs)
        check(is_qfree(A, 3), "G0 emb not 3-free")
        host_antichains.append((f"G_{lvl}(q=3)_G0_antichain", A, 3, (emb, pairs)))

    for lvl in range(1, 5):
        emb = canonical_G0_embedding(hosts_q4, lvl)
        pairs = hosts_q4[lvl][1]
        check(is_host_antichain(emb, pairs), "G0(4) emb not antichain", lvl)
        A = induced_from_pairs(emb, pairs)
        check(is_qfree(A, 4), "G0(4) emb not 4-free")
        host_antichains.append((f"G_{lvl}(q=4)_G0_antichain", A, 4, (emb, pairs)))

    # Sampled active SC antichains in G_3, G_4, G_5, G_6 (q=3) and G_3, G_4 (q=4)
    for lvl, tgt, cap in [(3, 8, 5), (4, 8, 5), (5, 8, 5), (6, 6, 5)]:
        parent_n = len(hosts_q3[lvl - 1][0])
        rows_lvl, pairs_lvl = hosts_q3[lvl]
        sampled = sample_host_antichains(
            rows_lvl, pairs_lvl, parent_n, rng,
            target_count=tgt, lengths=(5, 6, 7), max_inter_cap=cap,
            trials=12000 if lvl < 6 else 18000,
        )
        for idx_s, (path, A, mi) in enumerate(sampled):
            check(is_host_antichain(path, pairs_lvl), "Not antichain!", lvl)
            check(is_qfree(A, 3), "Host antichain not 3-free!", lvl)
            host_antichains.append((f"G_{lvl}(q=3)_anti_{idx_s+1}_h{len(path)}_mi{mi}",
                                    A, 3, (path, pairs_lvl)))

    for lvl, tgt in [(3, 5), (4, 5)]:
        parent_n = len(hosts_q4[lvl - 1][0])
        rows_lvl, pairs_lvl = hosts_q4[lvl]
        sampled = sample_host_antichains(
            rows_lvl, pairs_lvl, parent_n, rng,
            target_count=tgt, lengths=(5, 6, 7), max_inter_cap=5, trials=10000,
        )
        for idx_s, (path, A, mi) in enumerate(sampled):
            check(is_host_antichain(path, pairs_lvl), "Not antichain q4!", lvl)
            check(is_qfree(A, 4), "Host antichain not 4-free!", lvl)
            host_antichains.append((f"G_{lvl}(q=4)_anti_{idx_s+1}_h{len(path)}_mi{mi}",
                                    A, 4, (path, pairs_lvl)))

    corpus.extend(host_antichains)
    print(f"[Corpus] TOTAL q-free digraphs & active host antichains: {len(corpus)} "
          f"(including {len(host_antichains)} active host antichains in G_1..G_6)")
    check(len(corpus) >= 120, "Corpus smaller than 120!", len(corpus))

    # -----------------------------------------------------------------------
    # STAGE 1A: Verify Blueprint A Theorem 3.1(1)-(4) across the full corpus
    # -----------------------------------------------------------------------
    print("\n--- STAGE 1A: Exact Verification of Theorem 3.1(1)-(4) ---")
    t_test = Q(1, 7)
    for name, A, q, host_info in corpus:
        h = A.shape[0]
        # Theorem 3.1(1): full symbolic for h <= 5 or sparse h <= 7 (<= 2500 forests)
        if h <= 9 and int(np.prod(A.sum(axis=1) + 1)) <= 25000:
            full_sym = (h <= 5) or (name == "G0(3)=C7^{1,2}")
            nf = verify_thm31_1_exact(A, t_test, full_symbolic=full_sym)
            stats["thm31_1_verified"] += 1
            if full_sym:
                stats["thm31_1_full_symbolic"] += 1
            stats["total_forests_checked"] += nf
        else:
            # Verify det(I - W diag(z)) / prod(1-(Wz)_i) == det(I + L_W(z)) exactly in Q
            d = [int(A[i].sum()) for i in range(h)]
            W_Q = [[Q(int(A[i, j]), 1) / (Q(d[i]) + t_test) for j in range(h)] for i in range(h)]
            primes = [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53]
            z_Q = [Q(1, primes[j % len(primes)]) for j in range(h)]
            Wz = [sum(W_Q[i][j] * z_Q[j] for j in range(h)) for i in range(h)]
            den = [Q(1) - Wz[i] for i in range(h)]
            m1 = [[(Q(1) if i == j else Q(0)) - W_Q[i][j] * z_Q[j] for j in range(h)] for i in range(h)]
            lhs = det_Q(m1)
            for di in den:
                lhs /= di
            m2 = [[(Q(1) + Wz[i] / den[i]) if i == j else (-W_Q[i][j] * z_Q[j] / den[i])
                   for j in range(h)] for i in range(h)]
            check(lhs == det_Q(m2), "Thm 3.1(1) det(I+L) mismatch!", name)
            stats["thm31_1_det_identity_large"] += 1

        # Theorem 3.1(2): exact multidegree recurrence & nonnegativity
        if h == 4:
            _, _, ncells = verify_thm31_2_exact(A, q, t_test, max_m=8)
            stats["thm31_2_exact_m8"] += 1
            stats["thm31_2_multidegrees"] += ncells
        elif h == 5:
            mm = 8 if stats["thm31_2_exact_m8_h5"] < 2 else 3
            _, _, ncells = verify_thm31_2_exact(A, q, t_test, max_m=mm)
            if mm == 8:
                stats["thm31_2_exact_m8"] += 1
                stats["thm31_2_exact_m8_h5"] += 1
            stats["thm31_2_exact_verified"] += 1
            stats["thm31_2_multidegrees"] += ncells
        elif h == 6:
            _, _, ncells = verify_thm31_2_exact(A, q, t_test, max_m=2)
            stats["thm31_2_exact_verified"] += 1
            stats["thm31_2_multidegrees"] += ncells
        elif h == 7 and stats["thm31_2_exact_h7"] < 6:
            _, _, ncells = verify_thm31_2_exact(A, q, t_test, max_m=2)
            stats["thm31_2_exact_h7"] += 1
            stats["thm31_2_exact_verified"] += 1
            stats["thm31_2_multidegrees"] += ncells

        # Theorem 3.1(3): Jeffrey-Kirwan pole cancellation whenever (-1)^{h+1} det A > 0
        detA_approx = int(round(np.linalg.det(A)))
        if detA_approx != 0 and ((-1) ** (h + 1)) * detA_approx > 0:
            verify_thm31_3_exact(A, t_test)
            stats["thm31_3_JK_verified"] += 1

        # Theorem 3.1(4): Parent-nerve determinant identity on ALL host antichains!
        if host_info is not None:
            path, pairs = host_info
            m_nerve, mode = verify_thm31_4_nerve(path, pairs, t_test, symbolic_cap=14)
            stats["thm31_4_nerve_verified"] += 1
            if mode == "symbolic":
                stats["thm31_4_nerve_symbolic"] += 1
            stats["max_nerve_size"] = max(stats["max_nerve_size"], m_nerve)

    print(f"  Thm 3.1(1) exact forest identity verified: {stats['thm31_1_verified']} "
          f"(full SymPy polynomial: {stats['thm31_1_full_symbolic']}, "
          f"large det(I+L) exact-Q: {stats['thm31_1_det_identity_large']}, "
          f"total forests: {stats['total_forests_checked']})")
    print(f"  Thm 3.1(2) exact nonnegativity & girth-q recurrence: "
          f"{stats['thm31_2_exact_verified'] + stats['thm31_2_exact_m8']} graphs, "
          f"{stats['thm31_2_multidegrees']} exact Q multidegrees (incl. m=1..8)")
    print(f"  Thm 3.1(3) exact JK pole annihilation N_W(1+tx)=0 & det(-A)=-|det A|<0: "
          f"{stats['thm31_3_JK_verified']} graphs")
    print(f"  Thm 3.1(4) exact parent-nerve determinant identity on G_1..G_6 antichains: "
          f"{stats['thm31_4_nerve_verified']} antichains "
          f"(full SymPy symbolic: {stats['thm31_4_nerve_symbolic']}, max |N_UT|={stats['max_nerve_size']})")

    # -----------------------------------------------------------------------
    # STAGE 1B: Exact m = 1..20 Transfer-Matrix Decay & Kill-Test K1/K2/K3
    #           on C_7^{1,2} (G_0, q=3), C_9^{1,2} (G_0, q=4), C_{11}^{1,2} (q=5),
    #           and Synthetic s < q Benchmarks C_5^{1,2} (q=3), C_7^{1,2} (q=4)
    # -----------------------------------------------------------------------
    print("\n--- STAGE 1B: Exact Fraction m=1..20 Transfer-Matrix Analysis (K1, K2, K3) ---")
    c12_benchmarks = [
        ("G0(3)=C7^{1,2} [q=3, s=3.5>q]", 7, 3),
        ("G0(4)=C9^{1,2} [q=4, s=4.5>q]", 9, 4),
        ("G0(5)=C11^{1,2} [q=5, s=5.5>q]", 11, 5),
        ("SYNTH C5^{1,2} [q=3, s=2.5<q!]", 5, 3),
        ("SYNTH C7^{1,2} [q=4, s=3.5<q!]", 7, 4),
        ("SYNTH C9^{1,2} [q=5, s=4.5<q!]", 9, 5),
    ]
    for label, n, q in c12_benchmarks:
        A = circulant_mat(n, [1, 2])
        t_Q = Q(1, 2 * n + 1)
        t_f = float(t_Q)
        E_bos, _ = saddle_rate_E(A, t_f, drop_row=None)
        E_for, _ = saddle_rate_E(A, t_f, drop_row=0)
        E_for0, _ = saddle_rate_E(A, 0.0, drop_row=0)
        E_Mac = macmahon_rate_E(A, t_f)
        qt = q * math.log(1.0 + t_f)
        check(abs(E_Mac - E_bos) < 1e-11, "Regular E_Mac != E_bos!", label, E_Mac, E_bos)
        check(abs((E_for - E_bos) - E_for0) < 1e-11, "Regular E_for - E_bos != E_for(0)!")
        covers = disjoint_cycle_covers(A)
        print(f"\n  {label}: t=1/{2*n+1}, E_bos={E_bos:.6f}, q*log(1+t)={qt:.6f}, "
              f"E_for={E_for:.6f}, DeltaE=E_for-E_bos={E_for0:.6f}")
        print(f"    Margins: E_bos - qt = {E_bos - qt:+.6f}, E_for - qt = {E_for - qt:+.6f}")
        prev_rho = None
        m_list = [1, 2, 4, 6, 8, 12, 16, 20, 28] if n <= 7 else [1, 2, 4, 6, 8, 12, 16, 20]
        prev_m = None
        for m in m_list:
            Bm = circulant_12_B_alpha_Q(n, t_Q, [m] * n)
            detDt = (Q(2) + t_Q) ** n
            Zm = Bm / detDt
            Mm = circulant_12_M_diag_Q(n, t_Q, m)
            C_by_r = {}
            for r, mask, cycs in covers:
                wC = (Q(2) + t_Q) ** (-mask.bit_count())
                alpha = [m - ((mask >> j) & 1) for j in range(n)]
                C_by_r[r] = C_by_r.get(r, Q(0)) + wC * circulant_12_B_alpha_Q(n, t_Q, alpha)
            Fm = Bm + sum(((-1) ** r) * v for r, v in C_by_r.items())
            check(Fm >= 0, "Negative Fm on C_n^{1,2}!", label, m, Fm)
            # Proper-forest term S = [n] \ {0}
            alpha1 = [m - (1 if j == 1 else 0) for j in range(n)]
            alpha2 = [m - (1 if j == 2 else 0) for j in range(n)]
            PS = Bm - (circulant_12_B_alpha_Q(n, t_Q, alpha1) +
                       circulant_12_B_alpha_Q(n, t_Q, alpha2)) / (Q(2) + t_Q)
            ZS = PS / ((Q(2) + t_Q) ** (n - 1))
            rho = float(Fm / Bm)
            eta = float(Mm / Bm)
            scale = (1.0 + t_f) ** (q * (m + 1))
            r_str = ", ".join(f"C{r}/B={float(v/Bm):.5f}" for r, v in sorted(C_by_r.items()))
            emp_rate = ""
            if prev_rho is not None and m >= 12:
                emp_rate = f" (emp_decay/m={-math.log(rho/prev_rho)/(m - prev_m):.5f})"
            print(f"    m={m:2d}: Zm*s={float(Zm)*scale:.5f}, Fm/D*s={float(Fm/detDt)*scale:.5f}, "
                  f"PS*s={float(PS)*scale:.3f}, ZS*s={float(ZS)*scale:.5f}, "
                  f"rho={rho:.3e}, eta={eta:.3e} | {r_str}{emp_rate}")
            prev_rho = rho
            prev_m = m

    # -----------------------------------------------------------------------
    # STAGE 1C: Quantitative Kill-Test K1/K2/K3 on Irregular q-Free Minimal
    #           Supports, Active G_4/G_5/G_6 Antichains, F_a, & Synthetic s<q
    # -----------------------------------------------------------------------
    print("\n--- STAGE 1C: Quantitative Kill-Test (Irregular, G_4/G_5/G_6, F_a, Synth s<q) ---")
    # Pick representative irregular minimal supports, G_4/G_5/G_6 antichains, F_a, and synthetic s<q
    quant_suite = []
    # Include all irregular q=3 minimal supports (esp. h=6, h=7 s=3.75/4.33, h=8 r=2!)
    for name, A in irreg_q3:
        quant_suite.append((f"[q=3 IRREG MIN] {name}", A, 3))
    # Include sharpest irregular q=3 minimal support (lowest s) tested at q=4 (s < 4!)
    sharpest_irreg = min(irreg_q3, key=lambda item: float(np.linalg.solve(item[1], np.ones(item[1].shape[0])).sum()))
    quant_suite.append((f"[SYNTH s<q IRREG] {sharpest_irreg[0]} at q=4", sharpest_irreg[1], 4))
    for name, A in irreg_q4[:2]:
        quant_suite.append((f"[q=4 IRREG MIN] {name}", A, 4))
    # Add 2 irregular antichains each from G_4, G_5, G_6 (with (-1)^{h+1} det > 0)
    for lvl in (4, 5, 6):
        added = 0
        for name, A, qv, _ in host_antichains:
            if name.startswith(f"G_{lvl}(q=3)_anti_"):
                h = A.shape[0]
                detA = int(round(np.linalg.det(A)))
                if detA != 0 and ((-1) ** (h + 1)) * detA > 0 and len(set(A.sum(axis=1))) > 1:
                    quant_suite.append((f"[HOST G_{lvl} ANTI] {name}", A, 3))
                    added += 1
                    if added >= 2:
                        break
    # Add dense regular step-circles and r >= 2 synthetic s < q matrices
    quant_suite.extend([
        ("[q=3 STEP F3] C10^{1,2,3} (s=3.33, r=2)", circulant_mat(10, [1, 2, 3]), 3),
        ("[q=3 STEP F4] C13^{1..4} (s=3.25, r=3)", circulant_mat(13, [1, 2, 3, 4]), 3),
        ("[q=3 STEP F5] C16^{1..5} (s=3.20, r=3)", circulant_mat(16, [1, 2, 3, 4, 5]), 3),
        ("[SYNTH s<q r=2] C7^{1,2,3} (T7, q=3, s=2.33)", circulant_mat(7, [1, 2, 3]), 3),
        ("[SYNTH s<q r=2] C8^{1,2,3} (q=3, s=2.67)", circulant_mat(8, [1, 2, 3]), 3),
        ("[SYNTH s<q r=2] C10^{1,2,3} at q=4 (s=3.33)", circulant_mat(10, [1, 2, 3]), 4),
        ("[SYNTH s<q r=2] K4 at q=3 (s=1.33)", circulant_mat(4, [1, 2, 3]), 3),
    ])

    for label, A, q in quant_suite:
        h = A.shape[0]
        d = A.sum(axis=1).astype(float)
        t = 1.0 / (2 * h + 1)
        qt = q * math.log(1.0 + t)
        detA = int(round(np.linalg.det(A)))
        x = np.linalg.solve(A, np.ones(h))
        p = np.linalg.solve(A.T, np.ones(h))
        E_bos, _ = saddle_rate_E(A, t, drop_row=None)
        E_for = min(saddle_rate_E(A, t, drop_row=r)[0] for r in range(h))
        E_for0 = min(saddle_rate_E(A, 0.0, drop_row=r)[0] for r in range(h))
        E_Mac = macmahon_rate_E(A, t)
        print(f"\n  {label}: h={h}, det={detA}, s={x.sum():.4f}, min(x)={x.min():.3f}, min(p)={p.min():.3f}")
        print(f"    Rates: E_bos={E_bos:.6f}, E_Mac={E_Mac:.6f} (gap={E_Mac-E_bos:+.6f}), "
              f"E_for={E_for:.6f} (E_for0={E_for0:.6f}), qt={qt:.6f}")
        print(f"    Margins: E_bos-qt={E_bos-qt:+.6f}, E_for-qt={E_for-qt:+.6f}")

        # Verify strict E_Mac > E_bos on irregular graphs with non-uniform A^T (D+t)^{-1} 1
        if len(set(A.sum(axis=1))) > 1 and np.all(x > 0) and np.all(p > 0):
            W_tmp = A / (d[:, None] + t)
            grad_at_zstar = 1.0 / (1.0 + t * x) - W_tmp.sum(axis=0)
            if np.linalg.norm(grad_at_zstar) > 1e-6:
                check(E_Mac > E_bos + 1e-9, "Expected strict E_Mac > E_bos on irregular!", label)
                stats["irregular_E_Mac_strict_gap"] += 1

        # Exact asymptotic m->inf cycle-cover breakdown c_r(P_t) when h <= 10!
        if h <= 10:
            covers_lim = disjoint_cycle_covers(A)
            Pt = (A / (d[:, None] + t)) * (1.0 + t * x)[None, :]
            c_lim = {}
            for r, mask, cycs in covers_lim:
                w = 1.0
                for cyc in cycs:
                    for k in range(len(cyc)):
                        w *= Pt[cyc[k], cyc[(k + 1) % len(cyc)]]
                c_lim[r] = c_lim.get(r, 0.0) + w
            alt_lim = sum(((-1) ** (r - 1)) * v for r, v in c_lim.items())
            check(abs(alt_lim - 1.0) < 1e-10, "c_r(P_t) alternating sum != 1!", label, alt_lim)
            c_str = ", ".join(f"c_{r}(P_t)={v:.5f}" for r, v in sorted(c_lim.items()))
            print(f"    Asymptotic cycle limits (m->inf): {c_str} [alt_sum={alt_lim:.6f}]")

        # Finite-m exact box computation for h <= 8 (m=1..8 for h<=5, 1..6 for h=6, 1..5 for h=7, 1..3 for h=8)
        if h <= 8:
            max_m = 8 if h <= 5 else (6 if h == 6 else (5 if h == 7 else 3))
            W = A / (d[:, None] + t)
            detDt = float(np.prod(d + t))
            g = exact_B_box_float(W, max_m)
            covers = disjoint_cycle_covers(A)
            # Verify Theorem 3.6 cofactor bound too!
            cof_ratio = verify_thm36_cofactor_bound(A, t, min(max_m, 5 if h <= 7 else 3))
            stats["thm36_cofactor_verified"] += 1
            m_show = [1, 2, 3, max_m] if max_m > 3 else [1, 2, 3]
            for m in m_show:
                Bm = g[(m,) * h]
                Zm = Bm / detDt
                C_by_r = {}
                span_contrib = 0.0
                for r, mask, cycs in covers:
                    wC = 1.0
                    for cyc in cycs:
                        for k in range(len(cyc)):
                            wC *= W[cyc[k], cyc[(k + 1) % len(cyc)]]
                    alpha = tuple(m - ((mask >> j) & 1) for j in range(h))
                    term = wC * g[alpha]
                    C_by_r[r] = C_by_r.get(r, 0.0) + term
                    if mask == (1 << h) - 1:
                        span_contrib += ((-1) ** r) * term
                Fm = Bm + sum(((-1) ** r) * v for r, v in C_by_r.items())
                check(Fm >= -1e-12 * Bm, "Negative Fm!", label, m, Fm)
                # Verify spanning extraction identity (Thm 3.5 / spanning sign):
                Bm_prev = g[(m - 1,) * h]
                expected_span = -(((-1) ** (h + 1)) * detA / detDt) * Bm_prev
                check(abs(span_contrib - expected_span) <= 1e-10 * (abs(expected_span) + 1e-15),
                      "Spanning extraction mismatch!", span_contrib, expected_span)
                rho = Fm / Bm
                Mm = exact_M_diag_float(W, m) if (h <= 6 or (h == 7 and m <= 4) or (h == 8 and m <= 2)) else float("nan")
                scale = (1.0 + t) ** (q * (m + 1))
                max_PS = 0.0
                max_ZS = 0.0
                for r in range(h):
                    outr = [j for j in range(h) if W[r, j] != 0.0]
                    Pr = Bm - sum(W[r, j] * g[tuple(m - (1 if k == j else 0) for k in range(h))]
                                  for j in outr)
                    Zr = Pr / float(np.prod(np.delete(d, r) + t))
                    max_PS = max(max_PS, Pr * scale)
                    max_ZS = max(max_ZS, Zr * scale)
                r_str = ", ".join(f"C{r}/B={v/Bm:.4f}" for r, v in sorted(C_by_r.items()))
                print(f"    m={m}: Zm*s={Zm*scale:.5f}, Fm/D*s={Fm/detDt*scale:.5f}, "
                      f"maxPS*s={max_PS:.3f}, maxZS*s={max_ZS:.5f}, rho={rho:.4f}, "
                      f"M/B={Mm/Bm:.5f}, span/B={span_contrib/Bm:+.4f} | {r_str}")
            print(f"    [Thm 3.6 cofactor bound] max(LHS/RHS) = {cof_ratio:.5f} <= 1.0")

    # -----------------------------------------------------------------------
    # STAGE 2: Verify New Theorems 3.3, 3.4, 3.5 in Exact Arithmetic
    # -----------------------------------------------------------------------
    print("\n--- STAGE 2: Exact Verification of New Theorems 3.3, 3.4, 3.5 ---")

    # Thm 3.4 exact Q convolution B_m = sum M_beta F_gamma
    for name, A in [("C4", circulant_mat(4, [1])),
                    ("C5", circulant_mat(5, [1])),
                    ("C5^{1,2}", circulant_mat(5, [1, 2])),
                    ("irreg_6v", next(A for _, A in irreg_q3 if A.shape[0] == 6))]:
        mm = 3 if A.shape[0] <= 5 else 2
        verify_thm34_convolution_Q(A, Q(1, 7), max_m=mm)
        stats["thm34_conv_verified"] += 1
    print(f"  Thm 3.4 exact Q convolution B_m = sum M_beta F_gamma verified: {stats['thm34_conv_verified']} graphs "
          f"(strict irregular E_Mac > E_bos verified: {stats['irregular_E_Mac_strict_gap']} graphs)")

    # Thm 3.5 exact Q univariate P_t slice & binomial girth-q forest lock
    for name, A, q in [("G0(3)=C7^{1,2}", circulant_mat(7, [1, 2]), 3),
                       ("C4(q=3)", circulant_mat(4, [1]), 3),
                       ("C5(q=4)", circulant_mat(5, [1]), 4),
                       ("C6(q=5)", circulant_mat(6, [1]), 5)] + [
                       (n, A, 3) for n, A in irreg_q3[:3]]:
        if A.shape[0] <= 7 and int(np.prod(A.sum(axis=1) + 1)) <= 20000:
            tau = verify_thm35_Pt_slice_Q(A, q, Q(1, 15))
            stats["thm35_Pt_slice_verified"] += 1
    print(f"  Thm 3.5 exact Q P_t-slice Bernstein & binomial lock tau_k=C(h,k) (k<=q) verified: "
          f"{stats['thm35_Pt_slice_verified']} graphs")

    # Thm 3.3 exact Zero-Mean Gamma Identity verification:
    # For independent V_j ~ Gamma(m+1, z_j^*), E[m/V_j] = z_j^* exactly -> E[N_W(m/V)] = 0!
    # Verify exact analytical moment calculation + Monte Carlo cone split on C_7^{1,2} and C_5^{1,2}!
    np_rng = np.random.default_rng(20261225)
    for label, n in [("C5^{1,2}", 5), ("C7^{1,2}", 7)]:
        A = circulant_mat(n, [1, 2])
        t_Q = Q(1, 2 * n + 1)
        t_f = float(t_Q)
        x = np.linalg.solve(A, np.ones(n))
        z_star = 1.0 + t_f * x
        d = A.sum(axis=1).astype(float)
        W = A / (d[:, None] + t_f)
        AinvT = np.linalg.inv(A.T)
        detA = abs(int(round(np.linalg.det(A))))
        detDt = float(np.prod(d + t_f))
        m = 4
        # Exact F_m from transfer matrix
        covers = disjoint_cycle_covers(A)
        Bm_Q = circulant_12_B_alpha_Q(n, t_Q, [m] * n)
        Fm_Q = Bm_Q
        for r, mask, cycs in covers:
            wC = (Q(2) + t_Q) ** (-mask.bit_count())
            alpha = [m - ((mask >> j) & 1) for j in range(n)]
            Fm_Q += ((-1) ** r) * wC * circulant_12_B_alpha_Q(n, t_Q, alpha)
        exact_E_cone = float(Fm_Q) * (detA / detDt) * float(np.prod(z_star ** (m + 1)))
        # Monte Carlo sample 250,000 draws of V_j ~ Gamma(m+1, scale=1/z_star[j])
        N_mc = 250000
        V = np.column_stack([np_rng.gamma(shape=m + 1, scale=1.0 / z_star[j], size=N_mc)
                             for j in range(n)])
        in_cone = np.all((V @ AinvT.T) >= 0.0, axis=1)
        # Evaluate N_W(m / V) using exact cycle cover polynomial
        M_inv = m / V  # shape (N_mc, n)
        NW_vals = np.ones(N_mc, dtype=np.float64)
        for r, mask, cycs in covers:
            wC = (2.0 + t_f) ** (-mask.bit_count())
            prod_term = np.ones(N_mc, dtype=np.float64)
            for j in bits(mask):
                prod_term *= M_inv[:, j]
            NW_vals += ((-1) ** r) * wC * prod_term
        mc_total = float(np.mean(NW_vals))
        mc_in = float(np.mean(NW_vals * in_cone))
        mc_out = float(np.mean(NW_vals * (~in_cone)))
        se = float(np.std(NW_vals) / math.sqrt(N_mc))
        check(abs(mc_total) < 5.0 * se, "MC E[N_W(m/V)] not near 0!", mc_total, se)
        check(abs(mc_in - exact_E_cone) < 5.0 * se, "MC cone expectation mismatch!", mc_in, exact_E_cone, se)
        check(abs(mc_out + exact_E_cone) < 5.0 * se, "MC complement mismatch!", mc_out, exact_E_cone, se)
        print(f"  Thm 3.3 Gamma identity ({label}, m={m}): exact E[N_W*1_cone]={exact_E_cone:.6f}, "
              f"MC in={mc_in:.6f}, MC out={mc_out:+.6f}, MC total={mc_total:+.6f} (SE={se:.6f})")
        stats["thm33_gamma_verified"] += 1

    print("\n" + "=" * 78)
    print(f"ALL CHECKS PASSED (elapsed {time.time() - t_start:.2f}s)")
    print(f"Summary counters: {dict(stats)}")
    print("=" * 78)


if __name__ == "__main__":
    main()
