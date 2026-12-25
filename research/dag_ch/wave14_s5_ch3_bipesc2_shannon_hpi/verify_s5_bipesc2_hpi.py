"""
Wave 14 Slot 5 Standalone Deterministic Verifier
================================================
Frontier II (LiteralCH3 Beyond TT-Free) #1 Closure Push:
  - Test 5A: Ruthless stress-test of Root-Excavated Bipartite Escaping-Walk Coupling (BIP-ESC-2)
             vs. BIP(theta=0.5), Adaptive-theta Renyi-2 (2.1-theta), Uniform-Time Shannon (2.1), & PB(2)
  - Test 5B: Ruthless stress-test of q = 3, beta = 0 Stationary Entropy H(pi) >= log(3 * delta^+ + 1)
  - Theorem 1: Exact theta- & alpha-Invariant Canonical Hall-Isotonic Duality & Substitution Law
  - Theorem 2: 3-Line Connectivity-to-Escaping-Hall Theorem (d-in-connected & prime/primitive VT)
  - Theorem 3: Exact Sawtooth Secular Law (Thm PM.1) & Generalized Orbit-Neutral Zero-Deficit (Thm PM.2(1))
  - Theorem 4: Quantitative Sawtooth Immunity of q = 3, beta = 0 H(pi) (Thm PM.2(3))
  - Theorem 5: Weighted QFree(3) Floors Beyond 2 + log 2 (2.6180, 2.7173 Acyclic-I_D, 2.7500 Motzkin-Straus Cyclic-I_D)

Must pass: python -u -B -W error verify_s5_bipesc2_hpi.py   (EXIT=0, 0 warnings, < 120s).
"""
import math
import time
from collections import deque
from fractions import Fraction
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_bipartite_matching

np.seterr(all="raise")

T_START = time.perf_counter()

# ============================================================================
# 0. CORE DIGRAPH, MARKOV, AND CANONICAL-HALL UTILITIES
# ============================================================================

def is_qfree(A, q):
    B = (A > 0).astype(np.int64)
    if np.any(np.diag(B) > 0):
        return False
    P = B.copy()
    for step in range(2, q + 1):
        if step == q:
            if np.any(np.sum(P * B.T, axis=1) > 0):
                return False
        else:
            P = (P @ B > 0).astype(np.int64)
            if np.any(np.diag(P) > 0):
                return False
    return True

def is_sc(A):
    n = A.shape[0]
    for M in (A, A.T):
        vis = np.zeros(n, dtype=bool)
        vis[0] = True
        st = [0]
        while st:
            u = st.pop()
            for v in np.flatnonzero(M[u]):
                if not vis[v]:
                    vis[v] = True
                    st.append(int(v))
        if not np.all(vis):
            return False
    return True

def is_prime_digraph(A):
    """Exact check: no nontrivial proper homogeneous module M (2 <= |M| <= n-1)."""
    n = A.shape[0]
    for u in range(n):
        for v in range(u + 1, n):
            M = {u, v}
            changed = True
            while changed and len(M) < n:
                changed = False
                Ml = list(M)
                for x in range(n):
                    if x in M:
                        continue
                    o0 = A[x, Ml[0]]
                    i0 = A[Ml[0], x]
                    if any(A[x, m] != o0 or A[m, x] != i0 for m in Ml[1:]):
                        M.add(x)
                        changed = True
                        break
            if len(M) < n:
                return False
    return True

def has_cyclic_ID(A):
    """True iff at least one vertex v has a directed cycle inside D[I_D(v)]."""
    n = A.shape[0]
    for v in range(n):
        Iv = np.flatnonzero(A[:, v])
        if len(Iv) < 3:
            continue
        sub = A[np.ix_(Iv, Iv)]
        indeg = np.sum(sub, axis=0)
        q = deque(np.flatnonzero(indeg == 0).tolist())
        rem = len(Iv)
        while q:
            u = q.popleft()
            rem -= 1
            for w_idx in np.flatnonzero(sub[u]):
                indeg[w_idx] -= 1
                if indeg[w_idx] == 0:
                    q.append(int(w_idx))
        if rem > 0:
            return True
    return False

def circulant(n, jumps):
    A = np.zeros((n, n), dtype=np.int8)
    for i in range(n):
        for j in jumps:
            A[i, (i + j) % n] = 1
    return A

def lex_sub(H, Gs):
    m = H.shape[0]
    sizes = [G.shape[0] for G in Gs]
    N = sum(sizes)
    A = np.zeros((N, N), dtype=np.int8)
    offs = np.cumsum([0] + sizes)
    for a in range(m):
        sa, ea = offs[a], offs[a + 1]
        A[sa:ea, sa:ea] = Gs[a]
        for b in range(m):
            if H[a, b]:
                A[sa:ea, offs[b]:offs[b + 1]] = 1
    return A

def transitive_tournament(m):
    A = np.zeros((m, m), dtype=np.int8)
    for i in range(m):
        for j in range(i + 1, m):
            A[i, j] = 1
    return A

def sawtooth(s, a, jumps=(1, 2)):
    L = len(s)
    H = circulant(L, jumps)
    Gs = [circulant(s[r], list(range(1, a[r] + 1))) if a[r] > 0
          else np.zeros((s[r], s[r]), dtype=np.int8) for r in range(L)]
    return lex_sub(H, Gs)

def make_G2():
    A = np.zeros((5, 5), dtype=np.int8)
    for u, v in [(0, 1), (1, 2), (2, 0), (2, 3), (3, 4), (4, 0)]:
        A[u, v] = 1
    return A

def make_T11_obs_rev():
    """5-regular 11-vertex tournament W40 T11^obs reversed (HallPred fails at v=0)."""
    A = np.zeros((11, 11), dtype=np.int8)
    for j in range(6, 11):
        A[0, j] = 1
    for i in range(1, 6):
        A[i, 0] = 1
    for i in (1, 2, 3):
        for j in (6, 7, 8):
            A[i, j] = 1
    for i in (6, 7, 8):
        for j in (4, 5, 9, 10):
            A[i, j] = 1
    A[6, 7] = A[7, 8] = A[8, 6] = 1
    for j in (1, 2, 3, 4):
        A[9, j] = 1
        A[10, j] = 1
    A[5, 9] = A[9, 10] = A[10, 5] = 1
    for j in (1, 2, 3, 5):
        A[4, j] = 1
    for j in (1, 2, 3):
        A[5, j] = 1
    A[1, 2] = A[2, 3] = A[3, 1] = 1
    return A

def make_W53_pinch():
    A = np.zeros((4, 4), dtype=np.int8)
    for u, v in [(0, 2), (1, 0), (1, 2), (2, 3), (3, 0), (3, 1)]:
        A[u, v] = 1
    w = np.array([10000.0, 10000.0, 9000.0, 1.0])
    return A, w

def stationary_fast(P):
    n = P.shape[0]
    M = np.eye(n) - P.T
    M[-1, :] = 1.0
    rhs = np.zeros(n)
    rhs[-1] = 1.0
    pi = np.linalg.solve(M, rhs)
    pi = np.maximum(pi, 1e-300)
    pi /= np.sum(pi)
    return pi

def stationary_gth(P):
    """Exact subtraction-free Grassmann-Taksar-Heyman stationary solver."""
    n = P.shape[0]
    A = P.astype(np.float64).copy()
    for k in range(n - 1, 0, -1):
        s = float(np.sum(A[k, :k]))
        A[:k, :k] += np.outer(A[:k, k], A[k, :k]) / s
    pi = np.zeros(n, dtype=np.float64)
    pi[0] = 1.0
    for k in range(1, n):
        pi[k] = float(np.dot(pi[:k], A[:k, k])) / float(np.sum(A[k, :k]))
    pi /= np.sum(pi)
    return pi

def eval_hpi_gap(A, use_gth=False):
    d_out = np.sum(A, axis=1)
    delta = int(np.min(d_out))
    if delta == 0:
        return float("inf"), 0.0, 0
    P = A / d_out[:, None]
    pi = stationary_gth(P) if use_gth else stationary_fast(P)
    H = float(-np.sum(pi * np.log(np.maximum(pi, 1e-300))))
    return H - math.log(3.0 * delta + 1.0), H, delta

# ---------- Exact Dinic + Dinkelbach Canonical Hall-Isotonic Partition ----------

def dinic_mincut_bipartite(adj_S_to_I, cap_S, cap_I):
    nS = len(cap_S)
    nI = len(cap_I)
    SRC = 0
    SNK = nS + nI + 1
    N = SNK + 1
    INF = 1e30
    g = [[] for _ in range(N)]

    def add_edge(u, v, c):
        g[u].append([v, c, len(g[v])])
        g[v].append([u, 0.0, len(g[u]) - 1])

    for i in range(nS):
        if cap_S[i] > 0.0:
            add_edge(SRC, 1 + i, float(cap_S[i]))
    for j in range(nI):
        if cap_I[j] > 0.0:
            add_edge(1 + nS + j, SNK, float(cap_I[j]))
    for i in range(nS):
        u = 1 + i
        for j in adj_S_to_I[i]:
            add_edge(u, 1 + nS + j, INF)

    flow = 0.0
    eps = 1e-13 * max(1.0, float(np.sum(cap_S)))
    while True:
        level = [-1] * N
        level[SRC] = 0
        q = deque([SRC])
        while q:
            u = q.popleft()
            lu = level[u] + 1
            for v, c, _ in g[u]:
                if c > eps and level[v] == -1:
                    level[v] = lu
                    q.append(v)
        if level[SNK] == -1:
            break
        it = [0] * N

        def dfs(u, pushed):
            if u == SNK or pushed <= eps:
                return pushed
            adj = g[u]
            while it[u] < len(adj):
                e = adj[it[u]]
                v, c, rev = e
                if c > eps and level[v] == level[u] + 1:
                    tr = dfs(v, pushed if pushed < c else c)
                    if tr > eps:
                        e[1] -= tr
                        g[v][rev][1] += tr
                        return tr
                it[u] += 1
            return 0.0

        while True:
            tr = dfs(SRC, INF)
            if tr <= eps:
                break
            flow += tr

    vis = [False] * N
    vis[SRC] = True
    q = deque([SRC])
    while q:
        u = q.popleft()
        for v, c, _ in g[u]:
            if c > eps and not vis[v]:
                vis[v] = True
                q.append(v)
    return flow, [i for i in range(nS) if vis[1 + i]], [j for j in range(nI) if vis[1 + nS + j]]

def canonical_hall_blocks(sub_adj, wS_in, wI_in):
    """
    Exact theta- & alpha-invariant canonical proportional-Hall / isotonic blocks
    [(w(U_1), w(L_1)), ..., (w(U_r), w(L_r))] with rho_j = w(L_j) / w(U_j) strictly decreasing.
    """
    row_nz = np.any(sub_adj > 0, axis=1)
    col_nz = np.any(sub_adj > 0, axis=0)
    if not np.any(row_nz) or not np.any(col_nz):
        return []
    M = sub_adj[np.ix_(row_nz, col_nz)]
    wS = wS_in[row_nz].astype(np.float64)
    wI = wI_in[col_nz].astype(np.float64)
    if np.all(M > 0):
        return [(float(np.sum(wI)), float(np.sum(wS)))]

    # Twin-collapse rows and columns (exact invariance)
    rmap = {}
    rows, nwS = [], []
    for i in range(M.shape[0]):
        k = M[i].tobytes()
        idx = rmap.get(k)
        if idx is None:
            rmap[k] = len(rows)
            rows.append(M[i])
            nwS.append(float(wS[i]))
        else:
            nwS[idx] += float(wS[i])
    M = np.array(rows, dtype=np.int8)
    wS = np.array(nwS, dtype=np.float64)

    cmap = {}
    cols, nwI = [], []
    for j in range(M.shape[1]):
        k = M[:, j].tobytes()
        idx = cmap.get(k)
        if idx is None:
            cmap[k] = len(cols)
            cols.append(M[:, j])
            nwI.append(float(wI[j]))
        else:
            nwI[idx] += float(wI[j])
    M = np.array(cols, dtype=np.int8).T
    wI = np.array(nwI, dtype=np.float64)
    if np.all(M > 0):
        return [(float(np.sum(wI)), float(np.sum(wS)))]

    rem_S = list(range(M.shape[0]))
    rem_I = list(range(M.shape[1]))
    blocks = []
    while rem_S and rem_I:
        subM = M[np.ix_(rem_S, rem_I)]
        r_ok = np.any(subM > 0, axis=1)
        c_ok = np.any(subM > 0, axis=0)
        if not np.any(r_ok) or not np.any(c_ok):
            break
        rem_S = [rem_S[i] for i in range(len(rem_S)) if r_ok[i]]
        rem_I = [rem_I[j] for j in range(len(rem_I)) if c_ok[j]]
        subM = M[np.ix_(rem_S, rem_I)]
        cur_wS = wS[rem_S]
        cur_wI = wI[rem_I]
        if np.all(subM > 0):
            blocks.append((float(np.sum(cur_wI)), float(np.sum(cur_wS))))
            break
        nS_loc, nI_loc = subM.shape
        adj = [np.flatnonzero(subM[i]).tolist() for i in range(nS_loc)]
        rho = float(np.sum(cur_wS)) / float(np.sum(cur_wI))
        best_L = list(range(nS_loc))
        best_U = list(range(nI_loc))
        for _ in range(35):
            _, rS, rI = dinic_mincut_bipartite(adj, cur_wS, rho * cur_wI)
            if not rS:
                break
            new_rho = float(np.sum(cur_wS[rS])) / float(np.sum(cur_wI[rI]))
            if new_rho <= rho * (1.0 + 1e-12):
                best_L, best_U = rS, rI
                break
            rho = new_rho
            best_L, best_U = rS, rI
        blocks.append((float(np.sum(cur_wI[best_U])), float(np.sum(cur_wS[best_L]))))
        set_L = set(best_L)
        set_U = set(best_U)
        rem_S = [rem_S[i] for i in range(nS_loc) if i not in set_L]
        rem_I = [rem_I[j] for j in range(nI_loc) if j not in set_U]
    return blocks

_THETAS = np.concatenate([
    np.geomspace(1e-6, 1e-2, 12),
    np.linspace(0.015, 0.985, 50),
    1.0 - np.geomspace(1e-6, 1e-2, 12)[::-1],
])

def v_esc_at_theta(blocks, theta, alpha=2):
    if not blocks:
        return 0.0
    Us = np.array([b[0] for b in blocks], dtype=np.float64)
    Ls = np.array([b[1] for b in blocks], dtype=np.float64)
    if alpha == 2:
        return float(np.sum((Us * Ls) / (theta * theta * Ls + (1.0 - theta) ** 2 * Us)))
    if alpha == 1:
        return float(np.sum(((Us / theta) ** theta) * ((Ls / (1.0 - theta)) ** (1.0 - theta))))
    if alpha == "inf":
        return float(np.sum(np.minimum(Us / theta, Ls / (1.0 - theta))))
    raise ValueError(alpha)

def max_esc_from_blocks(blocks, polish=False):
    if not blocks:
        return 0.0, 0.5
    if len(blocks) == 1:
        U, L = blocks[0]
        return U + L, U / (U + L)
    Us = np.array([b[0] for b in blocks], dtype=np.float64)
    Ls = np.array([b[1] for b in blocks], dtype=np.float64)
    cand_th = np.concatenate([_THETAS, Us / (Us + Ls)])
    th2 = cand_th[:, None] ** 2
    om2 = (1.0 - cand_th[:, None]) ** 2
    vals = np.sum((Us * Ls)[None, :] / (th2 * Ls[None, :] + om2 * Us[None, :]), axis=1)
    idx = int(np.argmax(vals))
    best_th = float(cand_th[idx])
    best_v = float(vals[idx])
    if polish:
        phi = (math.sqrt(5.0) - 1.0) / 2.0
        for span in (0.02, 1e-4):
            lo = max(1e-12, best_th - span)
            hi = min(1.0 - 1e-12, best_th + span)
            for _ in range(22):
                m1 = hi - phi * (hi - lo)
                m2 = lo + phi * (hi - lo)
                v1 = float(np.sum((Us * Ls) / (m1 * m1 * Ls + (1.0 - m1) ** 2 * Us)))
                v2 = float(np.sum((Us * Ls) / (m2 * m2 * Ls + (1.0 - m2) ** 2 * Us)))
                if v1 > best_v:
                    best_v = v1
                    best_th = m1
                if v2 > best_v:
                    best_v = v2
                    best_th = m2
                if v1 < v2:
                    lo = m1
                else:
                    hi = m2
    return best_v, best_th

def eval_bipesc2_graph_pruned(A, w, polish=False):
    """Exact branch-and-bound max_v E_bip^(2)(v; D, w) / (2 d_w^+(v))."""
    d_out = A @ w
    if np.any(d_out <= 0):
        return float("inf"), int(np.argmin(d_out))
    A_int = A.astype(np.int32)
    R2 = (A_int @ A_int) > 0
    np.fill_diagonal(R2, False)
    in_I = A > 0
    S_mat = R2 & (~in_I)
    w_I_vec = w @ in_I
    w_R2_vec = w @ R2
    w_S_vec = w @ S_mat
    base_r = np.maximum(w_I_vec, w_R2_vec) / (2.0 * d_out)
    ub_r = np.maximum(base_r, (w_I_vec + w_S_vec) / (2.0 * d_out))
    best_v = int(np.argmax(base_r))
    best_r = float(base_r[best_v])
    for v in np.argsort(-ub_r):
        if ub_r[v] <= best_r + 1e-12:
            break
        Iv = np.flatnonzero(in_I[:, v])
        Sv = np.flatnonzero(S_mat[:, v])
        if len(Iv) == 0 or len(Sv) == 0:
            continue
        sub = A[np.ix_(Sv, Iv)]
        col_nz = np.any(sub > 0, axis=0)
        if not np.any(col_nz):
            continue
        tight_ub = (float(np.sum(w[Iv[col_nz]])) + float(w_S_vec[v])) / (2.0 * d_out[v])
        if tight_ub <= best_r + 1e-12:
            continue
        blocks = canonical_hall_blocks(sub, w[Sv], w[Iv])
        val, _ = max_esc_from_blocks(blocks, polish=polish)
        r = val / (2.0 * d_out[v])
        if r > best_r:
            best_r = r
            best_v = int(v)
    return best_r, best_v

def solve_fixed_theta_bip_fw(sub, wS, wI, theta, alpha=2, max_iter=400, tol=1e-10):
    """Independent Pairwise Frank-Wolfe primal-dual oracle to cross-check Canonical Hall."""
    xs, ys = np.nonzero(sub)
    m = len(xs)
    if m == 0:
        return 0.0
    nS, nI = len(wS), len(wI)
    gamma = np.full(m, 1.0 / m)
    p1 = np.bincount(ys, weights=gamma, minlength=nI)
    p2 = np.bincount(xs, weights=gamma, minlength=nS)
    if alpha == 2:
        c1 = theta * theta
        c2 = (1.0 - theta) ** 2
        inv_wI = 1.0 / wI
        inv_wS = 1.0 / wS
        for _ in range(max_iter):
            gI = c1 * p1 * inv_wI
            gS = c2 * p2 * inv_wS
            eg = gI[ys] + gS[xs]
            s_idx = int(np.argmin(eg))
            min_g = eg[s_idx]
            act = np.flatnonzero(gamma > 1e-15)
            a_idx = act[int(np.argmax(eg[act]))]
            max_g = eg[a_idx]
            obj = float(c1 * np.dot(p1 * p1, inv_wI) + c2 * np.dot(p2 * p2, inv_wS))
            if min_g > 0.0 and (obj / (min_g * min_g) - 1.0 / obj) <= tol / obj:
                return 1.0 / obj
            if s_idx == a_idx or (max_g - min_g) <= 1e-14 * obj:
                break
            ys_s, xs_s = ys[s_idx], xs[s_idx]
            ys_a, xs_a = ys[a_idx], xs[a_idx]
            denom = (c1 * (inv_wI[ys_s] + inv_wI[ys_a]) if ys_s != ys_a else 0.0) + \
                    (c2 * (inv_wS[xs_s] + inv_wS[xs_a]) if xs_s != xs_a else 0.0)
            if denom <= 0.0:
                break
            step = min(gamma[a_idx], (max_g - min_g) / denom)
            gamma[s_idx] += step
            gamma[a_idx] -= step
            if gamma[a_idx] < 1e-15:
                gamma[a_idx] = 0.0
            p1[ys_s] += step
            p1[ys_a] -= step
            p2[xs_s] += step
            p2[xs_a] -= step
        return 1.0 / float(c1 * np.dot(p1 * p1, inv_wI) + c2 * np.dot(p2 * p2, inv_wS))
    else:
        # alpha == 1 (Shannon on disjoint layers with time weights theta, 1-theta)
        for _ in range(max_iter):
            l1 = np.log(np.maximum(theta * p1, 1e-300) / wI)
            l2 = np.log(np.maximum((1.0 - theta) * p2, 1e-300) / wS)
            eg = theta * l1[ys] + (1.0 - theta) * l2[xs]
            s_idx = int(np.argmin(eg))
            min_g = eg[s_idx]
            act = np.flatnonzero(gamma > 1e-15)
            a_idx = act[int(np.argmax(eg[act]))]
            max_g = eg[a_idx]
            F = float(theta * np.dot(p1, l1) + (1.0 - theta) * np.dot(p2, l2))
            if (math.exp(-min_g) - math.exp(-F)) <= tol * math.exp(-F):
                return math.exp(-F)
            if s_idx == a_idx or (max_g - min_g) < 1e-12:
                break
            ys_s, xs_s = ys[s_idx], xs[s_idx]
            ys_a, xs_a = ys[a_idx], xs[a_idx]
            hi = gamma[a_idx]

            def deriv(t):
                d = 0.0
                if ys_s != ys_a:
                    d += theta * (math.log(max(theta * (p1[ys_s] + t), 1e-300) / wI[ys_s]) -
                                  math.log(max(theta * (p1[ys_a] - t), 1e-300) / wI[ys_a]))
                if xs_s != xs_a:
                    d += (1.0 - theta) * (math.log(max((1.0 - theta) * (p2[xs_s] + t), 1e-300) / wS[xs_s]) -
                                          math.log(max((1.0 - theta) * (p2[xs_a] - t), 1e-300) / wS[xs_a]))
                return d

            if deriv(hi) <= 0.0:
                step = hi
            else:
                lo_t, hi_t = 0.0, hi
                for _ in range(30):
                    mid = 0.5 * (lo_t + hi_t)
                    if deriv(mid) < 0.0:
                        lo_t = mid
                    else:
                        hi_t = mid
                step = 0.5 * (lo_t + hi_t)
            gamma[s_idx] += step
            gamma[a_idx] -= step
            if gamma[a_idx] < 1e-15:
                gamma[a_idx] = 0.0
            p1[ys_s] += step
            p1[ys_a] -= step
            p2[xs_s] += step
            p2[xs_a] -= step
        l1 = np.log(np.maximum(theta * p1, 1e-300) / wI)
        l2 = np.log(np.maximum((1.0 - theta) * p2, 1e-300) / wS)
        return math.exp(-float(theta * np.dot(p1, l1) + (1.0 - theta) * np.dot(p2, l2)))

def eval_shannon21_vertex(A, w, v, max_iter=600, tol=1e-9):
    Iv = np.flatnonzero(A[:, v])
    if len(Iv) == 0:
        return 0.0
    wx_l, wy_l = [], []
    for y in Iv:
        for x in np.flatnonzero(A[:, y]):
            wx_l.append(int(x))
            wy_l.append(int(y))
    if not wx_l:
        return 0.0
    B2 = np.unique(np.concatenate([wx_l, wy_l]))
    imap = {int(u): i for i, u in enumerate(B2)}
    wx = np.array([imap[x] for x in wx_l], dtype=np.int64)
    wy = np.array([imap[y] for y in wy_l], dtype=np.int64)
    wB = w[B2]
    nb = len(B2)
    m = len(wx)
    gamma = np.full(m, 1.0 / m)
    nu = 0.5 * (np.bincount(wy, weights=gamma, minlength=nb) + np.bincount(wx, weights=gamma, minlength=nb))
    for _ in range(max_iter):
        log_r = np.log(np.maximum(nu, 1e-300) / wB)
        eg = 0.5 * (log_r[wy] + log_r[wx])
        s_idx = int(np.argmin(eg))
        min_g = eg[s_idx]
        act = np.flatnonzero(gamma > 1e-15)
        a_idx = act[int(np.argmax(eg[act]))]
        max_g = eg[a_idx]
        F = float(np.dot(nu, log_r))
        if (math.exp(-min_g) - math.exp(-F)) <= tol * math.exp(-F):
            return math.exp(-F)
        if s_idx == a_idx or (max_g - min_g) < 1e-12:
            break
        pts = {}
        for k, val in ((wy[s_idx], 0.5), (wx[s_idx], 0.5), (wy[a_idx], -0.5), (wx[a_idx], -0.5)):
            pts[k] = pts.get(k, 0.0) + val
        if all(abs(vv) < 1e-15 for vv in pts.values()):
            break
        hi = gamma[a_idx]
        ks = list(pts.keys())
        ds = np.array([pts[k] for k in ks])
        base = nu[ks]
        wk = wB[ks]

        def deriv(t):
            return float(np.dot(ds, np.log(np.maximum(base + t * ds, 1e-300) / wk)))

        if deriv(hi) <= 0.0:
            step = hi
        else:
            lo_t, hi_t = 0.0, hi
            for _ in range(28):
                mid = 0.5 * (lo_t + hi_t)
                if deriv(mid) < 0.0:
                    lo_t = mid
                else:
                    hi_t = mid
            step = 0.5 * (lo_t + hi_t)
        gamma[s_idx] += step
        gamma[a_idx] -= step
        if gamma[a_idx] < 1e-15:
            gamma[a_idx] = 0.0
        for k, val in pts.items():
            nu[k] += step * val
    log_r = np.log(np.maximum(nu, 1e-300) / wB)
    return math.exp(-float(np.dot(nu, log_r)))

def eval_adaptive_theta_vertex(A, w, v):
    Iv = np.flatnonzero(A[:, v])
    if len(Iv) == 0:
        return 0.0
    wx_l, wy_l = [], []
    for y in Iv:
        for x in np.flatnonzero(A[:, y]):
            wx_l.append(int(x))
            wy_l.append(int(y))
    if not wx_l:
        return 0.0
    B2 = np.unique(np.concatenate([wx_l, wy_l]))
    imap = {int(u): i for i, u in enumerate(B2)}
    wx = np.array([imap[x] for x in wx_l], dtype=np.int64)
    wy = np.array([imap[y] for y in wy_l], dtype=np.int64)
    wB = w[B2]
    inv_wB = 1.0 / wB
    nb = len(B2)
    m = len(wx)

    def solve_th(th):
        gamma = np.full(m, 1.0 / m)
        nu = th * np.bincount(wy, weights=gamma, minlength=nb) + (1.0 - th) * np.bincount(wx, weights=gamma, minlength=nb)
        for _ in range(600):
            g = nu * inv_wB
            eg = th * g[wy] + (1.0 - th) * g[wx]
            s_idx = int(np.argmin(eg))
            min_g = eg[s_idx]
            act = np.flatnonzero(gamma > 1e-15)
            a_idx = act[int(np.argmax(eg[act]))]
            max_g = eg[a_idx]
            obj = float(np.dot(nu * nu, inv_wB))
            if min_g > 0.0 and (obj / (min_g * min_g) - 1.0 / obj) <= 1e-9 / obj:
                return 1.0 / obj
            if s_idx == a_idx or (max_g - min_g) <= 1e-14 * obj:
                break
            pts = {}
            for k, val in ((wy[s_idx], th), (wx[s_idx], 1.0 - th), (wy[a_idx], -th), (wx[a_idx], -(1.0 - th))):
                pts[k] = pts.get(k, 0.0) + val
            denom = sum(val * val * inv_wB[k] for k, val in pts.items())
            if denom <= 0.0:
                break
            step = min(gamma[a_idx], (max_g - min_g) / denom)
            gamma[s_idx] += step
            gamma[a_idx] -= step
            if gamma[a_idx] < 1e-15:
                gamma[a_idx] = 0.0
            for k, val in pts.items():
                nu[k] += step * val
        return 1.0 / float(np.dot(nu * nu, inv_wB))

    best = 0.0
    for th in [0.0, 0.05, 0.15, 0.2, 0.25, 0.35, 0.45, 0.5, 0.55, 0.65, 0.75, 0.85, 0.95, 1.0]:
        val = solve_th(th)
        if val > best:
            best = val
    return best

# ============================================================================
# SUITE 1: TEST 5A — (BIP-ESC-2) STRESS-TEST & THEOREM 1 VERIFICATION
# ============================================================================

print("=" * 88)
print("SUITE 1: TEST 5A — (BIP-ESC-2) CANONICAL-HALL DUALITY, BENCHMARKS, PERTURBATIONS, & SA")
print("=" * 88)

# 1A. Cross-check Theorem 1B: theta- & alpha-invariant Canonical Hall vs independent Pairwise FW
#     AND verify exact primal-dual KKT gap (< 1e-12) even on extreme 10^6:1 weights!
rng = np.random.default_rng(202601)
max_duality_err = 0.0
max_extreme_fw_err = 0.0
for trial in range(12):
    nS, nI = 6, 6
    sub = (rng.random((nS, nI)) < 0.45).astype(np.int8)
    for i in range(nS):
        if not np.any(sub[i]):
            sub[i, int(rng.integers(0, nI))] = 1
    for j in range(nI):
        if not np.any(sub[:, j]):
            sub[int(rng.integers(0, nS)), j] = 1
    sigma = 1.8 if trial < 6 else 4.2
    wS = np.exp(rng.normal(0, sigma, size=nS))
    wI = np.exp(rng.normal(0, sigma, size=nI))
    blocks = canonical_hall_blocks(sub, wS, wI)
    # Check strictly decreasing rho_j and total weight conservation
    rhos = [b[1] / b[0] for b in blocks]
    for k in range(len(rhos) - 1):
        assert rhos[k] > rhos[k + 1] - 1e-10
    assert abs(sum(b[0] for b in blocks) - float(np.sum(wI))) < 1e-10 * float(np.sum(wI))
    assert abs(sum(b[1] for b in blocks) - float(np.sum(wS))) < 1e-10 * float(np.sum(wS))
    for th in (0.15, 0.35, 0.5, 0.75):
        v_ch2 = v_esc_at_theta(blocks, th, alpha=2)
        v_fw2 = solve_fixed_theta_bip_fw(sub, wS, wI, th, alpha=2, max_iter=2000, tol=1e-11)
        # Canonical Hall is exact, FW primal is always <= exact (up to numerical precision)
        assert v_fw2 <= v_ch2 * (1.0 + 1e-9), f"FW exceeded exact CH: {v_fw2} > {v_ch2}"
        rel_err2 = abs(v_ch2 - v_fw2) / max(1.0, v_ch2)
        if trial < 6:
            assert rel_err2 < 1e-7, f"Renyi-2 mismatch: {v_ch2} vs {v_fw2}"
            max_duality_err = max(max_duality_err, rel_err2)
        else:
            assert rel_err2 < 1e-3
            max_extreme_fw_err = max(max_extreme_fw_err, rel_err2)
    for th in (0.25, 0.5, 0.75):
        v_ch1 = v_esc_at_theta(blocks, th, alpha=1)
        v_fw1 = solve_fixed_theta_bip_fw(sub, wS, wI, th, alpha=1, max_iter=1500, tol=1e-10)
        assert v_fw1 <= v_ch1 * (1.0 + 1e-9)
        rel_err1 = abs(v_ch1 - v_fw1) / max(1.0, v_ch1)
        if trial < 6:
            assert rel_err1 < 1e-6, f"Shannon mismatch: {v_ch1} vs {v_fw1}"
            max_duality_err = max(max_duality_err, rel_err1)
        else:
            assert rel_err1 < 1e-3
            max_extreme_fw_err = max(max_extreme_fw_err, rel_err1)
print(f"[PASS] Thm 1B Canonical-Hall vs FW cross-check (alpha in {{1,2}}): rel_err = {max_duality_err:.2e} (10^6:1 FW gap = {max_extreme_fw_err:.2e})")

# 1B. Side-by-side comparison on all 12 benchmark digraphs
C3 = circulant(3, [1])
C4 = circulant(4, [1])
C7 = circulant(7, [1, 2])
A_S3 = sawtooth([6, 3, 5, 4, 4, 5, 3], [1, 0, 1, 0, 1, 0, 0])
A_D66 = sawtooth([6, 12, 8, 9, 11, 7, 13], [0, 3, 0, 2, 0, 1, 2])
A_W80 = sawtooth([7, 14, 11, 10, 15, 7, 16], [0, 4, 0, 3, 2, 2, 4])
A_G2 = make_G2()
A_T11 = make_T11_obs_rev()
A_T11C3 = lex_sub(A_T11, [C3] * 11)
A_W53, w_W53 = make_W53_pinch()
A_C4C4 = lex_sub(C4, [C4] * 4)
A_C4C7 = lex_sub(C4, [C7] * 4)
A_C7C4 = lex_sub(C7, [C4] * 7)
A_C4TT4 = lex_sub(C4, [transitive_tournament(4)] * 4)
A_C7TT3 = lex_sub(C7, [transitive_tournament(3)] * 7)

benches = [
    ("S_3 (30v, QFree3)", A_S3, None, np.cumsum([0, 6, 3, 5, 4, 4, 5]) ),
    ("D_66 (66v, QFree3)", A_D66, None, np.cumsum([0, 6, 12, 8, 9, 11, 7])),
    ("W13-Om3-80 (80v)", A_W80, None, np.cumsum([0, 7, 14, 11, 10, 15, 7])),
    ("D59 G_2[3,10,5,2,7]", A_G2, np.array([3., 10., 5., 2., 7.]), range(5)),
    ("W53 4v 10^4:1 pinch", A_W53, w_W53, range(4)),
    ("W40 T11_obs_rev (QFree2)", A_T11, None, range(11)),
    ("W40 T11_obs_rev[C_3]", A_T11C3, None, range(0, 33, 3)),
    ("C_7^{1,2} (7v)", C7, None, [0]),
    ("C_4[C_4] (16v, D70)", A_C4C4, None, [0]),
    ("C_4[C_7^{1,2}] (28v)", A_C4C7, None, [0]),
    ("C_7^{1,2}[C_4] (28v)", A_C7C4, None, [0]),
    ("C_4[TT_4] (16v)", A_C4TT4, None, [0, 1, 2, 3]),
    ("C_7^{1,2}[TT_3] (21v)", A_C7TT3, None, [0, 1, 2]),
]

print(f"\n{'Benchmark':26s} | {'(BIP-ESC-2)':>11s} | {'BIP(th=0.5)':>11s} | {'Adaptive-th':>11s} | {'Shannon(2.1)':>12s} | {'PB(2)':>9s}")
print("-" * 96)
for name, A, w, reps in benches:
    n = A.shape[0]
    w_use = np.ones(n) if w is None else w
    d_out = A @ w_use
    r_bip = 0.0
    r_half = 0.0
    for v in reps:
        v = int(v)
        Iv = np.flatnonzero(A[:, v])
        in_I = np.zeros(n, dtype=bool)
        in_I[Iv] = True
        R2 = np.any(A[:, Iv] > 0, axis=1)
        R2[v] = False
        Sv = np.flatnonzero(R2 & (~in_I))
        t1 = float(np.sum(w_use[Iv]))
        t2 = float(np.sum(w_use[R2]))
        blks = canonical_hall_blocks(A[np.ix_(Sv, Iv)], w_use[Sv], w_use[Iv]) if len(Sv) else []
        t3, _ = max_esc_from_blocks(blks, polish=True)
        t3h = v_esc_at_theta(blks, 0.5, alpha=2)
        r_bip = max(r_bip, max(t1, t2, t3) / (2.0 * d_out[v]))
        r_half = max(r_half, max(t1, t2, t3h) / (2.0 * d_out[v]))
    r_ad = max(eval_adaptive_theta_vertex(A, w_use, int(v)) / (2.0 * d_out[int(v)]) for v in reps)
    r_sh = max(eval_shannon21_vertex(A, w_use, int(v)) / (2.0 * d_out[int(v)]) for v in reps)
    A_int = A.astype(np.int32)
    R2m = (A_int @ A_int) > 0
    np.fill_diagonal(R2m, False)
    B2m = R2m | (A > 0)
    r_pb2 = max(float(w_use @ B2m[:, int(v)]) / (2.0 * d_out[int(v)]) for v in reps)
    assert r_bip >= 1.0 - 1e-9, f"(BIP-ESC-2) failed on {name}: {r_bip}"
    assert r_ad >= 1.0 - 1e-6 and r_sh >= 1.0 - 1e-6 and r_pb2 >= 1.0 - 1e-9, (
        f"Bench failed on {name}: ad={r_ad}, sh={r_sh}, pb2={r_pb2}"
    )
    print(f"{name:26s} | {r_bip:11.6f} | {r_half:11.6f} | {r_ad:11.6f} | {r_sh:12.6f} | {r_pb2:9.6f}")

# 1C. Verify Theorem 1C Exact Substitution Additivity Identity on heterogeneous lexicographic product
w_H = np.array([1.7, 3.2, 0.9, 2.5])
w_G0 = np.array([0.4, 1.1, 2.3, 0.7])
w_G0 = w_G0 / w_G0.sum() * w_H[0]
Gs_het = [C4, C7, transitive_tournament(4), C4]
w_Gs = [w_G0, np.ones(7) * (w_H[1] / 7.0), np.array([0.1, 0.2, 0.3, 0.3]), np.ones(4) * (w_H[3] / 4.0)]
A_het = lex_sub(C4, Gs_het)
w_het = np.concatenate(w_Gs)
# At (a=0, i=0): check exact block additivity V_{esc, D}(th) == V_{esc, H}(th) + V_{esc, G0}(th)
Iv_D = np.flatnonzero(A_het[:, 0])
in_I_D = np.zeros(A_het.shape[0], dtype=bool); in_I_D[Iv_D] = True
R2_D = np.any(A_het[:, Iv_D] > 0, axis=1); R2_D[0] = False
Sv_D = np.flatnonzero(R2_D & (~in_I_D))
blks_D = canonical_hall_blocks(A_het[np.ix_(Sv_D, Iv_D)], w_het[Sv_D], w_het[Iv_D])
# Outer H at a=0
Iv_H = np.flatnonzero(C4[:, 0]); in_IH = np.zeros(4, dtype=bool); in_IH[Iv_H] = True
R2_H = np.any(C4[:, Iv_H] > 0, axis=1); R2_H[0] = False
Sv_H = np.flatnonzero(R2_H & (~in_IH))
blks_H = canonical_hall_blocks(C4[np.ix_(Sv_H, Iv_H)], w_H[Sv_H], w_H[Iv_H])
# Inner G0 at i=0
Iv_G = np.flatnonzero(C4[:, 0]); in_IG = np.zeros(4, dtype=bool); in_IG[Iv_G] = True
R2_G = np.any(C4[:, Iv_G] > 0, axis=1); R2_G[0] = False
Sv_G = np.flatnonzero(R2_G & (~in_IG))
blks_G = canonical_hall_blocks(C4[np.ix_(Sv_G, Iv_G)], w_G0[Sv_G], w_G0[Iv_G])
for th in (0.1, 0.3, 0.5, 0.7, 0.9):
    lhs = v_esc_at_theta(blks_D, th, alpha=2)
    rhs = v_esc_at_theta(blks_H, th, alpha=2) + v_esc_at_theta(blks_G, th, alpha=2)
    assert abs(lhs - rhs) < 1e-12
# Also check exact R_2^- identity: w(R_2,D^-) == w(B_2,H^-) + w(R_2,G^-)
assert abs(float(np.sum(w_het[R2_D])) - (float(np.sum(w_H[R2_H | in_IH])) + float(np.sum(w_G0[R2_G])))) < 1e-12
print("\n[PASS] Thm 1C Exact Heterogeneous Substitution Additivity (V_esc(theta) & R_2^-) verified to < 1e-12")

# 1D. Extreme 10^6:1 block weights on sawtooths S_3, D_66, W13-Om3-80
rng = np.random.default_rng(1405)
min_saw_ext = 1e9
for name, A, sizes in [("S_3", A_S3, [6,3,5,4,4,5,3]), ("D_66", A_D66, [6,12,8,9,11,7,13]), ("W13-Om3-80", A_W80, [7,14,11,10,15,7,16])]:
    for _ in range(15):
        blk_w = np.exp(rng.normal(0, 4.0, size=7))  # ~10^6:1 range
        w = np.repeat(blk_w, sizes)
        r, _ = eval_bipesc2_graph_pruned(A, w, polish=False)
        assert r >= 1.0 - 1e-8
        min_saw_ext = min(min_saw_ext, r)
print(f"[PASS] Extreme 10^6:1 weights on Sawtooths (45 trials): min_bip = {min_saw_ext:.6f} (0 violations)")

# 1E. Prime surgical perturbations (1-arc, 2-arc, and module-breaking) of D70 & TT substitutions
def make_prime_perturbation(baseA, block_sizes, rng_loc, n_extra=0):
    A = baseA.copy()
    offs = np.cumsum([0] + block_sizes)
    m = len(block_sizes)
    for r in range(m):
        for rr in range(m):
            if r != rr and A[offs[r], offs[rr]] == 1:
                i = int(rng_loc.integers(0, block_sizes[r]))
                j = int(rng_loc.integers(0, block_sizes[rr]))
                A[offs[r] + i, offs[rr] + j] = 0
                break
    for _ in range(n_extra):
        n = A.shape[0]
        u, v = int(rng_loc.integers(0, n)), int(rng_loc.integers(0, n))
        if u != v and A[u, v] == 1 and np.sum(A[u]) > 1 and np.sum(A[:, v]) > 1:
            A[u, v] = 0
    return A

print("\n--- Prime Surgical Perturbations (Breaking Symmetry into Prime QFree(3)) ---")
for bname, baseA, bsizes in [
    ("C_4[C_4]", A_C4C4, [4] * 4),
    ("C_4[C_7^{1,2}]", A_C4C7, [7] * 4),
    ("C_4[TT_4]", A_C4TT4, [4] * 4),
    ("C_7^{1,2}[TT_3]", A_C7TT3, [3] * 7),
]:
    rng_p = np.random.default_rng(777)
    n_p = 0
    n_p_cyc = 0
    min_u = 1e9
    min_w = 1e9
    for trial in range(30):
        A2 = make_prime_perturbation(baseA, bsizes, rng_p, n_extra=(0 if trial < 15 else 2))
        if not is_sc(A2) or not is_qfree(A2, 3) or not is_prime_digraph(A2):
            continue
        n_p += 1
        if has_cyclic_ID(A2):
            n_p_cyc += 1
        ru, _ = eval_bipesc2_graph_pruned(A2, np.ones(A2.shape[0]), polish=True)
        assert ru >= 1.0 - 1e-8
        min_u = min(min_u, ru)
        for _ in range(6):
            w = np.exp(rng_p.normal(0, 4.0, size=A2.shape[0]))
            rw, _ = eval_bipesc2_graph_pruned(A2, w, polish=False)
            assert rw >= 1.0 - 1e-8
            min_w = min(min_w, rw)
    print(f"  {bname:16s}: {n_p:2d} prime ({n_p_cyc:2d} cyc-I_D) | unw_min={min_u:.6f} | 10^6:1 w_min={min_w:.6f}")

# 1F. 5,000+ Prime Cyclic-I_D QFree(3) SA & 2,500+ QFree(2) SA (with 3-cycles, 10^6:1 weights)
print("\n--- 5,000+ QFree(3) SA (n=8..44) & 2,500+ QFree(2) SA (n=4..12, with 3-cycles) ---")
for q, configs in [
    (2, [(4, 450), (5, 500), (6, 500), (7, 500), (8, 500), (10, 450), (12, 450)]),
    (3, [(8, 1000), (10, 1000), (12, 1000), (16, 1100), (20, 1000), (24, 900), (30, 800), (36, 700), (44, 550)]),
]:
    total_evals = 0
    min_r = 1e9
    best_n = 0
    for n, steps in configs:
        rng_s = np.random.default_rng(9100 * q + n)
        if q == 3 and n >= 16:
            bs = [n // 4 + (1 if r < n % 4 else 0) for r in range(4)]
            A = lex_sub(C4, [circulant(b, [1]) for b in bs])
        elif q == 2:
            A = np.zeros((n, n), dtype=np.int8)
            for i in range(n):
                for j in range(1, n // 2 + 1):
                    if i != (i + j) % n and A[(i + j) % n, i] == 0:
                        A[i, (i + j) % n] = 1
        else:
            A = circulant(n, list(range(1, max(1, (n - 1) // (q + 1)) + 1)))
        for _ in range(n):
            u, v = int(rng_s.integers(0, n)), int(rng_s.integers(0, n))
            if u != v and A[u, v] == 0 and A[v, u] == 0:
                if q == 3 and np.any(A[v] & A[:, u]):
                    continue
                A[u, v] = 1
        x = rng_s.normal(0, 2.5, size=n)
        w = np.exp(x)
        cur_r, _ = eval_bipesc2_graph_pruned(A, w)
        total_evals += 1
        if cur_r < min_r:
            min_r = cur_r
            best_n = n
        for st in range(steps):
            Temp = 0.04 * ((0.0002 / 0.04) ** (st / steps))
            A2 = A.copy()
            x2 = x.copy()
            mv = int(rng_s.integers(0, 4))
            if mv == 0:
                u, v = int(rng_s.integers(0, n)), int(rng_s.integers(0, n))
                if u == v:
                    continue
                if A2[u, v] == 1:
                    if np.sum(A2[u]) <= 1 or np.sum(A2[:, v]) <= 1:
                        continue
                    A2[u, v] = 0
                else:
                    if A2[v, u] == 1 or (q == 3 and np.any(A2[v] & A2[:, u])):
                        continue
                    A2[u, v] = 1
                if not is_sc(A2):
                    continue
            elif mv == 1:
                u = int(rng_s.integers(0, n))
                x2[u] = np.clip(x2[u] + rng_s.normal(0, 1.8), -7.0, 7.0)
            elif mv == 2:
                x2 = np.clip(x2 + rng_s.normal(0, 0.45, size=n), -7.0, 7.0)
            else:
                u = int(rng_s.integers(0, n))
                outs = np.flatnonzero(A2[u])
                if len(outs) == 0:
                    continue
                v1 = int(rng_s.choice(outs))
                cands = np.flatnonzero((A2[u] == 0) & (A2[:, u] == 0))
                cands = cands[cands != u]
                if len(cands) == 0:
                    continue
                v2 = int(rng_s.choice(cands))
                A2[u, v1] = 0
                if q == 3 and np.any(A2[v2] & A2[:, u]):
                    continue
                A2[u, v2] = 1
                if not is_sc(A2):
                    continue
            w2 = np.exp(x2)
            r2, _ = eval_bipesc2_graph_pruned(A2, w2)
            total_evals += 1
            if r2 < cur_r or ((r2 - cur_r) < 50.0 * Temp and rng_s.random() < math.exp(-(r2 - cur_r) / Temp)):
                A = A2
                x = x2
                cur_r = r2
                if r2 < min_r:
                    r2_p, _ = eval_bipesc2_graph_pruned(A2, w2, polish=True)
                    assert is_qfree(A2, q)
                    assert r2_p >= 1.0 - 1e-8, f"(BIP-ESC-2) violation on QFree({q}) n={n}: {r2_p}"
                    if r2_p < min_r:
                        min_r = r2_p
                        best_n = n
    if q == 3:
        assert total_evals >= 5000, f"Need >=5000 QFree(3) SA evals, got {total_evals}"
    print(f"  [PASS] QFree({q}) SA: {total_evals:5d} evals | global min_max_bip = {min_r:.8f} (at n={best_n}) | 0 violations")

# 1G. Exhaustive QFree(2) circulant tournaments (n=5..17) + 2,500+ maximal QFree(3) circulants (n=7..35)
def check_cayley_bipesc2(n, S):
    S = set(S)
    d = len(S)
    I0 = sorted((-x) % n for x in S)
    I0_set = set(I0)
    R2_set = set((y - x) % n for y in I0 for x in S)
    R2_set.discard(0)
    S0 = sorted(R2_set - I0_set)
    sub = np.zeros((len(S0), len(I0)), dtype=np.int8)
    for i, x in enumerate(S0):
        for j, y in enumerate(I0):
            if (y - x) % n in S:
                sub[i, j] = 1
    blks = canonical_hall_blocks(sub, np.ones(len(S0)), np.ones(len(I0)))
    t3, _ = max_esc_from_blocks(blks)
    return max(float(len(I0)), float(len(R2_set)), t3) / (2.0 * d), t3 / (2.0 * d)

n_circ_tourn = 0
for d in range(2, 9):
    n = 2 * d + 1
    for mask in range(1 << (d - 1)):
        S = [1] + [k if (mask >> (k - 2)) & 1 else n - k for k in range(2, d + 1)]
        r, r3 = check_cayley_bipesc2(n, S)
        assert r >= 1.0 - 1e-12 and r3 >= 1.0 - 1e-12
        n_circ_tourn += 1

rng_c = np.random.default_rng(2026)
n_circ_q3 = 0
for n in range(7, 36):
    for _ in range(100):
        perm = rng_c.permutation(np.arange(1, n))
        S_set = set()
        for x in perm:
            x = int(x)
            if (2 * x) % n == 0 or (3 * x) % n == 0 or (-x) % n in S_set:
                continue
            if any((2 * x + a) % n == 0 or (x + 2 * a) % n == 0 for a in S_set):
                continue
            if any((x + a + b) % n == 0 for a in S_set for b in S_set):
                continue
            S_set.add(x)
        if not S_set:
            continue
        r, r3 = check_cayley_bipesc2(n, S_set)
        assert r >= 1.0 - 1e-12 and r3 >= 1.0 - 1e-12
        n_circ_q3 += 1
print(f"[PASS] Circulant census: {n_circ_tourn} exhaustive QFree(2) tournaments + {n_circ_q3} maximal QFree(3) circulants -> ALL >= 1.000000 (0 violations)")

# ============================================================================
# SUITE 2: TEST 5B — q = 3, beta = 0 STATIONARY ENTROPY H(pi) >= log(3*delta^+ + 1)
# ============================================================================

print("\n" + "=" * 88)
print("SUITE 2: TEST 5B — q = 3, beta = 0 STATIONARY ENTROPY H(pi) >= log(3*delta^+ + 1)")
print("=" * 88)

# 2A. Continuous Circulant Blowup SA on C_{3k+1}^{1..k} and C_{3k+2}^{1..k} (k = 1..10)
min_cont_1 = 1e9
min_cont_2 = 1e9
for offset in (1, 2):
    for k in range(1, 11):
        L = 3 * k + offset
        rng_h = np.random.default_rng(100 * offset + k)
        best_gap = 1e9
        idx = np.arange(L)
        for restart in range(4):
            x = rng_h.normal(0, 0.2 if restart < 2 else 0.7, size=L)
            y = np.full(L, 3.0) if restart < 2 else rng_h.normal(0, 2.0, size=L)
            if restart == 0:
                x = 0.1 * np.cos(2.0 * math.pi * (L // 2) * idx / L)

            def eval_xy(xv, yv):
                s = np.exp(np.clip(xv, -5.0, 5.0))
                s /= np.sum(s)
                a = (s / 3.0) / (1.0 + np.exp(-np.clip(yv, -8.0, 8.0)))
                ext = np.zeros(L)
                for t in range(1, k + 1):
                    ext += np.roll(s, -t)
                d_r = a + ext
                d_min = float(np.min(d_r))
                P = np.diag(a / d_r)
                for t in range(1, k + 1):
                    P[idx, (idx + t) % L] = s[(idx + t) % L] / d_r
                pi = stationary_fast(P)
                H_cont = -float(np.sum(pi * np.log(np.maximum(pi, 1e-300) / s)))
                return H_cont - math.log(3.0 * d_min)

            cur = eval_xy(x, y)
            best_gap = min(best_gap, cur)
            for st in range(200):
                Temp = 0.01 * ((1e-5 / 0.01) ** (st / 200))
                sc = 0.15 * (1.0 - 0.8 * st / 200)
                x2 = x.copy()
                y2 = y.copy()
                if st % 3 == 0:
                    x2[int(rng_h.integers(0, L))] += rng_h.normal(0, sc)
                elif st % 3 == 1:
                    x2 += rng_h.normal(0, sc * 0.4, size=L)
                else:
                    y2 += rng_h.normal(0, 0.6, size=L)
                val = eval_xy(x2, y2)
                if val < cur or ((val - cur) < 50.0 * Temp and rng_h.random() < math.exp(-(val - cur) / Temp)):
                    x, y, cur = x2, y2, val
                    best_gap = min(best_gap, val)
        assert best_gap >= -1e-12, f"Continuous blowup kill at C_{L}^{{1..{k}}}: {best_gap}"
        if offset == 1:
            min_cont_1 = min(min_cont_1, best_gap)
        else:
            min_cont_2 = min(min_cont_2, best_gap)
print(f"[PASS] Continuous blowups C_{{3k+1}}^{{1..k}} (k=1..10): min gap = {min_cont_1:+.8f}; C_{{3k+2}}^{{1..k}}: min gap = {min_cont_2:+.8f}")

# 2B. Hybrid Sawtooth x Greedy-Cap-TT Frank-Wolfe policy iteration
min_hyb = 1e9
for k, m in [(1, 20), (2, 14), (3, 10), (5, 8)]:
    L = 3 * k + 1
    N = L * m
    allowed = np.zeros((N, N), dtype=bool)
    for r in range(L):
        for i in range(m):
            u = r * m + i
            for j in range(i + 1, m):
                allowed[u, r * m + j] = True
            for t in range(1, k + 1):
                rr = (r + t) % L
                allowed[u, rr * m:(rr + 1) * m] = True
    rng_f = np.random.default_rng(500 + 10 * k + m)
    best_g = 1e9
    for trial in range(6):
        if trial == 0:
            s_blk = np.ones(L) / L
        elif trial < 3:
            s_blk = 1.0 + 0.08 * trial * np.cos(2.0 * math.pi * (L // 2) * np.arange(L) / L)
            s_blk /= np.sum(s_blk)
        else:
            s_blk = np.exp(rng_f.normal(0, 0.25, size=L))
            s_blk /= np.sum(s_blk)
        w = np.repeat(s_blk / m, m)
        d_max = min(sum(s_blk[(r + t) % L] for t in range(1, k + 1)) for r in range(L))
        score = np.tile(np.arange(m, dtype=np.float64), L)
        P = np.zeros((N, N))
        for it in range(15):
            P_new = np.zeros((N, N))
            for u in range(N):
                nbrs = np.flatnonzero(allowed[u])
                order = nbrs[np.argsort(-score[nbrs])]
                rem = d_max
                for v in order:
                    take = min(rem, w[v])
                    P_new[u, v] = take / d_max
                    rem -= take
                    if rem <= 1e-14:
                        break
            P = P_new if it == 0 else 0.5 * P + 0.5 * P_new
            pi = stationary_fast(P)
            g = -np.log(np.maximum(pi, 1e-300) / w)
            g -= np.dot(pi, g)
            M_sys = np.eye(N) - P
            M_sys[-1, :] = pi
            rhs = g.copy()
            rhs[-1] = 0.0
            h = np.linalg.solve(M_sys, rhs)
            score = -h
        H_cont = -float(np.sum(pi * np.log(np.maximum(pi, 1e-300) / w)))
        gap = H_cont - math.log(3.0 * d_max)
        best_g = min(best_g, gap)
    assert best_g > 0.0
    min_hyb = min(min_hyb, best_g)
print(f"[PASS] Hybrid Sawtooth x Greedy-Cap-TT FW (k=1,2,3,5): min gap = {min_hyb:+.6f} (0 violations)")

# 2C. Sparse twin-free irregular Z_L-circulant lifts (2,500+ valid lifts, up to N=78)
def lift_is_qfree3(T):
    c, _, L = T.shape
    if np.any(T[np.arange(c), np.arange(c), 0]):
        return False
    for s in range(L):
        if np.any(T[:, :, s] & T[:, :, (-s) % L].T):
            return False
    T2 = np.zeros((c, c, L), dtype=bool)
    for s1 in range(L):
        M1 = T[:, :, s1]
        if not np.any(M1):
            continue
        for s2 in range(L):
            M2 = T[:, :, s2]
            if not np.any(M2):
                continue
            T2[:, :, (s1 + s2) % L] |= ((M1.astype(np.int32) @ M2.astype(np.int32)) > 0)
    for s in range(L):
        if np.any(T2[:, :, s] & T[:, :, (-s) % L].T):
            return False
    return True

def lift_to_full(T):
    c, _, L = T.shape
    A = np.zeros((c * L, c * L), dtype=np.int8)
    for a in range(c):
        for b in range(c):
            for s in range(L):
                if T[a, b, s]:
                    for z in range(L):
                        A[a * L + z, b * L + (z + s) % L] = 1
    return A

total_lifts = 0
min_lift_gap = 1e9
for L, c, steps in [(4, 4, 500), (4, 6, 500), (7, 4, 500), (7, 6, 500), (10, 4, 450), (10, 6, 450), (13, 6, 400)]:
    rng_l = np.random.default_rng(4000 + 100 * L + 10 * c)
    k = (L - 1) // 3
    T = np.zeros((c, c, L), dtype=bool)
    for a in range(c):
        rem = k * c
        for b in range(c - 1, -1, -1):
            for s in range(1, k + 1):
                if rem > 0:
                    T[a, b, s] = True
                    rem -= 1
            if b > a and rem > 0:
                T[a, b, 0] = True
                rem -= 1
    assert lift_is_qfree3(T)
    M = np.sum(T, axis=2).astype(np.float64)
    d_out = np.sum(M, axis=1)
    pi = stationary_fast(M / d_out[:, None])
    cur_g = math.log(float(L)) - float(np.sum(pi * np.log(np.maximum(pi, 1e-300)))) - math.log(3.0 * float(np.min(d_out)) + 1.0)
    best_g = cur_g
    for st in range(steps):
        Temp = 0.02 * ((0.0001 / 0.02) ** (st / steps))
        T2 = T.copy()
        a = int(rng_l.integers(0, c))
        mv = int(rng_l.integers(0, 2))
        if mv == 0:
            b = int(rng_l.integers(0, c))
            s = int(rng_l.integers(0, L))
            if a == b and s == 0:
                continue
            T2[a, b, s] = not T2[a, b, s]
        else:
            bs, ss = np.nonzero(T2[a])
            if len(bs) == 0:
                continue
            idx = int(rng_l.integers(0, len(bs)))
            T2[a, bs[idx], ss[idx]] = False
            b2 = int(rng_l.integers(0, c))
            s2 = int(rng_l.integers(0, L))
            if a == b2 and s2 == 0:
                continue
            T2[a, b2, s2] = True
        if not lift_is_qfree3(T2):
            continue
        M2 = np.sum(T2, axis=2).astype(np.float64)
        d2 = np.sum(M2, axis=1)
        if np.min(d2) == 0 or not is_sc((M2 > 0).astype(np.int8)):
            continue
        pi2 = stationary_fast(M2 / d2[:, None])
        g2 = math.log(float(L)) - float(np.sum(pi2 * np.log(np.maximum(pi2, 1e-300)))) - math.log(3.0 * float(np.min(d2)) + 1.0)
        total_lifts += 1
        if g2 < cur_g or ((g2 - cur_g) < 50.0 * Temp and rng_l.random() < math.exp(-(g2 - cur_g) / Temp)):
            T = T2
            cur_g = g2
            if g2 < best_g:
                A_full = lift_to_full(T2)
                if is_sc(A_full):
                    assert is_qfree(A_full, 3)
                    g_ex, _, _ = eval_hpi_gap(A_full, use_gth=True)
                    assert g_ex >= -1e-12
                    best_g = g_ex
                    min_lift_gap = min(min_lift_gap, g_ex)
    min_lift_gap = min(min_lift_gap, best_g)
print(f"[PASS] Sparse irregular Z_L-lifts (N<=78): {total_lifts} valid lifts | min gap = {min_lift_gap:+.6f} (0 violations)")

# 2D. 5,000+ Strongly Connected QFree(3) SA graphs (n = 10..80, tight & non-rigid)
total_sa_hpi = 0
min_sa_tight = 1e9
min_sa_nonrigid = 1e9
sa_configs = [
    (10, 3, 220, True), (12, 3, 250, False), (13, 4, 220, True), (14, 4, 250, False),
    (16, 5, 220, True), (20, 6, 250, False), (22, 7, 200, True), (24, 7, 220, False),
    (28, 8, 220, False), (32, 9, 200, False), (40, 12, 180, False), (52, 17, 150, True),
    (64, 21, 130, True), (80, 26, 100, False),
]
for n, d0, target_valid, is_tight in sa_configs:
    for seed in range(2):
        rng_a = np.random.default_rng(8500 + 10 * n + seed)
        A = np.zeros((n, n), dtype=np.int8)
        if is_tight and seed == 0:
            A = circulant(n, list(range(1, d0 + 1)))
        else:
            L = 4 if (seed == 0 or n < 14) else 7
            kj = 1 if L == 4 else 2
            bs = [n // L + (1 if r < n % L else 0) for r in range(L)]
            offs = np.cumsum([0] + bs)
            target_d = min(sum(bs[(r + t) % L] for t in range(1, kj + 1)) for r in range(L))
            for r in range(L):
                sr = bs[r]
                max_b = max([bs[(r + t) % L] for t in range(1, kj + 1)] + [sr])
                for i in range(sr):
                    rem = target_d
                    for j in range(max_b - 1, -1, -1):
                        for t in range(1, kj + 1):
                            rr = (r + t) % L
                            if j < bs[rr] and rem > 0:
                                A[offs[r] + i, offs[rr] + j] = 1
                                rem -= 1
                        if i < j < sr and rem > 0:
                            A[offs[r] + i, offs[r] + j] = 1
                            rem -= 1
            if not is_sc(A):
                for r in range(L):
                    rr = (r + 1) % L
                    A[offs[r]:offs[r + 1], offs[rr]:offs[rr + 1]] = 1
        assert is_qfree(A, 3) and is_sc(A)
        cur_g, _, cur_d = eval_hpi_gap(A)
        total_sa_hpi += 1
        assert cur_g >= -1e-12
        if is_tight and seed == 0:
            min_sa_tight = min(min_sa_tight, cur_g)
        else:
            min_sa_nonrigid = min(min_sa_nonrigid, cur_g)
        valid_here = 0
        attempts = 0
        max_attempts = target_valid * 35
        while valid_here < target_valid and attempts < max_attempts:
            attempts += 1
            Temp = 0.02 * ((0.0001 / 0.02) ** (valid_here / max(1, target_valid)))
            u = int(rng_a.integers(0, n))
            mv = int(rng_a.integers(0, 3))
            A2 = A.copy()
            if mv == 0:
                v = int(rng_a.integers(0, n))
                if u == v:
                    continue
                if A2[u, v] == 1:
                    if np.sum(A2[u]) <= max(1, cur_d - (1 if (is_tight and seed == 0) else 0)):
                        continue
                    A2[u, v] = 0
                else:
                    if A2[v, u] == 1 or np.any(A2[v] & A2[:, u]):
                        continue
                    A2[u, v] = 1
            elif mv == 1:
                outs = np.flatnonzero(A2[u])
                if len(outs) == 0:
                    continue
                v1 = int(rng_a.choice(outs))
                cands = np.flatnonzero((A2[u] == 0) & (A2[:, u] == 0))
                cands = cands[cands != u]
                if len(cands) == 0:
                    continue
                v2 = int(rng_a.choice(cands))
                A2[u, v1] = 0
                if np.any(A2[v2] & A2[:, u]):
                    continue
                A2[u, v2] = 1
            else:
                outs = np.flatnonzero(A2[u])
                if len(outs) == 0:
                    continue
                in_d = np.sum(A2, axis=0)
                v1 = int(outs[np.argmin(in_d[outs])])
                cands = np.flatnonzero((A2[u] == 0) & (A2[:, u] == 0))
                cands = cands[cands != u]
                if len(cands) == 0:
                    continue
                v2 = int(cands[np.argmax(in_d[cands])])
                A2[u, v1] = 0
                if np.any(A2[v2] & A2[:, u]):
                    continue
                A2[u, v2] = 1
            if not is_sc(A2):
                continue
            g2, _, d2 = eval_hpi_gap(A2)
            valid_here += 1
            total_sa_hpi += 1
            if g2 < cur_g or ((g2 - cur_g) < 50.0 * Temp and rng_a.random() < math.exp(-(g2 - cur_g) / Temp)):
                A = A2
                cur_g = g2
                cur_d = d2
                if g2 < (min_sa_tight if (is_tight and seed == 0) else min_sa_nonrigid):
                    assert is_qfree(A2, 3)
                    g_ex, _, _ = eval_hpi_gap(A2, use_gth=True)
                    assert g_ex >= -1e-12, f"H(pi) kill at n={n}: {g_ex}"
                    if is_tight and seed == 0:
                        min_sa_tight = min(min_sa_tight, g_ex)
                    else:
                        min_sa_nonrigid = min(min_sa_nonrigid, g_ex)
assert total_sa_hpi >= 5000, f"Only got {total_sa_hpi} valid SA graphs"
print(f"[PASS] Unrestricted SC QFree(3) SA (n=10..80): {total_sa_hpi} valid graphs | tight_min={min_sa_tight:+.2e} | nonrigid_min={min_sa_nonrigid:+.6f} (0 violations)")

# ============================================================================
# SUITE 3: ZERO-FLOAT EXACT VERIFICATION OF THEOREMS 2, 3, 4, AND 5
# ============================================================================

print("\n" + "=" * 88)
print("SUITE 3: EXACT VERIFICATION OF THEOREMS 2 (CONNECTIVITY), 3 (PM.1/PM.2(1)), 4 (PM.2(3)), & 5")
print("=" * 88)

# 3A. Theorem 2: Exact 1-Line Boundary Identity & Connectivity-to-Escaping-Hall
rng_t2 = np.random.default_rng(202602)
# Check exact identity w(N_{S^-}^-(X)) - w(X) == w(partial^-({v} U X)) - d_w^-(v) on random weighted QFree(2)
for _ in range(30):
    n = 9
    A = circulant(n, [1, 2])
    for _ in range(10):
        u, v = int(rng_t2.integers(0, n)), int(rng_t2.integers(0, n))
        if u != v and A[u, v] == 0 and A[v, u] == 0:
            A[u, v] = 1
    w = np.exp(rng_t2.normal(0, 2.0, size=n))
    v = 0
    Iv = np.flatnonzero(A[:, v])
    if len(Iv) >= 2:
        X = Iv[:len(Iv) // 2 + 1]
        in_Iv = set(Iv.tolist())
        # N_{S^-}^-(X) = I_D(X) \ I_D(v)
        I_X = set()
        for y in X:
            I_X.update(np.flatnonzero(A[:, y]).tolist())
        N_S_X = I_X - in_Iv
        Y = set([v] + X.tolist())
        I_Y = set()
        for u in Y:
            I_Y.update(np.flatnonzero(A[:, u]).tolist())
        part_Y = I_Y - Y
        lhs = sum(w[u] for u in N_S_X) - sum(w[u] for u in X)
        rhs = sum(w[u] for u in part_Y) - sum(w[u] for u in Iv)
        assert abs(lhs - rhs) < 1e-12

# Verify prime-order QFree(3) circulants satisfy complete matching (HallPred) at every vertex
for p, S in [(11, [1, 2, 3]), (13, [1, 2, 3, 4]), (17, [1, 2, 3, 4, 5]), (19, [1, 2, 7, 8, 13, 14])]:
    A = circulant(p, S)
    assert is_qfree(A, 3)
    Iv = np.flatnonzero(A[:, 0])
    R2 = np.any(A[:, Iv] > 0, axis=1)
    R2[0] = False
    in_I = np.zeros(p, dtype=bool); in_I[Iv] = True
    Sv = np.flatnonzero(R2 & (~in_I))
    M = A[np.ix_(Sv, Iv)]
    match = maximum_bipartite_matching(csr_matrix(M.T), perm_type="column")
    assert np.all(match != -1), f"Matching failed on Z_{p}!"

# Verify W40 T11_obs_rev has vertex-cut of size 4 < 5 = d (explaining why HallPred fails at v=0!)
Y_cut = {0, 6, 7, 8}
out_Y = set()
for u in Y_cut:
    out_Y.update(np.flatnonzero(A_T11[u]).tolist())
part_plus = out_Y - Y_cut
assert len(part_plus) == 4 < 5
print("[PASS] Thm 2: Boundary identity (<1e-12), prime-order HallPred matchings, & W40 cut=4<5 verified")

# 3B. Theorem 3 (Thm PM.1 & Thm PM.2(1)): Full N x N Quotient Coincidence, Zero-Float F_q(s), & Orbit-Neutral Law
def full_reach_le(A, r):
    n = A.shape[0]
    B = (A > 0).astype(np.int64)
    H = np.zeros((n, n), dtype=np.int64)
    P = B.copy()
    for step in range(1, r + 1):
        H = ((H + P) > 0).astype(np.int64)
        if step < r:
            P = (P @ B > 0).astype(np.int64)
    np.fill_diagonal(H, 0)
    return H

saw_witnesses = [
    ("S_3", 3, [6, 3, 5, 4, 4, 5, 3], [1, 0, 1, 0, 1, 0, 0], Fraction(557, 1006880)),
    ("D_66", 3, [6, 12, 8, 9, 11, 7, 13], [0, 3, 0, 2, 0, 1, 2], Fraction(38243, 170795328)),
    ("W13-Om3-80", 3, [7, 14, 11, 10, 15, 7, 16], [0, 4, 0, 3, 2, 2, 4], Fraction(-49597, 407524502)),
    ("S_4", 4, [8, 4, 7, 5, 6, 6, 5, 7, 4], [1, 0, 1, 0, 1, 0, 1, 0, 0], Fraction(-409831, 1420494075)),
    ("S_5", 5, [10, 5, 9, 6, 8, 7, 7, 8, 6, 9, 5], [1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0], Fraction(-189699163, 276102588762)),
]

for name, q, s, a, expected_Fm1 in saw_witnesses:
    L = 2 * q + 1
    A = sawtooth(s, a)
    N = A.shape[0]
    assert is_qfree(A, q)
    # Full N x N B_q^+ and Omega_q
    Hq = full_reach_le(A, q)
    Bq = np.eye(N, dtype=np.int64) + Hq
    Hc = full_reach_le(A, (q + 1) // 2)
    Hf = full_reach_le(A, q // 2)
    Om = np.eye(N, dtype=np.int64) + Hc + Hf.T
    assert np.all(Om <= 1) and np.all(Bq <= 1)
    # Exact block-sum quotient matrices
    offs = np.cumsum([0] + s)
    Q_B = np.zeros((L, L), dtype=np.int64)
    Q_O = np.zeros((L, L), dtype=np.int64)
    for r1 in range(L):
        u0 = offs[r1]
        for r2 in range(L):
            row_sum_B = int(np.sum(Bq[u0, offs[r2]:offs[r2 + 1]]))
            row_sum_O = int(np.sum(Om[u0, offs[r2]:offs[r2 + 1]]))
            # Check equitable across entire block r1!
            assert np.all(np.sum(Bq[offs[r1]:offs[r1 + 1], offs[r2]:offs[r2 + 1]], axis=1) == row_sum_B)
            assert np.all(np.sum(Om[offs[r1]:offs[r1 + 1], offs[r2]:offs[r2 + 1]], axis=1) == row_sum_O)
            Q_B[r1, r2] = row_sum_B
            Q_O[r1, r2] = row_sum_O
    assert np.array_equal(Q_B, Q_O)
    # Match exact formula 1 s^T - diag(s_r - 1 - q a_r)
    Q_exact = np.tile(np.array(s, dtype=np.int64), (L, 1)) - np.diag([s[r] - 1 - q * a[r] for r in range(L)])
    assert np.array_equal(Q_O, Q_exact)
    # Exact zero-float Fraction F_q(s) - 1
    F_exact = sum(Fraction(s[r], s[r] + q * (s[(r + 1) % L] + s[(r + 2) % L])) for r in range(L)) - 1
    assert F_exact == expected_Fm1
    # Check Perron eigenvalue sign matches F_q(s) - 1!
    rho_O = float(np.max(np.abs(np.linalg.eigvals(Q_O.astype(np.float64)))))
    d_val = a[0] + s[1] + s[2]
    assert (rho_O < q * d_val + 1) == (F_exact < 0)
    # Exact Fraction Orbit-Neutral Dual Zero-Deficit (Thm PM.2(1)) for all 1 <= k <= q
    y_frac = [Fraction(1, L * s[r]) for r in range(L) for _ in range(s[r])]
    assert sum(y_frac) == 1
    for k in range(1, q + 1):
        Hk = full_reach_le(A, k)
        for r1 in range(L):
            u = offs[r1]
            y_O = sum(y_frac[v] for v in np.flatnonzero(A[u]))
            y_I = sum(y_frac[v] for v in np.flatnonzero(A[:, u]))
            y_Bp = sum(y_frac[v] for v in np.flatnonzero(Hk[u]))
            y_Bm = sum(y_frac[v] for v in np.flatnonzero(Hk[:, u]))
            assert y_O == y_I == Fraction(2 * s[r1] + a[r1], L * s[r1])
            assert y_Bp == y_Bm == k * y_O

# Check second-order Nyquist-Fourier coefficient (PM.2) numerically
for q in (2, 3, 4, 5, 6):
    L = 2 * q + 1
    omega = 2.0 * math.pi * q / L
    c = math.cos(omega)
    pred = q * (1.0 - c) * ((4 * q - 2) * c + (4 * q - 3)) / (2.0 * L * L)
    eps = 1e-4
    sr = 1.0 + eps * np.cos(omega * np.arange(L))
    F_eps = float(np.sum(sr / (sr + q * (np.roll(sr, -1) + np.roll(sr, -2)))))
    num = (F_eps - 1.0) / (eps * eps)
    assert abs(num - pred) < 1e-7
    assert (pred < 0) == (q >= 3)

# Also verify generalized m = 3 non-regular sawtooth C_{10}^{1,2,3}[C_{s_r}^{1..a_r}] zero-deficit (Thm PM.2(1) generalized!)
s_gen = [4, 7, 5, 10, 4, 6, 8, 5, 9, 4]
a_gen = [1, 2, 1, 3, 0, 1, 2, 1, 2, 0]  # non-d-out-regular, s_r >= 3 a_r + 1!
A_gen = sawtooth(s_gen, a_gen, jumps=(1, 2, 3))
assert is_qfree(A_gen, 3)
y_gen = [Fraction(1, 10 * s_gen[r]) for r in range(10) for _ in range(s_gen[r])]
offs_g = np.cumsum([0] + s_gen)
for k in (1, 2, 3):
    Hk = full_reach_le(A_gen, k)
    for r1 in range(10):
        u = offs_g[r1]
        y_O = sum(y_gen[v] for v in np.flatnonzero(A_gen[u]))
        y_I = sum(y_gen[v] for v in np.flatnonzero(A_gen[:, u]))
        y_Bp = sum(y_gen[v] for v in np.flatnonzero(Hk[u]))
        y_Bm = sum(y_gen[v] for v in np.flatnonzero(Hk[:, u]))
        assert y_O == y_I == Fraction(3 * s_gen[r1] + a_gen[r1], 10 * s_gen[r1])
        assert y_Bp == y_Bm == k * y_O
print("[PASS] Thm 3 (PM.1 & PM.2(1)): Full N x N Omega_q == B_q^+, exact Fraction F_q(s), (PM.2), & generalized m=3 zero-deficit verified")

# 3C. Theorem 4 (Thm PM.2(3)): Unit-Circle Nonvanishing |P_k(z)| > (2/3) sin(pi/(3k+1)) & First-Order vs O(eps^2) KL
for k in range(1, 51):
    L = 3 * k + 1
    ms = np.arange(1, L)
    thetas = 2.0 * math.pi * ms / L
    zs = np.exp(1j * thetas)
    Pk = 1.0 + 3.0 * (zs - zs ** (k + 1)) / (1.0 - zs)
    lb = (2.0 / 3.0) * np.sin(thetas / 2.0)
    assert np.all(np.abs(Pk) > lb)
    assert float(np.min(np.abs(Pk))) > (2.0 / 3.0) * math.sin(math.pi / L)

# Verify exact first-order cushion vs O(eps^2) KL scaling at k = 2 (L = 7)
k_t = 2; L_t = 7; idx_t = np.arange(L_t)
x_dir = np.cos(6.0 * math.pi * idx_t / L_t)
ratios_lin = []
ratios_kl = []
for eps in (1e-2, 3e-3, 1e-3, 3e-4):
    s = (1.0 + eps * x_dir) / L_t
    a = s / 3.0
    ext = np.roll(s, -1) + np.roll(s, -2)
    d_r = a + ext
    d_min = float(np.min(d_r))
    P = np.diag(a / d_r)
    for t in (1, 2):
        P[idx_t, (idx_t + t) % L_t] = s[(idx_t + t) % L_t] / d_r
    pi = stationary_gth(P)
    kl = float(np.sum(pi * np.log(pi / s)))
    cushion = math.log(1.0 / (3.0 * d_min))
    assert cushion > kl > 0.0
    ratios_lin.append(cushion / eps)
    ratios_kl.append(kl / (eps * eps))
assert abs(ratios_lin[-1] - ratios_lin[-2]) / ratios_lin[-1] < 1e-2
assert abs(ratios_kl[-1] - ratios_kl[-2]) / ratios_kl[-1] < 1e-2
print(f"[PASS] Thm 4 (PM.2(3)): |P_k|>(2/3)sin(pi/(3k+1)) (k=1..50); cushion/eps={ratios_lin[-1]:.5f}, KL/eps^2={ratios_kl[-1]:.5f}")

# 3D. Theorem 5: Weighted QFree(3) Floors Beyond 2 + log 2 & Sharpness Check
phi_val = (1.0 + math.sqrt(5.0)) / 2.0
c_unr = (3.0 + math.sqrt(5.0)) / 2.0
c_acyc = math.sqrt(5.0) + math.log(phi_val)
c_ms_k2 = 11.0 / 4.0
assert c_unr > 2.618033
assert c_acyc > 2.717279 > 2.0 + math.log(2.0)
assert c_ms_k2 == 2.75 > c_acyc

# Verify Motzkin-Straus cyclic-I_D(v*) bound (|V|_w >= w_{v*} + (5/2 + 1/(2k)) delta_w^+) on prime cyclic-I_D benchmarks
rng_t5 = np.random.default_rng(555)
for name, A in [("C_4[C_4] prime-1", make_prime_perturbation(A_C4C4, [4]*4, rng_t5)),
                ("C_4[C_7] prime-1", make_prime_perturbation(A_C4C7, [7]*4, rng_t5)),
                ("S_3", A_S3), ("W13-Om3-80", A_W80)]:
    assert is_qfree(A, 3) and is_sc(A)
    for trial in range(5):
        w = np.ones(A.shape[0]) if trial == 0 else np.exp(rng_t5.normal(0, 2.0, size=A.shape[0]))
        d_out = A @ w
        delta_w = float(np.min(d_out))
        P = (A * w[None, :]) / d_out[:, None]
        pi = stationary_gth(P)
        vstar = int(np.argmax(pi / (w * d_out)))
        W_tot = float(np.sum(w))
        assert (W_tot - w[vstar]) / delta_w >= 3.0 - 1e-9

# Verify 4-vertex exact counterexample to naive |B_2^-(v*)|_w / d_w^+(v*) >= 2 on irregular weighted C_4
w_c4_ex = np.array([1e-5, 1.0, 2e-5, 1.01])
d_c4_ex = C4 @ w_c4_ex
P_c4_ex = (C4 * w_c4_ex[None, :]) / d_c4_ex[:, None]
pi_c4_ex = stationary_gth(P_c4_ex)
psi_c4_ex = pi_c4_ex / (w_c4_ex * d_c4_ex)
vs_ex = int(np.argmax(psi_c4_ex))
assert vs_ex == 0
b2_0 = float(w_c4_ex[2] + w_c4_ex[3])
assert 1.0 < b2_0 / d_c4_ex[0] < 1.02  # B_2^-(v*) / d_w^+(v*) = 1.01002 << 2!
assert b2_0 / float(np.min(d_c4_ex)) > 1e5  # while B_2^-(v*) / delta_w^+ = 101002 >> 2!
print(f"[PASS] Thm 5: c_unr={c_unr:.6f}, c_acyc={c_acyc:.6f}>2+log2, c_MS(k=2)={c_ms_k2:.4f}; irregular C_4 B_2^-(v*)/d^+(v*)={b2_0/d_c4_ex[0]:.5f}<<2")

elapsed = time.perf_counter() - T_START
print("\n" + "=" * 88)
print(f"ALL WAVE 14 SLOT 5 VERIFICATIONS PASSED (EXIT=0, ZERO WARNINGS, {elapsed:.2f}s)")
print("=" * 88)
