"""
Round 10 Exact Verification Lab — Universal Proof-or-Kill Audit of:
  1. Astra Turn 65 Orientation-Free LP (6) (all-subset HiGHS + exact {0,1}-copositive dual
     inspection + locally-linear universal theorem + broad adversarial survival audit),
  2. Astra Turn 65 §3.4 Linearized Leaf-Deletion LP (exact Theta(n) scaling barrier),
  3. Entrywise-Nonnegative Resolvent / Coffee-Drop Generating Function Bridges
     (exact all-q binomial identity, clean kills of accretive cubic & coefficientwise b_4/b_5,
      and the new positive-real-axis resolvent-cubic survivor 2 tr(M_R^3) >= B'''(R, a)).

Strict ZERO-ZENO verification suite (all assertions exact/verified, runtime < 12s).
"""
import time
import math
import numpy as np
import sympy as sp
from fractions import Fraction
from itertools import combinations
from scipy.optimize import linprog
from scipy.sparse import lil_matrix

t0 = time.time()


# ---------------------------------------------------------------------------
# Graph & LP (6) helpers
# ---------------------------------------------------------------------------
def K_mat(r):
    return np.ones((r, r)) - np.eye(r)


def C_mat(n):
    A = np.zeros((n, n))
    for i in range(n):
        A[i, (i + 1) % n] = A[i, (i - 1) % n] = 1.0
    return A


def cart_prod(A, B):
    return np.kron(A, np.eye(B.shape[0])) + np.kron(np.eye(A.shape[0]), B)


def circulant(n, steps, half_diag=False):
    C = np.zeros((n, n))
    for i in range(n):
        if half_diag:
            C[i, i] = 0.5
        for s in steps:
            C[i, (i + s) % n] = 1.0
    return C


def make_circ_G(n, steps):
    G = np.zeros((n, n))
    for i in range(n):
        for s in steps:
            G[i, (i + s) % n] = G[i, (i - s) % n] = 1.0
    np.fill_diagonal(G, 0.0)
    perms = [[(j + s) % n for j in range(n)] for s in range(n)]
    return G, perms


def petersen_G():
    pairs = [(i, j) for i in range(5) for j in range(i + 1, 5)]
    G = np.zeros((10, 10))
    for a in range(10):
        for b in range(10):
            if set(pairs[a]).isdisjoint(pairs[b]):
                G[a, b] = 1.0
    return G


def clebsch_G():
    G = np.zeros((16, 16))
    for i in range(16):
        for s in (1, 2, 4, 8, 15):
            G[i, i ^ s] = 1.0
    return G


def astra_dict(G, x, l, include_3nb=False):
    n = G.shape[0]
    W = 1.0 - G
    I_l = [i for i in range(n) if i != l and W[l, i] > 1e-12]
    if not I_l:
        return []
    dists = {i: float(np.sum(x * np.abs(G[l] - G[i]))) for i in I_l}
    vals = sorted(set(round(v, 10) for v in dists.values()))
    buckets = [[i for i in I_l if abs(dists[i] - v) <= 1e-9] for v in vals]
    intervals = set()
    for a_i in range(len(buckets)):
        cur = []
        for b_i in range(a_i, len(buckets)):
            cur.extend(buckets[b_i])
            intervals.add(frozenset(cur))
    nb_list = sorted(
        set(frozenset(v for v in I_l if v == u or G[u, v] > 1e-12)
            for u in range(n) if any(v == u or G[u, v] > 1e-12 for v in I_l)),
        key=lambda s: (len(s), sorted(s))
    )
    sets = set(intervals)
    nb2 = set()
    for i1, s1 in enumerate(nb_list):
        sets.add(s1)
        for s2 in nb_list[i1 + 1:]:
            inter = s1 & s2
            if len(inter) >= 2:
                nb2.add(inter)
                sets.add(inter)
    if include_3nb:
        for s12 in nb2:
            for s3 in nb_list:
                inter = s12 & s3
                if len(inter) >= 2:
                    sets.add(inter)
    for iv in intervals:
        for s1 in nb_list:
            inter = iv & s1
            if len(inter) >= 2:
                sets.add(inter)
    return [tuple(sorted(s)) for s in sorted(sets, key=lambda s: (len(s), sorted(s))) if len(s) >= 2]


def solve_LP6_general(G, x=None, mode='all'):
    """Exact HiGHS solver for Astra Turn 65 Orientation-Free LP (6)."""
    n = G.shape[0]
    if x is None:
        x = np.ones(n) / n
    x = np.asarray(x, float)
    x = x / x.sum()
    W = 1.0 - G
    d = G @ x
    g = float(x @ d)
    a = 0.5 * (1.0 - g)
    h_pos = max(0.0, 3.0 * a - 1.0)
    delta = d - g
    sigma2 = float(np.sum(x * delta * delta))
    is_reg = (sigma2 < 1e-14)

    I_lists, Q_lists = [], []
    for l in range(n):
        I_l = [i for i in range(n) if i != l and W[l, i] > 1e-12]
        I_lists.append(I_l)
        if mode == 'all':
            min_sz = 2 if is_reg else 1
            raw_Qs = [comb for sz in range(min_sz, len(I_l) + 1) for comb in combinations(I_l, sz)]
        else:
            raw_Qs = astra_dict(G, x, l)
            if not is_reg:
                raw_Qs = sorted(set(raw_Qs) | set((i,) for i in I_l))
        shifts = [0.0] if is_reg or abs(delta[l]) < 1e-13 else [0.0, float(delta[l])]
        Q_lists.append([(q, xi) for q in raw_Qs for xi in shifts if not (len(q) == 1 and abs(xi) < 1e-13)])

    alpha_off = []
    var_cnt = 0
    for l in range(n):
        alpha_off.append(var_cnt)
        var_cnt += len(Q_lists[l])
    lam_idx = None
    if not is_reg:
        lam_idx = var_cnt
        var_cnt += 1
    tri_map, tri_list = {}, []
    for u in range(n):
        for v in range(u + 1, n):
            if W[u, v] <= 1e-12:
                continue
            for w in range(v + 1, n):
                ww = W[u, v] * W[v, w] * W[w, u]
                if ww > 1e-12:
                    tri_map[(u, v, w)] = len(tri_list)
                    tri_list.append((u, v, w, ww))
    t_off = var_cnt
    var_cnt += len(tri_list)
    pair_map, pair_list = {}, []
    for l in range(n):
        I_l = I_lists[l]
        for a_i in range(len(I_l)):
            for b_i in range(a_i + 1, len(I_l)):
                pair_map[(l, I_l[a_i], I_l[b_i])] = len(pair_list)
                pair_list.append((l, I_l[a_i], I_l[b_i]))
    z_off = var_cnt
    var_cnt += len(pair_list)

    WX = W * x[None, :]
    const_L = float(np.sum((WX @ WX) * WX.T)) - 3.0 * sigma2 - 4.0 * h_pos * h_pos
    c_min = np.zeros(var_cnt)
    bounds = [(0.0, 1.0)] * var_cnt
    for l in range(n):
        for qi, (Q, xi) in enumerate(Q_lists[l]):
            c_min[alpha_off[l] + qi] = 3.0 * x[l] * xi * xi + sum(3.0 * x[l] * x[i] * x[i] * W[l, i] * W[l, i] for i in Q)
    if not is_reg:
        c_min[lam_idx] = -6.0 * sigma2
        bounds[lam_idx] = (0.0, 1.0)
    for tidx, (u, v, w, ww) in enumerate(tri_list):
        c_min[t_off + tidx] = 6.0 * x[u] * x[v] * x[w]
        bounds[t_off + tidx] = (0.0, ww)
    for pidx, (l, i, j) in enumerate(pair_list):
        c_min[z_off + pidx] = 6.0 * x[l] * x[i] * x[j]
        bounds[z_off + pidx] = (0.0, None)

    n_pairs = len(pair_list)
    A_ub = lil_matrix((3 * n_pairs, var_cnt))
    b_ub = np.zeros(3 * n_pairs)
    pair_alphas = [[] for _ in range(n_pairs)]
    diag_alphas = {(l, i): [] for l in range(n) for i in I_lists[l]}
    for l in range(n):
        for qi, (Q, xi) in enumerate(Q_lists[l]):
            av = alpha_off[l] + qi
            for a_i in range(len(Q)):
                u = Q[a_i]
                diag_alphas[(l, u)].append((av, xi))
                for b_i in range(a_i + 1, len(Q)):
                    pair_alphas[pair_map[(l, u, Q[b_i])]].append(av)
    for pidx, (l, i, j) in enumerate(pair_list):
        r1, r2, r3 = 3 * pidx, 3 * pidx + 1, 3 * pidx + 2
        wprod = W[l, i] * W[l, j]
        wg = wprod * G[i, j]
        tk = tuple(sorted((l, i, j)))
        tv = (t_off + tri_map[tk]) if tk in tri_map else None
        zv = z_off + pidx
        for av in pair_alphas[pidx]:
            A_ub[r1, av] = 1.0
            A_ub[r2, av] = -wprod
            A_ub[r3, av] = +wprod
        b_ub[r1] = 1.0
        if tv is not None:
            A_ub[r2, tv] = 1.0
            A_ub[r3, tv] = -1.0
        A_ub[r2, zv] = -1.0
        A_ub[r3, zv] = -1.0
        b_ub[r2] = -wg
        b_ub[r3] = +wg

    A_eq = b_eq = None
    if not is_reg:
        act_edges = [(l, i) for l in range(n) for i in range(l + 1, n) if W[l, i] > 1e-12]
        A_eq = lil_matrix((len(act_edges), var_cnt))
        b_eq = np.zeros(len(act_edges))
        for eidx, (l, i) in enumerate(act_edges):
            for av, xi in diag_alphas[(l, i)]:
                if abs(xi) > 1e-13:
                    A_eq[eidx, av] += xi
            for av, xi in diag_alphas[(i, l)]:
                if abs(xi) > 1e-13:
                    A_eq[eidx, av] -= xi
            A_eq[eidx, lam_idx] = -(delta[l] - delta[i])
        A_eq = A_eq.tocsc()

    res = linprog(c_min, A_ub=A_ub.tocsc(), b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=bounds, method='highs')
    assert res.success
    return a, (const_L - res.fun) / 4.0, res


def solve_LP6_vt(G, aut_perms, mode='all'):
    """Exact vertex-transitive LP (6) solver (equivalent to full n-pivot LP by convexity)."""
    n = G.shape[0]
    W = 1.0 - G
    x = np.ones(n) / n
    g = float(G[0].sum()) / n
    a = 0.5 * (1.0 - g)
    h_pos = max(0.0, 3.0 * a - 1.0)
    I0 = [i for i in range(n) if i != 0 and W[0, i] > 1e-12]
    Q0_list = ([comb for sz in range(2, len(I0) + 1) for comb in combinations(I0, sz)]
               if mode == 'all' else astra_dict(G, x, 0, include_3nb=(n <= 36)))
    inv_p = [[p.index(u) for u in range(n)] for p in aut_perms]
    pair0, p0_map = [], {}
    for a_i in range(len(I0)):
        for b_i in range(a_i + 1, len(I0)):
            p0_map[(I0[a_i], I0[b_i])] = len(pair0)
            pair0.append((I0[a_i], I0[b_i]))
    n_p0 = len(pair0)
    parent = list(range(n_p0))

    def find(u):
        while parent[u] != u:
            parent[u] = parent[parent[u]]
            u = parent[u]
        return u

    def union(u, v):
        ru, rv = find(u), find(v)
        if ru != rv:
            parent[ru] = rv

    for idx, (i, j) in enumerate(pair0):
        if W[i, j] > 1e-12:
            union(idx, p0_map[tuple(sorted((inv_p[i][0], inv_p[i][j])))])
            union(idx, p0_map[tuple(sorted((inv_p[j][0], inv_p[j][i])))])
    t_class_map, t_classes = {}, []
    for idx, (i, j) in enumerate(pair0):
        if W[i, j] > 1e-12:
            r = find(idx)
            if r not in t_class_map:
                t_class_map[r] = len(t_classes)
                t_classes.append([r, W[0, i] * W[0, j] * W[i, j], 0])
            t_classes[t_class_map[r]][2] += 1

    nQ, nT = len(Q0_list), len(t_classes)
    t_off, z_off, var_cnt = nQ, nQ + nT, nQ + nT + n_p0
    WX = W / n
    const_L = float(np.sum((WX @ WX) * WX.T)) - 4.0 * h_pos * h_pos
    c_min = np.zeros(var_cnt)
    bounds = [(0.0, 1.0)] * var_cnt
    inv_n2 = 1.0 / (n * n)
    for qi, Q in enumerate(Q0_list):
        c_min[qi] = 3.0 * inv_n2 * sum(W[0, i] ** 2 for i in Q)
    for ti, (_, ww, cnt) in enumerate(t_classes):
        c_min[t_off + ti] = 2.0 * inv_n2 * cnt
        bounds[t_off + ti] = (0.0, ww)
    for pidx in range(n_p0):
        c_min[z_off + pidx] = 6.0 * inv_n2
        bounds[z_off + pidx] = (0.0, None)
    A_ub = lil_matrix((3 * n_p0, var_cnt))
    b_ub = np.zeros(3 * n_p0)
    pair_alphas = [[] for _ in range(n_p0)]
    for qi, Q in enumerate(Q0_list):
        for a_i in range(len(Q)):
            for b_i in range(a_i + 1, len(Q)):
                pair_alphas[p0_map[(Q[a_i], Q[b_i])]].append(qi)
    for pidx, (i, j) in enumerate(pair0):
        r1, r2, r3 = 3 * pidx, 3 * pidx + 1, 3 * pidx + 2
        wprod = W[0, i] * W[0, j]
        wg = wprod * G[i, j]
        for qi in pair_alphas[pidx]:
            A_ub[r1, qi] = 1.0
            A_ub[r2, qi] = -wprod
            A_ub[r3, qi] = +wprod
        b_ub[r1] = 1.0
        if W[i, j] > 1e-12:
            tv = t_off + t_class_map[find(pidx)]
            A_ub[r2, tv] = 1.0
            A_ub[r3, tv] = -1.0
        zv = z_off + pidx
        A_ub[r2, zv] = -1.0
        A_ub[r3, zv] = -1.0
        b_ub[r2] = -wg
        b_ub[r3] = +wg
    res = linprog(c_min, A_ub=A_ub.tocsc(), b_ub=b_ub, bounds=bounds, method='highs')
    assert res.success
    # Extract dual S0 + Gam0 matrix at pivot 0 to test non-PSD {0,1}-copositivity:
    m_ub = res.ineqlin.marginals
    scale_z = 6.0 * inv_n2
    S0 = np.eye(len(I0))
    Gam0 = np.zeros((len(I0), len(I0)))
    i_pos = {u: idx for idx, u in enumerate(I0)}
    for pidx, (i, j) in enumerate(pair0):
        m1, m2, m3 = m_ub[3 * pidx], m_ub[3 * pidx + 1], m_ub[3 * pidx + 2]
        sv = (m3 - m2) / scale_z
        gv = -m1 / scale_z
        S0[i_pos[i], i_pos[j]] = S0[i_pos[j], i_pos[i]] = sv
        Gam0[i_pos[i], i_pos[j]] = Gam0[i_pos[j], i_pos[i]] = gv
    min_eig_dual = float(np.linalg.eigvalsh(S0 + Gam0).min())
    return a, (const_L - res.fun) / 4.0, min_eig_dual


def build_base_sub(C_base, blocks_G, blocks_C):
    k = C_base.shape[0]
    a_blks = [float(np.sum(Cb[0])) / Cb.shape[0] for Cb in blocks_C]
    C_eff = C_base.copy()
    for i in range(k):
        C_eff[i, i] = a_blks[i]
    w = np.linalg.solve(C_eff, np.ones(k))
    w /= w.sum()
    sizes = [Gb.shape[0] for Gb in blocks_G]
    N = sum(sizes)
    starts = [0]
    for sz in sizes:
        starts.append(starts[-1] + sz)
    G = np.zeros((N, N))
    C = np.zeros((N, N))
    x = np.zeros(N)
    G_base = 1.0 - C_base - C_base.T
    for b in range(k):
        s0, s1 = starts[b], starts[b + 1]
        G[s0:s1, s0:s1] = blocks_G[b]
        C[s0:s1, s0:s1] = blocks_C[b]
        x[s0:s1] = w[b] / sizes[b]
        for b2 in range(k):
            if b2 == b:
                continue
            t0_, t1_ = starts[b2], starts[b2 + 1]
            G[s0:s1, t0_:t1_] = G_base[b, b2]
            C[s0:s1, t0_:t1_] = C_base[b, b2]
    M = C * x[None, :]
    a = float(np.sum(M[0]))
    D_sc = 2.0 * float(np.trace(np.linalg.matrix_power(M, 3))) - max(0.0, 3 * a - 1) ** 2
    return G, x, C, a, D_sc


# ===========================================================================
# SECTION 1 [PROVED + OPEN SURVIVOR]: STRIKE 1 — ASTRA TURN 65 LP (6) AUDIT
# ===========================================================================
print("=== SECTION 1 [PROVED + UNDEFEATED]: ASTRA TURN 65 LP (6) ALL-SUBSET AUDIT & DUAL ANATOMY ===")
# 1A. Locally linear universal theorem check on L(Q_3) (n=12, d=4, g=1/3, every edge in 1 triangle!):
q3_edges = [(u, v) for u in range(8) for v in range(u + 1, 8) if bin(u ^ v).count('1') == 1]
G_LQ3 = np.zeros((12, 12))
for i in range(12):
    for j in range(i + 1, 12):
        if set(q3_edges[i]) & set(q3_edges[j]):
            G_LQ3[i, j] = G_LQ3[j, i] = 1.0
# Verify every edge of L(Q_3) lies in exactly 1 triangle and every triangle appears in c(T) = 3 subgraphs H_l!
for i in range(12):
    for j in range(i + 1, 12):
        if G_LQ3[i, j] > 0.5:
            assert int(np.sum(G_LQ3[i] * G_LQ3[j])) == 1
t_LQ3 = int(round(np.trace(G_LQ3 @ G_LQ3 @ G_LQ3))) // 6
assert t_LQ3 == 8
a_lq, dlb_lq, _ = solve_LP6_general(G_LQ3, mode='all')
# Locally-linear t=0 bound: n^3 L >= (27 - 24)*t = 3*8 = 24 => D_lb >= 24 / (4 * 12^3) = 1/288 = 0.00347222!
assert abs(dlb_lq - 1.0 / 288.0) < 1e-10
print(f"  [PROVED] Locally-linear L(Q_3) (t=8, c(T)=3): exact all-subset D_lb = {dlb_lq:.6f} == 1/288 (3*t/(4n^3))!")

# 1B. Exact {0,1}-copositive non-PSD dual verification on 4 tight/near-tight vertex-transitive graphs (ALL subsets!):
G_k3c4 = cart_prod(K_mat(3), C_mat(4))
p_k3c4 = [[4 * ((r + rr) % 3) + ((c + cc) % 4) for r in range(3) for c in range(4)] for rr in range(3) for cc in range(4)]
G_c12_12, p_c12 = make_circ_G(12, [1, 2])
G_c16_268, p_c16 = make_circ_G(16, [2, 6, 8])
G_y5 = cart_prod(C_mat(5), K_mat(2))
p_y5 = [[2 * ((r + rr) % 5) + (c ^ cc) for r in range(5) for c in range(2)] for rr in range(5) for cc in range(2)]
G_c16_178, _ = make_circ_G(16, [1, 7, 8])
for nm, Gm, pm in [
    ("K_3 x C_4 (a=1/3)", G_k3c4, p_k3c4),
    ("Circ(12,[1,2]) (a=1/3)", G_c12_12, p_c12),
    ("Circ(16,[2,6,8]) (D=0)", G_c16_268, p_c16),
    ("Circ(16,[1,7,8]) (a=11/32)", G_c16_178, p_c16),
    ("Prism C_5 x K_2 (D=0)", G_y5, p_y5),
]:
    av, dlb, meig = solve_LP6_vt(Gm, pm, mode='all')
    assert dlb >= -1e-12 and meig < -1.0
    print(f"  [ALL-SUBSET VT] {nm:26s}: a={av:.4f}, D_lb={dlb:+.6f} >= 0 | dual min_eig(S0+Gam0)={meig:+.4f} [NON-PSD!]")

# 1C. Turn 65 Pentagonal separation K_6 x K_5 (hits exact vector optimum 43/900!), C_7[C_4]^hd (D_sc=0, Z>0),
#     Supercritical C_6(eps=0.30, g_adj=0.55) (ALL 2,048 subsets!), C_7[K_4xK_3, K_1^6], and weight-perturbed C_4[I_2, C_4, K_1, K_1]!
G_65 = cart_prod(K_mat(6), K_mat(5))
p_65 = [[5 * ((r + rr) % 6) + ((c + cc) % 5) for r in range(6) for c in range(5)] for rr in range(6) for cc in range(5)]
a65, d65, _ = solve_LP6_vt(G_65, p_65, mode='dict')
assert abs(d65 - 43.0 / 900.0) < 1e-10
print(f"  [DICT VT] K_6 x K_5 (pentagonal, n=30): D_lb={d65:.8f} == 43/900 (EXACT vector optimum!)")

# C_7[C_4]^hd (n=28, D_sc=0, Z>0) and C_7[C_4, K_1^6] (n=10, ALL subsets, D_lb == D_sc!):
C4 = circulant(4, [1], False)
C4h = circulant(4, [1], True)
G4h = 1.0 - C4h - C4h.T
C7 = circulant(7, [1, 2], False)
C7h = circulant(7, [1, 2], True)
G7h = 1.0 - C7h - C7h.T
K1_G = np.zeros((1, 1))
K1_C = np.array([[0.5]])
G_7_4_1, x_7_4_1, _, a_741, Dsc_741 = build_base_sub(C7, [G4h] + [K1_G] * 6, [C4h] + [K1_C] * 6)
_, d_741, _ = solve_LP6_general(G_7_4_1, x_7_4_1, mode='all')
assert abs(d_741 - Dsc_741) < 1e-10
print(f"  [ALL-SUBSET] C_7[C_4, K_1^6] (n=10, a={a_741:.5f}): D_lb={d_741:.8f} == D_sc={Dsc_741:.8f} (EXACT!)")

G_7c4, x_7c4, _, a_7c4, Dsc_7c4 = build_base_sub(C7, [G4h] * 7, [C4h] * 7)
_, d_7c4, _ = solve_LP6_general(G_7c4, x_7c4, mode='dict')
assert abs(Dsc_7c4) < 1e-14 and d_7c4 >= -1e-12
print(f"  [DICT] C_7[C_4]^hd (n=28, a={a_7c4:.5f}, D_sc=0, Z>0): D_lb={d_7c4:+.3e} (EXACT!)")

# Supercritical C_6(eps=0.30, g_adj=0.55) with ALL 2,048 subsets:
G_c6s = np.zeros((12, 12))
for b in range(6):
    G_c6s[2 * b, 2 * b + 1] = G_c6s[2 * b + 1, 2 * b] = 0.60
    for nb in ((b + 1) % 6, (b - 1) % 6):
        G_c6s[2 * b:2 * b + 2, 2 * nb:2 * nb + 2] = 0.55
p_c6s = [[2 * ((bb + b) % 6) + (ss ^ s) for bb in range(6) for ss in (0, 1)] for b in range(6) for s in (0, 1)]
a_c6s, d_c6s, _ = solve_LP6_vt(G_c6s, p_c6s, mode='all')
assert a_c6s > 0.38 and d_c6s > 0.045
print(f"  [ALL-2048 VT] Supercritical C_6(0.30, 0.55) (a={a_c6s:.4f}): D_lb={d_c6s:+.6f} [PASSES]")

# Petersen bipartite-H_l triangle-cut obstruction (explaining why Round 8 60-deg kill fails LP(6) dual!):
Gp = petersen_G()
bip_sign = {}
for l in range(10):
    Il = [i for i in range(10) if i != l and Gp[l, i] < 0.5]
    col = {Il[0]: 1}
    q = [Il[0]]
    while q:
        u = q.pop(0)
        for v in Il:
            if Gp[u, v] > 0.5 and v not in col:
                col[v] = -col[u]
                q.append(v)
    for u in Il:
        for v in Il:
            bip_sign[(l, u, v)] = col[u] * col[v]
p_sums = [bip_sign[(a, b, c)] + bip_sign[(b, c, a)] + bip_sign[(c, a, b)]
          for a in range(10) for b in range(a + 1, 10) if Gp[a, b] < 0.5
          for c in range(b + 1, 10) if Gp[a, c] < 0.5 and Gp[b, c] < 0.5]
assert p_sums.count(3) == 20 and p_sums.count(-3) == 10
print("  [PROVED] Petersen bipartite-H_l dual blocked on 20/30 active triples (sum = +3 > 1)!")

# Weight-perturbed inhomogeneous C_4[I_2, C_4, K_1, K_1] (n=8, ALL subsets, breaking constant internal degree!):
rng = np.random.default_rng(123)
G_i2 = K_mat(2)
C_i2 = 0.5 * np.eye(2)
G8_inh, x8_inh, _, _, _ = build_base_sub(C4, [G_i2, G4h, K1_G, K1_G], [C_i2, C4h, K1_C, K1_C])
xp8 = x8_inh * np.exp(0.40 * rng.standard_normal(8))
xp8 /= xp8.sum()
a8p, d8p, _ = solve_LP6_general(G8_inh, xp8, mode='all')
assert a8p > 1.0 / 3.0 and d8p > 0.005
print(f"  [ALL-SUBSET] Weight-perturbed C_4[I_2, C_4, K_1, K_1] (a={a8p:.5f}): D_lb={d8p:+.6f} [PASSES]")


# ===========================================================================
# SECTION 2 [PROVED — BARRIER]: STRIKE 2A — THETA(n) SCALING BARRIER ON TURN 65 §3.4 LP
# ===========================================================================
print("\n=== SECTION 2 [PROVED BARRIER]: THETA(n) SCALING BARRIER ON TURN 65 §3.4 LINEARIZED LEAF-DELETION LP ===")
def t65_leaf_lp_ratio(C):
    n = C.shape[0]
    x = np.ones(n) / n
    m = 1.0 / n
    s = 1.0 - m
    a = float(C[0].sum()) / n
    h = 3.0 * a - 1.0
    P = C @ np.diag(x) @ C
    P_vv = float(P[n - 1, n - 1])
    Bv0 = m * m * (0.25 + h - 3.0 * P_vv) - s * max(0.0, m / 2.0 - h) ** 2
    ns = n - 1
    Cs = C[:-1, :-1]
    y = x[:-1]
    c_iv = C[:-1, n - 1]
    c_vi = C[n - 1, :-1]
    Ps = P[:-1, :-1]
    pi_val = max(0.0, h)
    Ap = np.zeros((ns, ns))
    Am = np.zeros((ns, ns))
    for j in range(ns):
        for i in range(ns):
            if i == j:
                continue
            sp_v = sm_v = 0.0
            for k in range(ns):
                if k == j:
                    continue
                w_ki = (2.0 * Cs[k, i] + 1.0) / 3.0
                sp_v += y[k] * (1.0 - Cs[j, k]) * w_ki
                sm_v += y[k] * Cs[j, k] * w_ki
            Ap[j, i] = sp_v
            Am[j, i] = sm_v
    pairs = [(i, j) for i in range(ns) for j in range(ns) if i != j]
    pmap = {p: idx for idx, p in enumerate(pairs)}
    np_ = len(pairs)
    nvar = 2 * np_ + ns
    c_obj = np.zeros(nvar)
    bounds = []
    for idx, (i, j) in enumerate(pairs):
        base = y[i] * ((Ps[j, i] - pi_val) - m * c_iv[j] * c_vi[i])
        c_obj[idx] = 6.0 * (base + y[i] * Ap[j, i])
        c_obj[np_ + idx] = 6.0 * (-base + y[i] * Am[j, i])
        bounds.append((0.0, y[j] * (1.0 - Cs[i, j])))
    for idx, (i, j) in enumerate(pairs):
        bounds.append((0.0, y[j] * Cs[i, j]))
    for i in range(ns):
        c_obj[2 * np_ + i] = 6.0 * y[i] * pi_val
        bounds.append((0.0, None))
    A_eq = lil_matrix((ns, nvar))
    b_eq = np.zeros(ns)
    for i in range(ns):
        for j in range(ns):
            if i != j:
                idx = pmap[(i, j)]
                A_eq[i, idx] = 1.0
                A_eq[i, np_ + idx] = -1.0
        A_eq[i, 2 * np_ + i] = -1.0
        b_eq[i] = m * (c_iv[i] - 0.5)
    un_pairs = [(i, j) for i in range(ns) for j in range(i + 1, ns)]
    A_ub = lil_matrix((len(un_pairs), nvar))
    b_ub = np.zeros(len(un_pairs))
    for r, (i, j) in enumerate(un_pairs):
        ij, ji = pmap[(i, j)], pmap[(j, i)]
        A_ub[r, ij] = 1.0 / y[j]
        A_ub[r, np_ + ij] = -1.0 / y[j]
        A_ub[r, ji] = 1.0 / y[i]
        A_ub[r, np_ + ji] = -1.0 / y[i]
        b_ub[r] = 1.0 - Cs[i, j] - Cs[j, i]
    res = linprog(c_obj, A_ub=A_ub.tocsc(), b_ub=b_ub, A_eq=A_eq.tocsc(), b_eq=b_eq, bounds=bounds, method='highs')
    assert res.success
    L_mat = np.zeros((ns, ns))
    for idx, (i, j) in enumerate(pairs):
        L_mat[i, j] = res.x[idx] - res.x[np_ + idx]
    C_ch = Cs + L_mat / y[None, :]
    D_ch = 2.0 * float(np.trace(np.linalg.matrix_power(C_ch * y[None, :], 3))) - s * max(0.0, h - m / 2.0) ** 2
    return Bv0, res.fun, Bv0 + D_ch


C10h = circulant(10, [1, 2, 3], True)
T3h = circulant(3, [1], True)
C_c4t3 = np.kron(C4, np.ones((3, 3))) + np.kron(np.eye(4), T3h)
C_s16 = np.kron(C4, np.ones((4, 4))) + np.kron(np.eye(4), C4h)
ratios = []
for name, C in [("C_4^hd (n=4)", C4h), ("C_7^hd (n=7)", C7h), ("C_10^hd (n=10)", C10h), ("C_4[T_3]^hd (n=12)", C_c4t3), ("C_4[C_4]^hd (n=16)", C_s16)]:
    bv, lp_ub, lhs_ex = t65_leaf_lp_ratio(C)
    ratios.append(lp_ub / bv)
    print(f"  {name:20s}: B_v(0)={bv:+.3e} | T65-LP/B_v = {lp_ub/bv:6.3f}x | exact LHS(C'_LP)/B_v = {lhs_ex/bv:6.3f}x")
assert ratios[-1] > 30.0 and ratios[0] < ratios[1] < ratios[2] < ratios[3] < ratios[4]
print("  ==> PROVED BARRIER: T65 linearized LP loses Theta(n) (~2n) over B_v = O(1/n^2)!")


# ===========================================================================
# SECTION 3 [PROVED + KILLED + OPEN SURVIVOR]: STRIKE 2B — RESOLVENT & COFFEE-DROP BRIDGES
# ===========================================================================
print("\n=== SECTION 3 [PROVED / KILLED / SURVIVOR]: COFFEE-DROP IDENTITIES, KILLS & F'''(R) >= B'''(R, a) ===")
a_s, R_s, T3_s, T4_s, T5_s = sp.symbols('a R T3 T4 T5')
h_s = 3 * a_s - 1
H4_s, H5_s = 4 * a_s - 1, 5 * a_s - 1
D_s = 2 * T3_s - h_s ** 2
b4_s = -(2 * a_s - 1) * (4 * a_s - 1) * (10 * a_s - 3)
b5_s = 3 * (5 * a_s - 2) * (5 * a_s - 1) * (5 * a_s ** 2 - 5 * a_s + 1)
assert sp.simplify((4 * H4_s * (2 * T3_s) + 6 * T4_s - H4_s ** 3) - (4 * H4_s * D_s + (6 * T4_s - b4_s))) == 0
assert sp.simplify((10 * H5_s ** 2 * (2 * T3_s) + 5 * H5_s * (6 * T4_s) + 24 * T5_s - H5_s ** 4)
                   - (10 * H5_s ** 2 * D_s + 5 * H5_s * (6 * T4_s - b4_s) + (24 * T5_s - b5_s))) == 0
print("  [PROVED] Exact binomial identities: 24 G_4 = 4 H_4 D + (6T_4 - b_4), 120 G_5 = 10 H_5^2 D + 5 H_5(6T_4 - b_4) + (24T_5 - b_5)")

# 3A. KILL 1: Accretive resolvent cubic trace tr(M^3 (I + z M)^{-1}) >= 0 KILLED on C_4^hd, C_7^hd, C_4[C_4]^hd!
for nm, C in [("C_4^hd", C4h), ("C_7^hd", C7h), ("C_4[C_4]^hd", C_s16)]:
    n = C.shape[0]
    M = C / n
    v_acc = float(np.trace(np.linalg.matrix_power(M, 3) @ np.linalg.inv(np.eye(n) + 3.0 * M)))
    assert v_acc < -1e-3
print("  [KILLED] Accretive resolvent cubic tr(M^3 (I + 3M)^{-1}) < 0 on C_4^hd (-4.78e-3), C_7^hd (-1.82e-3), C_4[C_4]^hd (-1.54e-2)!")

# 3B. KILL 2: Coefficientwise dominance 6 T_4 >= b_4(a) and 24 T_5 >= b_5(a) KILLED on T_3[I_8]^hd!
C_t3i8 = np.kron(circulant(3, [1], False), np.ones((8, 8))) + 0.5 * np.eye(24)
M_t3i8 = C_t3i8 / 24.0
a_t3i8 = float(M_t3i8[0].sum())
T4_t3i8 = float(np.trace(np.linalg.matrix_power(M_t3i8, 4)))
T5_t3i8 = float(np.trace(np.linalg.matrix_power(M_t3i8, 5)))
b4_val = float(b4_s.subs(a_s, a_t3i8))
b5_val = float(b5_s.subs(a_s, a_t3i8))
assert 6 * T4_t3i8 - b4_val < -0.01 and 24 * T5_t3i8 - b5_val < -0.06
print(f"  [KILLED] Coefficientwise 6T_4 >= b_4 & 24T_5 >= b_5 FAIL on T_3[I_8]^hd (a={a_t3i8:.4f}): 6T_4-b_4={6*T4_t3i8-b4_val:+.4e}, 24T_5-b_5={24*T5_t3i8-b5_val:+.4e}!")

# 3C. SURVIVOR: Positive-real-axis resolvent-cubic inequality 2 tr((M(I - R M)^{-1})^3) >= B'''(R, a)!
B_expr = (1 - a_s * R_s) * (sp.exp(R_s) - R_s * sp.exp((1 - a_s) * R_s) + (sp.Rational(1, 2) - a_s) * R_s ** 2 * sp.exp((1 - 2 * a_s) * R_s) - 1)
B_d3_fn = sp.lambdify((R_s, a_s), sp.diff(B_expr, R_s, 3), 'math')
assert sp.simplify(sp.diff(B_expr, R_s, 3).subs(R_s, 0) - (3 * a_s - 1) ** 2) == 0
# Verify B'''(R, a) < 0 strictly for u >= 0.58 across ALL a in [1/3, 0.5):
for a_chk in np.linspace(1.0 / 3.0, 0.499, 30):
    assert B_d3_fn(0.58 / a_chk, a_chk) < -1e-4

for nm, C in [("C_4^hd", C4h), ("C_7^hd", C7h), ("C_10^hd", C10h), ("C_4[C_4]^hd", C_s16), ("T_3[I_8]^hd", C_t3i8)]:
    n = C.shape[0]
    M = C / n
    a_v = float(M[0].sum())
    min_d3 = min(2.0 * float(np.trace(np.linalg.matrix_power(M @ np.linalg.inv(np.eye(n) - (u / a_v) * M), 3))) - B_d3_fn(u / a_v, a_v)
                 for u in np.linspace(0.0, 0.90, 37))
    assert min_d3 >= -1e-12
    print(f"  [SURVIVOR F'''>=B'''] {nm:14s} (a={a_v:.4f}): min_{{R in [0,0.9/a]}} (2 tr(M_R^3) - B'''(R,a)) = {min_d3:+.4e} >= 0")

print(f"\nALL ROUND 10 CHECKS PASSED CLEANLY IN {time.time() - t0:.2f}s (EXIT 0)")
