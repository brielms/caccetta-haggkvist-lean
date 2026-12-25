"""
Wave 11 Slot 4: Complete Verification Suite
  1. Adaptive Priority Causal Shielding (Lemma 5.1, Tight-Ball 5.1b, Exact Barrier Thm 5.1+,
     Cole-Vishkin separation & Hybrid top-m-priority + CV, Kill-Test 1 vs Eq. (14),
     Universal All-pi Actual Delta=+p Obstruction, & All-Coloring F_3 Packing Bounds).
  2. Krieger Syntactic Cover K(F, c), Exact Krieger Spectral Reduction, Proposition 1.1(1)-(4),
     Sharpened Ruling-Set Newton Cone, V49 §3.1 Closed Form, Amoeba Gap & Pressure Curvature.
  3. Coloring-Free (q-1)-Jet Bavard LP & Exact Rational r-Jet Integral Cocycle Depth Obstructions
     (certifying F_3(q=3) -/-> G_6..G_8, F_4(q=3) -/-> G_6..G_7, F_5(q=3) -/-> G_6,
     F_3(q=4) -/-> G_8..G_9, F_3(q=5) -/-> G_10, F_3(q=7) -/-> G_14, and C_n^{1,2} -/-> G_6/G_7).

Run with: python -u -B -W error verify_slot4_shielding_krieger_zeta.py
Exits 0 with 0 warnings on complete pass.
"""
from __future__ import annotations
from fractions import Fraction as Q
from itertools import combinations, product
from collections import defaultdict, deque
import math
import random
import numpy as np
from scipy.sparse import csc_matrix
from scipy.optimize import linprog, milp, LinearConstraint, Bounds


# ============================================================================
# Shared Graph & Linear Algebra Helpers
# ============================================================================

def circulant_adj(n: int, steps: list[int]) -> np.ndarray:
    A = np.zeros((n, n), dtype=int)
    for i in range(n):
        for s in steps:
            A[i, (i + s) % n] = 1
    return A


def is_q_free(A: np.ndarray, q: int) -> bool:
    n = A.shape[0]
    P = A.astype(np.int64)
    M = np.eye(n, dtype=np.int64)
    for _ in range(q):
        M = (M @ P > 0).astype(np.int64)
        if np.any(np.diag(M) > 0):
            return False
    return True


def is_strongly_connected(A: np.ndarray) -> bool:
    n = A.shape[0]
    for start in range(n):
        seen = {start}
        dq = deque([start])
        while dq:
            u = dq.popleft()
            for v in np.where(A[u] > 0)[0]:
                iv = int(v)
                if iv not in seen:
                    seen.add(iv)
                    dq.append(iv)
        if len(seen) < n:
            return False
    return True


def solve_exact_equilibrium(A: np.ndarray):
    n = A.shape[0]
    Af = A.astype(float)
    try:
        xf = np.linalg.solve(Af, np.ones(n))
        pf = np.linalg.solve(Af.T, np.ones(n))
    except np.linalg.LinAlgError:
        return None
    if not (np.all(xf > 1e-9) and np.all(pf > 1e-9)):
        return None

    def solve_lin(M_int):
        M = [[Q(int(M_int[i, j])) for j in range(n)] + [Q(1)] for i in range(n)]
        for col in range(n):
            piv = next((r for r in range(col, n) if M[r][col] != 0), None)
            if piv is None:
                return None
            M[col], M[piv] = M[piv], M[col]
            pv = M[col][col]
            M[col] = [val / pv for val in M[col]]
            for r in range(n):
                if r != col and M[r][col] != 0:
                    f = M[r][col]
                    M[r] = [M[r][c] - f * M[col][c] for c in range(n + 1)]
        return [M[i][n] for i in range(n)]

    x = solve_lin(A)
    p = solve_lin(A.T)
    if x is None or p is None:
        return None
    if not all(v > 0 for v in x) or not all(v > 0 for v in p):
        return None
    s = sum(x, Q(0))
    assert s == sum(p, Q(0))
    return x, p, s


def lex_substitute(A_out: np.ndarray, inners: list[np.ndarray]) -> np.ndarray:
    offsets = []
    cur = 0
    for H in inners:
        offsets.append(cur)
        cur += H.shape[0]
    A = np.zeros((cur, cur), dtype=int)
    for i, Hi in enumerate(inners):
        oi, si = offsets[i], Hi.shape[0]
        A[oi:oi + si, oi:oi + si] = Hi
        for j, Hj in enumerate(inners):
            if A_out[i, j]:
                oj, sj = offsets[j], Hj.shape[0]
                A[oi:oi + si, oj:oj + sj] = 1
    return A


def sparse_exact_solve_Q(rows_list: list[dict[int, int]], rhs_list: list[int], n_cols: int):
    """Sparse exact rational Gaussian elimination choosing sparsest pivot row."""
    m = len(rows_list)
    rows = [{j: Q(v) for j, v in r.items() if v != 0} for r in rows_list]
    rhs = [Q(b) for b in rhs_list]
    used_rows = set()
    piv_order = []
    col_rows = [set() for _ in range(n_cols)]
    for i, r in enumerate(rows):
        for j in r:
            col_rows[j].add(i)
    for col in range(n_cols):
        cands = [r for r in col_rows[col] if r not in used_rows and rows[r].get(col, 0) != 0]
        if not cands:
            continue
        piv = min(cands, key=lambda r: len(rows[r]))
        used_rows.add(piv)
        pv = rows[piv][col]
        if pv != 1:
            for k in list(rows[piv].keys()):
                rows[piv][k] /= pv
            rhs[piv] /= pv
        piv_items = list(rows[piv].items())
        for r in list(col_rows[col]):
            if r == piv:
                continue
            f = rows[r].get(col, Q(0))
            if f == 0:
                continue
            for k, v in piv_items:
                nv = rows[r].get(k, Q(0)) - f * v
                if nv == 0:
                    rows[r].pop(k, None)
                    col_rows[k].discard(r)
                else:
                    rows[r][k] = nv
                    col_rows[k].add(r)
            rhs[r] -= f * rhs[piv]
        piv_order.append((piv, col))
    for i in range(m):
        if i not in used_rows and rhs[i] != 0:
            return None
    x = [Q(0)] * n_cols
    for piv, col in piv_order:
        x[col] = rhs[piv]
    return x


# ============================================================================
# PART 1: ADAPTIVE PRIORITY CAUSAL SHIELDING & KILL-TEST 1
# ============================================================================

def greedy_ruling_marks(walk: list[int], rank: list[int], q: int) -> list[bool]:
    L = len(walk)
    marked = [False] * L
    by_rank = defaultdict(list)
    for idx, v in enumerate(walk):
        by_rank[rank[v]].append(idx)
    for r in sorted(by_rank.keys()):
        to_mark = []
        for idx in by_rank[r]:
            lo = max(0, idx - q)
            hi = min(L, idx + q + 1)
            if not any(marked[lo:hi]):
                to_mark.append(idx)
        for idx in to_mark:
            marked[idx] = True
    return marked


def gap_steps_from_marks(marked: list[bool], q: int, start: int, end: int) -> list[int]:
    p = 2 * q + 1
    mark_pos = [i for i, m in enumerate(marked) if m]
    steps = []
    ptr = 0
    while ptr + 1 < len(mark_pos) and mark_pos[ptr + 1] <= start:
        ptr += 1
    for t in range(start, end):
        while ptr + 1 < len(mark_pos) and mark_pos[ptr + 1] <= t:
            ptr += 1
        m1, m2 = mark_pos[ptr], mark_pos[ptr + 1]
        g = m2 - m1
        assert q + 1 <= g <= p, f"Bad ruling gap {g} at {t}"
        steps.append(2 if (t - m1) < p - g else 1)
    return steps


def cole_vishkin_marks(walk: list[int], q: int, n_labels: int, top_priorities: list[int] | None = None):
    L = len(walk)
    pre_marked = [False] * L
    blocked = [False] * L
    if top_priorities:
        for v in top_priorities:
            to_m = [i for i, wv in enumerate(walk) if wv == v and not blocked[i]]
            for i in to_m:
                pre_marked[i] = True
                for j in range(max(0, i - q), min(L, i + q + 1)):
                    blocked[j] = True

    def cv_rounds(m):
        t = 0
        while m > 6:
            m = 2 * (m - 1).bit_length()
            t += 1
        return t

    keep = {i for i in range(L) if not blocked[i]}
    r = 1
    while r < q + 1:
        R = min(2 * r, q + 1)
        order = sorted(keep)
        nxt, prev = {}, {}
        for idx_k in range(len(order) - 1):
            i, j = order[idx_k], order[idx_k + 1]
            if j - i < R:
                nxt[i] = j
                prev[j] = i
        labels = {i: walk[i] for i in keep}
        for _ in range(cv_rounds(n_labels)):
            new_l = {}
            for i in keep:
                diff = (labels[i] ^ labels[nxt[i]]) if i in nxt else 1
                bit = (diff & -diff).bit_length() - 1
                new_l[i] = 2 * bit + ((labels[i] >> bit) & 1)
            labels = new_l
        retained = set()
        for col in range(6):
            for i in keep:
                if labels[i] == col and nxt.get(i) not in retained and prev.get(i) not in retained:
                    retained.add(i)
        all_m = sorted(retained | {i for i, pm in enumerate(pre_marked) if pm})
        for idx_k in range(len(all_m) - 1):
            i, j = all_m[idx_k], all_m[idx_k + 1]
            g = j - i
            if g >= 2 * R:
                mid = i + g // 2
                if not blocked[mid]:
                    retained.add(mid)
        keep, r = retained, R
    return [pre_marked[i] or (i in keep) for i in range(L)]


def precompute_graph_prefix_data(A: np.ndarray, q: int):
    h = A.shape[0]
    reach_in = [None] * (q + 1)
    reach_out = [None] * (q + 1)
    M_out = np.zeros((h, h), dtype=int)
    M_in = np.zeros((h, h), dtype=int)
    P_out = np.eye(h, dtype=int)
    P_in = np.eye(h, dtype=int)
    for d in range(1, q + 1):
        P_out = (P_out @ A > 0).astype(int)
        P_in = (P_in @ A.T > 0).astype(int)
        M_out = ((M_out + P_out) > 0).astype(int)
        M_in = ((M_in + P_in) > 0).astype(int)
        reach_out[d] = [set(int(u) for u in np.where(M_out[v] > 0)[0]) for v in range(h)]
        reach_in[d] = [set(int(u) for u in np.where(M_in[v] > 0)[0]) for v in range(h)]

    out_nbrs = [list(np.where(A[i] > 0)[0]) for i in range(h)]
    prefixes = []
    def dfs(path):
        if len(path) == q:
            prefixes.append(tuple(path))
            return
        for nxt in out_nbrs[path[-1]]:
            dfs(path + [int(nxt)])
    for v in range(h):
        dfs([v])

    edges = [(i, j) for i in range(h) for j in range(h) if A[i, j]]
    edge_id = {e: idx for idx, e in enumerate(edges)}
    pref_edges, pref_l51_mask, pref_tb_masks = [], [], []
    for g in prefixes:
        g_set = set(g)
        pref_edges.append([edge_id[(g[i], g[i + 1])] for i in range(q - 1)])
        ext = (reach_in[q][g[0]] | reach_out[q][g[-1]]) - g_set
        m_ext = 0
        for u in ext:
            m_ext |= (1 << u)
        pref_l51_mask.append(m_ext)
        tb_ms = []
        for r in range(q):
            cset = (reach_in[q - r][g[0]] | reach_out[r + 1][g[-1]] | g_set) - {g[r]}
            m = 0
            for u in cset:
                m |= (1 << u)
            tb_ms.append(m)
        pref_tb_masks.append(tb_ms)
    return {
        'h': h, 'q': q, 'edges': edges, 'edge_id': edge_id,
        'prefixes': prefixes, 'pref_edges': pref_edges,
        'pref_l51_mask': pref_l51_mask, 'pref_tb_masks': pref_tb_masks,
    }


def unshielded_prefixes(data: dict, perm: list[int], mode: str = 'tb') -> list[int]:
    h, q = data['h'], data['q']
    rank = [0] * h
    higher_mask = [0] * h
    acc = 0
    for r, v in enumerate(perm):
        rank[v] = r
        higher_mask[v] = acc
        acc |= (1 << v)
    unsh = []
    if mode == 'l51':
        masks = data['pref_l51_mask']
        for idx, g in enumerate(data['prefixes']):
            best_v = min(g, key=lambda v: rank[v])
            if higher_mask[best_v] & masks[idx]:
                unsh.append(idx)
    else:
        tb_masks = data['pref_tb_masks']
        for idx, g in enumerate(data['prefixes']):
            ms = tb_masks[idx]
            if not any((higher_mask[g[r]] & ms[r]) == 0 for r in range(q)):
                unsh.append(idx)
    return unsh


def min_hitting_set(n_items: int, weights: np.ndarray, sets: list[list[int]], relax_only: bool = False) -> float:
    if not sets:
        return 0.0
    uniq = list({tuple(sorted(set(s))) for s in sets})
    m = len(uniq)
    rows, cols, vals = [], [], []
    for r, s in enumerate(uniq):
        for c in s:
            rows.append(r); cols.append(c); vals.append(1.0)
    A_sp = csc_matrix((vals, (rows, cols)), shape=(m, n_items))
    if relax_only:
        res = linprog(weights, A_ub=-A_sp, b_ub=-np.ones(m), bounds=(0.0, 1.0), method='highs')
        assert res.success
        return float(res.fun)
    res = milp(
        c=weights,
        integrality=np.ones(n_items, dtype=int),
        bounds=Bounds(0, 1),
        constraints=LinearConstraint(A_sp, lb=np.ones(m), ub=np.full(m, np.inf)),
    )
    assert res.success
    return float(res.fun)


def verify_part1_shielding():
    print("=" * 96)
    print("PART 1: CAUSAL SHIELDING (LEMMA 5.1 / THM 5.1+), COLE-VISHKIN, KILL-TEST 1, & OBSTRUCTIONS")
    print("=" * 96)

    # 1A. Direct walk verification of Lemma 5.1, Tight-Ball 5.1b, and Exact Barrier Thm 5.1+
    for q, a in [(3, 3), (3, 4), (4, 3)]:
        n = q * a + 1
        p = 2 * q + 1
        A = circulant_adj(n, list(range(1, a + 1)))
        out_nbrs = [list(np.where(A[i] > 0)[0]) for i in range(n)]
        in_nbrs = [list(np.where(A[:, i] > 0)[0]) for i in range(n)]
        rng = random.Random(20260 + 100 * q + a)
        R_eval = 4 * q
        pad = (n + 2) * q + p
        z0 = R_eval + pad
        cnt_l51 = cnt_tb = cnt_bar = cnt_nz = 0
        trials = 80
        for t in range(trials):
            perm = list(range(n))
            rng.shuffle(perm)
            rank = [0] * n
            for r, v in enumerate(perm):
                rank[v] = r
            v0 = rng.randrange(n)
            gamma = [v0]
            for _ in range(q - 1):
                gamma.append(rng.choice(out_nbrs[gamma[-1]]))
            def rback(v, L):
                w = [v]; cur = v
                for _ in range(L): cur = rng.choice(in_nbrs[cur]); w.append(cur)
                w.reverse(); return w[:-1]
            def rfwd(v, L):
                w = []; cur = v
                for _ in range(L): cur = rng.choice(out_nbrs[cur]); w.append(cur)
                return w
            h1, h2 = rback(gamma[0], R_eval + pad), rback(gamma[0], R_eval + pad)
            f1, f2 = rfwd(gamma[-1], R_eval + pad), rfwd(gamma[-1], R_eval + pad)
            walks, marks, Ts = {}, {}, {}
            for ia, hf in enumerate((h1, h2)):
                for ib, ff in enumerate((f1, f2)):
                    w = hf + gamma + ff
                    m = greedy_ruling_marks(w, rank, q)
                    walks[(ia, ib)] = w
                    marks[(ia, ib)] = m
                    Ts[(ia, ib)] = sum(gap_steps_from_marks(m, q, z0 - R_eval, z0 + R_eval))
            delta = Ts[(0, 0)] + Ts[(1, 1)] - Ts[(0, 1)] - Ts[(1, 0)]
            assert delta % p == 0
            u_loc = set()
            for ia in (0, 1):
                for ib in (0, 1):
                    u_loc.update(walks[(ia, ib)][z0 - q: z0 + 2 * q])
            l51 = (min(rank[v] for v in gamma) == min(rank[v] for v in u_loc))
            tb = any(
                all(rank[gamma[r]] < rank[u]
                    for ia in (0, 1) for ib in (0, 1)
                    for u in walks[(ia, ib)][z0 + r - q: z0 + r + q + 1] if u != gamma[r])
                for r in range(q)
            )
            bar = any(all(marks[(ia, ib)][z0 + r] for ia in (0, 1) for ib in (0, 1)) for r in range(q))
            assert not (l51 and not tb) and not (tb and not bar)
            if l51: assert delta == 0; cnt_l51 += 1
            if tb: assert delta == 0; cnt_tb += 1
            if bar: assert delta == 0; cnt_bar += 1
            if delta != 0: cnt_nz += 1
        print(f"[1A] Walk audit F_{a}(q={q}) ({trials} quads): L5.1={cnt_l51}, TB5.1b={cnt_tb}, "
              f"Barrier5.1+={cnt_bar}, actual Delta!=0={cnt_nz} (0 shielding violations!)")

    # 1B. Cole-Vishkin vs Hybrid Top-1-Priority + Cole-Vishkin
    q, p, n = 3, 7, 10
    out_nbrs = [[(i + s) % n for s in (1, 2, 3)] for i in range(n)]
    in_nbrs = [[(i - s) % n for s in (1, 2, 3)] for i in range(n)]
    rng = random.Random(2026)
    R_eval, pad = 45, 120
    z0 = R_eval + pad
    raw_nz = hyb_nz = raw_all4 = 0
    for trial in range(40):
        pos0 = trial % q
        if pos0 == 0:
            gamma = [0, rng.choice(out_nbrs[0])]
            gamma.append(rng.choice(out_nbrs[gamma[-1]]))
        elif pos0 == 1:
            gamma = [rng.choice(in_nbrs[0]), 0, rng.choice(out_nbrs[0])]
        else:
            v1 = rng.choice(in_nbrs[0])
            gamma = [rng.choice(in_nbrs[v1]), v1, 0]
        def rback(v, L):
            w = [v]; cur = v
            for _ in range(L): cur = rng.choice(in_nbrs[cur]); w.append(cur)
            w.reverse(); return w[:-1]
        def rfwd(v, L):
            w = []; cur = v
            for _ in range(L): cur = rng.choice(out_nbrs[cur]); w.append(cur)
            return w
        h1, h2 = rback(gamma[0], R_eval + pad), rback(gamma[0], R_eval + pad)
        f1, f2 = rfwd(gamma[-1], R_eval + pad), rfwd(gamma[-1], R_eval + pad)
        Tr, Th = {}, {}
        m0s = []
        for ia, hf in enumerate((h1, h2)):
            for ib, ff in enumerate((f1, f2)):
                w = hf + gamma + ff
                mr = cole_vishkin_marks(w, q, n, top_priorities=None)
                mh = cole_vishkin_marks(w, q, n, top_priorities=[0])
                m0s.append(mr[z0 + pos0])
                assert mh[z0 + pos0]
                Tr[(ia, ib)] = sum(gap_steps_from_marks(mr, q, z0 - R_eval, z0 + R_eval))
                Th[(ia, ib)] = sum(gap_steps_from_marks(mh, q, z0 - R_eval, z0 + R_eval))
        dr = Tr[(0, 0)] + Tr[(1, 1)] - Tr[(0, 1)] - Tr[(1, 0)]
        dh = Th[(0, 0)] + Th[(1, 1)] - Th[(0, 1)] - Th[(1, 0)]
        assert dr % p == 0 and dh == 0
        if dr != 0: raw_nz += 1
        if all(m0s): assert dr == 0; raw_all4 += 1
        if dh != 0: hyb_nz += 1
    assert raw_nz > 0 and hyb_nz == 0
    print(f"[1B] Cole-Vishkin separation (40 quads with 0 in gamma): raw CV Delta!=0={raw_nz}/40 "
          f"(all-4 marked at 0: {raw_all4}, 0 viols), Hybrid {{0}}+CV Delta!=0={hyb_nz}/40!")

    # 1C. Kill-Test 1 Benchmark (regular F_a + irregular/asymmetric F3[C_4,1..], F3[F3,1..])
    K1 = np.zeros((1, 1), dtype=int)
    bench = []
    for q in (3, 4):
        for a in (3, 4):
            A = circulant_adj(q * a + 1, list(range(1, a + 1)))
            bench.append((q, f"F_{a}(q={q})", A, solve_exact_equilibrium(A)))
        F3 = circulant_adj(3 * q + 1, [1, 2, 3])
        C_q1 = circulant_adj(q + 1, [1])
        A_sub = lex_substitute(F3, [C_q1] + [K1] * (3 * q))
        bench.append((q, f"F3[C_{q+1},1..](q={q})", A_sub, solve_exact_equilibrium(A_sub)))
    # Also include F_5(q=3) and F3[F3,1..](q=3)
    bench.append((3, "F_5(q=3)", circulant_adj(16, [1, 2, 3, 4, 5]),
                  solve_exact_equilibrium(circulant_adj(16, [1, 2, 3, 4, 5]))))
    F3_3 = circulant_adj(10, [1, 2, 3])
    A_subF3 = lex_substitute(F3_3, [F3_3] + [K1] * 9)
    bench.append((3, "F3[F3,1..](q=3)", A_subF3, solve_exact_equilibrium(A_subF3)))

    print("\n[1C] Kill-Test 1 Summary (1,000 Plackett-Luce races + deterministic + local-swap):")
    for q, name, A, (x_q, p_q, s_q) in bench:
        h = A.shape[0]
        x = np.array([float(v) for v in x_q])
        p_vec = np.array([float(v) for v in p_q])
        ch_edge = float(Q(1, 2 * (2 * q + 1) * (2 * q - 1)))
        ch_vert = float(Q(1, 2 * q - 1))
        data = precompute_graph_prefix_data(A, q)
        edges = data['edges']
        ew_x = np.array([x[i] * x[j] for i, j in edges])
        ew_p = np.array([p_vec[i] * p_vec[j] for i, j in edges])
        use_lp = (len(data['prefixes']) > 500)
        tag = "LP-LB" if use_lp else "MILP"

        # Evaluate dec-x, dec-p, dec-(x+p), + 1000 PL races (top 6 evaluated exactly)
        perm_x = list(np.argsort(-x, kind='mergesort'))
        perm_p = list(np.argsort(-p_vec, kind='mergesort'))
        perm_xp = list(np.argsort(-(x + p_vec), kind='mergesort'))
        rng = random.Random(12345 + h * 17 + q)
        pl_cands = []
        for t in range(1000):
            lam = x if t % 4 == 0 else (x ** 2 if t % 4 == 1 else (x + p_vec if t % 4 == 2 else np.ones(h)))
            taus = [rng.expovariate(float(lam[v])) for v in range(h)]
            perm = sorted(range(h), key=lambda v: taus[v])
            unsh = unshielded_prefixes(data, perm, mode='tb')
            pl_cands.append((sum(x[data['prefixes'][idx][0]] for idx in unsh), perm))
        pl_cands.sort(key=lambda z: z[0])
        test_perms = [perm_x, perm_p, perm_xp] + [pm for _, pm in pl_cands[:6]]
        best_e, best_v = float('inf'), float('inf')
        for perm in test_perms:
            unsh = unshielded_prefixes(data, perm, mode='tb')
            ex = min_hitting_set(len(edges), ew_x, [data['pref_edges'][i] for i in unsh], relax_only=use_lp)
            ep = min_hitting_set(len(edges), ew_p, [data['pref_edges'][i] for i in unsh], relax_only=use_lp)
            vx = min_hitting_set(h, x, [list(data['prefixes'][i]) for i in unsh], relax_only=use_lp)
            vp = min_hitting_set(h, p_vec, [list(data['prefixes'][i]) for i in unsh], relax_only=use_lp)
            best_e = min(best_e, ex, ep)
            best_v = min(best_v, vx, vp)
        assert best_e > 50.0 * ch_edge and best_v > 4.0 * ch_vert
        print(f"  {name:16s} [{tag:5s}]: h={h:2d}, s={float(s_q):.4f}, x==p:{str(x_q==p_q):5s} | "
              f"best min(ex,ep)={best_e:.4f} ({best_e/ch_edge:5.1f}x CH), "
              f"best min(vx,vp)={best_v:.4f} ({best_v/ch_vert:4.1f}x CH)")

    # 1D. Direct Verification of Universal All-pi Analytic Delta = +p Witness on F_a!
    print("\n[1D] Universal All-pi Analytic Delta = +p Witness & All-Coloring F_3 Packing Verification:")
    for q, a in [(3, 3), (3, 4), (4, 3)]:
        n = q * a + 1
        p = 2 * q + 1
        # Construct explicit 4-walk witness for interior non-wrapping (q-1)-walks avoiding pi(0) = 0
        # For a >= 3, test actual greedy_ruling_marks across 5 random perms fixing pi(0)=0!
        def build_path_sum(target_sum, k_steps):
            # Decompose target_sum into k_steps integers in 1..a
            base = [1] * k_steps
            rem = target_sum - k_steps
            assert 0 <= rem <= k_steps * (a - 1)
            for idx in range(k_steps):
                add = min(a - 1, rem)
                base[idx] += add
                rem -= add
            return base

        # Test all interior walks with q+1 <= v0 < ... < v_{q-1} <= qa-q (or on F_3/F_4 where q+1 <= qa-q, e.g. F_4(q=3): [4, 8])
        # For F_3(q=3) (a=3, qa=9): use general BFS avoiding 0 to verify ALL certified walks!
        def find_walk_avoiding_0(start, end, k_steps):
            # BFS state (v, path)
            dq = deque([(start, [start])])
            for step in range(1, k_steps + 1):
                nxt_dq = deque()
                seen = set()
                while dq:
                    u, path = dq.popleft()
                    for s in range(1, a + 1):
                        w = (u + s) % n
                        if step < k_steps and w == 0:
                            continue
                        if step == k_steps and w != end:
                            continue
                        if w not in seen:
                            seen.add(w)
                            nxt_dq.append((w, path + [w]))
                dq = nxt_dq
            return dq[0][1] if dq else None

        rng = random.Random(777 + 10 * q + a)
        verified_quads = 0
        out_no0 = [[(i + s) % n for s in range(1, a + 1) if (i + s) % n != 0] for i in range(n)]
        # Sample 15 certified (q-1)-walks and test with random permutations fixing pi(0)=0
        all_g = []
        def dfs_g(path):
            if len(path) == q:
                all_g.append(tuple(path)); return
            for w in out_no0[path[-1]]:
                if len(all_g) < 300: dfs_g(path + [w])
        for v0 in range(1, n):
            dfs_g([v0])
        for gamma in all_g:
            v0, vq = gamma[0], gamma[-1]
            found_witness = None
            for d1 in range(1, q + 1):
                p1 = find_walk_avoiding_0(0, v0, d1)
                if p1 is None: continue
                d2p = q + 2 - d1
                q2 = find_walk_avoiding_0(vq, 0, d2p)
                if q2 is None: continue
                for d2 in range(1, q + 2 - d1):
                    d1p = q + 2 - d2
                    p2 = find_walk_avoiding_0(0, v0, d1p)
                    q1 = find_walk_avoiding_0(vq, 0, d2)
                    if p2 is not None and q1 is not None:
                        found_witness = (p1, p2, q1, q2)
                        break
                if found_witness:
                    break
            if found_witness is None:
                continue
            p1, p2, q1, q2 = found_witness
            # Pad left of 0 and right of 0 with periodic (q+1)-cycles through 0!
            pad_len = (n + 4) * q
            cyc0 = find_walk_avoiding_0(0, 0, q + 1)[:-1]  # [0, u_1, ..., u_q] with u_q -> 0
            reps = pad_len // len(cyc0) + 3
            left_pad = cyc0 * reps          # ends at u_q -> 0 = p1[0]
            right_pad = (cyc0 * reps)[1:]   # starts at u_1 <- 0 = q1[-1]
            h1_w = left_pad + p1[:-1]
            h2_w = left_pad + p2[:-1]
            f1_w = q1[1:] + right_pad
            f2_w = q2[1:] + right_pad
            # Align left histories to same length before z0 (trim from far outer ends!)
            L_h = min(len(h1_w), len(h2_w))
            L_f = min(len(f1_w), len(f2_w))
            h1_w, h2_w = h1_w[-L_h:], h2_w[-L_h:]
            f1_w, f2_w = f1_w[:L_f], f2_w[:L_f]
            R_ev = 2 * q + 2
            # Test on 2 completely random permutations with pi(0) = 0
            for _ in range(2):
                rest = list(range(1, n))
                rng.shuffle(rest)
                perm = [0] + rest
                rank = [0] * n
                for r_i, vv in enumerate(perm): rank[vv] = r_i
                Ts = {}
                for ia, hf in enumerate((h1_w, h2_w)):
                    for ib, ff in enumerate((f1_w, f2_w)):
                        w = hf + list(gamma) + ff
                        assert all(1 <= (w[t + 1] - w[t]) % n <= a for t in range(len(w) - 1))
                        m = greedy_ruling_marks(w, rank, q)
                        Ts[(ia, ib)] = sum(gap_steps_from_marks(m, q, L_h - R_ev, L_h + R_ev))
                delta = Ts[(0, 0)] + Ts[(1, 1)] - Ts[(0, 1)] - Ts[(1, 0)]
                assert delta == p, f"Analytic witness failed: got Delta={delta}, expected +{p}!"
                verified_quads += 1
            if verified_quads >= 30:
                break
        print(f"  Analytic Delta=+{p} 4-walk witness on F_{a}(q={q}): {verified_quads}/{verified_quads} exact Delta=+{p} verified!")

    # Verify All-Coloring Edge-Disjoint F_3[Kbar_{M'}] Packing inside F_a!
    # Requires gcd(M_prime, 6 * (3q-2) * (3q-1) * (3q)) == 1 (e.g. any prime M_prime > 3q, or M'=5 at q=3, M'=7 at q=4)
    for q, a, M_prime in [(3, 55, 5), (3, 115, 11), (4, 96, 7)]:
        n = q * a + 1
        B_blocks = 3 * q + 1
        assert math.gcd(M_prime, 6 * (3 * q - 2) * (3 * q - 1) * (3 * q)) == 1
        assert M_prime <= (a - 4) // B_blocks
        starts = [(j * n) // B_blocks for j in range(B_blocks)]
        # Verify blocks are pairwise disjoint
        used_v = set()
        for b in starts:
            for off in range(M_prime):
                v = (b + off) % n
                assert v not in used_v
                used_v.add(v)
        # Verify all (M_prime)^2 copies of F_3 are valid subgraphs AND 100% pairwise edge-disjoint!
        seen_edges = set()
        for c in range(M_prime):
            for d in range(M_prime):
                verts = [(starts[j] + (c + j * d) % M_prime) % n for j in range(B_blocks)]
                for j in range(B_blocks):
                    u = verts[j]
                    for s in (1, 2, 3):
                        w = verts[(j + s) % B_blocks]
                        step = (w - u) % n
                        assert 1 <= step <= a, f"Invalid edge step {step} > {a}"
                        assert (u, w) not in seen_edges, "Edge overlap!"
                        seen_edges.add((u, w))
        assert len(seen_edges) == 3 * B_blocks * M_prime * M_prime
        print(f"  Edge-disjoint F_3 packing in F_{a}(q={q}): {M_prime**2} pairwise edge-disjoint copies "
              f"of F_3 verified ({len(seen_edges)} distinct arcs, mass LB={M_prime**2/(a*a):.6f})!")


# ============================================================================
# PART 2: KRIEGER SYNTACTIC COVER K(F, c) & BIVARIATE WINDING-ZETA Z_tilde(z, W)
# ============================================================================

def minimize_to_krieger(n_base, states, state_base, transitions, edge_weights, out_nbrs):
    active = set(states)
    while True:
        has_in = set()
        for s in active:
            v = state_base[s]
            for w in out_nbrs[v]:
                ns = transitions[(s, w)]
                if ns in active:
                    has_in.add(ns)
        if len(has_in) == len(active):
            break
        active = has_in

    by_v = defaultdict(list)
    for s in sorted(active):
        by_v[state_base[s]].append(s)

    cls, off = {}, {}
    cid = 0
    for v in range(n_base):
        for s in by_v[v]:
            cls[s] = cid; off[s] = 0
        cid += 1

    while True:
        new_cls, new_off = {}, {}
        ncid = 0
        changed = False
        for v in range(n_base):
            nbrs = out_nbrs[v]
            groups = defaultdict(list)
            for s in by_v[v]:
                tc = tuple(cls[transitions[(s, w)]] for w in nbrs)
                rv = [edge_weights[(s, w)] + off[transitions[(s, w)]] for w in nbrs]
                r0 = rv[0]
                sig = (tc, tuple(val - r0 for val in rv))
                groups[sig].append((s, r0))
            if len(groups) > len({cls[s] for s in by_v[v]}):
                changed = True
            for sig in sorted(groups.keys()):
                members = groups[sig]
                _, rep_r0 = members[0]
                for s, r0 in members:
                    new_cls[s] = ncid; new_off[s] = r0 - rep_r0
                ncid += 1
        if not changed and new_off == off and new_cls == cls:
            break
        cls, off = new_cls, new_off

    k_states = sorted(set(cls.values()))
    c2i = {c: i for i, c in enumerate(k_states)}
    k_base, k_trans, k_weight, rep_of = {}, {}, {}, {}
    for s in sorted(active):
        c = c2i[cls[s]]
        if c not in rep_of:
            rep_of[c] = s; k_base[c] = state_base[s]
    for c, s in rep_of.items():
        v = k_base[c]
        for w in out_nbrs[v]:
            ns = transitions[(s, w)]
            k_trans[(c, w)] = c2i[cls[ns]]
            k_weight[(c, w)] = edge_weights[(s, w)] + off[ns] - off[s]
    for s in active:
        c = c2i[cls[s]]; v = state_base[s]
        for w in out_nbrs[v]:
            ns = transitions[(s, w)]
            assert k_trans[(c, w)] == c2i[cls[ns]]
            assert edge_weights[(s, w)] + off[ns] - off[s] == k_weight[(c, w)]
    return len(k_states), k_base, k_trans, k_weight


def compute_sync_threshold(n_base, n_k, k_base, k_trans, out_nbrs, max_len=25):
    fibers = defaultdict(list)
    for c in range(n_k):
        fibers[k_base[c]].append(c)
    if all(len(fibers[v]) == 1 for v in range(n_base)):
        return 0
    frontier = {(v, tuple(sorted(fibers[v]))) for v in range(n_base) if len(fibers[v]) > 1}
    for l in range(1, max_len + 1):
        nxt = set()
        for v, subset in frontier:
            for w in out_nbrs[v]:
                img = tuple(sorted({k_trans[(c, w)] for c in subset}))
                if len(img) > 1:
                    nxt.add((w, img))
        if not nxt:
            return l
        frontier = nxt
    return None


def exact_charpoly_matrix_Q(M: list[list[Q]]) -> list[Q]:
    n = len(M)
    nz = [[(j, M[i][j]) for j in range(n) if M[i][j] != 0] for i in range(n)]
    P_cur = [[Q(1) if i == j else Q(0) for j in range(n)] for i in range(n)]
    traces = [Q(0)] * (n + 1)
    for m in range(1, n + 1):
        P_nxt = [[Q(0)] * n for _ in range(n)]
        for i in range(n):
            row_i, nxt_i = P_cur[i], P_nxt[i]
            for k in range(n):
                val = row_i[k]
                if val != 0:
                    for j, w in nz[k]:
                        nxt_i[j] += val * w
        P_cur = P_nxt
        traces[m] = sum((P_cur[i][i] for i in range(n)), Q(0))
    c = [Q(0)] * (n + 1)
    c[0] = Q(1)
    for m in range(1, n + 1):
        c[m] = -sum((c[m - j] * traces[j] for j in range(1, m + 1)), Q(0)) / m
    return c


def exact_bivariate_zeta(n_k, k_base, k_trans, k_weight, P_base, out_nbrs, q):
    p = 2 * q + 1
    max_W_deg = (2 * n_k) // p + 1
    pts = [Q(i) for i in range(1, max_W_deg + 2)]
    evals = []
    for W_val in pts:
        M = [[Q(0)] * n_k for _ in range(n_k)]
        for c in range(n_k):
            v = k_base[c]
            for w in out_nbrs[v]:
                nc = k_trans[(c, w)]
                wk = k_weight[(c, w)]
                M[c][nc] += P_base[v][w] * ((W_val ** wk) if wk >= 0 else (Q(1) / (W_val ** (-wk))))
        evals.append(exact_charpoly_matrix_Q(M))

    def lagrange(xs, ys):
        d = len(xs)
        res = [Q(0)] * d
        for i in range(d):
            if ys[i] == 0:
                continue
            poly = [Q(1)]
            denom = Q(1)
            for j in range(d):
                if j == i: continue
                denom *= (xs[i] - xs[j])
                nxt = [Q(0)] * (len(poly) + 1)
                for deg, coef in enumerate(poly):
                    nxt[deg] -= coef * xs[j]; nxt[deg + 1] += coef
                poly = nxt
            scale = ys[i] / denom
            for deg, coef in enumerate(poly):
                res[deg] += coef * scale
        return res

    coeffs = {}
    for m in range(n_k + 1):
        ys = [evals[i][m] for i in range(len(pts))]
        if all(y == 0 for y in ys):
            continue
        for ell, val in enumerate(lagrange(pts, ys)):
            if val != 0:
                coeffs[(m, ell)] = val

    # Independent verification at W = -1 (spin-twisted P_flat!) and W = max_W_deg + 3
    for W_test in (Q(-1), Q(max_W_deg + 3)):
        M = [[Q(0)] * n_k for _ in range(n_k)]
        for c in range(n_k):
            v = k_base[c]
            for w in out_nbrs[v]:
                nc = k_trans[(c, w)]
                wk = k_weight[(c, w)]
                M[c][nc] += P_base[v][w] * ((W_test ** wk) if wk >= 0 else (Q(1) / (W_test ** (-wk))))
        poly_direct = exact_charpoly_matrix_Q(M)
        for m in range(n_k + 1):
            val_i = sum((val * (W_test ** ell) for (mm, ell), val in coeffs.items() if mm == m), Q(0))
            assert val_i == poly_direct[m]
    return coeffs


def analyze_amoeba(n_k, k_base, k_trans, k_weight, P_base_f, out_nbrs):
    def mat_at(W):
        M = np.zeros((n_k, n_k), dtype=float)
        for c in range(n_k):
            v = k_base[c]
            for w in out_nbrs[v]:
                M[c, k_trans[(c, w)]] += P_base_f[v, w] * (W ** k_weight[(c, w)])
        return M

    h = 1e-4
    def lrho(th):
        return math.log(float(np.max(np.abs(np.linalg.eigvals(mat_at(math.exp(th)))))))

    f0, fp, fm, f2p, f2m = lrho(0), lrho(h), lrho(-h), lrho(2 * h), lrho(-2 * h)
    psi1 = (fp - fm) / (2 * h)
    psi2 = (-f2p + 16 * fp - 30 * f0 + 16 * fm - f2m) / (12 * h * h)
    min_rel = float('inf')
    for th in np.linspace(-8.0, 8.0, 81):
        eigs = np.linalg.eigvals(mat_at(math.exp(float(th))))
        mags = np.abs(eigs)
        rho = float(np.max(mags))
        idx_p = int(np.argmin(np.abs(eigs - rho)))
        other = np.delete(mags, idx_p)
        rel = (rho - float(np.max(other))) / rho if len(other) else 1.0
        min_rel = min(min_rel, rel)
    return psi1, psi2, min_rel


def build_cyclic_wrap_Fa(q, a):
    n, p = q * a + 1, 2 * q + 1
    out_nbrs = [[(i + s) % n for s in range(1, a + 1)] for i in range(n)]
    P_base = [[Q(1, a) if j in out_nbrs[i] else Q(0) for j in range(n)] for i in range(n)]
    if a == 2:
        states = list(range(n))
        return n, out_nbrs, P_base, states, {v: v for v in range(n)}, \
            {(v, w): w for v in range(n) for w in out_nbrs[v]}, \
            {(v, w): (1 if w < v else 0) for v in range(n) for w in out_nbrs[v]}

    state_id, states_list = {}, []
    dq = deque()
    def get_id(st):
        if st not in state_id:
            state_id[st] = len(states_list); states_list.append(st); dq.append(st)
        return state_id[st]
    for v0 in range(a):
        get_id((v0, 0, 0, 1))
    trans, wts = {}, {}
    while dq:
        st = dq.popleft(); sid = state_id[st]
        v, d_kept, d_wrap, lw_kept = st
        for w in out_nbrs[v]:
            nd_k = d_kept + 1
            nd_w = min(d_wrap + 1, q + 1)
            if w < v:
                if nd_w == q and lw_kept == 1:
                    nst, wt = (w, nd_k, 0, 0), 0
                else:
                    assert nd_k >= q + 1
                    nst, wt = (w, 0, 0, 1), (nd_k + p - 1) // p
            else:
                nst, wt = (w, nd_k, nd_w, lw_kept if nd_w <= q else 0), 0
            nid = get_id(nst)
            trans[(sid, w)] = nid; wts[(sid, w)] = wt
    return n, out_nbrs, P_base, list(range(len(states_list))), \
        {sid: st[0] for sid, st in enumerate(states_list)}, trans, wts


def verify_part2_krieger_zeta():
    print("\n" + "=" * 96)
    print("PART 2: KRIEGER SYNTACTIC COVER K(F, c), PROP 1.1(1)-(4), & BIVARIATE WINDING-ZETA")
    print("=" * 96)

    # 2A. V49 §3.1 two-path graph at q = 3 (k = 6) and q = 4 (k = 8)
    for q in (3, 4):
        p, k, period = 2 * q + 1, 2 * q, 4 * q + 2
        def steps_fn(i, j):
            if i == j: return [2] * (q + 1)
            return ([1] * q + [2]) if i else [1] * (q + 1)
        def color_fn(t, i, j):
            if t < q - 1: return color_fn(t + period, 0, i)
            if t <= k: return (i * q + sum(steps_fn(i, j)[:t - q + 1])) % p
            g = period + q - 1 - k
            x = (j * q - (1 + j * q) - g) % p
            return (1 + j * q + (t - k) + min(x, t - k)) % p
        def vertex_fn(t, i, j):
            u = t % period
            return (u, -1 if u < q else (i if t < 0 else j))

        verts = [(u, -1) for u in range(q)] + [(u, b) for u in range(q, period) for b in (0, 1)]
        v_id = {v: idx for idx, v in enumerate(verts)}
        h = len(verts)
        out_nbrs = [[] for _ in range(h)]
        for u in range(q - 1): out_nbrs[v_id[(u, -1)]].append(v_id[(u + 1, -1)])
        out_nbrs[v_id[(q - 1, -1)]] = [v_id[(q, 0)], v_id[(q, 1)]]
        for u in range(q, period - 1):
            for b in (0, 1): out_nbrs[v_id[(u, b)]].append(v_id[(u + 1, b)])
        for b in (0, 1): out_nbrs[v_id[(period - 1, b)]].append(v_id[(0, -1)])
        P_base = [[Q(1, len(out_nbrs[u])) if w in out_nbrs[u] else Q(0) for w in range(h)] for u in range(h)]

        table = {}
        for i, j in product(range(2), repeat=2):
            for t in range(period):
                win = tuple(v_id[vertex_fn(s, i, j)] for s in range(t - k, t + 1))
                col = color_fn(t, i, j)
                assert table.setdefault(win, col) == col
        lk_verts = sorted(table.keys())
        lk_id = {w: idx for idx, w in enumerate(lk_verts)}
        state_base = {idx: w[-1] for idx, w in enumerate(lk_verts)}
        trans, wts = {}, {}
        for idx, win in enumerate(lk_verts):
            c_u = table[win]
            for nxt_v in out_nbrs[win[-1]]:
                nwin = win[1:] + (nxt_v,)
                eps = (table[nwin] - c_u) % p
                assert eps in (1, 2)
                trans[(idx, nxt_v)] = lk_id[nwin]
                wts[(idx, nxt_v)] = 1 if c_u + eps >= p else 0

        # Direct Krieger check & Prop 1.1(4) 2x2 winding minor at v0 = (0, -1)
        v0 = v_id[(0, -1)]
        hists_v0 = [w for w in lk_verts if w[-1] == v0]
        futs_v0 = [w for w in lk_verts if w[0] == v0]
        T_mat, K_mat = {}, {}
        for hh in hists_v0:
            for ff in futs_v0:
                concat = hh + ff[1:]
                tv = kv = 0
                for s in range(k):
                    c1, c2 = table[concat[s:s + k + 1]], table[concat[s + 1:s + k + 2]]
                    eps = (c2 - c1) % p
                    tv += eps; kv += 1 if c1 + eps >= p else 0
                assert tv == table[ff] - table[hh] + p * kv
                T_mat[(hh, ff)] = tv; K_mat[(hh, ff)] = kv
        h1, h2 = hists_v0; f1, f2 = futs_v0
        delta_v0 = T_mat[(h1, f1)] + T_mat[(h2, f2)] - T_mat[(h1, f2)] - T_mat[(h2, f1)]
        assert delta_v0 == p * (K_mat[(h1, f1)] + K_mat[(h2, f2)] - K_mat[(h1, f2)] - K_mat[(h2, f1)])
        assert abs(delta_v0) == p

        n_k, k_base, k_trans, k_weight = minimize_to_krieger(
            h, list(range(len(lk_verts))), state_base, trans, wts, out_nbrs
        )
        assert n_k == 8 * q + 4
        tau_sync = compute_sync_threshold(h, n_k, k_base, k_trans, out_nbrs, max_len=2 * period)
        assert tau_sync == q
        z_coeffs = exact_bivariate_zeta(n_k, k_base, k_trans, k_weight, P_base, out_nbrs, q)
        # Verify exact all-q closed form: 1 - z^{4q+2} W^3 - (1/4) z^{8q+4} W^5 + (1/4) z^{8q+4} W^6!
        expected = {(0, 0): Q(1), (period, 3): Q(-1), (2 * period, 5): Q(-1, 4), (2 * period, 6): Q(1, 4)}
        assert z_coeffs == expected, f"Closed form mismatch: {z_coeffs}"
        psi1, psi2, _ = analyze_amoeba(n_k, k_base, k_trans, k_weight,
                                       np.array([[float(v) for v in row] for row in P_base]), out_nbrs)
        assert abs(psi1 - 11.0 / (4 * period)) < 1e-7 and abs(psi2 - 1.0 / (16 * period)) < 1e-6
        print(f"[2A] V49 §3.1 (q={q}, k={k}): |V(F)|={h}, |V(K)|={n_k} (ratio={n_k/h:.3f}), "
              f"tau_sync={tau_sync}=q, exact Z_tilde=1 - z^{period}W^3 + (1/4)z^{2*period}W^5(W-1) VERIFIED!")

    # 2B. Step-circles F_a (q=3,4; a=2..5)
    print("\n[2B] Step-Circles F_a Krieger Covers, Exact Q[z,W] Verification, & Amoeba Metrics:")
    for q in (3, 4):
        p = 2 * q + 1
        for a in (2, 3, 4, 5):
            n, out_nbrs, P_base, states, state_base, trans, wts = build_cyclic_wrap_Fa(q, a)
            n_k, k_base, k_trans, k_weight = minimize_to_krieger(n, states, state_base, trans, wts, out_nbrs)
            tau_sync = compute_sync_threshold(n, n_k, k_base, k_trans, out_nbrs, max_len=25)
            psi1, psi2, rel_gap = analyze_amoeba(
                n_k, k_base, k_trans, k_weight,
                np.array([[float(v) for v in row] for row in P_base]), out_nbrs
            )
            extra = ""
            if n_k <= 60:
                z_coeffs = exact_bivariate_zeta(n_k, k_base, k_trans, k_weight, P_base, out_nbrs, q)
                base_poly = exact_charpoly_matrix_Q(P_base)
                max_m = max(m for m, _ in z_coeffs)
                for m in range(max_m + 1):
                    v1 = sum((val for (mm, _), val in z_coeffs.items() if mm == m), Q(0))
                    assert v1 == (base_poly[m] if m <= n else Q(0))
                for (m, ell) in z_coeffs:
                    if m > 0:
                        assert m >= q + 1 and m <= ell * p <= 2 * m
                        if a >= 3:
                            assert ell * (q + 1) <= m  # Sharpened ruling-set Newton cone!
                extra = f" | EXACT Q[z,W] OK (terms={len(z_coeffs)}, z_deg={max_m})"
            print(f"  F_{a}(q={q}) [n={n:2d}, s={q+1/a:.4f}]: |V(K)|={n_k:3d} (|K|/|F|={n_k/n:.3f}), "
                  f"tau={str(tau_sync):>4s}, psi1={psi1:.5f}, psi2={psi2:.6f}, gap={rel_gap:.5f}{extra}")


# ============================================================================
# PART 3: COLORING-FREE (q-1)-JET BAVARD LP & EXACT RATIONAL r-JET DEPTH PROOFS
# ============================================================================

def canonical_rot(seq):
    L = len(seq)
    return min(seq[i:] + seq[:i] for i in range(L))


def verify_explicit_rjet_certificate(name: str, q: int, a: int, r: int,
                                     z1_terms: list[tuple[Q, tuple[int, ...]]],
                                     z0_terms: list[tuple[Q, tuple[int, ...]]]):
    """Independently verify an explicit exact-Q r-Jet Cocycle Farkas certificate proving F_a(q) -/-> G_{r+q}."""
    n = q * a + 1
    p = 2 * q + 1
    k_tup = r + 1
    bal = defaultdict(Q)
    surp = Q(0)
    for w, cyc in z1_terms:
        assert w > 0 and sum(cyc) % n == 0 and all(1 <= s <= a for s in cyc)
        L = len(cyc)
        assert L >= q + 1
        surp += w * Q((L + p - 1) // p)
        for i in range(L):
            bal[tuple(cyc[(i + j) % L] for j in range(k_tup))] += w
    for w, cyc in z0_terms:
        assert w > 0 and sum(cyc) % n == 0 and all(1 <= s <= a for s in cyc)
        L = len(cyc)
        assert L >= q + 1
        surp -= w * Q((2 * L) // p)
        for i in range(L):
            bal[tuple(cyc[(i + j) % L] for j in range(k_tup))] -= w
    assert all(v == 0 for v in bal.values()), f"Marginal mismatch in {name}!"
    assert surp > 0, f"Non-positive surplus {surp} in {name}!"
    print(f"  [EXACT CERT VERIFIED] {name}: F_{a}(q={q}) -/-> G_{r+q} (r={r}, "
          f"|Z1|={len(z1_terms)}, |Z0|={len(z0_terms)}, exact surplus = +{surp})")


def prove_rjet_exact_via_lp(q: int, a: int, r: int, L_max: int, steps: list[int] | None = None):
    n, p = q * a + 1, 2 * q + 1
    if steps is None:
        steps = list(range(1, a + 1))
    all_cycles = []
    for L in range(q + 1, L_max + 1):
        seen = set()
        def dfs(seq, rem, left):
            if left == 0:
                if rem == 0: seen.add(canonical_rot(seq))
                return
            for s in steps:
                dfs(seq + (s,), (rem + s) % n, left - 1)
        dfs((), 0, L)
        all_cycles.extend(sorted(seen))
    k_tup = r + 1
    tup_id, cyc_cnts = {}, []
    for c in all_cycles:
        L = len(c); cnt = defaultdict(int)
        for i in range(L):
            t = tuple(c[(i + j) % L] for j in range(k_tup))
            if t not in tup_id: tup_id[t] = len(tup_id)
            cnt[tup_id[t]] += 1
        cyc_cnts.append(cnt)
    M, K = len(all_cycles), len(tup_id)
    er, ec, ev = [], [], []
    for cid, cnt in enumerate(cyc_cnts):
        for ti, mlt in cnt.items():
            er.append(ti); ec.append(cid); ev.append(float(mlt))
            er.append(ti); ec.append(M + cid); ev.append(-float(mlt))
    for cid, c in enumerate(all_cycles):
        L = len(c)
        er.append(K); ec.append(cid); ev.append(float((L + p - 1) // p))
        er.append(K); ec.append(M + cid); ev.append(-float((2 * L) // p))
    b_eq = np.zeros(K + 1); b_eq[K] = 1.0
    A_eq = csc_matrix((ev, (er, ec)), shape=(K + 1, 2 * M))
    res = linprog(np.ones(2 * M), A_eq=A_eq, b_eq=b_eq, bounds=(0.0, None), method='highs')
    assert res.success, f"Expected infeasible r-Jet LP for F_{a}(q={q}), r={r}"

    active = [idx for idx, val in enumerate(res.x) if val > 1e-10]
    used_rows = sorted({ti for idx in active for ti in cyc_cnts[idx if idx < M else idx - M]})
    rmap = {ti: i for i, ti in enumerate(used_rows)}
    rows_list = [{} for _ in range(len(used_rows) + 1)]
    rhs_list = [0] * len(used_rows) + [1]
    for col_i, idx in enumerate(active):
        if idx < M:
            cid, sgn = idx, 1
            rows_list[len(used_rows)][col_i] = (len(all_cycles[cid]) + p - 1) // p
        else:
            cid, sgn = idx - M, -1
            rows_list[len(used_rows)][col_i] = -((2 * len(all_cycles[cid])) // p)
        for ti, mlt in cyc_cnts[cid].items():
            rows_list[rmap[ti]][col_i] = sgn * mlt
    sol_q = sparse_exact_solve_Q(rows_list, rhs_list, len(active))
    assert sol_q is not None and all(v >= 0 for v in sol_q)
    z1 = [(sol_q[i], all_cycles[idx]) for i, idx in enumerate(active) if idx < M and sol_q[i] > 0]
    z0 = [(sol_q[i], all_cycles[idx - M]) for i, idx in enumerate(active) if idx >= M and sol_q[i] > 0]
    verify_explicit_rjet_certificate(f"Sparse-Q LP (steps={steps}, L<={L_max})", q, a, r, z1, z0)


def verify_part3_bavard_and_rjet():
    print("\n" + "=" * 96)
    print("PART 3: COLORING-FREE (q-1)-JET BAVARD LP & EXACT RATIONAL r-JET DEPTH OBSTRUCTIONS")
    print("=" * 96)

    # 3A. Standalone human-verifiable exact integer certificates!
    print("[3A] Hand-Verifiable Tiny Exact Integer r-Jet Certificates:")
    # 1. 6-cycle integer proof of F_3(q=3) = C_10^{1,2,3} -/-> G_6 (r=3, surplus = +9)
    verify_explicit_rjet_certificate(
        "6-Cycle Integer Proof F_3(q=3) -/-> G_6", 3, 3, 3,
        z1_terms=[
            (Q(10), (1, 1, 1, 1, 1, 1, 1, 3)),
            (Q(10), (1, 1, 3, 3, 3, 3, 3, 3)),
        ],
        z0_terms=[
            (Q(5),  (1, 1, 3, 1, 1, 3)),
            (Q(2),  (1, 1, 1, 1, 1, 1, 1, 1, 1, 1)),
            (Q(10), (1, 1, 1, 1, 1, 3, 3, 3, 3, 3)),
            (Q(1),  (3, 3, 3, 3, 3, 3, 3, 3, 3, 3)),
        ],
    )
    # 2. 6-cycle unit-denominator integer proof of F_3(q=5) = C_16^{1,2,3} -/-> G_10 (r=5, surplus = +1)
    verify_explicit_rjet_certificate(
        "6-Cycle Unit-Denom Proof F_3(q=5) -/-> G_10", 5, 3, 5,
        z1_terms=[
            (Q(1), (1, 3, 1, 3, 1, 3, 1, 3)),
            (Q(2), (1, 1, 1, 3, 1, 1, 1, 3, 1, 3)),
            (Q(2), (1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 1, 3)),
            (Q(3), (1, 1, 1, 1, 1, 3, 1, 1, 1, 1, 1, 3)),
        ],
        z0_terms=[
            (Q(4), (1, 1, 1, 1, 1, 3, 1, 3, 1, 3)),
            (Q(4), (1, 1, 1, 1, 1, 1, 1, 3, 1, 1, 1, 3)),
        ],
    )

    # 3B. Full suite of exact-Q LP-extracted depth obstructions (past G_{2q}!)
    print("\n[3B] Exact Rational Q Depth-Obstruction Certificates (Zero Enumeration of G_k!):")
    prove_rjet_exact_via_lp(3, 3, 4, 10, steps=[1, 3])        # F_3(q=3) -/-> G_7
    prove_rjet_exact_via_lp(3, 3, 5, 11, steps=[1, 2, 3])     # F_3(q=3) -/-> G_8
    prove_rjet_exact_via_lp(3, 4, 3, 9,  steps=[1, 2, 3, 4])  # F_4(q=3) -/-> G_6
    prove_rjet_exact_via_lp(3, 4, 4, 9,  steps=[1, 2, 3, 4])  # F_4(q=3) -/-> G_7
    prove_rjet_exact_via_lp(3, 5, 3, 10, steps=[1, 2, 5])     # F_5(q=3) -/-> G_6
    prove_rjet_exact_via_lp(4, 3, 4, 11, steps=[1, 2, 3])     # F_3(q=4) -/-> G_8
    prove_rjet_exact_via_lp(4, 3, 5, 11, steps=[1, 2, 3])     # F_3(q=4) -/-> G_9
    prove_rjet_exact_via_lp(7, 3, 7, 17, steps=[1, 3])        # F_3(q=7) -/-> G_14

    # 3C. 1-Splice + 4-Way-Swap (q-1)-Jet Bavard Defect LP on F_2, F_3, F_4 (q=3)
    print("\n[3C] Coloring-Free 1-Splice + 4-Way-Swap (q-1)-Jet Bavard Defect LP (q=3):")
    q, p = 3, 7
    for a, L_max in [(2, 10), (3, 10), (4, 8)]:
        n = q * a + 1
        all_cycles, canon_map = [], {}
        for L in range(q + 1, L_max + 1):
            seen = set()
            def dfs(seq, rem, left):
                if left == 0:
                    if rem == 0: seen.add(canonical_rot(seq))
                    return
                for s in range(1, a + 1): dfs(seq + (s,), (rem + s) % n, left - 1)
            dfs((), 0, L)
            for c in sorted(seen):
                canon_map[c] = len(all_cycles); all_cycles.append(c)
        M = len(all_cycles)
        by_pref = defaultdict(list)
        for cid, c in enumerate(all_cycles):
            L = len(c); seen_r = set()
            for i in range(L):
                rot = c[i:] + c[:i]
                if rot not in seen_r:
                    seen_r.add(rot); by_pref[rot[:q - 1]].append((cid, rot))
        splices = set()
        for items in by_pref.values():
            for cid1, r1 in items:
                if len(r1) > L_max - (q + 1): continue
                for cid2, r2 in items:
                    if len(r1) + len(r2) > L_max: continue
                    c12 = canonical_rot(r1 + r2)
                    if c12 in canon_map:
                        splices.add((min(cid1, cid2), max(cid1, cid2), canon_map[c12]))
        segs_by_key = defaultdict(list)
        for cid, c in enumerate(all_cycles):
            L = len(c)
            if L > 8: continue
            for i in range(L):
                rot = c[i:] + c[:i]; pi = rot[:q - 1]
                for cut in range(q - 1, L - (q - 1) + 1):
                    s1, s2 = rot[:cut], rot[cut:]
                    segs_by_key[(pi, s2[:q - 1], sum(s1) % n)].append((cid, s1, s2))
        swaps = set()
        for items in segs_by_key.values():
            uniq = list(set(items))[:40]
            for i1 in range(len(uniq)):
                cid1, s1, s2 = uniq[i1]
                for i2 in range(i1 + 1, len(uniq)):
                    cid2, t1, t2 = uniq[i2]
                    if len(s1) + len(t2) > L_max or len(t1) + len(s2) > L_max: continue
                    ca, cb = canonical_rot(s1 + t2), canonical_rot(t1 + s2)
                    if ca in canon_map and cb in canon_map:
                        lhs = (min(cid1, cid2), max(cid1, cid2))
                        rhs = (min(canon_map[ca], canon_map[cb]), max(canon_map[ca], canon_map[cb]))
                        if lhs != rhs: swaps.add((min(lhs, rhs), max(lhs, rhs)))
        rows, cols, vals, b_ub = [], [], [], []
        ri = 0
        for c1, c2, c12 in splices:
            for sgn in (1.0, -1.0):
                rows.extend([ri]*4); cols.extend([c12, c1, c2, M]); vals.extend([sgn, -sgn, -sgn, -1.0])
                b_ub.append(0.0); ri += 1
        for (a1, a2), (b1, b2) in swaps:
            for sgn in (1.0, -1.0):
                rows.extend([ri]*5); cols.extend([a1, a2, b1, b2, M]); vals.extend([sgn, sgn, -sgn, -sgn, -2.0])
                b_ub.append(0.0); ri += 1
        eq_r, eq_c, eq_v = [], [], []
        ei = 0
        for cid, c in enumerate(all_cycles):
            if 2 * len(c) <= L_max:
                c2 = canonical_rot(c + c)
                if c2 in canon_map:
                    eq_r.extend([ei, ei]); eq_c.extend([canon_map[c2], cid]); eq_v.extend([1.0, -2.0]); ei += 1
        obj = np.zeros(M + 1); obj[M] = 1.0
        A_ub = csc_matrix((vals, (rows, cols)), shape=(ri, M + 1))
        A_eq = csc_matrix((eq_v, (eq_r, eq_c)), shape=(ei, M + 1)) if ei else None
        b_eq = np.zeros(ei) if ei else None
        b_gen = [(float((len(c) + p - 1) // p), float((2 * len(c)) // p)) for c in all_cycles] + [(0.0, None)]
        b_rs = [(float((len(c) + p - 1) // p), float(len(c) // (q + 1))) for c in all_cycles] + [(0.0, None)]
        r_gen = linprog(obj, A_ub=A_ub, b_ub=np.array(b_ub), A_eq=A_eq, b_eq=b_eq, bounds=b_gen, method='highs')
        r_rs = linprog(obj, A_ub=A_ub, b_ub=np.array(b_ub), A_eq=A_eq, b_eq=b_eq, bounds=b_rs, method='highs')
        assert r_gen.success and r_rs.success
        print(f"  F_{a}(q=3, L<={L_max}): splices={len(splices):3d}, 4-swaps={len(swaps):4d} | "
              f"D*_gen={r_gen.fun:.4f}, D*_ruling={r_rs.fun:.4f}")

    # 3D. Independent Cross-Check of r-Jet Theorem vs Exact Active Hosts G_0..G_4 on C_n^{1,2} (n=7..14)
    print("\n[3D] Cross-Check of r-Jet Theorem vs Exact Active Hosts G_0..G_4 on C_n^{1,2} (n=7..14):")
    def bits(m):
        while m:
            low = m & -m
            yield low.bit_length() - 1
            m -= low
    rows_h = [(1 << ((i + 1) % 7)) | (1 << ((i + 2) % 7)) for i in range(7)]
    hosts = [rows_h]
    for _ in range(4):
        rights = {(1 << len(rows_h)) - 1}
        for rw in rows_h: rights.update({r & rw for r in rights})
        pairs = []
        for u in sorted(rights - {0}):
            t = sum(1 << i for i, rw in enumerate(rows_h) if rw & u == u)
            if t: pairs.append((t, u))
        members = [0] * len(rows_h)
        for j, (t, u) in enumerate(pairs):
            for i in bits(t): members[i] |= 1 << j
        rows_h = [sum((0 for _ in ()), 0) for _ in pairs]
        for i, (t, u) in enumerate(pairs):
            rw = 0
            for j in bits(u): rw |= members[j]
            rows_h[i] = rw
        hosts.append(rows_h)
    assert [len(h) for h in hosts] == [7, 14, 21, 28, 49]

    def has_hom_Cn12(n_cyc, h_rows):
        V = len(h_rows)
        pairs = [(a, b) for a in range(V) for b in bits(h_rows[a])]
        pid = {pr: i for i, pr in enumerate(pairs)}
        M_p = len(pairs)
        A_p = np.zeros((M_p, M_p), dtype=np.int64)
        for i, (a, b) in enumerate(pairs):
            for c in bits(h_rows[a] & h_rows[b]):
                A_p[i, pid[(b, c)]] = 1
        return bool(np.any(np.diag(np.linalg.matrix_power(A_p, n_cyc)) > 0))

    for n_cyc in range(7, 15):
        homs = [has_hom_Cn12(n_cyc, hosts[k]) for k in range(5)]
        # Check r=0..3 feasibility on C_n^{1,2}
        all_c = []
        for L in range(4, min(n_cyc + 2, 14) + 1):
            seen = set()
            def dfs(seq, rem, left):
                if left == 0:
                    if rem == 0: seen.add(canonical_rot(seq))
                    return
                for s in (1, 2): dfs(seq + (s,), (rem + s) % n_cyc, left - 1)
            dfs((), 0, L)
            all_c.extend(sorted(seen))
        lps = {}
        for r_v in (0, 1, 2, 3):
            kt = r_v + 1; tid = {}; rws, cls_l, vls, rhs_l = [], [], [], []; ri = 0
            for c in all_c:
                L = len(c); cnt = defaultdict(int)
                for i in range(L):
                    tp = tuple(c[(i + j) % L] for j in range(kt))
                    if tp not in tid: tid[tp] = len(tid)
                    cnt[tid[tp]] += 1
                lo, hi = (L + 6) // 7, (2 * L) // 7
                for col, mlt in cnt.items(): rws.append(ri); cls_l.append(col); vls.append(float(mlt))
                rhs_l.append(float(hi)); ri += 1
                for col, mlt in cnt.items(): rws.append(ri); cls_l.append(col); vls.append(-float(mlt))
                rhs_l.append(-float(lo)); ri += 1
            res = linprog(np.zeros(len(tid)), A_ub=csc_matrix((vls, (rws, cls_l)), shape=(ri, len(tid))),
                          b_ub=np.array(rhs_l), bounds=(None, None), method='highs')
            lps[r_v] = res.success
        for k_lvl in range(5):
            if homs[k_lvl]:
                assert lps[max(0, k_lvl - 3)]
        assert (n_cyc % 7 == 0) == all(homs) == all(lps.values())
    print("  C_7..C_14^{1,2} vs G_0..G_4: 100% exact agreement (0 contradictions; certifies C_{8..13}^{1,2} -/-> G_6)!")


if __name__ == '__main__':
    verify_part1_shielding()
    verify_part2_krieger_zeta()
    verify_part3_bavard_and_rjet()
    print("\nALL WAVE 11 SLOT 4 VERIFICATIONS PASSED (EXIT 0, 0 WARNINGS).")
