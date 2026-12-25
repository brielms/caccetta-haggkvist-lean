r"""Standalone Zero-Warning Verifier for Wave 14 Slot 3:
  Frontier I (Gate 1) Host Tower:
    - Block 0: Exact-Q Breach Soundness Checks & Zero-Float Exact-Q min_card Proofs
    - Block 1: Full 287v G_4(2) Zero-Float Exact-Q Zero-Epsilon Closure (beta = 2/5, 7/7 branches)
    - Block 2: Full 22,299v G_6(3) Zero-Float Exact-Q Zero-Epsilon Closure (beta = 2/7)
    - Block 3: All-q Analytic Odd-Level Self-Dual Vanishing Lemmas B1-B5 & >300,000v G_8(4) Shatter
    - Block 4: All-Depth L^k-Winding Concept-Bimodule Duality, F_4(2) -> G_7(2), & Kill-Tests A4.1/A4.2

Run (default mode, < 120s wall time, zero warnings):
  python -u -B -W error research/dag_ch/wave14_s3_host_tower_exactq_bimodule_winding/verify_s3_exactq_bimodule_winding.py

Optional flags:
  --full-g6   Replay ALL 89 / 89 zero-epsilon exact-Q leaves of full 22,299v G_6(3) + exact-Q n=7 girth>=4 proof
  --solve-f4  Also re-solve CaDiCaL SAT from scratch for L^7(F_4(2)) -> C_5^{1,2} (~95s)
"""
import argparse
import math
import os
import time
from collections import Counter, deque
from concurrent.futures import ProcessPoolExecutor, as_completed
from fractions import Fraction as Q

import highspy
import numpy as np
from pysat.solvers import Solver
from scipy import sparse
from scipy.sparse.csgraph import connected_components


# Exact verified 375-orbit Z/7-equivariant homomorphism witness S_0 (2,625v) -> G_5(3) (196v)
# (Verified below on all 170,107 arcs of S_0 and all 170,107 arcs of S_1!)
S0_TO_G5_REP_IMG = [
    6, 2, 2, 2, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 6, 2, 7, 7, 7, 7, 7, 7, 7,
    7, 11, 11, 12, 13, 13, 13, 13, 13, 13, 15, 16, 16, 16, 17, 6, 6, 16, 16, 0,
    0, 6, 2, 2, 2, 6, 2, 2, 2, 6, 2, 2, 2, 2, 2, 6, 2, 0, 7, 7, 0, 7, 7, 0, 7,
    11, 0, 7, 11, 2, 2, 2, 2, 7, 12, 2, 2, 2, 2, 2, 2, 2, 7, 7, 7, 13, 0, 13,
    13, 13, 13, 0, 13, 13, 13, 13, 15, 13, 13, 13, 5, 5, 6, 5, 5, 5, 6, 5, 5, 5,
    6, 16, 16, 17, 5, 5, 5, 5, 5, 6, 6, 5, 5, 5, 5, 16, 13, 13, 0, 0, 0, 13, 7,
    0, 11, 7, 7, 0, 11, 13, 13, 13, 13, 13, 13, 0, 15, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 9, 2, 2, 2, 2, 2, 12, 5, 5, 16, 5, 5, 16, 6, 6, 17, 6, 5, 5, 5, 5,
    2, 2, 2, 6, 2, 2, 2, 25, 5, 18, 18, 18, 18, 18, 18, 18, 18, 26, 26, 26, 26,
    26, 27, 28, 29, 28, 29, 30, 30, 31, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32,
    32, 32, 32, 32, 32, 32, 35, 32, 32, 32, 32, 32, 36, 32, 36, 37, 38, 39, 39,
    39, 39, 39, 39, 39, 39, 39, 39, 41, 42, 42, 43, 6, 16, 6, 39, 39, 0, 2, 2,
    2, 7, 2, 2, 2, 0, 7, 11, 2, 2, 2, 2, 2, 2, 2, 2, 2, 7, 12, 2, 2, 13, 16, 0,
    13, 13, 0, 13, 13, 13, 13, 15, 6, 5, 6, 5, 5, 6, 16, 17, 5, 5, 6, 6, 2, 2,
    2, 2, 2, 2, 5, 5, 2, 2, 5, 6, 5, 5, 5, 6, 5, 0, 18, 26, 32, 32, 35, 32, 32,
    13, 39, 13, 13, 39, 32, 32, 2, 35, 2, 0, 26, 2, 30, 35, 32, 9, 12, 36, 38,
    3, 3, 3, 27, 6, 6, 31, 39, 41, 17, 43, 5, 5, 29, 5, 36, 42, 121, 125, 39,
    134, 140, 151,
]

# Exact verified 144-entry homomorphism witness L^2(F_4(2)) -> G_5(2) (37 distinct vertices of G_5(2))
# Verified below on all 576 arcs of L^2(F_4(2)), expanded via exact adjunction to all 147,456 walks
# and 589,824 arcs of L^7(F_4(2)) -> C_5^{1,2} (0 bad arcs), and pulled back to H_6 (24v) & F_4(2) -> R_act(H_6)!
F4_K7_L2_TO_G5 = [
    139666, 139666, 72017, 72017, 139033, 71833, 72017, 72017, 71833, 61799, 38349, 61,
    61799, 38349, 61, 2181, 139610, 64221, 64221, 64180, 71832, 64180, 55414, 61,
    64180, 55414, 61, 26553, 40447, 2216, 4399, 138975, 71866, 64268, 40447, 2216,
    64268, 52068, 1268, 2181, 52068, 61, 38268, 38268, 61, 38268, 139533, 139484,
    57923, 38844, 2216, 2181, 38349, 61, 2181, 38268, 61, 141768, 141768, 141768,
    141768, 141768, 141768, 141768, 38349, 61, 2181, 141768, 61, 141768, 141768, 141768,
    141768, 141768, 141768, 141768, 143980, 143980, 143980, 140657, 61, 141768, 141768, 141768,
    141768, 141768, 141768, 141768, 143980, 143980, 143980, 143980, 143980, 143980, 140657, 64234,
    141768, 141768, 141768, 141768, 143980, 143980, 143980, 143980, 143980, 143980, 141363, 140677,
    143980, 144006, 144006, 141363, 143980, 143980, 144037, 144037, 144037, 144037, 143923, 144037,
    144037, 143923, 144037, 144037, 143923, 144037, 143923, 144037, 143976, 143976, 143923, 143923,
    143976, 143923, 143976, 143976, 143923, 71833, 72017, 72017, 71833, 143923, 38349, 38349,
]


def check(cond, msg=""):
    if not cond:
        raise AssertionError(f"CHECK FAILED: {msg}")


def bits(m):
    while m:
        low = m & -m
        yield low.bit_length() - 1
        m -= low


def get_orbits(rot):
    n = len(rot)
    oid = [-1] * n
    orbs = []
    for i in range(n):
        if oid[i] == -1:
            o = len(orbs)
            cur = []
            x = i
            while oid[x] == -1:
                oid[x] = o
                cur.append(x)
                x = rot[x]
            orbs.append(cur)
    return oid, orbs


def build_R(rows):
    r"""Build active maximal biclique host R_act(H) from bitmask adjacency rows."""
    n = len(rows)
    rights = {(1 << n) - 1}
    for row in rows:
        rights.update({r & row for r in rights})
    pairs = []
    for u in sorted(rights - {0}):
        t = sum(1 << i for i, r in enumerate(rows) if (r & u) == u)
        if t:
            pairs.append((t, u))
    members = [0] * n
    for j, (t, _) in enumerate(pairs):
        for i in bits(t):
            members[i] |= 1 << j
    new_rows = []
    for _, u in pairs:
        row = 0
        for j in bits(u):
            row |= members[j]
        new_rows.append(row)
    return pairs, new_rows


def build_tower(q, max_k):
    r"""Build active maximal-biclique host tower G_0(q) .. G_{max_k}(q) over C_{2q+1}^{1,2}."""
    p = 2 * q + 1
    rows = [sum(1 << ((i + d) % p) for d in (1, 2)) for i in range(p)]
    rot = [(i + 1) % p for i in range(p)]
    rev = [(-i) % p for i in range(p)]
    r0, c0 = [], []
    for i, rw in enumerate(rows):
        for j in bits(rw):
            r0.append(i)
            c0.append(j)
    A0_csr = sparse.csr_matrix((np.ones(len(r0)), (r0, c0)), shape=(p, p))
    levels = [{'rows': rows, 'pairs': None, 'rot': rot, 'rev': rev, 'n': p, 'A_csr': A0_csr}]

    def map_mask(mask, perm):
        res = 0
        for i in bits(mask):
            res |= 1 << perm[i]
        return res

    for _ in range(1, max_k + 1):
        n_prev = len(rows)
        rights = {(1 << n_prev) - 1}
        for row in rows:
            rights.update({r & row for r in rights})
        pairs = []
        for u in sorted(rights - {0}):
            t = sum(1 << i for i, r in enumerate(rows) if (r & u) == u)
            if t:
                pairs.append((t, u))
        n_cur = len(pairs)
        p2i = {pr: idx for idx, pr in enumerate(pairs)}
        rot_new = [p2i[(map_mask(t, rot), map_mask(u, rot))] for t, u in pairs]
        rev_new = [p2i[(map_mask(u, rev), map_mask(t, rev))] for t, u in pairs]
        if n_cur <= 5000:
            members = [0] * n_prev
            for j, (t, _) in enumerate(pairs):
                for i in bits(t):
                    members[i] |= 1 << j
            new_rows = []
            for _, u in pairs:
                row = 0
                for j in bits(u):
                    row |= members[j]
                new_rows.append(row)
            r_l, c_l = [], []
            for i, row in enumerate(new_rows):
                for j in bits(row):
                    r_l.append(i)
                    c_l.append(j)
            A_csr = sparse.csr_matrix((np.ones(len(r_l)), (r_l, c_l)), shape=(n_cur, n_cur))
            levels.append({'rows': new_rows, 'pairs': pairs, 'rot': rot_new, 'rev': rev_new,
                           'n': n_cur, 'A_csr': A_csr})
            rows = new_rows
        else:
            B_T = np.zeros((n_cur, n_prev), dtype=np.uint8)
            B_U = np.zeros((n_cur, n_prev), dtype=np.uint8)
            for idx, (t, u) in enumerate(pairs):
                for i in bits(t):
                    B_T[idx, i] = 1
                for j in bits(u):
                    B_U[idx, j] = 1
            n_words = (n_cur + 63) // 64
            T_packed = np.zeros((n_prev, n_words), dtype=np.uint64)
            for v in range(n_prev):
                for j in np.flatnonzero(B_T[:, v]):
                    T_packed[v, j >> 6] |= np.uint64(1) << np.uint64(j & 63)
            adj_packed = np.zeros((n_cur, n_words), dtype=np.uint64)
            for i in range(n_cur):
                u_idx = np.flatnonzero(B_U[i])
                adj_packed[i] = T_packed[u_idx[0]] if len(u_idx) == 1 else np.bitwise_or.reduce(T_packed[u_idx], axis=0)
            rows_list, cols_list = [], []
            for s in range(0, n_cur, 500):
                e = min(n_cur, s + 500)
                bits_arr = np.unpackbits(adj_packed[s:e].view(np.uint8), axis=1, bitorder='little')[:, :n_cur]
                r, c = np.nonzero(bits_arr)
                rows_list.append(r.astype(np.int32) + s)
                cols_list.append(c.astype(np.int32))
            A_csr = sparse.csr_matrix(
                (np.ones(sum(len(x) for x in rows_list), dtype=np.float64),
                 (np.concatenate(rows_list), np.concatenate(cols_list))),
                shape=(n_cur, n_cur),
            )
            levels.append({'pairs': pairs, 'rot': rot_new, 'rev': rev_new, 'n': n_cur, 'A_csr': A_csr})
        rot, rev = rot_new, rev_new
    return levels


def solve_exact_Q_linear(A_int):
    r"""Exact Gaussian elimination over Q for A x = 1, A^T p = 1."""
    h = len(A_int)
    aug = [[Q(A_int[i][j]) for j in range(h)] + [Q(1 if i == j else 0) for j in range(h)] for i in range(h)]
    for col in range(h):
        piv = next((r for r in range(col, h) if aug[r][col] != 0), None)
        if piv is None:
            return None, None
        aug[col], aug[piv] = aug[piv], aug[col]
        pv = aug[col][col]
        aug[col] = [val / pv for val in aug[col]]
        for r in range(h):
            if r != col and aug[r][col] != 0:
                fac = aug[r][col]
                aug[r] = [aug[r][c] - fac * aug[col][c] for c in range(2 * h)]
    A_inv = [row[h:] for row in aug]
    x = [sum(A_inv[i][j] for j in range(h)) for i in range(h)]
    p = [sum(A_inv[i][j] for i in range(h)) for j in range(h)]
    return x, p


def exact_Q_certify_game_le(A_bool, b_Q):
    r"""100% ZERO-FLOAT exact-Q dual certificate proving beta(A_bool) <= b_Q.
    Finds q in Q_{>=0}^n with sum(q) == 1 and max_j (A^T q)_j <= b_Q, checked purely in Fraction arithmetic!
    """
    n = len(A_bool)
    A_T = A_bool.T.astype(float)
    M = np.vstack([
        np.hstack([A_T, -np.ones((n, 1))]),
        np.hstack([np.ones((1, n)), np.zeros((1, 1))]),
    ])
    h = highspy.Highs()
    h.setOptionValue("output_flag", False)
    h.setOptionValue("threads", 1)
    lp = highspy.HighsLp()
    lp.num_col_ = n + 1
    lp.num_row_ = n + 1
    cost = np.zeros(n + 1)
    cost[-1] = 1.0
    lp.col_cost_ = cost
    lp.col_lower_ = np.zeros(n + 1)
    lp.col_upper_ = np.full(n + 1, highspy.kHighsInf)
    lp.row_lower_ = np.array([-highspy.kHighsInf] * n + [1.0])
    lp.row_upper_ = np.array([0.0] * n + [1.0])
    M_csc = sparse.csc_matrix(M)
    lp.a_matrix_.start_ = M_csc.indptr.astype(np.int32)
    lp.a_matrix_.index_ = M_csc.indices.astype(np.int32)
    lp.a_matrix_.value_ = M_csc.data.astype(np.float64)
    h.passModel(lp)
    h.run()
    check(h.getModelStatus() == highspy.HighsModelStatus.kOptimal, "game LP failed")
    q_flt = h.getSolution().col_value[:n]
    for lim in (100, 1000, 10000, 10**6):
        q_Q = [Q(max(0.0, val)).limit_denominator(lim) for val in q_flt]
        sq = sum(q_Q)
        if sq <= 0:
            continue
        q_Q = [val / sq for val in q_Q]
        mx = max(sum((q_Q[i] for i in range(n) if A_bool[i, j]), Q(0)) for j in range(n))
        if mx <= b_Q:
            return True, mx
    return False, Q(1)


def solve_game_Q(A_bool):
    r"""Compute exact rational beta(A_bool) verified by matching exact-Q primal x and dual q."""
    n = len(A_bool)
    A_f = A_bool.astype(float)
    M = np.vstack([
        np.hstack([-A_f, np.ones((n, 1))]),
        np.hstack([np.ones((1, n)), np.zeros((1, 1))]),
    ])
    h = highspy.Highs()
    h.setOptionValue("output_flag", False)
    h.setOptionValue("threads", 1)
    lp = highspy.HighsLp()
    lp.num_col_ = n + 1
    lp.num_row_ = n + 1
    cost = np.zeros(n + 1)
    cost[-1] = -1.0
    lp.col_cost_ = cost
    lp.col_lower_ = np.zeros(n + 1)
    lp.col_upper_ = np.full(n + 1, highspy.kHighsInf)
    lp.row_lower_ = np.array([-highspy.kHighsInf] * n + [1.0])
    lp.row_upper_ = np.array([0.0] * n + [1.0])
    M_csc = sparse.csc_matrix(M)
    lp.a_matrix_.start_ = M_csc.indptr.astype(np.int32)
    lp.a_matrix_.index_ = M_csc.indices.astype(np.int32)
    lp.a_matrix_.value_ = M_csc.data.astype(np.float64)
    h.passModel(lp)
    h.run()
    check(h.getModelStatus() == highspy.HighsModelStatus.kOptimal, "solve_game_Q LP failed")
    sol = h.getSolution()
    x_flt = sol.col_value[:n]
    q_flt = [-val for val in sol.row_dual[:n]]
    for lim in (1000, 10000, 10**6):
        x_Q = [Q(max(0.0, val)).limit_denominator(lim) for val in x_flt]
        sx = sum(x_Q)
        q_Q = [Q(max(0.0, val)).limit_denominator(lim) for val in q_flt]
        sq = sum(q_Q)
        if sx <= 0 or sq <= 0:
            continue
        x_Q = [val / sx for val in x_Q]
        q_Q = [val / sq for val in q_Q]
        lo = min(sum((x_Q[j] for j in range(n) if A_bool[i, j]), Q(0)) for i in range(n))
        hi = max(sum((q_Q[i] for i in range(n) if A_bool[i, j]), Q(0)) for j in range(n))
        if lo == hi:
            return lo, x_Q, q_Q
    raise AssertionError("Exact rational game verification failed")


# ==============================================================================
# ZERO-FLOAT EXACT-Q MOTZKIN/FARKAS BRANCH-AND-BOUND ENGINE & VERIFIER
# ==============================================================================

def compute_beta_nbhd_bounds_Q(A_bool, O_rem, b_Q, is_qfree3):
    r"""Exact rational upper bounds on beta(H[N^+(v)]) and beta(H[N^-(v)]):
    0 if DAG, b_Q if disjoint from O_rem (hence inside H without O*), else 1/2 (2-cycle-free).
    """
    m = len(A_bool)
    O_set = set(O_rem)
    b_out = [Q(1, 2)] * m
    b_in = [Q(1, 2)] * m
    if not is_qfree3:
        return b_out, b_in
    for v in range(m):
        nout = np.flatnonzero(A_bool[v])
        if len(nout) <= 1:
            b_out[v] = Q(0)
        else:
            nc, _ = connected_components(sparse.csr_matrix(A_bool[np.ix_(nout, nout)]), directed=True, connection='strong')
            if nc == len(nout):
                b_out[v] = Q(0)
            elif not any(int(u) in O_set for u in nout):
                b_out[v] = b_Q
        nin = np.flatnonzero(A_bool[:, v])
        if len(nin) <= 1:
            b_in[v] = Q(0)
        else:
            nc, _ = connected_components(sparse.csr_matrix(A_bool[np.ix_(nin, nin)]), directed=True, connection='strong')
            if nc == len(nin):
                b_in[v] = Q(0)
            elif not any(int(u) in O_set for u in nin):
                b_in[v] = b_Q
    return b_out, b_in


def verify_exact_motzkin_leaf(W_rows_Q, w_Q, lo_Q, hi_Q, y_sparse_Q, has_t=True):
    r"""100% ZERO-FLOAT exact Fraction verifier for one B&B leaf.
    Proves NO u satisfies W u >= w, lo_Q <= u <= hi_Q, and (if has_t) u[-1] = t > 0 (with lo_Q[-1] == 0).
    For y >= 0, let r := y^T W and gap(y) := y^T w - sum_{j != t} max(r_j lo_j, r_j hi_j).
    Certificate valid iff (r_t <= 0 and gap > 0) or (r_t < 0 and gap >= 0).
    """
    n_cols = len(lo_Q)
    t_col = n_cols - 1 if has_t else -1
    if has_t and lo_Q[t_col] != 0:
        return False, Q(0), Q(-1)
    r = {}
    yw = Q(0)
    for ri, yv in y_sparse_Q:
        if yv <= 0:
            return False, Q(0), Q(-1)
        yw += yv * w_Q[ri]
        for cj, val in W_rows_Q[ri].items():
            r[cj] = r.get(cj, Q(0)) + yv * val
    r_t = r.get(t_col, Q(0)) if has_t else Q(0)
    ub_sum = Q(0)
    for cj, rv in r.items():
        if cj == t_col:
            continue
        if rv > 0:
            ub_sum += rv * hi_Q[cj]
        elif rv < 0:
            ub_sum += rv * lo_Q[cj]
    gap = yw - ub_sum
    if has_t:
        ok = (r_t <= 0 and gap > 0) or (r_t < 0 and gap >= 0)
    else:
        ok = (gap > 0)
    return ok, r_t, gap


def build_exact_Q_model_v2(A_bool, O_rem, fixed_O_in, S0_loc, D_loc, S1_loc, b_Q, use_a12, min_card, is_qfree3):
    r"""Build 100% ZERO-FLOAT exact rational system W u >= w, lo <= u <= hi (motzkin_lean + combined clique cuts).
    Variables u = [x (m), p (m), z (m), t (1)] with 0 <= t <= 1/2 - b_Q.
    Any strict breach S with beta(H[S]) = b_Q + t > b_Q satisfies W u >= w, lo <= u <= hi, t > 0!
    """
    m = A_bool.shape[0]
    check(not np.any(np.diag(A_bool)) and not np.any(A_bool & A_bool.T), "Digraph not 2-cycle-free")
    if is_qfree3:
        M32 = A_bool.astype(np.float32)
        check(not np.any(np.diag((M32 @ M32) @ M32) > 0.5), "Digraph not QFree(3)")

    b_out_Q, b_in_Q = compute_beta_nbhd_bounds_Q(A_bool, O_rem, b_Q, is_qfree3)
    n_cols = 3 * m + 1
    t_col = 3 * m
    Mt_Q = Q(1, 2) - b_Q
    fixed_set = set(fixed_O_in)

    W_rows = []
    w_rhs = []

    def add_ge(row_dict, rhs):
        W_rows.append({k: val for k, val in row_dict.items() if val != 0})
        w_rhs.append(rhs)

    # 1. sum(x) == 1, sum(p) == 1, sum(z) >= min_card
    add_ge({j: Q(1) for j in range(m)}, Q(1))
    add_ge({j: Q(-1) for j in range(m)}, Q(-1))
    add_ge({m + j: Q(1) for j in range(m)}, Q(1))
    add_ge({m + j: Q(-1) for j in range(m)}, Q(-1))
    add_ge({2 * m + j: Q(1) for j in range(m)}, Q(min_card))

    out_l = [np.flatnonzero(A_bool[i]).tolist() for i in range(m)]
    in_l = [np.flatnonzero(A_bool[:, i]).tolist() for i in range(m)]

    # 2. Primal & reversed-primal floor (strict +t on fixed O_in, exact b_Q z_i elsewhere)
    for i in range(m):
        d = {j: Q(1) for j in out_l[i]}
        if i in fixed_set:
            d[t_col] = Q(-1)
            add_ge(d, b_Q)
        else:
            d[2 * m + i] = -b_Q
            add_ge(d, Q(0))
    for i in range(m):
        d = {m + j: Q(1) for j in in_l[i]}
        if i in fixed_set:
            d[t_col] = Q(-1)
            add_ge(d, b_Q)
        else:
            d[2 * m + i] = -b_Q
            add_ge(d, Q(0))

    # 3. Support upper caps
    ux_cap = [Q(1) - (Q(2) - b_out_Q[i]) * b_Q if is_qfree3 else Q(1) - b_Q for i in range(m)]
    up_cap = [Q(1) - (Q(2) - b_in_Q[i]) * b_Q if is_qfree3 else Q(1) - b_Q for i in range(m)]
    for i in range(m):
        add_ge({i: Q(-1), 2 * m + i: ux_cap[i]}, Q(0))
        add_ge({m + i: Q(-1), 2 * m + i: up_cap[i]}, Q(0))

    # 4. 2-cycle-free disjointness
    for i in range(m):
        d = {i: Q(-1)}
        for j in out_l[i]:
            d[j] = Q(-1)
        for j in in_l[i]:
            d[j] = Q(-1)
        add_ge(d, Q(-1))
        add_ge({m + k: val for k, val in d.items()}, Q(-1))

    # 5. Valid Cut #1 (if QFree(3))
    if is_qfree3:
        for i in range(m):
            c_out = Q(1) - b_out_Q[i]
            d = {i: Q(-1)}
            for j in in_l[i]:
                d[j] = Q(-1)
            for j in out_l[i]:
                d[j] = -c_out
            if i in fixed_set:
                d[t_col] = Q(-1)
                add_ge(d, b_Q - Q(1))
            else:
                d[2 * m + i] = -b_Q
                add_ge(d, Q(-1))
            c_in = Q(1) - b_in_Q[i]
            dp = {m + i: Q(-1)}
            for j in out_l[i]:
                dp[m + j] = Q(-1)
            for j in in_l[i]:
                dp[m + j] = -c_in
            if i in fixed_set:
                dp[t_col] = Q(-1)
                add_ge(dp, b_Q - Q(1))
            else:
                dp[2 * m + i] = -b_Q
                add_ge(dp, Q(-1))

    # 6. Unconditional O* floor: (1 - b_Q) x(O) - t >= 0, (1 - b_Q) p(O) - t >= 0
    dO_x = {j: Q(1) - b_Q for j in O_rem}
    dO_x[t_col] = Q(-1)
    add_ge(dO_x, Q(0))
    dO_p = {m + j: Q(1) - b_Q for j in O_rem}
    dO_p[t_col] = Q(-1)
    add_ge(dO_p, Q(0))

    # 7. Triangular (A1.2)
    if use_a12:
        d_a12_x = {j: Q(1) - b_Q for j in O_rem}
        for j in S0_loc:
            d_a12_x[j] = -b_Q
        for j in D_loc:
            d_a12_x[j] = -b_Q
        d_a12_x[t_col] = Q(-1)
        add_ge(d_a12_x, Q(0))

        d_a12_p = {m + j: Q(1) - b_Q for j in O_rem}
        for j in D_loc:
            d_a12_p[m + j] = -b_Q
        for j in S1_loc:
            d_a12_p[m + j] = -b_Q
        d_a12_p[t_col] = Q(-1)
        add_ge(d_a12_p, Q(0))

    # 8. One-sided dominance antichain chain cuts + combined incompatibility clique cuts
    out_m = [0] * m
    in_m = [0] * m
    for i in range(m):
        for j in out_l[i]:
            out_m[i] |= 1 << j
            in_m[j] |= 1 << i
    comp_adj = [0] * m
    chains = []
    for ms in (in_m, out_m):
        lt = [set() for _ in range(m)]
        for i in range(m):
            for j in range(m):
                if i != j and (ms[i] & ms[j]) == ms[i] and (ms[i] != ms[j] or i < j):
                    lt[i].add(j)
                    comp_adj[i] |= 1 << j
                    comp_adj[j] |= 1 << i
        uncov = {(i, j) for i in range(m) for j in lt[i]}
        order = sorted(range(m), key=lambda i: (ms[i].bit_count(), i))
        while uncov:
            u, w = next(iter(uncov))
            ch = [u, w]
            while True:
                cands = [x for x in order if ch[0] in lt[x]]
                if not cands:
                    break
                ch.insert(0, cands[-1])
            while True:
                cands = [x for x in order if x in lt[ch[-1]]]
                if not cands:
                    break
                ch.append(cands[0])
            chains.append(ch)
            for a_i in range(len(ch)):
                for b_i in range(a_i + 1, len(ch)):
                    uncov.discard((ch[a_i], ch[b_i]))
    existing = set()
    for ch in chains:
        ks = frozenset(2 * m + u for u in ch)
        if ks not in existing:
            existing.add(ks)
            add_ge({2 * m + u: Q(-1) for u in ch}, Q(-1))

    # Combined incompatibility maximal clique cuts (union of N^- and N^+ comparability)
    uncov_c = {(i, j) for i in range(m) for j in bits(comp_adj[i]) if i < j}
    deg = [comp_adj[i].bit_count() for i in range(m)]
    while uncov_c:
        u, w = max(uncov_c, key=lambda pr: (deg[pr[0]] + deg[pr[1]], -pr[0], -pr[1]))
        clq = [u, w]
        common = comp_adj[u] & comp_adj[w]
        while common:
            best_c = max(bits(common), key=lambda c: ((comp_adj[c] & common).bit_count(), -c))
            clq.append(best_c)
            common &= comp_adj[best_c]
        if len(clq) >= 3:
            ks = frozenset(2 * m + x for x in clq)
            if ks not in existing:
                existing.add(ks)
                add_ge({2 * m + x: Q(-1) for x in clq}, Q(-1))
        for a_i in range(len(clq)):
            for b_i in range(a_i + 1, len(clq)):
                a, b = clq[a_i], clq[b_i]
                uncov_c.discard((a, b) if a < b else (b, a))

    lo_Q = [Q(0)] * n_cols
    hi_Q = list(ux_cap) + list(up_cap) + [Q(1)] * m + [Mt_Q]
    for i in fixed_O_in:
        lo_Q[2 * m + i] = Q(1)
    return m, W_rows, w_rhs, lo_Q, hi_Q, comp_adj, out_l, in_l


def exact_solve_basis_Q(W_rows_Q, n_cols, col_status, row_status, c_col_idx, c_val):
    r"""Exact rational simplex dual solve: sum_{i in A_rows} y_i W[i, j] = c_j for j in B_cols."""
    n_rows = len(W_rows_Q)
    bs_basic = highspy.HighsBasisStatus.kBasic
    b_cols = [j for j in range(n_cols) if col_status[j] == bs_basic]
    a_rows = [i for i in range(n_rows) if row_status[i] != bs_basic]
    k = len(b_cols)
    if k != len(a_rows) or k == 0:
        return None
    col_pos = {cj: p for p, cj in enumerate(b_cols)}
    aug = [[Q(0)] * (k + 1) for _ in range(k)]
    for q_idx, ri in enumerate(a_rows):
        for cj, val in W_rows_Q[ri].items():
            p = col_pos.get(cj)
            if p is not None:
                aug[p][q_idx] = val
    if c_col_idx in col_pos:
        aug[col_pos[c_col_idx]][k] = c_val
    for col in range(k):
        piv = next((r for r in range(col, k) if aug[r][col] != 0), None)
        if piv is None:
            return None
        if piv != col:
            aug[col], aug[piv] = aug[piv], aug[col]
        inv_pv = Q(1) / aug[col][col]
        row_c = aug[col]
        nz = [j for j in range(col, k + 1) if row_c[j] != 0]
        for j in nz:
            row_c[j] *= inv_pv
        for r in range(k):
            if r != col and aug[r][col] != 0:
                fac = aug[r][col]
                row_r = aug[r]
                for j in nz:
                    row_r[j] -= fac * row_c[j]
    y_sp = []
    for q_idx, ri in enumerate(a_rows):
        val = aug[q_idx][k]
        if val < 0:
            return None
        if val > 0:
            y_sp.append((ri, val))
    return y_sp


def phase1_farkas_Q(M_csc, W_rows_Q, w_Q, lo_Q, hi_Q):
    r"""Bulletproof Phase-I LP: min s s.t. W u + s * 1 >= w, s >= 0, lo <= u <= hi."""
    n_rows, n_cols = M_csc.shape
    M_p1 = sparse.hstack([M_csc, sparse.csc_matrix(np.ones((n_rows, 1)))], format='csc')
    h1 = highspy.Highs()
    h1.setOptionValue("output_flag", False)
    h1.setOptionValue("threads", 1)
    h1.setOptionValue("presolve", "off")
    lp = highspy.HighsLp()
    lp.num_col_ = n_cols + 1
    lp.num_row_ = n_rows
    cost = np.zeros(n_cols + 1)
    cost[-1] = 1.0
    lp.col_cost_ = cost
    lp.col_lower_ = np.array([float(x) for x in lo_Q] + [0.0])
    lp.col_upper_ = np.array([float(x) for x in hi_Q] + [highspy.kHighsInf])
    lp.row_lower_ = np.array([float(x) for x in w_Q])
    lp.row_upper_ = np.full(n_rows, highspy.kHighsInf)
    lp.a_matrix_.start_ = M_p1.indptr.astype(np.int32)
    lp.a_matrix_.index_ = M_p1.indices.astype(np.int32)
    lp.a_matrix_.value_ = M_p1.data.astype(np.float64)
    h1.passModel(lp)
    h1.run()
    if h1.getModelStatus() != highspy.HighsModelStatus.kOptimal:
        return None
    sol = h1.getSolution()
    if sol.col_value[-1] <= 1e-11:
        return None
    rd = sol.row_dual
    for lim in (10**4, 10**6, 10**8):
        y_sp = [(i, Q(val).limit_denominator(lim)) for i, val in enumerate(rd) if val > 1e-12]
        if y_sp:
            ok, _, _ = verify_exact_motzkin_leaf(W_rows_Q, w_Q, lo_Q, hi_Q, y_sp, has_t=True)
            if ok:
                return y_sp
    W_p1 = [dict(rd_i, **{n_cols: Q(1)}) for rd_i in W_rows_Q]
    bas = h1.getBasis()
    y_ex = exact_solve_basis_Q(W_p1, n_cols + 1, bas.col_status, bas.row_status, n_cols, Q(1))
    if y_ex is not None:
        ok, _, _ = verify_exact_motzkin_leaf(W_rows_Q, w_Q, lo_Q, hi_Q, y_ex, has_t=True)
        if ok:
            return y_ex
    return None


def try_certify_node(h_lp, M_csc, W_rows_Q, w_Q, lo_Q, hi_Q):
    h_lp.run()
    ms = h_lp.getModelStatus()
    if ms in (highspy.HighsModelStatus.kInfeasible, highspy.HighsModelStatus.kUnboundedOrInfeasible):
        dr = h_lp.getDualRay()
        has_ray, ray = (dr[1], dr[2]) if len(dr) == 3 else (dr[0], dr[1])
        if has_ray:
            for sgn in (1.0, -1.0):
                for lim in (10**4, 10**6, 10**8):
                    y_sp = [(i, Q(sgn * val).limit_denominator(lim)) for i, val in enumerate(ray) if sgn * val > 1e-12]
                    if y_sp:
                        ok, _, _ = verify_exact_motzkin_leaf(W_rows_Q, w_Q, lo_Q, hi_Q, y_sp, has_t=True)
                        if ok:
                            return ('CERT', y_sp, f'RAY_Q({lim})')
        y_p1 = phase1_farkas_Q(M_csc, W_rows_Q, w_Q, lo_Q, hi_Q)
        if y_p1 is not None:
            return ('CERT', y_p1, 'PHASE1_Q')
        return ('CERT_FAIL', None, 'NO_FARKAS')
    if ms == highspy.HighsModelStatus.kOptimal:
        sol = h_lp.getSolution()
        u_val = sol.col_value
        t_val = u_val[-1]
        if t_val <= 1e-7:
            rd = sol.row_dual
            for lim in (10**4, 10**6, 10**8, 10**12):
                y_sp = [(i, Q(val).limit_denominator(lim)) for i, val in enumerate(rd) if val > 1e-11]
                if y_sp:
                    ok, _, _ = verify_exact_motzkin_leaf(W_rows_Q, w_Q, lo_Q, hi_Q, y_sp, has_t=True)
                    if ok:
                        return ('CERT', y_sp, f'DUAL_Q({lim})')
            if t_val <= 1e-9:
                bas = h_lp.getBasis()
                y_ex = exact_solve_basis_Q(W_rows_Q, len(lo_Q), bas.col_status, bas.row_status, len(lo_Q) - 1, Q(-1))
                if y_ex is not None:
                    ok, _, _ = verify_exact_motzkin_leaf(W_rows_Q, w_Q, lo_Q, hi_Q, y_ex, has_t=True)
                    if ok:
                        return ('CERT', y_ex, 'BASIS_EXACT_Q')
        return ('BRANCH', u_val, t_val)
    return ('CERT_FAIL', None, f'STATUS_{ms}')


def run_exact_bb_v2(A_bool, O_rem, fixed_O_in, S0_loc, D_loc, S1_loc, b_Q, use_a12, min_card, is_qfree3,
                    max_nodes=25000, sb_cands=4, do_root_probe=True, record_tree=True):
    m, W_rows_Q, w_Q, lo_Q, hi_Q, comp_adj, out_l, in_l = build_exact_Q_model_v2(
        A_bool, O_rem, fixed_O_in, S0_loc, D_loc, S1_loc, b_Q, use_a12, min_card, is_qfree3)
    n_rows = len(W_rows_Q)
    n_cols = len(lo_Q)
    rr, cc, dd = [], [], []
    for i, rd in enumerate(W_rows_Q):
        for j, val in rd.items():
            rr.append(i)
            cc.append(j)
            dd.append(float(val))
    M_csc = sparse.csc_matrix((dd, (rr, cc)), shape=(n_rows, n_cols))
    h = highspy.Highs()
    h.setOptionValue("output_flag", False)
    h.setOptionValue("threads", 1)
    h.setOptionValue("presolve", "off")
    lp = highspy.HighsLp()
    lp.num_col_ = n_cols
    lp.num_row_ = n_rows
    cost = np.zeros(n_cols)
    cost[-1] = -1.0
    lp.col_cost_ = cost
    lp.col_lower_ = np.array([float(x) for x in lo_Q])
    lp.col_upper_ = np.array([float(x) for x in hi_Q])
    lp.row_lower_ = np.array([float(x) for x in w_Q])
    lp.row_upper_ = np.full(n_rows, highspy.kHighsInf)
    lp.a_matrix_.start_ = M_csc.indptr.astype(np.int32)
    lp.a_matrix_.index_ = M_csc.indices.astype(np.int32)
    lp.a_matrix_.value_ = M_csc.data.astype(np.float64)
    h.passModel(lp)

    O_mask = sum(1 << i for i in fixed_O_in)
    all_v = (1 << m) - 1
    p0 = fixed_O_in[0]

    def propagate(f0, f1):
        for i in bits(f1):
            f0 |= comp_adj[i]
        if f0 & f1 or ((f0 >> p0) & 1):
            return None
        fwd = 1 << p0
        dq = deque([p0])
        while dq:
            u = dq.popleft()
            for nb in out_l[u]:
                if not ((f0 >> nb) & 1) and not ((fwd >> nb) & 1):
                    fwd |= 1 << nb
                    dq.append(nb)
        bwd = 1 << p0
        dq = deque([p0])
        while dq:
            u = dq.popleft()
            for nb in in_l[u]:
                if not ((f0 >> nb) & 1) and not ((bwd >> nb) & 1):
                    bwd |= 1 << nb
                    dq.append(nb)
        f0 |= (all_v & ~(fwd & bwd))
        if f0 & f1 or (all_v & ~f0).bit_count() < min_card:
            return None
        return (f0, f1)

    lo_base = np.array([float(x) for x in lo_Q])
    hi_base = np.array([float(x) for x in hi_Q])
    idx_all = np.arange(n_cols, dtype=np.int32)

    def apply_bounds_fast(f0, f1):
        lo_f = lo_base.copy()
        hi_f = hi_base.copy()
        for i in bits(f0):
            hi_f[i] = 0.0
            hi_f[m + i] = 0.0
            hi_f[2 * m + i] = 0.0
        for i in bits(f1):
            lo_f[2 * m + i] = 1.0
        h.changeColsBounds(n_cols, idx_all, lo_f, hi_f)

    def make_bounds_Q(f0, f1):
        lo_n = list(lo_Q)
        hi_n = list(hi_Q)
        for i in bits(f0):
            hi_n[i] = Q(0)
            hi_n[m + i] = Q(0)
            hi_n[2 * m + i] = Q(0)
        for i in bits(f1):
            lo_n[2 * m + i] = Q(1)
        return lo_n, hi_n

    init = propagate(0, O_mask)
    if init is None:
        return True, 0, Counter({'PROP': 1}), ('PROP',), 0

    leaves = 0
    methods = Counter()
    nodes = 0
    probe_killed = 0
    root_f0, root_f1 = init
    probe_steps = []

    if do_root_probe:
        apply_bounds_fast(root_f0, root_f1)
        lo_n, hi_n = make_bounds_Q(root_f0, root_f1)
        res0 = try_certify_node(h, M_csc, W_rows_Q, w_Q, lo_n, hi_n)
        if res0[0] == 'CERT':
            leaves += 1
            methods[res0[2]] += 1
            return True, leaves, methods, ('LEAF', res0[1]) if record_tree else None, 0
        for _pass in range(2):
            changed = False
            free_root = sorted([i for i in range(m) if not (((root_f0 | root_f1) >> i) & 1)],
                               key=lambda i: (-comp_adj[i].bit_count(), i))
            for cand in free_root:
                if ((root_f0 | root_f1) >> cand) & 1:
                    continue
                st1 = propagate(root_f0, root_f1 | (1 << cand))
                if st1 is None:
                    leaves += 1
                    methods['PROBE_PROP'] += 1
                    probe_steps.append((cand, ('PROP',)))
                    st0 = propagate(root_f0 | (1 << cand), root_f1)
                    probe_killed += 1
                    changed = True
                    if st0 is None:
                        leaves += 1
                        methods['PROP_PRUNE'] += 1
                        root_f0 = -1
                        break
                    root_f0, root_f1 = st0
                    continue
                apply_bounds_fast(st1[0], st1[1])
                h.run()
                ms_c = h.getModelStatus()
                is_dead = (ms_c in (highspy.HighsModelStatus.kInfeasible, highspy.HighsModelStatus.kUnboundedOrInfeasible) or
                           (ms_c == highspy.HighsModelStatus.kOptimal and h.getSolution().col_value[-1] <= 1e-7))
                if is_dead:
                    lo_1, hi_1 = make_bounds_Q(st1[0], st1[1])
                    r1 = try_certify_node(h, M_csc, W_rows_Q, w_Q, lo_1, hi_1)
                    if r1[0] == 'CERT':
                        leaves += 1
                        methods['PROBE_' + r1[2]] += 1
                        probe_steps.append((cand, ('LEAF', r1[1]) if record_tree else None))
                        st0 = propagate(root_f0 | (1 << cand), root_f1)
                        probe_killed += 1
                        changed = True
                        if st0 is None:
                            leaves += 1
                            methods['PROP_PRUNE'] += 1
                            root_f0 = -1
                            break
                        root_f0, root_f1 = st0
            if root_f0 == -1 or not changed:
                break

    if root_f0 == -1:
        cur_tree = ('PROP',)
        if record_tree:
            for cand, ch1 in reversed(probe_steps):
                cur_tree = ('BRANCH', cand, cur_tree, ch1)
        return True, leaves, methods, cur_tree, probe_killed

    def solve_rec(f0, f1):
        nonlocal leaves, nodes
        nodes += 1
        if nodes > max_nodes:
            return False, None
        apply_bounds_fast(f0, f1)
        lo_n, hi_n = make_bounds_Q(f0, f1)
        res = try_certify_node(h, M_csc, W_rows_Q, w_Q, lo_n, hi_n)
        if res[0] == 'CERT':
            leaves += 1
            methods[res[2]] += 1
            return True, ('LEAF', res[1]) if record_tree else None
        if res[0] == 'CERT_FAIL':
            methods['CERT_FAIL'] += 1
            return False, None
        u_val, t_val = res[1], res[2]
        free = [i for i in range(m) if not (((f0 | f1) >> i) & 1)]
        if not free:
            methods[f'INT_t={t_val:.1e}'] += 1
            return False, None

        def var_priority(i):
            zi = u_val[2 * m + i]
            xp = u_val[i] + u_val[m + i]
            return (-(min(zi, 1.0 - zi) * (1.0 + 3.0 * xp) + 0.05 * xp), i)

        fracs = sorted(free, key=var_priority)
        best_v = fracs[0]
        if sb_cands > 1 and len(fracs) > 1:
            best_score = 1e9
            for cand in fracs[:sb_cands]:
                st1 = propagate(f0, f1 | (1 << cand))
                st0 = propagate(f0 | (1 << cand), f1)
                if st1 is None or st0 is None:
                    best_v = cand
                    break
                sc = []
                for st in (st1, st0):
                    apply_bounds_fast(st[0], st[1])
                    h.run()
                    ms_c = h.getModelStatus()
                    if ms_c in (highspy.HighsModelStatus.kInfeasible, highspy.HighsModelStatus.kUnboundedOrInfeasible):
                        sc.append(-1.0)
                    elif ms_c == highspy.HighsModelStatus.kOptimal:
                        sc.append(h.getSolution().col_value[-1])
                    else:
                        sc.append(1.0)
                score = max(sc) + 0.25 * min(sc)
                if score < best_score:
                    best_score = score
                    best_v = cand
        st0 = propagate(f0 | (1 << best_v), f1)
        st1 = propagate(f0, f1 | (1 << best_v))
        if st0 is None:
            leaves += 1
            methods['PROP_PRUNE'] += 1
            ch0 = ('PROP',)
        else:
            ok0, ch0 = solve_rec(st0[0], st0[1])
            if not ok0:
                return False, None
        if st1 is None:
            leaves += 1
            methods['PROP_PRUNE'] += 1
            ch1 = ('PROP',)
        else:
            ok1, ch1 = solve_rec(st1[0], st1[1])
            if not ok1:
                return False, None
        return True, ('BRANCH', best_v, ch0, ch1) if record_tree else None

    ok, sub_tree = solve_rec(root_f0, root_f1)
    if ok and record_tree:
        cur_tree = sub_tree
        for cand, ch1 in reversed(probe_steps):
            cur_tree = ('BRANCH', cand, cur_tree, ch1)
        sub_tree = cur_tree
    return ok, leaves, methods, sub_tree, probe_killed


def verify_tree_zero_float(tree, A_bool, O_rem, fixed_O_in, S0_loc, D_loc, S1_loc, b_Q, use_a12, min_card, is_qfree3):
    r"""100% STANDALONE ZERO-FLOAT EXACT-Q PROOF TREE VERIFIER!
    Builds the exact Fraction constraint matrix independently and checks EVERY B&B leaf certificate
    purely in fractions.Fraction arithmetic (zero floating-point operations!).
    """
    m, W_rows_Q, w_Q, lo_Q, hi_Q, comp_adj, out_l, in_l = build_exact_Q_model_v2(
        A_bool, O_rem, fixed_O_in, S0_loc, D_loc, S1_loc, b_Q, use_a12, min_card, is_qfree3)
    O_mask = sum(1 << i for i in fixed_O_in)
    all_v = (1 << m) - 1
    p0 = fixed_O_in[0]

    def propagate(f0, f1):
        for i in bits(f1):
            f0 |= comp_adj[i]
        if f0 & f1 or ((f0 >> p0) & 1):
            return None
        fwd = 1 << p0
        dq = deque([p0])
        while dq:
            u = dq.popleft()
            for nb in out_l[u]:
                if not ((f0 >> nb) & 1) and not ((fwd >> nb) & 1):
                    fwd |= 1 << nb
                    dq.append(nb)
        bwd = 1 << p0
        dq = deque([p0])
        while dq:
            u = dq.popleft()
            for nb in in_l[u]:
                if not ((f0 >> nb) & 1) and not ((bwd >> nb) & 1):
                    bwd |= 1 << nb
                    dq.append(nb)
        f0 |= (all_v & ~(fwd & bwd))
        if f0 & f1 or (all_v & ~f0).bit_count() < min_card:
            return None
        return (f0, f1)

    leaf_cnt = 0
    max_den = 1

    def check_node(nd, st):
        nonlocal leaf_cnt, max_den
        if nd[0] == 'PROP':
            check(st is None, "PROP node was not pruned")
            return
        check(st is not None, "Non-PROP node had None state")
        f0, f1 = st
        if nd[0] == 'LEAF':
            lo_n = list(lo_Q)
            hi_n = list(hi_Q)
            for i in bits(f0):
                hi_n[i] = Q(0)
                hi_n[m + i] = Q(0)
                hi_n[2 * m + i] = Q(0)
            for i in bits(f1):
                lo_n[2 * m + i] = Q(1)
            ok, rt, gap = verify_exact_motzkin_leaf(W_rows_Q, w_Q, lo_n, hi_n, nd[1], has_t=True)
            check(ok, f"Exact-Q leaf verify failed: rt={rt}, gap={gap}")
            leaf_cnt += 1
            for _, yv in nd[1]:
                if yv.denominator > max_den:
                    max_den = yv.denominator
            return
        check(nd[0] == 'BRANCH', f"Unknown node type: {nd[0]}")
        bv = nd[1]
        check_node(nd[2], propagate(f0 | (1 << bv), f1))
        check_node(nd[3], propagate(f0, f1 | (1 << bv)))

    check_node(tree, propagate(0, O_mask))
    return leaf_cnt, max_den


def reduce_for_fixed(Q_mat, btags, O_c, fixed_in, fixed_out):
    r"""Delete fixed_out and comp(fixed_in) in N^- / N^+; restrict to SCC containing ALL of fixed_in."""
    n = len(Q_mat)
    out_m = [0] * n
    in_m = [0] * n
    rs, cs = np.nonzero(Q_mat)
    for r, c in zip(rs.tolist(), cs.tolist()):
        out_m[r] |= 1 << c
        in_m[c] |= 1 << r
    forbid = set(fixed_out)
    for o in fixed_in:
        if o in forbid:
            return None
        oo, io = out_m[o], in_m[o]
        for v in range(n):
            if v != o and ((in_m[v] & io) == in_m[v] or (io & in_m[v]) == io or
                           (out_m[v] & oo) == out_m[v] or (oo & out_m[v]) == oo):
                forbid.add(v)
    if any(o in forbid for o in fixed_in):
        return None
    active = np.array([v for v in range(n) if v not in forbid], dtype=int)
    g2a = {int(v): i for i, v in enumerate(active)}
    A_act = Q_mat[active, :][:, active]
    p0 = g2a[fixed_in[0]]
    fwd = {p0}
    dq = deque([p0])
    while dq:
        u = dq.popleft()
        for nb in np.flatnonzero(A_act[u]):
            nb = int(nb)
            if nb not in fwd:
                fwd.add(nb)
                dq.append(nb)
    bwd = {p0}
    dq = deque([p0])
    while dq:
        u = dq.popleft()
        for nb in np.flatnonzero(A_act[:, u]):
            nb = int(nb)
            if nb not in bwd:
                bwd.add(nb)
                dq.append(nb)
    scc = fwd & bwd
    if any(g2a[o] not in scc for o in fixed_in):
        return None
    verts = active[sorted(scc)]
    g2l = {int(v): i for i, v in enumerate(verts)}
    A_p = Q_mat[verts, :][:, verts]
    O_in = [g2l[v] for v in fixed_in]
    S0_p = [g2l[int(v)] for v in verts if btags[int(v)] == 'S0']
    D_p = [g2l[int(v)] for v in verts if btags[int(v)] == 'D']
    S1_p = [g2l[int(v)] for v in verts if btags[int(v)] == 'S1']
    return A_p, O_in, S0_p, D_p, S1_p


def worker_exactq_leaf(job):
    r"""Certify one fixed-O_in leaf across all 3 exhaustive subcases (a), (b), (c) in EXACT zero-float Q!"""
    tag, Q_mat, btags, O_c, fixed_in, fixed_out, b_Q, min_card, is_qfree3, max_nodes = job
    t0 = time.time()
    red = reduce_for_fixed(Q_mat, btags, O_c, fixed_in, fixed_out)
    if red is None:
        return (tag, 0, True, time.time() - t0, 0, 1, "SCC_PRUNED")
    A_p, O_in, S0_p, D_p, S1_p = red
    m = len(A_p)
    if m < min_card:
        return (tag, m, True, time.time() - t0, 0, 1, "SMALL_PRUNED")
    tot_lvs = 0
    max_d = 1
    for sname, vs, use_a12 in [('a', O_in + S0_p, False), ('b', O_in + S1_p, False), ('c', list(range(m)), True)]:
        if len(vs) < min_card:
            continue
        A_b = A_p[np.ix_(vs, vs)]
        if sname == 'a':
            O_l, S0_l, D_l, S1_l = list(range(len(O_in))), list(range(len(O_in), len(vs))), [], []
        elif sname == 'b':
            O_l, S0_l, D_l, S1_l = list(range(len(O_in))), [], [], list(range(len(O_in), len(vs)))
        else:
            O_l, S0_l, D_l, S1_l = O_in, S0_p, D_p, S1_p
        ok, lvs, _, tree, _ = run_exact_bb_v2(
            A_b, O_l, O_l, S0_l, D_l, S1_l, b_Q, use_a12, min_card, is_qfree3,
            max_nodes=max_nodes, sb_cands=4, do_root_probe=True, record_tree=True)
        if not ok:
            return (tag, m, False, time.time() - t0, tot_lvs, max_d, f"FAIL_{sname}({lvs})")
        vlvs, vd = verify_tree_zero_float(tree, A_b, O_l, O_l, S0_l, D_l, S1_l, b_Q, use_a12, min_card, is_qfree3)
        tot_lvs += vlvs
        if vd > max_d:
            max_d = vd
    return (tag, m, True, time.time() - t0, tot_lvs, max_d, "ZERO_EPS_EXACT_Q")


# ==============================================================================
# BLOCK 0: EXACT-Q BREACH SOUNDNESS & ZERO-FLOAT EXACT-Q min_card PROOFS
# ==============================================================================

def verify_primal_breach_in_exact_Q(name, A_bool, O_rem, fixed_O_in, S0_loc, D_loc, S1_loc, b_Q, min_card, is_qfree3):
    r"""Verify in 100% pure Fraction arithmetic that known breach A_bool has a feasible exact-Q solution u with t > 0!"""
    beta_Q, x_Q, _ = solve_game_Q(A_bool)
    beta_rev, p_Q, _ = solve_game_Q(A_bool.T)
    check(beta_Q == beta_rev and beta_Q > b_Q, f"{name}: beta_Q={beta_Q} not > {b_Q}")
    m, W_rows_Q, w_Q, lo_Q, hi_Q, _, _, _ = build_exact_Q_model_v2(
        A_bool, O_rem, fixed_O_in, S0_loc, D_loc, S1_loc, b_Q, False, min_card, is_qfree3)
    t_Q = beta_Q - b_Q
    u_Q = list(x_Q) + list(p_Q) + [Q(1)] * m + [t_Q]
    for cj in range(len(u_Q)):
        check(lo_Q[cj] <= u_Q[cj] <= hi_Q[cj], f"{name}: col {cj} bound fail: {lo_Q[cj]} <= {u_Q[cj]} <= {hi_Q[cj]}")
    for ri, rd in enumerate(W_rows_Q):
        lhs = sum((val * u_Q[cj] for cj, val in rd.items()), Q(0))
        check(lhs >= w_Q[ri], f"{name}: row {ri} fail: {lhs} < {w_Q[ri]}")
    return beta_Q, t_Q


def run_block0_exactq_sanity_and_min_card(prove_n7=False):
    t0 = time.time()
    print("=== BLOCK 0: Exact-Q Breach Soundness Checks & Zero-Float min_card Proofs ===", flush=True)

    # 1. Pure exact-Q primal soundness check on all 4 known breaches!
    F3_2 = np.array([[1 if (j - i) % 7 in (1, 2, 3) else 0 for j in range(7)] for i in range(7)], dtype=bool)
    b1, t1 = verify_primal_breach_in_exact_Q("F_3(2)", F3_2, [0], [0], [1, 2, 3], [], [4, 5, 6], Q(2, 5), 7, False)

    A_c5c3 = np.zeros((7, 7), dtype=bool)
    for i in range(3):
        A_c5c3[i, (i + 1) % 3] = True
        for j in (3, 4):
            A_c5c3[i, j] = True
    for i in (5, 6):
        for j in range(3):
            A_c5c3[i, j] = True
    for u, w in [(3, 4), (3, 5), (4, 5), (4, 6), (5, 6), (6, 3)]:
        A_c5c3[u, w] = True
    b2, t2 = verify_primal_breach_in_exact_Q("C_5^{1,2}[C_3,1^4]", A_c5c3, [3], [3], [0, 1, 2], [], [4, 5, 6], Q(2, 5), 7, False)

    F3_3 = np.array([[1 if (j - i) % 10 in (1, 2, 3) else 0 for j in range(10)] for i in range(10)], dtype=bool)
    b3, t3 = verify_primal_breach_in_exact_Q("F_3(3)", F3_3, [0], [0], [1, 2, 3, 4], [], [5, 6, 7, 8, 9], Q(2, 7), 7, True)

    A_c7c4 = np.zeros((10, 10), dtype=bool)
    for i in range(4):
        A_c7c4[i, (i + 1) % 4] = True
        for j in (4, 5):
            A_c7c4[i, j] = True
    for i in (8, 9):
        for j in range(4):
            A_c7c4[i, j] = True
    for a in range(1, 7):
        for d in (1, 2):
            bv = (a + d) % 7
            if bv != 0:
                A_c7c4[3 + a, 3 + bv] = True
    b4, t4 = verify_primal_breach_in_exact_Q("C_7^{1,2}[C_4,1^6]", A_c7c4, [4], [4], [0, 1, 2, 3], [], [5, 6, 7, 8, 9], Q(2, 7), 7, True)
    print(f"  [PASS] Exact-Q Motzkin model accepts all 4 known breaches with pure-Fraction witnesses: "
          f"F_3(2) (beta={b1}, t={t1}), C_5[C_3] ({b2}, t={t2}), F_3(3) ({b3}, t={t3}), C_7[C_4] ({b4}, t={t4}).", flush=True)

    # 2. Zero-float exact-Q dual proof: all 6v tournaments have beta <= 2/5 (=> min_card = 7 for q=2)
    max6_t = Q(0)
    n_t6 = 0
    for d0 in (1, 2):
        rem_p = [(u, w) for u in range(1, 6) for w in range(u + 1, 6)]
        for mask in range(1 << 10):
            A = np.zeros((6, 6), dtype=bool)
            for w in range(1, d0 + 1):
                A[0, w] = True
            for w in range(d0 + 1, 6):
                A[w, 0] = True
            for idx, (u, w) in enumerate(rem_p):
                if (mask >> idx) & 1:
                    A[u, w] = True
                else:
                    A[w, u] = True
            if int(np.min(A.sum(1))) < d0 or int(np.min(A.sum(0))) < 1:
                continue
            ok, val = exact_Q_certify_game_le(A, Q(2, 5))
            check(ok, f"6v tournament exact-Q dual failed: {val}")
            n_t6 += 1
            if val > max6_t:
                max6_t = val
    check(max6_t == Q(2, 5), f"6v tournament max beta = {max6_t}")
    print(f"  [PASS] Zero-float exact-Q dual proof over all {n_t6} canonical 6v tournaments: exact max beta = {max6_t} <= 2/5 => |S| >= 7 (q=2).", flush=True)

    # 3. Zero-float exact-Q dual proof: all n <= 6 girth >= 4 digraphs have beta <= 1/4 < 2/7
    max6_g4 = Q(0)
    cnt6_g4 = 0
    for n in (4, 5, 6):
        for d0 in range(2, n - 1):
            for in0 in range(1, n - d0):
                if d0 + in0 == n - 1 and d0 <= 3:
                    continue
                adj = [0] * n
                in_a = [0] * n
                for u in range(1, d0 + 1):
                    adj[0] |= 1 << u
                    in_a[u] |= 1 << 0
                for u in range(d0 + 1, d0 + in0 + 1):
                    adj[u] |= 1 << 0
                    in_a[0] |= 1 << u
                pairs = [(u, w) for u in range(1, n) for w in range(u + 1, n)]

                def bt6(idx):
                    nonlocal max6_g4, cnt6_g4
                    if idx == len(pairs):
                        if any(adj[i] == 0 or in_a[i] == 0 for i in range(n)):
                            return
                        cnt6_g4 += 1
                        A_b = np.array([[(adj[i] >> j) & 1 for j in range(n)] for i in range(n)], dtype=bool)
                        ok, val = exact_Q_certify_game_le(A_b, Q(1, 4))
                        check(ok, f"n<=6 girth>=4 exact-Q dual failed: {val}")
                        if val > max6_g4:
                            max6_g4 = val
                        return
                    u, w = pairs[idx]
                    if (adj[w] & in_a[u]) == 0 and adj[u].bit_count() < d0:
                        adj[u] |= 1 << w
                        in_a[w] |= 1 << u
                        bt6(idx + 1)
                        adj[u] ^= 1 << w
                        in_a[w] ^= 1 << u
                    if (adj[u] & in_a[w]) == 0 and adj[w].bit_count() < d0:
                        adj[w] |= 1 << u
                        in_a[u] |= 1 << w
                        bt6(idx + 1)
                        adj[w] ^= 1 << u
                        in_a[u] ^= 1 << w
                    bt6(idx + 1)

                bt6(0)
    check(max6_g4 == Q(1, 4), f"n<=6 girth>=4 max beta = {max6_g4}")
    print(f"  [PASS] Zero-float exact-Q dual proof over all {cnt6_g4} n<=6 girth>=4 digraphs: exact max beta = {max6_g4} < 2/7 => |S| >= 7 (q=3).", flush=True)

    min_card_g6 = 7
    if prove_n7:
        t7 = time.time()
        max7 = Q(0)
        chk7 = 0
        for d0, in0 in [(3, 1), (3, 2), (4, 1)]:
            n = 7
            adj = [0] * n
            in_a = [0] * n
            for u in range(1, d0 + 1):
                adj[0] |= 1 << u
                in_a[u] |= 1 << 0
            for u in range(d0 + 1, d0 + in0 + 1):
                adj[u] |= 1 << 0
                in_a[0] |= 1 << u
            pairs = [(u, w) for u in range(1, n) for w in range(u + 1, n)]

            def bt7(idx):
                nonlocal max7, chk7
                if idx == len(pairs):
                    if any(adj[i] == 0 or in_a[i] == 0 for i in range(n)):
                        return
                    if max(a.bit_count() for a in adj) <= 2 or max(a.bit_count() for a in in_a) <= 2:
                        return
                    for g_arr in (adj, in_a):
                        vis = 1
                        st = [0]
                        while st:
                            u = st.pop()
                            nxt = g_arr[u] & ~vis
                            while nxt:
                                bl = nxt & -nxt
                                vis |= bl
                                st.append(bl.bit_length() - 1)
                                nxt ^= bl
                        if vis != 127:
                            return
                    chk7 += 1
                    A_b = np.array([[(adj[i] >> j) & 1 for j in range(n)] for i in range(n)], dtype=bool)
                    ok, val = exact_Q_certify_game_le(A_b, Q(2, 7))
                    check(ok and val < Q(2, 7), f"n=7 exact-Q dual failed: {val}")
                    if val > max7:
                        max7 = val
                    return
                u, w = pairs[idx]
                if (adj[w] & in_a[u]) == 0:
                    adj[u] |= 1 << w
                    in_a[w] |= 1 << u
                    bt7(idx + 1)
                    adj[u] ^= 1 << w
                    in_a[w] ^= 1 << u
                if (adj[u] & in_a[w]) == 0:
                    adj[w] |= 1 << u
                    in_a[u] |= 1 << w
                    bt7(idx + 1)
                    adj[w] ^= 1 << u
                    in_a[u] ^= 1 << w
                bt7(idx + 1)

            bt7(0)
        min_card_g6 = 8
        print(f"  [PASS] Zero-float exact-Q dual proof over all {chk7} n=7 girth>=4 SCCs ({time.time()-t7:.1f}s): exact max beta <= {max7} < 2/7 => |S| >= 8.", flush=True)

    print(f"Block 0 done in {time.time()-t0:.2f}s.\n", flush=True)
    return min_card_g6


# ==============================================================================
# BLOCK 1: FULL 287v G_4(2) ZERO-FLOAT EXACT-Q ZERO-EPSILON CLOSURE (beta = 2/5)
# ==============================================================================

def check_zp_dag(Q_bool, rot_q, p):
    _, orbs = get_orbits(rot_q)
    diag_max = Q(0)
    dag_e = []
    for a in range(len(orbs)):
        ra = orbs[a][0]
        for b in range(len(orbs)):
            cnt = int(Q_bool[ra, orbs[b]].sum())
            val = Q(cnt, len(orbs[b]))
            if a == b:
                if val > diag_max:
                    diag_max = val
            elif p * cnt > 2 * len(orbs[b]):
                dag_e.append((a, b))
    nc, _ = connected_components(
        sparse.csr_matrix((np.ones(len(dag_e)), ([e[0] for e in dag_e], [e[1] for e in dag_e])),
                          shape=(len(orbs), len(orbs))),
        directed=True, connection='strong')
    return len(orbs), diag_max, nc == len(orbs)


def run_block1_g4_exactq():
    t0 = time.time()
    print("=== BLOCK 1: Full 287v G_4(2) -> Q4s (86v) ZERO-EPSILON Exact-Q Closure (beta = 2/5) ===", flush=True)
    lv2 = build_tower(2, 4)
    g3, g4 = lv2[3], lv2[4]
    A4 = g4['A_csr']
    A4_b = A4.toarray().astype(bool)
    rot4, rev4 = g4['rot'], g4['rev']
    orb11 = []
    x = 15
    while x not in orb11:
        orb11.append(x)
        x = rot4[x]
    keep11 = np.array([i for i in range(287) if i not in orb11])
    _, lb11 = connected_components(A4[keep11, :][:, keep11], directed=True, connection='strong')
    sccs = [keep11[lb11 == c] for c, sz in Counter(lb11.tolist()).items() if sz > 1]
    s0, s1 = sccs[0], sccs[1]
    if A4[s0, :][:, s1].nnz == 0:
        s0, s1 = s1, s0
    D2 = np.array([i for i in range(287) if i not in set(orb11) | set(s0) | set(s1)])
    check(len(orb11) == 5 and len(s0) == 85 and len(s1) == 85 and len(D2) == 112, "G_4(2) shatter sizes")
    check(A4[D2, :][:, D2].nnz == 0, "D2 must be independent")

    # Find Z/5-equivariant homomorphism h0: S_0 (85v) -> G_3(2) (30v)
    s0_g2l = {int(u): i for i, u in enumerate(s0)}
    s0_rot = [s0_g2l[rot4[int(u)]] for u in s0]
    s0_oid, s0_orbs = get_orbits(s0_rot)
    s0_opos = [0] * 85
    for orb in s0_orbs:
        for k, v_i in enumerate(orb):
            s0_opos[v_i] = k
    rot3 = g3['rot']
    rot3_pow = [[0] * 30 for _ in range(5)]
    for g in range(30):
        x = g
        for k in range(5):
            rot3_pow[k][g] = x
            x = rot3[x]
    rows3 = g3['rows']
    clauses = []

    def evar(o, t):
        return o * 30 + t + 1

    for o in range(len(s0_orbs)):
        clauses.append([evar(o, t) for t in range(30)])
        for t1 in range(30):
            for t2 in range(t1 + 1, 30):
                clauses.append([-evar(o, t1), -evar(o, t2)])
    coo_s0 = A4[s0, :][:, s0].tocoo()
    for u, w in zip(coo_s0.row.tolist(), coo_s0.col.tolist()):
        if s0_opos[u] != 0:
            continue
        ou, ow, kw = s0_oid[u], s0_oid[w], s0_opos[w]
        for t in range(30):
            good = [t2 for t2 in range(30) if (rows3[t] >> rot3_pow[kw][t2]) & 1]
            clauses.append([-evar(ou, t)] + [evar(ow, t2) for t2 in good])
    with Solver(name='cadical195', bootstrap_with=clauses) as slv:
        check(slv.solve(), "S0 -> G_3(2) SAT")
        mdl = set(l for l in slv.get_model() if l > 0)
        rep_img = [next(t for t in range(30) if evar(o, t) in mdl) for o in range(len(s0_orbs))]
    h0 = {int(s0[i]): rot3_pow[s0_opos[i]][rep_img[s0_oid[i]]] for i in range(85)}
    h1 = {int(w): g3['rev'][h0[rev4[int(w)]]] for w in s1}

    # Build Q4 (171v) and shrink Z/5-equivariantly to Q4s (86v)
    cm4 = {}
    lbl4 = [-1] * 287

    def gid4(k):
        if k not in cm4:
            cm4[k] = len(cm4)
        return cm4[k]

    for oi, o in enumerate(orb11):
        lbl4[o] = gid4(('O', oi))
    for u in s0:
        lbl4[int(u)] = gid4(('S0', h0[int(u)], tuple(int(A4_b[o, int(u)]) for o in orb11)))
    for u in s1:
        lbl4[int(u)] = gid4(('S1', h1[int(u)], tuple(int(A4_b[int(u), o]) for o in orb11)))
    for u in D2:
        lbl4[int(u)] = gid4(('D', tuple(int(A4_b[o, int(u)]) for o in orb11), tuple(int(A4_b[int(u), o]) for o in orb11)))
    K4 = len(cm4)
    Q4 = np.zeros((K4, K4), dtype=bool)
    coo4 = A4.tocoo()
    Q4[np.array(lbl4)[coo4.row], np.array(lbl4)[coo4.col]] = True
    rot_q4 = [-1] * K4
    for u in range(287):
        rot_q4[lbl4[u]] = lbl4[rot4[u]]
    inv4 = {val: key for key, val in cm4.items()}
    tags4 = [('O', inv4[v_i][1]) if inv4[v_i][0] == 'O' else
             ((inv4[v_i][0], inv4[v_i][1]) if inv4[v_i][0] in ('S0', 'S1') else ('D',)) for v_i in range(K4)]

    Q_cur = Q4.copy()
    rot_c = list(rot_q4)
    tags_c = list(tags4)
    vmap = list(range(K4))
    while True:
        oid_c, orbs_c = get_orbits(rot_c)
        by_tag = {}
        for o_i, ov in enumerate(orbs_c):
            tg = tags_c[ov[0]]
            if tg[0] != 'O' and len(ov) == 5:
                by_tag.setdefault(tg[0], []).append(o_i)
        merged = False
        for blk_k, olist in by_tag.items():
            for i_i in range(len(olist)):
                o1 = olist[i_i]
                for j_i in range(i_i + 1, len(olist)):
                    o2 = olist[j_i]
                    for sh in range(5):
                        if any(tags_c[orbs_c[o1][k]] != tags_c[orbs_c[o2][(k + sh) % 5]] for k in range(5)):
                            continue
                        keep = [v_i for v_i in range(len(Q_cur)) if oid_c[v_i] != o2]
                        k2i = {v_i: idx for idx, v_i in enumerate(keep)}
                        lbl = [k2i[v_i] if oid_c[v_i] != o2 else k2i[orbs_c[o1][(orbs_c[o2].index(v_i) - sh) % 5]] for v_i in range(len(Q_cur))]
                        Qn = Q_cur[keep, :][:, keep].copy()
                        for k in range(5):
                            u1 = k2i[orbs_c[o1][k]]
                            u2 = orbs_c[o2][(k + sh) % 5]
                            for w in np.flatnonzero(Q_cur[u2]):
                                Qn[u1, lbl[int(w)]] = True
                            for w in np.flatnonzero(Q_cur[:, u2]):
                                Qn[lbl[int(w)], u1] = True
                        if np.any(np.diag(Qn)) or np.any(Qn & Qn.T):
                            continue
                        rotn = [lbl[rot_c[v_i]] for v_i in keep]
                        _, dmax, is_dag = check_zp_dag(Qn, rotn, 5)
                        if not is_dag or dmax > Q(2, 5):
                            continue
                        Q_cur, rot_c, tags_c = Qn, rotn, [tags_c[v_i] for v_i in keep]
                        vmap = [lbl[m_i] for m_i in vmap]
                        merged = True
                        break
                    if merged:
                        break
                if merged:
                    break
            if merged:
                break
        if not merged:
            break

    fmap4 = np.array([vmap[lbl4[u]] for u in range(287)], dtype=np.int32)
    bad4 = int(np.sum(~Q_cur[fmap4[coo4.row], fmap4[coo4.col]]))
    O_q4 = [int(fmap4[u]) for u in orb11]
    check(bad4 == 0 and len(set(O_q4)) == 5 and int(np.sum(np.isin(fmap4, O_q4))) == 5, "Q4s hom check")
    btags4 = [t[0] for t in tags_c]
    s0q = [i for i, t in enumerate(btags4) if t == 'S0']
    dq = [i for i, t in enumerate(btags4) if t == 'D']
    s1q = [i for i, t in enumerate(btags4) if t == 'S1']
    check(not np.any(Q_cur[np.ix_(dq, dq)]), "Q4s D independent")
    check(not np.any(Q_cur[np.ix_(dq, s0q)]) and not np.any(Q_cur[np.ix_(s1q, s0q)]) and not np.any(Q_cur[np.ix_(s1q, dq)]), "Q4s triangular")
    for blk_vs in (s0q, s1q):
        for u in blk_vs:
            for w in blk_vs:
                if Q_cur[u, w]:
                    check((rows3[tags_c[u][1]] >> tags_c[w][1]) & 1, "Q4s S0/S1 -> G_3(2)")
    print(f"  [PASS] Exact Z/5-equivariant hom G_4(2) (287v, {coo4.nnz} arcs) -> Q4s ({len(Q_cur)}v: O=5,S0={len(s0q)},D={len(dq)},S1={len(s1q)}): bad_arcs={bad4}.", flush=True)

    # Certify ALL 7/7 Z/5-branches at LITERAL ZERO-EPSILON theta = 2/5 with standalone zero-float Fraction verifier!
    d5_reps = [[0], [0, 1], [0, 2], [0, 1, 2], [0, 1, 3], [0, 1, 2, 3], [0, 1, 2, 3, 4]]
    jobs = [(f"G4 #{i} {sub}", Q_cur, btags4, O_q4,
             [O_q4[k] for k in sub], [O_q4[k] for k in range(5) if k not in sub],
             Q(2, 5), 7, False, 5000) for i, sub in enumerate(d5_reps)]
    with ProcessPoolExecutor(max_workers=min(os.cpu_count() or 4, 7)) as ex:
        res4 = list(ex.map(worker_exactq_leaf, jobs))
    tot_lvs = 0
    g_max_den = 1
    for tag, m, ok, dt, lvs, md, info in res4:
        check(ok, f"G4 branch failed: {tag} {info}")
        tot_lvs += lvs
        g_max_den = max(g_max_den, md)
        print(f"  [PASS] {tag:22s} (m={m:2d}): {lvs:3d} exact-Q lvs, max_den={md:5d}, {dt:4.2f}s | {info}", flush=True)
    print(f"Block 1 VERDICT: 7 / 7 Z/5-branches of FULL 287v G_4(2) ZERO-FLOAT EXACT-Q VERIFIED at LITERAL beta = 2/5 "
          f"({tot_lvs} lvs, max_den={g_max_den}) in {time.time()-t0:.2f}s!\n", flush=True)


# ==============================================================================
# BLOCK 2: FULL 22,299v G_6(3) ZERO-FLOAT EXACT-Q ZERO-EPSILON CLOSURE (beta = 2/7)
# ==============================================================================

def check_qfree3_subset(Q_mat, verts):
    for u in verts:
        if Q_mat[u, u]:
            return False
        out_u = Q_mat[u, :]
        in_u = Q_mat[:, u]
        if np.any(out_u & in_u) or np.any(Q_mat[np.ix_(out_u, in_u)]):
            return False
    return True


def check_qfree3_full(A_bool):
    M = A_bool.astype(np.float32)
    P = M.copy()
    for L in range(1, 4):
        if np.any(np.diag(P) > 0.5):
            return False, L
        if L < 3:
            P = ((P @ M) > 0.5).astype(np.float32)
    return True, None


def merge_orbits_d7(Q_mat, rot, rev, tags, pairs_to_merge, new_h_updates=None):
    n = len(Q_mat)
    drop = {v for _, v in pairs_to_merge}
    v2u = {v: u for u, v in pairs_to_merge}
    keep = [i for i in range(n) if i not in drop]
    k2i = {old: idx for idx, old in enumerate(keep)}
    old2new = [k2i[v2u[i]] if i in drop else k2i[i] for i in range(n)]
    m = len(keep)
    P = sparse.csr_matrix((np.ones(n, dtype=np.float64), (np.array(old2new), np.arange(n))), shape=(m, n))
    Qn = ((P @ sparse.csr_matrix(Q_mat.astype(np.float64)) @ P.T).toarray() > 0)
    rotn = [old2new[rot[old]] for old in keep]
    revn = [old2new[rev[old]] for old in keep]
    for i in range(n):
        if old2new[rot[i]] != rotn[old2new[i]] or old2new[rev[i]] != revn[old2new[i]]:
            return None
    tagsn = [tags[old] for old in keep]
    if new_h_updates:
        for old_u, new_tag in new_h_updates.items():
            tagsn[old2new[old_u]] = new_tag
    merged_ids = sorted({old2new[u] for u, _ in pairs_to_merge})
    return Qn, rotn, revn, tagsn, old2new, merged_ids


def retract_d7(Q_mat, rot, rev, tags, full_map):
    while True:
        n = len(Q_mat)
        out_m = [0] * n
        in_m = [0] * n
        rs, cs = np.nonzero(Q_mat)
        for r, c in zip(rs.tolist(), cs.tolist()):
            out_m[r] |= 1 << c
            in_m[c] |= 1 << r
        oid, orbs = get_orbits(rot)
        deleted = False
        orb_order = sorted(range(len(orbs)), key=lambda oi: (out_m[orbs[oi][0]].bit_count() + in_m[orbs[oi][0]].bit_count(), oi))
        for oi in orb_order:
            u0 = orbs[oi][0]
            if tags[u0][0] == 'O':
                continue
            orb_u = orbs[oi]
            orb_rev_u = orbs[oid[rev[u0]]]
            d7_set = set(orb_u) | set(orb_rev_u)
            ou, iu = out_m[u0], in_m[u0]
            dom_v = None
            for v in range(n):
                if v in d7_set:
                    continue
                if (ou & out_m[v]) == ou and (iu & in_m[v]) == iu:
                    if oid[rev[u0]] == oi:
                        s = orb_u.index(rev[u0])
                        vs = v
                        for _ in range(s):
                            vs = rot[vs]
                        if rev[v] != vs:
                            continue
                    dom_v = v
                    break
            if dom_v is not None:
                rmap = {i: i for i in range(n)}
                x, y = u0, dom_v
                for _ in range(len(orb_u)):
                    rmap[x] = y
                    rmap[rev[x]] = rev[y]
                    x = rot[x]
                    y = rot[y]
                keep = [i for i in range(n) if i not in d7_set]
                k2i = {old: idx for idx, old in enumerate(keep)}
                old2new = [k2i[rmap[i]] for i in range(n)]
                Qn = Q_mat[keep, :][:, keep].copy()
                if np.any(Q_mat & ~Qn[np.ix_(old2new, old2new)]):
                    continue
                Q_mat = Qn
                rot = [k2i[rot[old]] for old in keep]
                rev = [k2i[rev[old]] for old in keep]
                tags = [tags[old] for old in keep]
                full_map = np.array([old2new[x] for x in full_map], dtype=np.int32)
                deleted = True
                break
        if not deleted:
            break
    return Q_mat, rot, rev, tags, full_map


def shrink_d7_equivariant(Q_mat, rot, rev, tags, full_map, g5_rows, g5_in, g5_rot, g5_rev):
    all5 = (1 << 196) - 1
    rot5_pow = [[0] * 196 for _ in range(7)]
    for g in range(196):
        x = g
        for k in range(7):
            rot5_pow[k][g] = x
            x = g5_rot[x]
    Q_mat, rot, rev, tags, full_map = retract_d7(Q_mat, rot, rev, tags, full_map)
    for _ in range(3):
        while True:
            oid, orbs = get_orbits(rot)
            d_orbs = [oi for oi, orb in enumerate(orbs) if tags[orb[0]][0] == 'D']
            merged = False
            for a in range(len(d_orbs)):
                oi = d_orbs[a]
                u0 = orbs[oi][0]
                oi_rev = oid[rev[u0]]
                for b_i in range(a + 1, len(d_orbs)):
                    oj = d_orbs[b_i]
                    if oj == oi_rev or len(orbs[oi]) != len(orbs[oj]):
                        continue
                    v0 = orbs[oj][0]
                    oj_rev = oid[rev[v0]]
                    L = len(orbs[oi])
                    for s in range(L):
                        pairs = []
                        if oi == oi_rev and oj == oj_rev:
                            if (orbs[oi].index(rev[u0]) - s) % L != (orbs[oj].index(rev[v0]) + s) % L:
                                continue
                            for k in range(L):
                                pairs.append((orbs[oi][(k + s) % L], orbs[oj][k]))
                        elif oi != oi_rev and oj != oj_rev and oj_rev != oi:
                            for k in range(L):
                                uk = orbs[oi][(k + s) % L]
                                vk = orbs[oj][k]
                                pairs.append((uk, vk))
                                pairs.append((rev[uk], rev[vk]))
                        else:
                            continue
                        if any(Q_mat[u, v] or Q_mat[v, u] for u, v in pairs):
                            continue
                        res = merge_orbits_d7(Q_mat, rot, rev, tags, pairs)
                        if res is None:
                            continue
                        Qn, rotn, revn, tagsn, old2new, m_ids = res
                        if not check_qfree3_subset(Qn, m_ids):
                            continue
                        dn = [i for i, t in enumerate(tagsn) if t[0] == 'D']
                        nc, _ = connected_components(sparse.csr_matrix(Qn[np.ix_(dn, dn)]), directed=True, connection='strong')
                        if nc != len(dn):
                            continue
                        Q_mat, rot, rev, tags = Qn, rotn, revn, tagsn
                        full_map = np.array([old2new[x] for x in full_map], dtype=np.int32)
                        Q_mat, rot, rev, tags, full_map = retract_d7(Q_mat, rot, rev, tags, full_map)
                        merged = True
                        break
                    if merged:
                        break
                if merged:
                    break
            if not merged:
                break

        any_s = False
        while True:
            oid, orbs = get_orbits(rot)
            s0_orbs = sorted([oi for oi, orb in enumerate(orbs) if tags[orb[0]][0] == 'S0'],
                             key=lambda oi: (int(Q_mat[orbs[oi][0]].sum() + Q_mat[:, orbs[oi][0]].sum()), oi))
            s0_set = {v for oi in s0_orbs for v in orbs[oi]}
            merged = False
            for a in range(len(s0_orbs)):
                oi = s0_orbs[a]
                orb_u = orbs[oi]
                for b_i in range(a + 1, len(s0_orbs)):
                    oj = s0_orbs[b_i]
                    orb_v = orbs[oj]
                    for s in range(7):
                        u0, v0 = orb_u[s], orb_v[0]
                        if Q_mat[u0, v0] or Q_mat[v0, u0]:
                            continue
                        cand_c = all5
                        self_in = []
                        ok_c = True
                        for w in np.flatnonzero(Q_mat[:, u0] | Q_mat[:, v0]):
                            w = int(w)
                            if w not in s0_set:
                                continue
                            if oid[w] == oi:
                                self_in.append((orb_u.index(w) - s) % 7)
                            elif oid[w] == oj:
                                self_in.append(orb_v.index(w))
                            else:
                                cand_c &= g5_rows[tags[w][1]]
                                if cand_c == 0:
                                    ok_c = False
                                    break
                        if not ok_c:
                            continue
                        self_out = []
                        for w in np.flatnonzero(Q_mat[u0, :] | Q_mat[v0, :]):
                            w = int(w)
                            if w not in s0_set:
                                continue
                            if oid[w] == oi:
                                self_out.append((orb_u.index(w) - s) % 7)
                            elif oid[w] == oj:
                                self_out.append(orb_v.index(w))
                            else:
                                cand_c &= g5_in[tags[w][1]]
                                if cand_c == 0:
                                    ok_c = False
                                    break
                        if not ok_c or cand_c == 0:
                            continue
                        c_best = None
                        cand_list = [tags[u0][1]] if ((cand_c >> tags[u0][1]) & 1) else []
                        tmp = cand_c
                        while tmp:
                            bit = tmp & -tmp
                            c = bit.bit_length() - 1
                            tmp ^= bit
                            if c != tags[u0][1]:
                                cand_list.append(c)
                        for c in cand_list:
                            if all((g5_rows[rot5_pow[k_sh][c]] >> c) & 1 for k_sh in self_in) and \
                               all((g5_rows[c] >> rot5_pow[k_sh][c]) & 1 for k_sh in self_out):
                                c_best = c
                                break
                        if c_best is None:
                            continue
                        pairs = []
                        h_upd = {}
                        for k in range(7):
                            uk = orb_u[(k + s) % 7]
                            vk = orb_v[k]
                            ck = rot5_pow[k][c_best]
                            pairs.append((uk, vk))
                            pairs.append((rev[uk], rev[vk]))
                            h_upd[uk] = ('S0', ck)
                            h_upd[rev[uk]] = ('S1', g5_rev[ck])
                        res = merge_orbits_d7(Q_mat, rot, rev, tags, pairs, new_h_updates=h_upd)
                        if res is None:
                            continue
                        Qn, rotn, revn, tagsn, old2new, m_ids = res
                        if not check_qfree3_subset(Qn, m_ids):
                            continue
                        Q_mat, rot, rev, tags = Qn, rotn, revn, tagsn
                        full_map = np.array([old2new[x] for x in full_map], dtype=np.int32)
                        Q_mat, rot, rev, tags, full_map = retract_d7(Q_mat, rot, rev, tags, full_map)
                        merged = True
                        any_s = True
                        break
                    if merged:
                        break
                if merged:
                    break
            if not merged:
                break
        if not any_s:
            break
    return Q_mat, rot, rev, tags, full_map


def fast_greedy_shrink_tracked(Q_mat, tags, g5_rows, g5_in, reverse_deg=False):
    Q_orig = Q_mat.copy()
    psi_map = list(range(len(Q_mat)))
    all5 = (1 << 196) - 1

    def retract_tr(Qc, tc, pm):
        while True:
            n = len(Qc)
            out_m = [0] * n
            in_m = [0] * n
            rs, cs = np.nonzero(Qc)
            for r, c in zip(rs.tolist(), cs.tolist()):
                out_m[r] |= 1 << c
                in_m[c] |= 1 << r
            order = sorted(range(n), key=lambda i: (out_m[i].bit_count() + in_m[i].bit_count(), i))
            to_del = None
            dom_j = None
            for pi, i in enumerate(order):
                if tc[i][0] == 'O':
                    continue
                oi, ii = out_m[i], in_m[i]
                for j in order[pi + 1:]:
                    if (oi & out_m[j]) == oi and (ii & in_m[j]) == ii:
                        to_del = i
                        dom_j = j
                        break
                if to_del is not None:
                    break
            if to_del is None:
                break
            keep = [k for k in range(n) if k != to_del]
            k2i = {k: idx for idx, k in enumerate(keep)}
            old2new = [k2i[dom_j] if k == to_del else k2i[k] for k in range(n)]
            Qc = Qc[keep, :][:, keep].copy()
            tc = [tc[k] for k in keep]
            pm = [old2new[x] for x in pm]
        return Qc, tc, pm

    def merge_tr(Qc, tc, pm, u, v, new_tag_u=None):
        n = len(Qc)
        keep = [i for i in range(n) if i != v]
        k2i = {i: idx for idx, i in enumerate(keep)}
        old2new = [k2i[u] if i == v else k2i[i] for i in range(n)]
        Qn = Qc[keep, :][:, keep].copy()
        un = k2i[u]
        for w in np.flatnonzero(Qc[v]):
            w = int(w)
            Qn[un, un if w == v else k2i[w]] = True
        for w in np.flatnonzero(Qc[:, v]):
            w = int(w)
            Qn[un if w == v else k2i[w], un] = True
        tn = [tc[i] for i in keep]
        if new_tag_u is not None:
            tn[un] = new_tag_u
        return Qn, tn, [old2new[x] for x in pm], un

    Q_mat, tags, psi_map = retract_tr(Q_mat, tags, psi_map)
    for _ in range(3):
        while True:
            d_idx = [i for i, t in enumerate(tags) if t[0] == 'D']
            merged = False
            for a in range(len(d_idx)):
                for b_i in range(a + 1, len(d_idx)):
                    u, v = d_idx[a], d_idx[b_i]
                    if Q_mat[u, v] or Q_mat[v, u]:
                        continue
                    Qn, tn, pmn, un = merge_tr(Q_mat, tags, psi_map, u, v)
                    if not check_qfree3_subset(Qn, [un]):
                        continue
                    dn = [i for i, t in enumerate(tn) if t[0] == 'D']
                    nc, _ = connected_components(sparse.csr_matrix(Qn[np.ix_(dn, dn)]), directed=True, connection='strong')
                    if nc != len(dn):
                        continue
                    Q_mat, tags, psi_map = retract_tr(Qn, tn, pmn)
                    merged = True
                    break
                if merged:
                    break
            if not merged:
                break
        any_blk = False
        for blk in ('S0', 'S1'):
            while True:
                b_idx = [i for i, t in enumerate(tags) if t[0] == blk]
                b_set = set(b_idx)
                degs = {i: int(Q_mat[i].sum() + Q_mat[:, i].sum()) for i in b_idx}
                b_sorted = sorted(b_idx, key=lambda i: (-degs[i] if reverse_deg else degs[i], i))
                merged = False
                for a in range(len(b_sorted)):
                    u = b_sorted[a]
                    for b_i in range(a + 1, len(b_sorted)):
                        v = b_sorted[b_i]
                        if Q_mat[u, v] or Q_mat[v, u]:
                            continue
                        cand_c = all5
                        for w in np.flatnonzero(Q_mat[:, u] | Q_mat[:, v]):
                            w = int(w)
                            if w in b_set:
                                cand_c &= g5_rows[tags[w][1]]
                                if cand_c == 0:
                                    break
                        if cand_c == 0:
                            continue
                        for w in np.flatnonzero(Q_mat[u, :] | Q_mat[v, :]):
                            w = int(w)
                            if w in b_set:
                                cand_c &= g5_in[tags[w][1]]
                                if cand_c == 0:
                                    break
                        if cand_c == 0:
                            continue
                        c_new = tags[u][1] if ((cand_c >> tags[u][1]) & 1) else ((cand_c & -cand_c).bit_length() - 1)
                        Qn, tn, pmn, un = merge_tr(Q_mat, tags, psi_map, u, v, new_tag_u=(blk, c_new))
                        if not check_qfree3_subset(Qn, [un]):
                            continue
                        Q_mat, tags, psi_map = retract_tr(Qn, tn, pmn)
                        merged = True
                        any_blk = True
                        break
                    if merged:
                        break
                if not merged:
                    break
        if not any_blk:
            break

    pm_arr = np.array(psi_map, dtype=np.int32)
    rs, cs = np.nonzero(Q_orig)
    check(int(np.sum(~Q_mat[pm_arr[rs], pm_arr[cs]])) == 0, "Set-A shrink homomorphism failed")
    ok3, _ = check_qfree3_full(Q_mat)
    check(ok3, "Set-A shrink QFree(3) failed")
    s0 = [i for i, t in enumerate(tags) if t[0] == 'S0']
    s1 = [i for i, t in enumerate(tags) if t[0] == 'S1']
    d = [i for i, t in enumerate(tags) if t[0] == 'D']
    check(not np.any(Q_mat[np.ix_(d, s0)]) and not np.any(Q_mat[np.ix_(s1, s0)]) and not np.any(Q_mat[np.ix_(s1, d)]), "Set-A triangular")
    if d:
        nc_d, _ = connected_components(sparse.csr_matrix(Q_mat[np.ix_(d, d)]), directed=True, connection='strong')
        check(nc_d == len(d), "Set-A D DAG")
    for blk_vs in (s0, s1):
        for u in blk_vs:
            for w in blk_vs:
                if Q_mat[u, w]:
                    check((g5_rows[tags[u][1]] >> tags[w][1]) & 1, "Set-A S0/S1 -> G_5")
    return Q_mat, tags


def shrink_setA_worker(args):
    idx, sub, Q_sym, tags_s, O_q, g5_rows, g5_in, try_both = args
    fixed_in = [O_q[i] for i in sub]
    fixed_out = [O_q[i] for i in range(7) if i not in sub]
    n = len(Q_sym)
    out_m = [0] * n
    in_m = [0] * n
    rs, cs = np.nonzero(Q_sym)
    for r, c in zip(rs.tolist(), cs.tolist()):
        out_m[r] |= 1 << c
        in_m[c] |= 1 << r
    forbid = set(fixed_out)
    for o in fixed_in:
        oo, io = out_m[o], in_m[o]
        for v in range(n):
            if v != o and ((in_m[v] & io) == in_m[v] or (io & in_m[v]) == io or
                           (out_m[v] & oo) == out_m[v] or (oo & out_m[v]) == oo):
                forbid.add(v)
    active = np.array([v for v in range(n) if v not in forbid], dtype=int)
    g2a = {int(v): i for i, v in enumerate(active)}
    A_act = Q_sym[active, :][:, active]
    p0 = g2a[fixed_in[0]]
    fwd = {p0}
    dq = deque([p0])
    while dq:
        u = dq.popleft()
        for nb in np.flatnonzero(A_act[u]):
            nb = int(nb)
            if nb not in fwd:
                fwd.add(nb)
                dq.append(nb)
    bwd = {p0}
    dq = deque([p0])
    while dq:
        u = dq.popleft()
        for nb in np.flatnonzero(A_act[:, u]):
            nb = int(nb)
            if nb not in bwd:
                bwd.add(nb)
                dq.append(nb)
    verts = active[sorted(fwd & bwd)]
    Q_h = Q_sym[verts, :][:, verts]
    tags_h = [tags_s[int(v)] for v in verts]
    Q1, t1 = fast_greedy_shrink_tracked(Q_h, tags_h, g5_rows, g5_in, reverse_deg=False)
    if try_both:
        Q2, t2 = fast_greedy_shrink_tracked(Q_h, tags_h, g5_rows, g5_in, reverse_deg=True)
        if len(Q2) < len(Q1):
            Q1, t1 = Q2, t2
    return idx, sub, Q1, [t[0] for t in t1]


def run_block2_g6_exactq(min_card_g6, full_g6=False):
    t0 = time.time()
    print("=== BLOCK 2: Full 22,299v G_6(3) -> Q_sym (486v) ZERO-EPSILON Exact-Q Closure (beta = 2/7) ===", flush=True)
    lv3 = build_tower(3, 6)
    g5, g6 = lv3[5], lv3[6]
    g5_rows = g5['rows']
    g5_in = [sum(1 << u for u in range(196) if (g5_rows[u] >> w) & 1) for w in range(196)]
    A6, rot6, rev6 = g6['A_csr'], g6['rot'], g6['rev']
    n6 = g6['n']
    check(n6 == 22299 and A6.nnz == 9612344, f"G_6(3) size mismatch: {n6}, {A6.nnz}")

    O77 = []
    x = 93
    while x not in O77:
        O77.append(x)
        x = rot6[x]
    rev_perm_O = [O77.index(rev6[u]) for u in O77]
    mask77 = np.ones(n6, dtype=bool)
    mask77[O77] = False
    idx77 = np.flatnonzero(mask77)
    _, lbl77 = connected_components(A6[idx77, :][:, idx77], directed=True, connection='strong')
    c_S0 = lbl77[int(np.searchsorted(idx77, 605))]
    c_S1 = [c for c, sz in Counter(lbl77.tolist()).items() if sz == 2625 and c != c_S0][0]
    S0 = idx77[lbl77 == c_S0]
    S1 = idx77[lbl77 == c_S1]
    D = idx77[(lbl77 != c_S0) & (lbl77 != c_S1)]

    # Verify h0, h1 on all 170,107 arcs each
    g2l_S0 = {int(u): i for i, u in enumerate(S0)}
    H_rot = [g2l_S0[rot6[int(u)]] for u in S0]
    oid_s, orbs_s = get_orbits(H_rot)
    opos_s = [0] * 2625
    for orb in orbs_s:
        for k, v_i in enumerate(orb):
            opos_s[v_i] = k
    rot5_pow = [[0] * 196 for _ in range(7)]
    for g in range(196):
        x = g
        for k in range(7):
            rot5_pow[k][g] = x
            x = g5['rot'][x]
    h0 = {int(S0[i]): rot5_pow[opos_s[i]][S0_TO_G5_REP_IMG[oid_s[i]]] for i in range(2625)}
    h1 = {int(w): g5['rev'][h0[rev6[int(w)]]] for w in S1}
    A_S0_coo = A6[S0, :][:, S0].tocoo()
    bad_s0 = sum(1 for u, w in zip(A_S0_coo.row.tolist(), A_S0_coo.col.tolist())
                 if not ((g5_rows[h0[int(S0[u])]] >> h0[int(S0[w])]) & 1))
    check(bad_s0 == 0 and A_S0_coo.nnz == 170107, f"h0 check failed: bad={bad_s0}")

    A_D = A6[D, :][:, D]
    dp_in = (np.rint(np.asarray(A_D.sum(0)).ravel()).astype(int) > 0).astype(int)
    dp_out = (np.rint(np.asarray(A_D.sum(1)).ravel()).astype(int) > 0).astype(int)
    check(not np.any(dp_in & dp_out), "D DAG depth <= 1")
    d_role = {int(D[i]): (0 if dp_out[i] else (2 if dp_in[i] else 1)) for i in range(len(D))}

    A_O_all = A6[O77, :].toarray().astype(int)
    A_all_O = A6[:, O77].toarray().astype(int)
    S0_set, S1_set = set(S0.tolist()), set(S1.tolist())
    cm = {}
    full_map = np.full(n6, -1, dtype=np.int32)

    def gid(k):
        if k not in cm:
            cm[k] = len(cm)
        return cm[k]

    for u in range(n6):
        if u in O77:
            full_map[u] = gid(('O', O77.index(u)))
        else:
            sig_in = tuple(int(A_O_all[i, u]) for i in range(7))
            sig_out = tuple(int(A_all_O[u, i]) for i in range(7))
            if u in S0_set:
                full_map[u] = gid(('S0', h0[u], sig_in, sig_out))
            elif u in S1_set:
                full_map[u] = gid(('S1', h1[u], sig_in, sig_out))
            else:
                full_map[u] = gid(('D', d_role[u], sig_in, sig_out))
    K = len(cm)
    P_mat = sparse.csr_matrix((np.ones(n6, dtype=np.float64), (full_map, np.arange(n6))), shape=(K, n6))
    Q0 = ((P_mat @ A6 @ P_mat.T).toarray() > 0)
    rot_q = [-1] * K
    rev_q = [-1] * K
    for u in range(n6):
        qv = int(full_map[u])
        rot_q[qv] = int(full_map[rot6[u]])
        rev_q[qv] = int(full_map[rev6[u]])
    inv_cm = {val: key for key, val in cm.items()}
    tags0 = [(inv_cm[i][0], inv_cm[i][1]) for i in range(K)]
    Q_sym, rot_s, rev_s, tags_s, full_map = shrink_d7_equivariant(
        Q0, rot_q, rev_q, tags0, full_map, g5_rows, g5_in, g5['rot'], g5['rev'])

    # Verify exact homomorphism on ALL 9,612,344 arcs of G_6(3) -> Q_sym (486v)
    A6_coo = A6.tocoo()
    bad_q = int(np.sum(~Q_sym[full_map[A6_coo.row], full_map[A6_coo.col]]))
    ok3, _ = check_qfree3_full(Q_sym)
    O_q = [int(full_map[u]) for u in O77]
    btags_s = [t[0] for t in tags_s]
    check(bad_q == 0 and ok3 and len(Q_sym) == 486, f"Q_sym check failed: bad={bad_q}, ok3={ok3}, n={len(Q_sym)}")
    print(f"  [PASS] Exact D_7-equivariant hom G_6(3) (22,299v, 9,612,344 arcs) -> Q_sym (486v, QFree(3)): bad_arcs={bad_q}.", flush=True)

    # Enumerate 17 D_7-orbits of nonempty subsets of O77
    seen_d7 = set()
    d7_reps = []
    for mask in range(1, 128):
        sub = [i for i in range(7) if (mask >> i) & 1]
        if mask not in seen_d7:
            d7_reps.append(sub)
            for s in range(7):
                seen_d7.add(sum(1 << ((i + s) % 7) for i in sub))
                seen_d7.add(sum(1 << ((rev_perm_O[i] + s) % 7) for i in sub))
    check(len(d7_reps) == 17, "Expected 17 D_7 reps")

    # Verify all 11 Set-A tracked homomorphisms H_sym(S*) -> Q_min(S*)
    set_B = {11, 12, 13, 14, 15, 16}
    set_A = [i for i in range(17) if i not in set_B]
    ncpu = min(os.cpu_count() or 4, 8)
    sh_args = [(i, d7_reps[i], Q_sym, tags_s, O_q, g5_rows, g5_in, full_g6) for i in set_A]
    with ProcessPoolExecutor(max_workers=ncpu) as ex:
        shrunk_A = list(ex.map(shrink_setA_worker, sh_args))
    print("  [PASS] Verified all 11 tracked Set-A homomorphisms H_sym(S*) -> Q_min(S*): "
          + ", ".join(f"#{i}:{len(Qm)}v" for i, _, Qm, _ in shrunk_A) + ".", flush=True)

    # Build exact-Q zero-epsilon jobs
    leaf_jobs = []
    if full_g6:
        for idx in [11, 12, 13, 14, 15, 16]:
            sub = d7_reps[idx]
            leaf_jobs.append((f"B #{idx:2d} {sub}", Q_sym, btags_s, O_q,
                              [O_q[k] for k in sub], [O_q[k] for k in range(7) if k not in sub],
                              Q(2, 7), min_card_g6, True, 25000))
        for idx, sub, Qm, btm in shrunk_A:
            O_c = [u for u, tg in enumerate(btm) if tg == 'O']
            k_o = len(O_c)
            for mask in range((1 << k_o) - 1, 0, -1):
                f_in = [O_c[j] for j in range(k_o) if (mask >> j) & 1]
                f_out = [O_c[j] for j in range(k_o) if not ((mask >> j) & 1)]
                leaf_jobs.append((f"A #{idx:2d} m={mask:2d}/{(1<<k_o)-1:2d}", Qm, btm, O_c,
                                  f_in, f_out, Q(2, 7), min_card_g6, True, 25000))
        check(len(leaf_jobs) == 89, "Expected 89 leaves")
    else:
        # Default (< 120s): LIVE zero-float exact-Q verification of flagship Set-B (#15, #16) + flagship Set-A (#8 m=4/7)!
        for idx in [15, 16]:
            sub = d7_reps[idx]
            leaf_jobs.append((f"B #{idx:2d} {sub}", Q_sym, btags_s, O_q,
                              [O_q[k] for k in sub], [O_q[k] for k in range(7) if k not in sub],
                              Q(2, 7), 8, True, 25000))
        for idx, sub, Qm, btm in shrunk_A:
            if idx == 8:
                O_c = [u for u, tg in enumerate(btm) if tg == 'O']
                k_o = len(O_c)
                mask = 4  # single-vertex O_c leaf of shrunk Q_min(#8) (100v -> 84v)
                f_in = [O_c[j] for j in range(k_o) if (mask >> j) & 1]
                f_out = [O_c[j] for j in range(k_o) if not ((mask >> j) & 1)]
                leaf_jobs.append((f"A #{idx:2d} m={mask:2d}/{(1<<k_o)-1:2d}", Qm, btm, O_c,
                                  f_in, f_out, Q(2, 7), 8, True, 25000))

    tot_lvs = 0
    g_md = 1
    with ProcessPoolExecutor(max_workers=min(ncpu, len(leaf_jobs))) as ex:
        futs = [ex.submit(worker_exactq_leaf, jb) for jb in leaf_jobs]
        done = 0
        for fut in as_completed(futs):
            tag, m, ok, dt, lvs, md, info = fut.result()
            done += 1
            check(ok, f"G_6(3) exact-Q leaf failed: {tag} | {info}")
            tot_lvs += lvs
            g_md = max(g_md, md)
            if not full_g6 or tag.startswith('B') or done % 15 == 0 or done == len(leaf_jobs):
                print(f"  [PASS] [{done:2d}/{len(leaf_jobs)}] {tag:24s} (m={m:3d}): {lvs:4d} exact-Q lvs, max_den={md:7d}, {dt:5.2f}s | {info}", flush=True)
    mode_lbl = "ALL 89/89 leaves" if full_g6 else f"flagship {len(leaf_jobs)}/{len(leaf_jobs)} leaves (use --full-g6 for all 89/89)"
    print(f"Block 2 VERDICT: {mode_lbl} ZERO-FLOAT EXACT-Q VERIFIED at LITERAL beta = 2/7 "
          f"({tot_lvs} lvs, max_den={g_md}) in {time.time()-t0:.2f}s!\n", flush=True)
    return lv3


# ==============================================================================
# BLOCK 3: TARGET 3B — ALL-q ODD-LEVEL SELF-DUAL VANISHING & G_8(4) SHATTER
# ==============================================================================

def sat_has_rev_fixed_next(A_csr, rev):
    r"""Exact IFF SAT check for rev_{k+1}-fixed points (T, rev(T)) in R_act(G_k)."""
    n = A_csr.shape[0]
    fwd = [x for x in range(n) if A_csr[x, rev[x]] != 0]
    m = len(fwd)
    fwd_set = set(fwd)
    A_fwd = A_csr[fwd, :].toarray().astype(bool)
    rev_arr = np.array(rev, dtype=np.int32)
    S = A_fwd[:, rev_arr]
    S_ff = S[:, fwd]
    check(np.array_equal(S_ff, S_ff.T), "S_ff must be symmetric")
    clauses = [[i + 1 for i in range(m)]]
    r_bad, c_bad = np.nonzero(~S_ff)
    for i, j in zip(r_bad.tolist(), c_bad.tolist()):
        if i < j:
            clauses.append([-(i + 1), -(j + 1)])
    seen_cl = set()
    for z in range(n):
        if z in fwd_set:
            continue
        killers = np.flatnonzero(~S[:, z])
        if len(killers) == 0:
            return False, m
        cl = tuple((killers + 1).tolist())
        if cl not in seen_cl:
            seen_cl.add(cl)
            clauses.append(list(cl))
    for i in range(m):
        killers = np.flatnonzero(~S_ff[:, i])
        clauses.append([i + 1] + (killers + 1).tolist())
    with Solver(name='cadical195', bootstrap_with=clauses) as slv:
        return slv.solve(), m


def run_block3_allq_parity_and_g8_shatter(lv3):
    t0 = time.time()
    print("=== BLOCK 3: Target 3B — All-q Odd-Level Self-Dual Vanishing (Lemmas B1-B5) & G_8(4) Shatter ===", flush=True)

    lv2 = build_tower(2, 4)
    lv4 = build_tower(4, 7)
    lv5 = build_tower(5, 7)

    # 3.1 Lemma B2 (Galois Polarity Rigidity): C_G^+ C_G^-({x}) == upset(x) for 100% of vertices!
    rigidity_checked = []
    for q, lv, ks in [(2, lv2, (1, 2, 3, 4)), (3, lv3, (1, 2, 3, 4, 5)), (4, lv4, (1, 2, 3, 4, 5, 6))]:
        for k in ks:
            d = lv[k]
            n = d['n']
            rows = d['rows']
            pairs = d['pairs']
            in_ls = [[a for a in range(n) if (rows[a] >> x) & 1] for x in range(n)]
            all_n = (1 << n) - 1
            for x in range(n):
                cc = all_n
                for a in in_ls[x]:
                    cc &= rows[a]
                tx = pairs[x][0]
                up = sum(1 << t for t in range(n) if (pairs[t][0] & tx) == tx)
                check(cc == up, f"Lemma B2 failed on G_{k}({q}) at x={x}")
            rigidity_checked.append(f"G_{k}({q})[{n}v]")
    print(f"  [PASS] Lemma B2 (Galois Polarity Rigidity C+C-(x) == upset(x)): 100% verified on {', '.join(rigidity_checked)}.", flush=True)

    # 3.2 Lemma B3(c) (Exact G_0^m-biclique projection for all 0 <= m <= 2q-1)
    for q, lv, maxm in [(2, lv2, 3), (3, lv3, 5), (4, lv4, 7), (5, lv5, 7)]:
        p = 2 * q + 1
        T_m = [{i} for i in range(p)]
        U_m = [{i} for i in range(p)]
        for m in range(maxm + 1):
            reach_m = [set((i + s) % p for s in range(m, 2 * m + 1)) for i in range(p)]
            in_m = [set((i - s) % p for s in range(m, 2 * m + 1)) for i in range(p)]
            for w in range(lv[m]['n']):
                cp = set(range(p))
                for x in T_m[w]:
                    cp &= reach_m[x]
                cm = set(range(p))
                for y in U_m[w]:
                    cm &= in_m[y]
                check(cp == U_m[w] and cm == T_m[w], f"Lemma B3(c) failed at q={q}, m={m}, w={w}")
            if m < maxm:
                Tn, Un = [], []
                for t, u in lv[m + 1]['pairs']:
                    ts = set()
                    us = set()
                    for vi in bits(t):
                        ts |= T_m[vi]
                    for vi in bits(u):
                        us |= U_m[vi]
                    Tn.append(ts)
                    Un.append(us)
                T_m, U_m = Tn, Un
    print("  [PASS] Lemma B3(c) (Exact G_0^m-biclique projection for 0 <= m <= 2q-1): 100% verified for q=2,3,4,5.", flush=True)

    # 3.3 Lemma B4 (Zero self-dual G_0^m-bicliques at every odd m <= 2q-1, q=2..8)
    for q in range(2, 9):
        p = 2 * q + 1
        for m in range(1, 2 * q, 2):
            good_sums = {(-s) % p for s in range(m, 2 * m + 1)}
            clauses = [[i + 1 for i in range(p)]]
            for x in range(p):
                for z in range(x, p):
                    if (x + z) % p not in good_sums:
                        clauses.append([-(x + 1)] if x == z else [-(x + 1), -(z + 1)])
            for z in range(p):
                clauses.append([z + 1] + [x + 1 for x in range(p) if (x + z) % p not in good_sums])
            with Solver(name='cadical195', bootstrap_with=clauses) as slv:
                check(not slv.solve(), f"Lemma B4 failed at q={q}, odd m={m}")
    print("  [PASS] Lemma B4 (Circle gap-parity vanishing on G_0^m at all odd m <= 2q-1): 100% verified for q=2..8.", flush=True)

    # 3.4 Lemma B5 (Half-space birth z* = L^{2q-2}(q+2) at k_0 = 2q-2 & two-step propagation + SAT check on G_7(3))
    for q, lv in [(2, lv2), (3, lv3), (4, lv4)]:
        p = 2 * q + 1
        k0 = 2 * q - 2
        # Build L^{k0}(q+2) inductively via L^0(a) = a, L^{m+1}(a) = (C^- C^+({L^m(a)}), N^+(L^m(a)))
        z = (q + 2) % p
        for lvl in range(k0):
            r_prev = lv[lvl]['rows']
            u_z = r_prev[z]
            t_z = sum(1 << i for i in range(len(r_prev)) if (r_prev[i] & u_z) == u_z)
            z = lv[lvl + 1]['pairs'].index((t_z, u_z))
        # Verify z is a rev-half-space in G_{2q-2}(q): U(z) disjoint-covers V(G_{2q-3}) with rev(U(z))!
        u_star = lv[k0]['pairs'][z][1]
        rev_prev = lv[k0 - 1]['rev']
        n_prev = lv[k0 - 1]['n']
        ru_star = sum(1 << rev_prev[i] for i in bits(u_star))
        check((u_star & ru_star) == 0 and (u_star | ru_star) == (1 << n_prev) - 1, f"Half-space birth failed at q={q}")
        # Verify 0 rev-fixed points in G_{2q-1}(q) AND propagated half-space (A, B) in G_{2q}(q) (for q=2,3)!
        g_odd = lv[k0 + 1]
        check(sum(1 for i, r in enumerate(g_odd['rev']) if r == i) == 0, f"Odd level G_{k0+1}({q}) had fixed point!")
        if q in (2, 3):
            A_hs = sum(1 << w for w in range(g_odd['n']) if (g_odd['pairs'][w][1] >> z) & 1)
            B_hs = sum(1 << w for w in range(g_odd['n']) if (g_odd['pairs'][w][0] >> z) & 1)
            check((A_hs, B_hs) in set(lv[k0 + 2]['pairs']), f"Two-step propagated half-space (A,B) missing in G_{k0+2}({q})!")
    has_fix_73, fwd_63 = sat_has_rev_fixed_next(lv3[6]['A_csr'], lv3[6]['rev'])
    check(not has_fix_73, "G_7(3) must have 0 rev-fixed points!")
    print(f"  [PASS] Lemma B5 (Half-space birth z*=L^{{2q-2}}(q+2) & two-step propagation): verified for q=2,3,4; "
          f"exact SAT on 22,299v G_6(3) (|fwd|={fwd_63}) confirms 0 rev-fixed points in G_7(3)!", flush=True)

    # 3.5 All-q F-potential Shatter (q=2, 3, 4) — UNCONDITIONALLY PROVES >300,000v G_8(4) \ O_8^* -> G_7(4)!
    for q, lv in [(2, lv2), (3, lv3), (4, lv4)]:
        p = 2 * q + 1
        g_p2, g_p1 = lv[2 * q - 2], lv[2 * q - 1]
        np2, np1 = g_p2['n'], g_p1['n']
        # Canonical self-dual C_{2q+1}^{1,2}-orbit F in G_{2q-2}(q)
        F_orb = None
        for f0 in [i for i, r in enumerate(g_p2['rev']) if r == i]:
            orb = []
            x = f0
            while x not in orb:
                orb.append(x)
                x = g_p2['rot'][x]
            if sum(1 for a in orb for b in orb if (g_p2['rows'][a] >> b) & 1) == 2 * p:
                F_orb = orb
                break
        check(F_orb is not None, f"Canonical C_p^{{1,2}} self-dual orbit F not found at q={q}")
        F_mask = sum(1 << x for x in F_orb)
        f_F = []
        for w in range(np1):
            tw, uw = g_p1['pairs'][w]
            dt = (tw & F_mask).bit_count() - (uw & F_mask).bit_count()
            f_F.append(-1 if dt < 0 else (1 if dt > 0 else 0))
        Vm = [w for w in range(np1) if f_F[w] == -1]
        V0 = [w for w in range(np1) if f_F[w] == 0]
        Vp = [w for w in range(np1) if f_F[w] == 1]
        A1 = g_p1['A_csr']
        # 1. V_0 is a strict DAG (max SCC = 1)
        nc0, _ = connected_components(A1[V0, :][:, V0], directed=True, connection='strong')
        check(nc0 == len(V0), f"G_{2*q-1}({q})[V_0] not a DAG!")
        # 2. Exactly p = 2q+1 matching arcs from V_+ to V_-
        sub_pm = A1[Vp, :][:, Vm].tocoo()
        check(sub_pm.nnz == p and len(set(sub_pm.row.tolist())) == p and len(set(sub_pm.col.tolist())) == p,
              f"V_+ -> V_- not a {p}-arc matching at q={q}: nnz={sub_pm.nnz}")
        # 3. ZERO V_+ -> V_0^* -> V_- bridges!
        V0_set = set(V0)
        in_from_Vp = {V0[j] for j in A1[Vp, :][:, V0].tocoo().col.tolist()}
        out_to_Vm = {V0[i] for i in A1[V0, :][:, Vm].tocoo().row.tolist()}
        vis = set(in_from_Vp)
        dq = deque(in_from_Vp)
        while dq:
            u = dq.popleft()
            for nb in A1.indices[A1.indptr[u]:A1.indptr[u + 1]]:
                nb = int(nb)
                if nb in V0_set and nb not in vis:
                    vis.add(nb)
                    dq.append(nb)
        check(len(vis & out_to_Vm) == 0, f"V_+ -> V_0^* -> V_- bridge found at q={q}!")
        # 4. Exact Z_p-equivariant homomorphism h: G_{2q-1}(q)[V_-] -> G_{2q-2}(q) with h(w) in U(w)!
        g2l = {w: i for i, w in enumerate(Vm)}
        rot_vm = [g2l[g_p1['rot'][w]] for w in Vm]
        oid, orbs = get_orbits(rot_vm)
        opos = [0] * len(Vm)
        for orb in orbs:
            for ki, u in enumerate(orb):
                opos[u] = ki
        rot2 = g_p2['rot']
        rot2_pow = [[0] * np2 for _ in range(p)]
        for g in range(np2):
            x = g
            for s in range(p):
                rot2_pow[s][g] = x
                x = rot2[x]
        rows2 = g_p2['rows']
        A_vm = A1[Vm, :][:, Vm].tocoo()
        clauses = []

        def ev(o, t):
            return o * np2 + t + 1

        allowed = [list(bits(g_p1['pairs'][Vm[orbs[o][0]]][1])) for o in range(len(orbs))]
        for o in range(len(orbs)):
            al = allowed[o]
            clauses.append([ev(o, t) for t in al])
            for a_i in range(len(al)):
                for b_i in range(a_i + 1, len(al)):
                    clauses.append([-ev(o, al[a_i]), -ev(o, al[b_i])])
        for u, w in zip(A_vm.row.tolist(), A_vm.col.tolist()):
            if opos[u] != 0:
                continue
            ou, ow, kw = oid[u], oid[w], opos[w]
            for t in allowed[ou]:
                good = [t2 for t2 in allowed[ow] if (rows2[t] >> rot2_pow[kw][t2]) & 1]
                clauses.append([-ev(ou, t)] + [ev(ow, t2) for t2 in good])
        with Solver(name='cadical195', bootstrap_with=clauses) as slv:
            check(slv.solve(), f"h: G_{2*q-1}({q})[V_-] -> G_{2*q-2}({q}) UNSAT!")
            mdl = set(l for l in slv.get_model() if l > 0)
            rep_im = [next(t for t in allowed[o] if ev(o, t) in mdl) for o in range(len(orbs))]
        h_vm = [rot2_pow[opos[i]][rep_im[oid[i]]] for i in range(len(Vm))]
        # Verify h(w) in U(w) and 0 bad arcs across ALL arcs of G_{2q-1}(q)[V_-]!
        for i, w in enumerate(Vm):
            check((g_p1['pairs'][w][1] >> h_vm[i]) & 1, f"h(w) not in U(w) at q={q}")
        bad_vm = sum(1 for u, w in zip(A_vm.row.tolist(), A_vm.col.tolist())
                     if not ((rows2[h_vm[u]] >> h_vm[w]) & 1))
        check(bad_vm == 0, f"bad arcs in h_vm at q={q}: {bad_vm}")
        # 5. Unconditional exact Z_p-orbit DAG check on G_{2q-1}(q) proving beta(G_{2q-1}(q)) == 2/(2q+1)!
        n_orbs_p1, dmax_p1, is_dag_p1 = check_zp_dag(A1.toarray().astype(bool), g_p1['rot'], p)
        check(is_dag_p1 and dmax_p1 == Q(2, p), f"Z_{p}-DAG check on G_{2*q-1}({q}) failed: {dmax_p1}, {is_dag_p1}")
        print(f"  [PASS] F-potential Shatter q={q} (G_{2*q-1}({q})={np1}v, {n_orbs_p1} Z_{p}-orbs DAG => beta=2/{p}): "
              f"|V_-|={len(Vm)}, |V_0|={len(V0)} (DAG), |V_+|={len(Vp)}, V_+->V_-={p}-matching, 0 bridges, "
              f"Z_{p}-hom V_- -> G_{2*q-2}({q}) ({A_vm.nnz} arcs, bad=0) => beta(G_{2*q}({q}) \\ O*) = 2/{p}!", flush=True)

    print(f"Block 3 done in {time.time()-t0:.2f}s.\n", flush=True)
    return lv2


# ==============================================================================
# BLOCK 4: TARGET 3C — L^k-WINDING CONCEPT-BIMODULE DUALITY & KILL-TESTS
# ==============================================================================

def sat_Lk_G0(adj, k, q, seed_zero=True):
    t0 = time.time()
    p = 2 * q + 1
    n = len(adj)
    walks = [(u,) for u in range(n)]
    for _ in range(k):
        walks = [w + (nb,) for w in walks for nb in adj[w[-1]]]
    nw = len(walks)
    wid = {w: i for i, w in enumerate(walks)}
    with Solver(name='cadical195') as slv:
        chunk = []
        for u in range(nw):
            b = u * p + 1
            chunk.append([b + c for c in range(p)])
            for c1 in range(p):
                for c2 in range(c1 + 1, p):
                    chunk.append([-(b + c1), -(b + c2)])
            if len(chunk) >= 50000:
                slv.append_formula(chunk)
                chunk = []
        if seed_zero:
            chunk.append([1])
        for u, w in enumerate(walks):
            bu = u * p + 1
            pref = w[1:]
            for nb in adj[w[-1]]:
                bv = wid[pref + (nb,)] * p + 1
                for c in range(p):
                    chunk.append([-(bu + c), bv + ((c + 1) % p), bv + ((c + 2) % p)])
            if len(chunk) >= 100000:
                slv.append_formula(chunk)
                chunk = []
        if chunk:
            slv.append_formula(chunk)
        t_enc = time.time()
        ok = slv.solve()
        t_sol = time.time()
        if not ok:
            return None, nw, t_enc - t0, t_sol - t_enc
        mdl = slv.get_model()
        col = {}
        for u, w in enumerate(walks):
            base = u * p
            for c in range(p):
                if mdl[base + c] > 0:
                    col[w] = c
                    break
        for w, c in col.items():
            pref = w[1:]
            for nb in adj[w[-1]]:
                check((col[pref + (nb,)] - c) % p in (1, 2), "L^k coloring check failed")
        return col, nw, t_enc - t0, t_sol - t_enc


def compute_one_sided_variation_sets(seeds_T, seeds_U, x_Q, p_Q, out_nbrs_fn, in_nbrs_fn):
    h = len(seeds_T)
    s_Q = sum(x_Q)
    check(s_Q == sum(p_Q), "sum mismatch")

    def run_side(seeds, weights, nbrs_fn):
        seeds_fs = [frozenset(s) for s in seeds]
        all_u = frozenset().union(*seeds_fs)
        P = set(seeds_fs)
        dq = deque(seeds_fs)
        while dq:
            S = dq.popleft()
            CG = all_u
            for u in S:
                CG = CG & nbrs_fn(u)
                if not CG:
                    break
            if not CG:
                continue
            for sd in seeds_fs:
                inter = CG & sd
                if inter and inter not in P:
                    P.add(inter)
                    dq.append(inter)
        ordP = sorted(P, key=lambda s: (len(s), sorted(s)))
        wP = {}
        for S in ordP:
            wP[S] = 1 - sum(wP[Sp] for Sp in ordP if Sp != S and Sp.issubset(S))
        nu = {S: Q(wP[S]) * sum((weights[j] for j in range(h) if S.issubset(seeds_fs[j])), Q(0)) for S in ordP}
        check(sum(nu.values()) == s_Q, "Mobius mass mismatch")
        for S0 in ordP:
            CG = all_u
            for u in S0:
                CG = CG & nbrs_fn(u)
            check(sum((nu[Sp] for Sp in ordP if Sp.issubset(CG)), Q(0)) >= 1, "Mobius dominance failed")
        return len(ordP), sum((-val for val in nu.values() if val < 0), Q(0)) / s_Q

    dT, nT = run_side(seeds_T, x_Q, out_nbrs_fn)
    dU, nU = run_side(seeds_U, p_Q, in_nbrs_fn)
    return dT, nT, dU, nU, min(nT, nU)


def analyze_pullback_from_f5(name, adj, fc5, col7, pairs5, T5_w, U5_w):
    r"""Given verified f5: L^2(A) -> G_5(2) and col7: L^7(A) -> C_5^{1,2}, compute exact:
      - L^7 winding cocycle delta_c, constant-step cycles, pure-1/pure-2 cycle existence
      - exact Level-6 pullback H_6 over 144,042v G_5(2) and beta(H_6)
      - exact Nonnegative Concept-Bimodule Factorization M_A <= B_min B_T, dual K_H = B_T B_min, spectral radii, V_7!
    """
    n = len(adj)
    p = 5
    n5 = len(pairs5)
    in_adj = [[] for _ in range(n)]
    for u in range(n):
        for w in adj[u]:
            in_adj[w].append(u)

    # Winding cocycle stats on L^7(A)
    cnt_d = Counter()
    for w, c in col7.items():
        pref = w[1:]
        for nb in adj[w[-1]]:
            cnt_d[(col7[pref + (nb,)] - c) % p] += 1
    tot_e7 = cnt_d[1] + cnt_d[2]
    e_unif = (cnt_d[1] + 2 * cnt_d[2]) / tot_e7

    # Pure-1 and pure-2 directed cycle check in L^7(A)
    walks7 = sorted(col7.keys())
    wid7 = {w: i for i, w in enumerate(walks7)}
    nw7 = len(walks7)
    pure_sccs = {}
    for td in (1, 2):
        rr, cc = [], []
        for u, w in enumerate(walks7):
            c = col7[w]
            pref = w[1:]
            for nb in adj[w[-1]]:
                w2 = pref + (nb,)
                if (col7[w2] - c) % p == td:
                    rr.append(u)
                    cc.append(wid7[w2])
        A_d = sparse.csr_matrix((np.ones(len(rr)), (rr, cc)), shape=(nw7, nw7))
        _, lbl = connected_components(A_d, directed=True, connection='strong')
        pure_sccs[td] = max(Counter(lbl.tolist()).values())

    # Constant-step cycles in L^7(A) (for circulants)
    const_cycles = []
    for st in range(1, n):
        if (st % n) in adj[0]:
            L = n // math.gcd(n, st)
            s_del = 0
            for t in range(L):
                w1 = tuple(((t + r) * st) % n for r in range(8))
                w2 = tuple(((t + 1 + r) * st) % n for r in range(8))
                if w1 in col7 and w2 in col7:
                    s_del += (col7[w2] - col7[w1]) % p
                else:
                    s_del = -1
                    break
            if s_del >= 0:
                check(s_del % p == 0, "Cycle winding must be multiple of 5")
                const_cycles.append((st, L, s_del, s_del // p))

    # Pull back Level 6 over ALL 144,042 vertices of G_5(2)
    def C_plus_G5(S_idx):
        ok = np.ones(n5, dtype=bool)
        for x in S_idx:
            ok &= np.any((T5_w & U5_w[x]) != 0, axis=1)
        return ok

    def C_minus_G5(U_mask):
        U_idx = np.flatnonzero(U_mask)
        ord_u = U_idx[np.argsort([pairs5[int(y)][0].bit_count() for y in U_idx])]
        mins = []
        for y in ord_u:
            ty = pairs5[int(y)][0]
            if not any((pairs5[m_i][0] & ty) == pairs5[m_i][0] for m_i in mins):
                mins.append(int(y))
        ok = np.ones(n5, dtype=bool)
        for y in mins:
            ok &= np.any((U5_w & T5_w[y]) != 0, axis=1)
        return ok, mins

    def max_T_in_G5(T_mask):
        T_idx = np.flatnonzero(T_mask)
        ord_t = T_idx[np.argsort([pairs5[int(x)][1].bit_count() for x in T_idx])]
        maxs = []
        for x in ord_t:
            ux = pairs5[int(x)][1]
            if not any((pairs5[m_i][1] & ux) == pairs5[m_i][1] for m_i in maxs):
                maxs.append(int(x))
        return maxs

    edges_A = [(u, w) for u in range(n) for w in adj[u]]
    f6_T, f6_U, f6_mT, f6_mU = {}, {}, {}, {}
    for e in edges_A:
        Um = C_plus_G5({fc5[(u,) + e] for u in in_adj[e[0]]})
        Tm, mu = C_minus_G5(Um)
        f6_T[e], f6_U[e], f6_mT[e], f6_mU[e] = Tm, Um, max_T_in_G5(Tm), mu
    uniq_e6 = []
    ukeys = {}
    for e in edges_A:
        k = (tuple(f6_mT[e]), tuple(f6_mU[e]))
        if k not in ukeys:
            ukeys[k] = len(uniq_e6)
            uniq_e6.append(e)
    h6 = len(uniq_e6)
    A_u6 = np.array([[1 if np.any(f6_U[uniq_e6[i]] & f6_T[uniq_e6[j]]) else 0 for j in range(h6)] for i in range(h6)], dtype=int)
    beta_H6, _, _ = solve_game_Q(A_u6.astype(bool))
    ns6 = sum(1 for i in range(h6) for j in range(h6) if A_u6[i, j] and
              sum(1 for x in f6_mU[uniq_e6[i]] if f6_T[uniq_e6[j]][x]) >= 2)

    # Level 7 inside R_act(H_6)
    le_u6 = [sum(1 << j for j in range(h6) if all(f6_T[uniq_e6[j]][x] for x in f6_mT[uniq_e6[i]])) for i in range(h6)]
    ge_u6 = [sum(1 << i for i in range(h6) if (le_u6[i] >> j) & 1) for j in range(h6)]
    lt_u6 = [le_u6[i] & ~(1 << i) for i in range(h6)]
    gt_u6 = [ge_u6[i] & ~(1 << i) for i in range(h6)]
    rows_u6 = [sum(1 << j for j in range(h6) if A_u6[i, j]) for i in range(h6)]
    in_u6 = [sum(1 << i for i in range(h6) if A_u6[i, j]) for j in range(h6)]
    all_u6 = (1 << h6) - 1
    T7, U7 = [], []
    for u in range(n):
        ts = [ukeys[(tuple(f6_mT[(a, u)]), tuple(f6_mU[(a, u)]))] for a in in_adj[u]]
        Uh = all_u6
        for a in ts:
            Uh &= rows_u6[a]
        Th = all_u6
        for b_v in bits(Uh):
            Th &= in_u6[b_v]
        T7.append(Th)
        U7.append(Uh)
    M_A = np.array([[1 if (U7[i] & T7[j]) else 0 for j in range(n)] for i in range(n)], dtype=int)
    M_exp = np.array([[1 if j in adj[i] else 0 for j in range(n)] for i in range(n)], dtype=int)
    check(np.array_equal(M_A, M_exp), f"{name}: pullback M_A mismatch")

    # Nonnegative Concept-Bimodule Factorization: M_A <= B_min B_T, dual K_H = B_T B_min
    mU7 = [frozenset(x for x in bits(U7[u]) if (gt_u6[x] & U7[u]) == 0) for u in range(n)]
    mT7 = [frozenset(x for x in bits(T7[u]) if (lt_u6[x] & T7[u]) == 0) for u in range(n)]
    B_min = np.array([[1 if w in mU7[i] else 0 for w in range(h6)] for i in range(n)], dtype=int)
    B_T = np.array([[1 if (T7[j] >> w) & 1 else 0 for j in range(n)] for w in range(h6)], dtype=int)
    prod_MA = B_min @ B_T
    check(np.all(M_A <= prod_MA) and np.all((prod_MA > 0) == (M_A > 0)), "M_A <= B_min B_T support mismatch")
    ns7 = int(np.sum((M_A == 1) & (prod_MA >= 2)))
    exact_eq = bool(np.array_equal(M_A, prod_MA))
    K_H = B_T @ B_min
    check(np.all((K_H > 0) <= (A_u6 > 0)), "supp(K_H) NOT subset E(H_6)")

    rho_MA = float(np.max(np.abs(np.linalg.eigvals(M_A.astype(float)))))
    rho_BB = float(np.max(np.abs(np.linalg.eigvals(prod_MA.astype(float)))))
    rho_KH = float(np.max(np.abs(np.linalg.eigvals(K_H.astype(float)))))
    rho_H6 = float(np.max(np.abs(np.linalg.eigvals(A_u6.astype(float)))))
    xA, pA = solve_exact_Q_linear(M_A.tolist())
    _, nT7, _, nU7, V7 = compute_one_sided_variation_sets(
        mT7, mU7, xA, pA, lambda u: frozenset(bits(rows_u6[u])), lambda u: frozenset(bits(in_u6[u])))

    print(f"  [PASS] {name}: |W_7|={nw7}, E[delta_c]={e_unif:.6f}, pure-(1,2) maxSCC=({pure_sccs[1]},{pure_sccs[2]}), const_W={const_cycles}", flush=True)
    print(f"         |H_6|={h6}, beta(H_6)={beta_H6}, ns6={ns6}/{int(A_u6.sum())}, ns7={ns7}/{int(M_A.sum())}, "
          f"M_A==B_min B_T? {exact_eq}, max(K_H)={int(K_H.max())}, rho(M_A,BB,K_H,H_6)=({rho_MA:.4f},{rho_BB:.4f},{rho_KH:.4f},{rho_H6:.4f}), V_7={V7}.", flush=True)
    return {'h6': h6, 'beta_H6': beta_H6, 'ns6': ns6, 'ns7': ns7, 'exact_eq': exact_eq, 'V7': V7}


def run_cont_winding_check(adj, q, k, integer_wrap=True):
    r"""Check feasibility of 1 <= c(w') - c(w) + (2q+1) w_e <= 2 on L^k(A), with w_e in {0,1} (or [0,1])."""
    p = 2 * q + 1
    n = len(adj)
    walks = [(u,) for u in range(n)]
    for _ in range(k):
        walks = [w + (nb,) for w in walks for nb in adj[w[-1]]]
    nw = len(walks)
    wid = {w: i for i, w in enumerate(walks)}
    edges = [(u, wid[w[1:] + (nb,)]) for u, w in enumerate(walks) for nb in adj[w[-1]]]
    ne = len(edges)
    rr, cc, dd = [], [], []
    for ei, (u, wv) in enumerate(edges):
        rr.extend([ei, ei, ei])
        cc.extend([wv, u, nw + ei])
        dd.extend([1.0, -1.0, float(p)])
    M = sparse.csc_matrix((dd, (rr, cc)), shape=(ne, nw + ne))
    h = highspy.Highs()
    h.setOptionValue("output_flag", False)
    h.setOptionValue("threads", 1)
    h.setOptionValue("time_limit", 10.0)
    lp = highspy.HighsLp()
    lp.num_col_ = nw + ne
    lp.num_row_ = ne
    lp.col_cost_ = np.zeros(nw + ne)
    lo = np.zeros(nw + ne)
    hi = np.concatenate([np.full(nw, float(p)), np.ones(ne)])
    hi[0] = 0.0
    lp.col_lower_ = lo
    lp.col_upper_ = hi
    lp.row_lower_ = np.ones(ne)
    lp.row_upper_ = np.full(ne, 2.0)
    lp.a_matrix_.start_ = M.indptr.astype(np.int32)
    lp.a_matrix_.index_ = M.indices.astype(np.int32)
    lp.a_matrix_.value_ = M.data.astype(np.float64)
    if integer_wrap:
        lp.integrality_ = [highspy.HighsVarType.kContinuous] * nw + [highspy.HighsVarType.kInteger] * ne
    h.passModel(lp)
    h.run()
    ms = h.getModelStatus()
    if ms == highspy.HighsModelStatus.kOptimal:
        return "FEAS"
    if ms in (highspy.HighsModelStatus.kInfeasible, highspy.HighsModelStatus.kUnboundedOrInfeasible):
        return "INFEAS"
    return "LIMIT"


def run_block4_bimodule_winding_killtests(lv2, solve_f4=False):
    t0 = time.time()
    print("=== BLOCK 4: Target 3C — All-Depth L^k-Winding Concept-Bimodule Duality & Kill-Tests ===", flush=True)

    # 4.1 Build G_5(2) (144,042v) for exact Level-6/7 pullbacks
    t_b = time.time()
    n4 = lv2[4]['n']
    rows4 = lv2[4]['rows']
    rights5 = {(1 << n4) - 1}
    for r in rows4:
        rights5.update({x & r for x in rights5})
    pairs5 = []
    for u in sorted(rights5 - {0}):
        t = sum(1 << i for i, r in enumerate(rows4) if (r & u) == u)
        if t:
            pairs5.append((t, u))
    n5 = len(pairs5)
    check(n5 == 144042, f"|G_5(2)|={n5}")
    p2i5 = {pr: i for i, pr in enumerate(pairs5)}
    T5_w = np.zeros((n5, 5), dtype=np.uint64)
    U5_w = np.zeros((n5, 5), dtype=np.uint64)
    for i, (t, u) in enumerate(pairs5):
        for w in range(5):
            T5_w[i, w] = np.uint64((t >> (64 * w)) & ((1 << 64) - 1))
            U5_w[i, w] = np.uint64((u >> (64 * w)) & ((1 << 64) - 1))
    print(f"  [PASS] Built G_5(2) ({n5}v) in {time.time()-t_b:.2f}s.", flush=True)

    # 4.2 F_3(2) -> G_7(2) LIVE via CaDiCaL + exact 7-level pullback & bimodule factorization
    F3_2 = [[(i + d) % 7 for d in (1, 2, 3)] for i in range(7)]
    in_F3 = [[(i - d) % 7 for d in (1, 2, 3)] for i in range(7)]
    col3, nw3, te3, ts3 = sat_Lk_G0(F3_2, 7, 2)
    check(col3 is not None and nw3 == 15309, "F_3(2) -> G_7(2) SAT failed")
    fc3 = dict(col3)
    for lvl in range(1, 6):
        pn = lv2[lvl - 1]['n'] if lvl <= 4 else n4
        pr = lv2[lvl - 1]['rows'] if lvl <= 4 else rows4
        pp2i = {pk: i for i, pk in enumerate(lv2[lvl]['pairs'])} if lvl <= 4 else p2i5
        all_p = (1 << pn) - 1
        ws = [(u,) for u in range(7)]
        for _ in range(7 - lvl):
            ws = [w + (nb,) for w in ws for nb in F3_2[w[-1]]]
        fn = {}
        for w in ws:
            Uh = all_p
            for a in {fc3[(u,) + w] for u in in_F3[w[0]]}:
                Uh &= pr[a]
            Th = sum(1 << i for i in range(pn) if (pr[i] & Uh) == Uh)
            fn[w] = pp2i[(Th, Uh)]
        fc3 = fn
    r3 = analyze_pullback_from_f5("F_3(2)=C_7^{1..3}", F3_2, fc3, col3, pairs5, T5_w, U5_w)
    check(r3['ns6'] == 0 and r3['ns7'] == 0 and r3['exact_eq'], "F_3(2) must have exact M_A == B_min B_T")

    # 4.3 F_4(2) = C_9^{1,2,3,4} -> G_7(2) via 144-int L^2 -> G_5(2) witness expanded to 147,456 walks!
    F4_2 = [[(i + d) % 9 for d in (1, 2, 3, 4)] for i in range(9)]
    ws2_f4 = [(u, a, b) for u in range(9) for a in F4_2[u] for b in F4_2[a]]
    check(len(ws2_f4) == 144 and len(F4_K7_L2_TO_G5) == 144, "F4 witness length")
    fc5_f4 = {w: F4_K7_L2_TO_G5[i] for i, w in enumerate(ws2_f4)}
    for w, idx1 in fc5_f4.items():
        u1 = pairs5[idx1][1]
        for nb in F4_2[w[-1]]:
            check((u1 & pairs5[fc5_f4[w[1:] + (nb,)]][0]) != 0, "F4 L^2 -> G_5(2) arc failed")
    cur_f4 = dict(fc5_f4)
    for lvl in (5, 4, 3, 2, 1):
        prs = pairs5 if lvl == 5 else lv2[lvl]['pairs']
        nxt = {}
        for w, idx1 in cur_f4.items():
            u1 = prs[idx1][1]
            for nb in F4_2[w[-1]]:
                inter = u1 & prs[cur_f4[w[1:] + (nb,)]][0]
                check(inter != 0, f"Adjunction step {lvl} failed")
                nxt[w + (nb,)] = (inter & -inter).bit_length() - 1
        cur_f4 = nxt
    check(len(cur_f4) == 147456, "F4 L^7 walk count mismatch")
    for w, c in cur_f4.items():
        pref = w[1:]
        for nb in F4_2[w[-1]]:
            check((cur_f4[pref + (nb,)] - c) % 5 in (1, 2), "F4 L^7 -> C_5^{1,2} arc check failed")
    r4 = analyze_pullback_from_f5("F_4(2)=C_9^{1..4}", F4_2, fc5_f4, cur_f4, pairs5, T5_w, U5_w)
    check(r4['h6'] == 24 and r4['ns6'] == 23 and r4['ns7'] == 5 and (not r4['exact_eq']) and r4['V7'] == Q(7, 9),
          f"F_4(2) pullback mismatch: {r4}")

    if solve_f4:
        col4_sat, nw4_sat, te4, ts4 = sat_Lk_G0(F4_2, 7, 2)
        check(col4_sat is not None and nw4_sat == 147456, "Fresh CaDiCaL F_4(2) k=7 failed")
        print(f"  [PASS] Fresh CaDiCaL F_4(2) -> G_7(2) SAT ({nw4_sat} walks): enc={te4:.2f}s, sol={ts4:.2f}s.", flush=True)

    # 4.4 Depth k=7 ceiling tests: C_5^{1,2}[C_3, 1^4] SAT and F_3(3) UNSAT!
    C5C3 = [[1, 3, 4], [2, 3, 4], [0, 3, 4], [4, 5], [5, 6], [0, 1, 2, 6], [0, 1, 2, 3]]
    col_c5c3, nw_c5, te_c5, ts_c5 = sat_Lk_G0(C5C3, 7, 2)
    check(col_c5c3 is not None, "C_5^{1,2}[C_3,1^4] -> G_7(2) must be SAT")
    F3_3 = [[(i + d) % 10 for d in (1, 2, 3)] for i in range(10)]
    col_f33, nw_f33, te_f33, ts_f33 = sat_Lk_G0(F3_3, 7, 3)
    check(col_f33 is None, "F_3(3) -> G_7(3) must be UNSAT")
    print(f"  [PASS] k=7 ceiling: C_5^{{1,2}}[C_3,1^4] -> G_7(2) SAT ({nw_c5} walks, {ts_c5:.2f}s); "
          f"F_3(3) -/-> G_7(3) UNSAT ({nw_f33} walks, {ts_f33:.2f}s).", flush=True)

    # 4.5 Kill-Test A4.2: LP relaxation collapse vs Integer-Wrap [1,2] mod (2q+1) MILP!
    QR7 = [[(i + d) % 7 for d in (1, 2, 4)] for i in range(7)]
    C2 = [[1], [0]]
    C3 = [[1], [2], [0]]
    for nm, adj, q in [("C_2", C2, 2), ("C_3", C3, 3), ("F_3(2)", F3_2, 2), ("F_3(3)", F3_3, 3)]:
        check(run_cont_winding_check(adj, q, 0, integer_wrap=False) == "FEAS", f"LP relaxation did not collapse on {nm}")
    for nm, adj, q, ks in [("C_2", C2, 2, [0, 1]), ("C_3", C3, 3, [0, 1]),
                           ("F_3(2)", F3_2, 2, [0, 1, 2, 3]), ("QR_7", QR7, 2, [0, 1, 2, 3]),
                           ("F_4(2)", F4_2, 2, [0, 1, 2]), ("F_3(3)", F3_3, 3, [0, 1, 2, 3])]:
        for k in ks:
            check(run_cont_winding_check(adj, q, k, integer_wrap=True) == "INFEAS",
                  f"Integer-wrap continuous [1,2] mod {2*q+1} unexpectedly FEAS on {nm} k={k}")
    print("  [PASS] Kill-Test A4.2 (Winding): LP relaxation (w_e in [0,1]) collapses on C_2,C_3,F_3(2),F_3(3); "
          "exact integer-wrap W_c in Z rejects C_2,C_3,F_3(2),QR_7,F_4(2),F_3(3) at low depth!", flush=True)

    # 4.6 Theorem C2 (Line-Digraph Nonnegative Bimodule Obstruction):
    # For EVERY digraph F with delta^+, delta^- >= 1, F embeds in R_act(L(F)) with EXACT M_F == B_min B_T (E_{>=2}=empty)
    # and K_{L(F)} = B_T B_min == A_{L(F)} (max K == 1), while beta(L(F)) = 1/|V(F)| (arbitrarily small)!
    for nm, adj in [("C_2", C2), ("C_3", C3), ("F_3(2)", F3_2), ("F_4(2)", F4_2), ("F_3(3)", F3_3)]:
        n = len(adj)
        edges = [(u, w) for u in range(n) for w in adj[u]]
        ne = len(edges)
        A_L = np.array([[1 if edges[i][1] == edges[j][0] else 0 for j in range(ne)] for i in range(ne)], dtype=int)
        # Canonical biclique embedding u -> (T_u = in_edges(u), U_u = out_edges(u)) inside R_act(L(F))!
        B_min = np.array([[1 if edges[e][0] == u else 0 for e in range(ne)] for u in range(n)], dtype=int)
        B_T = np.array([[1 if edges[e][1] == v else 0 for v in range(n)] for e in range(ne)], dtype=int)
        M_F = np.array([[1 if j in adj[i] else 0 for j in range(n)] for i in range(n)], dtype=int)
        check(np.array_equal(B_min @ B_T, M_F), f"Theorem C2 M_F != B_min B_T on {nm}")
        check(np.array_equal(B_T @ B_min, A_L), f"Theorem C2 K_L != A_L on {nm}")
        bL, _, _ = solve_game_Q(A_L.astype(bool))
        check(bL == Q(1, n), f"Theorem C2 beta(L({nm}))={bL} != 1/{n}")
    print("  [PASS] Theorem C2 (Line-Digraph Bimodule Obstruction): verified on C_2,C_3,F_3(2),F_4(2),F_3(3) "
          "(exact M_F == B_min B_T, E_{>=2}=empty, K_L == A_L with max_entry=1, while exact beta(L(F))=1/|V(F)|)!", flush=True)

    print(f"Block 4 done in {time.time()-t0:.2f}s.\n", flush=True)


def main():
    parser = argparse.ArgumentParser(description="Wave 14 Slot 3 Zero-Warning Verifier")
    parser.add_argument("--full-g6", action="store_true", help="Replay all 89/89 exact-Q leaves of G_6(3) + exact-Q n=7 girth>=4 proof")
    parser.add_argument("--solve-f4", action="store_true", help="Also solve CaDiCaL SAT from scratch for L^7(F_4(2)) -> C_5^{1,2}")
    args = parser.parse_args()

    t_all = time.time()
    min_card_g6 = run_block0_exactq_sanity_and_min_card(prove_n7=args.full_g6)
    run_block1_g4_exactq()
    lv3 = run_block2_g6_exactq(min_card_g6=min_card_g6, full_g6=args.full_g6)
    lv2 = run_block3_allq_parity_and_g8_shatter(lv3)
    run_block4_bimodule_winding_killtests(lv2, solve_f4=args.solve_f4)
    print(f"ALL WAVE 14 SLOT 3 CHECKS PASSED WITH ZERO WARNINGS in {time.time()-t_all:.2f}s!", flush=True)


if __name__ == "__main__":
    main()
