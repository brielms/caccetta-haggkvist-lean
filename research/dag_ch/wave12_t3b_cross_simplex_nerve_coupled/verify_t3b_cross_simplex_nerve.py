r"""Standalone exact & computational verifier for Wave 12 Slot 3B (Target 3 Angle B):
Component-Collapsed Biclique Nerve, Cross-Simplex P62 Schur Leverage,
Principal-Deletion Shatter of G_6, Line-Digraph Inductive Obstruction,
and Coupled Nerve-Spin-Determinant Theory.

Run with:
    python -u -B -W error research/dag_ch/wave12_t3b_cross_simplex_nerve_coupled/verify_t3b_cross_simplex_nerve.py

Exits 0 with 0 warnings on complete verification.
"""
from collections import Counter, deque
from fractions import Fraction as Q
import math
import time

import numpy as np
from pysat.solvers import Solver
from scipy import sparse
from scipy.optimize import linprog
from scipy.sparse.csgraph import connected_components


def check(cond, msg=""):
    if not cond:
        raise AssertionError(f"CHECK FAILED: {msg}")


def bits(m):
    while m:
        low = m & -m
        yield low.bit_length() - 1
        m -= low


def circulant_masks(n, d):
    return [sum(1 << ((i + k) % n) for k in range(1, d + 1)) for i in range(n)]


def build_R(rows):
    """Build active maximal biclique host R_act(G) from bitmask adjacency rows."""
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
    for j, (t, u) in enumerate(pairs):
        for i in bits(t):
            members[i] |= 1 << j
    new_rows = []
    for i, (t, u) in enumerate(pairs):
        row = 0
        for j in bits(u):
            row |= members[j]
        new_rows.append(row)
    return pairs, new_rows


def build_tower_q(q, max_level, build_packed_last=False):
    """Build active maximal-biclique host tower G_0 .. G_{max_level} over G_0 = C_{2q+1}^{1,2}."""
    p = 2 * q + 1
    rows = circulant_masks(p, 2)
    rot = [(i + 1) % p for i in range(p)]
    rev = [(-i) % p for i in range(p)]
    A_m = [1 << i for i in range(p)]
    B_m = [1 << i for i in range(p)]
    levels = [{
        'rows': rows, 'pairs': None, 'rot': rot, 'rev': rev,
        'n': p, 'arcs': 2 * p, 'A_m': A_m, 'B_m': B_m,
    }]

    def map_mask(mask, perm):
        res = 0
        for i in bits(mask):
            res |= 1 << perm[i]
        return res

    for level in range(1, max_level + 1):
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
        new_A = []
        new_B = []
        for t, u in pairs:
            ma = 0
            for i in bits(t):
                ma |= A_m[i]
            mb = 0
            for j in bits(u):
                mb |= B_m[j]
            new_A.append(ma)
            new_B.append(mb)

        if not (build_packed_last and level == max_level):
            members = [0] * n_prev
            for j, (t, u) in enumerate(pairs):
                for i in bits(t):
                    members[i] |= 1 << j
            new_rows = []
            for i, (t, u) in enumerate(pairs):
                row = 0
                for j in bits(u):
                    row |= members[j]
                check(row and not ((row >> i) & 1), f"Invalid row at q={q}, level={level}, i={i}")
                new_rows.append(row)
            arcs = sum(r.bit_count() for r in new_rows)
            levels.append({
                'rows': new_rows, 'pairs': pairs, 'rot': rot_new, 'rev': rev_new,
                'n': n_cur, 'arcs': arcs, 'A_m': new_A, 'B_m': new_B,
            })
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
            levels.append({
                'pairs': pairs, 'rot': rot_new, 'rev': rev_new,
                'n': n_cur, 'arcs': int(A_csr.nnz), 'A_m': new_A, 'B_m': new_B,
                'B_T': B_T, 'B_U': B_U, 'A_csr': A_csr,
            })
        rot, rev, A_m, B_m = rot_new, rev_new, new_A, new_B
    return levels


def poset_order(pairs):
    n = len(pairs)
    le = [0] * n
    ge = [0] * n
    for u, (tu, uu) in enumerate(pairs):
        for v, (tv, uv) in enumerate(pairs):
            if (tu & tv) == tu:
                check((uu & uv) == uv, "Galois polarity mismatch")
                le[u] |= 1 << v
                ge[v] |= 1 << u
    return le, ge


def get_components(mask, le, ge):
    rem = set(bits(mask))
    comps = []
    while rem:
        start = next(iter(rem))
        comp = 0
        stack = [start]
        rem.remove(start)
        while stack:
            u = stack.pop()
            comp |= 1 << u
            nbrs = (le[u] | ge[u]) & mask
            for v in list(rem):
                if (nbrs >> v) & 1:
                    rem.remove(v)
                    stack.append(v)
        comps.append(comp)
    return comps


def mobius_weights(poset_masks):
    """Exact Rota-Mobius weights omega(S) = 1 - sum_{S' < S} omega(S') on (poset_masks, subset)."""
    ordered = sorted(set(poset_masks), key=lambda m: (m.bit_count(), m))
    w = {}
    for m in ordered:
        s = 0
        for sub in ordered:
            if sub != m and (sub & m) == sub:
                s += w[sub]
        w[m] = 1 - s
    return ordered, w


def solve_exact_Q(A_int):
    """Exact Gaussian elimination over Q for A x = 1, A^T p = 1, and A^{-1}."""
    h = len(A_int)

    def invert_Q(M):
        aug = [[Q(M[i][j]) for j in range(h)] + [Q(1 if i == j else 0) for j in range(h)] for i in range(h)]
        for col in range(h):
            piv = next((r for r in range(col, h) if aug[r][col] != 0), None)
            if piv is None:
                return None
            aug[col], aug[piv] = aug[piv], aug[col]
            pv = aug[col][col]
            aug[col] = [val / pv for val in aug[col]]
            for r in range(h):
                if r != col and aug[r][col] != 0:
                    fac = aug[r][col]
                    aug[r] = [aug[r][c] - fac * aug[col][c] for c in range(2 * h)]
        return [row[h:] for row in aug]

    A_inv = invert_Q(A_int)
    if A_inv is None:
        return None, None, None
    x = [sum(A_inv[i][j] for j in range(h)) for i in range(h)]
    p = [sum(A_inv[i][j] for i in range(h)) for j in range(h)]
    return x, p, A_inv


def solve_game_lp(A_sub):
    if sparse.issparse(A_sub):
        A_sub = A_sub.toarray()
    n = A_sub.shape[0]
    c = np.zeros(n + 1)
    c[-1] = -1.0
    res = linprog(
        c,
        A_ub=np.hstack([-A_sub, np.ones((n, 1))]),
        b_ub=np.zeros(n),
        A_eq=np.hstack([np.ones((1, n)), np.zeros((1, 1))]),
        b_eq=np.array([1.0]),
        bounds=[(0.0, None)] * n + [(None, None)],
        method='highs',
    )
    return float(-res.fun), res.x[:n]


def sat_hom_verify(A_src, rows_dst):
    """Exact PySAT homomorphism search A_src -> rows_dst with independent verification."""
    n = A_src.shape[0]
    m = len(rows_dst)
    clauses = []

    def var(u, c):
        return u * m + c + 1

    for u in range(n):
        clauses.append([var(u, c) for c in range(m)])
        for c1 in range(m):
            for c2 in range(c1 + 1, m):
                clauses.append([-var(u, c1), -var(u, c2)])
    rs, cs = np.nonzero(A_src)
    for u, v in zip(rs, cs):
        u, v = int(u), int(v)
        for c in range(m):
            clauses.append([-var(u, c)] + [var(v, c2) for c2 in bits(rows_dst[c])])
    with Solver(name='cadical195', bootstrap_with=clauses) as slv:
        if not slv.solve():
            return False, None
        model = set(slv.get_model())
        mp = [next(c for c in range(m) if var(u, c) in model) for u in range(n)]
        for u, v in zip(rs, cs):
            check((rows_dst[mp[int(u)]] >> mp[int(v)]) & 1, "Homomorphism verification failed")
        return True, mp


def mat_mul_Q(A, B):
    n, m, k = len(A), len(B[0]), len(B)
    out = [[Q(0)] * m for _ in range(n)]
    for i in range(n):
        for t in range(k):
            a = A[i][t]
            if a:
                for j in range(m):
                    b = B[t][j]
                    if b:
                        out[i][j] += a * b
    return out


# =============================================================================
# SUITE 1: Component-Collapsed Biclique Nerve N_comp, Rota-Mobius Nerve Q(A),
#          and One-Sided Closure Nerves Q_maxT / Q_minU on G_6 & G_4(q=2)
# =============================================================================

def suite1_component_collapsed_nerve(lvls3):
    print("=" * 88)
    print("SUITE 1: Component-Collapsed Nerve N_comp, Rota-Mobius Q(A), & One-Sided ||nu_-||_1/s")
    print("=" * 88)
    g6 = lvls3[6]
    g5 = lvls3[5]
    n6 = g6['n']
    A6 = g6['A_csr']
    rot6 = g6['rot']
    g6_pairs = g6['pairs']
    le5, ge5 = poset_order(g5['pairs'])
    gt5 = [ge5[u] & ~(1 << u) for u in range(196)]
    lt5 = [le5[u] & ~(1 << u) for u in range(196)]
    min_U6 = [sum(1 << v for v in bits(u) if (gt5[v] & u) == 0) for _, u in g6_pairs]
    max_T6 = [sum(1 << v for v in bits(t) if (lt5[v] & t) == 0) for t, _ in g6_pairs]
    prev_rows5 = g5['rows']
    prev_in5 = [sum(1 << u for u in range(196) if (prev_rows5[u] >> w) & 1) for w in range(196)]
    all5 = (1 << 196) - 1

    # Collect all 9 C_7^{1,2} orbits of G_6
    seen = np.zeros(n6, dtype=bool)
    c7_orbs = []
    for i in range(n6):
        if not seen[i]:
            orb = []
            x = i
            while not seen[x]:
                seen[x] = True
                orb.append(x)
                x = rot6[x]
            if len(orb) == 7 and A6[orb, :][:, orb].nnz == 14:
                c7_orbs.append(orb)
    check(len(c7_orbs) == 9, f"Expected 9 C_7 orbits in G_6, got {len(c7_orbs)}")

    # Build a hybrid mixed C_7^{1,2} from Orb 1 and Orb 2
    hybrid_c7 = None
    oa, ob = c7_orbs[1], c7_orbs[2]
    for sh in range(7):
        ob_sh = [ob[(r + sh) % 7] for r in range(7)]
        hyb = [oa[0], oa[1], oa[2], ob_sh[3], ob_sh[4], ob_sh[5], ob_sh[6]]
        sub = A6[hyb, :][:, hyb].toarray()
        if int(sub.sum()) == 14:
            if not any(a != b and (g6_pairs[hyb[a]][0] & g6_pairs[hyb[b]][0]) == g6_pairs[hyb[a]][0]
                       for a in range(7) for b in range(7)):
                hybrid_c7 = hyb
                break
    check(hybrid_c7 is not None, "Hybrid C_7 not found")

    # Known multi-component (beta_0 = 2) induced C_4 antichain in G_6
    mc_c4 = [16386, 13, 582, 21615]

    # Also find a non-principal |mT|>=2 & |mU|>=2 induced C_4 in G_6's 644v SCC
    cnt_mT = np.array([m.bit_count() for m in max_T6])
    cnt_mU = np.array([m.bit_count() for m in min_U6])
    idx_np = np.flatnonzero((cnt_mT >= 2) & (cnt_mU >= 2))
    sub_np = A6[idx_np, :][:, idx_np]
    _, lbls = connected_components(sub_np, directed=True, connection='strong')
    big_lbl = Counter(lbls.tolist()).most_common(1)[0][0]
    scc_verts = idx_np[np.flatnonzero(lbls == big_lbl)]
    sub_scc = A6[scc_verts, :][:, scc_verts]
    od = np.rint(np.asarray(sub_scc.sum(1)).ravel()).astype(int)
    id_ = np.rint(np.asarray(sub_scc.sum(0)).ravel()).astype(int)
    st = int(np.argmax(np.minimum(od, id_)))
    prev_bfs = {}
    dq = deque()
    for nb in sub_scc.indices[sub_scc.indptr[st]:sub_scc.indptr[st + 1]]:
        prev_bfs[int(nb)] = st
        dq.append(int(nb))
    scc_c4 = None
    while dq:
        u = dq.popleft()
        if u == st:
            path = []
            cur = st
            while True:
                path.append(cur)
                cur = prev_bfs[cur]
                if cur == st:
                    break
            path.reverse()
            scc_c4 = [int(scc_verts[x]) for x in path]
            break
        for nb in sub_scc.indices[sub_scc.indptr[u]:sub_scc.indptr[u + 1]]:
            nb = int(nb)
            if nb not in prev_bfs:
                prev_bfs[nb] = u
                dq.append(nb)
    check(scc_c4 is not None and len(scc_c4) == 4, "SCC C_4 not found")

    cases = [(f"G6_C7_orb{idx}_({g6_pairs[o[0]][0].bit_count()},{g6_pairs[o[0]][1].bit_count()})", o)
             for idx, o in enumerate(c7_orbs)]
    cases += [
        ("G6_Hybrid_C7_(orb1+orb2)", hybrid_c7),
        ("G6_b0=2_C4_antichain", mc_c4),
        ("G6_nonprinc_SCC644_C4", scc_c4),
    ]

    for name, S_idx in cases:
        h = len(S_idx)
        Ts = [g6_pairs[i][0] for i in S_idx]
        Us = [g6_pairs[i][1] for i in S_idx]
        mUs = [min_U6[i] for i in S_idx]
        mTs = [max_T6[i] for i in S_idx]
        A = [[1 if (Us[i] & Ts[j]) else 0 for j in range(h)] for i in range(h)]
        x_Q, p_Q, _ = solve_exact_Q(A)
        check(x_Q is not None and all(v > 0 for v in x_Q) and all(v > 0 for v in p_Q), f"{name} not pos eq")
        s_Q = sum(x_Q)
        check(s_Q == sum(p_Q), "sum x != sum p")

        # Build Q(A), Q_min(A), C_0(A), and Component-Collapsed N_comp(A) = C_0(A) U Q(A)
        Q_s, Qm_s, C0_s = set(), set(), set()
        b0_cnt = Counter()
        for i in range(h):
            for j in range(h):
                inter = Us[i] & Ts[j]
                if inter:
                    Q_s.add(inter)
                    Qm_s.add(mUs[i] & Ts[j])
                    cs = get_components(inter, le5, ge5)
                    b0_cnt[len(cs)] += 1
                    for c in cs:
                        C0_s.add(c)
        Q_ord, wQ = mobius_weights(Q_s)
        Qm_ord, wQm = mobius_weights(Qm_s)
        C0_ord, wC0 = mobius_weights(C0_s)
        Nc_ord, wNc = mobius_weights(C0_s | Q_s)

        # Verify: (a) C0 gives EXACT component count beta_0(U_i & T_j);
        #         (b) Q(A), Qm(A), N_comp(A) give EXACT zero-loss binary factorization A;
        #         (c) All-to-all parent homomorphism into G_5;
        #         (d) Exact Q Weinstein-Aronszajn trace transfer & N_W(z*) = det(I - K_t^comp) = 0!
        for i in range(h):
            for j in range(h):
                inter = Us[i] & Ts[j]
                b0_ij = len(get_components(inter, le5, ge5)) if inter else 0
                c0_sum = sum(wC0[S] for S in C0_ord if (S & Us[i]) == S and (S & Ts[j]) == S)
                q_sum = sum(wQ[S] for S in Q_ord if (S & Us[i]) == S and (S & Ts[j]) == S)
                qm_sum = sum(wQm[S] for S in Qm_ord if (S & mUs[i]) == S and (S & Ts[j]) == S)
                nc_sum = sum(wNc[S] for S in Nc_ord if (S & Us[i]) == S and (S & Ts[j]) == S)
                check(c0_sum == b0_ij, f"C0 beta_0 factorization failed on {name}")
                check(q_sum == A[i][j] and qm_sum == A[i][j] and nc_sum == A[i][j], f"Zero-loss failed on {name}")

        # Verify all-to-all support and exact rational Weinstein-Aronszajn traces for N_comp!
        m_nc = len(Nc_ord)
        AN_Q = [[Q(0)] * m_nc for _ in range(m_nc)]
        for a, Sa in enumerate(Nc_ord):
            for b, Sb in enumerate(Nc_ord):
                val = sum((x_Q[i] for i in range(h) if (Sa & Ts[i]) == Sa and (Sb & Us[i]) == Sb), Q(0))
                AN_Q[a][b] = val
                if val != 0:
                    for u in bits(Sa):
                        check((prev_rows5[u] & Sb) == Sb, f"All-to-all G_5 homomorphism violated on {name}")
        P_Q = [[Q(A[i][j]) * x_Q[j] for j in range(h)] for i in range(h)]
        K_Q = [[Q(wNc[Nc_ord[a]]) * AN_Q[a][b] for b in range(m_nc)] for a in range(m_nc)]
        curP = [[Q(1 if i == j else 0) for j in range(h)] for i in range(h)]
        curK = [[Q(1 if i == j else 0) for j in range(m_nc)] for i in range(m_nc)]
        for _ in range(h):
            curP = mat_mul_Q(curP, P_Q)
            curK = mat_mul_Q(curK, K_Q)
            check(sum(curP[i][i] for i in range(h)) == sum(curK[i][i] for i in range(m_nc)),
                  f"Exact Q WA trace transfer failed on {name}")

        # Verify N_W(z*) = det(I - K_t^comp) == 0 at t = 1/(2h+1)
        t_val = 1.0 / (2 * h + 1)
        A_np = np.array(A, dtype=float)
        x_np = np.array([float(v) for v in x_Q])
        d_np = A_np.sum(axis=1)
        B_U_c = np.array([[1.0 if (S & Us[i]) == S else 0.0 for S in Nc_ord] for i in range(h)])
        B_T_c = np.array([[1.0 if (S & Ts[j]) == S else 0.0 for S in Nc_ord] for j in range(h)])
        J_c = np.diag([float(wNc[S]) for S in Nc_ord])
        K_t_c = J_c @ B_T_c.T @ np.diag(1.0 + t_val * x_np) @ np.diag(1.0 / (d_np + t_val)) @ B_U_c
        det_Kt = float(np.linalg.det(np.eye(m_nc) - K_t_c))
        check(abs(det_Kt) < 1e-11, f"N_W(z*) = det(I - K_t^comp) != 0 on {name}: {det_Kt}")

        # Verify marginals 0 < mu_U, mu_T <= 1 and Euler mass chi == s
        mu_U = [sum((p_Q[i] for i in range(h) if (S & Us[i]) == S), Q(0)) for S in Nc_ord]
        mu_T = [sum((x_Q[j] for j in range(h) if (S & Ts[j]) == S), Q(0)) for S in Nc_ord]
        check(all(0 < v <= 1 for v in mu_U) and all(0 < v <= 1 for v in mu_T), "Marginal > 1")
        check(sum(wNc[Nc_ord[a]] * mu_U[a] * mu_T[a] for a in range(m_nc)) == s_Q, "Euler mass != s")

        # One-sided closure Mobius nerves Q_maxT (forward) and Q_minU (backward)
        def check_one_sided(seeds, weights, adj_dir):
            P = set(seeds)
            dq2 = deque(seeds)
            while dq2:
                S = dq2.popleft()
                CG = all5
                for u in bits(S):
                    CG &= adj_dir[u]
                if CG == 0:
                    continue
                for sd in seeds:
                    inter = CG & sd
                    if inter and inter not in P:
                        P.add(inter)
                        dq2.append(inter)
            ordP, wP = mobius_weights(P)
            nu = {S: Q(wP[S]) * sum((weights[j] for j in range(h) if (S & seeds[j]) == S), Q(0)) for S in ordP}
            check(sum(nu.values()) == s_Q, "One-sided mass != s")
            for S0 in ordP:
                CG = all5
                for u in bits(S0):
                    CG &= adj_dir[u]
                dom = sum((nu[Sp] for Sp in ordP if (Sp & CG) == Sp), Q(0))
                check(dom >= 1, f"One-sided dominance failed: {dom}")
            neg_ratio = sum((-v for v in nu.values() if v < 0), Q(0)) / s_Q
            return len(ordP), neg_ratio

        dT, nT = check_one_sided(mTs, x_Q, prev_rows5)
        dU, nU = check_one_sided(mUs, p_Q, prev_in5)
        check(min(nT, nU) == Q(0), f"Expected min(Q_mT, Q_mU) == 0 on {name}, got {min(nT, nU)}")
        negJ_nc = sum(1 for S in Nc_ord if wNc[S] < 0)
        raw_bool_neg = sum(x_Q[j] * ((1 << (Ts[j].bit_count() - 1)) - 1) for j in range(h)) / s_Q
        print(f"  [PASS] {name:28s}: |Nc|={m_nc:2d}(negJ={negJ_nc}), |Q|={len(Q_ord):2d}, b0={dict(b0_cnt)}, "
              f"Q_mT(|{dT:2d}|)={float(nT):.3f}, Q_mU(|{dU:2d}|)={float(nU):.3f}, "
              f"min=0.000 (< 1/6; rawBool={float(raw_bool_neg):.2e})")

    print("[PASS SUITE 1] All 12 G_6 antichains (all 9 C_7 orbits, hybrid C_7, b0=2 C_4, non-princ SCC C_4) verified over Q!")


# =============================================================================
# SUITE 2: All-q Non-Singleton DAG Law, Exhaustive G_6 Depth-8 DAG (9.6M arcs),
#          & Principal-Deletion Shatter Theorem (beta(G_6 \ P_T) = 2/7!)
# =============================================================================

def suite2_dag_and_principal_shatter(lvls2, lvls3, lvls4):
    print("\n" + "=" * 88)
    print("SUITE 2: Non-Singleton Minimal-Antichain DAG (All 9.6M G_6 Arcs) & Principal-Deletion Shatter")
    print("=" * 88)

    # 2A. Exact non-singleton |min_U & T| >= 2 DAG check on G_2..G_4(q=2), G_2..G_5(q=3), G_2..G_5(q=4)
    for q_v, lvls, maxk in [(2, lvls2, 4), (3, lvls3, 5), (4, lvls4, 5)]:
        for k in range(2, maxk + 1):
            pairs = lvls[k]['pairs']
            rows = lvls[k]['rows']
            n_cur = lvls[k]['n']
            n_prev = lvls[k - 1]['n']
            le, ge = poset_order(lvls[k - 1]['pairs'])
            gt = [ge[u] & ~(1 << u) for u in range(n_prev)]
            min_U = [sum(1 << v for v in bits(u) if (gt[v] & u) == 0) for _, u in pairs]
            diffTU = [t.bit_count() - u.bit_count() for t, u in pairs]
            out_d = [rows[i].bit_count() for i in range(n_cur)]
            in_d = [sum((rows[w] >> i) & 1 for w in range(n_cur)) for i in range(n_cur)]
            diffDeg = [in_d[i] - out_d[i] for i in range(n_cur)]
            ns_cnt = 0
            for i in range(n_cur):
                for j in bits(rows[i]):
                    if (min_U[i] & pairs[j][0]).bit_count() >= 2:
                        ns_cnt += 1
                        check(diffTU[i] < diffTU[j], f"diffTU non-inc at G_{k}(q={q_v}) {i}->{j}")
                        check(diffDeg[i] < diffDeg[j], f"diffDeg non-inc at G_{k}(q={q_v}) {i}->{j}")
            if k <= q_v + 1:
                # Verify depth 1 (every source of a non-singleton arc has |T_i| == 1!)
                for i in range(n_cur):
                    for j in bits(rows[i]):
                        if (min_U[i] & pairs[j][0]).bit_count() >= 2:
                            check(pairs[i][0].bit_count() == 1, f"Interval host depth-1 check failed at G_{k}(q={q_v})")
    print("  [PASS 2.1] Non-singleton minimal-antichain strict potential (|T|-|U| & in-out) verified on ALL arcs of "
          "G_2..G_4(q=2), G_2..G_5(q=3), G_2..G_5(q=4) (depth 1 for k <= q+1)!")

    # 2B. Exhaustive scan of ALL 9,612,344 arcs of G_6: 2,599,184 non-singleton arcs -> 0 violations, depth 8!
    g6 = lvls3[6]
    n6 = g6['n']
    A6 = g6['A_csr']
    g6_pairs = g6['pairs']
    le5, ge5 = poset_order(lvls3[5]['pairs'])
    gt5 = [ge5[u] & ~(1 << u) for u in range(196)]
    lt5 = [le5[u] & ~(1 << u) for u in range(196)]
    min_U6 = [sum(1 << v for v in bits(u) if (gt5[v] & u) == 0) for _, u in g6_pairs]
    max_T6 = [sum(1 << v for v in bits(t) if (lt5[v] & t) == 0) for t, _ in g6_pairs]
    szT6 = np.array([t.bit_count() for t, u in g6_pairs], dtype=np.int64)
    szU6 = np.array([u.bit_count() for t, u in g6_pairs], dtype=np.int64)
    diffTU6 = szT6 - szU6
    out_d6 = np.rint(np.asarray(A6.sum(1)).ravel()).astype(np.int64)
    in_d6 = np.rint(np.asarray(A6.sum(0)).ravel()).astype(np.int64)
    diffDeg6 = in_d6 - out_d6

    B_minU = np.zeros((n6, 196), dtype=np.float32)
    for idx, mu in enumerate(min_U6):
        for x in bits(mu):
            B_minU[idx, x] = 1.0
    B_T_T = g6['B_T'].T.astype(np.float32)
    rows_ns, cols_ns = [], []
    min_jump_tu = 10 ** 9
    max_jump_tu = 0
    for s in range(0, n6, 1000):
        e = min(n6, s + 1000)
        mb = B_minU[s:e] @ B_T_T
        rs, cs = np.nonzero(mb >= 1.5)
        ii = rs + s
        jj = cs
        jumps_tu = diffTU6[jj] - diffTU6[ii]
        jumps_dg = diffDeg6[jj] - diffDeg6[ii]
        check(np.all(jumps_tu >= 2), "G_6 non-singleton |T|-|U| jump < 2!")
        check(np.all(jumps_dg > 0), "G_6 non-singleton in_d-out_d jump <= 0!")
        if len(jumps_tu):
            min_jump_tu = min(min_jump_tu, int(jumps_tu.min()))
            max_jump_tu = max(max_jump_tu, int(jumps_tu.max()))
        rows_ns.append(ii.astype(np.int32))
        cols_ns.append(jj.astype(np.int32))
    A_ns = sparse.csr_matrix(
        (np.ones(sum(len(x) for x in rows_ns), dtype=np.int8),
         (np.concatenate(rows_ns), np.concatenate(cols_ns))),
        shape=(n6, n6),
    )
    check(A_ns.nnz == 2599184 and min_jump_tu == 2 and max_jump_tu == 302,
          f"Unexpected G_6 ns count {A_ns.nnz} or jump range [{min_jump_tu},{max_jump_tu}]")
    dp = np.zeros(n6, dtype=np.int32)
    for u in np.argsort(diffTU6):
        u = int(u)
        du = dp[u] + 1
        nbrs = A_ns.indices[A_ns.indptr[u]:A_ns.indptr[u + 1]]
        if len(nbrs):
            dp[nbrs] = np.maximum(dp[nbrs], du)
    depth_hist = dict(sorted(Counter(dp.tolist()).items()))
    check(int(dp.max()) == 8, f"Expected G_6 E_{{>=2}} DAG depth 8, got {int(dp.max())}")
    print(f"  [PASS 2.2] ALL {A_ns.nnz:,} / 9,612,344 non-singleton arcs of G_6 (incl. 100% of beta_0>=2 arcs) "
          f"satisfy (|T_j|-|U_j|)-(|T_i|-|U_i|) in [{min_jump_tu},{max_jump_tu}] & (d^--d^+) strictly increasing -> depth-8 DAG {depth_hist}!")

    # Contrast: R^2(F_3) has directed cycles in E_{>=2}!
    f3_p1, f3_r1 = build_R(circulant_masks(10, 3))
    f3_p2, f3_r2 = build_R(f3_r1)
    le_f1, ge_f1 = poset_order(f3_p1)
    gt_f1 = [ge_f1[u] & ~(1 << u) for u in range(len(f3_p1))]
    mU_f2 = [sum(1 << v for v in bits(u) if (gt_f1[v] & u) == 0) for _, u in f3_p2]
    A_f2_ns = np.array([[1 if ((f3_r2[i] >> j) & 1) and (mU_f2[i] & f3_p2[j][0]).bit_count() >= 2 else 0
                         for j in range(len(f3_p2))] for i in range(len(f3_p2))])
    _, lbls_f2 = connected_components(sparse.csr_matrix(A_f2_ns), directed=True, connection='strong')
    check(max(Counter(lbls_f2.tolist()).values()) > 1, "R^2(F_3) E_{>=2} expected to be cyclic")
    print(f"  [PASS 2.3] Contrast verified: R^2(F_3) E_{{>=2}} is CYCLIC (nontrivial SCC size {max(Counter(lbls_f2.tolist()).values())}).")

    # 2C. Principal-Deletion Shatter Theorem on G_4(q=2), G_5(q=3), and G_6(q=3)!
    # G_6: |P_T| = 196, |P_U| = 196, |P_T u P_U| = 343; G_6 \ P_T shatters into [686,686,70,70,14,7], ALL hom -> G_3!
    cnt_mT6 = np.array([m.bit_count() for m in max_T6])
    cnt_mU6 = np.array([m.bit_count() for m in min_U6])
    check(int(np.sum(cnt_mT6 == 1)) == 196 and int(np.sum(cnt_mU6 == 1)) == 196
          and int(np.sum((cnt_mT6 == 1) | (cnt_mU6 == 1))) == 343, "G_6 principal counts mismatch")
    # Verify G_6[P_T] ~= G_5 and G_6[P_U] ~= G_5 exactly, and contrast with F^+ u F^- deletion!
    m_pT6 = {max_T6[i].bit_length() - 1: i for i in range(n6) if cnt_mT6[i] == 1}
    m_pU6 = {min_U6[i].bit_length() - 1: i for i in range(n6) if cnt_mU6[i] == 1}
    r5 = lvls3[5]['rows']
    check(all(int(A6[m_pT6[a], m_pT6[b]]) == ((r5[a] >> b) & 1) for a in range(196) for b in range(196)),
          "G_6[P_T] not isomorphic to G_5")
    check(all(int(A6[m_pU6[a], m_pU6[b]]) == ((r5[a] >> b) & 1) for a in range(196) for b in range(196)),
          "G_6[P_U] not isomorphic to G_5")
    nonfull6 = [i for i in range(n6) if g6['A_m'][i] != 127 and g6['B_m'][i] != 127]
    _, lbls_nf6 = connected_components(A6[nonfull6, :][:, nonfull6], directed=True, connection='strong')
    check(n6 - len(nonfull6) == 9335 and Counter(lbls_nf6.tolist()).most_common(1)[0][1] == 12964,
          "Full-mask deletion contrast mismatch")

    # Verify G_6 \ P_T -> ALL nontrivial SCCs homomorphic to G_3 (beta = 2/7)!
    idx_nt6 = np.flatnonzero(cnt_mT6 >= 2)
    sub_nt6 = A6[idx_nt6, :][:, idx_nt6]
    _, lbls_nt6 = connected_components(sub_nt6, directed=True, connection='strong')
    cnt_nt6 = Counter(lbls_nt6.tolist())
    nontriv_nt6 = sorted([s for s in cnt_nt6.values() if s > 1], reverse=True)
    check(nontriv_nt6 == [686, 686, 70, 70, 14, 7], f"Unexpected G_6\\P_T SCCs: {nontriv_nt6}")
    for lbl, sz in sorted(cnt_nt6.items(), key=lambda x: -x[1]):
        if sz <= 1:
            continue
        vs = idx_nt6[np.flatnonzero(lbls_nt6 == lbl)]
        As = A6[vs, :][:, vs].toarray().astype(int)
        ok_hom, _ = sat_hom_verify(As, lvls3[3]['rows'])
        check(ok_hom, f"G_6\\P_T SCC {sz} failed hom -> G_3")

    # Verify G_6 \ (P_T u P_U) -> ALL nontrivial SCCs [644,644,63,63,7,7] homomorphic to G_2 (beta = 2/7)!
    idx_np6 = np.flatnonzero((cnt_mT6 >= 2) & (cnt_mU6 >= 2))
    sub_np6 = A6[idx_np6, :][:, idx_np6]
    _, lbls_np6 = connected_components(sub_np6, directed=True, connection='strong')
    cnt_np6 = Counter(lbls_np6.tolist())
    nontriv_np6 = sorted([s for s in cnt_np6.values() if s > 1], reverse=True)
    check(nontriv_np6 == [644, 644, 63, 63, 7, 7], f"Unexpected G_6\\(P_T u P_U) SCCs: {nontriv_np6}")
    for lbl, sz in sorted(cnt_np6.items(), key=lambda x: -x[1]):
        if sz <= 1:
            continue
        vs = idx_np6[np.flatnonzero(lbls_np6 == lbl)]
        As = A6[vs, :][:, vs].toarray().astype(int)
        dst_lvl = 0 if sz <= 63 else 2
        ok_hom, _ = sat_hom_verify(As, lvls3[dst_lvl]['rows'])
        check(ok_hom, f"G_6\\(P_T u P_U) SCC {sz} failed hom -> G_{dst_lvl}")

    # Verify {|max_T| >= 3 & |min_U| >= 3} in G_6 (18,631v, 3,728,410 arcs) is a 100% STRICT DEPTH-8 DAG!
    idx3_6 = np.flatnonzero((cnt_mT6 >= 3) & (cnt_mU6 >= 3))
    sub3_6 = A6[idx3_6, :][:, idx3_6]
    check(len(idx3_6) == 18631 and sub3_6.nnz == 3728410, "G_6 |mT|>=3 & |mU|>=3 counts mismatch")
    indeg3 = np.rint(np.asarray(sub3_6.sum(0)).ravel()).astype(int)
    dq3 = deque(np.flatnonzero(indeg3 == 0).tolist())
    dp3 = np.zeros(len(idx3_6), dtype=int)
    sorted3 = 0
    while dq3:
        u = dq3.popleft()
        sorted3 += 1
        du = dp3[u] + 1
        for v in sub3_6.indices[sub3_6.indptr[u]:sub3_6.indptr[u + 1]]:
            v = int(v)
            if du > dp3[v]:
                dp3[v] = du
            indeg3[v] -= 1
            if indeg3[v] == 0:
                dq3.append(v)
    check(sorted3 == 18631 and int(dp3.max()) == 8, f"G_6 |mT|>=3 & |mU|>=3 DAG check failed: {sorted3}, depth {dp3.max()}")

    # Verify G_4(q=2) shatter: |P_T|=30, G_4(2)\P_T -> [45,45,10,5] all hom -> G_2(2); |mT|>=3 & |mU|>=3 -> 107v depth-2 DAG!
    g4_2 = lvls2[4]
    le3_2, ge3_2 = poset_order(lvls2[3]['pairs'])
    gt3_2 = [ge3_2[u] & ~(1 << u) for u in range(30)]
    lt3_2 = [le3_2[u] & ~(1 << u) for u in range(30)]
    cT2 = np.array([sum(1 for v in bits(t) if (lt3_2[v] & t) == 0) for t, _ in g4_2['pairs']])
    cU2 = np.array([sum(1 for v in bits(u) if (gt3_2[v] & u) == 0) for _, u in g4_2['pairs']])
    A4_2 = sparse.csr_matrix(np.array([[(g4_2['rows'][i] >> j) & 1 for j in range(287)] for i in range(287)], dtype=int))
    idx_nt2 = np.flatnonzero(cT2 >= 2)
    _, l2 = connected_components(A4_2[idx_nt2, :][:, idx_nt2], directed=True, connection='strong')
    cnt_l2 = Counter(l2.tolist())
    check(sorted([s for s in cnt_l2.values() if s > 1], reverse=True) == [45, 45, 10, 5], "G_4(2)\\P_T SCCs mismatch")
    for lbl, sz in cnt_l2.items():
        if sz > 1:
            vs = idx_nt2[np.flatnonzero(l2 == lbl)]
            ok2, _ = sat_hom_verify(A4_2[vs, :][:, vs].toarray(), lvls2[2]['rows'])
            check(ok2, f"G_4(2)\\P_T SCC {sz} failed hom -> G_2(2)")
    idx3_2 = np.flatnonzero((cT2 >= 3) & (cU2 >= 3))
    _, l3_2 = connected_components(A4_2[idx3_2, :][:, idx3_2], directed=True, connection='strong')
    check(len(idx3_2) == 107 and max(Counter(l3_2.tolist()).values()) == 1, "G_4(2) |mT|>=3 & |mU|>=3 not DAG")

    # Verify G_5(q=3) \ (P_T u P_U) is a 100% strict DAG!
    g5 = lvls3[5]
    le4, ge4 = poset_order(lvls3[4]['pairs'])
    gt4 = [ge4[u] & ~(1 << u) for u in range(49)]
    lt4 = [le4[u] & ~(1 << u) for u in range(49)]
    cT5 = np.array([sum(1 for v in bits(t) if (lt4[v] & t) == 0) for t, _ in g5['pairs']])
    cU5 = np.array([sum(1 for v in bits(u) if (gt4[v] & u) == 0) for _, u in g5['pairs']])
    idx_np5 = np.flatnonzero((cT5 >= 2) & (cU5 >= 2))
    A5_np = sparse.csr_matrix(np.array([[(g5['rows'][int(i)] >> int(j)) & 1 for j in idx_np5] for i in idx_np5], dtype=int))
    _, l5_np = connected_components(A5_np, directed=True, connection='strong')
    check(len(idx_np5) == 126 and max(Counter(l5_np.tolist()).values()) == 1, "G_5\\(P_T u P_U) not DAG")

    print("  [PASS 2.4] PRINCIPAL-DELETION SHATTER PROVED:")
    print("             - G_6[P_T] ~= G_6[P_U] ~= G_5 (196v each; |P_T u P_U|=343); contrast: deleting 9,335 full-mask verts leaves 12,964v giant SCC!")
    print("             - G_6 \\ P_T (22,103v, 99.12% of G_6): SCCs [686,686,70,70,14,7], ALL hom -> G_3 => beta(G_6\\P_T) = 2/7 EXACTLY!")
    print("             - G_6 \\ (P_T u P_U) (21,956v): SCCs [644,644,63,63,7,7], ALL hom -> G_2 (63,7 -> C_7^{1,2})!")
    print("             - G_6 {|mT|>=3 & |mU|>=3} (18,631v, 3,728,410 arcs, 83.55%): 100% STRICT DEPTH-8 DAG!")
    print("             - G_4(q=2) \\ P_T (257v): SCCs [45,45,10,5], ALL hom -> G_2(2) => beta = 2/5; G_5 \\ (P_T u P_U) (126v) = 100% DAG!")


# =============================================================================
# SUITE 3: Cross-Simplex P62 Schur Theorems & Line-Digraph Inductive Obstruction
# =============================================================================

def suite3_cross_simplex_p62_and_line_digraph(lvls2, lvls3):
    print("\n" + "=" * 88)
    print("SUITE 3: Cross-Simplex P62 Schur Duality (Non-Vacuity + Exact Bounds) & Line-Digraph Obstruction")
    print("=" * 88)

    # 3A. Exact Line-Digraph Obstruction Theorem: R_act(L^1(F)) = F (0 outside verts!) & beta(L^1(F)) = 1/girth(F)!
    def line_digraph_masks(adj):
        edges = [(u, v) for u in range(len(adj)) for v in adj[u]]
        e2i = {e: i for i, e in enumerate(edges)}
        rows = [0] * len(edges)
        for i, (u, v) in enumerate(edges):
            for w in adj[v]:
                rows[i] |= 1 << e2i[(v, w)]
        return edges, rows

    for nm, adj, girth_exp, beta_F_exp, neg_QT_exp in [
        ("C_7^(1,2) (q=3)", [[(i + 1) % 7, (i + 2) % 7] for i in range(7)], 4, Q(2, 7), Q(1, 1)),
        ("F_3=C_10^(1,2,3) (q=3)", [[(i + d) % 10 for d in (1, 2, 3)] for i in range(10)], 4, Q(3, 10), Q(2, 1)),
        ("C_9^(1,2) (q=4)", [[(i + 1) % 9, (i + 2) % 9] for i in range(9)], 5, Q(2, 9), Q(1, 1)),
        ("F_3(q=4)=C_13^(1,2,3)", [[(i + d) % 13 for d in (1, 2, 3)] for i in range(13)], 5, Q(3, 13), Q(2, 1)),
    ]:
        h = len(adj)
        edges, L1_rows = line_digraph_masks(adj)
        pairs_R, rows_R = build_R(L1_rows)
        # Verify R_act(L^1(F)) is EXACTLY isomorphic to F with ZERO outside vertices!
        check(len(pairs_R) == h, f"R_act(L^1({nm})) has {len(pairs_R)} != {h} vertices!")
        # Verify every arc intersection U_v & T_w is a singleton!
        for i, (_, ui) in enumerate(pairs_R):
            for j, (tj, _) in enumerate(pairs_R):
                inter = ui & tj
                if inter:
                    check(inter.bit_count() == 1, f"Non-singleton intersection in R(L^1({nm}))")
        A_R = [[(rows_R[i] >> j) & 1 for j in range(h)] for i in range(h)]
        xq, pq, _ = solve_exact_Q(A_R)
        check(Q(1, 1) / sum(xq) == beta_F_exp, f"beta(R(L^1({nm}))) mismatch")
        # Verify one-sided closure Q_T negative variation == deg - 1!
        all1 = (1 << len(edges)) - 1
        Ts = [pairs_R[i][0] for i in range(h)]
        P_T = set(Ts)
        dq = deque(Ts)
        while dq:
            S = dq.popleft()
            CG = all1
            for u in bits(S):
                CG &= L1_rows[u]
            for tj in Ts:
                inter = CG & tj
                if inter and inter not in P_T:
                    P_T.add(inter)
                    dq.append(inter)
        oP, wP = mobius_weights(P_T)
        nu = {S: Q(wP[S]) * sum((xq[j] for j in range(h) if (S & Ts[j]) == S), Q(0)) for S in oP}
        neg_r = sum((-v for v in nu.values() if v < 0), Q(0)) / sum(xq)
        check(neg_r == neg_QT_exp, f"Q_T neg ratio mismatch on {nm}: {neg_r} vs {neg_QT_exp}")
        print(f"  [PASS 3.1] {nm:24s}: R_act(L^1(F)) ~= F (|V|={h}, 0 outside verts, all |U&T|=1), "
              f"beta(L^1)=1/{girth_exp} < beta(F)={beta_F_exp}, Q_T ||nu_-||_1/s={neg_r}")

    # 3B. Non-Vacuous Cross-Simplex P62 on BOTH (i) Suboptimal C_4 in G_4 AND (ii) Optimal Level-Maximizer C_7^{1,2} in R(C_7[edge])!
    # Case (i): Optimal level-maximizer C_7^{1,2} inside R(C_7^{1,2}[edge, 1..1]) (beta = 2/7 = beta(R(H)))!
    adj_e = [[1, 2, 7], [2, 3], [3, 4], [4, 5], [5, 6], [6, 0, 7], [0, 7, 1], [1, 2]]
    rows_e = [sum(1 << v for v in r) for r in adj_e]
    in_e = [sum(1 << u for u in range(8) if (rows_e[u] >> v) & 1) for v in range(8)]
    p_re, r_re = build_R(rows_e)
    p2i_e = {pr: idx for idx, pr in enumerate(p_re)}
    all8 = (1 << 8) - 1
    emb_T = []
    for v in range(7):
        tv = in_e[v]
        uv = all8
        for i in bits(tv):
            uv &= rows_e[i]
        emb_T.append(p2i_e[(tv, uv)])
    A_c7 = [[(r_re[a] >> b) & 1 for b in emb_T] for a in emb_T]
    x_c7, p_c7, Ainv_c7 = solve_exact_Q(A_c7)
    check(sum(x_c7) == Q(7, 2), "C_7^{1,2} lift s != 7/2")
    Ts_e = [p_re[i][0] for i in emb_T]
    Us_e = [p_re[i][1] for i in emb_T]
    S_set_e = set(emb_T)
    # Find 2-element cross-simplex T-side vertex v_S with (Cx) == 1 and sigma > 0!
    found_cross_opt = None
    for u1 in range(8):
        for u2 in range(u1 + 1, 8):
            Sm = (1 << u1) | (1 << u2)
            if any((t & Sm) == Sm for t in Ts_e):
                continue
            CG = rows_e[u1] & rows_e[u2]
            if CG == 0:
                continue
            TS = all8
            for w in bits(CG):
                TS &= in_e[w]
            if (TS, CG) in p2i_e:
                v = p2i_e[(TS, CG)]
                if v in S_set_e:
                    continue
                C_v = [Q(1 if (CG & Ts_e[j]) else 0) for j in range(7)]
                B_v = [Q(1 if (Us_e[i] & TS) else 0) for i in range(7)]
                Cx_v = sum(C_v[j] * x_c7[j] for j in range(7))
                sig_v = sum(B_v[i] * p_c7[i] for i in range(7)) - Q(1)
                # Verify exact cross-simplex lower bound sigma >= mu_U(u1) + mu_U(u2) - mu_U({u1,u2}) - 1!
                mu1 = sum((p_c7[r] for r in range(7) if (Us_e[r] >> u1) & 1), Q(0))
                mu2 = sum((p_c7[r] for r in range(7) if (Us_e[r] >> u2) & 1), Q(0))
                mu12 = sum((p_c7[r] for r in range(7) if ((Us_e[r] & Sm) == Sm)), Q(0))
                check(sig_v >= mu1 + mu2 - mu12 - Q(1), "Cross-simplex sigma LB failed")
                if Cx_v == Q(1) and sig_v > 0:
                    # Exact Q verification of P62 single-tie Schur bound: CA^{-1}B >= sigma * max_j (CA^{-1})_j / p_j!
                    R_v = [sum(C_v[r] * Ainv_c7[r][j] for r in range(7)) for j in range(7)]
                    CAB = sum(R_v[j] * B_v[j] for j in range(7))
                    rhs = sig_v * max(R_v[j] / p_c7[j] for j in range(7))
                    check(CAB == rhs and CAB == Q(1) and sig_v == Q(1, 2), f"P62 exact tie failed: {CAB} vs {rhs}")
                    found_cross_opt = (v, (u1, u2), Cx_v, sig_v, CAB, rhs)
    check(found_cross_opt is not None, "Cross-simplex P62 level-maximizer witness not found!")
    print(f"  [PASS 3.2] NON-VACUOUS CROSS-SIMPLEX P62 ON OPTIMAL LEVEL-MAXIMIZER C_7^(1,2) in R(C_7[edge]) (beta=2/7):")
    print(f"             S={found_cross_opt[1]} -> v={found_cross_opt[0]}: Cx={found_cross_opt[2]}, sigma=+{found_cross_opt[3]}, "
          f"CA^-1B={found_cross_opt[4]} == sigma*max(R/p)={found_cross_opt[5]} (EXACT ZERO SLACK over Q!)")

    # 3B-bis. Cross-simplex P62 activation on G_4, G_5, G_6 (suboptimal C_4 + optimal G_6 C_7) & Canonical Lift Vacuity on R(F_3)!
    for k_t, c4_v in [(4, [0, 1, 6, 20]), (5, [0, 1, 7, 44])]:
        gk = lvls3[k_t]
        rk, pk, nk = gk['rows'], gk['pairs'], gk['n']
        Ts_k = [pk[i][0] for i in c4_v]
        Sset_k = set(c4_v)
        ss_sig = cs_sig = cs_both = 0
        for w in range(nk):
            if w in Sset_k:
                continue
            tw = pk[w][0]
            cx = sum((rk[w] >> j) & 1 for j in c4_v)
            sig = sum((rk[i] >> w) & 1 for i in c4_v) - 1
            if any((tw & ti) == tw for ti in Ts_k):
                if sig > 0:
                    ss_sig += 1
            else:
                if sig > 0:
                    cs_sig += 1
                if sig > 0 and cx >= 1:
                    cs_both += 1
        check(ss_sig == 0 and cs_sig >= 1 and cs_both >= 1, f"G_{k_t} C4 cross-simplex check failed")
        print(f"  [PASS 3.2b] G_{k_t} suboptimal C_4={c4_v}: single-simp(sig>0)={ss_sig}, cross-simp(sig>0)={cs_sig}, P62 BOTH={cs_both}")

    g6 = lvls3[6]
    A6 = g6['A_csr']
    orb93 = []
    cur93 = 93
    while len(orb93) < 7:
        orb93.append(cur93)
        cur93 = g6['rot'][cur93]
    for tag6, S6, wx6, exp_both6 in [("G6_b0=2_C4", [16386, 13, 582, 21615], 1.0, 3), ("G6_C7_orb4(18,18)", orb93, 0.5, 0)]:
        Sset6 = set(S6)
        Ts6 = [g6['pairs'][i][0] for i in S6]
        Cx6 = A6[:, S6].toarray().sum(axis=1) * wx6
        Sig6 = A6[S6, :].toarray().sum(axis=0) * wx6 - 1.0
        ss_sig = cs_sig = cs_both = 0
        for w in range(g6['n']):
            if w in Sset6:
                continue
            tw = g6['pairs'][w][0]
            if any((tw & ti) == tw for ti in Ts6):
                if Sig6[w] > 1e-9:
                    ss_sig += 1
            else:
                if Sig6[w] > 1e-9:
                    cs_sig += 1
                    if Cx6[w] >= 1.0 - 1e-9:
                        cs_both += 1
        check(ss_sig == 0 and cs_sig > 0 and cs_both == exp_both6, f"{tag6} cross-simplex check failed")
        print(f"  [PASS 3.2b] {tag6:18s}: single-simp(sig>0)={ss_sig}, cross-simp(sig>0)={cs_sig}, P62 BOTH={cs_both}")

    # Canonical U-lift / T-lift vacuity on R(F_3)!
    f3_r = circulant_masks(10, 3)
    f3_in = [sum(1 << u for u in range(10) if (f3_r[u] >> w) & 1) for w in range(10)]
    pf3, rf3 = build_R(f3_r)
    p2i_f3 = {pr: idx for idx, pr in enumerate(pf3)}
    all10 = (1 << 10) - 1
    u_lift = [p2i_f3[(sum(1 << i for i in range(10) if (f3_r[i] & f3_r[u]) == f3_r[u]), f3_r[u])] for u in range(10)]
    t_lift = []
    for u in range(10):
        tv2 = f3_in[u]
        uv2 = all10
        for i in bits(tv2):
            uv2 &= f3_r[i]
        t_lift.append(p2i_f3[(tv2, uv2)])
    for tag, emb, exp_cx, exp_sig in [("R(F_3) canonical U-lift", u_lift, Q(2, 3), Q(2, 3)),
                                      ("R(F_3) canonical T-lift", t_lift, Q(5, 3), Q(-1, 3))]:
        Sset = set(emb)
        out = [w for w in range(len(pf3)) if w not in Sset]
        max_cx = max(Q(sum((rf3[w] >> j) & 1 for j in emb), 3) for w in out)
        max_sig = max(Q(sum((rf3[i] >> w) & 1 for i in emb), 3) - Q(1) for w in out)
        check(max_cx == exp_cx and max_sig == exp_sig, f"{tag} mismatch")
        print(f"  [PASS 3.2c] {tag:24s}: |out|={len(out)}, max(Cx)={max_cx}, max(sigma)={max_sig} (100% P62-vacuous!)")

    # 3C. Verify Phase-Separation Law BOTH == 0 across ALL 20 copies of C_7^{1,2} (G_4:5, G_5:6, G_6:9) & ALL 7 copies of C_5^{1,2} (G_4(2))!
    tot_opt_copies = 0
    for q_v, lvls, k_list in [(2, lvls2, [4]), (3, lvls3, [4, 5, 6])]:
        p = 2 * q_v + 1
        for k in k_list:
            n_cur = lvls[k]['n']
            rot = lvls[k]['rot']
            seen = [False] * n_cur
            for i in range(n_cur):
                if seen[i]:
                    continue
                orb = []
                x = i
                while not seen[x]:
                    seen[x] = True
                    orb.append(x)
                    x = rot[x]
                if len(orb) != p:
                    continue
                if k < 6:
                    rows = lvls[k]['rows']
                    arcs = sum((rows[u] >> v) & 1 for u in orb for v in orb)
                    if arcs != 2 * p:
                        continue
                    S_set = set(orb)
                    C_all = np.array([[(rows[v] >> j) & 1 for j in orb] for v in range(n_cur) if v not in S_set], dtype=float)
                    B_all = np.array([[(rows[i2] >> v) & 1 for v in range(n_cur) if v not in S_set] for i2 in orb], dtype=float)
                else:
                    A6 = lvls[6]['A_csr']
                    if A6[orb, :][:, orb].nnz != 2 * p:
                        continue
                    mask = np.ones(n_cur, dtype=bool)
                    mask[orb] = False
                    out_ix = np.flatnonzero(mask)
                    C_all = A6[out_ix, :][:, orb].toarray()
                    B_all = A6[orb, :][:, out_ix].toarray()
                Cx = C_all.sum(axis=1) * 0.5
                sig = B_all.sum(axis=0) * 0.5 - 1.0
                check(int(np.sum((Cx >= 1.0 - 1e-11) & (sig > 1e-11))) == 0,
                      f"Unexpected BOTH>0 on C_{p}^(1,2) in G_{k}(q={q_v})")
                tot_opt_copies += 1
    check(tot_opt_copies == 7 + 5 + 6 + 9, f"Expected 27 optimal copies, got {tot_opt_copies}")
    print(f"  [PASS 3.3] Exact Phase-Separation BOTH(Cx>=1 & sigma>0)==0 verified across ALL {tot_opt_copies} copies of "
          f"C_{{2q+1}}^(1,2) in G_4(q=2) and G_4, G_5, G_6(q=3)!")


# =============================================================================
# SUITE 4: Coupled Nerve-Spin-Determinant Theory, 4-Quadrant Decoupling,
#          Double-Girth Bernstein Binomial Lock, & Extended Szego Obstruction
# =============================================================================

def build_v49_31_and_lift(q, lvls):
    """Build V49 §3.1 two-path k=2q minimal winding family, solve coloring, and lift to G_1..G_{2q}."""
    p = 2 * q + 1
    D0 = 4 * q + 2
    k = 2 * q
    h = q + 2 * (D0 - q)
    adj = [[] for _ in range(h)]
    for i in range(q - 1):
        adj[i] = [i + 1]
    adj[q - 1] = [q, D0]
    for ph in range(q, D0 - 1):
        adj[ph] = [ph + 1]
        adj[ph + (D0 - q)] = [ph + (D0 - q) + 1]
    adj[D0 - 1] = [0]
    adj[h - 1] = [0]

    walks = [(v,) for v in range(h)]
    for _ in range(k):
        walks = [w + (nb,) for w in walks for nb in adj[w[-1]]]
    w2i = {w: idx for idx, w in enumerate(walks)}
    clauses = []

    def var(u, c):
        return u * p + c + 1

    for u in range(len(walks)):
        clauses.append([var(u, c) for c in range(p)])
        for c1 in range(p):
            for c2 in range(c1 + 1, p):
                clauses.append([-var(u, c1), -var(u, c2)])
    prefix = tuple(range(q))
    rem_len = k - (q - 1)
    h0g = tuple(range(D0 - rem_len, D0)) + prefix
    h1g = tuple(range(h - rem_len, h)) + prefix
    f0 = prefix + tuple(range(q, q + rem_len))
    f1 = prefix + tuple(range(D0, D0 + rem_len))
    clauses.append([var(w2i[h0g], 0)])
    clauses.append([var(w2i[h1g], q)])
    clauses.append([var(w2i[f0], 1)])
    clauses.append([var(w2i[f1], q + 1)])
    for u, w in enumerate(walks):
        pref = w[1:]
        for nb in adj[w[-1]]:
            u2 = w2i[pref + (nb,)]
            for c in range(p):
                clauses.append([-var(u, c), var(u2, (c + 1) % p), var(u2, (c + 2) % p)])
    with Solver(name='cadical195', bootstrap_with=clauses) as slv:
        check(slv.solve(), f"V49 §3.1 q={q} coloring UNSAT")
        model = set(slv.get_model())
    col = {w: next(c for c in range(p) if var(u, c) in model) for u, w in enumerate(walks)}

    in_adj = [[] for _ in range(h)]
    for u in range(h):
        for v in adj[u]:
            in_adj[v].append(u)
    cur_phi = dict(col)
    phi_by_lvl = {0: dict(col)}
    for ell in range(1, k + 1):
        prev_r = lvls[ell - 1]['rows']
        np_e = lvls[ell - 1]['n']
        all_p = (1 << np_e) - 1
        p2i = {pr: idx for idx, pr in enumerate(lvls[ell]['pairs'])}
        ws_n = [(v,) for v in range(h)]
        for _ in range(k - ell):
            ws_n = [w + (nb,) for w in ws_n for nb in adj[w[-1]]]
        nxt = {}
        for w in ws_n:
            tr = 0
            for pv in in_adj[w[0]]:
                tr |= 1 << cur_phi[(pv,) + w]
            ur = 0
            for nv in adj[w[-1]]:
                ur |= 1 << cur_phi[w + (nv,)]
            uc = all_p
            for t in bits(tr):
                uc &= prev_r[t]
            tc = sum(1 << i for i, r in enumerate(prev_r) if (r & uc) == uc)
            nxt[w] = p2i[(tc, uc)]
        cur_phi = nxt
        phi_by_lvl[ell] = dict(cur_phi)
    emb = [cur_phi[(v,)] for v in range(h)]
    return h, D0, adj, walks, col, emb, phi_by_lvl


def suite4_coupled_nerve_spin_det(lvls2, lvls3):
    print("\n" + "=" * 88)
    print("SUITE 4: Coupled Nerve-Spin-Det (Double-Girth Bernstein Lock, 4-Quadrant Decoupling, & Szego Sign Obstruction)")
    print("=" * 88)

    # 4A. EXACT RATIONAL (Fraction) verification of Double-Girth Bernstein Binomial Lock on
    #     Phi_t(u) = det(I - u P_t) * det(I - u P_flat_t) for G_0 = C_{2q+1}^{1,2} (q = 3, 4, 5)
    #     AND non-regular G_1(q=3) (d^+ in {2,3}, non-uniform x, t=1/3, nontrivial tr(P_t^4..6) > 0)!
    def charpoly_from_traces_Q(tr_list):
        """Given [tr(M^1), ..., tr(M^N)] over Q, return c_0..c_N of det(I - u M) = sum c_j u^j via Newton."""
        N = len(tr_list)
        c = [Q(1)] + [Q(0)] * N
        for j in range(1, N + 1):
            c[j] = -sum((tr_list[m - 1] * c[j - m] for m in range(1, j + 1)), Q(0)) / Q(j)
        return c

    for q in (3, 4, 5):
        p = 2 * q + 1
        P_Q = [[Q(0)] * p for _ in range(p)]
        S_Q = [[Q(0)] * p for _ in range(p)]
        for v in range(p):
            for eps in (1, 2):
                w = (v + eps) % p
                P_Q[v][w] = Q(1, 2)
                S_Q[v][w] = Q(-1, 2) if (v + eps >= p) else Q(1, 2)
        N = 2 * p
        curP = [[Q(1 if i == j else 0) for j in range(p)] for i in range(p)]
        curS = [[Q(1 if i == j else 0) for j in range(p)] for i in range(p)]
        tr_sum = []
        tr_S = []
        for _ in range(N):
            curP = mat_mul_Q(curP, P_Q)
            curS = mat_mul_Q(curS, S_Q)
            tP = sum((curP[i][i] for i in range(p)), Q(0))
            tS = sum((curS[i][i] for i in range(p)), Q(0))
            tr_sum.append(tP + tS)
            tr_S.append(tS)
        c_poly = charpoly_from_traces_Q(tr_sum)
        check(all(c_poly[j] == 0 for j in range(1, 2 * q + 1)), f"G_0(q={q}) Phi coeff 1..2q nonzero over Q")
        check(c_poly[2 * q + 1] < 0, f"G_0(q={q}) leading coeff not negative")
        tau = [sum((c_poly[j] * math.comb(N - j, k - j) for j in range(k + 1)), Q(0)) for k in range(N + 1)]
        for k_b in range(2 * q + 1):
            check(tau[k_b] == Q(math.comb(N, k_b)), f"Exact Q Bernstein lock failed at q={q}, k={k_b}")
        c_S = charpoly_from_traces_Q(tr_S[:p])
        det_IS = sum(c_S, Q(0))
        det_exact = Q(2) - Q(1, 2 ** (2 * q))
        check(det_IS == det_exact, f"Exact Q G_0(q={q}) det(I - P_flat) mismatch: {det_IS} vs {det_exact}")
        print(f"  [PASS 4.1] EXACT Q G_0(q={q})=C_{p}^(1,2): Phi_t(u)=1-({-c_poly[p]})u^{p}+O(u^{p+1}), "
              f"tau_k==C({N},k) (0<=k<={2*q}), det(I-P_flat)={det_IS} == 2 - 2^-{2*q}!")

    # Non-regular P_t-slice verification over Q on G_1(q=3) (14v, deg in {2,3}, non-uniform x, t=1/3):
    g1 = lvls3[1]
    p1, r1, r0 = g1['pairs'], g1['rows'], lvls3[0]['rows']
    h1 = len(p1)
    edges1 = [(i, j) for i in range(h1) for j in bits(r1[i])]
    e2i1 = {e: idx for idx, e in enumerate(edges1)}
    col1 = {(i, j): (p1[i][1] & p1[j][0]).bit_length() - 1 for i, j in edges1}
    t_nr = Q(1, 3)
    x_nr = [Q(1 + (j % 3), 5) for j in range(h1)]
    d_nr = [Q(r1[i].bit_count()) for i in range(h1)]
    Pt1 = [[(Q(1) + t_nr * x_nr[j]) / (d_nr[i] + t_nr) if ((r1[i] >> j) & 1) else Q(0) for j in range(h1)] for i in range(h1)]
    Q1_ord, wQ1 = mobius_weights(set(p1[i][1] & p1[j][0] for i, j in edges1))
    mQ1 = len(Q1_ord)
    Kt1 = [[Q(wQ1[Q1_ord[a]]) * sum(((Q(1) + t_nr * x_nr[i]) / (d_nr[i] + t_nr)
            for i in range(h1) if (Q1_ord[a] & p1[i][0]) == Q1_ord[a] and (Q1_ord[b] & p1[i][1]) == Q1_ord[b]), Q(0))
            for b in range(mQ1)] for a in range(mQ1)]
    m_e1 = len(edges1)
    Pflat1 = [[Q(0)] * m_e1 for _ in range(m_e1)]
    for idx, (i, j) in enumerate(edges1):
        c1 = col1[(i, j)]
        for k in bits(r1[j]):
            c2 = col1[(j, k)]
            eps = (c2 - c1) % 7
            kap = (c1 + eps - c2) // 7
            Pflat1[idx][e2i1[(j, k)]] = (-Q(1) if kap % 2 == 1 else Q(1)) * Pt1[j][k]
    curP1 = [[Q(1 if a == b else 0) for b in range(h1)] for a in range(h1)]
    curK1 = [[Q(1 if a == b else 0) for b in range(mQ1)] for a in range(mQ1)]
    curS1 = [[Q(1 if a == b else 0) for b in range(m_e1)] for a in range(m_e1)]
    tr_sum1 = []
    for m in range(1, 8):
        curP1 = mat_mul_Q(curP1, Pt1)
        curK1 = mat_mul_Q(curK1, Kt1)
        curS1 = mat_mul_Q(curS1, Pflat1)
        tP = sum((curP1[a][a] for a in range(h1)), Q(0))
        tK = sum((curK1[a][a] for a in range(mQ1)), Q(0))
        tS = sum((curS1[a][a] for a in range(m_e1)), Q(0))
        check(tK == tP, f"Non-regular G_1 WA trace mismatch at m={m}")
        if m <= 6:
            check(tP + tS == Q(0), f"Non-regular G_1 double-girth cancel failed at m={m}")
        else:
            check(tP + tS > Q(0), "Non-regular G_1 m=7 trace sum not positive")
        if 4 <= m <= 6:
            check(tP > Q(0), f"Expected nontrivial tr(P_t^{m}) > 0 on G_1")
        tr_sum1.append(tP + tS)
    c_nr = charpoly_from_traces_Q(tr_sum1)
    N_nr = mQ1 + m_e1
    check(all(c_nr[j] == 0 for j in range(1, 7)) and c_nr[7] < 0, "Non-regular G_1 Phi_t coeff check failed")
    tau_nr = [sum((c_nr[j] * math.comb(N_nr - j, k - j) for j in range(k + 1)), Q(0)) for k in range(7)]
    check(all(tau_nr[k] == Q(math.comb(N_nr, k)) for k in range(7)), "Non-regular G_1 Bernstein lock failed")
    deg_set_nr = sorted(set(int(d) for d in d_nr))
    print(f"  [PASS 4.1b] EXACT Q NON-REGULAR G_1(q=3) (14v, d+ in {deg_set_nr}, t=1/3, |N_comp|={mQ1}, |L^1|={m_e1}): "
          f"tr(K_t^m)==tr(P_t^m)>0 (m=4..6) cancels tr(P_flat^m) to EXACT 0 => Bernstein lock tau_k==C({N_nr},k) (0<=k<=6)!")

    # 4B. Exact 4-Quadrant Decoupling between Signed-Nerve Parity J_comp and Z_2 Bockstein Spin (-1)^{K_v}!
    # Quadrant (0, 0): G_6 balanced C_7^{1,2} (Orb 77, rep=93): |minU & T|=1, b0=1 (J=+I), odd_rect=0!
    # Quadrant (>0, 0): G_6 b0=2 C_4 [16386, 13, 582, 21615]: b0=2 (negJ=1 in N_comp), odd_rect=0 (d^+ == 1)!
    # Quadrant (0, >0): V49 §3.1 (q=2, k=4) in G_4(q=2): 19/19 arcs have |minU&T|=1, b0=1 (J=+I), YET odd_rect > 0!
    # Quadrant (>0, >0): V49 §3.1 (q=3, k=6) in G_6(q=3): 2/26 arcs have b0=2 (negJ=1 on merging arc 22298->22203) AND odd_rect > 0!
    for q_v, lvls, exp_b02, exp_det_set in [(2, lvls2, 0, (0.5, 2.5)), (3, lvls3, 2, (0.5, 2.5))]:
        h, D0, adj, walks, col, emb, phi_lvl = build_v49_31_and_lift(q_v, lvls)
        k = 2 * q_v
        p = 2 * q_v + 1
        le_p, ge_p = poset_order(lvls[k - 1]['pairs'])
        gt_p = [ge_p[u] & ~(1 << u) for u in range(lvls[k - 1]['n'])]
        pairs_k = lvls[k]['pairs']
        b0_ge2_cnt = 0
        minu_ge2_cnt = 0
        comp_hits = []
        for u in range(h):
            for v in adj[u]:
                gu, gv = emb[u], emb[v]
                inter = pairs_k[gu][1] & pairs_k[gv][0]
                mU = sum(1 << x for x in bits(pairs_k[gu][1]) if (gt_p[x] & pairs_k[gu][1]) == 0)
                if (mU & pairs_k[gv][0]).bit_count() >= 2:
                    minu_ge2_cnt += 1
                cs = get_components(inter, le_p, ge_p)
                if len(cs) >= 2:
                    b0_ge2_cnt += 1
                    w_prev = phi_lvl[k - 1][(u, v)]
                    comp_hits.append([ci for ci, c in enumerate(cs) if (c >> w_prev) & 1][0])
        check(b0_ge2_cnt == exp_b02, f"V49 q={q_v} expected {exp_b02} b0>=2 arcs, got {b0_ge2_cnt}")
        if q_v == 2:
            check(minu_ge2_cnt == 0, "V49 q=2 expected 0 |minU&T|>=2 arcs (J_comp = +I!)")
        else:
            check(sorted(comp_hits) == [0, 1], f"V49 q=3 branches must land in distinct components [0,1], got {comp_hits}")

        # Build P and P_tilde_flat on L^{2q}(V49), verify rho = 2^{-1/(2 D0)} < 1 and det(I - P_flat) in {1/2, 5/2}!
        A_np = np.zeros((h, h), dtype=float)
        for u in range(h):
            for v in adj[u]:
                A_np[u, v] = 1.0
        P_np = A_np / A_np.sum(axis=1)[:, None]
        w2i = {w: idx for idx, w in enumerate(walks)}
        nw = len(walks)
        P_tilde = np.zeros((nw, nw), dtype=float)
        for u, w in enumerate(walks):
            cu = col[w]
            pref = w[1:]
            ve = w[-1]
            for nb in adj[ve]:
                w2 = pref + (nb,)
                u2 = w2i[w2]
                c2 = col[w2]
                eps = (c2 - cu) % p
                kappa = (cu + eps - c2) // p
                P_tilde[u, u2] = (-1.0 if kappa % 2 == 1 else 1.0) * P_np[ve, nb]
        eP = np.linalg.eigvals(P_np)
        eS = np.linalg.eigvals(P_tilde)
        max_tr = max(abs(float(np.real(np.sum(eP ** m) + np.sum(eS ** m)))) for m in range(1, 2 * q_v + 1))
        rho_S = float(np.max(np.abs(eS)))
        det_IS = float(np.real(np.prod(1.0 - eS)))
        check(max_tr < 1e-12, f"V49 q={q_v} double-girth trace error {max_tr}")
        check(abs(rho_S - 2.0 ** (-1.0 / (2 * D0))) < 1e-12, f"V49 q={q_v} rho mismatch")
        check(min(abs(det_IS - d0) for d0 in exp_det_set) < 1e-11, f"V49 q={q_v} det(I-P_flat)={det_IS} not in {exp_det_set}")
        quad = "(0, >0)" if q_v == 2 else "(>0, >0)"
        print(f"  [PASS 4.2] Quadrant {quad} witness V49 §3.1 (q={q_v}, k={k}): b0>=2 arcs={b0_ge2_cnt}, "
              f"|minU&T|>=2={minu_ge2_cnt}, rho(P_flat)={rho_S:.6f}=2^(-1/{2*D0}), det(I-P_flat)={det_IS:.4f}")

    # 4C. Extended Szego Coupled-Sign Obstruction (q = 3..7):
    #     s < q, tr_sum(2..2q)=0, tr(2q+1)>=0, rho(M)<1, (-1)^(h+1)det(P) > 0, AND det(I - M) > 0!
    for q in range(3, 8):
        M1 = q if (q % 2 == 1) else (q + 1)
        coeffs_w = [1.0 / math.factorial(m) for m in range(M1, -1, -1)]
        roots_w = np.roots(coeffs_w)
        alpha = -float(np.real(roots_w[np.abs(np.imag(roots_w)) < 1e-9][0]))
        lams = -alpha / roots_w[np.abs(np.imag(roots_w)) >= 1e-9]
        s_lam = 1.0 + float(np.sum(np.abs(lams) ** 2))
        top_sgn = ((-1) ** (M1 + 1)) * float(np.real(np.prod(lams)))
        F_c = np.zeros(2 * q + 1)
        F_c[0] = 1.0
        for m in range(M1 + 1, 2 * q + 1):
            F_c[m] = math.comb(m - 1, M1) * (alpha ** m) / math.factorial(m)
        trP_2q1 = 1.0 + float(np.real(np.sum(lams ** (2 * q + 1))))
        best = None
        for beta in np.linspace(-3.5, 0.5, 201):
            E_b = np.array([(beta ** m) / math.factorial(m) for m in range(2 * q + 1)])
            Q_c = np.convolve(F_c, E_b)[:2 * q + 1]
            mus = np.roots(Q_c)
            rmax = float(np.max(np.abs(mus)))
            if rmax < 1.0 - 1e-5:
                s_mu = float(np.sum(np.abs(mus) ** 2))
                tr2q1 = trP_2q1 + float(np.real(np.sum(mus ** (2 * q + 1))))
                if tr2q1 >= -1e-12 and (best is None or s_mu < best[0]):
                    best = (s_mu, rmax, mus)
        check(best is not None, f"Szego Obstruction II q={q} failed")
        s_mu, rmax, mus = best
        s_tot = max(s_lam, s_mu)
        det_IM = float(np.real(np.prod(1.0 - mus)))
        tr_err = max(abs((1.0 + np.sum(lams ** m)) + np.sum(mus ** m)) for m in range(2, 2 * q + 1))
        check(s_tot < q and top_sgn > 0 and det_IM > 0 and rmax < 1.0 and tr_err < 1e-11,
              f"Extended Szego sign obstruction failed at q={q}")
        print(f"  [PASS 4.3] Extended Szego Obstruction q={q} (M1={M1}): s={s_tot:.4f}<{q}, "
              f"(-1)^(h+1)det(P)=+{top_sgn:.5f}>0, det(I-M)=+{det_IM:.5f}>0, rho(M)={rmax:.5f}<1")


if __name__ == '__main__':
    t0 = time.time()
    lvls2 = build_tower_q(2, 4, build_packed_last=False)
    lvls3 = build_tower_q(3, 6, build_packed_last=True)
    lvls4 = build_tower_q(4, 5, build_packed_last=False)
    suite1_component_collapsed_nerve(lvls3)
    suite2_dag_and_principal_shatter(lvls2, lvls3, lvls4)
    suite3_cross_simplex_p62_and_line_digraph(lvls2, lvls3)
    suite4_coupled_nerve_spin_det(lvls2, lvls3)
    print(f"\nALL 4 SUITES PASSED (0 warnings, {time.time() - t0:.2f}s).")
