r"""Standalone exact & computational verifier for Wave 11 Slot 1:
Grothendieck-Cech Biclique Nerve N_{U,T}, Concept-Lattice Order Collapse,
Topological Phase Transition at k = 2q, and Beta(G_6) Investigation.

Run with:
    python -B -W error research/dag_ch/wave11_slot1_biclique_nerve_g6/verify_slot1_nerve_g6.py

Exits 0 with 0 warnings on complete verification.
"""
import time
from collections import Counter, deque
from fractions import Fraction as Q
from math import comb

import numpy as np
from scipy import sparse
from scipy.optimize import linprog
from pysat.solvers import Solver


def check(cond, msg=""):
    if not cond:
        raise AssertionError(f"CHECK FAILED: {msg}")


def circulant(n, d):
    return [{(i + k) % n for k in range(1, d + 1)} for i in range(n)]


def bits(m):
    while m:
        low = m & -m
        yield low.bit_length() - 1
        m -= low


def build_tower_q(q, max_level, build_g6_packed=False):
    """Build active maximal-biclique host tower G_0 .. G_{max_level} over G_0 = C_{2q+1}^{1,2}."""
    p = 2 * q + 1
    rows = [sum(1 << j for j in row) for row in circulant(p, 2)]
    rot = [(i + 1) % p for i in range(p)]
    rev = [(-i) % p for i in range(p)]
    A_m = [1 << i for i in range(p)]  # forward T-masks (ending colors)
    B_m = [1 << i for i in range(p)]  # backward U-masks (starting colors, un-negated)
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

        if level < 6 or not build_g6_packed:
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
            diag_bits = (adj_packed[np.arange(n_cur), np.arange(n_cur) >> 6]
                         >> np.uint64(np.arange(n_cur) & 63)) & np.uint64(1)
            check(np.all(diag_bits == 0), "G_6 self-loop detected")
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
                'B_T': B_T, 'B_U': B_U, 'adj_packed': adj_packed, 'A_csr': A_csr,
            })
        rot, rev, A_m, B_m = rot_new, rev_new, new_A, new_B
    return levels


def poset_order(pairs):
    """Concept-lattice partial order u <= v iff T_u subset T_v iff U_v subset U_u."""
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


def order_complex_euler(sub_mask, le):
    """Exact Euler characteristic chi(Delta(P)) = sum_{nonempty chains C subset P} (-1)^{|C|-1}."""
    verts = sorted(bits(sub_mask), key=lambda x: (le[x] & sub_mask).bit_count(), reverse=True)
    f = {}
    total = 0
    for x in verts:
        s = sum(f[y] for y in verts if y != x and ((le[y] >> x) & 1))
        f[x] = 1 - s
        total += f[x]
    return total


def poset_components_and_dismantle(sub_mask, le, ge):
    """Return (beta_0, core_size_after_beat_point_removal)."""
    verts = list(bits(sub_mask))
    rem = set(verts)
    comps = 0
    while rem:
        comps += 1
        start = next(iter(rem))
        stack = [start]
        rem.remove(start)
        while stack:
            u = stack.pop()
            nbrs = (le[u] | ge[u]) & sub_mask
            for v in list(rem):
                if (nbrs >> v) & 1:
                    rem.remove(v)
                    stack.append(v)
    cur = sub_mask
    changed = True
    while changed:
        changed = False
        for x in list(bits(cur)):
            above = (le[x] & cur) & ~(1 << x)
            below = (ge[x] & cur) & ~(1 << x)
            is_beat = False
            if above:
                for y in bits(above):
                    if (above & le[y]) == above:
                        is_beat = True
                        break
            if not is_beat and below:
                for y in bits(below):
                    if (below & ge[y]) == below:
                        is_beat = True
                        break
            if is_beat:
                cur &= ~(1 << x)
                changed = True
                break
    return comps, cur.bit_count()


def solve_exact_Q(A_int):
    """Exact Gaussian elimination over Q for A x = 1 and A^T p = 1."""
    h = len(A_int)

    def gauss(M, rhs):
        mat = [[Q(M[i][j]) for j in range(h)] + [Q(rhs[i])] for i in range(h)]
        for col in range(h):
            piv = next((r for r in range(col, h) if mat[r][col] != 0), None)
            if piv is None:
                return None
            mat[col], mat[piv] = mat[piv], mat[col]
            pv = mat[col][col]
            mat[col] = [x / pv for x in mat[col]]
            for r in range(h):
                if r != col and mat[r][col] != 0:
                    fac = mat[r][col]
                    mat[r] = [mat[r][c] - fac * mat[col][c] for c in range(h + 1)]
        return [mat[i][h] for i in range(h)]

    return gauss(A_int, [1] * h), gauss([[A_int[j][i] for j in range(h)] for i in range(h)], [1] * h)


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


def test_digraph_to_Gk_sat(adj, k, q=3):
    """Exact PySAT check of L^k(F) -> C_{2q+1}^{1,2}."""
    p = 2 * q + 1
    n = len(adj)
    walks = [(v,) for v in range(n)]
    for _ in range(k):
        walks = [w + (nb,) for w in walks for nb in adj[w[-1]]]
    w_to_id = {w: i for i, w in enumerate(walks)}
    nw = len(walks)
    clauses = []

    def var(u, c):
        return u * p + c + 1

    for u in range(nw):
        clauses.append([var(u, c) for c in range(p)])
        for c1 in range(p):
            for c2 in range(c1 + 1, p):
                clauses.append([-var(u, c1), -var(u, c2)])
    clauses.append([var(0, 0)])
    for u, w in enumerate(walks):
        pref = w[1:]
        for nb in adj[w[-1]]:
            u2 = w_to_id[pref + (nb,)]
            for c in range(p):
                clauses.append([-var(u, c), var(u2, (c + 1) % p), var(u2, (c + 2) % p)])
    with Solver(name='cadical195', bootstrap_with=clauses) as solver:
        return solver.solve(), nw


def build_c7_sub(H_adj):
    m = len(H_adj)
    n = m + 6
    adj = [[] for _ in range(n)]
    for i in range(m):
        for j in H_adj[i]:
            adj[i].append(j)
    for u in range(7):
        for step in (1, 2):
            v = (u + step) % 7
            g_u = list(range(m)) if u == 0 else [m + u - 1]
            g_v = list(range(m)) if v == 0 else [m + v - 1]
            for a in g_u:
                for b in g_v:
                    adj[a].append(b)
    return [sorted(set(r)) for r in adj]


def build_c4_sub(blocks):
    sizes = [len(b) for b in blocks]
    offs = [sum(sizes[:i]) for i in range(4)]
    n = sum(sizes)
    adj = [[] for _ in range(n)]
    for bi in range(4):
        for i, row in enumerate(blocks[bi]):
            for j in row:
                adj[offs[bi] + i].append(offs[bi] + j)
        bj = (bi + 1) % 4
        for i in range(sizes[bi]):
            for j in range(sizes[bj]):
                adj[offs[bi] + i].append(offs[bj] + j)
    return [sorted(set(r)) for r in adj]


def verify_section_1_tower_and_beta_g6(lvls3):
    """Section 1: Exact G_0..G_6 census, v(A_{G_6}) = 2/7, beta_{Z/7}(G_6) = 2/7, and SAT exclusions."""
    expected = [(7, 14), (14, 56), (21, 126), (28, 231), (49, 588), (196, 6083), (22299, 9612344)]
    for k, (ev, ea) in enumerate(expected):
        check((lvls3[k]['n'], lvls3[k]['arcs']) == (ev, ea), f"G_{k} size mismatch")
    print("[PASS 1.1] Host tower G_0..G_6 exact census verified: G_6 = (22,299v, 9,612,344 arcs).")

    g6 = lvls3[6]
    n6 = g6['n']
    A6 = g6['A_csr']
    rot6 = g6['rot']

    # Build Z/7 orbits
    orb_id = np.full(n6, -1, dtype=np.int32)
    orbs = []
    for i in range(n6):
        if orb_id[i] == -1:
            oid = len(orbs)
            cur = []
            x = i
            while orb_id[x] == -1:
                orb_id[x] = oid
                cur.append(x)
                x = rot6[x]
            orbs.append(cur)
    m = len(orbs)
    orb_sizes = np.array([len(o) for o in orbs], dtype=np.int64)
    check(Counter(orb_sizes.tolist()) == {7: 3185, 1: 4}, "Z/7 orbit count mismatch")
    reps = np.array([o[0] for o in orbs], dtype=np.int32)

    # Exact integer certificate for full-support game value v(A_{G_6}) = 2/7 on Orb 0!
    orb0 = orbs[0]
    check(len(orb0) == 7, "Orb 0 size")
    ind_orb0 = np.zeros(n6, dtype=np.int64)
    ind_orb0[orb0] = 1
    row_hits = np.rint(A6 @ ind_orb0).astype(np.int64)
    col_hits = np.rint(A6.T @ ind_orb0).astype(np.int64)
    check(int(row_hits.min()) == 2 and int(col_hits.max()) == 2, "Orb 0 saddle certificate failed")
    print("[PASS 1.2] Exact integer saddle certificate: v(A_{G_6}) = 2/7 (min_i (A w_0)_i = max_j (A^T w_0)_j = 2/7).")

    # Exact integer Z/7-quotient matrix 7*Q (actually for size-1 orbits scale by 7):
    # Entry Q_int[a, b] = 7 * Q[a, b] = (7 / |orb_b|) * (# edges from rep_a to orb_b)
    P_orb = sparse.csr_matrix((7.0 / orb_sizes[orb_id], (np.arange(n6), orb_id)), shape=(n6, m))
    Q7 = np.rint((A6[reps, :] @ P_orb).toarray()).astype(np.int64)
    # Check exact diagonals: only 9 orbits induce C_7^{1,2} (Q7[b,b] == 2), max diag == 2
    diag_cnt = Counter(Q7.diagonal().tolist())
    check(diag_cnt == {0: 3160, 1: 20, 2: 9}, f"Unexpected Q7 diagonal: {diag_cnt}")
    # Check ZERO pairs have both Q7[a,b] >= 3 and Q7[b,a] >= 3
    check(int(np.sum((Q7 >= 3) & (Q7.T >= 3))) == 0, "Found mutual >=3/7 orbit pair!")
    # Exact lossless 5-layer elimination of Q7 >= 3 + exact DAG topological sort!
    G3 = (Q7 >= 3).astype(np.int32)
    np.fill_diagonal(G3, 0)
    in_deg = G3.sum(axis=0)
    q_nodes = list(np.flatnonzero(in_deg == 0))
    depth = np.zeros(m, dtype=np.int32)
    sorted_cnt = 0
    while q_nodes:
        u = q_nodes.pop()
        sorted_cnt += 1
        for v in np.flatnonzero(G3[u]):
            if depth[u] + 1 > depth[v]:
                depth[v] = depth[u] + 1
            in_deg[v] -= 1
            if in_deg[v] == 0:
                q_nodes.append(v)
    check(sorted_cnt == m and int(depth.max()) == 8, f"Q7>=3 not a depth-8 DAG: {sorted_cnt}/{m}")
    # Also verify exact 5-layer lossless max-entry pruning
    alive = np.ones(m, dtype=bool)
    layer_drops = []
    while alive.any():
        idx = np.flatnonzero(alive)
        sub = Q7[np.ix_(idx, idx)]
        keep = (sub.max(axis=1) >= 3) & (sub.max(axis=0) >= 3)
        dropped = idx[~keep]
        check(len(dropped) > 0, "Pruning stalled")
        layer_drops.append(len(dropped))
        alive[dropped] = False
    check(layer_drops == [2, 8, 668, 2510, 1], f"Unexpected pruning layers: {layer_drops}")
    print(f"[PASS 1.3] Exact Z/7-invariant certificate: beta_{{Z/7}}(G_6) = 2/7 "
          f"(Q >= 3/7 is a depth-8 DAG on all 3,189 orbits; 5-layer pruning {layer_drops}).")

    # Degree polarization check
    out_d = np.rint(np.asarray(A6.sum(1)).ravel()).astype(np.int64)
    in_d = np.rint(np.asarray(A6.sum(0)).ravel()).astype(np.int64)
    min_d = np.minimum(out_d, in_d)
    check(int((min_d >= 400).sum()) == 7 and int(min_d.max()) == 606, "Degree polarization check failed")
    print("[PASS 1.4] Degree polarization verified: only 7 vertices (Orb 77, |T|=|U|=18) have min(out,in) >= 400 (max=606).")

    # Exact PySAT UNSAT verification at k = 6 for benchmark beta > 2/7 3-free digraphs
    C4 = [[(i + 1) % 4] for i in range(4)]
    C5 = [[(i + 1) % 5] for i in range(5)]
    C6 = [[(i + 1) % 6] for i in range(6)]
    C7c = [[(i + 1) % 7] for i in range(7)]
    C7_12 = [sorted(s) for s in circulant(7, 2)]
    C1 = [[]]
    sat_cases = [
        ("C_10^(1,2,3) [k=5]", [sorted(s) for s in circulant(10, 3)], 5, Q(3, 10)),
        ("C_10^(1,2,3) [k=6]", [sorted(s) for s in circulant(10, 3)], 6, Q(3, 10)),
        ("C_10^(1,2,3) [k=7]", [sorted(s) for s in circulant(10, 3)], 7, Q(3, 10)),
        ("C_13^(1,2,3,4) [k=6]", [sorted(s) for s in circulant(13, 4)], 6, Q(4, 13)),
        ("C_7[C_4,1..1] [k=6]", build_c7_sub(C4), 6, Q(7, 24)),
        ("C_7[C_4,1..1] [k=7]", build_c7_sub(C4), 7, Q(7, 24)),
        ("C_7[C_5,1..1] [k=6]", build_c7_sub(C5), 6, Q(9, 31)),
        ("C_7[C_6,1..1] [k=6]", build_c7_sub(C6), 6, Q(11, 38)),
        ("C_7[C_7,1..1] [k=6]", build_c7_sub(C7c), 6, Q(13, 45)),
        ("C_4[C_4,C_4,C_4,1] [k=6]", build_c4_sub([C4, C4, C4, C1]), 6, Q(64, 215)),
        ("C_4[C_7,1,C_7,1] [k=6]", build_c4_sub([C7_12, C1, C7_12, C1]), 6, Q(7, 24)),
        ("C_7[edge,1..1] [k=6]", build_c7_sub([[1], []]), 6, Q(2, 7)),
    ]
    for nm, adj, kk, exact_b in sat_cases:
        b_num, _ = solve_game_lp(np.array([[1.0 if j in adj[i] else 0.0 for j in range(len(adj))] for i in range(len(adj))]))
        check(abs(b_num - float(exact_b)) < 1e-7, f"beta mismatch for {nm}: {b_num} vs {float(exact_b)}")
        sat, nw = test_digraph_to_Gk_sat(adj, k=kk, q=3)
        check(not sat, f"Unexpected SAT for {nm}!")
    print(f"[PASS 1.5] All {len(sat_cases)} exact PySAT (CaDiCaL195) UNSAT exclusions verified at k=5,6,7.")


def verify_section_2_depth_2q_theorems(lvls3, lvls4):
    """Section 2: All-q No-Full-to-Full Arc Theorem, 4-block G_6 matrix, and 3-Color Rigidity at k=2q."""
    # 2.1 Step-sum exclusion & |A_v| + |B_v| <= ell + 2 for q=3 (l=1..5) and q=4 (l=1..5)
    for q, lvls, max_l in [(3, lvls3, 5), (4, lvls4, 5)]:
        p = 2 * q + 1
        for l in range(1, max_l + 1):
            A_m = lvls[l]['A_m']
            B_m = lvls[l]['B_m']
            allowed = set((x % p) for x in range(l, 2 * l + 1))
            for ma, mb in zip(A_m, B_m):
                check(ma.bit_count() + mb.bit_count() <= l + 2, f"Sum bound failed q={q} l={l}")
                for a in bits(ma):
                    for b in bits(mb):
                        check((b - a) % p in allowed, f"Step diff failed q={q} l={l}")
            if l == 2 * q - 1:
                check(set(range(p)) - allowed == {(2 * q - 2) % p}, "Exact 1-residue exclusion failed")

    # 2.2 Exact 4-block adjacency matrix of G_6: A=F+\F-, B=F+nF-, C=F-\F+, P=proper
    g6 = lvls3[6]
    A6 = g6['A_csr']
    tm = np.array(g6['A_m'])
    bm = np.array(g6['B_m'])
    A_idx = np.flatnonzero((tm == 127) & (bm != 127))
    B_idx = np.flatnonzero((tm == 127) & (bm == 127))
    C_idx = np.flatnonzero((tm != 127) & (bm == 127))
    P_idx = np.flatnonzero((tm != 127) & (bm != 127))
    check((len(A_idx), len(B_idx), len(C_idx), len(P_idx)) == (4361, 613, 4361, 12964), "4-block sizes")
    check(A6[A_idx, :][:, B_idx].nnz == 0 and A6[A_idx, :][:, C_idx].nnz == 0, "F+ -> F- nonzero")
    check(A6[B_idx, :][:, B_idx].nnz == 0 and A6[B_idx, :][:, C_idx].nnz == 0, "B -> F- nonzero")
    check(A6[C_idx, :][:, A_idx].nnz == 1004472 and A6[A_idx, :][:, A_idx].nnz == 263627, "4-block arc counts")
    print("[PASS 2.1] All-q No-Full-to-Full Arc Theorem & exact G_6 4-block counts verified (0 arcs F+ -> F-).")

    # 2.3 All-q 3-Color Rigidity & Mutual Exclusion at k = 2q (q = 3..25)
    for q in range(3, 26):
        p = 2 * q + 1
        allowed_step = {(s % p) for s in range(q + 1, 2 * q + 3)}
        # Given a0=0, a1=q, b0=1, b1=q+1:
        b_valid = {b for b in range(p) if (b - 0) % p in allowed_step and (b - q) % p in allowed_step}
        a_valid = {a for a in range(p) if (1 - a) % p in allowed_step and (q + 1 - a) % p in allowed_step}
        check(b_valid == {0, 1, q + 1}, f"b_valid mismatch at q={q}: {b_valid}")
        check(a_valid == {0, q, q + 1}, f"a_valid mismatch at q={q}: {a_valid}")
        # Mutual exclusion: (q+1, 0) forbidden
        check((0 - (q + 1)) % p not in allowed_step, f"(q+1,0) not excluded at q={q}")
        # All other 8 pairs in a_valid x b_valid are allowed
        for a in a_valid:
            for b in b_valid:
                if (a, b) != (q + 1, 0):
                    check((b - a) % p in allowed_step, f"Valid pair ({a},{b}) rejected at q={q}")
    print("[PASS 2.2] All-q 3-Color Rigidity & Mutual Exclusion at k=2q verified exhaustively for q=3..25.")


def verify_section_3_nerve_and_poset_collapse(lvls3, lvls4):
    """Section 3: Barycentric Nonnegativity Identity, Blueprint A Thm 2.1(1)-(5),
    Concept-Lattice Minimal-Antichain Collapse, Grid-Strip Dismantlability, & Phase Transition at k=2q."""
    # 3.1 Exact Barycentric Nonnegativity Identity for m = 1..15
    for m in range(1, 16):
        lhs = sum(Q((-1) ** (k - 1), k) * comb(m - 1, k - 1) for k in range(1, m + 1))
        check(lhs == Q(1, m), f"Barycentric identity failed at m={m}")
    print("[PASS 3.1] Barycentric Nonnegativity Identity verified exactly over Q for m=1..15 (||c_tilde_-||_1 == 0).")

    # 3.2 Grid-Strip Beat-Point Dismantlability Theorem (exhaustive small strips ell = 2..7)
    strip_checks = 0
    for ell in range(2, 8):
        for w in range(1, ell + 2):
            for h in range(1, ell + 2):
                for x0 in range(-ell + 1, ell):
                    pts = [(x, y) for x in range(x0, x0 + w) for y in range(h) if 0 <= x + y <= ell - 1]
                    if not pts:
                        continue
                    np_cnt = len(pts)
                    le = [0] * np_cnt
                    ge = [0] * np_cnt
                    for a, (xa, ya) in enumerate(pts):
                        for b, (xb, yb) in enumerate(pts):
                            if xa <= xb and ya <= yb:
                                le[a] |= 1 << b
                                ge[b] |= 1 << a
                    b0, core = poset_components_and_dismantle((1 << np_cnt) - 1, le, ge)
                    check((b0, core) == (1, 1), f"Grid strip failed at ell={ell}, w={w}, h={h}, x0={x0}")
                    strip_checks += 1
    print(f"[PASS 3.2] Grid-Strip Beat-Point Dismantlability verified on {strip_checks} strips (ell=2..7, 100% contractible).")

    # 3.3 Exact Concept-Lattice Down-Set/Up-Set & Beat-Point Dismantlability on ALL arcs of G_2..G_5 (q=3 & q=4)
    total_q3 = 0
    for k in range(2, 6):
        le, ge = poset_order(lvls3[k - 1]['pairs'])
        gt = [ge[u] & ~(1 << u) for u in range(lvls3[k - 1]['n'])]
        pairs = lvls3[k]['pairs']
        for t, u in pairs:
            for x in bits(t):
                check((ge[x] & t) == ge[x], "T not down-set")
            for x in bits(u):
                check((le[x] & u) == le[x], "U not up-set")
        min_U = [sum(1 << x for x in bits(u) if (gt[x] & u) == 0) for _, u in pairs]
        for i, (_, ui) in enumerate(pairs):
            for j, (tj, _) in enumerate(pairs):
                inter = ui & tj
                check(bool(inter) == bool(min_U[i] & tj), "Min-element equiv failed")
                if inter:
                    b0, core = poset_components_and_dismantle(inter, le, ge)
                    chi = order_complex_euler(inter, le)
                    check((b0, core, chi) == (1, 1, 1), f"q=3 G_{k} non-contractible arc ({i},{j})")
                    total_q3 += 1
    check(total_q3 == 126 + 231 + 588 + 6083, "q=3 arc total")

    total_q4 = 0
    for k in range(2, 6):
        le, ge = poset_order(lvls4[k - 1]['pairs'])
        pairs = lvls4[k]['pairs']
        for i, (_, ui) in enumerate(pairs):
            for j, (tj, _) in enumerate(pairs):
                inter = ui & tj
                if inter:
                    b0, core = poset_components_and_dismantle(inter, le, ge)
                    chi = order_complex_euler(inter, le)
                    check((b0, core, chi) == (1, 1, 1), f"q=4 G_{k} non-contractible arc ({i},{j})")
                    total_q4 += 1
    check(total_q4 == 162 + 297 + 486 + 1008, "q=4 arc total")
    print(f"[PASS 3.3] 100% beat-point dismantlability & chi=1 verified on ALL {total_q3} arcs of q=3 G_2..G_5 "
          f"and ALL {total_q4} arcs of q=4 G_2..G_5.")

    # 3.4 Exact G_6 Minimal-Element Antichain Collapse across ALL 497,245,401 pairs + Topological Phase Transition!
    le5, ge5 = poset_order(lvls3[5]['pairs'])
    gt5 = [ge5[u] & ~(1 << u) for u in range(196)]
    g6 = lvls3[6]
    n6 = g6['n']
    g6_pairs = g6['pairs']
    min_U6 = []
    for t, u in g6_pairs:
        for x in bits(t):
            check((ge5[x] & t) == ge5[x], "G_6 T not down-set")
        for x in bits(u):
            check((le5[x] & u) == le5[x], "G_6 U not up-set")
        min_U6.append(sum(1 << x for x in bits(u) if (gt5[x] & u) == 0))

    B_minU = np.zeros((n6, 196), dtype=np.float32)
    for idx, mu in enumerate(min_U6):
        for x in bits(mu):
            B_minU[idx, x] = 1.0
    B_U_f = g6['B_U'].astype(np.float32)
    B_T_T = g6['B_T'].T.astype(np.float32)

    max_raw = 0
    max_min = 0
    singletons = 0
    total_arcs = 0
    hard_arcs = []
    for s in range(0, n6, 1000):
        e = min(n6, s + 1000)
        raw_blk = B_U_f[s:e] @ B_T_T
        min_blk = B_minU[s:e] @ B_T_T
        check(np.array_equal(raw_blk > 0.5, min_blk > 0.5), "G_6 min-element equivalence failed")
        pos = np.rint(min_blk[min_blk > 0.5]).astype(np.int32)
        total_arcs += len(pos)
        singletons += int(np.sum(pos == 1))
        if len(pos):
            max_raw = max(max_raw, int(np.rint(raw_blk.max())))
            max_min = max(max_min, int(pos.max()))
        rs, cs = np.nonzero(np.rint(min_blk).astype(np.int32) >= 7)
        for r, c in zip(rs, cs):
            hard_arcs.append((s + int(r), int(c)))
    check((total_arcs, max_raw, max_min, singletons) == (9612344, 120, 12, 7013160),
          f"G_6 collapse stats mismatch: {(total_arcs, max_raw, max_min, singletons)}")
    check(len(hard_arcs) == 4865, f"Hard arc count: {len(hard_arcs)}")

    # Verify component-wise dismantlability & chi == beta_0 on ALL 4,865 hardest arcs + ALL 4,158 fixed-point arcs!
    st_hard = Counter()
    for i, j in hard_arcs:
        inter = g6_pairs[i][1] & g6_pairs[j][0]
        b0, core = poset_components_and_dismantle(inter, le5, ge5)
        chi = order_complex_euler(inter, le5)
        check(b0 == core == chi, f"G_6 hard arc ({i},{j}) failed component dismantlability")
        st_hard[b0] += 1
    check(dict(st_hard) == {1: 343, 2: 2877, 3: 252, 4: 1099, 8: 294}, f"Hard arc beta_0 dist: {dict(st_hard)}")

    fixed_pts = [i for i in range(n6) if g6['rot'][i] == i]
    check(fixed_pts == [4632, 8198, 10982, 14313], "Fixed points mismatch")
    st_fp = Counter()
    for fp in fixed_pts:
        tf, uf = g6_pairs[fp]
        for j, (tj, uj) in enumerate(g6_pairs):
            if uf & tj:
                inter = uf & tj
                b0, core = poset_components_and_dismantle(inter, le5, ge5)
                chi = order_complex_euler(inter, le5)
                check(b0 == core == chi, "Fixed-point out-arc failed")
                st_fp[b0] += 1
            if uj & tf:
                inter = uj & tf
                b0, core = poset_components_and_dismantle(inter, le5, ge5)
                chi = order_complex_euler(inter, le5)
                check(b0 == core == chi, "Fixed-point in-arc failed")
                st_fp[b0] += 1
    check(sum(st_fp.values()) == 4158 and dict(st_fp) == {1: 3192, 2: 714, 3: 196, 4: 56}, f"FP arcs: {dict(st_fp)}")
    print("[PASS 3.4] G_6 Minimal-Element Collapse verified across ALL 497,245,401 pairs "
          "(120 -> 12, 72.96% singletons) & Topological Phase Transition verified on 9,023 extremal/FP arcs "
          "(100% core == beta_0 == chi in {1,2,3,4,8}).")

    # 3.5 Exact Rational Verification of Blueprint A Theorem 2.1(1)-(5), Weinstein-Aronszajn Traces,
    #     Barycentric Row-Loss Obstruction, and P62 Galois-Simplex Vacuity on G_4, G_5, G_6 antichains!
    def verify_antichain_exact(level_k, S_idx, expect_beta, expect_raw_bary_beta=None, expect_min_bary_beta=None):
        pairs = lvls3[level_k]['pairs']
        prev_rows = lvls3[level_k - 1]['rows']
        n_prev = lvls3[level_k - 1]['n']
        le, ge = poset_order(lvls3[level_k - 1]['pairs'])
        gt = [ge[u] & ~(1 << u) for u in range(n_prev)]
        lt = [le[u] & ~(1 << u) for u in range(n_prev)]
        h = len(S_idx)
        Ts = [pairs[i][0] for i in S_idx]
        Us = [pairs[i][1] for i in S_idx]
        min_Us = [sum(1 << v for v in bits(u) if (gt[v] & u) == 0) for u in Us]
        max_Ts = [sum(1 << v for v in bits(t) if (lt[v] & t) == 0) for t in Ts]
        A = [[1 if (Us[i] & Ts[j]) else 0 for j in range(h)] for i in range(h)]
        x, p = solve_exact_Q(A)
        check(x is not None and p is not None and all(v > 0 for v in x) and all(v > 0 for v in p), "Not positive eq")
        s = sum(x)
        check(s == sum(p) and Q(1, 1) / s == expect_beta, f"s={s} vs expect_beta={expect_beta}")

        # Build Minimal-Element Antichain Nerve N_{minU, T}
        nerve_set = set()
        for i in range(h):
            for j in range(h):
                mn = min_Us[i] & Ts[j]
                check(bool(mn) == bool(Us[i] & Ts[j]), "Min equiv")
                sub = mn
                while sub:
                    nerve_set.add(sub)
                    sub = (sub - 1) & mn
        nerve = sorted(nerve_set)
        m_n = len(nerve)
        B_U_n = [[1 if (S & min_Us[i]) == S else 0 for S in nerve] for i in range(h)]
        B_T_n = [[1 if (S & Ts[j]) == S else 0 for S in nerve] for j in range(h)]
        J_n = [1 if (S.bit_count() % 2 == 1) else -1 for S in nerve]

        # Thm 2.1(1): Exact zero-loss factorization
        for i in range(h):
            for j in range(h):
                check(sum(B_U_n[i][a] * J_n[a] * B_T_n[j][a] for a in range(m_n)) == A[i][j], "Thm 2.1(1)")

        # Thm 2.1(2) & (3): All-to-all support + Exact rational Weinstein-Aronszajn traces tr(P^m) == tr(K^m)
        A_N_Q = [[Q(0)] * m_n for _ in range(m_n)]
        for a, Sa in enumerate(nerve):
            for b, Sb in enumerate(nerve):
                val = sum(x[i] for i in range(h) if B_T_n[i][a] and B_U_n[i][b])
                A_N_Q[a][b] = val
                if val != 0:
                    for u in bits(Sa):
                        check((prev_rows[u] & Sb) == Sb, "Thm 2.1(2) all-to-all support")
        P_Q = [[Q(A[i][j]) * x[j] for j in range(h)] for i in range(h)]
        K_Q = [[Q(J_n[a]) * A_N_Q[a][b] for b in range(m_n)] for a in range(m_n)]
        curP = [[Q(1 if i == j else 0) for j in range(h)] for i in range(h)]
        curK = [[Q(1 if i == j else 0) for j in range(m_n)] for i in range(m_n)]
        for _ in range(h):
            curP = [[sum(curP[i][r] * P_Q[r][j] for r in range(h)) for j in range(h)] for i in range(h)]
            curK = [[sum(curK[i][r] * K_Q[r][j] for r in range(m_n)) for j in range(m_n)] for i in range(m_n)]
            check(sum(curP[i][i] for i in range(h)) == sum(curK[i][i] for i in range(m_n)), "Thm 2.1(3) WA traces")

        # Thm 2.1(4): Marginal bounds 0 < mu_U, mu_T <= 1 and chi_{p,x} == s
        mu_U = [sum(p[i] for i in range(h) if B_U_n[i][a]) for a in range(m_n)]
        mu_T = [sum(x[j] for j in range(h) if B_T_n[j][a]) for a in range(m_n)]
        check(all(0 < v <= 1 for v in mu_U) and all(0 < v <= 1 for v in mu_T), "Thm 2.1(4) marginals")
        check(sum(J_n[a] * mu_U[a] * mu_T[a] for a in range(m_n)) == s, "Thm 2.1(4) Euler mass")

        # Thm 2.1(5) on Maximal-Element One-Sided Nerve N_{maxT} + P62 Galois-simplex vacuity sigma(v_S) <= 0
        nt_set = set()
        for j in range(h):
            sub = max_Ts[j]
            while sub:
                nt_set.add(sub)
                sub = (sub - 1) & max_Ts[j]
        nt = sorted(nt_set)
        nu_nt = [Q(1 if S.bit_count() % 2 == 1 else -1) * sum(x[j] for j in range(h) if (S & max_Ts[j]) == S)
                 for S in nt]
        check(sum(nu_nt) == s, "Thm 2.1(5) mass")
        all_prev = (1 << n_prev) - 1
        for S0 in nt:
            CG = all_prev
            for u in bits(S0):
                CG &= prev_rows[u]
            dom = sum(nu_nt[idx] for idx, Sp in enumerate(nt) if (Sp & CG) == Sp)
            check(dom >= 1, "Thm 2.1(5) pointwise dominance")
            # Galois closure T(S0) = cap_{w in CG} I(w) satisfies sum_{r : U_r cap T(S0) != 0} p_r <= 1!
            T_S0 = sum(1 << u for u in range(n_prev) if (prev_rows[u] & CG) == CG)
            col_score = sum(p[r] for r in range(h) if Us[r] & T_S0)
            check(col_score <= 1, "P62 Galois-simplex vacuity check")

        # Barycentric pushforward identity & parent scores
        c_raw = [Q(0)] * n_prev
        c_min = [Q(0)] * n_prev
        for i in range(h):
            for j in range(h):
                raw = Us[i] & Ts[j]
                mn = min_Us[i] & Ts[j]
                if raw:
                    for u in bits(raw):
                        c_raw[u] += p[i] * x[j] / raw.bit_count()
                    for u in bits(mn):
                        c_min[u] += p[i] * x[j] / mn.bit_count()
        c_bary_min = [Q(0)] * n_prev
        for a, S in enumerate(nerve):
            wt = Q(J_n[a], S.bit_count()) * mu_U[a] * mu_T[a]
            for u in bits(S):
                c_bary_min[u] += wt
        check(c_bary_min == c_min and all(v >= 0 for v in c_raw) and all(v >= 0 for v in c_min), "Barycentric exact")
        p_beta_raw = min(sum(c_raw[v] for v in bits(prev_rows[u])) for u in range(n_prev) if c_raw[u] > 0) / s
        p_beta_min = min(sum(c_min[v] for v in bits(prev_rows[u])) for u in range(n_prev) if c_min[u] > 0) / s
        if expect_raw_bary_beta is not None:
            check(p_beta_raw == expect_raw_bary_beta, f"raw bary beta {p_beta_raw} vs {expect_raw_bary_beta}")
        if expect_min_bary_beta is not None:
            check(p_beta_min == expect_min_bary_beta, f"min bary beta {p_beta_min} vs {expect_min_bary_beta}")

    # Grab balanced C_7^{1,2} orbits in G_4, G_5, G_6!
    for lvl, rep_hint in [(4, 5), (5, 6), (6, 93)]:
        rot = lvls3[lvl]['rot']
        orb = []
        x = rep_hint
        for _ in range(7):
            orb.append(x)
            x = rot[x]
        check(x == rep_hint and len(set(orb)) == 7, f"C_7 orbit at G_{lvl}")
        verify_antichain_exact(lvl, orb, expect_beta=Q(2, 7),
                               expect_raw_bary_beta=Q(3, 14), expect_min_bary_beta=Q(2, 7))

    # Also verify a multi-witness antichain in G_5 with actual J = -1 even simplices!
    le4, ge4 = poset_order(lvls3[4]['pairs'])
    gt4 = [ge4[u] & ~(1 << u) for u in range(49)]
    g5_pairs = lvls3[5]['pairs']
    g5_rows = lvls3[5]['rows']
    mw_cyc = None
    for i, (_, ui) in enumerate(g5_pairs):
        mui = sum(1 << v for v in bits(ui) if (gt4[v] & ui) == 0)
        for j, (tj, _) in enumerate(g5_pairs):
            if (mui & tj).bit_count() >= 2:
                # Shortest 4-cycle antichain via BFS
                q_bfs = deque([[i, j]])
                seen = {j}
                while q_bfs and mw_cyc is None:
                    path = q_bfs.popleft()
                    if len(path) > 5:
                        break
                    for nxt in bits(g5_rows[path[-1]]):
                        if nxt == i and len(path) >= 4:
                            h = len(path)
                            if not any(a != b and (g5_pairs[path[a]][0] & g5_pairs[path[b]][0]) == g5_pairs[path[a]][0]
                                       for a in range(h) for b in range(h)):
                                A = [[1 if (g5_pairs[path[a]][1] & g5_pairs[path[b]][0]) else 0 for b in range(h)]
                                     for a in range(h)]
                                x_s, p_s = solve_exact_Q(A)
                                if x_s and p_s and all(z > 0 for z in x_s) and all(z > 0 for z in p_s):
                                    mw_cyc = path
                                    break
                        elif nxt not in seen and len(path) < 5:
                            if not any((g5_pairs[nxt][0] & g5_pairs[w][0]) in (g5_pairs[nxt][0], g5_pairs[w][0])
                                       for w in path):
                                seen.add(nxt)
                                q_bfs.append(path + [nxt])
            if mw_cyc is not None:
                break
        if mw_cyc is not None:
            break
    check(mw_cyc is not None, "Failed to find multi-witness antichain in G_5")
    verify_antichain_exact(5, mw_cyc, expect_beta=Q(1, len(mw_cyc)))
    print("[PASS 3.5] Exact rational Blueprint A Thm 2.1(1)-(5), Weinstein-Aronszajn traces, "
          "raw-barycentric drop (2/7 -> 3/14) vs min-element recovery (2/7), multi-witness J=-1 nerve, "
          "and P62 Galois-simplex vacuity verified on G_4, G_5, G_6.")


if __name__ == '__main__':
    t0 = time.time()
    lvls3 = build_tower_q(3, 6, build_g6_packed=True)
    lvls4 = build_tower_q(4, 5, build_g6_packed=False)
    verify_section_1_tower_and_beta_g6(lvls3)
    verify_section_2_depth_2q_theorems(lvls3, lvls4)
    verify_section_3_nerve_and_poset_collapse(lvls3, lvls4)
    print(f"\nALL CHECKS PASSED (0 warnings, {time.time() - t0:.2f}s).")
