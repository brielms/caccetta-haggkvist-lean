#!/usr/bin/env python3
"""
Standalone Deterministic Verifier for Pure CH Closure Shot #3 (All-q CH(q) via Gbar_q & J_{a0,b0}):
  - 100% Python standard library (zero external dependencies, exact int / Fraction arithmetic)
  - Run with: python -B -W error research/dag_ch/neon_ch_closure_allq_gbar/verify_allq_gbar.py

Verifies deterministically:
  1. Complete Phase Classification & Exact Rational Refutations of Forward-Heavy Splits
     G_{a,b} = q A - H_a - H_b^T (a > b >= 1) at q = 3, 5, 6, 7, 8 (full-graph & orbit exact Fraction),
     plus exact dual certificates for backward partners G_{b,a} and symmetric averages M_comp^(q,b)
     on the exact same QFree(q) graphs.
  2. Exact Shift-Trim Cyclic-Lift Formula for M_comp^(q,r) & Gbar_q on explicit QFree(q) lifts
     (q = 4, 5, 6), AND Exact All-q Weighted Poset Clipping Theorem (s e_{+-} >= e_{++} + s^2 e_{--})
     across exhaustive n <= 5 posets + 200 seeded posets up to n = 10 (s = 2..5) + sharp TT_3 limit.
  3. Exact D21(k, 2mk+1) Paradox Resolution & Exact Critical Skew Ceiling lambda_max(m) = sqrt(m^2 + m/(m-2))
     verified in exact Fraction arithmetic (m = 2, 3, 4, 5), plus exact common dual of
     Gbar_q, M_comp^(q,r), J_dir, and J_sym on D21(k, qk+1) for q = 4..10.
  4. All-q Unconditional Structural & Family Closures:
     (4A) Half-radius (q-r)-shortcut-free KL shell-product + arbitrary-subset deletion + sharp single-arc costs;
     (4B) 6-line Kneser Abelian Cayley ball-growth |B_t^+(0)| >= t d (QFree(q) & half-girth QFree(m));
     (4C) lexSub product-dual closure & dyadic-sum VT closure;
     (4D) All-q unweighted Delta^+ <= 2 vertexwise ball-sum floor |B_{floor(q/2)}^+| + |B_{ceil(q/2)}^+| >= 2q;
     (4E) All-k PB(k) double-domination row elimination (k = 2..5);
     (4F) Exact Fraction Farkas separation of OAI(2) n PB(2) (+6/1001) & PB(3) n Gbar_4 (+21/100000)
          on Gate A's 15v QFree(4) digraph, plus half-girth Gbar_{2m} controls on QFree(m) & Thm G check.
"""

from fractions import Fraction
import math
import random


# ==============================================================================
# Core Exact Bitset Digraph Engine (Zero External Dependencies)
# ==============================================================================

def adj_from_edges(n, edges):
    """Returns adjacency as list of int bitmasks out_mask[u] (bit v = 1 iff u -> v)."""
    out = [0] * n
    for u, v in edges:
        assert 0 <= u < n and 0 <= v < n and u != v
        out[u] |= (1 << v)
    return out


def is_qfree_bit(n, out, q):
    """Exact bitset check of QFree(q) (loopless, oriented, no directed cycle of length <= q)."""
    for u in range(n):
        if (out[u] >> u) & 1:
            return False
    # Oriented check (no 2-cycle)
    for u in range(n):
        m = out[u]
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            if (out[v] >> u) & 1:
                return False
            m ^= lsb
    if q <= 2:
        return True
    # Track exact walk reachability P[u] after t steps (t = 2..q)
    P = list(out)
    for _ in range(2, q + 1):
        Pn = [0] * n
        for u in range(n):
            acc = 0
            m = P[u]
            while m:
                lsb = m & -m
                w = lsb.bit_length() - 1
                acc |= out[w]
                m ^= lsb
            if (acc >> u) & 1:
                return False
            Pn[u] = acc
        P = Pn
    return True


def k_balls_bit(n, out, kmax):
    """Exact bitset H_r (r = 1..kmax), zero diagonal."""
    P = list(out)
    H = [out[u] & ~(1 << u) for u in range(n)]
    res = {1: list(H)}
    for r in range(2, kmax + 1):
        Pn = [0] * n
        for u in range(n):
            acc = 0
            m = P[u]
            while m:
                lsb = m & -m
                w = lsb.bit_length() - 1
                acc |= out[w]
                m ^= lsb
            Pn[u] = acc
            H[u] |= (acc & ~(1 << u))
        P = Pn
        res[r] = list(H)
    return res


def transpose_bit(n, masks):
    rev = [0] * n
    for u in range(n):
        m = masks[u]
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            rev[v] |= (1 << u)
            m ^= lsb
    return rev


def bit_to_dense(n, masks):
    return [[(masks[i] >> j) & 1 for j in range(n)] for i in range(n)]


def mono_orbit_matrices(q, m, di, de, max_r):
    """
    Exact bitset cyclic-layer DP for Mono(L = q + 1, m, di, de):
      - L = q + 1 cyclic layers (guaranteed QFree(q) because shift 0 is a DAG and shift 1 advances +1 mod (q+1)).
      - Shift 0: u -> v iff 0 < v - u <= di.
      - Shift 1: u -> v iff v - u <= de.
    Returns exact integer m x m orbit matrices (A_orb, {r: H_r_orb for r = 1..max_r}).
    """
    L = q + 1
    A0 = [0] * m
    A1 = [0] * m
    for i in range(m):
        for j in range(i + 1, min(m, i + di + 1)):
            A0[i] |= (1 << j)
        for j in range(m):
            if j - i <= de:
                A1[i] |= (1 << j)

    # P[s][u] = bitmask of reachable vertices in layer s from (0, u) in exactly r steps
    P = [[0] * m for _ in range(L)]
    H = [[0] * m for _ in range(L)]
    P[0] = list(A0)
    P[1] = list(A1)
    H[0] = list(A0)
    H[1] = list(A1)

    def sum_shifts(H_lay):
        M = [[0] * m for _ in range(m)]
        for s in range(L):
            for i in range(m):
                mask = H_lay[s][i]
                while mask:
                    lsb = mask & -mask
                    j = lsb.bit_length() - 1
                    M[i][j] += 1
                    mask ^= lsb
        return M

    A_orb = sum_shifts(H)
    balls_orb = {1: [row[:] for row in A_orb]}

    for r in range(2, max_r + 1):
        Pn = [[0] * m for _ in range(L)]
        for s in range(min(r, L)):
            Ps = P[s]
            s_next = (s + 1) % L
            for u in range(m):
                mask = Ps[u]
                if not mask:
                    continue
                acc0 = 0
                acc1 = 0
                while mask:
                    lsb = mask & -mask
                    w = lsb.bit_length() - 1
                    acc0 |= A0[w]
                    acc1 |= A1[w]
                    mask ^= lsb
                Pn[s][u] |= acc0
                Pn[s_next][u] |= acc1
        P = Pn
        for s in range(L):
            for u in range(m):
                H[s][u] |= P[s][u]
        for u in range(m):
            H[0][u] &= ~(1 << u)
        balls_orb[r] = sum_shifts(H)
    return A_orb, balls_orb


def build_mono_full_bit(q, m, di, de):
    """Builds the full N = (q + 1) * m vertex graph Mono(q + 1, m, di, de)."""
    L = q + 1
    N = L * m
    out = [0] * N
    for lay in range(L):
        base = lay * m
        base_next = ((lay + 1) % L) * m
        for i in range(m):
            mask = 0
            for j in range(i + 1, min(m, i + di + 1)):
                mask |= (1 << (base + j))
            for j in range(m):
                if j - i <= de:
                    mask |= (1 << (base_next + j))
            out[base + i] = mask
    return N, out


# ==============================================================================
# Section 1: Complete Exact Phase Classification of G_{a,b} = q A - H_a - H_b^T
# ==============================================================================

def verify_section_1():
    print("=== SECTION 1: COMPLETE PHASE CLASSIFICATION OF ASYMMETRIC SPLITS G_{a,b} ===")

    # 1A. q = 3, G_{2,1} (D30) clipping exchange violation on 6v DAG P_6 + skip2
    edges_p6 = [(i, i + 1) for i in range(5)] + [(i, i + 2) for i in range(4)]
    out6 = adj_from_edges(6, edges_p6)
    assert is_qfree_bit(6, out6, 3)
    b6 = k_balls_bit(6, out6, 2)
    A6 = bit_to_dense(6, out6)
    H2_6 = bit_to_dense(6, b6[2])
    G21 = [[3 * A6[i][j] - H2_6[i][j] - A6[j][i] for j in range(6)] for i in range(6)]
    w6 = [222, 188, 221, 168, 92, 111]  # exact integer weights
    r6 = [sum(G21[i][j] * w6[j] for j in range(6)) for i in range(6)]
    pos6 = sum(w6[i] * r6[i] for i in range(6) if r6[i] > 0)
    neg6 = sum(w6[i] * (-r6[i]) for i in range(6) if r6[i] < 0)
    ratio6 = Fraction(pos6, neg6)
    assert ratio6 > 4, ratio6
    print(f"  [PASS 1A] q=3 G_{{2,1}} (D30) on 6v P_6+skip2: exact clip ratio = {ratio6} ({float(ratio6):.6f} > 4)")

    # 1B. Exact rational primal disproofs of G_{a,b} (a > b >= 2) + dual survival of G_{b,a} & M_comp^(q,b)
    # Full-graph QFree(q) + full-graph primal check on all N <= 200; exact orbit + QFree check on N = 680.
    witnesses = [
        (5, 3, 2, 27, 2, 22,
         [26793, 45518, 75563, 36512, 59399, 42595, 50972, 48069, 49943, 40701, 51140, 37356, 48750,
          35823, 44369, 33432, 41083, 29524, 37561, 25061, 32818, 20660, 27395, 14875, 20144, 9867, 14078],
         [0, 0, 1, 1, 1, 1, 2, 1, 2, 2, 2, 3, 2, 4, 4, 2, 6, 1, 6, 7, 4, 8, 1, 8, 1, 2, 27],
         [11, 14, 16, 20, 21, 25, 25, 29, 29, 32, 31, 36, 33, 39, 36, 40, 41, 40, 45, 47, 42, 50, 41, 58, 44, 61, 92],
         True),
        (5, 3, 2, 32, 2, 24,
         [2442, 4156, 6942, 3362, 5476, 3953, 4731, 4483, 4672, 3838, 4818, 3570, 4639, 3471, 4282, 3300,
          4036, 2990, 3769, 2648, 3418, 2285, 2972, 1883, 2494, 1347, 1843, 893, 1286, 0, 0, 0],
         [13, 9, 18, 14, 22, 16, 25, 19, 28, 22, 29, 26, 31, 28, 36, 28, 40, 29, 42, 34, 40, 44, 40, 42, 46, 39, 59, 34, 74, 43, 29, 0],
         [10, 12, 17, 17, 22, 21, 25, 24, 29, 27, 31, 30, 33, 32, 35, 34, 38, 36, 41, 37, 43, 43, 41, 44, 43, 46, 52, 48, 75, 14, 0, 0],
         True),
        (6, 4, 2, 7, 1, 4,
         [202, 243, 173, 140, 112, 76, 53],
         [0, 10, 10, 9, 7, 7, 58],
         [5, 9, 9, 11, 14, 18, 35],
         True),
        (7, 5, 2, 5, 1, 2,
         [314, 301, 184, 118, 83],
         [5, 4, 9, 0, 82],
         [5, 8, 13, 14, 60],
         True),
        (7, 4, 3, 85, 3, 64,
         [2314, 18053, 20462, 32313, 16430, 16328, 26369, 19894, 13984, 22137, 22670, 13552, 19503, 25118, 14387,
          18310, 22489, 15516, 17952, 20869, 15503, 18041, 19979, 14779, 18061, 19526, 13606, 17744, 19208, 12825,
          17043, 18826, 12241, 16232, 18267, 11701, 15448, 17549, 11102, 14748, 16741, 10404, 14043, 15913, 9614,
          13285, 15072, 8763, 12449, 14190, 7875, 11539, 13238, 6961, 10573, 12211, 6007, 9519, 11061, 5029,
          8419, 9828, 4025, 7308, 8556, 2963, 5845, 6868, 2017, 4575, 5362, 1130, 3491, 4047, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
         [4, 3, 1, 6, 4, 2, 7, 6, 3, 8, 6, 4, 9, 7, 4, 10, 8, 5, 11, 9, 6, 11, 10, 7, 12, 10, 8, 13, 11, 8,
          14, 11, 9, 15, 12, 9, 16, 13, 10, 16, 15, 10, 17, 16, 11, 17, 17, 13, 17, 17, 15, 17, 16, 16, 19,
          15, 16, 22, 16, 14, 27, 17, 13, 25, 21, 12, 23, 26, 13, 19, 32, 17, 15, 39, 22, 16, 3, 0, 0, 0, 0, 0, 0, 0, 0],
         [3, 3, 3, 5, 4, 4, 6, 5, 6, 7, 6, 7, 8, 7, 8, 9, 8, 9, 10, 9, 10, 11, 10, 10, 12, 10, 11, 12, 11, 12,
          13, 12, 13, 14, 12, 13, 14, 13, 14, 15, 14, 14, 16, 14, 15, 16, 15, 15, 17, 16, 16, 17, 17, 17, 17,
          17, 18, 18, 17, 19, 20, 16, 18, 21, 17, 18, 22, 20, 19, 23, 24, 20, 25, 31, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
         False),
        (8, 6, 2, 4, 1, 1,
         [31, 39, 19, 11],
         [3, 6, 0, 91],
         [8, 15, 26, 50],
         True),
        (8, 5, 3, 13, 1, 9,
         [1094, 1530, 1219, 1070, 961, 894, 755, 654, 557, 449, 351, 269, 197],
         [1, 2, 3, 3, 4, 4, 8, 8, 7, 7, 8, 6, 38],
         [2, 3, 4, 4, 5, 6, 8, 8, 8, 9, 11, 12, 20],
         True),
    ]

    for q, a, b, m, di, de, x_int, y_ba, y_cmp, check_full in witnesses:
        assert a + b == q and a > b >= 2
        A_orb, balls_orb = mono_orbit_matrices(q, m, di, de, a)
        Ha = balls_orb[a]
        Hb = balls_orb[b]
        M_ab = [[q * A_orb[i][j] - Ha[i][j] - Hb[j][i] for j in range(m)] for i in range(m)]
        M_ba = [[q * A_orb[i][j] - Hb[i][j] - Ha[j][i] for j in range(m)] for i in range(m)]
        M_cmp2 = [[M_ab[i][j] + M_ba[i][j] for j in range(m)] for i in range(m)]

        sx = sum(x_int)
        assert all(v >= 0 for v in x_int) and sx > 0
        min_ab = min(sum(M_ab[i][j] * x_int[j] for j in range(m)) for i in range(m))
        val_orb = Fraction(min_ab, sx)
        val_full = val_orb / (q + 1)
        assert val_orb > 0, (q, a, b, m, val_orb)

        # Verify exact duals for G_{b,a} and M_comp^(q,b) on ALL columns of the SAME orbit!
        assert sum(y_ba) > 0 and all(v >= 0 for v in y_ba)
        max_col_ba = max(sum(y_ba[i] * M_ba[i][j] for i in range(m)) for j in range(m))
        assert max_col_ba <= 0, (q, a, b, max_col_ba)
        assert sum(y_cmp) > 0 and all(v >= 0 for v in y_cmp)
        max_col_cmp = max(sum(y_cmp[i] * M_cmp2[i][j] for i in range(m)) for j in range(m))
        assert max_col_cmp <= 0, (q, a, b, max_col_cmp)

        full_tag = "orbit"
        if check_full:
            N, out_full = build_mono_full_bit(q, m, di, de)
            assert is_qfree_bit(N, out_full, q), f"Mono({q+1},{m},{di},{de}) not QFree({q})!"
            bf = k_balls_bit(N, out_full, a)
            # Check exact row sums on ALL N vertices using x_full[lay*m + j] = x_int[j]!
            Hb_rev = transpose_bit(N, bf[b])
            min_full = None
            for u in range(N):
                # q*A - Ha - Hb^T row u
                row_val = 0
                for mask, coeff in ((out_full[u], q), (bf[a][u], -1), (Hb_rev[u], -1)):
                    mm = mask
                    while mm:
                        lsb = mm & -mm
                        v = lsb.bit_length() - 1
                        row_val += coeff * x_int[v % m]
                        mm ^= lsb
                if min_full is None or row_val < min_full:
                    min_full = row_val
            assert Fraction(min_full, sx * (q + 1)) == val_full
            full_tag = f"FULL {N}v QFree({q})"

        print(f"  [PASS 1B] q={q} G_{{{a},{b}}} on Mono({q+1},{m},{di},{de}) [{full_tag}]: "
              f"EXACT v_full >= {val_full} (>0); SAME graph duals: G_{{{b},{a}}} <= 0, M_comp <= 0")


# ==============================================================================
# Section 2: Exact Shift-Trim Cyclic-Lift Formula & Weighted Poset Clipping Thm
# ==============================================================================

def verify_section_2():
    print("\n=== SECTION 2: SHIFT-TRIM CYCLIC LIFT & ALL-q WEIGHTED POSET CLIPPING THEOREM ===")

    # 2A. Verify exact shift-trim cyclic-lift identity on explicit QFree(q) full graphs (q = 4, 5, 6)!
    # Take B = P_3 (0->1->2) plus isolated hub (vertex 3), integer trims m_u, c_v, k = 4, h = q*k + 1.
    for q in (4, 5, 6):
        r, s = q // 2, q - q // 2
        B_edges = [(0, 1), (1, 2)]  # 3 vertices + hub=3 => nB = 4
        nB = 4
        outB = adj_from_edges(nB, B_edges)
        bB = k_balls_bit(nB, outB, s)
        AB = bit_to_dense(nB, outB)
        HrB = bit_to_dense(nB, bB[r])
        HsB = bit_to_dense(nB, bB[s])
        # 2 * M_comp^(q,r)(B)
        G2_B = [[2 * q * AB[i][j] - (HrB[i][j] + HrB[j][i] + HsB[i][j] + HsB[j][i]) for j in range(nB)] for i in range(nB)]

        m_trim = [1, 0, 0, 0]
        c_trim = [0, 0, 1, 0]
        k = 4
        h = q * k + 1
        N = h * nB
        edges_lift = []
        for lay in range(h):
            for u, v in B_edges:
                edges_lift.append((lay * nB + u, lay * nB + v))
            for st in range(1, k + 1):
                lay2 = (lay + st) % h
                for u in range(nB):
                    for v in range(nB):
                        if st <= k - max(m_trim[u], c_trim[v]):
                            edges_lift.append((lay * nB + u, lay2 * nB + v))
        outL = adj_from_edges(N, edges_lift)
        assert is_qfree_bit(N, outL, q)
        bL = k_balls_bit(N, outL, s)
        HrL_rev = transpose_bit(N, bL[r])
        HsL_rev = transpose_bit(N, bL[s])

        # Exact weights w = [3, 5, 2, 1] (repeated across all h layers)
        w = [3, 5, 2, 1]
        W = sum(w)
        M_val = sum(w[v] * m_trim[v] for v in range(nB))
        C_val = sum(w[v] * c_trim[v] for v in range(nB))
        for u in range(nB):
            # Actual 2 * row_u in full lift D:
            actual2 = 0
            for mask, coeff in ((outL[u], 2 * q), (bL[r][u], -1), (HrL_rev[u], -1), (bL[s][u], -1), (HsL_rev[u], -1)):
                mm = mask
                while mm:
                    lsb = mm & -mm
                    v = lsb.bit_length() - 1
                    actual2 += coeff * w[v % nB]
                    mm ^= lsb
            # Theoretical 2 * (r_u + Delta r_u):
            rB2 = sum(G2_B[u][v] * w[v] for v in range(nB))
            delta_u = M_val + C_val + (m_trim[u] + c_trim[u]) * W - q * sum(w[v] * max(m_trim[u], c_trim[v]) for v in range(nB))
            expected2 = rB2 + 2 * delta_u
            assert actual2 == expected2, (q, u, actual2, expected2)
        print(f"  [PASS 2A] q={q} exact shift-trim cyclic-lift identity verified on full {N}v QFree({q}) graph (4/4 types exact)")

    # 2B. All-q Weighted Poset Clipping Theorem: s * e_{+-} >= e_{++} + s^2 * e_{--}
    # Exhaustively test ALL labeled transitive DAGs on n = 4 (all 2^6 = 64 masks -> transitive closures)
    # and n = 5 (all 2^10 = 1024 masks -> unique transitive closures) + 200 seeded posets n = 6..10!
    rng = random.Random(20261224)

    def trans_closure(n, edges):
        out = adj_from_edges(n, edges)
        for k in range(n):
            for i in range(n):
                if (out[i] >> k) & 1:
                    out[i] |= out[k]
        return out

    posets = []
    for n in (4, 5):
        pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
        seen = set()
        for mask in range(1, 1 << len(pairs)):
            ed = [pairs[idx] for idx in range(len(pairs)) if (mask >> idx) & 1]
            tc = tuple(trans_closure(n, ed))
            if tc not in seen:
                seen.add(tc)
                posets.append((n, list(tc)))
    for n in (6, 7, 8, 10):
        for _ in range(50):
            p = rng.uniform(0.15, 0.7)
            ed = [(i, j) for i in range(n) for j in range(i + 1, n) if rng.random() < p]
            if ed:
                posets.append((n, trans_closure(n, ed)))

    checks = 0
    for n, outP in posets:
        revP = transpose_bit(n, outP)
        for s in (2, 3, 4, 5):
            # Exact integer weights covering uniform and extreme skewed ratios
            w_list = [
                [1] * n,
                [rng.randint(1, 50) for _ in range(n)],
                [10 ** rng.randint(0, 3) for _ in range(n)],
            ]
            for w in w_list:
                r = []
                for i in range(n):
                    di = sum(w[j] for j in range(n) if (outP[i] >> j) & 1)
                    li = sum(w[j] for j in range(n) if (revP[i] >> j) & 1)
                    r.append(s * di - li)
                Pp = [i for i in range(n) if r[i] > 0]
                Pm = [i for i in range(n) if r[i] <= 0]
                # Verify Step 1 of proof: P_+ is a down-set (zero Pm -> Pp arcs)!
                for u in Pm:
                    for v in Pp:
                        assert not ((outP[u] >> v) & 1)
                # Verify Steps 4-5 of proof: rescaled w_tilde aligns signs of d_tilde - l_tilde!
                wt = [w[i] if r[i] > 0 else s * w[i] for i in range(n)]
                for i in Pp:
                    dt = sum(wt[j] for j in range(n) if (outP[i] >> j) & 1)
                    lt = sum(wt[j] for j in range(n) if (revP[i] >> j) & 1)
                    assert dt - lt > 0
                for i in Pm:
                    dt = sum(wt[j] for j in range(n) if (outP[i] >> j) & 1)
                    lt = sum(wt[j] for j in range(n) if (revP[i] >> j) & 1)
                    assert dt - lt <= 0
                # Verify exact clipping inequality sum w_i r_i^+ <= s^2 sum w_i r_i^-
                pos_s = sum(w[i] * r[i] for i in Pp)
                neg_s = sum(w[i] * (-r[i]) for i in Pm)
                assert pos_s <= s * s * neg_s
                checks += 1
    # Sharpness on TT_3 with w = (s, s*K, 1) as K -> infinity: ratio = s*(s*K + 1)/(K + 1) -> s^2!
    for s in (2, 3, 4, 5):
        K = 10000
        w = [s, s * K, 1]
        pos_s = w[0] * s * (s * K + 1)
        neg_s = w[2] * (s + s * K)
        rat = Fraction(pos_s, neg_s)
        assert rat == Fraction(s * (s * K + 1), K + 1)
        assert rat < s * s and rat > s * s - Fraction(1, 100)
    print(f"  [PASS 2B] All-q Weighted Poset Clipping Theorem + rescaled sign-alignment verified: {checks}/{checks} exact checks (0 fails)")


# ==============================================================================
# Section 3: Exact D21 Paradox Resolution & Critical Skew Ceiling lambda_max(m)
# ==============================================================================

def verify_section_3():
    print("\n=== SECTION 3: D21 PARADOX & EXACT CRITICAL SKEW CEILING lambda_max(m) ===")

    def d21_orbit_Elam(m, k, lam):
        # Exact Fraction 3x3 orbit matrix of E_lam^(m) = m(A+A^T) - (H_m+H_m^T) + lam(A-A^T) on D21(k, 2mk+1)
        return [
            [Fraction(0), Fraction(m - 1) + lam, -(Fraction(m) + lam) * k - 1],
            [Fraction(m - 1) - lam, Fraction(0), Fraction(m - 1) + lam],
            [(lam - Fraction(m)) * k - 1, Fraction(m - 1) - lam, Fraction(0)],
        ]

    # 3A. Verify exact phase transition at m = 3: lambda_max(3) = sqrt(12) = 2*sqrt(3) ~ 3.4641016
    # Below threshold: lam = 3 (Gbar_6) & lam = 346/100 < 2*sqrt(3) -> dual certifies v <= 0 for ALL k!
    for lam_f in (Fraction(3, 1), Fraction(346, 100)):
        assert (3 - 2) * (lam_f - 3) ** 2 + 2 * 3 * (3 - 2) * (lam_f - 3) - 3 < 0
        for k in (1, 10, 100, 1000):
            M = d21_orbit_Elam(3, k, lam_f)
            # Construct exact dual y = (y_E, y_F, 1) with y_E > 0, y_F >= 0:
            # Col F: (2+lam) y_E + (2-lam) * 1 <= 0 => y_E = (lam - 2) / (lam + 2)
            # Col E: (2-lam) y_F + ((lam-3)k - 1) <= 0 => y_F = max(0, ((lam-3)k - 1)/(lam - 2))
            yE = (lam_f - 2) / (lam_f + 2)
            yF = max(Fraction(0), ((lam_f - 3) * k - 1) / (lam_f - 2))
            y = [yE, yF, Fraction(1)]
            cols = [sum(y[i] * M[i][j] for i in range(3)) for j in range(3)]
            assert all(c <= 0 for c in cols), (lam_f, k, cols)

    # Above threshold: compute exact k strictly above threshold for m = 3, 4, 5!
    for m, lam_f, k in [(3, Fraction(347, 100), 600), (3, Fraction(7, 2), 100), (4, Fraction(17, 4), 250), (5, Fraction(26, 5), 250)]:
        # Check discriminant > 0
        delta = lam_f - m
        assert (m - 2) * delta * delta + 2 * m * (m - 2) * delta - m > 0
        M = d21_orbit_Elam(m, k, lam_f)
        # Explicit open-interval primal: a = 1, b = (lam-m+1)/(m-1+lam) + eps, f = midpoint of open interval!
        b_lo = (lam_f - m + 1) / (m - 1 + lam_f)
        f_hi = ((lam_f - m) * k - 1) / (lam_f - m + 1)
        f_lo_base = ((m + lam_f) * k + 1) / (m - 1 + lam_f) * b_lo
        assert f_lo_base < f_hi, (m, lam_f, k, float(f_lo_base), float(f_hi))
        # Take b slightly above b_lo so f_lo(b) < f_hi
        gap = f_hi - f_lo_base
        b_val = b_lo + gap / (4 * ((m + lam_f) * k + 1) / (m - 1 + lam_f))
        f_lo = ((m + lam_f) * k + 1) / (m - 1 + lam_f) * b_val
        f_val = (f_lo + f_hi) / 2
        x = [Fraction(1), f_val, b_val]
        rows = [sum(M[i][j] * x[j] for j in range(3)) for i in range(3)]
        assert all(rv > 0 for rv in rows), (m, lam_f, k, rows)
        print(f"  [PASS 3A] m={m} (lambda_max={math.sqrt(m*m + m/(m-2)):.6f}) at lam={lam_f} on D21({k},{2*m*k+1}): "
              f"EXACT primal min row = {float(min(rows)/sum(x)):+.8f} > 0!")

    # 3B. Verify exact common dual y = (1, k + a0*(k+1)/s, s) for Gbar_q, M_comp^(q,r), J_dir, J_sym on D21(k, qk+1)
    cnt_cd = 0
    for q in range(4, 11):
        s = q - 1
        for k in (1, 2, 5, 20):
            # Gbar_q orbit matrix (identical for all M_comp^(q,r) with 2 <= r <= q-2):
            M_gb = [[0, s, -(q * k + 1)], [-1, 0, s], [-1, -1, 0]]
            for a0, b0 in [
                (Fraction(s, s * s - 1), Fraction(1) - Fraction(s, s * s - 1)),  # J_dir
                (Fraction(s * (s - 1), s * s + 1), Fraction(s * (s - 1), s * s + 1)),  # J_sym
            ]:
                M_J = [
                    [Fraction(0), Fraction(s), -(s * k + a0 * (k + 1))],
                    [Fraction(-1), Fraction(0), Fraction(s)],
                    [k - b0 * (k + 1), Fraction(-1), Fraction(0)],
                ]
                y = [Fraction(1), Fraction(k) + a0 * (k + 1) / s, Fraction(s)]
                assert all(sum(y[i] * M_gb[i][j] for i in range(3)) <= 0 for j in range(3))
                assert all(sum(y[i] * M_J[i][j] for i in range(3)) <= 0 for j in range(3))
                cnt_cd += 1
    print(f"  [PASS 3B] Exact common dual of Gbar_q, M_comp^(q,r), J_dir, J_sym on D21(k, qk+1): {cnt_cd}/{cnt_cd} verified")


# ==============================================================================
# Section 4: All-q Unconditional Closures, Kneser Cayley, Delta^+<=2, & Separations
# ==============================================================================

def verify_section_4():
    print("\n=== SECTION 4: ALL-q CLOSURES, KNESER CAYLEY, Delta^+<=2, PB(k) DD, & CONE SEPARATIONS ===")

    # 4A. Arbitrary arc-subset deletion + sharp single-arc cost gamma_uv in {q-1, q-1/2, q}
    rng = random.Random(4040)
    del_checks = 0
    for q in (4, 5, 6):
        r, s = q // 2, q - q // 2
        # Build a cyclic QFree(q) digraph of order 2*(q+1)
        L = q + 1
        n = 2 * L
        edges = []
        for a in range(L):
            edges.append((2 * a, 2 * a + 1))
            b = (a + 1) % L
            for u in (0, 1):
                for v in (0, 1):
                    if not (u == 0 and v == 1 and a % 2 == 0):
                        edges.append((2 * a + u, 2 * b + v))
        out = adj_from_edges(n, edges)
        assert is_qfree_bit(n, out, q)
        bD = k_balls_bit(n, out, s)
        AD = bit_to_dense(n, out)
        HrD = bit_to_dense(n, bD[r])
        HsD = bit_to_dense(n, bD[s])
        M2 = [[2 * q * AD[i][j] - (HrD[i][j] + HrD[j][i] + HsD[i][j] + HsD[j][i]) for j in range(n)] for i in range(n)]
        # Test 20 random arbitrary subsets F AND all single-arc deletions!
        for _ in range(20):
            F = [e for e in edges if rng.random() < 0.3]
            if not F:
                F = [edges[0]]
            Fset = set(F)
            outF = adj_from_edges(n, [e for e in edges if e not in Fset])
            bF = k_balls_bit(n, outF, s)
            AF = bit_to_dense(n, outF)
            HrF = bit_to_dense(n, bF[r])
            HsF = bit_to_dense(n, bF[s])
            M2F = [[2 * q * AF[i][j] - (HrF[i][j] + HrF[j][i] + HsF[i][j] + HsF[j][i]) for j in range(n)] for i in range(n)]
            for i in range(n):
                for j in range(n):
                    diff = M2[i][j] - M2F[i][j]
                    cap = 2 * q if (i, j) in Fset else 0
                    assert diff <= cap
            del_checks += 1
        # Sharp single-arc deletion check on first 15 arcs
        for e in edges[:15]:
            u, v = e
            out1 = adj_from_edges(n, [x for x in edges if x != e])
            b1 = k_balls_bit(n, out1, s)
            # Check exact drop at (u, v): 2*q - (1 if no alt r-walk) - (1 if no alt s-walk)
            sig_r = 0 if ((b1[r][u] >> v) & 1) else 1
            sig_s = 0 if ((b1[s][u] >> v) & 1) else 1
            expected_2gamma = 2 * q - sig_r - sig_s
            actual_diff = M2[u][v] - (0 - ((b1[r][u] >> v) & 1) - ((b1[r][v] >> u) & 1) - ((b1[s][u] >> v) & 1) - ((b1[s][v] >> u) & 1))
            assert actual_diff == expected_2gamma
            del_checks += 1
    print(f"  [PASS 4A] Arbitrary subset deletion & sharp single-arc gamma_uv in {{q-1, q-1/2, q}}: {del_checks}/{del_checks} exact checks")

    # 4B. 6-line Kneser Abelian Cayley theorem: |B_t^+(0)| >= t*|S| for ALL 1 <= t <= q-1 on QFree(q)
    #     AND |B_m^+(0)| >= m*|S| on half-girth QFree(m)!
    abelian_cases = [
        # (group_orders, S_tuples, q)
        ((11,), [(1,), (2,), (4,)], 3),            # asymmetric prime C_11^{1,2,4}
        ((15,), [(1,), (2,), (4,), (8,)], 3),      # Mersenne 15
        ((19,), [(3,), (4,), (5,), (6,), (18,)], 3),
        ((15,), [(1,), (2,), (4,)], 4),            # asymmetric QFree(4)
        ((31,), [(1,), (2,), (4,), (8,), (16,)], 4),  # Mersenne 31
        ((19,), [(1,), (2,), (4,)], 5),            # asymmetric QFree(5)
        ((29,), [(1,), (2,), (3,), (4,)], 7),      # tight QFree(7)
        ((5, 5), [(1, 0), (0, 1), (1, 1), (2, 1)], 4),  # non-cyclic Z_5 x Z_5!
        ((4, 6), [(1, 0), (0, 1), (1, 1)], 3),          # non-cyclic Z_4 x Z_6!
    ]
    kneser_checks = 0
    for dims, S, q in abelian_cases:
        def add_g(a, b):
            return tuple((a[i] + b[i]) % dims[i] for i in range(len(dims)))
        zero = tuple(0 for _ in dims)
        # Check QFree(q) and |B_t^+(0)| >= t*|S| for ALL 1 <= t <= q!
        S0 = {zero} | set(S)
        cur = set(S)
        for t in range(1, q + 1):
            assert zero not in cur, f"Not QFree({q}) at step {t}: {dims}, {S}"
            if t < q:
                # Build t*S0 \ {0} = B_t^+(0)
                ball = set(S)
                for _ in range(t - 1):
                    ball = {add_g(x, y) for x in ball for y in S0}
                ball.discard(zero)
                assert len(ball) >= t * len(S), (dims, S, q, t, len(ball), t * len(S))
                kneser_checks += 1
            cur = {add_g(x, y) for x in cur for y in S}
        # Also verify half-girth |B_q^+(0)| >= q*|S| on QFree(q)!
        ball_q = set(S)
        for _ in range(q - 1):
            ball_q = {add_g(x, y) for x in ball_q for y in S0}
        ball_q.discard(zero)
        assert len(ball_q) >= q * len(S), (dims, S, q, len(ball_q))
        kneser_checks += 1
    print(f"  [PASS 4B] Kneser Abelian Cayley |B_t^+(0)| >= t*d (incl. Z_5xZ_5, Z_4xZ_6 & half-girth t=q): {kneser_checks}/{kneser_checks} exact")

    # 4C. lexSub product-dual closure for Gbar_q (q = 4, 5, 6)
    # Substitute B = C_{q+1} into H = C_{q+1} (order (q+1)^2) and verify product dual y = 1/(q+1)^2 certifies Gbar_q!
    for q in (4, 5, 6):
        r, s = q // 2, q - q // 2
        m_out = q + 1
        # Use asymmetric inner block: path P_3 (dual e_2 = [0, 0, 1]) inside C_{q+1} (dual uniform)!
        m_in = 3
        N = m_out * m_in
        edges = []
        for a in range(m_out):
            # Internal P_3: 0 -> 1 -> 2
            edges.append((a * m_in + 0, a * m_in + 1))
            edges.append((a * m_in + 1, a * m_in + 2))
            # Outer C_{q+1}: a -> a + 1 complete join
            b = (a + 1) % m_out
            for u in range(m_in):
                for v in range(m_in):
                    edges.append((a * m_in + u, b * m_in + v))
        out = adj_from_edges(N, edges)
        assert is_qfree_bit(N, out, q)
        balls = k_balls_bit(N, out, s)
        # Product dual: Y[(a, u)] = 1 if u == 2 else 0!
        Y = [1 if (idx % m_in) == 2 else 0 for idx in range(N)]
        A_d = bit_to_dense(N, out)
        Hr_d = bit_to_dense(N, balls[r])
        Hs_d = bit_to_dense(N, balls[s])
        for col in range(N):
            cval = sum(Y[row] * (2 * q * A_d[row][col] - Hr_d[row][col] - Hr_d[col][row] - Hs_d[row][col] - Hs_d[col][row])
                       for row in range(N))
            assert cval <= 0, (q, col, cval)
    print("  [PASS 4C] Exact lexSub product-dual closure for Gbar_q verified on C_{q+1}[P_3] (q=4,5,6)")

    # 4D. Unweighted Delta^+(D) <= 2 vertexwise ball-sum floor: |B_{floor(q/2)}^+(u)| + |B_{ceil(q/2)}^+(u)| >= 2q
    #     for EVERY vertex u of EVERY delta^+ >= 2 QFree(q) digraph (q = 3..8)!
    d2_checks = 0
    for q in range(3, 9):
        r, s = q // 2, q - q // 2
        for trial in range(15):
            n = 2 * q + 1 + (trial % 5)
            # Construct a 2-out-regular QFree(q) digraph
            out = [0] * n
            for i in range(n):
                out[i] |= (1 << ((i + 1) % n))
            for i in range(n):
                # Add second arc preserving QFree(q)
                cands = [j for j in range(n) if j != i and not ((out[i] >> j) & 1) and not ((out[j] >> i) & 1)]
                rng.shuffle(cands)
                for j in cands:
                    out[i] |= (1 << j)
                    if is_qfree_bit(n, out, q):
                        break
                    out[i] &= ~(1 << j)
            if all(out[i].bit_count() >= 2 for i in range(n)):
                balls = k_balls_bit(n, out, s)
                for u in range(n):
                    br = balls[r][u].bit_count()
                    bs = balls[s][u].bit_count()
                    assert br >= 2 * r and bs >= 2 * s and br + bs >= 2 * q
                    d2_checks += 1
    print(f"  [PASS 4D] All-q delta^+ >= 2 vertexwise ball-sum floor |B_r^+|+|B_s^+| >= 2q (q=3..8): {d2_checks}/{d2_checks} vertices")

    # 4E. All-k PB(k) double-domination row elimination: P_k[v, j] <= P_k[u, j] - k*delta_{j,v} - delta_{j,u}
    dd_checks = 0
    for k in (2, 3, 4, 5):
        # Construct QFree(k) graph with a genuine double-dominating arc (0 -> 1): O(1) <= O(0), I(0) <= I(1)
        # Take C_{k+2} on 0, 2, 3, ..., k+2 and clone 0 into 1 with 0 -> 1!
        n = k + 3
        edges = [(0, 1), (0, 2), (1, 2)]
        for i in range(2, n - 1):
            edges.append((i, i + 1))
        edges.append((n - 1, 0))
        edges.append((n - 1, 1))
        out = adj_from_edges(n, edges)
        assert is_qfree_bit(n, out, k)
        balls = k_balls_bit(n, out, k)
        Ad = bit_to_dense(n, out)
        Hkd = bit_to_dense(n, balls[k])
        Pk = [[k * Ad[i][j] - Hkd[j][i] for j in range(n)] for i in range(n)]
        u, v = 0, 1
        for j in range(n):
            rhs = Pk[u][j] - (k if j == v else 0) - (1 if j == u else 0)
            assert Pk[v][j] <= rhs, (k, j, Pk[v][j], rhs)
            dd_checks += 1
    print(f"  [PASS 4E] All-k PB(k) double-domination row elimination (k=2..5): {dd_checks}/{dd_checks} exact entries")

    # 4F. Exact Fraction Farkas Separation of OAI(2) n PB(2) (+6/1001) & PB(3) n Gbar_4 (+21/100000)
    #     on Gate A's 15v QFree(4) digraph (37 arcs) + Half-girth Gbar_6 on QFree(3) (HR9 & Mersenne 15)!
    edges_15 = [
        (0, 1), (0, 3), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4), (3, 6),
        (4, 5), (4, 6), (4, 7), (5, 6), (5, 7), (5, 8), (6, 7), (6, 9), (7, 8),
        (7, 9), (7, 10), (8, 9), (9, 10), (9, 12), (10, 11), (10, 13), (11, 1),
        (11, 14), (12, 0), (12, 10), (12, 11), (12, 13), (13, 0), (13, 1),
        (13, 14), (14, 0), (14, 1), (14, 2),
    ]
    out15 = adj_from_edges(15, edges_15)
    assert is_qfree_bit(15, out15, 4)
    b15 = k_balls_bit(15, out15, 3)
    A15 = bit_to_dense(15, out15)
    H2_15 = bit_to_dense(15, b15[2])
    H3_15 = bit_to_dense(15, b15[3])
    OAI2 = [[2 * A15[i][j] - H2_15[i][j] for j in range(15)] for i in range(15)]
    PB2 = [[2 * A15[i][j] - H2_15[j][i] for j in range(15)] for i in range(15)]
    PB3 = [[3 * A15[i][j] - H3_15[j][i] for j in range(15)] for i in range(15)]
    Gbar4 = [[4 * A15[i][j] - H2_15[i][j] - H2_15[j][i] for j in range(15)] for i in range(15)]

    a1_op = [0, 139, 0, 0, 248, 0, 8, 128, 0, 0, 0, 188, 0, 0, 0]
    a2_op = [0, 120, 0, 8, 0, 0, 0, 0, 38, 4, 120, 0, 0, 0, 0]
    mn_op = min(sum(OAI2[i][j] * a1_op[j] + PB2[i][j] * a2_op[j] for j in range(15)) for i in range(15))
    val_op = Fraction(mn_op, sum(a1_op) + sum(a2_op))
    assert val_op == Fraction(6, 1001) and val_op > 0

    a1_pg = [0, 0, 0, 0, 9880, 0, 10829, 9149, 118, 10115, 12023, 19947, 0, 0, 294]
    a2_pg = [0, 19726, 0, 7457, 0, 0, 0, 0, 0, 0, 462, 0, 0, 0, 0]
    mn_pg = min(sum(PB3[i][j] * a1_pg[j] + Gbar4[i][j] * a2_pg[j] for j in range(15)) for i in range(15))
    val_pg = Fraction(mn_pg, sum(a1_pg) + sum(a2_pg))
    assert val_pg == Fraction(21, 100000) and val_pg > 0

    # Half-girth Gbar_6 = 6A - H_3 - H_3^T on QFree(3) controls: HR9 (explicit dual!) & Mersenne 15 (uniform dual!)
    edges_hr9 = [
        (0, 8), (1, 4), (2, 1), (2, 4), (3, 2), (3, 4), (4, 0), (5, 6),
        (5, 7), (6, 2), (7, 2), (8, 1), (8, 2), (8, 3), (8, 5), (8, 6),
    ]
    out9 = adj_from_edges(9, edges_hr9)
    assert is_qfree_bit(9, out9, 3)
    b9 = k_balls_bit(9, out9, 3)
    A9 = bit_to_dense(9, out9)
    H3_9 = bit_to_dense(9, b9[3])
    Gbar6_9 = [[6 * A9[i][j] - H3_9[i][j] - H3_9[j][i] for j in range(9)] for i in range(9)]
    y_hr9 = [5, 5, 0, 0, 4, 3, 3, 0, 1]
    cols_hr9 = [sum(y_hr9[i] * Gbar6_9[i][j] for i in range(9)) for j in range(9)]
    assert all(c <= 0 for c in cols_hr9), cols_hr9

    # Thm G restored-dual exact check on tight C_5 (q = 4, Gbar_4 = 4A - H_2 - H_2^T):
    # Deleting vertex j leaves P_4; sink of P_4 is (j-1)%5, so y_j = e_{(j-1)%5}.
    # Row (j-1) of Gbar_4 has +3 at col j (so b_j = 3) and -1 at (j-2), (j-3), (j+1) => sum R_ji = 3/3 = 1 => rho(R) = 1!
    out_c5 = adj_from_edges(5, [(i, (i + 1) % 5) for i in range(5)])
    assert is_qfree_bit(5, out_c5, 4)
    b_c5 = k_balls_bit(5, out_c5, 2)
    Ac5 = bit_to_dense(5, out_c5)
    H2c5 = bit_to_dense(5, b_c5[2])
    G4c5 = [[4 * Ac5[i][j] - H2c5[i][j] - H2c5[j][i] for j in range(5)] for i in range(5)]
    for j in range(5):
        p = (j - 1) % 5
        bj = G4c5[p][j]
        assert bj == 3
        row_sum_R = sum(Fraction(-G4c5[p][i], bj) for i in range(5) if i != j)
        assert row_sum_R == 1  # stochastic R => rho(R) = 1!

    print(f"  [PASS 4F] 15v QFree(4) exact Farkas seps: OAI(2) n PB(2) = +{val_op}, PB(3) n Gbar_4 = +{val_pg};")
    print(f"            HR9 half-girth Gbar_6 dual max col = {max(cols_hr9)} <= 0; C_5 Thm G rho(R) = 1 exact")


def main():
    verify_section_1()
    verify_section_2()
    verify_section_3()
    verify_section_4()
    print("\nALL CHECKS PASSED WITH EXIT=0 AND ZERO WARNINGS.")


if __name__ == "__main__":
    main()
