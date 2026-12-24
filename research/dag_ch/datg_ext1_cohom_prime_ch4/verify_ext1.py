#!/usr/bin/env python3
"""
Deterministic stdlib verifier for DATG Extension #1:
Cross-pollinating Gen 2 Cohomology (C^bullet, Pi_q, Hodge, SatD) onto
Gen 5's Prime Nearly-Regular O(log n)-Hole QFree(4) Regime (Astra B Thm 1 & 2).

Uses strictly Python standard library (int, Fraction, exact finite-field GF(p)
and rational Q linear algebra). Run with:
    python -B -W error verify_ext1.py
"""

from fractions import Fraction
import math
import random

MOD = 1000003


# ---------------------------------------------------------------------------
# Basic exact digraph utilities
# ---------------------------------------------------------------------------

def mat_mul_bool(A, B):
    n = len(A)
    C = [[0] * n for _ in range(n)]
    for i in range(n):
        Ai = A[i]
        Ci = C[i]
        for k in range(n):
            if Ai[k]:
                Bk = B[k]
                for j in range(n):
                    if Bk[j]:
                        Ci[j] = 1
    return C


def mat_mul_int(A, B):
    n = len(A)
    C = [[0] * n for _ in range(n)]
    for i in range(n):
        Ai = A[i]
        Ci = C[i]
        for k in range(n):
            aik = Ai[k]
            if aik:
                Bk = B[k]
                for j in range(n):
                    Ci[j] += aik * Bk[j]
    return C


def transpose(M):
    n = len(M)
    return [[M[j][i] for j in range(n)] for i in range(n)]


def intersect_rel(R1, R2):
    n = len(R1)
    return [[1 if (R1[i][j] and R2[i][j]) else 0 for j in range(n)] for i in range(n)]


def has_cycle_le(A, q):
    n = len(A)
    cur = [row[:] for row in A]
    for L in range(1, q + 1):
        for i in range(n):
            if cur[i][i]:
                return True
        if L < q:
            cur = mat_mul_bool(cur, A)
    return False


def check_oriented_qfree4(A):
    n = len(A)
    for i in range(n):
        if A[i][i]:
            return False
        for j in range(n):
            if A[i][j] and A[j][i]:
                return False
    return not has_cycle_le(A, 4)


def is_eulerian(A):
    n = len(A)
    for i in range(n):
        if sum(A[i]) != sum(A[j][i] for j in range(n)):
            return False
    return True


def is_strongly_connected(A):
    n = len(A)
    if n <= 1:
        return True
    for M in (A, transpose(A)):
        vis = {0}
        stack = [0]
        while stack:
            u = stack.pop()
            for v in range(n):
                if M[u][v] and v not in vis:
                    vis.add(v)
                    stack.append(v)
        if len(vis) != n:
            return False
    return True


def is_prime_digraph(A):
    n = len(A)
    if n <= 2:
        return True
    for u in range(n):
        for v in range(u + 1, n):
            mod_set = {u, v}
            changed = True
            while changed and len(mod_set) < n:
                changed = False
                for x in range(n):
                    if x in mod_set:
                        continue
                    r0 = (A[x][u], A[u][x])
                    for y in mod_set:
                        if (A[x][y], A[y][x]) != r0:
                            mod_set.add(x)
                            changed = True
                            break
            if len(mod_set) < n:
                return False
    return True


def dist_strata(A, max_r):
    n = len(A)
    W = {1: [row[:] for row in A]}
    for r in range(2, max_r + 1):
        W[r] = mat_mul_bool(W[r - 1], A)
    D, H = {}, {}
    for r in range(1, max_r + 1):
        H[r] = [
            [1 if any(W[m][i][j] for m in range(1, r + 1)) else 0 for j in range(n)]
            for i in range(n)
        ]
        D[r] = [
            [
                1 if (i != j and W[r][i][j] and not any(W[m][i][j] for m in range(1, r))) else 0
                for j in range(n)
            ]
            for i in range(n)
        ]
    return D, H


def relations_qfree4(A):
    n = len(A)
    A2 = mat_mul_bool(A, A)
    A3 = mat_mul_bool(A2, A)
    N2 = [[1 if (i != j and A2[i][j] and not A[i][j]) else 0 for j in range(n)] for i in range(n)]
    H2 = [[1 if (A[i][j] or N2[i][j]) else 0 for j in range(n)] for i in range(n)]
    G2 = [[1 if (i != j and not H2[i][j] and not H2[j][i]) else 0 for j in range(n)] for i in range(n)]
    D3 = [[1 if (i != j and A3[i][j] and not H2[i][j]) else 0 for j in range(n)] for i in range(n)]
    N2_cyc = [[1 if (N2[i][j] and D3[j][i]) else 0 for j in range(n)] for i in range(n)]
    N2_acyc = [[1 if (N2[i][j] and not D3[j][i]) else 0 for j in range(n)] for i in range(n)]
    return N2, H2, G2, D3, N2_cyc, N2_acyc


def undirected_components(adj_sym):
    n = len(adj_sym)
    vis = set()
    comps = 0
    for s in range(n):
        if s in vis:
            continue
        comps += 1
        vis.add(s)
        stack = [s]
        while stack:
            u = stack.pop()
            for v in range(n):
                if (adj_sym[u][v] or adj_sym[v][u]) and v not in vis:
                    vis.add(v)
                    stack.append(v)
    return comps


# ---------------------------------------------------------------------------
# Exact linear algebra over GF(p) and Q
# ---------------------------------------------------------------------------

def gf_rank(rows, mod=MOD):
    pivots = {}
    rk = 0
    for row in rows:
        r = {c: v % mod for c, v in row.items() if v % mod != 0}
        while r:
            c = min(r.keys())
            if c in pivots:
                piv = pivots[c]
                fac = r[c]
                for pc, pv in piv.items():
                    nv = (r.get(pc, 0) - fac * pv) % mod
                    if nv:
                        r[pc] = nv
                    elif pc in r:
                        del r[pc]
            else:
                inv = pow(r[c], mod - 2, mod)
                pivots[c] = {pc: (pv * inv) % mod for pc, pv in r.items()}
                rk += 1
                break
    return rk


def gf_dense_rank(M, mod=MOD):
    rows = []
    for row in M:
        d = {j: v % mod for j, v in enumerate(row) if v % mod != 0}
        if d:
            rows.append(d)
    return gf_rank(rows, mod=mod)


def exact_inv_Q(M):
    n = len(M)
    A = [
        [Fraction(M[i][j]) for j in range(n)]
        + [Fraction(1 if i == j else 0) for j in range(n)]
        for i in range(n)
    ]
    for col in range(n):
        piv = None
        for r in range(col, n):
            if A[r][col] != 0:
                piv = r
                break
        if piv is None:
            return None
        A[col], A[piv] = A[piv], A[col]
        pv = A[col][col]
        for j in range(col, 2 * n):
            A[col][j] /= pv
        for r in range(n):
            if r != col and A[r][col] != 0:
                fac = A[r][col]
                for j in range(col, 2 * n):
                    A[r][j] -= fac * A[col][j]
    return [[A[i][n + j] for j in range(n)] for i in range(n)]


def check_four_cycle_diag_incl(RU, RX, RV, RW, GL, GR):
    n = len(RU)
    for r in range(n):
        for i in range(n):
            if not RU[r][i]:
                continue
            for j in range(n):
                if not RX[i][j]:
                    continue
                for s in range(n):
                    if RV[j][s] and RW[s][r]:
                        if not (GL[r][j] and GR[i][s]):
                            return False
    return True


def compute_complex_invariants(RU, RX, RV, RW, GL, GR, U, V, mod=MOD):
    """
    Exact GF(mod) invariants of the 4-partite relation complex at a=b=c=d=1:
      d0 : F^{RX} -> F^{GL} x F^{GR},  X |-> (pi_{GL}(U X), -pi_{GR}(X V))
      d1 : F^{GL} x F^{GR} -> F^{RW^T}, (Z1, Z2) |-> pi_{RW^T}(Z1 V + U Z2)
    Also directly checks d1 o d0 == 0 on all basis matrices and verifies the
    4-term pure/coupled H^1 filtration identities.
    """
    n = len(RX)
    idx_RX = {(i, j): k for k, (i, j) in enumerate((i, j) for i in range(n) for j in range(n) if RX[i][j])}
    idx_RW = {(i, j): k for k, (i, j) in enumerate((i, j) for i in range(n) for j in range(n) if RW[i][j])}
    idx_GL = {(i, j): k for k, (i, j) in enumerate((i, j) for i in range(n) for j in range(n) if GL[i][j])}
    idx_GR = {(i, j): k for k, (i, j) in enumerate((i, j) for i in range(n) for j in range(n) if GR[i][j])}
    mX, mW, gL, gR = len(idx_RX), len(idx_RW), len(idx_GL), len(idx_GR)

    rows_L1 = []
    for (r, j) in idx_GL:
        row = {}
        for i in range(n):
            if RU[r][i] and RX[i][j]:
                v = U[r][i] % mod
                if v:
                    row[idx_RX[(i, j)]] = v
        if row:
            rows_L1.append(row)

    rows_R1 = []
    for (i, s) in idx_GR:
        row = {}
        for j in range(n):
            if RX[i][j] and RV[j][s]:
                v = V[j][s] % mod
                if v:
                    row[idx_RX[(i, j)]] = v
        if row:
            rows_R1.append(row)

    rows_L2 = []
    for (r, j) in idx_GL:
        row = {}
        for s in range(n):
            if RV[j][s] and RW[s][r]:
                v = V[j][s] % mod
                if v:
                    row[idx_RW[(s, r)]] = v
        if row:
            rows_L2.append(row)

    rows_R2 = []
    for (i, s) in idx_GR:
        row = {}
        for r in range(n):
            if RW[s][r] and RU[r][i]:
                v = U[r][i] % mod
                if v:
                    row[idx_RW[(s, r)]] = v
        if row:
            rows_R2.append(row)

    # Verify d1 o d0 == 0 explicitly via the double factorization pi_{RW^T}(pi_{GL}(UX)V - U pi_{GR}(XV)) == 0
    rows_T1 = []
    for (s, r) in idx_RW:
        row_L = {}
        row_R = {}
        for i in range(n):
            if RU[r][i]:
                uri = U[r][i] % mod
                for j in range(n):
                    if RX[i][j] and RV[j][s]:
                        val = (uri * V[j][s]) % mod
                        if val:
                            col = idx_RX[(i, j)]
                            if GL[r][j]:
                                row_L[col] = (row_L.get(col, 0) + val) % mod
                            if GR[i][s]:
                                row_R[col] = (row_R.get(col, 0) + val) % mod
        row_L = {k: v for k, v in row_L.items() if v}
        row_R = {k: v for k, v in row_R.items() if v}
        assert row_L == row_R, f"Double factorization failed at (r={r}, s={s})!"
        if row_L:
            rows_T1.append(row_L)

    l1 = gf_rank(rows_L1, mod)
    r1 = gf_rank(rows_R1, mod)
    k1 = gf_rank(rows_L1 + rows_R1, mod)
    l2 = gf_rank(rows_L2, mod)
    r2 = gf_rank(rows_R2, mod)
    k2 = gf_rank(rows_L2 + rows_R2, mod)
    t1 = gf_rank(rows_T1, mod)

    h1 = (gL + gR) - k1 - k2
    ker1 = mX - k1
    ker2 = mW - k2
    hL = gL + r1 - l2 - k1
    hR = gR + l1 - r2 - k1
    hInt = r1 + l1 - t1 - k1
    hCoup = r2 + l2 - t1 - k2
    assert h1 >= 0 and hL >= 0 and hR >= 0 and hInt >= 0 and hCoup >= 0
    assert h1 == hL + hR - hInt + hCoup
    assert ker1 + ker2 + gL + gR == mX + mW + h1
    return {
        "mX": mX, "mW": mW, "gL": gL, "gR": gR,
        "l1": l1, "r1": r1, "k1": k1, "ker1": ker1,
        "l2": l2, "r2": r2, "k2": k2, "ker2": ker2,
        "t1": t1, "h1": h1,
        "hL": hL, "hR": hR, "hInt": hInt, "hCoup": hCoup,
    }


# ---------------------------------------------------------------------------
# Graph constructors
# ---------------------------------------------------------------------------

def make_circulant(n, steps):
    A = [[0] * n for _ in range(n)]
    for i in range(n):
        for s in steps:
            A[i][(i + s) % n] = 1
    return A


def make_J(b, d):
    return make_circulant(b, list(range(1, d + 1)))


def make_Ft(U, t):
    """Astra B §1.3 prime lift F_t(U) of order 5b (b = 4a + 1 >= 5, 1 <= t < b)."""
    b = len(U)
    assert b % 4 == 1 and b >= 5 and 1 <= t < b
    a = (b - 1) // 4
    J = make_J(b, a)
    n = 5 * b
    A = [[0] * n for _ in range(n)]
    blocks = [U, J, J, J, J]
    for blk in range(5):
        B = blocks[blk]
        off = blk * b
        for i in range(b):
            for j in range(b):
                A[off + i][off + j] = B[i][j]
        nxt = ((blk + 1) % 5) * b
        for i in range(b):
            for j in range(b):
                if i == j and i < t:
                    continue
                A[off + i][nxt + j] = 1
    return A


def make_J5_sub(U):
    b = len(U)
    n = 5 * b
    A = [[0] * n for _ in range(n)]
    for blk in range(5):
        off = blk * b
        nxt = ((blk + 1) % 5) * b
        for i in range(b):
            for j in range(b):
                A[off + i][off + j] = U[i][j]
                A[off + i][nxt + j] = 1
    return A


def make_DLr(L, r=1):
    """Astra B §4 unbounded-depth Sylvester obstruction D_{L, r}."""
    N = 2 * L
    nv = N + 12
    B = [[0] * nv for _ in range(nv)]
    p, y = 0, 1
    v = [2 + k for k in range(N + 1)]
    B[p][y] = B[p][v[0]] = B[p][v[1]] = 1
    B[y][v[0]] = 1
    for i in range(N + 1):
        if i + 1 <= N:
            B[v[i]][v[i + 1]] = 1
        if i + 2 <= N:
            B[v[i]][v[i + 2]] = 1
    zs = [v[N], v[N], v[N - 1]]
    base = N + 3
    for i in range(3):
        ai, bi, ci = base + 3 * i, base + 3 * i + 1, base + 3 * i + 2
        B[zs[i]][ai] = B[ai][bi] = B[bi][ci] = B[ci][p] = 1
    n = nv * r
    A = [[0] * n for _ in range(n)]
    for i in range(nv):
        for j in range(nv):
            if B[i][j]:
                for a in range(r):
                    for b in range(r):
                        A[i * r + a][j * r + b] = 1
    return A


def make_alt_c6(s, t, perm=None):
    sizes = [s, t, s, t, s, t]
    offs = []
    cur = 0
    for sz in sizes:
        offs.append(cur)
        cur += sz
    B = [[0] * cur for _ in range(cur)]
    for k in range(6):
        nk = (k + 1) % 6
        for i in range(sizes[k]):
            for j in range(sizes[nk]):
                B[offs[k] + i][offs[nk] + j] = 1
    if perm is None:
        return B
    return [[B[perm[i]][perm[j]] for j in range(cur)] for i in range(cur)]


def make_regular_6class(s, t):
    assert 5 * s == 4 * t
    r = s // 4
    sizes = [s, t, s, t, s, t]
    offs = []
    cur = 0
    for sz in sizes:
        offs.append(cur)
        cur += sz
    A = [[0] * cur for _ in range(cur)]
    for k in range(6):
        sz = sizes[k]
        off = offs[k]
        if sz == t:
            for i in range(sz):
                for step in range(1, r + 1):
                    A[off + i][off + (i + step) % sz] = 1
        nk = (k + 1) % 6
        for i in range(sz):
            for j in range(sizes[nk]):
                A[off + i][offs[nk] + j] = 1
    return A


def make_pad_isolated(U, num_iso):
    """Pad U with isolated vertices (as in Astra B §1.2)."""
    n0 = len(U)
    n = n0 + num_iso
    A = [[0] * n for _ in range(n)]
    for i in range(n0):
        for j in range(n0):
            A[i][j] = U[i][j]
    return A


def make_hole_repaired_lift(D, k_min=5):
    """Astra B §1.2 hole-repairing lift B of a strongly connected QFree(4) D."""
    s = len(D)
    _, _, G2, _, _, _ = relations_qfree4(D)
    holes = [(i, j) for i in range(s) for j in range(i + 1, s) if G2[i][j]]
    load = [[0] * s for _ in range(s)]
    for i, j in holes:
        prev = {i: None}
        q = [i]
        while q and j not in prev:
            cur = q.pop(0)
            for nxt in range(s):
                if D[cur][nxt] and nxt not in prev:
                    prev[nxt] = cur
                    q.append(nxt)
        v = j
        while prev[v] is not None:
            u = prev[v]
            load[u][v] += 1
            v = u
    max_load = max((max(row) for row in load), default=0)
    a = max(max_load + 1, (k_min - 1) // 4)
    k = 4 * a + 1
    f = len(holes)
    pad = (1 - (s * k + f)) % 4
    c = f + pad
    b = s * k + c
    A = [[0] * b for _ in range(b)]
    J = make_J(k, a)
    for u in range(s):
        for x in range(k):
            for y in range(k):
                A[u * k + x][u * k + y] = J[x][y]
    for u in range(s):
        for v in range(s):
            if D[u][v]:
                lu = load[u][v]
                for x in range(k):
                    for y in range(k):
                        if (y - x) % k >= lu:
                            A[u * k + x][v * k + y] = 1
    for idx, (i, j) in enumerate(holes):
        z = s * k + idx
        for x in range(k):
            A[i * k + x][z] = 1
            A[z][j * k + x] = 1
    return A, c


def make_cycle_deleted_J(b, d, remove_cycles=1, seed=11):
    rng = random.Random(seed)
    A = make_J(b, d)
    for _ in range(remove_cycles):
        start = rng.randrange(b)
        path = [start]
        ok = False
        for _step in range(120):
            cur = path[-1]
            nbrs = [v for v in range(b) if A[cur][v]]
            rng.shuffle(nbrs)
            if len(path) >= 5 and A[cur][start]:
                ok = True
                break
            moved = False
            for nxt in nbrs:
                if nxt not in path:
                    path.append(nxt)
                    moved = True
                    break
            if not moved:
                break
        if ok:
            for k in range(len(path)):
                A[path[k]][path[(k + 1) % len(path)]] = 0
    return A


def make_random_eulerian_5cyc(n, target_cycles, seed):
    rng = random.Random(seed)
    A = [[0] * n for _ in range(n)]
    added = 0
    for _ in range(target_cycles * 40):
        if added >= target_cycles:
            break
        cyc = rng.sample(range(n), 5)
        if any(A[cyc[k]][cyc[(k + 1) % 5]] or A[cyc[(k + 1) % 5]][cyc[k]] for k in range(5)):
            continue
        for k in range(5):
            A[cyc[k]][cyc[(k + 1) % 5]] = 1
        if check_oriented_qfree4(A):
            added += 1
        else:
            for k in range(5):
                A[cyc[k]][cyc[(k + 1) % 5]] = 0
    return A


# ---------------------------------------------------------------------------
# Theorem verification suites
# ---------------------------------------------------------------------------

def verify_theorem1_allq_girth_partition():
    """Verify Theorem 1 (All-q Exact Girth-Partition Complex) for q = 3, 4, 5, 6."""
    rng = random.Random(1001)
    suite = [
        (3, "C_7^{1,2}", make_circulant(7, [1, 2])),
        (3, "C_10^{1,2,3}", make_circulant(10, [1, 2, 3])),
        (3, "C_13^{1,2,3,4}", make_circulant(13, [1, 2, 3, 4])),
        (4, "J(9,2)", make_J(9, 2)),
        (4, "F_1(J(5,1))", make_Ft(make_J(5, 1), 1)),
        (4, "D_{2,1}", make_DLr(2, 1)),
        (4, "Rand5C_17v", make_random_eulerian_5cyc(17, 10, 2)),
        (5, "C_6^{1}", make_circulant(6, [1])),
        (5, "C_11^{1,2}", make_circulant(11, [1, 2])),
        (5, "C_16^{1,2,3}", make_circulant(16, [1, 2, 3])),
        (6, "C_7^{1}", make_circulant(7, [1])),
        (6, "C_13^{1,2}", make_circulant(13, [1, 2])),
        (6, "C_19^{1,2,3}", make_circulant(19, [1, 2, 3])),
    ]
    incl_checks = 0
    cohom_checks = 0
    for q, name, A in suite:
        assert not has_cycle_le(A, q), f"{name} fails QFree({q})"
        n = len(A)
        D, H = dist_strata(A, q)
        parts = []
        for r1 in range(1, q - 1):
            for r2 in range(1, q - r1):
                for r3 in range(1, q + 1 - r1 - r2):
                    r4 = q + 1 - r1 - r2 - r3
                    if r4 >= 1:
                        parts.append((r1, r2, r3, r4))
        for (r1, r2, r3, r4) in parts:
            ML = intersect_rel(D[r1 + r2], transpose(D[r3 + r4]))
            MR = intersect_rel(D[r2 + r3], transpose(D[r4 + r1]))
            assert check_four_cycle_diag_incl(H[r1], H[r2], H[r3], H[r4], ML, MR)
            assert check_four_cycle_diag_incl(D[r1], D[r2], D[r3], D[r4], ML, MR)
            incl_checks += 1
        # Check exact cohomology and filtration on two distinct partitions (or all if <= 2)
        for (r1, r2, r3, r4) in parts[:2]:
            ML = intersect_rel(D[r1 + r2], transpose(D[r3 + r4]))
            MR = intersect_rel(D[r2 + r3], transpose(D[r4 + r1]))
            U = [[rng.randint(1, MOD - 1) if H[r1][i][j] else 0 for j in range(n)] for i in range(n)]
            V = [[rng.randint(1, MOD - 1) if H[r3][i][j] else 0 for j in range(n)] for i in range(n)]
            compute_complex_invariants(H[r1], H[r2], H[r3], H[r4], ML, MR, U, V)
            cohom_checks += 1
    return incl_checks, cohom_checks


def verify_theorem2_and_3_cohomology_and_Ft_functoriality():
    """
    Verify Theorem 2 (Exact QFree(4) Excess Formulas + 4-Term Filtration + 3A-C1c = H^0(C12))
    and Theorem 3 (Exact Direct-Sum Splitting & Functoriality under Astra B's F_t,
    including deterministic acyclic J(b,a) over GF(2) and GF(MOD) and U with isolated vertices).
    """
    rng = random.Random(2002)

    # 3A: Verify deterministic all-ones acyclicity of M4(J(b,a)) over BOTH GF(2) and GF(MOD)
    det_j_checks = 0
    for a in [1, 2, 3, 4]:
        b = 4 * a + 1
        J = make_J(b, a)
        N2, _, G2, _, N2c, N2a = relations_qfree4(J)
        assert sum(sum(r) for r in G2) == 0 and sum(sum(r) for r in N2a) == 0
        for p in (2, MOD):
            res = compute_complex_invariants(N2, J, J, J, transpose(N2c), N2c, N2, J, mod=p)
            assert res["ker1"] == 0 and res["ker2"] == 0 and res["h1"] == 0
            det_j_checks += 1

    # 3B: Verify exact F_t functoriality on diverse base graphs U (prime, non-prime, isolated vertices, relabeled)
    U_list = [
        ("J(5,1)", make_J(5, 1), [1, 2, 4]),
        ("J(9,2)", make_J(9, 2), [1, 3]),
        ("DelJ(9,2)_c1", make_cycle_deleted_J(9, 2, 1, seed=5), [1, 2]),
        ("AltC6(1,2)_std", make_alt_c6(1, 2), [1, 4, 8]),
        ("AltC6(1,2)_unmark8", make_alt_c6(1, 2, [0, 1, 2, 3, 4, 5, 8, 7, 6]), [8]),
        ("C6+3iso [9v]", make_pad_isolated(make_circulant(6, [1]), 3), [1, 2, 8]),
        ("J(5,1)+4iso [9v]", make_pad_isolated(make_J(5, 1), 4), [1, 8]),
    ]
    ft_checks = 0
    for name, U, ts in U_list:
        assert check_oriented_qfree4(U) and is_eulerian(U)
        b = len(U)
        N2_U, H2_U, G2_U, _, N2c_U, N2a_U = relations_qfree4(U)
        n2a_U = sum(sum(r) for r in N2a_U)
        g_U = sum(sum(r) for r in G2_U) // 2
        E_U = 4 * sum(sum(r) for r in U) - b * (b - 1)
        Ug_U = [[rng.randint(1, MOD - 1) if N2_U[i][j] else 0 for j in range(b)] for i in range(b)]
        Vg_U = [[rng.randint(1, MOD - 1) if U[i][j] else 0 for j in range(b)] for i in range(b)]
        m4_U = compute_complex_invariants(N2_U, U, U, U, transpose(N2c_U), N2c_U, Ug_U, Vg_U)
        c21_U = compute_complex_invariants(N2_U, U, U, U, transpose(N2_U), N2_U, Ug_U, Vg_U)
        c12_U = compute_complex_invariants(U, U, U, N2_U, N2_U, N2_U, Vg_U, Vg_U)
        assert E_U == c21_U["ker1"] + c21_U["ker2"] - c21_U["h1"] - 2 * g_U
        assert E_U == m4_U["ker1"] + m4_U["ker2"] - m4_U["h1"] - 2 * n2a_U - 2 * g_U

        H2_ref = None
        for t in ts:
            F = make_Ft(U, t)
            n = len(F)
            assert check_oriented_qfree4(F) and is_eulerian(F)
            if t == b - 1:
                assert is_prime_digraph(F), f"F_{t}({name}) must be prime!"
            N2_F, H2_F, G2_F, _, N2c_F, N2a_F = relations_qfree4(F)
            if H2_ref is None:
                H2_ref = H2_F
            else:
                assert H2_F == H2_ref, "H_2(F_t(U)) must be invariant in t!"
            g_F = sum(sum(r) for r in G2_F) // 2
            n2a_F = sum(sum(r) for r in N2a_F)
            E_F = 4 * sum(sum(r) for r in F) - n * (n - 1)
            assert g_F == g_U
            assert n2a_F == n2a_U + 5 * t
            assert E_F == E_U - 20 * t

            # Generic matrices on F_t(U)
            Ug_F = [[rng.randint(1, MOD - 1) if N2_F[i][j] else 0 for j in range(n)] for i in range(n)]
            Vg_F = [[rng.randint(1, MOD - 1) if F[i][j] else 0 for j in range(n)] for i in range(n)]
            m4_F = compute_complex_invariants(N2_F, F, F, F, transpose(N2c_F), N2c_F, Ug_F, Vg_F)
            c21_F = compute_complex_invariants(N2_F, F, F, F, transpose(N2_F), N2_F, Ug_F, Vg_F)
            c12_F = compute_complex_invariants(F, F, F, N2_F, N2_F, N2_F, Vg_F, Vg_F)

            # Exact M4 direct-sum functoriality
            assert m4_F["ker1"] == m4_U["ker1"]
            assert m4_F["ker2"] == m4_U["ker2"]
            assert m4_F["h1"] == m4_U["h1"] + 10 * t
            # Exact excess formulas
            assert E_F == c21_F["ker1"] + c21_F["ker2"] - c21_F["h1"] - 2 * g_F
            assert E_F == m4_F["ker1"] + m4_F["ker2"] - m4_F["h1"] - 2 * n2a_F - 2 * g_F
            # Kernel monotonicity under C21 and C12 (3A-C1c)
            assert c21_F["ker1"] <= c21_U["ker1"]
            assert c12_F["ker1"] <= c12_U["ker1"]
            assert c12_F["ker1"] == 0
            ft_checks += 1

    # 3C: Also verify C21, M4, C12 (shared 3A-C1c = 0) on wider Eulerian QFree(4) suite
    extra_graphs = [
        ("J(5,1)[J(5,1)]", make_J5_sub(make_J(5, 1))),
        ("D_{2,1}", make_DLr(2, 1)),
        ("D_{3,1}", make_DLr(3, 1)),
        ("Reg6Class(4,5)", make_regular_6class(4, 5)),
        ("DelJ(13,3)_c1", make_cycle_deleted_J(13, 3, 1, seed=114)),
        ("DelJ(17,4)_c1", make_cycle_deleted_J(17, 4, 1, seed=118)),
        ("C_11^{1,2}", make_circulant(11, [1, 2])),
        ("C_14^{1,2,3}", make_circulant(14, [1, 2, 3])),
        ("Rand5C_13v", make_random_eulerian_5cyc(13, 6, 1)),
        ("Rand5C_17v", make_random_eulerian_5cyc(17, 10, 2)),
        ("Rand5C_21v", make_random_eulerian_5cyc(21, 14, 3)),
        ("RepairLift(C6)", make_hole_repaired_lift(make_circulant(6, [1]), k_min=5)[0]),
    ]
    extra_checks = 0
    for name, A in extra_graphs:
        assert check_oriented_qfree4(A) and is_eulerian(A), f"{name} invalid"
        n = len(A)
        N2, _, G2, _, N2c, N2a = relations_qfree4(A)
        m = sum(sum(r) for r in A)
        g = sum(sum(r) for r in G2) // 2
        n2a = sum(sum(r) for r in N2a)
        E = 4 * m - n * (n - 1)
        Ug = [[rng.randint(1, MOD - 1) if N2[i][j] else 0 for j in range(n)] for i in range(n)]
        Vg = [[rng.randint(1, MOD - 1) if A[i][j] else 0 for j in range(n)] for i in range(n)]
        c21 = compute_complex_invariants(N2, A, A, A, transpose(N2), N2, Ug, Vg)
        m4 = compute_complex_invariants(N2, A, A, A, transpose(N2c), N2c, Ug, Vg)
        c12_sh = compute_complex_invariants(A, A, A, N2, N2, N2, Vg, Vg)
        assert E == c21["ker1"] + c21["ker2"] - c21["h1"] - 2 * g
        assert E == m4["ker1"] + m4["ker2"] - m4["h1"] - 2 * n2a - 2 * g
        assert c12_sh["ker1"] == 0, f"3A-C1c counterexample found on {name}!"
        extra_checks += 1

    return det_j_checks, ft_checks, extra_checks


def verify_theorem4_acyclic_neighborhood_hall():
    """
    Verify Theorem 4 (Acyclic-Neighborhood / FAS-Deficit Hall Bound on R_V^{(1)}):
    Check exact Hall deficit <= min_pi max_{u in O_i} (b_pi(u) + d_i^+ - d_u^+)_+
    on arbitrary C_3-free / QFree(4) digraphs, and verify full Hall injectivity + 4m <= n(n-1)-2g
    on out-regular acyclic-out-neighborhood QFree(4) digraphs (including non-circulants!).
    """
    rng = random.Random(4004)
    # Build several out-regular acyclic-out-neighborhood QFree(4) digraphs:
    # 1) J(4d+1, d) for d=1..4
    # 2) C_5[T_2] (non-Eulerian? Wait: T_2 is NOT regular, so C_5[I_r] IS regular and acyclic O_i!)
    # 3) C_6[I_r] and C_7[I_r], plus non-Eulerian out-regular QFree(4) with acyclic O_i!
    # 4) C_5 with internal transitive-tournament-free DAGs, plus irregular QFree(4) graphs for the FAS bound!
    def make_blowup_I(base, r):
        s = len(base)
        n = s * r
        A = [[0] * n for _ in range(n)]
        for i in range(s):
            for j in range(s):
                if base[i][j]:
                    for a in range(r):
                        for b in range(r):
                            A[i * r + a][j * r + b] = 1
        return A

    # Construct a non-Eulerian 2-out-regular QFree(4) graph with acyclic O_i:
    # Take C_6 (0..5) and add 0->2? Wait 0->1->2 + 0->2 is a TT, check QFree(4):
    # On 8 vertices: C_8 plus chords i -> (i+2)%8 for i=0..3 only? No, make out-degree 2 everywhere:
    # Better: take J(9, 2), redirect 0->1? No, just blow up a non-Eulerian 2-out-regular QFree(4):
    # On 10 vertices: vertices 0..9, out-neighbors of i are {(i+1)%10, (i+2)%10} except vertex 0 uses {1, 3} -> acyclic O_i, non-Eulerian!
    A_ne = [[0] * 10 for _ in range(10)]
    for i in range(10):
        if i == 0:
            A_ne[0][1] = A_ne[0][3] = 1
        else:
            A_ne[i][(i + 1) % 10] = 1
            A_ne[i][(i + 2) % 10] = 1
    assert check_oriented_qfree4(A_ne) and not is_eulerian(A_ne)

    # Non-Eulerian 3-out-regular QFree(4) with acyclic O_i on 14 vertices:
    A_ne14 = [[0] * 14 for _ in range(14)]
    for i in range(14):
        if i == 0:
            for s in (1, 2, 4):
                A_ne14[0][s] = 1
        else:
            for s in (1, 2, 3):
                A_ne14[i][(i + s) % 14] = 1
    assert check_oriented_qfree4(A_ne14) and not is_eulerian(A_ne14)

    acyc_outreg = [
        ("J(5,1)", make_J(5, 1)),
        ("J(9,2)", make_J(9, 2)),
        ("J(13,3)", make_J(13, 3)),
        ("C_5[I_2]", make_blowup_I(make_J(5, 1), 2)),
        ("C_6[I_2]", make_blowup_I(make_circulant(6, [1]), 2)),
        ("NonEul_2out_10v", A_ne),
        ("NonEul_3out_14v", A_ne14),
    ]
    outreg_checks = 0
    for name, A in acyc_outreg:
        n = len(A)
        assert check_oriented_qfree4(A)
        degs = [sum(A[i]) for i in range(n)]
        assert len(set(degs)) == 1
        # Verify every D[O_i] is acyclic (via Kahn topological sort)
        N2, _, G2, _, _, _ = relations_qfree4(A)
        for i in range(n):
            Oi = [j for j in range(n) if A[i][j]]
            indeg = {u: sum(A[v][u] for v in Oi) for u in Oi}
            q = [u for u in Oi if indeg[u] == 0]
            order = []
            while q:
                u = q.pop()
                order.append(u)
                for w in Oi:
                    if A[u][w]:
                        indeg[w] -= 1
                        if indeg[w] == 0:
                            q.append(w)
            assert len(order) == len(Oi), f"{name} O_{i} not acyclic!"
            # Verify Hall condition on every subset S subseteq O_i (|O_i| <= 3)
            if len(Oi) <= 8:
                for mask in range(1, 1 << len(Oi)):
                    S = [Oi[b] for b in range(len(Oi)) if (mask >> b) & 1]
                    nbrs = {w for w in range(n) if N2[i][w] and any(A[u][w] for u in S)}
                    assert len(nbrs) >= len(S)
        m = sum(degs)
        g = sum(sum(r) for r in G2) // 2
        assert 4 * m <= n * (n - 1) - 2 * g
        # Also verify R_V^{(1)} is generically injective and H^0(C12) == 0
        Vg = [[rng.randint(1, MOD - 1) if A[i][j] else 0 for j in range(n)] for i in range(n)]
        Ug = [[rng.randint(1, MOD - 1) if N2[i][j] else 0 for j in range(n)] for i in range(n)]
        c21 = compute_complex_invariants(N2, A, A, A, transpose(N2), N2, Ug, Vg)
        c12 = compute_complex_invariants(A, A, A, N2, N2, N2, Vg, Vg)
        assert c21["r1"] == m and c21["ker1"] == 0 and c12["ker1"] == 0
        outreg_checks += 1

    # Verify the general FAS-deficit inequality on irregular & cyclic-O_i graphs:
    general_graphs = [
        make_DLr(2, 1),
        make_regular_6class(4, 5),
        make_J5_sub(make_J(5, 1)),
        make_cycle_deleted_J(13, 3, 1, seed=114),
        make_random_eulerian_5cyc(13, 6, 1),
        make_random_eulerian_5cyc(17, 10, 2),
    ]
    vertex_bound_checks = 0
    for A in general_graphs:
        n = len(A)
        N2, _, _, _, _, _ = relations_qfree4(A)
        degs = [sum(A[i]) for i in range(n)]
        for i in range(n):
            Oi = [j for j in range(n) if A[i][j]]
            if len(Oi) > 8:
                continue
            # Exact Hall deficit at vertex i
            exact_def = 0
            for mask in range(1, 1 << len(Oi)):
                S = [Oi[b] for b in range(len(Oi)) if (mask >> b) & 1]
                nbrs = {w for w in range(n) if N2[i][w] and any(A[u][w] for u in S)}
                exact_def = max(exact_def, len(S) - len(nbrs))
            # Check bound holds for several linear orderings pi of O_i (arbitrary orderings!)
            for trial in range(5):
                pi = Oi[:]
                rng.shuffle(pi)
                rhs = 0
                for idx, u in enumerate(pi):
                    b_u = sum(1 for a in range(idx) if A[u][pi[a]])
                    rhs = max(rhs, max(0, b_u + degs[i] - degs[u]))
                assert exact_def <= rhs
                vertex_bound_checks += 1

    return outreg_checks, vertex_bound_checks


def verify_theorem5_and_6_bochner_and_weighted_hodge():
    """
    Verify Theorem 5 (Per-Arc N_2-Triangle Identity & Global Bochner Trace Formula for Delta_0)
    and Theorem 6 (Weighted Simplicial Hodge-Tournament Orthogonality & Dual-Tournament Reversal).
    """
    rng = random.Random(5006)
    graphs = [
        ("J(5,1)", make_J(5, 1)),
        ("J(9,2)", make_J(9, 2)),
        ("J(13,3)", make_J(13, 3)),
        ("F_1(J(5,1))", make_Ft(make_J(5, 1), 1)),
        ("F_2(J(5,1))", make_Ft(make_J(5, 1), 2)),
        ("J5[J5]", make_J5_sub(make_J(5, 1))),
        ("D_{2,1}", make_DLr(2, 1)),
        ("Reg6Class(4,5)", make_regular_6class(4, 5)),
        ("DelJ(13,3)_c1", make_cycle_deleted_J(13, 3, 1, seed=114)),
        ("C_11^{1,2}", make_circulant(11, [1, 2])),
        ("C_14^{1,2,3}", make_circulant(14, [1, 2, 3])),
        ("Rand5C_13v", make_random_eulerian_5cyc(13, 6, 1)),
        ("Rand5C_17v", make_random_eulerian_5cyc(17, 10, 2)),
    ]
    # Also include a non-Eulerian QFree(4) graph for the per-arc identity & non-Eulerian weighted Hodge
    A_ne = [[0] * 10 for _ in range(10)]
    for i in range(10):
        if i == 0:
            A_ne[0][1] = A_ne[0][3] = 1
        else:
            A_ne[i][(i + 1) % 10] = A_ne[i][(i + 2) % 10] = 1
    graphs.append(("NonEul_2out_10v", A_ne))

    arc_checks = 0
    graph_checks = 0
    for name, A in graphs:
        n = len(A)
        N2, H2, G2, _, _, _ = relations_qfree4(A)
        # 1) Theorem 5: per-arc exact N2-triangle identity
        tr_D0 = 0
        for i in range(n):
            for j in range(n):
                if not A[i][j]:
                    continue
                lhs = sum(1 for r in range(n) if N2[j][r] and N2[r][i])
                h2m_i = sum(H2[r][i] for r in range(n))
                h2m_j = sum(H2[r][j] for r in range(n))
                t1 = sum(1 for r in range(n) if A[i][r] and H2[r][j])
                t2 = sum(1 for r in range(n) if N2[i][r] and H2[r][j])
                t3 = sum(1 for r in range(n) if G2[i][r] and H2[r][j])
                t4 = sum(1 for r in range(n) if N2[r][i] and G2[j][r])
                rhs = 1 + h2m_i - h2m_j + t1 + t2 + t3 - t4
                assert lhs == rhs, f"Per-arc identity failed on {name} at ({i},{j})"
                right_c = sum(1 for s in range(n) if A[j][s] and N2[i][s])
                tr_D0 += lhs + right_c
                arc_checks += 1

        # Global Bochner trace formula on Eulerian graphs
        if is_eulerian(A):
            m = sum(sum(r) for r in A)
            sum_d2 = sum(sum(A[i]) ** 2 for i in range(n))
            L1 = sum(A[v][i] * A[v][j] * N2[i][j] for v in range(n) for i in range(n) for j in range(n))
            L2 = sum(A[i][j] * N2[i][w] * H2[w][j] for i in range(n) for j in range(n) for w in range(n))
            hole_corr = sum(
                A[i][j] * G2[i][r] * H2[r][j] - A[i][j] * N2[r][i] * G2[j][r]
                for i in range(n) for j in range(n) for r in range(n)
            )
            assert tr_D0 == m + sum_d2 + L1 + L2 + hole_corr

        # 2) Theorem 6: Weighted Simplicial Hodge + Dual-Tournament Reversal
        T = [[H2[i][j] for j in range(n)] for i in range(n)]
        for i in range(n):
            for j in range(i + 1, n):
                if not T[i][j] and not T[j][i]:
                    T[i][j] = 1
        # Dual tournament T' = (T \ A) u A^T
        Tprime = [[(1 if ((T[i][j] and not A[i][j]) or A[j][i]) else 0) for j in range(n)] for i in range(n)]
        # Verify T' is a tournament
        for i in range(n):
            assert Tprime[i][i] == 0
            for j in range(i + 1, n):
                assert Tprime[i][j] + Tprime[j][i] == 1

        SA = [[A[i][j] - A[j][i] for j in range(n)] for i in range(n)]
        ST = [[T[i][j] - T[j][i] for j in range(n)] for i in range(n)]
        STp = [[Tprime[i][j] - Tprime[j][i] for j in range(n)] for i in range(n)]
        for i in range(n):
            for j in range(n):
                assert STp[i][j] == ST[i][j] - 2 * SA[i][j]

        # Test general rational weights x (and uniform weights when Eulerian)
        weight_vecs = [[Fraction(rng.randint(1, 4), 7) for _ in range(n)]]
        if is_eulerian(A):
            weight_vecs.append([Fraction(1, n) for _ in range(n)])
        for x in weight_vecs:
            Xsum = sum(x)
            curl2 = Fraction(0)
            cross = Fraction(0)
            c1_w = Fraction(0)
            t110_w = Fraction(0)
            t001_w = Fraction(0)
            c3_T = Fraction(0)
            c3_Tp = Fraction(0)
            for u in range(n):
                for v in range(u + 1, n):
                    for w in range(v + 1, n):
                        w3 = x[u] * x[v] * x[w]
                        dA = SA[u][v] + SA[v][w] + SA[w][u]
                        dT = ST[u][v] + ST[v][w] + ST[w][u]
                        dTp = STp[u][v] + STp[v][w] + STp[w][u]
                        curl2 += w3 * dA * dA
                        cross += w3 * dA * (dT - dA)
                        if abs(dT) == 3:
                            c3_T += w3
                            assert abs(dA) <= 1
                            if abs(dA) == 1:
                                c1_w += w3
                        else:
                            # Transitive in T: sign(dT) == +1 or -1
                            # dA * (dT - dA) == -2 iff (T_110 or T_001)
                            # Identify exact T_110 and T_001:
                            degs = [(T[a][b] + T[a][c], a) for a, b, c in ((u, v, w), (v, u, w), (w, u, v))]
                            degs.sort(reverse=True)
                            p0, p1, p2 = degs[0][1], degs[1][1], degs[2][1]
                            if A[p0][p1] and A[p1][p2] and not A[p0][p2]:
                                t110_w += w3
                            elif (not A[p0][p1]) and (not A[p1][p2]) and A[p0][p2]:
                                t001_w += w3
                        if abs(dTp) == 3:
                            c3_Tp += w3
            div2 = Fraction(0)
            div_cross = Fraction(0)
            is_x_eul = True
            for v in range(n):
                sAv = sum(SA[v][u] * x[u] for u in range(n))
                sTv = sum(ST[v][u] * x[u] for u in range(n))
                if sAv != 0:
                    is_x_eul = False
                div2 += x[v] * sAv * sAv
                div_cross += x[v] * sAv * (sTv - sAv)
            edge_norm = sum(x[u] * x[v] * (SA[u][v] ** 2) for u in range(n) for v in range(u + 1, n))
            assert curl2 + div2 == Xsum * edge_norm
            assert cross + div_cross == 0
            assert cross == 2 * (c1_w - t110_w - t001_w)
            if is_x_eul:
                assert c1_w == t110_w + t001_w
                assert c3_Tp == c3_T
        graph_checks += 1
    return graph_checks, arc_checks


def verify_theorem7_resolvent_and_pi4():
    """
    Verify Theorem 7:
    - B_{H_2} = I + 2 H_2 invertible, rk(S_H) >= n - 1 - rk(G_2),
    - Exact quadratic hole law a_H(a_H - 1) = z_R^T G_2 z_R (and a_H = 1, z_R = z_L for odd g=0),
    - Exact resolvent bridge 1 - 1^T B_4^{-1} 1 = (1 - a_H) + 2 z_L^T (A - N_2) q,
    - Exact nearly-regular perturbation identity 1 - 1^T B_4^{-1} 1 = E(D)/n^2 - (16/n^2) eps^T B_4^{-1} eps,
    - Exact symmetric/skew Pi_4 coupling-cone split.
    """
    graphs = [
        ("J(5,1)", make_J(5, 1)),
        ("J(9,2)", make_J(9, 2)),
        ("J(13,3)", make_J(13, 3)),
        ("F_1(J(5,1))", make_Ft(make_J(5, 1), 1)),
        ("F_2(J(5,1))", make_Ft(make_J(5, 1), 2)),
        ("DelJ(9,2)_c1", make_cycle_deleted_J(9, 2, 1, seed=5)),
        ("DelJ(13,3)_c1", make_cycle_deleted_J(13, 3, 1, seed=114)),
        ("DelJ(17,4)_c1", make_cycle_deleted_J(17, 4, 1, seed=118)),
        ("AltC6(1,2)", make_alt_c6(1, 2)),
        ("D_{2,1}", make_DLr(2, 1)),
        ("C_11^{1,2}", make_circulant(11, [1, 2])),
        ("C_14^{1,2,3}", make_circulant(14, [1, 2, 3])),
        ("Rand5C_13v", make_random_eulerian_5cyc(13, 6, 1)),
        ("Rand5C_17v", make_random_eulerian_5cyc(17, 10, 2)),
    ]
    checked = 0
    pi4_checked = 0
    for name, A in graphs:
        n = len(A)
        N2, H2, G2, _, _, _ = relations_qfree4(A)
        SH = [[H2[i][j] - H2[j][i] for j in range(n)] for i in range(n)]
        SA = [[A[i][j] - A[j][i] for j in range(n)] for i in range(n)]
        RA = [[A[i][j] + A[j][i] for j in range(n)] for i in range(n)]
        RN = [[N2[i][j] + N2[j][i] for j in range(n)] for i in range(n)]

        # Rank bound on S_H
        rk_SH = gf_dense_rank(SH, mod=MOD)
        rk_G2 = gf_dense_rank(G2, mod=MOD)
        assert rk_SH >= n - 1 - rk_G2

        # Exact rational inverses B4 = I + 4A, BH = I + 2 H2
        B4 = [[(1 if i == j else 0) + 4 * A[i][j] for j in range(n)] for i in range(n)]
        BH = [[(1 if i == j else 0) + 2 * H2[i][j] for j in range(n)] for i in range(n)]
        B4_inv = exact_inv_Q(B4)
        BH_inv = exact_inv_Q(BH)
        assert B4_inv is not None and BH_inv is not None

        q = [sum(B4_inv[i][j] for j in range(n)) for i in range(n)]
        x = [sum(B4_inv[j][i] for j in range(n)) for i in range(n)]
        zR = [sum(BH_inv[i][j] for j in range(n)) for i in range(n)]
        zL = [sum(BH_inv[j][i] for j in range(n)) for i in range(n)]
        P = sum(q)
        aH = sum(zR)
        assert P == sum(x) and aH == sum(zL)

        # Quadratic hole law
        zRGzR = sum(zR[i] * G2[i][j] * zR[j] for i in range(n) for j in range(n))
        assert aH * (aH - 1) == zRGzR
        g = sum(sum(r) for r in G2) // 2
        if g == 0 and n % 2 == 1:
            assert aH == 1 and zR == zL
            for i in range(n):
                assert sum(SH[i][j] * zR[j] for j in range(n)) == 0

        # Resolvent bridge
        zL_AN_q = sum(zL[i] * (A[i][j] - N2[i][j]) * q[j] for i in range(n) for j in range(n))
        assert (1 - P) == (1 - aH) + 2 * zL_AN_q

        # Nearly-regular perturbation identity (valid for every Eulerian graph with r_v = 1 + 4 d_v - n)
        if is_eulerian(A):
            m = sum(sum(r) for r in A)
            E = 4 * m - n * (n - 1)
            r_vec = [Fraction(1 + 4 * sum(A[i]) - n) for i in range(n)]
            r_Binv_r = sum(r_vec[i] * B4_inv[i][j] * r_vec[j] for i in range(n) for j in range(n))
            assert (1 - P) == Fraction(E, n * n) - r_Binv_r / Fraction(n * n)

        # Symmetric/Skew Pi_4 coupling-cone split whenever P != 1
        if P != 1:
            delta = (Fraction(1) - P) / P
            Pi4 = [[delta * B4_inv[i][j] + (q[i] * x[j]) / P for j in range(n)] for i in range(n)]
            # Check Pi4^T (R_A - R_N - G_2) Pi4 == (delta / 2) (Pi4 + Pi4^T)
            M4 = [[RA[i][j] - RN[i][j] - G2[i][j] for j in range(n)] for i in range(n)]
            # Compute Pi4^T M4 Pi4 and Pi4^T SA Pi4
            M4_Pi = [[sum(M4[i][k] * Pi4[k][j] for k in range(n)) for j in range(n)] for i in range(n)]
            SA_Pi = [[sum(SA[i][k] * Pi4[k][j] for k in range(n)) for j in range(n)] for i in range(n)]
            for i in range(n):
                for j in range(n):
                    lhs_sym = sum(Pi4[k][i] * M4_Pi[k][j] for k in range(n))
                    rhs_sym = (delta / 2) * (Pi4[i][j] + Pi4[j][i])
                    assert lhs_sym == rhs_sym, f"Sym Pi4 congruence failed on {name}"
                    lhs_skew = sum(Pi4[k][i] * SA_Pi[k][j] for k in range(n))
                    rhs_skew = -(delta / 4) * (Pi4[i][j] - Pi4[j][i])
                    assert lhs_skew == rhs_skew, f"Skew Pi4 congruence failed on {name}"
            pi4_checked += 1
        checked += 1
    return checked, pi4_checked


def verify_theorem8_connectivity_and_satd():
    """
    Verify Theorem 8:
    - Part A: Universal gap connectivity on 150 maximal SC (non-Eulerian, non-prime) QFree(4) graphs,
    - Part B: Sharp 4-line min-degree lemma delta^+(H) <= (k - 2) / 3 across all generated graphs,
    - Part C: Linear vertex-connectivity of D and N_2(D) u N_2(D)^T + exact 1D SatD_{N_2} commutator kernel.
    """
    rng = random.Random(8008)
    # Part A + Part B: 150 strongly connected maximal QFree(4) graphs (non-Eulerian, non-prime allowed)
    sc_checks = 0
    for n in [5, 7, 9, 11, 13]:
        for _ in range(30):
            A = [[0] * n for _ in range(n)]
            for i in range(n):
                A[i][(i + 1) % n] = 1
            pairs = [(i, j) for i in range(n) for j in range(n) if i != j and not A[i][j] and not A[j][i]]
            rng.shuffle(pairs)
            for u, v in pairs:
                if A[v][u]:
                    continue
                A[u][v] = 1
                if not check_oriented_qfree4(A):
                    A[u][v] = 0
            assert is_strongly_connected(A)
            # Part B check
            d_min = min(sum(A[i]) for i in range(n))
            assert 3 * d_min <= n - 2
            # Part A check: gap graph G is connected
            G = [[1 if (i != j and not A[i][j] and not A[j][i]) else 0 for j in range(n)] for i in range(n)]
            assert undirected_components(G) == 1
            sc_checks += 1

    # Part C: Verify N_2-connectivity, vertex-deletion connectivity, & exact 1D SatD_{N_2} kernel
    satd_graphs = [
        ("J(13,3)", make_J(13, 3), 0),
        ("J(17,4)", make_J(17, 4), 0),
        ("F_1(J(5,1)) [25v]", make_Ft(make_J(5, 1), 1), 0),
        ("F_2(J(5,1)) [25v]", make_Ft(make_J(5, 1), 2), 0),
        ("F_1(J(9,2)) [45v]", make_Ft(make_J(9, 2), 1), 0),
        ("DelJ(17,4)_c1 [17v]", make_cycle_deleted_J(17, 4, 1, seed=118), 4),
    ]
    satd_checks = 0
    for name, A, c_ub in satd_graphs:
        n = len(A)
        N2, _, G2, _, _, _ = relations_qfree4(A)
        d0 = min(min(sum(A[i]) for i in range(n)), min(sum(A[j][i] for j in range(n)) for i in range(n)))
        dmax = max(max(sum(A[i]) for i in range(n)), max(sum(A[j][i] for j in range(n)) for i in range(n)))
        g = sum(sum(r) for r in G2) // 2
        # Check strong connectivity after deleting random subsets of size < ceil((6*d0 - n + 4)/5)
        k_strong_lb = (6 * d0 - n + 4 + 4) // 5  # ceil((6*d0 - n + 4)/5)
        if k_strong_lb >= 2:
            for _ in range(15):
                del_set = set(rng.sample(range(n), k_strong_lb - 1))
                keep = [v for v in range(n) if v not in del_set]
                subA = [[A[u][v] for v in keep] for u in keep]
                assert is_strongly_connected(subA)
        # Check N_2 connectedness & exact SatD_{N_2} commutator kernel dimension == 1
        assert undirected_components(N2) == 1
        # Test exact SatD_{N_2}(E) = pi_{N_2}(V[E,V] + [E,V]V) = pi_{N_2}([E, V^2]) for generic V in A
        V = [[rng.randint(1, MOD - 1) if A[i][j] else 0 for j in range(n)] for i in range(n)]
        V2 = [[sum(V[i][k] * V[k][j] for k in range(n)) % MOD for j in range(n)] for i in range(n)]
        # Linear map E = diag(e_0, ..., e_{n-1}) -> (e_i - e_j) * V2[i][j] for (i, j) in N2
        rows = []
        for i in range(n):
            for j in range(n):
                if N2[i][j]:
                    c = V2[i][j] % MOD
                    if c:
                        rows.append({i: c, j: (-c) % MOD})
        rk = gf_rank(rows, mod=MOD)
        assert n - rk == 1, f"SatD_{{N_2}} kernel dim != 1 on {name}: got {n - rk}"
        satd_checks += 1
    return sc_checks, satd_checks


def main():
    t1_incl, t1_cohom = verify_theorem1_allq_girth_partition()
    t3_det, t3_ft, t2_extra = verify_theorem2_and_3_cohomology_and_Ft_functoriality()
    t4_outreg, t4_vtx = verify_theorem4_acyclic_neighborhood_hall()
    t56_g, t56_a = verify_theorem5_and_6_bochner_and_weighted_hodge()
    t7_g, t7_pi = verify_theorem7_resolvent_and_pi4()
    t8_sc, t8_satd = verify_theorem8_connectivity_and_satd()

    print("=========================================================================")
    print("DATG Extension #1 Verifier (verify_ext1.py) — ALL CHECKS PASSED (EXIT=0)")
    print("=========================================================================")
    print(f"Theorem 1 (All-q Girth-Partition Complex, q=3..6) : {t1_incl} inclusions, {t1_cohom} exact complexes")
    print(f"Theorem 2 (Exact QFree(4) Excess & 3A-C1c=H^0)   : {t2_extra} extra Eulerian graphs (0 3A-C1c defects)")
    print(f"Theorem 3 (F_t Direct-Sum Functoriality & GF(2)) : {t3_det} det J(b,a) checks, {t3_ft} F_t lifts")
    print(f"Theorem 4 (Acyclic-Nbhd & FAS-Deficit Hall Bound): {t4_outreg} out-reg closures, {t4_vtx} vertex FAS checks")
    print(f"Theorems 5 & 6 (Bochner Trace & Weighted Hodge)  : {t56_g} graphs, {t56_a} per-arc N_2-triangle identities")
    print(f"Theorem 7 (B_4/B_{{H_2}} Resolvent & Sym/Skew Pi_4): {t7_g} exact Q resolvents, {t7_pi} Pi_4 splits")
    print(f"Theorem 8 (Gap/N_2 Connectivity & SatD_{{N_2}}=1)  : {t8_sc} SC QFree(4) graphs, {t8_satd} linear-conn/SatD checks")


if __name__ == "__main__":
    main()
