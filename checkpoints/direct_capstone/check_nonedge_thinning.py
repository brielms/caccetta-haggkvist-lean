"""Exact rational verification for DirectCH/NonedgeThinning.lean & DirectCH/CriticalBCCT.lean.

Checks (using pure exact `fractions.Fraction` arithmetic, zero floating-point):
1. Exact rational primal thinning certificates `0 <= W <= E` certifying `M_W >= 0`
   (i.e. `HasNonedgeThinning q D`, equivalently `gamma*(D) <= 1 / (q*(q - 2))`) on:
   - C_4 (q=3), C_5 (q=4), C_6 (q=5) with W = E
   - T_5 (q=3, 4, 5) with W = 0
   - C_7(1,2) (q=3) with W = E
   - C_8(1,2) (q=3) with W = (1/2) E_{+-3} + E_4 (where W = E fails!)
   - C_4[C_4] (n=16, q=3) and the non-PSD hybrid C_4[1,1,1,C_8(1,2)] (n=11, q=3)
2. Exact all-q girth preservation of BCCT `R^+(G, H)` on test extensions.
3. Exact saturation check `|N^+(S) cap N^-(u)| >= |S|` for ALL u and ALL S subset E(u)
   on C_4, C_7(1,2), and C_10(1,2,3) (contrasting with `exists_nonSaturation_cut_q3`).
4. Exact mixed-neighborhood `M1` check (`d^-(v) + d^{++}(v) >= 2 d^+(v)`) on controls
   and on the 5-vertex Q1 counterexample `[16, 1, 2, 5, 8]`.
"""

from fractions import Fraction


def is_psd_exact(M):
    """Exact symmetric PSD check via pivoted Gaussian / Bunch-Kaufman-style elimination over Q."""
    n = len(M)
    A = [[Fraction(M[i][j]) for j in range(n)] for i in range(n)]
    for i in range(n):
        for j in range(n):
            assert A[i][j] == A[j][i], f"Not symmetric at ({i},{j})"
    active = list(range(n))
    while active:
        # Check diagonal signs first
        for i in active:
            if A[i][i] < 0:
                return False
        # Pick largest positive diagonal pivot
        piv = None
        for i in active:
            if A[i][i] > 0:
                piv = i
                break
        if piv is None:
            # All remaining diagonals are 0: PSD iff all remaining off-diagonals are 0
            for i in active:
                for j in active:
                    if A[i][j] != 0:
                        return False
            return True
        d = A[piv][piv]
        active.remove(piv)
        for i in active:
            ai = A[i][piv]
            if ai == 0:
                continue
            for j in active:
                A[i][j] -= ai * A[piv][j] / d
    return True


def circulant(n, steps):
    A = [[0] * n for _ in range(n)]
    for i in range(n):
        for s in steps:
            A[i][(i + s) % n] = 1
    return A


def transitive_tournament(n):
    return [[1 if i < j else 0 for j in range(n)] for i in range(n)]


def subst_graph(A0, W0, x0, H, WH):
    """Modular substitution D0[x0 <- H] with primal weight copying W."""
    n0 = len(A0)
    m = len(H)
    idx_out = [u for u in range(n0) if u != x0]
    n = len(idx_out) + m
    A = [[0] * n for _ in range(n)]
    W = [[Fraction(0)] * n for _ in range(n)]
    for a, u in enumerate(idx_out):
        for b, v in enumerate(idx_out):
            A[a][b] = A0[u][v]
            W[a][b] = W0[u][v]
        for j in range(m):
            A[a][len(idx_out) + j] = A0[u][x0]
            A[len(idx_out) + j][a] = A0[x0][u]
            W[a][len(idx_out) + j] = W0[u][x0]
            W[len(idx_out) + j][a] = W0[x0][u]
    for i in range(m):
        for j in range(m):
            A[len(idx_out) + i][len(idx_out) + j] = H[i][j]
            W[len(idx_out) + i][len(idx_out) + j] = WH[i][j]
    return A, W


def nonedge_matrix(A):
    n = len(A)
    return [[Fraction(1) if (i != j and A[i][j] == 0 and A[j][i] == 0) else Fraction(0)
             for j in range(n)] for i in range(n)]


def check_thinning(name, q, A, W):
    n = len(A)
    E = nonedge_matrix(A)
    for i in range(n):
        for j in range(n):
            assert W[i][j] == W[j][i], f"{name}: W not symmetric"
            assert Fraction(0) <= W[i][j] <= E[i][j], f"{name}: W out of [0, E] at ({i},{j})"
    rho = Fraction(q * (q - 2))
    # Build (n+1) x (n+1) block matrix for rho*(sum (t - (Ax)_i)^2 - t^2) + x^T W x
    M = [[Fraction(0)] * (n + 1) for _ in range(n + 1)]
    for i in range(n):
        for j in range(n):
            ata = sum(A[k][i] * A[k][j] for k in range(n))
            M[i][j] = rho * ata + W[i][j]
    for j in range(n):
        col_sum = sum(A[k][j] for k in range(n))
        M[j][n] = -rho * col_sum
        M[n][j] = -rho * col_sum
    M[n][n] = rho * (n - 1)
    assert is_psd_exact(M), f"{name}: M_W is NOT PSD!"
    print(f"[PASS] HasNonedgeThinning q={q} on {name} (n={n})")


def shortest_cycle(A):
    n = len(A)
    best = n + 1
    for s in range(n):
        dist = [-1] * n
        q = []
        for v in range(n):
            if A[s][v]:
                dist[v] = 1
                q.append(v)
        head = 0
        while head < len(q):
            u = q[head]
            head += 1
            if u == s:
                best = min(best, dist[u])
                break
            for v in range(n):
                if A[u][v] and dist[v] == -1:
                    dist[v] = dist[u] + 1
                    q.append(v)
    return best


def residual_plus(G, H):
    n = len(G)
    R = []
    for v in range(n):
        in_closed = [u for u in range(n) if u == v or G[u][v]]
        rv = {x for x in range(n) if all(x == u or H[u][x] for u in in_closed)}
        R.append(rv)
    RP = [[0] * n for _ in range(n)]
    for u in range(n):
        plus = set(R[u])
        for x in R[u]:
            for y in range(n):
                if G[x][y]:
                    plus.add(y)
        for v in plus:
            if v != u:
                RP[u][v] = 1
    return RP


def check_tight_circulant_saturation(r):
    n = 3 * r + 1
    A = circulant(n, list(range(1, r + 1)))
    # Check w(N^+(S) cap N^-(0)) >= w(S) for EVERY S subset E(0) (by symmetry, all u identical)
    non_nb = [x for x in range(1, n) if A[0][x] == 0 and A[x][0] == 0]
    in_nb = {x for x in range(n) if A[x][0] == 1}
    assert len(non_nb) == r
    for mask in range(1, 1 << len(non_nb)):
        S = [non_nb[i] for i in range(len(non_nb)) if (mask >> i) & 1]
        hit = {z for x in S for z in in_nb if A[x][z]}
        assert len(hit) >= len(S), f"C_{n} failed saturation on S={S}"
    print(f"[PASS] Tight circulant C_{n}(1..{r}) is saturated: |N^+(S) cap N^-(u)| >= |S| for all {2**r - 1} nonempty S")


def check_m1(name, A):
    n = len(A)
    best = -10**9
    for v in range(n):
        out_v = {j for j in range(n) if A[v][j]}
        in_v = {j for j in range(n) if A[j][v]}
        n2_v = {z for u in out_v for z in range(n) if A[u][z] and z != v and z not in out_v}
        margin = len(in_v) + len(n2_v) - 2 * len(out_v)
        best = max(best, margin)
    assert best >= 0, f"{name}: M1 failed (best={best})"
    print(f"[PASS] M1 mixed-neighborhood bound on {name} (n={n}, max margin={best})")


def main():
    # 1. Exact rational primal thinning checks
    C4 = circulant(4, [1])
    check_thinning("C_4", 3, C4, nonedge_matrix(C4))
    C5 = circulant(5, [1])
    check_thinning("C_5", 4, C5, nonedge_matrix(C5))
    C6 = circulant(6, [1])
    check_thinning("C_6", 5, C6, nonedge_matrix(C6))

    T5 = transitive_tournament(5)
    zero5 = [[Fraction(0)] * 5 for _ in range(5)]
    for q in (3, 4, 5):
        check_thinning(f"T_5", q, T5, zero5)

    C7 = circulant(7, [1, 2])
    check_thinning("C_7(1,2)", 3, C7, nonedge_matrix(C7))

    C8 = circulant(8, [1, 2])
    W_C8 = [[Fraction(0)] * 8 for _ in range(8)]
    for i in range(8):
        W_C8[i][(i + 3) % 8] = Fraction(1, 2)
        W_C8[i][(i + 5) % 8] = Fraction(1, 2)
        W_C8[i][(i + 4) % 8] = Fraction(1)
    check_thinning("C_8(1,2)", 3, C8, W_C8)

    # Modular substitutions: C_4[C_4] (iterated) and non-PSD hybrid C_4[1,1,1,C_8(1,2)]
    A_sub, W_sub = subst_graph(C4, nonedge_matrix(C4), 0, C4, nonedge_matrix(C4))
    for _ in range(3):
        A_sub, W_sub = subst_graph(A_sub, W_sub, 0, C4, nonedge_matrix(C4))
    check_thinning("C_4[C_4]", 3, A_sub, W_sub)

    A_hyb, W_hyb = subst_graph(C4, nonedge_matrix(C4), 0, C8, W_C8)
    check_thinning("C_4[1,1,1,C_8(1,2)]", 3, A_hyb, W_hyb)

    # 2. All-q girth preservation of R^+(G, H)
    for name, q, H in [("C_4", 3, C4), ("C_7(1,2)", 3, C7), ("C_8(1,2)", 3, C8), ("C_5", 4, C5)]:
        G = [[H[i][j] if not (i == 0 and j == 1) else 0 for j in range(len(H))] for i in range(len(H))]
        RP = residual_plus(G, H)
        g_rp = shortest_cycle(RP)
        assert g_rp > q, f"R^+ broke {q}-freeness on {name}: girth={g_rp}"
        print(f"[PASS] R^+(G, H) preserves {q}-freeness on {name} (girth={g_rp})")

    # 3. Tight circulant saturation separation
    for r in (1, 2, 3):
        check_tight_circulant_saturation(r)

    # 4. Mixed-neighborhood M1 check (including the 5-vertex Q1 counterexample)
    q1_masks = [16, 1, 2, 5, 8]
    Q1 = [[(q1_masks[i] >> j) & 1 for j in range(5)] for i in range(5)]
    for name, A in [("C_4", C4), ("C_7(1,2)", C7), ("C_8(1,2)", C8), ("Q1_ce_n5", Q1)]:
        check_m1(name, A)

    print("ALL_CHECKS_PASSED")


if __name__ == "__main__":
    main()
