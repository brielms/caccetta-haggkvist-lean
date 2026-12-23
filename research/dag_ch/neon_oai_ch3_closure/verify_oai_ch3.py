"""Exact standalone verification script for neon_oai_ch3_closure/report.md.

Zero external file I/O, zero third-party dependencies, zero floating-point rank fallbacks.
All linear algebra and optimization assertions use exact rational (Fraction) or prime-field
arithmetic (verified over two independent primes 1_000_000_007 and 1_000_000_009).
"""

from collections import deque
from fractions import Fraction as Q
from math import gcd
from random import Random

PRIMES = (1_000_000_007, 1_000_000_009)

# Exact adjacency matrices copied verbatim from gpu_attack2_sat_rigidity/attack2_p4_checkpoint.json
PRIME_FIXTURES = {
    "prime_0": (
        "000000110010", "001100001001", "100000001010", "001011001001",
        "100001010010", "101000010010", "010100000100", "010000100100",
        "100010000010", "010100000001", "000000110100", "101011001000",
    ),
    "prime_1": (
        "000000110", "001110000", "100000001", "001011001", "100001000",
        "101000010", "010100000", "010000100", "100010010",
    ),
    "prime_2": (
        "0010100011", "0011000100", "0001110000", "0000010100", "0001011001",
        "0000001100", "0100000100", "1000000000", "0111011000", "0101011010",
    ),
    "prime_3": (
        "000000001111", "000001010001", "000010110000", "000001110000",
        "000100110000", "001000010000", "010000010000", "100000000000",
        "011111100001", "011111101000", "001111100100", "001111000010",
    ),
    "prime_4": (
        "01101000", "00110000", "00011100", "00000101",
        "00010110", "00000011", "01000001", "10000000",
    ),
    "prime_5": (
        "0101000100", "0011100000", "0001100010", "0000110000", "0000010010",
        "0000001101", "1110000000", "0110000001", "1000010001", "0100001000",
    ),
    "prime_6": (
        "00010011", "00110100", "10010000", "00001000",
        "00000101", "10100000", "01010000", "01000010",
    ),
}


def rows_to_arcs(rows):
    n = len(rows)
    return n, sorted((i, j) for i in range(n) for j in range(n) if rows[i][j] == "1")


def cyc_arcs(n, steps):
    return sorted((i, (i + d) % n) for i in range(n) for d in steps)


def sub_arcs(outer_arcs, blocks):
    verts = [(i, j) for i, (sz, _) in enumerate(blocks) for j in range(sz)]
    outer = set(outer_arcs)
    blk_sets = [set(b) for _, b in blocks]
    return sorted(
        (u, v)
        for u, (i, j) in enumerate(verts)
        for v, (k, t) in enumerate(verts)
        if (i, k) in outer or (i == k and (j, t) in blk_sets[i])
    )


def build_fixtures():
    fx = {}
    for name, rows in PRIME_FIXTURES.items():
        fx[name] = rows_to_arcs(rows)
    for k in (1, 2, 3):
        n = 3 * k + 1
        fx[f"C_{n}"] = (n, cyc_arcs(n, range(1, k + 1)))
    fx["Sat14"] = (
        14,
        sub_arcs(
            cyc_arcs(4, [1]),
            [(1, []), (4, cyc_arcs(4, [1])), (1, []), (8, cyc_arcs(8, [1, 3]))],
        ),
    )
    fx["D_15"] = (15, cyc_arcs(15, [1, 2, 4, 8]))
    fx["disc6"] = (
        6,
        sorted(
            [
                (0, 2), (1, 0), (1, 4), (1, 5), (2, 3), (3, 1),
                (3, 4), (4, 0), (5, 0), (5, 2), (5, 4),
            ]
        ),
    )
    return fx


def graph_sets(n, arcs):
    A = set(arcs)
    G = {
        (i, j)
        for i in range(n)
        for j in range(n)
        if i != j and (i, j) not in A and (j, i) not in A
    }
    out_n = [{j for j in range(n) if (i, j) in A} for i in range(n)]
    in_n = [{i for i in range(n) if (i, j) in A} for j in range(n)]
    gap_n = [{j for j in range(n) if (i, j) in G} for i in range(n)]
    return A, G, out_n, in_n, gap_n


def is_prime_digraph(n, A):
    for x in range(n):
        for y in range(x + 1, n):
            mod = {x, y}
            changed = True
            while changed and len(mod) < n:
                changed = False
                for z in range(n):
                    if z in mod:
                        continue
                    rel = {((u, z) in A, (z, u) in A) for u in mod}
                    if len(rel) > 1:
                        mod.add(z)
                        changed = True
            if len(mod) < n:
                return False
    return True


def check_structural_invariants(name, n, arcs, expect_prime=False, expect_c4=True):
    A, G, out_n, in_n, gap_n = graph_sets(n, arcs)
    # Oriented and C3-free
    for i, j in A:
        assert i != j and (j, i) not in A
        for k in out_n[j]:
            assert (k, i) not in A, f"{name} has triangle {(i, j, k)}"
    # Saturated
    for i, j in G:
        assert out_n[i] & in_n[j], f"{name} gap {(i, j)} lacks 2-path"
    # Strongly connected
    for s in range(n):
        vis = {s}
        q = deque([s])
        while q:
            u = q.popleft()
            for v in out_n[u]:
                if v not in vis:
                    vis.add(v)
                    q.append(v)
        assert len(vis) == n, f"{name} not strongly connected"
    # Every arc on a C4 (holds on all minimal/prime/circulant/Sat14 fixtures; disc6 has 3 non-C4 arcs)
    if expect_c4:
        for u, v in A:
            assert any((v, w) in A and (w, z) in A and (z, u) in A for w in out_n[v] for z in in_n[u])
    if expect_prime:
        assert is_prime_digraph(n, A), f"{name} not prime"
        for x in range(n):
            for y in range(n):
                if x != y:
                    assert not (out_n[x] <= out_n[y]), f"{name} has O({x}) <= O({y})"
                    assert not (in_n[x] <= in_n[y]), f"{name} has I({x}) <= I({y})"


# ---------- Exact linear algebra over F_p and Q ----------

def sparse_rref_rank_and_null(rows, ncols, mod=None):
    """Exact Gaussian elimination over F_mod (if mod is int) or Q (if mod is None)."""
    pivots = {}
    for row in sorted(rows, key=len):
        r = {k: (v % mod if mod else Q(v)) for k, v in row.items() if (v % mod if mod else v) != 0}
        while r:
            j = min(r)
            x = r[j]
            if j not in pivots:
                inv = pow(x, -1, mod) if mod else Q(1) / x
                pivots[j] = {k: (v * inv % mod if mod else v * inv) for k, v in r.items()}
                break
            b = pivots[j]
            for k, v in b.items():
                w = (r.get(k, 0) - x * v) % mod if mod else (r.get(k, Q(0)) - x * v)
                if w:
                    r[k] = w
                else:
                    r.pop(k, None)
    for j in sorted(pivots, reverse=True):
        r = dict(pivots[j])
        for k in sorted(k for k in r if k > j and k in pivots):
            x = r[k]
            for l, v in pivots[k].items():
                w = (r.get(l, 0) - x * v) % mod if mod else (r.get(l, Q(0)) - x * v)
                if w:
                    r[l] = w
                else:
                    r.pop(l, None)
        pivots[j] = r
    free = [j for j in range(ncols) if j not in pivots]
    basis = []
    for f in free:
        vec = {f: (1 if mod else Q(1))}
        for j, r in pivots.items():
            if f in r:
                vec[j] = (-r[f]) % mod if mod else -r[f]
        basis.append(vec)
    # Self-certify M * vec == 0 for every basis vector
    for vec in basis:
        for row in rows:
            s = sum(val * vec.get(c, 0 if mod else Q(0)) for c, val in row.items())
            if mod:
                assert s % mod == 0
            else:
                assert s == 0
    return len(pivots), basis


def solve_linear_Q(M, rhs):
    n = len(M)
    A = [[Q(M[i][j]) for j in range(n)] + [Q(rhs[i])] for i in range(n)]
    for col in range(n):
        piv = next((r for r in range(col, n) if A[r][col] != 0), None)
        if piv is None:
            return None
        A[col], A[piv] = A[piv], A[col]
        pv = A[col][col]
        A[col] = [v / pv for v in A[col]]
        for r in range(n):
            if r != col and A[r][col] != 0:
                f = A[r][col]
                A[r] = [A[r][c] - f * A[col][c] for c in range(n + 1)]
    return [A[i][n] for i in range(n)]


def invert_matrix_Q(M):
    n = len(M)
    A = [[Q(M[i][j]) for j in range(n)] + [Q(1 if i == j else 0) for j in range(n)] for i in range(n)]
    for col in range(n):
        piv = next(r for r in range(col, n) if A[r][col] != 0)
        A[col], A[piv] = A[piv], A[col]
        pv = A[col][col]
        A[col] = [v / pv for v in A[col]]
        for r in range(n):
            if r != col and A[r][col] != 0:
                f = A[r][col]
                A[r] = [A[r][c] - f * A[col][c] for c in range(2 * n)]
    return [row[n:] for row in A]


# ---------- Exact max-flow / weighted bipartite cover & DM core ----------

def max_flow_ek(N, S_id, T_id, edges):
    cap = [{} for _ in range(N)]
    for u, v, c in edges:
        cap[u][v] = cap[u].get(v, 0) + c
        cap[v].setdefault(u, 0)
    flow = 0
    while True:
        par = [-1] * N
        par[S_id] = S_id
        q = deque([S_id])
        while q and par[T_id] == -1:
            u = q.popleft()
            for v, c in cap[u].items():
                if c > 0 and par[v] == -1:
                    par[v] = u
                    q.append(v)
        if par[T_id] == -1:
            break
        aug = None
        v = T_id
        while v != S_id:
            u = par[v]
            c = cap[u][v]
            aug = c if aug is None or c < aug else aug
            v = u
        v = T_id
        while v != S_id:
            u = par[v]
            cap[u][v] -= aug
            cap[v][u] += aug
            v = u
        flow += aug
    vis = [False] * N
    vis[S_id] = True
    q = deque([S_id])
    while q:
        u = q.popleft()
        for v, c in cap[u].items():
            if c > 0 and not vis[v]:
                vis[v] = True
                q.append(v)
    return flow, vis


def dm_surplus_core(L, R, adj, wl, wr):
    """Unique inclusion-minimal maximizer S <= L of wl(S) - wr(N(S))."""
    if not L:
        return set(), Q(0)
    den = 1
    for u in L:
        den = den // gcd(den, wl[u].denominator) * wl[u].denominator
    for v in R:
        den = den // gcd(den, wr[v].denominator) * wr[v].denominator
    nL, nR = len(L), len(R)
    S_id, T_id, N = 0, 1 + nL + nR, 2 + nL + nR
    INF = sum(int(wl[u] * den) for u in L) + 10
    edges = []
    for i, u in enumerate(L):
        edges.append((S_id, 1 + i, int(wl[u] * den)))
    R_idx = {v: 1 + nL + j for j, v in enumerate(R)}
    for i, u in enumerate(L):
        for v in adj[u]:
            if v in R_idx:
                edges.append((1 + i, R_idx[v], INF))
    for j, v in enumerate(R):
        edges.append((1 + nL + j, T_id, int(wr[v] * den)))
    flow, vis = max_flow_ek(N, S_id, T_id, edges)
    S_core = {L[i] for i in range(nL) if vis[1 + i]}
    nbrs = {v for u in S_core for v in adj[u] if v in R_idx}
    val = sum((wl[u] for u in S_core), Q(0)) - sum((wr[v] for v in nbrs), Q(0))
    assert val == sum((wl[u] for u in L), Q(0)) - Q(flow, den)
    return S_core, val


def iterated_dm_core(n, arcs, a, b):
    A, G, out_n, in_n, gap_n = graph_sets(n, arcs)
    C = set(A)
    while True:
        C_out, C_in = set(), set()
        for i in range(n):
            Li = [j for j in out_n[i] if (i, j) in C]
            Si, _ = dm_surplus_core(Li, list(gap_n[i]), {j: out_n[j] & gap_n[i] for j in Li}, b, a)
            for j in Si:
                C_out.add((i, j))
        for j in range(n):
            Lj = [i for i in in_n[j] if (i, j) in C]
            Wj, _ = dm_surplus_core(Lj, list(gap_n[j]), {i: in_n[i] & gap_n[j] for i in Lj}, a, b)
            for i in Wj:
                C_in.add((i, j))
        C_new = C_out & C_in
        if C_new == C:
            return C
        C = C_new


def weighted_augmented_pruning_min_cover(n, arcs, a, b, c, d):
    """Exact minimum weighted vertex cover of the augmented bipartite graph for R=A^T, C=A.
    Left vertices: R (p, j) wt a_p*b_j, Z_R (i, j) wt c_i*b_j.
    Right vertices: C (i, s) wt c_i*d_s, Z_L (i, j) wt c_i*b_j.
    Returns exact integer minimum cover cost and corner budget sum_Z c_i*b_j + sum_H a_p*d_s.
    """
    A, G, out_n, in_n, _ = graph_sets(n, arcs)
    R_list = sorted((p, j) for j, p in A)  # (p, j) in A^T <=> j -> p
    C_list = sorted(A)                     # (i, s) in A
    Z_list = sorted(G)                     # saturated: Z = H = G
    H_list = Z_list

    nR, nC, nZ = len(R_list), len(C_list), len(Z_list)
    R_idx = {x: 1 + k for k, x in enumerate(R_list)}
    ZR_idx = {x: 1 + nR + k for k, x in enumerate(Z_list)}
    C_idx = {x: 1 + nR + nZ + k for k, x in enumerate(C_list)}
    ZL_idx = {x: 1 + nR + nZ + nC + k for k, x in enumerate(Z_list)}
    S_id = 0
    T_id = 1 + nR + nZ + nC + nZ
    N = T_id + 1

    edges = []
    INF = 1
    for p, j in R_list:
        w = a[p] * b[j]
        edges.append((S_id, R_idx[(p, j)], w))
        INF += w
    for i, j in Z_list:
        w = c[i] * b[j]
        edges.append((S_id, ZR_idx[(i, j)], w))
        edges.append((ZL_idx[(i, j)], T_id, w))
        INF += 2 * w
    for i, s in C_list:
        w = c[i] * d[s]
        edges.append((C_idx[(i, s)], T_id, w))
        INF += w

    # Left incidences: (p, j) in R -> (i, j)_L in Z_L when p -> i
    for p, j in R_list:
        u = R_idx[(p, j)]
        for i in out_n[p]:
            if (i, j) in ZL_idx:
                edges.append((u, ZL_idx[(i, j)], INF))
    # Right incidences: (i, j)_R in Z_R -> (i, s) in C when s -> j
    for i, s in C_list:
        v = C_idx[(i, s)]
        for j in out_n[s]:
            if (i, j) in ZR_idx:
                edges.append((ZR_idx[(i, j)], v, INF))
    # Conflict edges: (p, j) in R -> (i, s) in C when p -> i and s -> j
    for p, j in R_list:
        u = R_idx[(p, j)]
        for i in out_n[p]:
            for s in out_n[i]:
                if (s, j) in A:
                    edges.append((u, C_idx[(i, s)], INF))

    nu, _ = max_flow_ek(N, S_id, T_id, edges)
    budget = sum(c[i] * b[j] for i, j in Z_list) + sum(a[p] * d[s] for p, s in H_list)
    return nu, budget


# ---------- Section 1: Verify Lever 1 (Theorem 1 & Theorem 2) ----------

def verify_lever1(fx):
    print("=== [1] LEVER 1: 4-Vector Weighted Pruning (Thm 1) & Asymptotic Ratio Bound (Thm 2) ===")
    # 1a. Exact 4-vector weighted cover <= budget across non-uniform integer vectors (a, b, c, d)
    rng = Random(2026)
    checks = 0
    for name in ("C_4", "disc6", "C_7", "prime_2"):
        n, arcs = fx[name]
        for trial in range(4):
            a = [rng.randint(1, 5) for _ in range(n)]
            b = [rng.randint(1, 5) for _ in range(n)]
            c = [rng.randint(1, 5) for _ in range(n)]
            d = [rng.randint(1, 5) for _ in range(n)]
            nu, budget = weighted_augmented_pruning_min_cover(n, arcs, a, b, c, d)
            assert nu <= budget, f"4VP failed on {name}: {nu} > {budget}"
            checks += 1
    print(f"  [PASS] 4-Vector Weighted Pruning exact min-cover <= budget on {checks}/{checks} non-uniform (a,b,c,d) trials.")

    # 1b. Verify exact lambda-cloning ratio bound g - rho >= (m - g) / mu on saturated m > g fixtures without dominated arcs
    for name in ("prime_2", "prime_3"):
        n, arcs = fx[name]
        A, G, out_n, in_n, gap_n = graph_sets(n, arcs)
        m, g = len(A), len(G)
        assert m > g
        # No dominated arcs
        for u, v in A:
            assert not (out_n[v] <= out_n[u])
        # Compute exact rho = sum_v (d^+(v) - a_v) and mu = max_{v, S!=empty} |S| / |G_v cap O(S)|
        rho = 0
        mu = Q(0)
        ones = [Q(1)] * n
        for v in range(n):
            Lv = sorted(out_n[v])
            _, av = dm_surplus_core(Lv, list(gap_n[v]), {u: out_n[u] & gap_n[v] for u in Lv}, ones, ones)
            rho += len(Lv) - int(av)
            # Enumerate all nonempty S <= O_v (max degree <= 7, so <= 127 subsets)
            for mask in range(1, 1 << len(Lv)):
                S = [Lv[k] for k in range(len(Lv)) if (mask >> k) & 1]
                img = set()
                for u in S:
                    img |= out_n[u] & gap_n[v]
                ratio = Q(len(S), len(img))
                if ratio > mu:
                    mu = ratio
        e_tot = g - rho
        lb = Q(m - g) / mu
        assert e_tot >= lb, f"Ratio bound failed on {name}: {e_tot} < {lb}"
        print(f"  [PASS] {name:7s}: m={m:2d}, g={g:2d}, rho={rho:2d}, E_tot=g-rho={e_tot:2d} >= (m-g)/mu = {float(lb):.4f} (mu={mu})")


# ---------- Section 2: Verify Lever 2 (Theorem 3: Half-Codomain Kernel Theorem) ----------

def build_operators(n, arcs, a_int, b_int, mod, seed):
    """Build exact sparse matrices for L_U, R_V, L_tilde_U, R_tilde_V, S_{U,V}, J_{U,V}."""
    A, G, out_n, in_n, _ = graph_sets(n, arcs)
    A_list = sorted(A)
    G_list = sorted(G)
    AT_list = sorted((j, i) for i, j in A)

    # Column offsets for Mat_{a,b}(A)
    offA, dimA = {}, 0
    for i, j in A_list:
        offA[(i, j)] = dimA
        dimA += a_int[i] * b_int[j]
    # Offsets for Mat_{b,b}(G) [codomain of L_U] and Mat_{a,a}(G) [codomain of R_V]
    offG_bb, dimG_bb = {}, 0
    offG_aa, dimG_aa = {}, 0
    for i, j in G_list:
        offG_bb[(i, j)] = dimG_bb
        dimG_bb += b_int[i] * b_int[j]
        offG_aa[(i, j)] = dimG_aa
        dimG_aa += a_int[i] * a_int[j]
    # Offsets for Mat_{b,a}(A^T) [codomain of S]
    offAT, dimAT = {}, 0
    for j, i in AT_list:
        offAT[(j, i)] = dimAT
        dimAT += b_int[j] * a_int[i]

    rng = Random(seed)
    def rval():
        return rng.randrange(1, mod) if mod else Q(rng.randint(1, 97))

    # U_{r,i} of size b[r] x a[i], V_{j,c} of size b[j] x a[c]
    U = {e: [[rval() for _ in range(a_int[e[1]])] for _ in range(b_int[e[0]])] for e in A_list}
    V = {e: [[rval() for _ in range(a_int[e[1]])] for _ in range(b_int[e[0]])] for e in A_list}

    # L_U: Mat_{a,b}(A) -> Mat_{b,b}(G), (U B)_{r,j}
    rows_LU = [{} for _ in range(dimG_bb)]
    for r, j in G_list:
        ks = [k for k in out_n[r] if (k, j) in A]
        base_row = offG_bb[(r, j)]
        bj = b_int[j]
        for ri in range(b_int[r]):
            for beta in range(bj):
                row = rows_LU[base_row + ri * bj + beta]
                for k in ks:
                    uk = U[(r, k)][ri]
                    oc = offA[(k, j)]
                    for alpha in range(a_int[k]):
                        row[oc + alpha * bj + beta] = uk[alpha]

    # R_V: Mat_{a,b}(A) -> Mat_{a,a}(G), (B V)_{i,c}
    rows_RV = [{} for _ in range(dimG_aa)]
    for i, c in G_list:
        ks = [k for k in out_n[i] if (k, c) in A]
        base_row = offG_aa[(i, c)]
        ac = a_int[c]
        for alpha in range(a_int[i]):
            for gam in range(ac):
                row = rows_RV[base_row + alpha * ac + gam]
                for k in ks:
                    vk = V[(k, c)]
                    oc = offA[(i, k)]
                    bk = b_int[k]
                    for beta in range(bk):
                        row[oc + alpha * bk + beta] = vk[beta][gam]

    # L_tilde_U: Mat_{a,a}(G) -> Mat_{b,a}(A^T), (U Z)_{j,i} for (j,i) in A^T
    rows_LtU = [{} for _ in range(dimAT)]
    for j, i in AT_list:
        ks = [k for k in out_n[j] if (k, i) in G]
        base_row = offAT[(j, i)]
        ai = a_int[i]
        for beta in range(b_int[j]):
            for alpha in range(ai):
                row = rows_LtU[base_row + beta * ai + alpha]
                for k in ks:
                    uk = U[(j, k)][beta]
                    oc = offG_aa[(k, i)]
                    for gam in range(a_int[k]):
                        row[oc + gam * ai + alpha] = uk[gam]

    # R_tilde_V: Mat_{b,b}(G) -> Mat_{b,a}(A^T), (Z V)_{j,i} for (j,i) in A^T
    rows_RtV = [{} for _ in range(dimAT)]
    for j, i in AT_list:
        ks = [k for k in in_n[i] if (j, k) in G]
        base_row = offAT[(j, i)]
        ai = a_int[i]
        for beta in range(b_int[j]):
            for alpha in range(ai):
                row = rows_RtV[base_row + beta * ai + alpha]
                for k in ks:
                    vk = V[(k, i)]
                    oc = offG_bb[(j, k)]
                    bk = b_int[k]
                    for gam in range(bk):
                        row[oc + beta * bk + gam] = vk[gam][alpha]

    # Direct sandwich S(B) = pi_{A^T}(U B V)
    rows_S = [{} for _ in range(dimAT)]
    for j, i in AT_list:
        base_row = offAT[(j, i)]
        ai = a_int[i]
        for beta in range(b_int[j]):
            for alpha in range(ai):
                row = rows_S[base_row + beta * ai + alpha]
                for p in out_n[j]:
                    ujp = U[(j, p)][beta]
                    for s in out_n[p]:
                        if (s, i) in A:
                            vsi = V[(s, i)]
                            oc = offA[(p, s)]
                            bs = b_int[s]
                            for ap in range(a_int[p]):
                                uval = ujp[ap]
                                for gs in range(bs):
                                    prod = uval * vsi[gs][alpha]
                                    idx = oc + ap * bs + gs
                                    val = (row.get(idx, 0) + prod) % mod if mod else (row.get(idx, Q(0)) + prod)
                                    if val:
                                        row[idx] = val
                                    else:
                                        row.pop(idx, None)

    return {
        "dimA": dimA, "dimG_bb": dimG_bb, "dimG_aa": dimG_aa, "dimAT": dimAT,
        "LU": rows_LU, "RV": rows_RV, "LtU": rows_LtU, "RtV": rows_RtV, "S": rows_S,
        "U": U, "V": V, "A_list": A_list, "G_list": G_list,
    }


def sparse_matmul(M1, M2, mod=None):
    out = []
    for r in M1:
        acc = {}
        for k, x in r.items():
            for c, y in M2[k].items():
                v = (acc.get(c, 0) + x * y) % mod if mod else (acc.get(c, Q(0)) + x * y)
                if v:
                    acc[c] = v
                else:
                    acc.pop(c, None)
        out.append(acc)
    return out


def verify_lever2_half_codomain(fx):
    print("\n=== [2] LEVER 2: Triangle-Free Half-Codomain Kernel Theorem (Thm 3) ===")
    # 2a. Entry-by-entry exact Q verification of double factorization RtV*LU == S == LtU*RV
    # and transpose identities LtU == (R_U)^T, RtV == (L_V)^T on unweighted AND weighted non-uniform (a, b)
    for name, a_int, b_int in (
        ("C_4", [1, 1, 1, 1], [1, 1, 1, 1]),
        ("C_4", [1, 2, 1, 3], [2, 1, 2, 1]),
        ("disc6", [1] * 6, [1] * 6),
        ("disc6", [1, 2, 1, 2, 1, 1], [2, 1, 1, 1, 2, 1]),
    ):
        n, arcs = fx[name]
        op = build_operators(n, arcs, a_int, b_int, mod=None, seed=132)
        p1 = sparse_matmul(op["RtV"], op["LU"], mod=None)
        p2 = sparse_matmul(op["LtU"], op["RV"], mod=None)
        assert p1 == op["S"] and p2 == op["S"], f"Double factorization mismatch on {name}"
        r1, _ = sparse_rref_rank_and_null(op["RV"], op["dimA"], mod=None)
        r2, _ = sparse_rref_rank_and_null(op["LtU"], op["dimG_aa"], mod=None)
        l1, _ = sparse_rref_rank_and_null(op["LU"], op["dimA"], mod=None)
        l2, _ = sparse_rref_rank_and_null(op["RtV"], op["dimG_bb"], mod=None)
        t, _ = sparse_rref_rank_and_null(op["S"], op["dimA"], mod=None)
        kap, _ = sparse_rref_rank_and_null(op["LU"] + op["RV"], op["dimA"], mod=None)
        assert r1 == r2 and l1 == l2
        assert 2 * r1 <= op["dimG_aa"] + t and 2 * l1 <= op["dimG_bb"] + t
        assert kap <= r1 + l1 - t and 2 * kap <= op["dimG_aa"] + op["dimG_bb"]
        print(
            f"  [PASS Q] {name:5s} a={a_int} b={b_int}: "
            f"dimA={op['dimA']:3d} (g_aa+g_bb)/2={(op['dimG_aa']+op['dimG_bb'])/2:.1f} | "
            f"r1={r1:2d} l1={l1:2d} t={t:2d} kap={kap:2d} kerK={op['dimA']-kap:2d}"
        )

    # 2b. Full 13-fixture unweighted exact rank table over BOTH independent primes
    print("  --- Full 13-fixture unweighted table (verified identically over F_{10^9+7} and F_{10^9+9}) ---")
    for name in (
        "C_4", "C_7", "C_10", "D_15", "Sat14", "disc6",
        "prime_0", "prime_1", "prime_2", "prime_3", "prime_4", "prime_5", "prime_6",
    ):
        n, arcs = fx[name]
        tuples = []
        for idx_p, mod in enumerate(PRIMES):
            op = build_operators(n, arcs, [1] * n, [1] * n, mod=mod, seed=310431 + 1000 * idx_p)
            assert sparse_matmul(op["RtV"], op["LU"], mod=mod) == op["S"]
            assert sparse_matmul(op["LtU"], op["RV"], mod=mod) == op["S"]
            rho, _ = sparse_rref_rank_and_null(op["RV"], op["dimA"], mod=mod)
            rhop, _ = sparse_rref_rank_and_null(op["LU"], op["dimA"], mod=mod)
            t, _ = sparse_rref_rank_and_null(op["S"], op["dimA"], mod=mod)
            kap, _ = sparse_rref_rank_and_null(op["LU"] + op["RV"], op["dimA"], mod=mod)
            # J = LU + RV
            rows_J = []
            for r1_d, r2_d in zip(op["LU"], op["RV"]):
                rj = dict(r1_d)
                for k, v in r2_d.items():
                    w = (rj.get(k, 0) + v) % mod
                    if w:
                        rj[k] = w
                    else:
                        rj.pop(k, None)
                rows_J.append(rj)
            rkJ, _ = sparse_rref_rank_and_null(rows_J, op["dimA"], mod=mod)
            tuples.append((op["dimA"], op["dimG_aa"], rho, rhop, t, kap, rkJ))
        assert tuples[0] == tuples[1], f"Prime mismatch on {name}: {tuples}"
        m, g, rho, rhop, t, kap, rkJ = tuples[0]
        assert kap <= rho + rhop - t <= g
        assert m - kap >= m - g
        nu, _ = weighted_augmented_pruning_min_cover(n, arcs, [1] * n, [1] * n, [1] * n, [1] * n)
        assert nu <= rho + kap <= 2 * rho + rhop - t <= rho + g
        print(
            f"  {name:8s} n={n:2d} m={m:2d} g={g:2d} | rho={rho:2d} rho'={rhop:2d} t={t:2d} "
            f"rho+rho'-t={rho+rhop-t:2d} kap={kap:2d} (kerK={m-kap:2d}) rkJ={rkJ:2d} | nu={nu:2d} <= rho+kap={rho+kap:2d} <= rho+g={rho+g:2d}"
        )

    # 2c. Exact 4-vertex non-TF control proving kappa = 4 = 2g > g over Q
    n_bad = 4
    arcs_bad = [(1, 0), (0, 2), (0, 3), (3, 1), (2, 3)]
    op_bad = build_operators(n_bad, arcs_bad, [1] * 4, [1] * 4, mod=None, seed=7)
    kap_bad, _ = sparse_rref_rank_and_null(op_bad["LU"] + op_bad["RV"], op_bad["dimA"], mod=None)
    assert op_bad["dimA"] == 5 and op_bad["dimG_aa"] == 2 and kap_bad == 4
    # Confirm double factorization FAILS because of directed triangle 1 -> 0 -> 3 -> 1
    assert sparse_matmul(op_bad["RtV"], op_bad["LU"], mod=None) != op_bad["S"]
    print(f"  [PASS Q] 4-vertex non-TF control (1->0->3->1): m=5, g=2, kappa={kap_bad} = 2g > g (proving C3-freeness is strictly necessary).")

    # 2d. Verify secondary diagonal 3-step commuting square on Mat(G): diag(U Z V) = diag(pi_{A^T}(U Z) V) = diag(U pi_{A^T}(Z V))
    n, arcs = fx["disc6"]
    A, G, out_n, in_n, _ = graph_sets(n, arcs)
    rng = Random(99)
    U = [[Q(rng.randint(1, 13)) if (i, j) in A else Q(0) for j in range(n)] for i in range(n)]
    V = [[Q(rng.randint(1, 13)) if (i, j) in A else Q(0) for j in range(n)] for i in range(n)]
    Z = [[Q(rng.randint(1, 13)) if (i, j) in G else Q(0) for j in range(n)] for i in range(n)]
    def mmQ(X, Y):
        return [[sum(X[i][k] * Y[k][j] for k in range(n)) for j in range(n)] for i in range(n)]
    UZ = mmQ(U, Z)
    ZV = mmQ(Z, V)
    piAT_UZ = [[UZ[i][j] if (j, i) in A else Q(0) for j in range(n)] for i in range(n)]
    piAT_ZV = [[ZV[i][j] if (j, i) in A else Q(0) for j in range(n)] for i in range(n)]
    d0 = [mmQ(UZ, V)[i][i] for i in range(n)]
    d1 = [mmQ(piAT_UZ, V)[i][i] for i in range(n)]
    d2 = [mmQ(U, piAT_ZV)[i][i] for i in range(n)]
    assert d0 == d1 == d2 and any(v != 0 for v in d0)
    print("  [PASS Q] Secondary Mat(G) diagonal square diag(U Z V) = diag(pi_{A^T}(U Z) V) = diag(U pi_{A^T}(Z V)) verified identically.")


# ---------- Section 3: Verify Theorem 4 (Iterated DM Core, MaxSupportKernel, 7/7 Prime Certificates) ----------

def verify_lever2_cores_and_certs(fx):
    print("\n=== [3] LEVER 2: Iterated DM Bi-Surplus Core, MaxSupportKernel, & 7/7 Prime Rational Certificates ===")
    # 3a. Verify support(ker K) <= C^(inf)(1,1) AND exact MaxSupportKernel orthogonality on disc6, prime_2, prime_3
    mod = PRIMES[0]
    for name in ("disc6", "prime_2", "prime_3"):
        n, arcs = fx[name]
        A, G, _, _, _ = graph_sets(n, arcs)
        A_list = sorted(A)
        G_list = sorted(G)
        op = build_operators(n, arcs, [1] * n, [1] * n, mod=mod, seed=310431)
        m, g = len(A_list), len(G_list)
        # Right kernel of K = [LU; RV]
        rkK, kerK = sparse_rref_rank_and_null(op["LU"] + op["RV"], m, mod=mod)
        # Support containment inside C^(inf)(1,1)
        Cinf = iterated_dm_core(n, arcs, [Q(1)] * n, [Q(1)] * n)
        supp_ker = {A_list[k] for vec in kerK for k in vec}
        assert supp_ker <= Cinf, f"Support outside C^(inf) on {name}"

        # Left kernel of K = nullspace of K^T (cols = 2g)
        rows_KT = [{} for _ in range(m)]
        for r_idx, row in enumerate(op["LU"] + op["RV"]):
            for c_idx, val in row.items():
                rows_KT[c_idx][r_idx] = val
        _, cokerK = sparse_rref_rank_and_null(rows_KT, 2 * g, mod=mod)
        assert len(cokerK) == 2 * g - rkK

        # Verify pi_{A^T}(B Y1^T) == 0 and pi_{A^T}(Y2^T B) == 0 for ALL basis pairs
        for bvec in kerK:
            Bmat = [[0] * n for _ in range(n)]
            for k, val in bvec.items():
                u, v = A_list[k]
                Bmat[u][v] = val
            for yvec in cokerK:
                Y1 = [[0] * n for _ in range(n)]
                Y2 = [[0] * n for _ in range(n)]
                for r_idx, val in yvec.items():
                    if r_idx < g:
                        u, v = G_list[r_idx]
                        Y1[u][v] = val
                    else:
                        u, v = G_list[r_idx - g]
                        Y2[u][v] = val
                for a, b in A_list:
                    # (B Y1^T)_{b, a} == 0 and (Y2^T B)_{b, a} == 0
                    s1 = sum(Bmat[b][j] * Y1[a][j] for j in range(n)) % mod
                    s2 = sum(Y2[i][b] * Bmat[i][a] for i in range(n)) % mod
                    assert s1 == 0 and s2 == 0, f"MaxSupportKernel orthogonality failed on {name}"

        # Also check J on prime_3 (where dim coker J = 1!)
        if name == "prime_3":
            rows_J = []
            for r1_d, r2_d in zip(op["LU"], op["RV"]):
                rj = dict(r1_d)
                for k, v in r2_d.items():
                    w = (rj.get(k, 0) + v) % mod
                    if w:
                        rj[k] = w
                    else:
                        rj.pop(k, None)
                rows_J.append(rj)
            rkJ, kerJ = sparse_rref_rank_and_null(rows_J, m, mod=mod)
            rows_JT = [{} for _ in range(m)]
            for r_idx, row in enumerate(rows_J):
                for c_idx, val in row.items():
                    rows_JT[c_idx][r_idx] = val
            _, cokerJ = sparse_rref_rank_and_null(rows_JT, g, mod=mod)
            assert len(cokerJ) == 1
            for bvec in kerJ:
                Bmat = [[0] * n for _ in range(n)]
                for k, val in bvec.items():
                    u, v = A_list[k]
                    Bmat[u][v] = val
                Ymat = [[0] * n for _ in range(n)]
                for r_idx, val in cokerJ[0].items():
                    u, v = G_list[r_idx]
                    Ymat[u][v] = val
                for a, b in A_list:
                    assert sum(Bmat[b][j] * Ymat[a][j] for j in range(n)) % mod == 0
                    assert sum(Ymat[i][b] * Bmat[i][a] for i in range(n)) % mod == 0
        print(
            f"  [PASS] {name:7s}: supp(ker K) ({len(supp_ker)} arcs) <= C^(inf) ({len(Cinf)} arcs); "
            f"MaxSupportKernel pi_{{A^T}}(B Y1^T)=pi_{{A^T}}(Y2^T B)=0 verified on all {len(kerK)}x{len(cokerK)} basis pairs."
        )

    # 3b. 7/7 Exact Rational delta < 0 certification on all top_sat_prime fixtures at t = 1
    print("  --- 7/7 Deterministic Exact Rational delta < 0 Certificates (Thm 3 + Thm 4 at t = 1) ---")
    for name in ("prime_0", "prime_1", "prime_2", "prime_3", "prime_4", "prime_5", "prime_6"):
        n, arcs = fx[name]
        A_set, G_set, out_n, in_n, gap_n = graph_sets(n, arcs)
        A = [[1 if (i, j) in A_set else 0 for j in range(n)] for i in range(n)]
        G = [[1 if (i, j) in G_set else 0 for j in range(n)] for i in range(n)]
        B = [[(1 if i == j else 0) + 3 * A[i][j] for j in range(n)] for i in range(n)]
        BT = [[B[j][i] for j in range(n)] for i in range(n)]
        vx = solve_linear_Q(B, [1] * n)
        vp = solve_linear_Q(BT, [1] * n)
        x = [v / sum(vx) for v in vx]
        p = [v / sum(vp) for v in vp]
        assert all(v > 0 for v in x) and all(v > 0 for v in p)
        delta = Q(1) / sum(vx) - 1
        B_quad = sum((p[i] - x[i]) ** 2 for i in range(n)) / 6
        pAx = sum(p[i] * A[i][j] * x[j] for i in range(n) for j in range(n))
        pGp = sum(p[i] * G[i][j] * p[j] for i in range(n) for j in range(n))
        xGx = sum(x[i] * G[i][j] * x[j] for i in range(n) for j in range(n))
        assert pAx - (pGp + xGx) / 2 == delta + B_quad

        C = iterated_dm_core(n, arcs, p, x)
        # Verify C is a matching (all tails distinct, all heads distinct) so closed-form k(p,x) is exact
        tails = [i for i, _ in C]
        heads = [j for _, j in C]
        assert len(tails) == len(set(tails)) and len(heads) == len(set(heads))
        k_exact = sum(
            (
                max(Q(0), p[i] - sum((x[r] for r in in_n[i] & gap_n[j]), Q(0)))
                * max(Q(0), x[j] - sum((p[c] for c in out_n[j] & gap_n[i]), Q(0)))
            )
            for i, j in C
        )
        cert_ub = k_exact - B_quad
        assert delta <= cert_ub < 0
        print(
            f"  [CERT Q] {name:7s}: |C^inf(p,x)|={len(C)} {sorted(C)} | "
            f"k(p,x)={float(k_exact):.6f} ({k_exact}) < ||p-x||^2/6={float(B_quad):.6f} ({B_quad}) "
            f"=> delta <= {float(cert_ub):+.6f} < 0 (true delta={float(delta):+.6f}, {delta})"
        )

    # 3c. Verify Coupling-Cone congruence Pi^T (A - G) Pi == (delta/3)(Pi + 2 Pi^T) identically over Q
    for name in ("prime_0", "prime_4"):
        n, arcs = fx[name]
        A_set, G_set, _, _, _ = graph_sets(n, arcs)
        A = [[Q(1) if (i, j) in A_set else Q(0) for j in range(n)] for i in range(n)]
        G = [[Q(1) if (i, j) in G_set else Q(0) for j in range(n)] for i in range(n)]
        K = [[Q(1 if i == j else 0) + 3 * A[i][j] - 1 for j in range(n)] for i in range(n)]
        H = invert_matrix_Q(K)
        delta = Q(1) / sum(H[i][j] for i in range(n) for j in range(n))
        Pi = [[delta * H[i][j] for j in range(n)] for i in range(n)]
        AmG = [[A[i][j] - G[i][j] for j in range(n)] for i in range(n)]
        # Compute Pi^T (A - G) Pi
        M1 = [[sum(AmG[i][k] * Pi[k][j] for k in range(n)) for j in range(n)] for i in range(n)]
        lhs = [[sum(Pi[k][i] * M1[k][j] for k in range(n)) for j in range(n)] for i in range(n)]
        rhs = [[delta * (Pi[i][j] + 2 * Pi[j][i]) / 3 for j in range(n)] for i in range(n)]
        assert lhs == rhs
    print("  [PASS Q] Coupling-Cone congruence Pi^T(A - G)Pi = (delta/3)(Pi + 2 Pi^T) verified identically on prime_0 and prime_4.")


# ---------- Section 4: Verify Lever 2 & Lever 3 Barriers ----------

def verify_barriers(fx):
    print("\n=== [4] EXACT BARRIERS: 4-Block k_join > B, Astra Thm 2 Transparency, & Lever 3 D_15 Collapse ===")
    # 4a. Legal 4-block cyclic graph with shortfalls eps = (0, 1/5, 1/5, 0): exact rational k_join > ||p-x||^2/6
    def eval_4blk(d_diag):
        M = [[(d_diag[i] if i == j else Q(0)) + (Q(3) if j == (i + 1) % 4 else Q(0)) for j in range(4)] for i in range(4)]
        MT = [[M[j][i] for j in range(4)] for i in range(4)]
        vx = solve_linear_Q(M, [1] * 4)
        vp = solve_linear_Q(MT, [1] * 4)
        x = [v / sum(vx) for v in vx]
        p = [v / sum(vp) for v in vp]
        delta = Q(1) / sum(vx) - 1
        k_join = sum(
            max(Q(0), p[i] - x[(i - 1) % 4]) * max(Q(0), x[(i + 1) % 4] - p[(i + 2) % 4])
            for i in range(4)
        )
        B4 = sum((p[i] - x[i]) ** 2 for i in range(4)) / 6
        return delta, k_join, B4

    delta_b, kj_b, B4_b = eval_4blk([Q(1), Q(4, 5), Q(4, 5), Q(1)])
    assert delta_b < 0 and kj_b > B4_b
    print(
        f"  [BARRIER Q] Legal 4-block eps=(0,1/5,1/5,0): delta={delta_b} ({float(delta_b):+.6f}), "
        f"k_join={kj_b} ({float(kj_b):.6f}) > ||p-x||^2/6={B4_b} ({float(B4_b):.6f}) [ratio={float(kj_b/B4_b):.4f}]"
    )

    # 4b. Astra Thm 2 compensator transparency: k_join == 0 identically
    for a in (Q(1, 10), Q(1, 100)):
        d_a, kj_a, B4_a = eval_4blk([Q(1) + a, Q(1) - a / 3, Q(1) - a / 3, Q(1) - a / 3])
        assert kj_a == 0 and d_a > 0
        print(f"  [PASS Q] Astra Thm 2 compensator (a={a}): delta={float(d_a):+.6f}, ||p-x||^2/6={float(B4_a):.6f}, k_join=0 identically.")

    # 4c. Lever 3: D_15 exact power identities, fixed point (Delta U A^T, Delta), and basic relation collapse
    n, arcs = fx["D_15"]
    A, G, _, _, _ = graph_sets(n, arcs)
    Delta = {(i, i) for i in range(n)}
    Omega = {(i, j) for i in range(n) for j in range(n)}
    AT = {(j, i) for i, j in A}
    def comp(R1, R2):
        adj = {}
        for i, j in R2:
            adj.setdefault(i, set()).add(j)
        return {(i, k) for i, j in R1 for k in adj.get(j, ())}
    A2 = comp(A, A)
    A3 = comp(A2, A)
    assert A2 == A | G and A3 == Omega - Delta

    # Check (P, Q) = (Delta U A^T, Delta) is an exact conflict-free fixed point of (Omega\R^2(Q), Omega\L^2(P))
    P = Delta | AT
    Q_set = Delta
    L2P = comp({(j, i) for i, j in A2}, P)
    R2Q = comp(Q_set, A2)
    R_cand = Omega - R2Q
    C_cand = Omega - L2P
    assert R_cand == P and C_cand == Q_set
    # Zero conflicts between R_cand and C_cand under (A, A)
    assert not any((p, i) in A and (s, j) in A for p, j in R_cand for i, s in C_cand)

    # Check all non-ordinary diagonal-compatible basic relation pairs collapse to R = C = Delta on D_15
    for label, r1, r2 in (
        ("(A U G, A)", A | G, A),
        ("(G, A)", G, A),
        ("(A U A^T, G)", A | AT, G),
    ):
        r1T = {(j, i) for i, j in r1}
        assert not (r1T & r2)
        assert not (comp(r1, r2) & Delta) and not (comp(r2, r1) & Delta)
        assert comp(r1, r2) == Omega - Delta and comp(r2, r1) == Omega - Delta
        print(f"  [BARRIER] D_15 basic relation pair {label:12s}: r1 o r2 = r2 o r1 = Omega \\ Delta => R = C = Delta.")
    print("  [BARRIER] D_15 unseeded (1,1) fixed point (Delta U A^T, Delta): R=P, C=Q, Z=H=empty verified.")


def main():
    fx = build_fixtures()
    for name, (n, arcs) in fx.items():
        check_structural_invariants(
            name, n, arcs,
            expect_prime=name.startswith("prime_"),
            expect_c4=(name != "disc6"),
        )
    print(f"Verified structural invariants on all {len(fx)} fixtures (including primality & inclusion-freeness on prime_0..6).\n")
    verify_lever1(fx)
    verify_lever2_half_codomain(fx)
    verify_lever2_cores_and_certs(fx)
    verify_barriers(fx)
    print("\nALL CHECKS PASSED (EXIT 0).")


if __name__ == "__main__":
    main()
