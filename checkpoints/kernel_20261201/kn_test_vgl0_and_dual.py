"""
1. Resolve the single remaining shape (6, 6, 1) of (SL_0) at (q=5, rho=5, t=3, d=2, n=14).
2. Check VGL_0 at (q=5, rho=5, n=15) [bound = 16] with symmetry breaking (layers by p).
3. Fast SA / local search for any counterexample to SCC Core at q=5 (n_K=14), q=6 (n_K=19), q=7 (n_K=26).
"""
import time
import random
from ortools.sat.python import cp_model


def solve_sl0_shape(q, rho, t, d, shape, time_limit=60.0):
    """Exact CP-SAT for (SL_0) with fixed layer sizes shape = (|L_1|, ..., |L_t|), |L_0|=1."""
    n = 1 + sum(shape)
    layers = [[0]]
    cur = 1
    for sz in shape:
        layers.append(list(range(cur, cur + sz)))
        cur += sz
    layer_of = {}
    for li, vs in enumerate(layers):
        for v in vs:
            layer_of[v] = li

    m = cp_model.CpModel()
    A = [[None] * n for _ in range(n)]
    for u in range(n):
        lu = layer_of[u]
        for v in range(n):
            if u == v:
                continue
            lv = layer_of[v]
            if lu == 0:
                A[u][v] = m.NewConstant(1 if lv == 1 else 0)
            elif lv == 0:
                # no back arc to root since t <= q-2 < q
                A[u][v] = m.NewConstant(0)
            elif lv > lu + 1:
                # BFS layer constraint: cannot jump forward by >= 2
                A[u][v] = m.NewConstant(0)
            else:
                A[u][v] = m.NewBoolVar(f"a_{u}_{v}")

    # Each vertex in L_k (k >= 2) has at least one in-neighbor in L_{k-1}
    for k in range(2, len(layers)):
        for v in layers[k]:
            m.AddBoolOr([A[u][v] for u in layers[k - 1]])

    # Out-degree constraints
    for u in range(1, n):
        lu = layer_of[u]
        req = (rho - lu) if lu < t else d
        m.Add(sum(A[u][v] for v in range(1, n) if v != u) >= req)

    # QFree on W' = {1..n-1}
    P = {}
    for u in range(1, n):
        for v in range(1, n):
            if u != v:
                P[(1, u, v)] = A[u][v]
    for k in range(2, q):
        for u in range(1, n):
            for v in range(1, n):
                if u == v:
                    continue
                pv = m.NewBoolVar(f"p_{k}_{u}_{v}")
                P[(k, u, v)] = pv
                m.AddImplication(P[(k - 1, u, v)], pv)
                for w in range(1, n):
                    if w != u and w != v:
                        m.AddBoolOr([P[(k - 1, u, w)].Not(), A[w][v].Not(), pv])
    for u in range(1, n):
        for v in range(1, n):
            if u != v:
                m.AddBoolOr([P[(q - 1, u, v)].Not(), A[v][u].Not()])

    # Symmetry breaking: sort vertices inside L_1 by out-degree inside W' (weakly)
    # and fix 1 -> 2? No, just out-degree monotone inside L_1 and L_2
    for li in [1, 2]:
        vs = layers[li]
        for idx in range(len(vs) - 1):
            u, w = vs[idx], vs[idx + 1]
            du = sum(A[u][z] for z in range(1, n) if z != u)
            dw = sum(A[w][z] for z in range(1, n) if z != w)
            m.Add(du >= dw)

    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = time_limit
    solver.parameters.num_search_workers = 8
    t0 = time.time()
    st = solver.Solve(m)
    dt = time.time() - t0
    name = {cp_model.INFEASIBLE: "UNSAT", cp_model.OPTIMAL: "SAT", cp_model.FEASIBLE: "SAT"}.get(st, "TIMEOUT")
    return name, dt


def sa_scc_core(q, rho, T, n_K, restarts=8, steps=60000):
    """
    Simulated annealing for q-free digraph K on n_K vertices with X = {0..rho-1},
    dist_K(X, y) = j < T - 1 => outdeg_K(y) >= rho - 1 - j, and delta+(K) >= 1.
    Note: we don't even require strong connectivity, only delta+(K) >= 1 (which is EASIER)!
    If even delta+(K) >= 1 has NO q-free graph at n_K = LGL_K - 1, then SCC Core has none too!
    """
    # Actually: let's fix layers or let layers float! Letting layers float via BFS from X:
    # Maintain adjacency matrix A (n_K x n_K) with fixed out-degrees?
    # Even simpler: maintain A (bool matrix), compute shortest-cycle penalty (all walks of length 1..q)
    # AND degree deficit penalty from actual BFS distances from X!
    best_overall = 999999
    for seed in range(restarts):
        rng = random.Random(1000 + seed * 37 + q * 13 + n_K)
        # Initialize with random sparse digraph of out-degree ~2..rho-1
        adj = [0] * n_K  # bitmask of out-neighbors
        for u in range(n_K):
            d_init = max(1, rho - 1 - (u // max(1, n_K // T)))
            cands = [v for v in range(n_K) if v != u]
            for v in rng.sample(cands, min(d_init, len(cands))):
                adj[u] |= (1 << v)

        def eval_state(adj_bits):
            # 1. BFS distances from X = {0..rho-1}
            dist = [99] * n_K
            frontier = 0
            visited = 0
            for u in range(rho):
                dist[u] = 0
                frontier |= (1 << u)
                visited |= (1 << u)
            d = 0
            while frontier and d < T - 1:
                nxt = 0
                f = frontier
                while f:
                    lsb = f & -f
                    u = lsb.bit_length() - 1
                    f ^= lsb
                    nxt |= adj_bits[u]
                nxt &= ~visited
                d += 1
                f = nxt
                while f:
                    lsb = f & -f
                    u = lsb.bit_length() - 1
                    f ^= lsb
                    dist[u] = d
                visited |= nxt
                frontier = nxt

            # Degree deficit
            deg_pen = 0
            for u in range(n_K):
                od = adj_bits[u].bit_count()
                req = max(1, (rho - 1 - dist[u]) if dist[u] < T - 1 else 1)
                if od < req:
                    deg_pen += (req - od)

            # Short cycles: count pairs (u, k) with u reachable from u in k steps (2 <= k <= q)
            # Using bitset matrix power: R_1 = adj, R_k[u] = OR_{w in R_{k-1}[u]} adj[w]
            cyc_pen = 0
            R = list(adj_bits)
            for k in range(2, q + 1):
                R_next = [0] * n_K
                for u in range(n_K):
                    mask = R[u]
                    acc = 0
                    while mask:
                        lsb = mask & -mask
                        w = lsb.bit_length() - 1
                        mask ^= lsb
                        acc |= adj_bits[w]
                    R_next[u] = acc
                    if (acc >> u) & 1:
                        cyc_pen += 1
                R = R_next
            return deg_pen * 3 + cyc_pen, deg_pen, cyc_pen

        cur_score, cur_deg, cur_cyc = eval_state(adj)
        best = cur_score
        if cur_score == 0:
            return 0, adj
        temp = 2.0
        for step in range(steps):
            if step % 1000 == 0:
                temp = max(0.08, 2.0 * (1.0 - step / steps))
            u = rng.randrange(n_K)
            v = rng.randrange(n_K - 1)
            if v >= u:
                v += 1
            adj[u] ^= (1 << v)
            sc, dp, cp = eval_state(adj)
            if sc <= cur_score or rng.random() < pow(2.718281828, (cur_score - sc) / temp):
                cur_score, cur_deg, cur_cyc = sc, dp, cp
                if sc < best:
                    best = sc
                    if sc == 0:
                        return 0, list(adj)
            else:
                adj[u] ^= (1 << v)
        if best < best_overall:
            best_overall = best
    return best_overall, None


if __name__ == "__main__":
    print("=== 1. Resolving last shape (6, 6, 1) of (SL_0) at (q=5, rho=5, t=3, d=2, n=14) ===")
    st, dt = solve_sl0_shape(5, 5, 3, 2, (6, 6, 1), time_limit=60.0)
    print(f"  shape (6, 6, 1): {st} ({dt:.2f}s)")

    print("\n=== 2. Free-BFS SA search for counterexamples to LGL_K (with delta+ >= 1) ===")
    for q, rho, T, n_K in [
        (5, 5, 4, 13),  # below LGL_K=14
        (5, 5, 4, 14),  # at LGL_K=14
        (6, 6, 5, 19),  # below LGL_K=20
        (6, 6, 5, 20),  # at LGL_K=20
        (7, 7, 6, 26),  # below LGL_K=27
    ]:
        t0 = time.time()
        best, sol = sa_scc_core(q, rho, T, n_K, restarts=6, steps=25000)
        print(f"  (q={q}, rho={rho}, T={T}, n_K={n_K}): best_pen={best} ({time.time()-t0:.2f}s)")
