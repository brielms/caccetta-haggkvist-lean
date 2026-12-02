"""
Probe 4 genuinely big, untested directions for Plan A (§2 / VGL_0):
  1. Multi-level ABCZ harmonic potential (g(W) <= 2 sum 1/(d^+(x)+1)) combined with
     level-set peeling S_m = {p >= m} — exact asymptotic lower bound on |H| / q^2!
  2. Blow-up LP / ILP counterexample hunt at q = 6..16 over structured & random q-free
     base digraphs (circulants, perturbed C_{q+1}, random maximal q-free, Hompe-like).
  3. Exact test of Cycle Deletion (max_{x not in C} |outN(x) cap C|), In-Ball Compression
     (|B^-_r(S)| vs f(|L^-_r(S)|)), and Tie-Weighted Asymmetric Kernel K(x, y) on extremal
     strongly connected cores K at q = 3, 4, 5.
  4. Exact check of whether ABCZ closes t = 3 (T <= 4) for all q, rho, d >= 2, and
     how tight d = 1 is!
"""
import math
import random
from collections import deque
from ortools.sat.python import cp_model
from scipy.optimize import linprog
import numpy as np


def probe_1_multilevel_abcz():
    print("=== PROBE 1: Multi-level ABCZ + level-set peeling on VGL_0 ===")
    # State: n_0, n_1, ..., n_M >= 0 (n_k = |{p(x) = k}|), n_M >= 1,
    # and d_m = delta^+(S_m) in {0, 1, ..., m} for m = 1..M.
    # Constraints for each m = 1..M:
    #   n_{m-1} >= m - d_m
    #   If d_m >= 1:
    #     (a) ABCZ on S_m: n_m / (d_m + 1) + sum_{k=m+1}^M n_k / (k + 1) >= (q + 1) / 2
    #     (b) ch_half_floor on S_m: sum_{k=m}^M n_k >= 1 + (q // 2 + 1) * d_m
    # Also test with full CH oracle: sum_{k=m}^M n_k >= q * d_m + 1.
    # Use DP or greedy/MILP to find exact minimum sum_{k=0}^M n_k!
    for q in [10, 20, 40, 80]:
        M = q
        # Solve by CP-SAT (exact integer minimization over n_k, d_m) or MILP!
        # Wait: n_m / (d_m + 1) is bilinear in (n_m, d_m), easily linearized by
        # indicator z_{m, d} = [d_m == d]! For q <= 40 that's tiny!
        if q > 40:
            continue
        for use_full_ch in [False, True]:
            model = cp_model.CpModel()
            SCALE = 10000
            N_max = M * (M + 1) // 2 + 10
            n = [model.NewIntVar(0, N_max, f"n_{k}") for k in range(M + 1)]
            model.Add(n[M] >= 1)
            d_var = [None] + [model.NewIntVar(0, m, f"d_{m}") for m in range(1, M + 1)]
            for m in range(1, M + 1):
                model.Add(n[m - 1] >= m - d_var[m])
                # indicator for d_m = d
                z = [model.NewBoolVar(f"z_{m}_{d}") for d in range(m + 1)]
                model.Add(sum(z) == 1)
                model.Add(d_var[m] == sum(d * z[d] for d in range(m + 1)))
                # tail harmonic sum: sum_{k=m+1}^M n_k * floor(SCALE / (k+1))
                # Use exact upper bound ceil(SCALE / (k+1)) so lower bound on sum n is valid!
                tail_harm = sum(n[k] * math.ceil(SCALE / (k + 1)) for k in range(m + 1, M + 1))
                rhs_abcz = math.floor(SCALE * (q + 1) / 2)
                S_m_size = sum(n[k] for k in range(m, M + 1))
                for d in range(1, m + 1):
                    # ABCZ constraint when d_m == d
                    c_m = math.ceil(SCALE / (d + 1))
                    model.Add(n[m] * c_m + tail_harm >= rhs_abcz).OnlyEnforceIf(z[d])
                    # Floor constraint when d_m == d
                    if use_full_ch:
                        model.Add(S_m_size >= q * d + 1).OnlyEnforceIf(z[d])
                    else:
                        model.Add(S_m_size >= 1 + (q // 2 + 1) * d).OnlyEnforceIf(z[d])
            model.Minimize(sum(n))
            solver = cp_model.CpSolver()
            solver.parameters.max_time_in_seconds = 10.0
            solver.parameters.num_search_workers = 4
            st = solver.Solve(model)
            tot = int(solver.ObjectiveValue()) if st in (cp_model.OPTIMAL, cp_model.FEASIBLE) else -1
            bound = 1 + M * (M + 1) // 2
            tag = "ABCZ+FullCH" if use_full_ch else "ABCZ+HalfCH"
            print(f"  q={q:2d} [{tag}]: status={solver.StatusName(st)} min_n={tot} / bound={bound} (ratio={tot/(q*q):.4f} vs 0.5000)")
            if q == 20 and st == cp_model.OPTIMAL:
                ns = [solver.Value(x) for x in n]
                ds = [0] + [solver.Value(x) for x in d_var[1:]]
                nz = [(m, ds[m], ns[m]) for m in range(1, M + 1) if ds[m] > 0]
                print(f"    q=20 extremal nonzero d_m (m, d_m, n_m): {nz[:12]}")


def girth_le_q(adj, q):
    """Return True if digraph has a directed cycle of length <= q."""
    n = len(adj)
    for s in range(n):
        dist = [-1] * n
        q_bfs = deque()
        for nxt in adj[s]:
            if nxt == s:
                return True
            if dist[nxt] == -1:
                dist[nxt] = 1
                q_bfs.append(nxt)
        while q_bfs:
            u = q_bfs.popleft()
            d = dist[u]
            if d >= q:
                continue
            for nxt in adj[u]:
                if nxt == s:
                    return True
                if dist[nxt] == -1:
                    dist[nxt] = d + 1
                    q_bfs.append(nxt)
    return False


def bfs_dists(adj, s):
    n = len(adj)
    dist = [-1] * n
    dist[s] = 0
    dq = deque([s])
    while dq:
        u = dq.popleft()
        for v in adj[u]:
            if dist[v] == -1:
                dist[v] = dist[u] + 1
                dq.append(v)
    return dist


def build_random_maximal_qfree(m, q, rng):
    """Build a random maximal q-free digraph on m vertices."""
    adj = [[] for _ in range(m)]
    pairs = [(u, v) for u in range(m) for v in range(m) if u != v]
    rng.shuffle(pairs)
    for u, v in pairs:
        # Adding u -> v creates a cycle of length <= q iff dist(v, u) <= q - 1
        d = bfs_dists(adj, v)[u]
        if d == -1 or d >= q:
            adj[u].append(v)
    return adj


def probe_2_blowup_search():
    print("\n=== PROBE 2: Blow-up LP/ILP counterexample hunt on q-free base digraphs ===")
    rng = random.Random(20261201)
    best_ratio = 999.0
    hits = 0
    for q in [6, 7, 8, 10, 12]:
        bound = 1 + q * (q + 1) // 2
        best_q = 999999
        best_frac_q = 999999.0
        for trial in range(40):
            m = rng.randint(q + 2, min(2 * q + 4, 24))
            # Half random maximal q-free, half perturbed C_{q+1} + random arcs
            if trial % 2 == 0:
                adj = build_random_maximal_qfree(m, q, rng)
            else:
                adj = [[] for _ in range(m)]
                # base cycle of length q+1
                for i in range(q + 1):
                    adj[i].append((i + 1) % (q + 1))
                pairs = [(u, v) for u in range(m) for v in range(m) if u != v and v not in adj[u]]
                rng.shuffle(pairs)
                for u, v in pairs:
                    d = bfs_dists(adj, v)[u]
                    if d == -1 or d >= q:
                        adj[u].append(v)
            # Pick a root v with max reachability; compute p(x) = max(0, q - dist(v, x))
            # Only keep reachable vertices within T = q - 1 (or all reachable for VGL_0)
            for root in range(min(m, 3)):
                dist = bfs_dists(adj, root)
                active = [u for u in range(m) if 0 <= dist[u] <= q - 1]
                if len(active) <= 1:
                    continue
                idx = {u: i for i, u in enumerate(active)}
                k = len(active)
                # Check feasibility: every u with dist < q - 1 must have at least 1 out-neighbor in active
                ok = True
                for u in active:
                    if dist[u] < q - 1:
                        if not any(w in idx for w in adj[u]):
                            ok = False
                            break
                if not ok:
                    continue
                # Solve LP: min sum a_i s.t. a_i >= 1 (a_root = 1), sum_{u->w} a_w >= q - dist(u) for dist(u) < q - 1
                # Note: target bound for T = q - 1 is 1 + sum_{i=0}^{q-2} (q - i) = q*(q+1)//2!
                target_T = 1 + sum(q - i for i in range(q - 1))  # = q*(q+1)//2
                A_ub = []
                b_ub = []
                for u in active:
                    if dist[u] < q - 1:
                        row = [0.0] * k
                        for w in adj[u]:
                            if w in idx:
                                row[idx[w]] = -1.0
                        A_ub.append(row)
                        b_ub.append(-(q - dist[u]))
                bounds = [(1.0, 1.0) if u == root else (1.0, None) for u in active]
                res = linprog([1.0] * k, A_ub=A_ub, b_ub=b_ub, bounds=bounds, method="highs")
                if res.success:
                    val = res.fun
                    if val < best_frac_q:
                        best_frac_q = val
                    if val < target_T - 1e-6:
                        print(f"  *** FRAC HIT at q={q}, m={m}: val={val:.4f} < target={target_T} ***")
                        hits += 1
                    # Also check integer ceiling (still feasible since A >= 0!)
                    int_val = sum(math.ceil(x - 1e-9) for x in res.x)
                    if int_val < best_q:
                        best_q = int_val
                    if int_val < target_T:
                        print(f"  *** INTEGER COUNTEREXAMPLE at q={q}: int_val={int_val} < {target_T} ***")
                        hits += 1
        target_T = 1 + sum(q - i for i in range(q - 1))
        print(f"  q={q:2d}: target(T=q-1)={target_T:3d}, best_frac={best_frac_q:6.2f}, best_int={best_q:3d}")
    print(f"  Total hits: {hits}")


def find_sc_core(q, rho, T, n_K):
    """Find a strongly connected q-free core K of order n_K with |X|=rho."""
    model = cp_model.CpModel()
    X = list(range(rho))
    e = {}
    for u in range(n_K):
        for v in range(n_K):
            if u != v:
                e[u, v] = model.NewBoolVar(f"e_{u}_{v}")
    # Reachability within s steps: r[u, v, s]
    # Forbid cycles <= q
    r = {}
    for u in range(n_K):
        for v in range(n_K):
            if u != v:
                r[u, v, 1] = e[u, v]
    for s in range(2, q):
        for u in range(n_K):
            for v in range(n_K):
                if u == v:
                    continue
                rv = model.NewBoolVar(f"r_{u}_{v}_{s}")
                r[u, v, s] = rv
                # rv >= r[u, v, s-1]
                model.Add(rv >= r[u, v, s - 1])
                for w in range(n_K):
                    if w != u and w != v:
                        # r[u, w, s-1] and e[w, v] => rv
                        model.AddBoolOr([r[u, w, s - 1].Not(), e[w, v].Not(), rv])
    # No cycle of length <= q: if e[v, u] then not r[u, v, q-1]
    for u in range(n_K):
        for v in range(n_K):
            if u != v:
                model.Add(e[v, u] + r[u, v, q - 1] <= 1)
    # Distance from X: dX[v, j] means dist(X, v) <= j
    dX = {}
    for v in range(n_K):
        dX[v, 0] = 1 if v < rho else 0
    for j in range(1, T):
        for v in range(n_K):
            if v < rho:
                dX[v, j] = 1
            else:
                b = model.NewBoolVar(f"dX_{v}_{j}")
                dX[v, j] = b
                # b <=> dX[v, j-1] or exists u with dX[u, j-1] and e[u, v]
                preds = []
                if isinstance(dX[v, j - 1], int):
                    if dX[v, j - 1] == 1:
                        model.Add(b == 1)
                        continue
                else:
                    preds.append(dX[v, j - 1])
                for u in range(n_K):
                    if u == v:
                        continue
                    if isinstance(dX[u, j - 1], int):
                        if dX[u, j - 1] == 1:
                            preds.append(e[u, v])
                    else:
                        aux = model.NewBoolVar(f"p_{u}_{v}_{j}")
                        model.AddBoolAnd([dX[u, j - 1], e[u, v]]).OnlyEnforceIf(aux)
                        model.AddBoolOr([dX[u, j - 1].Not(), e[u, v].Not()]).OnlyEnforceIf(aux.Not())
                        preds.append(aux)
                model.AddMaxEquality(b, preds)
    # Graded out-degrees
    for v in range(n_K):
        outdeg = sum(e[v, w] for w in range(n_K) if w != v)
        model.Add(outdeg >= 1)  # sinkless
        if v < rho:
            model.Add(outdeg >= rho - 1)
        else:
            for j in range(1, T - 1):
                req = rho - 1 - j
                if req > 1:
                    model.Add(outdeg >= req).OnlyEnforceIf(dX[v, j])
    # All vertices reachable from X within T-1
    for v in range(rho, n_K):
        model.Add(dX[v, T - 1] == 1)
    # Symmetry break: order non-X by layer roughly
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = 10.0
    solver.parameters.num_search_workers = 4
    st = solver.Solve(model)
    if st not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        return None
    adj = [[] for _ in range(n_K)]
    for u in range(n_K):
        for v in range(n_K):
            if u != v and solver.Value(e[u, v]):
                adj[u].append(v)
    return adj


def probe_3_extremal_cores():
    print("\n=== PROBE 3: Cycle Deletion, In-Ball Compression & Tie-Weighted K(x,y) on extremal cores ===")
    for (q, rho, T, n_K) in [(3, 3, 2, 6), (4, 4, 3, 10), (5, 5, 4, 15)]:
        adj = find_sc_core(q, rho, T, n_K)
        if adj is None:
            print(f"  Core ({q},{rho},{T},n_K={n_K}): not found")
            continue
        assert not girth_le_q(adj, q), "BUG: short cycle!"
        # Build H = {v} union K where v = n_K points to X = 0..rho-1
        n = n_K + 1
        v_root = n_K
        adjH = [list(a) for a in adj] + [list(range(rho))]
        # Compute exact p(x) = max(0, rho - dist(v_root, x))
        d_root = bfs_dists(adjH, v_root)
        p = [max(0, rho - d_root[x]) if d_root[x] >= 0 else 0 for x in range(n)]
        # All-pairs distances in H
        D = [bfs_dists(adjH, x) for x in range(n)]
        # 3a. Tie-weighted K(x, y)
        K_sums = []
        for x in range(n):
            s = 0.0
            for y in range(n):
                if x == y or D[x][y] == -1:
                    continue
                lhs = 2 * D[x][y]
                rhs = q + p[x] - p[y]
                if lhs <= rhs:
                    s += 1.0
                elif lhs == rhs + 1:
                    s += 0.5
            K_sums.append(s)
        total_K = sum(K_sums)
        # 3b. ABCZ harmonic sum on K
        harm_K = sum(1.0 / (len(adj[x]) + 1) for x in range(n_K))
        # 3c. Check shortest cycles C in K: min over all shortest cycles of max_{x not in C} |outN(x) cap C|
        # Find cycles of length q+1 (or shortest)
        best_max_hit = 999
        best_c_len = 0
        # BFS to find a cycle through each vertex
        seen_cycles = set()
        for s in range(n_K):
            # find shortest path back to s
            parent = [-1] * n_K
            dist = [-1] * n_K
            dq = deque()
            for nxt in adj[s]:
                dist[nxt] = 1
                parent[nxt] = s
                dq.append(nxt)
            while dq:
                u = dq.popleft()
                for nxt in adj[u]:
                    if nxt == s:
                        # reconstruct cycle
                        cyc = [u]
                        cur = u
                        while cur != s:
                            cur = parent[cur]
                            cyc.append(cur)
                        cyc_set = frozenset(cyc)
                        if cyc_set not in seen_cycles:
                            seen_cycles.add(cyc_set)
                            hits = [sum(1 for w in adj[x] if w in cyc_set) for x in range(n_K) if x not in cyc_set]
                            mh = max(hits) if hits else 0
                            if mh < best_max_hit:
                                best_max_hit = mh
                                best_c_len = len(cyc_set)
                        dq.clear()
                        break
                    if dist[nxt] == -1:
                        dist[nxt] = dist[u] + 1
                        parent[nxt] = u
                        dq.append(nxt)
        # 3d. Check Hoang-Reed / single-cycle deletion preserving VGL_0 with M -> M - 1:
        # Does there exist a cycle C in K such that K \ C has M*(K \ C) >= (rho - 1) - 1 = rho - 2?
        # Compute exact p*(H') = max valid VGL_0 potential on H' = H \ C!
        def max_vgl0(sub_nodes):
            sub_set = set(sub_nodes)
            sub_adj = {u: [w for w in adjH[u] if w in sub_set] for u in sub_nodes}
            # p*(x) = min_{y in reach(x)} (outdeg(y) + dist(x, y))
            best_p = 0
            for x in sub_nodes:
                dist = {x: 0}
                dq = deque([x])
                px = len(sub_adj[x])
                while dq:
                    u = dq.popleft()
                    du = dist[u]
                    px = min(px, len(sub_adj[u]) + du)
                    for w in sub_adj[u]:
                        if w not in dist:
                            dist[w] = du + 1
                            dq.append(w)
                best_p = max(best_p, px)
            return best_p

        cyc_drop_ok = 0
        for cyc_set in seen_cycles:
            rem = [u for u in range(n) if u not in cyc_set]
            m_rem = max_vgl0(rem)
            # We deleted |C| >= q+1 vertices; need 1 + m_rem*(m_rem+1)/2 + |C| >= 1 + rho*(rho+1)/2
            if m_rem * (m_rem + 1) // 2 + len(cyc_set) >= rho * (rho + 1) // 2:
                cyc_drop_ok += 1
        print(f"  Core ({q},{rho},{T}, n_K={n_K}, |H|={n}): "
              f"harm(K)={harm_K:.3f} (vs {(q+1)/2:.2f}), "
              f"sumK={total_K:.1f}/{n*(n-1)//2}, "
              f"K(v)={K_sums[v_root]:.1f}, "
              f"cycles={len(seen_cycles)}, best_max_hit={best_max_hit} (|C|={best_c_len}), "
              f"cyc_VGL0_ind_ok={cyc_drop_ok}/{len(seen_cycles)}")


def probe_4_abcz_t3_check():
    print("\n=== PROBE 4: Exact ABCZ reach on (SL_0) at t = 3 (d = 1, 2, 3) ===")
    for q in range(4, 21):
        for d in [1, 2, 3]:
            rho = q
            # Min a1 + a2 + a3 s.t. a1 >= rho, a1 + a2 >= 2*rho - 1, a3 >= 0,
            # a1/rho + a2/(rho-1) + a3/(d+1) >= (q+1)/2
            # Target: a1 + a2 + a3 >= 3*rho - 3 + d
            target = 3 * rho - 3 + d
            best = 999999
            for a1 in range(rho, target + 5):
                for a2 in range(max(0, 2 * rho - 1 - a1), target + 5 - a1):
                    rem = (q + 1) / 2.0 - a1 / rho - a2 / (rho - 1)
                    a3 = max(0, math.ceil(rem * (d + 1) - 1e-12))
                    if a1 + a2 + a3 < best:
                        best = a1 + a2 + a3
            if q in (6, 8, 9, 10, 12, 16, 20):
                ok = "CLOSED" if best >= target else f"gap={target - best}"
                print(f"  q={q:2d}, rho={rho:2d}, t=3, d={d}: ABCZ_min={best:2d} vs target={target:2d} -> {ok}")


if __name__ == "__main__":
    probe_1_multilevel_abcz()
    probe_2_blowup_search()
    probe_3_extremal_cores()
    probe_4_abcz_t3_check()
