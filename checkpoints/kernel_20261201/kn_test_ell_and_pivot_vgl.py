import heapq
from ortools.sat.python import cp_model

# TEST 1: Does |B^ell_{q//2}(x)| >= 1 + sum_{j=i}^{T-1} (rho - j) hold on ALL q-free VGL_0 graphs?
# Or can CP-SAT find a counterexample to the ell-ball lower bound (or to sum_x |B^ell_{q//2}(x)| >= target)?

def test_ell_ball_cpsat(q, rho, T, n, target_x_layer, forbid_ell_ball_lt):
    # Build a q-free digraph on 0..n-1 with root 0, layer[0]=0,
    # layer[u] in 1..T for u >= 1,
    # BFS validity:
    #   - u in L_i (i >= 1) has at least one in-neighbor in L_{i-1}
    #   - NO arc from L_i to L_j with j >= i + 2
    # VGL_0 degree: every u in L_i (i < T) has outdeg >= rho - i
    # QFree: no directed cycle of length <= q
    # Goal: find a vertex x in L_{target_x_layer} with |B^ell_{q//2}(x)| < forbid_ell_ball_lt!
    model = cp_model.CpModel()
    adj = [[model.NewBoolVar(f"e_{u}_{v}") if u != v else None for v in range(n)] for u in range(n)]
    # Fix layers! Wait: let's test both fixed-layer and free-layer (up to n <= 16)
    # Better: assign layer[u] in 0..T with layer[0] = 0, and non-decreasing layer[u] to break symmetry!
    lay = [model.NewIntVar(0, 0, "l_0")] + [model.NewIntVar(1, T, f"l_{u}") for u in range(1, n)]
    for u in range(1, n - 1):
        model.Add(lay[u] <= lay[u + 1])

    # Layer indicators isL[u][i]
    isL = [[model.NewBoolVar(f"isL_{u}_{i}") for i in range(T + 1)] for u in range(n)]
    for u in range(n):
        model.Add(sum(isL[u]) == 1)
        model.Add(sum(i * isL[u][i] for i in range(T + 1)) == lay[u])

    # No arc jumping forward by >= 2: e_{u,v} => lay[v] <= lay[u] + 1
    for u in range(n):
        for v in range(n):
            if u != v:
                model.Add(lay[v] <= lay[u] + 1).OnlyEnforceIf(adj[u][v])

    # Every u >= 1 has an in-neighbor at lay[u] - 1
    for u in range(1, n):
        for i in range(1, T + 1):
            # if isL[u][i], at least one v with isL[v][i-1] and adj[v][u]
            preds = []
            for v in range(n):
                if v != u:
                    p = model.NewBoolVar(f"pred_{v}_{u}_{i}")
                    model.AddBoolAnd([isL[v][i - 1], adj[v][u]]).OnlyEnforceIf(p)
                    model.AddBoolOr([isL[v][i - 1].Not(), adj[v][u].Not()]).OnlyEnforceIf(p.Not())
                    preds.append(p)
            model.AddBoolOr(preds).OnlyEnforceIf(isL[u][i])

    # Out-degree constraint: if lay[u] = i < T, outdeg(u) >= rho - i
    for u in range(n):
        out_u = sum(adj[u][v] for v in range(n) if v != u)
        for i in range(T):
            model.Add(out_u >= rho - i).OnlyEnforceIf(isL[u][i])

    # QFree: reach[u][v][k] for k = 1..q (dist <= k)
    reach = [[[None] * (q + 1) for _ in range(n)] for _ in range(n)]
    for u in range(n):
        for v in range(n):
            if u == v:
                continue
            reach[u][v][1] = adj[u][v]
            for k in range(2, q):
                r = model.NewBoolVar(f"r_{u}_{v}_{k}")
                reach[u][v][k] = r
                # r >= reach[u][v][k-1] and r >= adj[u][w] & reach[w][v][k-1]
                model.AddImplication(reach[u][v][k - 1], r)
                for w in range(n):
                    if w != u and w != v:
                        model.AddBoolOr([adj[u][w].Not(), reach[w][v][k - 1].Not(), r])
            # Forbid cycle of length <= q: adj[u][v] => NOT reach[v][u][q-1]
            # Wait: enforce after reach[v][u][q-1] is created!
    for u in range(n):
        for v in range(n):
            if u != v:
                model.AddBoolOr([adj[u][v].Not(), reach[v][u][q - 1].Not()])

    # Now pick a vertex x (say u = 1? No, existentially pick x with lay[x] == target_x_layer)
    # To break symmetry, force lay[x_idx] == target_x_layer!
    # Pick x = 1 if target_x_layer == 1; in general introduce x_ind[u]
    # Even simpler: force vertex x = 1? No, lay is sorted, so pick a specific vertex index or indicator!
    # Let's just track ell-distance from a chosen vertex x!
    # Since lay is sorted, just add an extra choice: pick x_sel[u] with sum == 1 and x_sel[u] => isL[u][target_x_layer]
    r_ell = q // 2
    # Wait: even easier, don't sort vertex 1..n-1; just pin lay[1] == target_x_layer and test x = 1!
    # Let's remove the sort constraint on u=1 (only sort u=2..n-1)!
    # Wait, we already added lay[1] <= lay[2]. That forces vertex 1 to be in the smallest non-zero layer (=1)!
    # So instead, use a fresh model where u=1 is the target vertex x with lay[1] = target_x_layer.
    return None

def search_ell_counterexample(q, rho, T, n, x_layer, target_ball_size, time_limit=15.0):
    model = cp_model.CpModel()
    adj = [[model.NewBoolVar(f"e_{u}_{v}") if u != v else None for v in range(n)] for u in range(n)]
    lay = [model.NewIntVar(0, 0, "l_0"), model.NewIntVar(x_layer, x_layer, "l_1")] + [
        model.NewIntVar(1, T, f"l_{u}") for u in range(2, n)
    ]
    for u in range(2, n - 1):
        model.Add(lay[u] <= lay[u + 1])

    isL = [[model.NewBoolVar(f"isL_{u}_{i}") for i in range(T + 1)] for u in range(n)]
    for u in range(n):
        model.Add(sum(isL[u]) == 1)
        model.Add(sum(i * isL[u][i] for i in range(T + 1)) == lay[u])

    for u in range(n):
        for v in range(n):
            if u != v:
                model.Add(lay[v] <= lay[u] + 1).OnlyEnforceIf(adj[u][v])

    for u in range(1, n):
        for i in range(1, T + 1):
            preds = []
            for v in range(n):
                if v != u:
                    p = model.NewBoolVar(f"p_{v}_{u}_{i}")
                    model.AddBoolAnd([isL[v][i - 1], adj[v][u]]).OnlyEnforceIf(p)
                    model.AddBoolOr([isL[v][i - 1].Not(), adj[v][u].Not()]).OnlyEnforceIf(p.Not())
                    preds.append(p)
            model.AddBoolOr(preds).OnlyEnforceIf(isL[u][i])

    for u in range(n):
        out_u = sum(adj[u][v] for v in range(n) if v != u)
        for i in range(T):
            model.Add(out_u >= rho - i).OnlyEnforceIf(isL[u][i])

    reach = [[[None] * q for _ in range(n)] for _ in range(n)]
    for u in range(n):
        for v in range(n):
            if u != v:
                reach[u][v][1] = adj[u][v]
    for k in range(2, q):
        for u in range(n):
            for v in range(n):
                if u == v:
                    continue
                r = model.NewBoolVar(f"r_{u}_{v}_{k}")
                reach[u][v][k] = r
                model.AddImplication(reach[u][v][k - 1], r)
                for w in range(n):
                    if w != u and w != v:
                        model.AddBoolOr([adj[u][w].Not(), reach[w][v][k - 1].Not(), r])
    for u in range(n):
        for v in range(n):
            if u != v:
                model.AddBoolOr([adj[u][v].Not(), reach[v][u][q - 1].Not()])

    # ell-distance from x = 1: d_ell[u] in 0..r_ell+1 (capped at r_ell+1)
    # Wait: if d_ell[u] + (1 + lay[u] - lay[v]) <= r_ell and adj[u][v], then d_ell[v] <= d_ell[u] + 1 + lay[u] - lay[v]!
    # That's a Bellman-Ford upper-bound encoding: we want to MINIMIZE |{u : d_ell[u] <= r_ell}|,
    # so we MUST enforce d_ell[v] <= d_ell[u] + (1 + lay[u] - lay[v]) whenever adj[u][v]!
    r_ell = q // 2
    BIG = r_ell + 1
    dell = [model.NewIntVar(0, BIG, f"de_{u}") for u in range(n)]
    model.Add(dell[1] == 0)
    for u in range(n):
        for v in range(n):
            if u != v:
                # If adj[u][v], then dell[v] <= dell[u] + 1 + lay[u] - lay[v]
                # Wait: what if dell[u] == BIG? Then RHS could be BIG + 1 + lay[u] - lay[v] < BIG if lay[v] = lay[u] + 1?
                # YES! Good catch! If dell[u] == BIG, we must NOT propagate!
                in_ball_u = model.NewBoolVar(f"ibu_{u}_{v}")
                model.Add(dell[u] <= r_ell).OnlyEnforceIf(in_ball_u)
                model.Add(dell[u] == BIG).OnlyEnforceIf(in_ball_u.Not())
                model.Add(dell[v] <= dell[u] + 1 + lay[u] - lay[v]).OnlyEnforceIf([adj[u][v], in_ball_u])

    inB = [model.NewBoolVar(f"inB_{u}") for u in range(n)]
    for u in range(n):
        model.Add(dell[u] <= r_ell).OnlyEnforceIf(inB[u])
        model.Add(dell[u] == BIG).OnlyEnforceIf(inB[u].Not())

    model.Add(sum(inB) < target_ball_size)

    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = time_limit
    solver.parameters.num_search_workers = 8
    status = solver.Solve(model)
    sname = solver.StatusName(status)
    if status in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        lays = [solver.Value(lay[u]) for u in range(n)]
        ds = [solver.Value(dell[u]) for u in range(n)]
        sz = sum(solver.Value(inB[u]) for u in range(n))
        # Double-check true Dijkstra ell-ball size!
        adj_set = {u: {v for v in range(n) if v != u and solver.Value(adj[u][v])} for u in range(n)}
        dist = {1: 0}
        pq = [(0, 1)]
        while pq:
            d, u = heapq.heappop(pq)
            if d > dist[u] or d > r_ell:
                continue
            for v in adj_set[u]:
                nd = d + 1 + lays[u] - lays[v]
                if nd <= r_ell and nd < dist.get(v, 10**9):
                    dist[v] = nd
                    heapq.heappush(pq, (nd, v))
        print(f"SAT! q={q} rho={rho} T={T} n={n} x_layer={x_layer} target={target_ball_size} -> true |B^ell_{r_ell}(x)|={len(dist)} (cp={sz}), lays={lays}")
        return True
    else:
        print(f"{sname:10s} q={q} rho={rho} T={T} n={n} x_layer={x_layer} target={target_ball_size}")
        return False

print("=== Testing ell-ball conjecture: |B^ell_{q//2}(x)| >= 1 + sum_{j=i}^{T-1} (rho - j) ===")
# q=4, rho=4, T=3: n_min = 1 + 4+3+2 = 10.
# i=1: rem = 1 + 3+2 = 6; i=2: rem = 1 + 2 = 3
search_ell_counterexample(4, 4, 3, 10, 1, 6, 10.0)
search_ell_counterexample(4, 4, 3, 12, 1, 6, 10.0)
search_ell_counterexample(4, 4, 3, 12, 2, 3, 10.0)
# q=5, rho=5, T=4: n_min = 1 + 5+4+3+2 = 15.
# i=1: rem = 1 + 4+3+2 = 10; i=2: rem = 1 + 3+2 = 6; i=3: rem = 1 + 2 = 3
search_ell_counterexample(5, 5, 4, 15, 1, 10, 15.0)
search_ell_counterexample(5, 5, 4, 15, 2, 6, 15.0)
search_ell_counterexample(5, 5, 4, 15, 3, 3, 15.0)
