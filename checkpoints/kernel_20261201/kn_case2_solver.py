"""
Step 1 of PLAN_A_strip_kernel.md:
Find the smallest q-free digraphs H = ball(v, T) in Case 2 (every x in X = N+(v)
reaches another x' in X within T - 1 steps) respecting the linear graded profile:
  dist(v, y) = i < T  =>  outdeg_H(y) >= max(0, rho - i)
for q = 3, 4, 5, 6, 7 (with rho <= q, T <= q - 1).

1. Check if ANY counterexample exists (n = bound - 1) in Case 2 (or unrestricted).
2. Find the exact minimum order n_min in Case 2 and analyze:
   - slack = n_min - bound
   - shortest closed walk through X (its vertices, leg lengths, number of heads in X)
   - where the extra vertices sit (on the closed walk? heads of walk vertices? outside ball(x, T-1)?)
   - test vertex-wise hypothesis ("outdeg drops by at most 1 along every arc") vs layer-wise.
"""
from collections import deque
from ortools.sat.python import cp_model


def linear_bound(rho, T):
    return 1 + sum(max(0, rho - i) for i in range(T))


def solve_case2(q, rho, T, n, require_case2=True, timeout=15.0):
    """
    Search for a q-free digraph on {0, ..., n-1} with:
      - 0 has no in-neighbors (automatic from q-freeness since ball(0, T) = V and T <= q - 1)
      - outN(0) >= rho (symmetry break: 0 -> 1..rho, and possibly more)
      - every v in ball(0, t) (t < T) has outdeg(v) >= max(0, rho - t)
      - every v in {1, ..., n-1} lies in ball(0, T)
      - if require_case2: every x in N+(0) reaches some x' != x in N+(0) within T - 1 steps.
    """
    model = cp_model.CpModel()
    # Adjacency A[i][j] for i != j; note A[i][0] = 0 for all i (no back-arcs to root 0)
    A = [[None] * n for _ in range(n)]
    for i in range(n):
        for j in range(1, n):
            if i != j:
                A[i][j] = model.NewBoolVar(f"a_{i}_{j}")

    # No 2-cycles on {1..n-1}
    for i in range(1, n):
        for j in range(i + 1, n):
            model.Add(A[i][j] + A[j][i] <= 1)

    # Symmetry break on N+(0): 1..rho are out-neighbors of 0, and A[0][j] >= A[0][j+1]
    for j in range(1, min(rho + 1, n)):
        model.Add(A[0][j] == 1)
    for j in range(rho + 1, n - 1):
        model.Add(A[0][j] >= A[0][j + 1])

    # Reachability on {1..n-1} up to length q - 1: R[t][i][j] = exists walk i -> j of length <= t
    R = {}
    for i in range(1, n):
        for j in range(1, n):
            if i != j:
                R[(1, i, j)] = A[i][j]
    for t in range(2, q):
        for i in range(1, n):
            for j in range(1, n):
                if i == j:
                    continue
                r = model.NewBoolVar(f"r_{t}_{i}_{j}")
                R[(t, i, j)] = r
                model.Add(r >= R[(t - 1, i, j)])
                for k in range(1, n):
                    if k == i or k == j:
                        continue
                    model.Add(r >= R[(t - 1, i, k)] + A[k][j] - 1)

    # Exact reachability? Wait: we only need upper/lower bounds carefully!
    # Above, r >= R[t-1] and r >= R[t-1]+A-1 forces r = 1 whenever a walk exists.
    # For Case 2 ("exists walk x -> x' of length <= T - 1"), we ALSO need r <= sum(witnesses)
    # up to t = T - 1 so the solver cannot set r = 1 falsely!
    if require_case2 and T >= 2:
        # Build exact reachability E[t][i][j] for t = 1..T-1
        E = {}
        for i in range(1, n):
            for j in range(1, n):
                if i != j:
                    E[(1, i, j)] = A[i][j]
        for t in range(2, T):
            for i in range(1, n):
                for j in range(1, n):
                    if i == j:
                        continue
                    evar = model.NewBoolVar(f"e_{t}_{i}_{j}")
                    E[(t, i, j)] = evar
                    model.Add(evar >= E[(t - 1, i, j)])
                    wits = [E[(t - 1, i, j)]]
                    for k in range(1, n):
                        if k == i or k == j:
                            continue
                        p = model.NewBoolVar(f"ep_{t}_{i}_{k}_{j}")
                        model.Add(p <= E[(t - 1, i, k)])
                        model.Add(p <= A[k][j])
                        model.Add(p >= E[(t - 1, i, k)] + A[k][j] - 1)
                        model.Add(evar >= p)
                        wits.append(p)
                    model.Add(evar <= sum(wits))
        # Case 2: for every x in {1..n-1}, if A[0][x] == 1, then exists x' != x with A[0][x'] == 1 and E[T-1][x][x'] == 1
        for x in range(1, n):
            hits = []
            for xp in range(1, n):
                if xp == x:
                    continue
                h = model.NewBoolVar(f"c2_{x}_{xp}")
                model.Add(h <= A[0][xp])
                model.Add(h <= E[(T - 1, x, xp)])
                hits.append(h)
            model.Add(sum(hits) >= A[0][x])

    # Q-free on {1..n-1}: no closed walk of length <= q
    for i in range(1, n):
        for j in range(1, n):
            if i != j:
                model.Add(R[(q - 1, j, i)] + A[i][j] <= 1)

    # BFS balls from 0: B[t][v] = 1 iff v in ball(0, t)
    B = [[None] * n for _ in range(T + 1)]
    B[0][0] = model.NewConstant(1)
    for v in range(1, n):
        B[0][v] = model.NewConstant(0)
        B[1][v] = A[0][v]
    B[1][0] = model.NewConstant(1)
    for t in range(2, T + 1):
        B[t][0] = model.NewConstant(1)
        for v in range(1, n):
            b = model.NewBoolVar(f"b_{t}_{v}")
            B[t][v] = b
            model.Add(b >= B[t - 1][v])
            preds = [B[t - 1][v]]
            for u in range(1, n):
                if u == v:
                    continue
                p = model.NewBoolVar(f"bp_{t}_{u}_{v}")
                model.Add(p <= B[t - 1][u])
                model.Add(p <= A[u][v])
                model.Add(p >= B[t - 1][u] + A[u][v] - 1)
                model.Add(b >= p)
                preds.append(p)
            model.Add(b <= sum(preds))

    # All vertices in ball(0, T)
    for v in range(1, n):
        model.Add(B[T][v] == 1)

    # Linear graded degree constraint: if v in B[t] (t < T), outdeg(v) >= max(0, rho - t)
    # Note root 0 already has outdeg >= rho via A[0][1..rho] = 1
    for v in range(1, n):
        outdeg = sum(A[v][w] for w in range(1, n) if w != v)
        for t in range(1, T):
            req = rho - t
            if req > 0:
                model.Add(outdeg >= req * B[t][v])

    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = timeout
    solver.parameters.num_search_workers = 4
    status = solver.Solve(model)
    st_name = solver.StatusName(status)
    if status in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        adj = {i: [j for j in range(1, n) if j != i and solver.Value(A[i][j]) == 1] for i in range(n)}
        return st_name, solver.WallTime(), adj
    return st_name, solver.WallTime(), None


def bfs_dist(adj, src):
    dist = {src: 0}
    dq = deque([src])
    while dq:
        u = dq.popleft()
        for w in adj[u]:
            if w not in dist:
                dist[w] = dist[u] + 1
                dq.append(w)
    return dist


def shortest_cycle_len(adj):
    best = 10**9
    for s in adj:
        dist = {}
        dq = deque()
        for w in adj[s]:
            dist[w] = 1
            dq.append(w)
        while dq:
            u = dq.popleft()
            if dist[u] >= best:
                continue
            for w in adj[u]:
                if w == s:
                    best = min(best, dist[u] + 1)
                elif w not in dist:
                    dist[w] = dist[u] + 1
                    dq.append(w)
    return best


def analyze_graph(q, rho, T, adj):
    n = len(adj)
    bnd = linear_bound(rho, T)
    d0 = bfs_dist(adj, 0)
    girth = shortest_cycle_len(adj)
    X = set(adj[0])
    layers = {}
    for v, d in d0.items():
        layers.setdefault(d, []).append(v)
    layer_sizes = [len(layers.get(i, [])) for i in range(T + 1)]
    # Check hypothesis and Case 2
    assert girth >= q + 1, f"girth {girth} <= {q}"
    assert all(d0[v] <= T for v in adj)
    for v in adj:
        if d0[v] < T:
            assert len(adj[v]) >= max(0, rho - d0[v])
    # Check vertex-wise drop: outdeg(u) - outdeg(w) <= 1 for u -> w?
    max_drop = max(len(adj[u]) - len(adj[w]) for u in adj for w in adj[u])
    # Check each x in X: ball(x, T-1) size, nearest other head x' in X, and cycle through X
    ball_x_info = []
    next_head = {}
    for x in sorted(X):
        dx = bfs_dist(adj, x)
        bx = {v for v, d in dx.items() if d <= T - 1}
        other_heads = [(dx[xp], xp) for xp in X if xp != x and xp in bx]
        other_heads.sort()
        assert other_heads, f"Not Case 2 at {x}"
        next_head[x] = other_heads[0]
        ball_x_info.append((x, len(adj[x]), len(bx), len(other_heads), other_heads[0]))
    # Trace closed walk from nearest-head map
    cur = min(X)
    seen = {}
    seq = []
    while cur not in seen:
        seen[cur] = len(seq)
        seq.append(cur)
        cur = next_head[cur][1]
    cyc_heads = seq[seen[cur]:]
    cyc_legs = [next_head[x][0] for x in cyc_heads]
    # Check internal degrees on each layer
    outdegs_by_layer = [[len(adj[v]) for v in sorted(layers.get(i, []))] for i in range(T + 1)]
    # Check where vertices outside ball(x*, T-1) sit for best x*
    gamma = linear_bound(rho - 1, T - 1)
    print(f"  [q={q}, rho={rho}, T={T}] n={n}, bound={bnd}, slack={n-bnd:+d}, girth={girth}, layers={layer_sizes}")
    print(f"    outdegs_by_layer={outdegs_by_layer}, max_arc_drop={max_drop}")
    print(f"    |X|={len(X)}, gamma={gamma}, cyc_heads={cyc_heads} (legs={cyc_legs}, sum={sum(cyc_legs)})")
    print(f"    ball(x, T-1) info (x, deg, |ball|, #otherX, (dist, nearestX)): {ball_x_info}")
    # Check if there's a vertex with deg_in_ball_0 = 0 (acyclic?)
    sccs_size_gt1 = []
    for u in range(1, n):
        du = bfs_dist(adj, u)
        for w in range(1, n):
            if w != u and w in du and u in bfs_dist(adj, w):
                sccs_size_gt1.append(u)
                break
    print(f"    vertices on directed cycles ({len(sccs_size_gt1)}): {sccs_size_gt1}")


if __name__ == "__main__":
    print("=== PLAN A STEP 1: CASE 2 SOLVER SWEEP (q = 3..6) ===")
    cases = [
        # (q, rho, T)
        (3, 3, 2),
        (4, 3, 3),
        (4, 4, 3),
        (5, 3, 4),
        (5, 4, 4),
        (5, 5, 4),
        (6, 3, 5),
        (6, 4, 5),
        (6, 5, 5),
    ]
    for q, rho, T in cases:
        bnd = linear_bound(rho, T)
        # First check n = bnd - 1 (potential counterexample!)
        st_below, tm_below, adj_below = solve_case2(q, rho, T, bnd - 1, require_case2=True, timeout=15.0)
        print(f"\n(q={q}, rho={rho}, T={T}) bound={bnd}:")
        print(f"  n={bnd-1} (BELOW BOUND): {st_below} ({tm_below:.2f}s)")
        if adj_below is not None:
            print("  !!! COUNTEREXAMPLE FOUND !!!")
            analyze_graph(q, rho, T, adj_below)
            continue
        # Find minimum n >= bnd in Case 2
        found = False
        for n in range(bnd, bnd + 8):
            st, tm, adj = solve_case2(q, rho, T, n, require_case2=True, timeout=15.0)
            print(f"  n={n} (slack={n-bnd:+d}): {st} ({tm:.2f}s)")
            if adj is not None:
                analyze_graph(q, rho, T, adj)
                found = True
                break
            if st == "UNKNOWN":
                break
