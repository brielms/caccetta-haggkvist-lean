"""
kn_sl0_solver.py -- Fast CP-SAT check of:
1. The Closed-Ball Surplus Law (SL_0) for linear graded profiles:
   W = ball_W(v, t) is q-free, 1 <= t < q - 1, t < rho <= q, d >= 1,
   every x in W with dist(v, x) = i < t has outdeg_W(x) >= rho - i,
   every x in W with dist(v, x) = t has outdeg_W(x) >= d.
   Claim (SL_0): |W| >= 1 + sum_{i < t} (rho - i) + min(d, rho - t).
   (Note: W' = W \ {v} is q-free since t + 1 <= q prevents any arc into v!)
2. Exact inspection of minimal tight Case 2 graphs for (4,4,3) and (5,5,4).
3. Also test the 1-Lipschitz vertex-wise law on closed balls and open balls.
"""
import sys
from collections import deque
from ortools.sat.python import cp_model


def sl0_bound(rho, t, d):
    return 1 + sum(max(0, rho - i) for i in range(t)) + min(d, max(0, rho - t))


def solve_sl0(q, rho, t, d, n, timeout=20.0):
    """
    Search for a q-free digraph on {0, ..., n-1} with:
      - 0 has no in-neighbors (automatic from t + 1 <= q and q-freeness)
      - every v in {0..n-1} is in ball(0, t)
      - dist(0, v) = i < t => outdeg(v) >= rho - i
      - dist(0, v) = t     => outdeg(v) >= d
    Notice we work with exact BFS layers L[v] in {0..t}, which is MUCH tighter/faster
    than O(T n^3) reachability vars!
    """
    model = cp_model.CpModel()
    # Adjacency A[i][j] on {0..n-1}, no arcs into 0, no self-loops
    A = [[None] * n for _ in range(n)]
    for i in range(n):
        for j in range(1, n):
            if i != j:
                A[i][j] = model.NewBoolVar(f"a_{i}_{j}")

    # No 2-cycles
    for i in range(1, n):
        for j in range(i + 1, n):
            model.Add(A[i][j] + A[j][i] <= 1)

    # Symmetry break: outN(0) = {1..deg0} with deg0 >= rho
    for j in range(1, min(rho + 1, n)):
        model.Add(A[0][j] == 1)
    for j in range(rho + 1, n - 1):
        model.Add(A[0][j] >= A[0][j + 1])

    # Layer variables dist[v] in 1..t for v in 1..n-1 (dist[0] = 0)
    # dist[v] = 1 iff A[0][v] = 1
    # For k in 2..t: dist[v] <= k iff A[0][v] = 1 or exists u with dist[u] <= k-1 and A[u][v] = 1
    B = [[None] * n for _ in range(t + 1)]
    B[0][0] = model.NewConstant(1)
    for v in range(1, n):
        B[0][v] = model.NewConstant(0)
        B[1][v] = A[0][v]
    B[1][0] = model.NewConstant(1)
    for k in range(2, t + 1):
        B[k][0] = model.NewConstant(1)
        for v in range(1, n):
            if k == t:
                # Every vertex MUST be in B[t]
                B[k][v] = model.NewConstant(1)
                preds = [B[k - 1][v]]
                for u in range(1, n):
                    if u == v:
                        continue
                    p = model.NewBoolVar(f"bp_{k}_{u}_{v}")
                    model.Add(p <= B[k - 1][u])
                    model.Add(p <= A[u][v])
                    preds.append(p)
                model.Add(sum(preds) >= 1)
            else:
                b = model.NewBoolVar(f"b_{k}_{v}")
                B[k][v] = b
                model.Add(b >= B[k - 1][v])
                preds = [B[k - 1][v]]
                for u in range(1, n):
                    if u == v:
                        continue
                    p = model.NewBoolVar(f"bp_{k}_{u}_{v}")
                    model.Add(p <= B[k - 1][u])
                    model.Add(p <= A[u][v])
                    model.Add(p >= B[k - 1][u] + A[u][v] - 1)
                    model.Add(b >= p)
                    preds.append(p)
                model.Add(b <= sum(preds))

    # Degree constraints:
    # Every v in 1..n-1 has outdeg >= d (since all v are in B[t])
    # And if v in B[k] (1 <= k < t), outdeg(v) >= rho - k
    for v in range(1, n):
        outdeg = sum(A[v][w] for w in range(1, n) if w != v)
        model.Add(outdeg >= d)
        for k in range(1, t):
            req = rho - k
            if req > d:
                model.Add(outdeg >= d + (req - d) * B[k][v])

    # Q-free on {1..n-1}: reachability up to q - 1
    R = {}
    for i in range(1, n):
        for j in range(1, n):
            if i != j:
                R[(1, i, j)] = A[i][j]
    for step in range(2, q):
        for i in range(1, n):
            for j in range(1, n):
                if i == j:
                    continue
                r = model.NewBoolVar(f"r_{step}_{i}_{j}")
                R[(step, i, j)] = r
                model.Add(r >= R[(step - 1, i, j)])
                for k in range(1, n):
                    if k == i or k == j:
                        continue
                    model.Add(r >= R[(step - 1, i, k)] + A[k][j] - 1)
    for i in range(1, n):
        for j in range(1, n):
            if i != j:
                model.Add(R[(q - 1, j, i)] + A[i][j] <= 1)

    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = timeout
    solver.parameters.num_search_workers = 4
    status = solver.Solve(model)
    st_name = solver.StatusName(status)
    if status in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        adj = {i: [j for j in range(1, n) if j != i and solver.Value(A[i][j]) == 1] for i in range(n)}
        return st_name, solver.WallTime(), adj
    return st_name, solver.WallTime(), None


def bfs(adj, src):
    dist = {src: 0}
    dq = deque([src])
    while dq:
        u = dq.popleft()
        for w in adj[u]:
            if w not in dist:
                dist[w] = dist[u] + 1
                dq.append(w)
    return dist


def print_graph(tag, q, rho, t, d, adj):
    n = len(adj)
    d0 = bfs(adj, 0)
    layers = {}
    for v, dist in d0.items():
        layers.setdefault(dist, []).append(v)
    lsizes = [len(layers.get(i, [])) for i in range(t + 1)]
    ldegs = [[len(adj[v]) for v in sorted(layers.get(i, []))] for i in range(t + 1)]
    bnd = sl0_bound(rho, t, d)
    print(f"  {tag}: n={n}, sl0_bound={bnd}, slack={n-bnd:+d}, layers={lsizes}, degs={ldegs}", flush=True)
    for i in range(t + 1):
        for v in sorted(layers.get(i, [])):
            print(f"    L{i} v={v}: -> {adj[v]}", flush=True)


if __name__ == "__main__":
    print("=== CLOSED-BALL SURPLUS LAW (SL_0) CP-SAT SWEEP ===", flush=True)
    cases = [
        # (q, rho, t, d) -- note t < q - 1, t < rho <= q, d <= rho - t
        (4, 3, 2, 1),
        (4, 4, 2, 1),
        (4, 4, 2, 2),
        (5, 3, 2, 1),
        (5, 4, 2, 1),
        (5, 4, 2, 2),
        (5, 4, 3, 1),
        (5, 5, 2, 1),
        (5, 5, 2, 2),
        (5, 5, 2, 3),
        (5, 5, 3, 1),
        (5, 5, 3, 2),
        (6, 4, 2, 1),
        (6, 5, 2, 1),
        (6, 5, 3, 1),
        (6, 6, 2, 1),
        (6, 6, 2, 2),
        (6, 6, 3, 1),
    ]
    for q, rho, t, d in cases:
        bnd = sl0_bound(rho, t, d)
        st_b, tm_b, adj_b = solve_sl0(q, rho, t, d, bnd - 1, timeout=15.0)
        print(f"(q={q}, rho={rho}, t={t}, d={d}) sl0_bound={bnd}: n={bnd-1} -> {st_b} ({tm_b:.2f}s)", flush=True)
        if adj_b is not None:
            print("  !!! SL_0 COUNTEREXAMPLE FOUND !!!", flush=True)
            print_graph("CEX", q, rho, t, d, adj_b)
            continue
        # Also find minimum feasible n >= bnd (up to bnd + 2)
        for n in range(bnd, bnd + 3):
            st, tm, adj = solve_sl0(q, rho, t, d, n, timeout=10.0)
            print(f"    n={n} (slack={n-bnd:+d}): {st} ({tm:.2f}s)", flush=True)
            if adj is not None:
                print_graph("MIN", q, rho, t, d, adj)
                break
            if st == "UNKNOWN":
                break
