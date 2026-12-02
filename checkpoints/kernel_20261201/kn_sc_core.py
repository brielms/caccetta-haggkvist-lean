"""
kn_sc_core.py -- Find the EXACT minimum order |K| of the Strongly Connected Core Obstruction:
  K is a strongly connected q-free digraph on m vertices,
  X = {0..l1-1} subset K with |X| >= rho,
  dist_K(X, y) = j < T - 1 => outdeg_K(y) >= max(0, rho - 1 - j),
  K = ball_K(X, T - 1) (optional? Test BOTH K = ball_K(X, T-1) and arbitrary K!).
Note: {v} u K has |H| = m + 1; compare m + 1 against bound(rho, T) = 1 + sum_{i<T} (rho-i)+.
"""
from collections import deque
from ortools.sat.python import cp_model


def linear_bound(rho, T):
    return 1 + sum(max(0, rho - i) for i in range(T))


def solve_sc_core(q, rho, T, m, require_ball_eq=True, timeout=15.0):
    """Search for strongly connected q-free K on {0..m-1} with X subset K (|X| >= rho),
    dist_K(X, y) = j < T-1 => outdeg_K(y) >= max(0, rho - 1 - j)."""
    model = cp_model.CpModel()
    A = [[None] * m for _ in range(m)]
    for i in range(m):
        for j in range(m):
            if i != j:
                A[i][j] = model.NewBoolVar(f"a_{i}_{j}")
    for i in range(m):
        for j in range(i + 1, m):
            model.Add(A[i][j] + A[j][i] <= 1)

    # X = {v : inX[v] = 1}; symmetry break: 0..rho-1 in X, rest sorted
    inX = [model.NewConstant(1) if v < rho else model.NewBoolVar(f"x_{v}") for v in range(m)]
    for v in range(rho, m - 1):
        model.Add(inX[v] >= inX[v + 1])

    # Strongly connected: every vertex reaches 0 AND 0 reaches every vertex!
    # Encode via spanning in-arborescence to 0 and out-arborescence from 0 (O(m^2) vars, super fast!)
    # Depth variables d_out[v] in 0..m-1, d_in[v] in 0..m-1
    d_out = [model.NewConstant(0)] + [model.NewIntVar(1, m - 1, f"do_{v}") for v in range(1, m)]
    d_in = [model.NewConstant(0)] + [model.NewIntVar(1, m - 1, f"di_{v}") for v in range(1, m)]
    for v in range(1, m):
        # parent in out-arborescence
        ps = []
        for u in range(m):
            if u == v:
                continue
            p = model.NewBoolVar(f"po_{u}_{v}")
            model.Add(p <= A[u][v])
            model.Add(d_out[v] >= d_out[u] + 1).OnlyEnforceIf(p)
            ps.append(p)
        model.Add(sum(ps) == 1)
        # child in in-arborescence
        cs = []
        for w in range(m):
            if w == v:
                continue
            c = model.NewBoolVar(f"pi_{v}_{w}")
            model.Add(c <= A[v][w])
            model.Add(d_in[v] >= d_in[w] + 1).OnlyEnforceIf(c)
            cs.append(c)
        model.Add(sum(cs) == 1)

    # BFS balls B[t][v] from X for t = 0..T-1
    B = [[None] * m for _ in range(T)]
    for v in range(m):
        B[0][v] = inX[v]
    for t in range(1, T):
        for v in range(m):
            if t == T - 1 and require_ball_eq:
                B[t][v] = model.NewConstant(1)
                preds = [B[t - 1][v]]
                for u in range(m):
                    if u == v:
                        continue
                    p = model.NewBoolVar(f"bp_{t}_{u}_{v}")
                    model.Add(p <= B[t - 1][u])
                    model.Add(p <= A[u][v])
                    preds.append(p)
                model.Add(sum(preds) >= 1)
            else:
                b = model.NewBoolVar(f"b_{t}_{v}")
                B[t][v] = b
                model.Add(b >= B[t - 1][v])
                preds = [B[t - 1][v]]
                for u in range(m):
                    if u == v:
                        continue
                    p = model.NewBoolVar(f"bp_{t}_{u}_{v}")
                    model.Add(p <= B[t - 1][u])
                    model.Add(p <= A[u][v])
                    model.Add(p >= B[t - 1][u] + A[u][v] - 1)
                    model.Add(b >= p)
                    preds.append(p)
                model.Add(b <= sum(preds))

    # Out-degree constraints
    for v in range(m):
        outdeg = sum(A[v][w] for w in range(m) if w != v)
        model.Add(outdeg >= 1)
        for t in range(0, T - 1):
            req = rho - 1 - t
            if req > 1:
                model.Add(outdeg >= 1 + (req - 1) * B[t][v])

    # Q-free on {0..m-1}
    R = {}
    for i in range(m):
        for j in range(m):
            if i != j:
                R[(1, i, j)] = A[i][j]
    for step in range(2, q):
        for i in range(m):
            for j in range(m):
                if i == j:
                    continue
                r = model.NewBoolVar(f"r_{step}_{i}_{j}")
                R[(step, i, j)] = r
                model.Add(r >= R[(step - 1, i, j)])
                for k in range(m):
                    if k == i or k == j:
                        continue
                    model.Add(r >= R[(step - 1, i, k)] + A[k][j] - 1)
    for i in range(m):
        for j in range(m):
            if i != j:
                model.Add(R[(q - 1, j, i)] + A[i][j] <= 1)

    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = timeout
    solver.parameters.num_search_workers = 4
    status = solver.Solve(model)
    st = solver.StatusName(status)
    if status in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        adj = {i: [j for j in range(m) if j != i and solver.Value(A[i][j]) == 1] for i in range(m)}
        X = [v for v in range(m) if solver.Value(inX[v]) == 1]
        return st, solver.WallTime(), (adj, X)
    return st, solver.WallTime(), None


if __name__ == "__main__":
    print("=== STRONGLY CONNECTED CORE OBSTRUCTION: MIN |K| ===", flush=True)
    cases = [
        (3, 3, 2),
        (4, 3, 3),
        (4, 4, 3),
        (5, 3, 4),
        (5, 4, 4),
        (5, 5, 4),
        (6, 3, 5),
        (6, 4, 5),
    ]
    for q, rho, T in cases:
        bnd = linear_bound(rho, T)  # target for |H| = |K| + 1, so target for |K| is bnd - 1
        print(f"\n(q={q}, rho={rho}, T={T}) target |K| >= {bnd - 1}:", flush=True)
        for m in range(bnd - 1, bnd + 6):
            st, tm, res = solve_sc_core(q, rho, T, m, require_ball_eq=False, timeout=10.0)
            print(f"  |K|={m} (|H|={m+1}, slack={m+1-bnd:+d}): {st} ({tm:.2f}s)", flush=True)
            if res is not None:
                adj, X = res
                degs = [len(adj[v]) for v in range(m)]
                print(f"    |X|={len(X)}, degs={degs}, adj={adj}", flush=True)
                break
            if st == "UNKNOWN":
                break
