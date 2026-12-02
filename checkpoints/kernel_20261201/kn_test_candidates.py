"""
kn_test_candidates.py -- Fast CP-SAT testing of candidate strengthened induction statements
for PLAN_A_strip_kernel.md Step 2:
  1. SGL_q (Set-Graded Linear Law):
     |ball_H(S, T)| >= min(|S|, q) + sum_{i < T} (rho - i)_+
     for q-free H, nonempty S, rho <= q, T <= q - 1.
  2. PVGL / T = q (dropping T <= q - 1 to T = q, i.e. m = 0 in VGL):
     |ball_H(v, q)| >= 1 + q*(q+1)/2 for q-free H, rho = q.
  3. VGL (Vertex-wise 1-Lipschitz potential p : H -> N with m <= p(x) <= q,
     x -> y => p(x) <= p(y) + 1, p(x) > m => outdeg(x) >= p(x)):
     |H| >= 1 + sum_{k = m+1}^{max p} k.
  4. Resolve (q=5, rho=5, T=4) at n=14 (below bound 15) with fast layer encoding.
"""
from collections import deque
from ortools.sat.python import cp_model


def linear_sum(rho, T):
    return sum(max(0, rho - i) for i in range(T))


def solve_sgl(q, rho, T, s_size, n, timeout=15.0):
    """Search for q-free H on {0..n-1} with S = {0..s_size-1}, H = ball(S, T),
    dist(S, y) = i < T => outdeg(y) >= max(0, rho - i)."""
    model = cp_model.CpModel()
    A = [[None] * n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            if i != j:
                A[i][j] = model.NewBoolVar(f"a_{i}_{j}")
    # No 2-cycles
    for i in range(n):
        for j in range(i + 1, n):
            model.Add(A[i][j] + A[j][i] <= 1)

    # BFS balls B[t][v] from S = {0..s_size-1}
    B = [[None] * n for _ in range(T + 1)]
    for v in range(n):
        B[0][v] = model.NewConstant(1 if v < s_size else 0)
    for t in range(1, T + 1):
        for v in range(n):
            if v < s_size:
                B[t][v] = model.NewConstant(1)
            elif t == T:
                B[t][v] = model.NewConstant(1)
                preds = [B[t - 1][v]]
                for u in range(n):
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
                for u in range(n):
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
    for v in range(n):
        outdeg = sum(A[v][w] for w in range(n) if w != v)
        if v < s_size:
            model.Add(outdeg >= rho)
        else:
            for t in range(1, T):
                req = rho - t
                if req > 0:
                    model.Add(outdeg >= req * B[t][v])

    # Q-free on {0..n-1}
    R = {}
    for i in range(n):
        for j in range(n):
            if i != j:
                R[(1, i, j)] = A[i][j]
    for step in range(2, q):
        for i in range(n):
            for j in range(n):
                if i == j:
                    continue
                r = model.NewBoolVar(f"r_{step}_{i}_{j}")
                R[(step, i, j)] = r
                model.Add(r >= R[(step - 1, i, j)])
                for k in range(n):
                    if k == i or k == j:
                        continue
                    model.Add(r >= R[(step - 1, i, k)] + A[k][j] - 1)
    for i in range(n):
        for j in range(n):
            if i != j:
                model.Add(R[(q - 1, j, i)] + A[i][j] <= 1)

    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = timeout
    solver.parameters.num_search_workers = 4
    status = solver.Solve(model)
    st = solver.StatusName(status)
    if status in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        adj = {i: [j for j in range(n) if j != i and solver.Value(A[i][j]) == 1] for i in range(n)}
        return st, solver.WallTime(), adj
    return st, solver.WallTime(), None


def solve_vgl(q, rho, m, n, timeout=15.0):
    """Search for q-free H on {0..n-1} with vertex potential p[v] in m..rho,
    p[0] = rho, A[u][w]=1 => p[u] <= p[w] + 1, p[v] > m => outdeg(v) >= p[v]."""
    model = cp_model.CpModel()
    A = [[None] * n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            if i != j:
                A[i][j] = model.NewBoolVar(f"a_{i}_{j}")
    for i in range(n):
        for j in range(i + 1, n):
            model.Add(A[i][j] + A[j][i] <= 1)

    P = [model.NewIntVar(m, rho, f"p_{v}") for v in range(n)]
    model.Add(P[0] == rho)
    # Symmetry break: P nonincreasing
    for v in range(n - 1):
        model.Add(P[v] >= P[v + 1])

    # 1-Lipschitz along arcs
    for u in range(n):
        for w in range(n):
            if u != w:
                model.Add(P[u] <= P[w] + 1 + (rho - m) * (1 - A[u][w]))

    # Degree constraint: p[v] > m => outdeg(v) >= p[v]
    for v in range(n):
        outdeg = sum(A[v][w] for w in range(n) if w != v)
        gt = model.NewBoolVar(f"gt_{v}")
        model.Add(P[v] >= m + 1).OnlyEnforceIf(gt)
        model.Add(P[v] <= m).OnlyEnforceIf(gt.Not())
        model.Add(outdeg >= P[v]).OnlyEnforceIf(gt)

    # Q-free
    R = {}
    for i in range(n):
        for j in range(n):
            if i != j:
                R[(1, i, j)] = A[i][j]
    for step in range(2, q):
        for i in range(n):
            for j in range(n):
                if i == j:
                    continue
                r = model.NewBoolVar(f"r_{step}_{i}_{j}")
                R[(step, i, j)] = r
                model.Add(r >= R[(step - 1, i, j)])
                for k in range(n):
                    if k == i or k == j:
                        continue
                    model.Add(r >= R[(step - 1, i, k)] + A[k][j] - 1)
    for i in range(n):
        for j in range(n):
            if i != j:
                model.Add(R[(q - 1, j, i)] + A[i][j] <= 1)

    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = timeout
    solver.parameters.num_search_workers = 4
    status = solver.Solve(model)
    st = solver.StatusName(status)
    if status in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        adj = {i: [j for j in range(n) if j != i and solver.Value(A[i][j]) == 1] for i in range(n)}
        pvals = [solver.Value(P[i]) for i in range(n)]
        return st, solver.WallTime(), (adj, pvals)
    return st, solver.WallTime(), None


if __name__ == "__main__":
    print("=== 1. TESTING SGL_q: |ball(S, T)| >= min(|S|, q) + sum_{i<T} (rho-i)+ ===", flush=True)
    sgl_cases = [
        (3, 3, 2, 2), (3, 3, 2, 3), (3, 3, 2, 4),
        (4, 3, 2, 3), (4, 3, 2, 4), (4, 3, 3, 2), (4, 3, 3, 3), (4, 3, 3, 4),
        (4, 4, 2, 2), (4, 4, 2, 3), (4, 4, 2, 4), (4, 4, 3, 2), (4, 4, 3, 3), (4, 4, 3, 4),
        (5, 3, 2, 4), (5, 3, 2, 5), (5, 3, 3, 5),
        (5, 4, 2, 4), (5, 4, 2, 5), (5, 4, 3, 2),
    ]
    for q, rho, T, s_size in sgl_cases:
        bnd = min(s_size, q) + linear_sum(rho, T)
        st, tm, adj = solve_sgl(q, rho, T, s_size, bnd - 1, timeout=10.0)
        print(f"  SGL_q (q={q}, rho={rho}, T={T}, |S|={s_size}) bnd={bnd}, n={bnd-1}: {st} ({tm:.2f}s)", flush=True)
        if adj is not None:
            print(f"    !!! SGL_q COUNTEREXAMPLE: adj={adj}", flush=True)

    print("\n=== 2. TESTING VGL (including m=0, i.e. T=q!) ===", flush=True)
    vgl_cases = [
        # (q, rho, m) -> bound = 1 + sum_{k=m+1..rho} k
        (3, 3, 0),  # T=3=q, bnd=7
        (3, 3, 1),  # T=2, bnd=6
        (4, 4, 0),  # T=4=q, bnd=11
        (4, 4, 1),  # T=3, bnd=10
        (4, 3, 0),  # T=3, bnd=7
        (5, 4, 0),  # T=4, bnd=11
        (5, 5, 1),  # T=4, bnd=15
        (5, 5, 0),  # T=5=q, bnd=16
    ]
    for q, rho, m in vgl_cases:
        bnd = 1 + sum(range(m + 1, rho + 1))
        st, tm, res = solve_vgl(q, rho, m, bnd - 1, timeout=15.0)
        print(f"  VGL (q={q}, rho={rho}, m={m}) bnd={bnd}, n={bnd-1}: {st} ({tm:.2f}s)", flush=True)
        if res is not None:
            adj, pvals = res
            print(f"    !!! VGL COUNTEREXAMPLE: p={pvals}, adj={adj}", flush=True)
