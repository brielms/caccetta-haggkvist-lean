"""
kn_test_clgl.py -- Test CLGL (Cyclic Linear Graded Ball Law):
  If q-free H = ball_H(v, T) (rho <= q, T <= q - 1, dist(v,y)=i<T => outdeg(y) >= (rho-i)+)
  CONTAINS A DIRECTED CYCLE, then
    |H| >= 1 + q + sum_{i = 1}^{T - 1} (rho - i)+.
Also check the control families from PLAN_A_strip_kernel.md Step 2 for VGL, SGL_q, CLGL!
"""
from collections import deque
from ortools.sat.python import cp_model


def clgl_bound(q, rho, T):
    return 1 + q + sum(max(0, rho - i) for i in range(1, T))


def solve_cyclic_ball(q, rho, T, n, timeout=15.0):
    """Search for q-free H = ball(0, T) on {0..n-1} with linear profile (rho-i)+
    that CONTAINS AT LEAST ONE DIRECTED CYCLE (equivalently, some nonempty subset S
    of {1..n-1} has every vertex in S pointing to some vertex in S!)."""
    model = cp_model.CpModel()
    A = [[None] * n for _ in range(n)]
    for i in range(n):
        for j in range(1, n):
            if i != j:
                A[i][j] = model.NewBoolVar(f"a_{i}_{j}")
    for i in range(1, n):
        for j in range(i + 1, n):
            model.Add(A[i][j] + A[j][i] <= 1)

    # Symmetry break on N+(0)
    for j in range(1, min(rho + 1, n)):
        model.Add(A[0][j] == 1)
    for j in range(rho + 1, n - 1):
        model.Add(A[0][j] >= A[0][j + 1])

    # Require a directed cycle in {1..n-1}: exists nonempty subset C subset {1..n-1}
    # such that every v in C has >= 1 out-neighbor in C!
    inC = [None] + [model.NewBoolVar(f"c_{v}") for v in range(1, n)]
    model.Add(sum(inC[1:]) >= q + 1)
    for v in range(1, n):
        arcs_in_C = []
        for w in range(1, n):
            if w == v:
                continue
            p = model.NewBoolVar(f"ca_{v}_{w}")
            model.Add(p <= A[v][w])
            model.Add(p <= inC[w])
            arcs_in_C.append(p)
        model.Add(sum(arcs_in_C) >= inC[v])

    # BFS balls B[t][v]
    B = [[None] * n for _ in range(T + 1)]
    B[0][0] = model.NewConstant(1)
    for v in range(1, n):
        B[0][v] = model.NewConstant(0)
        B[1][v] = A[0][v]
    B[1][0] = model.NewConstant(1)
    for t in range(2, T + 1):
        B[t][0] = model.NewConstant(1)
        for v in range(1, n):
            if t == T:
                B[t][v] = model.NewConstant(1)
                preds = [B[t - 1][v]]
                for u in range(1, n):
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

    # Linear profile
    for v in range(1, n):
        outdeg = sum(A[v][w] for w in range(1, n) if w != v)
        for t in range(1, T):
            req = rho - t
            if req > 0:
                model.Add(outdeg >= req * B[t][v])

    # Q-free on {1..n-1}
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
    st = solver.StatusName(status)
    if status in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        adj = {i: [j for j in range(1, n) if j != i and solver.Value(A[i][j]) == 1] for i in range(n)}
        return st, solver.WallTime(), adj
    return st, solver.WallTime(), None


if __name__ == "__main__":
    print("=== TESTING CLGL (ANY DIRECTED CYCLE IN ball(v, T)) ===", flush=True)
    cases = [
        (4, 2, 3), (4, 3, 2), (4, 3, 3), (4, 4, 3),
        (5, 2, 4), (5, 3, 3), (5, 3, 4), (5, 4, 3), (5, 4, 4),
        (6, 3, 4), (6, 3, 5), (6, 4, 4), (6, 4, 5),
    ]
    for q, rho, T in cases:
        bnd = clgl_bound(q, rho, T)
        st, tm, adj = solve_cyclic_ball(q, rho, T, bnd - 1, timeout=15.0)
        print(f"  CLGL (q={q}, rho={rho}, T={T}) clgl_bnd={bnd}, n={bnd-1}: {st} ({tm:.2f}s)", flush=True)
        if adj is not None:
            print(f"    !!! CLGL COUNTEREXAMPLE: adj={adj}", flush=True)
