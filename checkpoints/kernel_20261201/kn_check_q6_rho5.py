"""
Exact CP-SAT checks on the next open frontier cells outside rho*(rho+1) <= 4*q:
1. (q=6, rho=5, t=3, d=1): sl0_bound = 1 + 5 + 4 + 3 + 1 = 14 -> test n = 13 (counterexample to §2!)
2. (q=6, rho=5, t=3, d=2): sl0_bound = 1 + 5 + 4 + 3 + 2 = 15 -> test n = 14 (counterexample to §2!)
3. (q=6, rho=5, t=4, d=1): sl0_bound = 1 + 5 + 4 + 3 + 2 + 1 = 16 -> test n = 15 (counterexample to §2!)
4. (q=5, rho=5, t=3, d=1) at n = 14 (sl0_bound = 14, slack = 0) across all feasible layer shapes!
"""
import time
from ortools.sat.python import cp_model


def solve_sl0_shape(q, rho, t, d, shape, time_limit=25.0):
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
                A[u][v] = m.NewConstant(0)
            elif lv > lu + 1:
                A[u][v] = m.NewConstant(0)
            else:
                A[u][v] = m.NewBoolVar(f"a_{u}_{v}")

    for k in range(2, len(layers)):
        for v in layers[k]:
            m.AddBoolOr([A[u][v] for u in layers[k - 1]])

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

    # Symmetry breaking inside each layer
    for li in range(1, len(layers)):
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


def gen_shapes(rho, t, n):
    """All tuples (l_1, ..., l_t) with sum = n - 1, l_1 >= rho, l_i >= 1 (except trailing 0? No, if l_k=0 then smaller t, already handled!).
    Also enforce |B_2'| = l_1 + l_2 >= rho + (rho - 1) (proved by graded_linear_T_le_2!),
    and if t >= 4 enforce l_1 + l_2 + l_3 >= rho + (rho - 1) + (rho - 2) (proved by graded_linear_T_le_3!)."""
    rem = n - 1
    out = []
    def rec(i, left, cur):
        if i == t:
            if left == 0:
                out.append(tuple(cur))
            return
        lo = rho if i == 0 else 1
        # If i == 1, need cur[0] + l_2 >= 2*rho - 1
        if i == 1:
            lo = max(lo, 2 * rho - 1 - cur[0])
        if i == 2 and t >= 4:
            lo = max(lo, 3 * rho - 3 - cur[0] - cur[1])
        hi = left - (t - 1 - i)
        for v in range(lo, hi + 1):
            rec(i + 1, left - v, cur + [v])
    rec(0, rem, [])
    return out


if __name__ == "__main__":
    print("=== 1. (q=6, rho=5, t=3, d=1) at n=13 (below sl0_bound=14) ===")
    shapes = gen_shapes(5, 3, 13)
    print(f"  {len(shapes)} valid shapes: {shapes}")
    for sh in shapes:
        st, dt = solve_sl0_shape(6, 5, 3, 1, sh, time_limit=15.0)
        print(f"    {sh}: {st} ({dt:.2f}s)")

    print("\n=== 2. (q=6, rho=5, t=3, d=2) at n=14 (below sl0_bound=15) ===")
    shapes = gen_shapes(5, 3, 14)
    print(f"  {len(shapes)} valid shapes: {shapes}")
    for sh in shapes:
        st, dt = solve_sl0_shape(6, 5, 3, 2, sh, time_limit=15.0)
        print(f"    {sh}: {st} ({dt:.2f}s)")

    print("\n=== 3. (q=6, rho=5, t=4, d=1) at n=15 (below sl0_bound=16) ===")
    shapes = gen_shapes(5, 4, 15)
    print(f"  {len(shapes)} valid shapes: {shapes}")
    for sh in shapes:
        st, dt = solve_sl0_shape(6, 5, 4, 1, sh, time_limit=15.0)
        print(f"    {sh}: {st} ({dt:.2f}s)")

    print("\n=== 4. (q=5, rho=5, t=3, d=1) at n=14 (AT sl0_bound=14, slack=0) ===")
    shapes = gen_shapes(5, 3, 14)
    print(f"  {len(shapes)} valid shapes: {shapes}")
    for sh in shapes:
        st, dt = solve_sl0_shape(5, 5, 3, 1, sh, time_limit=10.0)
        print(f"    {sh}: {st} ({dt:.2f}s)")
        if st == "SAT":
            print("    >>> FOUND SLACK=0 GRAPH FOR (5,5,3,1)!")
            break
