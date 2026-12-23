#!/usr/bin/env python3
"""
Exact lossless CP-SAT test of non-Eulerian 6-out-regular TF digraphs on n = 19 (d = 6, z = 1).
Note: z >= 2 is impossible since every u in O(0) (size 6) would have internal out-degree >= 2,
violating CH(3) on n = 6 (3*2 = 6 = n -> Wait: CH(3) says min d^+ < n/3 = 2, so min d^+ <= 1!).
Hence z = 1 is the ONLY possible max-in-degree excess at d = 6!

Lossless symmetry breaking on O(0) = {1..6} (min internal out-degree >= 1, TF -> shortest cycle has length 4, 5, or 6):
  Case A: O(0) contains a directed 4-cycle 1->2->3->4->1
  Case B: O(0) has NO directed 4-cycle and contains a directed 5-cycle 1->2->3->4->5->1
  Case C: O(0) has NO directed 4- or 5-cycle and contains a directed 6-cycle 1->2->3->4->5->6->1
"""
import time
import numpy as np
from ortools.sat.python import cp_model
from check_3d_plus_1_rigidity import analyze_witness


def run_n19_case(cycle_len, require_sat=False, time_limit=30.0):
    d = 6
    z = 1
    n = 19
    t0 = time.time()
    m = cp_model.CpModel()
    a = {(i, j): (m.NewConstant(0) if i == j else m.NewBoolVar(f"a_{i}_{j}")) for i in range(n) for j in range(n)}

    for i in range(n):
        for j in range(i + 1, n):
            m.Add(a[i, j] + a[j, i] <= 1)

    O0 = list(range(1, 7))
    I0 = list(range(7, 14))   # size 7
    G0 = list(range(14, 19))  # size 5

    for j in O0:
        m.Add(a[0, j] == 1); m.Add(a[j, 0] == 0)
    for j in I0:
        m.Add(a[0, j] == 0); m.Add(a[j, 0] == 1)
    for j in G0:
        m.Add(a[0, j] == 0); m.Add(a[j, 0] == 0)
    for i in O0:
        for j in I0:
            m.Add(a[i, j] == 0)

    for i in range(n):
        m.Add(sum(a[i, j] for j in range(n) if j != i) == d)
    for i in range(1, n):
        m.Add(sum(a[j, i] for j in range(n) if j != i) <= d + z)

    for i in range(n):
        for j in range(i + 1, n):
            for k in range(i + 1, n):
                if j != k:
                    m.Add(a[i, j] + a[j, k] + a[k, i] <= 2)

    # Pin shortest directed cycle in O0 of length cycle_len on 1..cycle_len
    for idx in range(cycle_len):
        u = 1 + idx
        v = 1 + ((idx + 1) % cycle_len)
        m.Add(a[u, v] == 1)

    if cycle_len >= 5:
        # Forbid all directed 4-cycles in O0
        for v1 in O0:
            for v2 in O0:
                if v2 == v1: continue
                for v3 in O0:
                    if v3 in (v1, v2): continue
                    for v4 in O0:
                        if v4 in (v1, v2, v3): continue
                        if v1 < v2 and v1 < v3 and v1 < v4:
                            m.Add(a[v1, v2] + a[v2, v3] + a[v3, v4] + a[v4, v1] <= 3)

    # Order G0 by in-degree from O0 (lossless!)
    for idx in range(len(G0) - 1):
        g1, g2 = G0[idx], G0[idx + 1]
        m.Add(sum(a[u, g1] for u in O0) >= sum(a[u, g2] for u in O0))

    # Order I0 by in-degree from G0 (lossless!)
    for idx in range(len(I0) - 1):
        u1, u2 = I0[idx], I0[idx + 1]
        m.Add(sum(a[g, u1] for g in G0) >= sum(a[g, u2] for g in G0))

    if require_sat:
        for i in range(n):
            for j in range(n):
                if i == j: continue
                p2 = []
                for k in range(n):
                    if k == i or k == j: continue
                    w = m.NewBoolVar(f"p2_{i}_{k}_{j}")
                    m.Add(w <= a[i, k]); m.Add(w <= a[k, j])
                    p2.append(w)
                m.Add(a[i, j] + a[j, i] + sum(p2) >= 1)

    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = time_limit
    solver.parameters.num_search_workers = 8
    status = solver.Solve(m)
    st = solver.StatusName(status)
    print(f"[n=19, d=6, z=1, O0_cyc={cycle_len}, sat={require_sat}] -> {st} ({time.time()-t0:.2f}s)", flush=True)
    if status in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        A = np.array([[solver.Value(a[i, j]) for j in range(n)] for i in range(n)], dtype=int)
        return analyze_witness(A, f"n19_cyc{cycle_len}_sat{require_sat}")
    return None


if __name__ == "__main__":
    for sat in [False]:
        for cl in [4, 5, 6]:
            w = run_n19_case(cl, require_sat=sat, time_limit=25.0)
            if w is not None:
                print(">>> FOUND NON-EULERIAN n=19 (d=6) WITNESS!! <<<", flush=True)
                break
