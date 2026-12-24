#!/usr/bin/env python3
"""
Stage 3 Colab Pre-Strike Kill-Gate #2 (DATG v10 — Exact CP-SAT):
  Part A: Exact small-n CP-SAT sweep for Unweighted Eulerian EQC(2) (|A| > |H_2 \\ A|)
          across QFree(2) (n=5..14), QFree(3) (n=6..15), QFree(4) (n=7..16).
  Part B: Neon #3's first open L03(3) separator:
          q=3, d=6, n=19, QFree(3), d^+(v)=6 for all v, d^-(0) >= 7 (split cleanly into
          d^-(0) >= 8, d^-(0) = 7 with e(O_0) <= 6, and the exact open subcase d^-(0) = 7 with e(O_0) >= 7).

Spoof-proof with mandatory FEASIBLE and INFEASIBLE positive controls.
"""

import json
import os
import time
from ortools.sat.python import cp_model


def verify_eqc2_solution(A, q):
    n = len(A)
    for i in range(n):
        assert A[i][i] == 0
        for j in range(i + 1, n):
            assert A[i][j] + A[j][i] <= 1
    outd = [sum(A[i]) for i in range(n)]
    ind = [sum(A[j][i] for j in range(n)) for i in range(n)]
    assert outd == ind, (outd, ind)
    if q >= 3:
        for i in range(n):
            for j in range(n):
                if A[i][j]:
                    for k in range(n):
                        assert not (A[j][k] and A[k][i])
    if q >= 4:
        for i in range(n):
            for j in range(n):
                if A[i][j]:
                    for k in range(n):
                        if A[j][k]:
                            for l in range(n):
                                assert not (A[k][l] and A[l][i])
    m = sum(outd)
    h2 = 0
    for i in range(n):
        for j in range(n):
            if i == j:
                continue
            if A[i][j] or any(A[i][k] and A[k][j] for k in range(n)):
                h2 += 1
    return m, h2, 2 * m - h2


def solve_eqc2_cpsat(n, q, enforce_eulerian=True, time_limit=30.0, workers=8):
    model = cp_model.CpModel()
    A = [[model.NewBoolVar(f"a_{i}_{j}") if i != j else 0 for j in range(n)] for i in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            model.Add(A[i][j] + A[j][i] <= 1)

    if enforce_eulerian:
        degs = [model.NewIntVar(0, (n - 1) // 2, f"d_{i}") for i in range(n)]
        for i in range(n):
            model.Add(sum(A[i][j] for j in range(n) if j != i) == degs[i])
            model.Add(sum(A[j][i] for j in range(n) if j != i) == degs[i])
        # Symmetry breaking: sort vertices by degree descending
        for i in range(n - 1):
            model.Add(degs[i] >= degs[i + 1])

    # H2[i][j] = 1 iff A[i][j] == 1 OR exists k with A[i][k] == 1 and A[k][j] == 1
    # We want to MAXIMIZE 2*|A| - |H2|, i.e. find 2*|A| - |H2| >= 1,
    # so we need UPPER bounds on H2 (no, LOWER bounds on H2 so solver can't cheat by setting H2=0!).
    H2 = [[model.NewBoolVar(f"h_{i}_{j}") if i != j else 0 for j in range(n)] for i in range(n)]
    for i in range(n):
        for j in range(n):
            if i == j:
                continue
            model.Add(H2[i][j] >= A[i][j])
            for k in range(n):
                if k != i and k != j:
                    model.Add(H2[i][j] >= A[i][k] + A[k][j] - 1)

    if q >= 3:
        for i in range(n):
            for j in range(n):
                if i != j:
                    model.Add(H2[i][j] + A[j][i] <= 1)
    if q >= 4:
        for i in range(n):
            for j in range(i + 1, n):
                model.Add(H2[i][j] + H2[j][i] <= 1)

    sum_A = sum(A[i][j] for i in range(n) for j in range(n) if i != j)
    sum_H2 = sum(H2[i][j] for i in range(n) for j in range(n) if i != j)
    model.Add(2 * sum_A >= sum_H2 + 1)

    solver = cp_model.CpSolver()
    solver.parameters.num_search_workers = workers
    solver.parameters.max_time_in_seconds = time_limit
    t0 = time.time()
    st = solver.Solve(model)
    elapsed = round(time.time() - t0, 3)
    name = solver.StatusName(st)
    sol = None
    if st in (cp_model.FEASIBLE, cp_model.OPTIMAL):
        A_sol = [[int(solver.Value(A[i][j])) if i != j else 0 for j in range(n)] for i in range(n)]
        if enforce_eulerian:
            m, h2, diff = verify_eqc2_solution(A_sol, q)
        else:
            m = sum(sum(r) for r in A_sol)
            h2 = sum(1 for i in range(n) for j in range(n) if i != j and (A_sol[i][j] or any(A_sol[i][k] and A_sol[k][j] for k in range(n))))
            diff = 2 * m - h2
        sol = {"m": m, "h2": h2, "diff": diff, "A": A_sol}
    return {"n": n, "q": q, "eulerian": enforce_eulerian, "status": name, "elapsed": elapsed, "solution": sol}


def solve_l03_q3(d, min_in0=None, exact_in0=None, eo0_min=None, eo0_max=None,
                 require_full_OG=False, time_limit=120.0, workers=8):
    n = 3 * d + 1
    model = cp_model.CpModel()
    A = [[model.NewBoolVar(f"a_{i}_{j}") if i != j else 0 for j in range(n)] for i in range(n)]

    # Oriented
    for i in range(n):
        for j in range(i + 1, n):
            model.Add(A[i][j] + A[j][i] <= 1)

    # d-out-regular
    for i in range(n):
        model.Add(sum(A[i][j] for j in range(n) if j != i) == d)

    # Triangle-free (QFree(3)): for each ordered triple i < j, i < l, j != l
    for i in range(n):
        for j in range(i + 1, n):
            for l in range(i + 1, n):
                if j != l:
                    model.Add(A[i][j] + A[j][l] + A[l][i] <= 2)

    # Fix vertex 0: O_0 = {1..d}, I_0 at the end of {d+1..n-1}
    for j in range(1, d + 1):
        model.Add(A[0][j] == 1)
    for j in range(d + 1, n):
        model.Add(A[0][j] == 0)

    if exact_in0 is not None:
        g_size = n - 1 - d - exact_in0
        g_start = d + 1
        g_end = d + 1 + g_size  # exclusive
        for j in range(g_start, g_end):
            model.Add(A[j][0] == 0)
        for j in range(g_end, n):
            model.Add(A[j][0] == 1)
        # Note: since O_0 and I_0 are triangle-free with 0, NO arc from O_0 to I_0!
        for u in range(1, d + 1):
            for v in range(g_end, n):
                model.Add(A[u][v] == 0)
        # Symmetry breaking inside O_0, G_0, I_0:
        # Sort O_0 by internal out-degree inside O_0 (valid permutation within O_0)
        for u in range(1, d):
            model.Add(
                sum(A[u][w] for w in range(1, d + 1) if w != u)
                >= sum(A[u + 1][w] for w in range(1, d + 1) if w != u + 1)
            )
        # Sort G_0 by in-degree from O_0
        for g in range(g_start, g_end - 1):
            model.Add(
                sum(A[u][g] for u in range(1, d + 1))
                >= sum(A[u][g + 1] for u in range(1, d + 1))
            )
        # Sort I_0 by out-degree into O_0
        for v in range(g_end, n - 1):
            model.Add(
                sum(A[v][u] for u in range(1, d + 1))
                >= sum(A[v + 1][u] for u in range(1, d + 1))
            )
        if require_full_OG:
            for u in range(1, d + 1):
                for g in range(g_start, g_end):
                    model.Add(A[u][g] == 1)
    elif min_in0 is not None:
        # Force I_0 contains {n - min_in0 .. n - 1}, and sort the remaining {d+1..n-min_in0-1}
        i_start = n - min_in0
        for j in range(i_start, n):
            model.Add(A[j][0] == 1)
            for u in range(1, d + 1):
                model.Add(A[u][j] == 0)
        # Sort O_0 by internal out-degree
        for u in range(1, d):
            model.Add(
                sum(A[u][w] for w in range(1, d + 1) if w != u)
                >= sum(A[u + 1][w] for w in range(1, d + 1) if w != u + 1)
            )
        # Vertex 0 achieves MAXIMUM in-degree (without loss of generality!)
        in0 = sum(A[j][0] for j in range(1, n))
        for v in range(1, n):
            model.Add(sum(A[j][v] for j in range(n) if j != v) <= in0)

    if exact_in0 is not None:
        # WLOG vertex 0 achieves maximum in-degree if we're searching by exact max in-degree
        for v in range(1, n):
            model.Add(sum(A[j][v] for j in range(n) if j != v) <= exact_in0)

    e_O0 = sum(A[u][w] for u in range(1, d + 1) for w in range(1, d + 1) if u != w)
    if eo0_min is not None:
        model.Add(e_O0 >= eo0_min)
    if eo0_max is not None:
        model.Add(e_O0 <= eo0_max)

    # Also enforce every vertex's O_v -> I_v = 0 is already implied by QFree(3),
    # and enforce tight lower bound on in-deg from O_0 into O_0 U G_0:
    # Each u in O_0 has d out-neighbors ALL inside O_0 U G_0 (since O_0 -> I_0 is forbidden and u -> 0 is forbidden).
    # That is automatic from QFree(3) + fixed A[u][v]=0 above, helping propagation massively!

    solver = cp_model.CpSolver()
    solver.parameters.num_search_workers = workers
    solver.parameters.max_time_in_seconds = time_limit
    t0 = time.time()
    st = solver.Solve(model)
    elapsed = round(time.time() - t0, 3)
    name = solver.StatusName(st)
    sol = None
    if st in (cp_model.FEASIBLE, cp_model.OPTIMAL):
        A_sol = [[int(solver.Value(A[i][j])) if i != j else 0 for j in range(n)] for i in range(n)]
        # Verify QFree(3) & d-out-regular
        for i in range(n):
            assert sum(A_sol[i]) == d
            for j in range(i + 1, n):
                assert A_sol[i][j] + A_sol[j][i] <= 1
        for i in range(n):
            for j in range(n):
                if A_sol[i][j]:
                    for k in range(n):
                        assert not (A_sol[j][k] and A_sol[k][i])
        ind = [sum(A_sol[j][i] for j in range(n)) for i in range(n)]
        sol = {"in_degrees": ind, "e_O0": sum(A_sol[u][w] for u in range(1, d + 1) for w in range(1, d + 1) if u != w), "A": A_sol}
    return {
        "d": d, "n": n, "min_in0": min_in0, "exact_in0": exact_in0,
        "eo0_min": eo0_min, "eo0_max": eo0_max, "require_full_OG": require_full_OG,
        "status": name, "elapsed": elapsed, "solution": sol,
    }


def main():
    t0 = time.time()
    workers = min(8, os.cpu_count() or 4)
    print(f"=== WAVE 10 GATE 2: EXACT CP-SAT EQC(2) & L03(3) d=6 n=19 (workers={workers}) ===", flush=True)
    out = {"controls": [], "eqc2_cpsat": [], "l03_cpsat": []}

    # Controls
    print("\n=== CONTROLS ===", flush=True)
    c1 = solve_eqc2_cpsat(5, 2, enforce_eulerian=False, time_limit=10.0, workers=workers)
    assert c1["status"] in ("FEASIBLE", "OPTIMAL"), c1
    print(f"  [PASS C1] Non-Eulerian EQC(2) n=5: {c1['status']} diff={c1['solution']['diff']} ({c1['elapsed']}s)", flush=True)
    out["controls"].append(c1)

    c2 = solve_l03_q3(5, min_in0=6, time_limit=30.0, workers=workers)
    assert c2["status"] == "INFEASIBLE", c2
    print(f"  [PASS C2] L03(3) d=5 n=16 unbalanced: {c2['status']} ({c2['elapsed']}s)", flush=True)
    out["controls"].append(c2)

    c3 = solve_l03_q3(6, exact_in0=6, time_limit=30.0, workers=workers)
    assert c3["status"] in ("FEASIBLE", "OPTIMAL"), c3
    print(f"  [PASS C3] L03(3) d=6 n=19 balanced control: {c3['status']} ({c3['elapsed']}s)", flush=True)
    out["controls"].append(c3)

    # Part A: Exact Small-n CP-SAT for Unweighted Eulerian EQC(2)
    print("\n=== PART A: EXACT SMALL-n CP-SAT FOR UNWEIGHTED EULERIAN EQC(2) ===", flush=True)
    for q, n_range in [(2, range(5, 13)), (3, range(6, 14)), (4, range(7, 15))]:
        for n in n_range:
            tl = 20.0 if n <= 10 else 35.0
            r = solve_eqc2_cpsat(n, q, enforce_eulerian=True, time_limit=tl, workers=workers)
            out["eqc2_cpsat"].append(r)
            tag = f"diff={r['solution']['diff']}" if r["solution"] else ""
            print(f"  [EQC2 QFree({q}) n={n:2d}] {r['status']:10s} ({r['elapsed']:6.2f}s) {tag}", flush=True)
            if r["status"] in ("FEASIBLE", "OPTIMAL"):
                print(f"  *** COUNTEREXAMPLE FOUND FOR UNWEIGHTED EULERIAN EQC(2) ON QFree({q}) n={n}! ***", flush=True)
                break
            if r["status"] == "UNKNOWN":
                print(f"  (stopping QFree({q}) small-n escalation at timeout n={n})", flush=True)
                break

    # Part B: L03(3) d=6, n=19 exact separator
    print("\n=== PART B: L03(3) d=6, n=19 UNBALANCED SEPARATOR ===", flush=True)
    cases = [
        ("d=6 n=19 exact_in0=7 full_OG (sanity)", dict(d=6, exact_in0=7, require_full_OG=True, time_limit=30.0)),
        ("d=6 n=19 min_in0=8 (k >= 2)", dict(d=6, min_in0=8, time_limit=120.0)),
        ("d=6 n=19 exact_in0=7 e(O_0) <= 6", dict(d=6, exact_in0=7, eo0_max=6, time_limit=120.0)),
        ("d=6 n=19 exact_in0=7 e(O_0) >= 7 (OPEN SEPARATOR!)", dict(d=6, exact_in0=7, eo0_min=7, time_limit=360.0)),
    ]
    for label, kwargs in cases:
        r = solve_l03_q3(workers=workers, **kwargs)
        r["label"] = label
        out["l03_cpsat"].append(r)
        extra = f"e(O_0)={r['solution']['e_O0']} in_degs={r['solution']['in_degrees']}" if r["solution"] else ""
        print(f"  [{label}] -> {r['status']} ({r['elapsed']}s) {extra}", flush=True)
        if r["solution"]:
            print(f"  *** L03(3) COUNTEREXAMPLE FOUND AT d=6, n=19! ***", flush=True)

    out["elapsed_sec"] = round(time.time() - t0, 2)
    with open("/content/gate2_summary.json", "w") as f:
        json.dump(out, f, indent=2)
    print(f"\n=== GATE 2 COMPLETE ({out['elapsed_sec']}s) ===", flush=True)


if __name__ == "__main__":
    main()
