#!/usr/bin/env python3
"""
DOOR A — SURGICAL CP-SAT RIGIDITY PROBE AT n = 3d + 1 AND n = 3d + 2 (Astra Theorem 2):
  Tests exact existence of non-Eulerian d-out-regular TF digraphs on n = 3d + 1 vertices
  for d = 3, 4, 5, 6 (n = 10, 13, 16, 19), using exact symmetry breaking around a max-in-degree
  vertex v0 = 0 (|O(0)| = d, |I(0)| = d + z, |G(0)| = d - z, z >= 1).

  For every witness found (if any):
    1. Checks exact 4-cycle saturation, strong connectivity, primality, balanced-vertex count.
    2. Solves EXACT rational (I + 3 A^T) p = 1 via sympy to test Astra §8.1 Rigidity!
       (If p > 0 AND deg^- != d, it immediately refutes Tight-Balance Rigidity & Saturated GP!)
    3. Tests whether a ZERO-balanced-vertex (deg^-(v) != d for ALL v) n = 3d + 1 graph exists!
  Also tests whether ANY 4-cycle-saturated d-out-regular TF graph at n = 3d + 2 (d = 4, 5)
  breaks unweighted gap-product (l_i g_i < d^2 for ALL i)!
"""
import time
from fractions import Fraction as F
import numpy as np
from ortools.sat.python import cp_model
import sympy as sp


def analyze_witness(A, tag):
    n = len(A)
    d_out = A.sum(axis=1)
    d_in = A.sum(axis=0)
    tf = int(((A @ A) * A.T).sum()) == 0
    G = 1 - np.eye(n, dtype=int) - A - A.T
    sat = bool(np.all((A @ A > 0)[G == 1]))
    # Strongly connected check via reachability
    R = np.eye(n, dtype=int)
    P = A.copy()
    for _ in range(n):
        R = np.clip(R + P, 0, 1)
        P = np.clip(P @ A, 0, 1)
    sc = bool(np.all(R == 1))
    # Exact left equalizer (I + 3 A^T) p = lam * 1
    Am = sp.Matrix(A.tolist())
    B = sp.eye(n) + 3 * Am
    p_raw = B.T.LUsolve(sp.ones(n, 1))
    p_sum = sum(p_raw)
    p = [sp.Rational(v, p_sum) for v in p_raw]
    lam = sp.Rational(1, p_sum)
    p_pos = all(v > 0 for v in p)
    # Gap-product values at uniform x = 1/n
    d_val = int(d_out[0])
    gp_vals = [int(d_in[i]) * int((n - 1) - d_out[i] - d_in[i]) - int(d_out[i]) ** 2 for i in range(n)]
    n_bal = int(np.sum(d_in == d_val))
    print(f"  [WITNESS {tag}] n={n}, d={d_val}, TF={tf}, SAT={sat}, SC={sc}")
    print(f"    in-degrees = {sorted(d_in.tolist())} (balanced count = {n_bal}/{n})")
    print(f"    exact lam = {lam} (float {float(lam):.6f}), p > 0? {p_pos}, min(p)={float(min(p)):.6f}")
    print(f"    unweighted (l*g - d^2): min={min(gp_vals)}, max={max(gp_vals)}, count>=0: {sum(v>=0 for v in gp_vals)}/{n}")
    return {"tf": tf, "sat": sat, "sc": sc, "p_pos": p_pos, "n_bal": n_bal, "d_in": sorted(d_in.tolist()), "A": A.tolist()}


def solve_3d_plus_1(d, z_min=1, z_max=None, require_sat=False, forbid_balanced=False, time_limit=20.0):
    n = 3 * d + 1
    if z_max is None:
        # Since every u in O(0) has >= z arcs inside O(0) of size d, CH(3) on O(0) implies 3z <= d - 1!
        z_max = max(1, (d - 1) // 3)
    for z in range(z_min, z_max + 1):
        t0 = time.time()
        m = cp_model.CpModel()
        a = {}
        for i in range(n):
            for j in range(n):
                if i == j:
                    a[i, j] = m.NewConstant(0)
                else:
                    a[i, j] = m.NewBoolVar(f"a_{i}_{j}")

        # Orientation (no 2-cycles)
        for i in range(n):
            for j in range(i + 1, n):
                m.Add(a[i, j] + a[j, i] <= 1)

        # Symmetry break on vertex 0: max in-degree = d + z!
        # O(0) = 1..d, I(0) = d+1..2d+z, G(0) = 2d+z+1..3d
        O0 = list(range(1, d + 1))
        I0 = list(range(d + 1, 2 * d + z + 1))
        G0 = list(range(2 * d + z + 1, n))

        for j in O0:
            m.Add(a[0, j] == 1)
            m.Add(a[j, 0] == 0)
        for j in I0:
            m.Add(a[0, j] == 0)
            m.Add(a[j, 0] == 1)
        for j in G0:
            m.Add(a[0, j] == 0)
            m.Add(a[j, 0] == 0)

        # Immediate TF consequence from vertex 0: NO arcs from O0 to I0!
        for i in O0:
            for j in I0:
                m.Add(a[i, j] == 0)

        # Out-regularity: every vertex has out-degree EXACTLY d
        for i in range(n):
            m.Add(sum(a[i, j] for j in range(n) if j != i) == d)

        # Vertex 0 achieves maximum in-degree d + z
        for i in range(1, n):
            m.Add(sum(a[j, i] for j in range(n) if j != i) <= d + z)

        # Triangle-freeness: a[i,j] + a[j,k] + a[k,i] <= 2 for all distinct i, j, k (ordered i < j, i < k, j != k)
        for i in range(n):
            for j in range(i + 1, n):
                for k in range(i + 1, n):
                    if j == k:
                        continue
                    m.Add(a[i, j] + a[j, k] + a[k, i] <= 2)

        # Optional: require 4-cycle saturation (if gap(i,j), exists k with a[i,k] and a[k,j])
        if require_sat:
            for i in range(n):
                for j in range(n):
                    if i == j:
                        continue
                    p2 = []
                    for k in range(n):
                        if k == i or k == j:
                            continue
                        w = m.NewBoolVar(f"p2_{i}_{k}_{j}")
                        m.Add(w <= a[i, k])
                        m.Add(w <= a[k, j])
                        p2.append(w)
                    # Either edge (i,j) or (j,i) or sum(p2) >= 1
                    m.Add(a[i, j] + a[j, i] + sum(p2) >= 1)

        # Optional: forbid ANY balanced vertex (deg^-(i) != d for ALL i)
        if forbid_balanced:
            for i in range(1, n):
                din = sum(a[j, i] for j in range(n) if j != i)
                b = m.NewBoolVar(f"hi_{i}")
                m.Add(din >= d + 1).OnlyEnforceIf(b)
                m.Add(din <= d - 1).OnlyEnforceIf(b.Not())

        # Extra symmetry break on O0 when d=4, z=1: O0 MUST be C_4 (1->2->3->4->1) and O0->G0 complete!
        if d == 4 and z == 1:
            m.Add(a[1, 2] == 1); m.Add(a[2, 3] == 1); m.Add(a[3, 4] == 1); m.Add(a[4, 1] == 1)
            for i in O0:
                for g in G0:
                    m.Add(a[i, g] == 1)

        solver = cp_model.CpSolver()
        solver.parameters.max_time_in_seconds = time_limit
        solver.parameters.num_search_workers = 8
        status = solver.Solve(m)
        st_name = solver.StatusName(status)
        dt = time.time() - t0
        tag = f"n={n},d={d},z={z},sat={require_sat},nobal={forbid_balanced}"
        print(f"[{tag}] -> {st_name} ({dt:.2f}s)", flush=True)
        if status in (cp_model.OPTIMAL, cp_model.FEASIBLE):
            A = np.array([[solver.Value(a[i, j]) for j in range(n)] for i in range(n)], dtype=int)
            return analyze_witness(A, tag)
    return None


def solve_3d_plus_2_gp_kill(d, time_limit=20.0):
    """Test whether ANY saturated d-out-regular TF graph on n = 3d + 2 breaks l_i g_i < d^2 EVERYWHERE!"""
    n = 3 * d + 2
    # (d + z)(d + 1 - z) < d^2  <=>  z^2 - z - d > 0
    # Find forbidden window [z_lo, z_hi] where l_i g_i >= d^2
    bad_z = [z for z in range(-d, n) if z * z - z - d > 0]
    lo_cut = max(z for z in bad_z if z < 0)  # must have din <= d + lo_cut
    hi_cut = min(z for z in bad_z if z > 0)  # OR din >= d + hi_cut
    t0 = time.time()
    m = cp_model.CpModel()
    a = {(i, j): (m.NewConstant(0) if i == j else m.NewBoolVar(f"a_{i}_{j}")) for i in range(n) for j in range(n)}
    for i in range(n):
        for j in range(i + 1, n):
            m.Add(a[i, j] + a[j, i] <= 1)
    for i in range(n):
        m.Add(sum(a[i, j] for j in range(n) if j != i) == d)
    for i in range(n):
        for j in range(i + 1, n):
            for k in range(i + 1, n):
                if j != k:
                    m.Add(a[i, j] + a[j, k] + a[k, i] <= 2)
    # Symmetry break: vertex 0 has din >= d + hi_cut and O(0) = 1..d
    for j in range(1, d + 1):
        m.Add(a[0, j] == 1); m.Add(a[j, 0] == 0)
    m.Add(sum(a[j, 0] for j in range(d + 1, n)) >= d + hi_cut)
    for i in range(1, n):
        din = sum(a[j, i] for j in range(n) if j != i)
        b = m.NewBoolVar(f"hi_{i}")
        m.Add(din >= d + hi_cut).OnlyEnforceIf(b)
        m.Add(din <= d + lo_cut).OnlyEnforceIf(b.Not())

    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = time_limit
    solver.parameters.num_search_workers = 8
    status = solver.Solve(m)
    print(f"[n=3d+2 GP-KILL: n={n},d={d}, din<={d+lo_cut} or >={d+hi_cut}] -> {solver.StatusName(status)} ({time.time()-t0:.2f}s)", flush=True)
    if status in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        A = np.array([[solver.Value(a[i, j]) for j in range(n)] for i in range(n)], dtype=int)
        analyze_witness(A, f"3d+2_n{n}")


if __name__ == "__main__":
    print("=" * 72, flush=True)
    print("DOOR A: EXACT CP-SAT PROBE OF NON-EULERIAN n = 3d + 1 TF DIGRAPHS", flush=True)
    print("=" * 72, flush=True)
    for d in [3, 4, 5, 6]:
        w = solve_3d_plus_1(d, require_sat=False, forbid_balanced=False, time_limit=15.0)
        if w is not None:
            print(f"  -> Testing SATURATED non-Eulerian at d={d}...", flush=True)
            ws = solve_3d_plus_1(d, require_sat=True, forbid_balanced=False, time_limit=15.0)
            print(f"  -> Testing ZERO-BALANCED-VERTEX at d={d}...", flush=True)
            wnb = solve_3d_plus_1(d, require_sat=False, forbid_balanced=True, time_limit=15.0)
    print("\n" + "=" * 72, flush=True)
    print("DOOR A: EXACT CP-SAT PROBE OF n = 3d + 2 UNWEIGHTED GP-KILL", flush=True)
    print("=" * 72, flush=True)
    for d in [3, 4, 5]:
        solve_3d_plus_2_gp_kill(d, time_limit=10.0)
