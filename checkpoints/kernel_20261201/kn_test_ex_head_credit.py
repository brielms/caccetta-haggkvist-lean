"""
Test the Existential Head-Credit Conjecture (for |X| = rho):
  In any q-free H with v in H, rho <= q, T <= q - 1, outdeg_H(y) >= (rho - dist(v,y))_+ for dist < T,
  and ANY subset X subset outN(v) of size EXACTLY rho:
    exists x in X,  |ball_H(x, T - 1)| >= gamma + |ball_H(x, T - 1) cap (X \ {x})|
  where gamma = 1 + sum_{i < T - 1} (rho - 1 - i)_+.

Also test:
  - What if X = outN(v) (any size >= rho), does there exist x in X with
      |ball_H(x, T - 1)| >= gamma + |ball_H(x, T - 1) cap (X \ {x})| - (|X| - rho)?
    (Equivalently: |ball_H(x, T - 1)| + |X \ ball_H(x, T - 1)| >= gamma + rho - 1,
     Wait: |ball(x, T-1) U X| >= gamma + rho - 1!!)
WAIT A SECOND!
Look at that:
  |ball_H(x, T - 1)| + |X \ ball_H(x, T - 1)| = |ball_H(x, T - 1) U X|!!
So the conjecture is literally:
  exists x in X,  |ball_H(x, T - 1) U X| >= gamma + rho - 1  (= bound(rho, T) - 1)!!
Wait: if |ball_H(x, T - 1) U X| >= bound - 1, since v is outside both, |H| >= bound!
AND conversely, on any graph with |H| = bound, |ball_H(x, T - 1) U X| = |H \ {v}| = bound - 1
ONLY IF ball_H(x, T - 1) U X = H \ {v}!!
Wait: on TT (|H| = bound), for x = x_rho (sink of X), ball(x_rho, T-1) U X = H \ {v} (HOLDS)!
What about on (4,4,3) n=10 (where w in L_2 is on C, NOT in X, and w NOT in ball(x_0, 2))?!
  At x_2: ball(x_2, 2) contains w (x_2 -> x_3 -> w!), so ball(x_2, 2) U X = H \ {v} (HOLDS)!
  What about a graph where EVERY x in X misses some vertex of H \ ({v} U X)?!
Let's test with CP-SAT right now!
"""
import time
from ortools.sat.python import cp_model


def gamma_val(rho, T):
    return 1 + sum(max(0, rho - 1 - i) for i in range(T - 1))


def test_cp_sat(q, rho, T, n_K, time_limit=20.0):
    """
    Search for q-free K on n_K vertices with X = {0..rho-1},
    dist_K(X, y) = j < T - 1 => outdeg_K(y) >= rho - 1 - j,
    such that for EVERY x in X:
      |ball_K(x, T - 1) U X| < gamma + rho - 1.
    """
    g = gamma_val(rho, T)
    target = g + rho - 1  # = sum_{i < T} (rho - i)_+
    m = cp_model.CpModel()
    A = [[m.NewBoolVar(f"a_{u}_{v}") if u != v else None for v in range(n_K)] for u in range(n_K)]

    # QFree on K
    P = {}
    for u in range(n_K):
        for v in range(n_K):
            if u != v:
                P[(1, u, v)] = A[u][v]
    for k in range(2, q):
        for u in range(n_K):
            for v in range(n_K):
                if u == v:
                    continue
                pv = m.NewBoolVar(f"p_{k}_{u}_{v}")
                P[(k, u, v)] = pv
                m.AddImplication(P[(k - 1, u, v)], pv)
                for w in range(n_K):
                    if w != u and w != v:
                        m.AddBoolOr([P[(k - 1, u, w)].Not(), A[w][v].Not(), pv])
    for u in range(n_K):
        for v in range(n_K):
            if u != v:
                m.AddBoolOr([P[(q - 1, u, v)].Not(), A[v][u].Not()])

    # Distance from X = {0..rho-1}
    D = {}
    for u in range(n_K):
        D[(0, u)] = m.NewConstant(1 if u < rho else 0)
    for j in range(1, T - 1):
        for u in range(n_K):
            if u < rho:
                D[(j, u)] = m.NewConstant(1)
            else:
                dv = m.NewBoolVar(f"d_{j}_{u}")
                D[(j, u)] = dv
                m.AddImplication(D[(j - 1, u)], dv)
                for w in range(n_K):
                    if w != u:
                        m.AddBoolOr([D[(j - 1, w)].Not(), A[w][u].Not(), dv])

    # Degree constraints
    for u in range(n_K):
        out_deg = sum(A[u][v] for v in range(n_K) if v != u)
        for j in range(T - 1):
            req = max(0, rho - 1 - j)
            if req > 0:
                if j == 0 and u < rho:
                    m.Add(out_deg >= req)
                elif j > 0:
                    m.Add(out_deg >= req).OnlyEnforceIf(D[(j, u)])

    # For EVERY x in X = {0..rho-1}, |ball_K(x, T - 1) U X| <= target - 1.
    # Since X has size rho, ball_K(x, T-1) U X = X U (ball_K(x, T-1) \ X).
    # For y in {rho..n_K-1}, y in ball_K(x, T-1) iff P[(T-1, x, y)] == 1 (when T-1 >= 1).
    # Wait: P is only an upper bound (implication -> pv); to forbid |ball U X| >= target,
    # we need P to be >= true reachability (so if true reachability has |ball U X| >= target,
    # P ALSO has sum >= target!). So constraining sum_{y >= rho} P[(T-1, x, y)] + rho <= target - 1
    # is SOUND (if UNSAT, no graph violates; if SAT, we verify exact BFS!).
    for x in range(rho):
        m.Add(rho + sum(P[(T - 1, x, y)] for y in range(rho, n_K)) <= target - 1)

    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = time_limit
    solver.parameters.num_search_workers = 8
    t0 = time.time()
    st = solver.Solve(m)
    dt = time.time() - t0
    if st in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        # Verify exact BFS
        adj = [[1 if (u != v and solver.Value(A[u][v])) else 0 for v in range(n_K)] for u in range(n_K)]
        sizes = []
        for x in range(rho):
            dist = {x: 0}
            qb = [x]
            while qb:
                u = qb.pop(0)
                if dist[u] == T - 1:
                    continue
                for v in range(n_K):
                    if adj[u][v] and v not in dist:
                        dist[v] = dist[u] + 1
                        qb.append(v)
            sizes.append(len(set(dist.keys()) | set(range(rho))))
        return f"COUNTEREXAMPLE (max |ball(x,T-1) U X|={max(sizes)} < {target})", dt, adj
    elif st == cp_model.INFEASIBLE:
        return "UNSAT (holds!)", dt, None
    else:
        return "TIMEOUT", dt, None


if __name__ == "__main__":
    for q, rho, T, nK in [
        (3, 3, 2, 6),
        (3, 3, 2, 7),
        (4, 3, 3, 7),
        (4, 3, 3, 8),
        (4, 4, 3, 10),
        (4, 4, 3, 11),
        (5, 4, 4, 11),
        (5, 5, 4, 15),
    ]:
        res, dt, adj = test_cp_sat(q, rho, T, nK, time_limit=15.0)
        print(f"(q={q}, rho={rho}, T={T}, nK={nK}) target={gamma_val(rho,T)+rho-1}: {res} ({dt:.2f}s)")
