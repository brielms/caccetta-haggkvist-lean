"""
Test TWO brand-new big ideas in 15 seconds:
  1. Jump-Down Strictly-Decreasing Graded Ball Law:
     Given QFree D H q, T <= q - 1, f(0) <= q, f(j+1) <= f(j) - 1 (strictly decreasing!),
     forall j < T, y in ball(v, j) => outdeg(y) >= f(j).
     Does |ball(v, T)| >= 1 + sum_{j < T} f(j) ALWAYS hold?
     (Notice: if TRUE, it IMMEDIATELY closes (SL_0) for ALL d >= sqrt(2*t) + 2, ALL q, rho, t!)
  2. Test whether the exact same jump-down holds for (SL_0) with K = terminal SCC
     and inspect Johnson-reweighted ell*(x -> y) = 1 + p*(y) - p*(x) on extremal cores!
"""
from collections import deque
from ortools.sat.python import cp_model
from kn_big_ideas_probe import find_sc_core, bfs_dists, girth_le_q


def test_jump_profile(q, f_list, n_test, time_limit=8.0):
    """Search via exact CP-SAT for a q-free digraph on n_test vertices with root 0
    satisfying dist(0, y) = j < len(f_list) => outdeg(y) >= f_list[j] and all vertices in ball(0, T)."""
    T = len(f_list)
    model = cp_model.CpModel()
    e = {}
    for u in range(n_test):
        for v in range(n_test):
            if u != v:
                e[u, v] = model.NewBoolVar(f"e_{u}_{v}")
    # No cycle <= q
    r = {}
    for u in range(n_test):
        for v in range(n_test):
            if u != v:
                r[u, v, 1] = e[u, v]
    for s in range(2, q):
        for u in range(n_test):
            for v in range(n_test):
                if u == v:
                    continue
                rv = model.NewBoolVar(f"r_{u}_{v}_{s}")
                r[u, v, s] = rv
                model.Add(rv >= r[u, v, s - 1])
                for w in range(n_test):
                    if w != u and w != v:
                        model.AddBoolOr([r[u, w, s - 1].Not(), e[w, v].Not(), rv])
    for u in range(n_test):
        for v in range(n_test):
            if u != v:
                model.Add(e[v, u] + r[u, v, q - 1] <= 1)
    # Exact BFS distance from 0: d[u, j] means dist(0, u) <= j
    d = {}
    for u in range(n_test):
        d[u, 0] = 1 if u == 0 else 0
    for j in range(1, T + 1):
        for u in range(n_test):
            if u == 0:
                d[u, j] = 1
            else:
                b = model.NewBoolVar(f"d_{u}_{j}")
                d[u, j] = b
                preds = []
                if isinstance(d[u, j - 1], int):
                    if d[u, j - 1] == 1:
                        model.Add(b == 1)
                        continue
                else:
                    preds.append(d[u, j - 1])
                for w in range(n_test):
                    if w == u:
                        continue
                    if isinstance(d[w, j - 1], int):
                        if d[w, j - 1] == 1:
                            preds.append(e[w, u])
                    else:
                        aux = model.NewBoolVar(f"p_{w}_{u}_{j}")
                        model.AddBoolAnd([d[w, j - 1], e[w, u]]).OnlyEnforceIf(aux)
                        model.AddBoolOr([d[w, j - 1].Not(), e[w, u].Not()]).OnlyEnforceIf(aux.Not())
                        preds.append(aux)
                model.AddMaxEquality(b, preds)
    # All vertices in ball(0, T)
    for u in range(1, n_test):
        model.Add(d[u, T] == 1)
    # Fix L_1 = {1..f_list[0]} subset of outN(0) (symmetry break: 0 -> 1..f0)
    for u in range(1, f_list[0] + 1):
        if u < n_test:
            model.Add(e[0, u] == 1)
    # Graded outdeg constraints: if dist(0, u) <= j then outdeg(u) >= f_list[j]
    # (equivalent since f_list is decreasing!)
    for u in range(n_test):
        outdeg = sum(e[u, w] for w in range(n_test) if w != u)
        for j in range(T):
            if isinstance(d[u, j], int):
                if d[u, j] == 1:
                    model.Add(outdeg >= f_list[j])
            else:
                model.Add(outdeg >= f_list[j]).OnlyEnforceIf(d[u, j])
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = time_limit
    solver.parameters.num_search_workers = 4
    st = solver.Solve(model)
    status = solver.StatusName(st)
    adj = None
    if st in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        adj = [[w for w in range(n_test) if w != u and solver.Value(e[u, w])] for u in range(n_test)]
        assert not girth_le_q(adj, q)
        dist0 = bfs_dists(adj, 0)
        assert all(0 <= x <= T for x in dist0)
        for u in range(n_test):
            if dist0[u] < T:
                assert len(adj[u]) >= f_list[dist0[u]]
    return status, adj


def run_jump_tests():
    print("=== 1. Testing Jump-Down Strictly-Decreasing Graded Ball Law ===")
    cases = [
        (4, [4, 2, 1]),       # bound = 1 + 7 = 8; test n = 7
        (4, [3, 1]),          # bound = 1 + 4 = 5; test n = 4
        (5, [5, 3, 2, 1]),    # bound = 1 + 11 = 12; test n = 11
        (5, [5, 4, 2, 1]),    # bound = 1 + 12 = 13; test n = 12
        (5, [5, 2, 1]),       # bound = 1 + 8 = 9; test n = 8
        (5, [4, 2, 1]),       # bound = 1 + 7 = 8; test n = 7
        (6, [6, 3, 2, 1]),    # bound = 1 + 12 = 13; test n = 12
        (6, [6, 2, 1]),       # bound = 1 + 9 = 10; test n = 9
    ]
    for q, f_list in cases:
        bound = 1 + sum(f_list)
        st, adj = test_jump_profile(q, f_list, bound - 1, time_limit=8.0)
        print(f"  q={q}, f={f_list}, bound={bound}, n={bound-1}: {st}")
        if adj is not None:
            dist0 = bfs_dists(adj, 0)
            layers = {}
            for u, du in enumerate(dist0):
                layers.setdefault(du, []).append(u)
            print(f"    *** COUNTEREXAMPLE FOUND! layers={[len(layers.get(i, [])) for i in range(len(f_list)+1)]} ***")
            print(f"    outdegs_by_layer={[[len(adj[u]) for u in layers.get(i, [])] for i in range(len(f_list)+1)]}")


def inspect_johnson_reweighting():
    print("\n=== 2. Inspecting Johnson Reweighting ell*(x -> y) = 1 + p*(y) - p*(x) on extremal cores ===")
    for (q, rho, T, n_K) in [(3, 3, 2, 6), (4, 4, 3, 10), (5, 5, 4, 15)]:
        adj = find_sc_core(q, rho, T, n_K)
        # Compute p*(x) = min(q, min_{y in reach(x)} (outdeg(y) + dist(x, y))) on K
        pstar = []
        for x in range(n_K):
            dist = bfs_dists(adj, x)
            val = min(len(adj[y]) + dist[y] for y in range(n_K) if dist[y] >= 0)
            pstar.append(min(q, val))
        # Count ell*(x -> y) distribution
        ells = {}
        for u in range(n_K):
            for w in adj[u]:
                ell = 1 + pstar[w] - pstar[u]
                ells[ell] = ells.get(ell, 0) + 1
        print(f"  Core ({q},{rho},{T}, n_K={n_K}): p*={sorted(pstar, reverse=True)}, ell*_hist={dict(sorted(ells.items()))}")


if __name__ == "__main__":
    run_jump_tests()
    inspect_johnson_reweighting()
