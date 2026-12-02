"""
Probe the Strongly Connected Core (SCC Core) and test deletion/potential invariants
on extremal small graphs and CP-SAT models.

Tests:
1. Find actual extremal strongly connected cores K for:
   (q=3, rho=3, T=2), (q=4, rho=3, T=3), (q=4, rho=4, T=3), (q=5, rho=3, T=4), (q=5, rho=4, T=4), (q=5, rho=5, T=4).
2. Inspect their structure (layer sizes, in-balls, out-balls, cycles, VGL potentials).
3. Test candidate inductive reduction lemmas on all extremal graphs AND via CP-SAT.
"""
import time
from ortools.sat.python import cp_model


def lgl_bound(rho, T):
    return 1 + sum(max(0, rho - i) for i in range(T))


def clgl_bound(q, rho, T):
    return 1 + q + sum(max(0, rho - i) for i in range(1, T))


def solve_sc_core(q, rho, T, n_K, time_limit=30.0):
    """
    Search for strongly connected q-free K on n_K vertices with X subset K, |X| >= rho,
    and dist_K(X, y) = j < T - 1 => outdeg_K(y) >= max(0, rho - 1 - j).
    Fix X = {0, ..., x_sz - 1}? Better: let x_var[u] in {0,1} with sum >= rho,
    actually fix 0..rho-1 in X (WLOG take a subset X' of size rho: dist_K(X', y) >= dist_K(X, y),
    so if K satisfies the condition for X of size >= rho, it's ONLY EASIER if X is bigger;
    wait: dist_K(X, y) SMALLER means HIGHER degree requirement! So we should let X be ANY set of size >= rho,
    and WLOG 0..rho-1 subset X, wait if |X| > rho then more vertices have dist 0 -> HARDER, so |X| = rho is EASIEST!).
    YES! Making X smaller (size exactly rho) only relaxes degree constraints!
    So WLOG X = {0, 1, ..., rho - 1}.
    """
    m = cp_model.CpModel()
    # Adjacency A[u][v]
    A = [[m.NewBoolVar(f"a_{u}_{v}") if u != v else None for v in range(n_K)] for u in range(n_K)]

    # QFree: no closed walk of length 1..q.
    # Use R[k][u][v] = 1 iff there is a walk of length k from u to v (k = 1..q)
    # To prevent closed walk of length <= q: R[k][u][u] = 0 for k = 2..q (k=1 already no loops).
    # Actually track reachability in <= k steps: P[k][u][v] (for k = 1..q-1), then forbid A[v][u] when P[k][u][v] (k<=q-1).
    # Better: P[1][u][v] = A[u][v].
    # For k = 2..q-1: P[k][u][v] >= P[k-1][u][v], and P[k][u][v] >= P[k-1][u][w] & A[w][v].
    # Then forbid P[q-1][u][v] & A[v][u] (forbids closed walk of length 2..q!).
    # Wait: that handles ALL closed walks of length 2..q cleanly!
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
    # Forbid closed walks of length 2..q: for u != v, not (P[q-1][u][v] and A[v][u])
    for u in range(n_K):
        for v in range(n_K):
            if u != v:
                m.AddBoolOr([P[(q - 1, u, v)].Not(), A[v][u].Not()])

    # Strongly connected: every vertex can reach 0 and 0 can reach every vertex.
    # Use flow / spanning arborescence levels (0..n_K-1) from 0 and to 0.
    # Out-arborescence from 0: parent_out[u] for u != 0, level_out[u] in 1..n_K-1.
    lo = [m.NewIntVar(0 if u == 0 else 1, 0 if u == 0 else n_K - 1, f"lo_{u}") for u in range(n_K)]
    li = [m.NewIntVar(0 if u == 0 else 1, 0 if u == 0 else n_K - 1, f"li_{u}") for u in range(n_K)]
    for u in range(1, n_K):
        po = []
        pi = []
        for w in range(n_K):
            if w == u:
                continue
            bo = m.NewBoolVar(f"po_{w}_{u}")
            m.AddImplication(bo, A[w][u])
            m.Add(lo[u] >= lo[w] + 1).OnlyEnforceIf(bo)
            po.append(bo)

            bi = m.NewBoolVar(f"pi_{u}_{w}")
            m.AddImplication(bi, A[u][w])
            m.Add(li[u] >= li[w] + 1).OnlyEnforceIf(bi)
            pi.append(bi)
        m.AddBoolOr(po)
        m.AddBoolOr(pi)

    # Distance from X = {0..rho-1}: D[j][u] = 1 iff dist_K(X, u) <= j (for j = 0..T-2)
    # Wait: if D[j][u] = 1, then dist(X, u) <= j, so outdeg(u) >= rho - 1 - j!
    # We must enforce D[j][u] = 1 whenever u IS reachable from X in <= j steps!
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

    # Degree constraints: for j = 0..T-2, if D[j][u] == 1, outdeg(u) >= max(0, rho - 1 - j).
    for u in range(n_K):
        out_deg = sum(A[u][v] for v in range(n_K) if v != u)
        for j in range(T - 1):
            req = max(0, rho - 1 - j)
            if req > 0:
                if j == 0 and u < rho:
                    m.Add(out_deg >= req)
                elif j == 0 and u >= rho:
                    pass
                else:
                    m.Add(out_deg >= req).OnlyEnforceIf(D[(j, u)])

    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = time_limit
    solver.parameters.num_search_workers = 8
    t0 = time.time()
    status = solver.Solve(m)
    dt = time.time() - t0
    if status in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        adj = [[0] * n_K for _ in range(n_K)]
        for u in range(n_K):
            for v in range(n_K):
                if u != v and solver.Value(A[u][v]):
                    adj[u][v] = 1
        return "SAT", dt, adj
    elif status == cp_model.INFEASIBLE:
        return "UNSAT", dt, None
    else:
        return "TIMEOUT", dt, None


def analyze_graph(q, rho, T, adj):
    n = len(adj)
    X = set(range(rho))
    # BFS from X
    dist = {u: (0 if u in X else 999) for u in range(n)}
    for _ in range(n):
        for u in range(n):
            for v in range(n):
                if adj[u][v] and dist[u] + 1 < dist[v]:
                    dist[v] = dist[u] + 1
    layers = {}
    for u, d in dist.items():
        layers.setdefault(d, []).append(u)
    outd = [sum(adj[u]) for u in range(n)]
    ind = [sum(adj[v][u] for v in range(n)) for u in range(n)]
    print(f"  n_K={n}, layers={{d: len}}={ {d: len(vs) for d, vs in sorted(layers.items())} }")
    for d, vs in sorted(layers.items()):
        print(f"    L_{d}: {[(u, f'd+={outd[u]}', f'd-={ind[u]}') for u in vs]}")
    # Check girth
    girth = 999
    for s in range(n):
        d = {s: 0}
        q_bfs = [s]
        while q_bfs:
            u = q_bfs.pop(0)
            for v in range(n):
                if adj[u][v]:
                    if v == s:
                        girth = min(girth, d[u] + 1)
                    elif v not in d:
                        d[v] = d[u] + 1
                        q_bfs.append(v)
    print(f"  girth={girth} (need >= {q+1})")

    # Test VGL in-ball deletion on H = {v} U K (where v -> X, p(v)=rho, p(u)=max(m, rho-1-dist_X(u)))
    # Actually test VGL on K directly with p(u) = max(m, rho - 1 - dist_X(u)), m = max(0, rho - T)
    m_thr = max(0, rho - T)
    p = [max(m_thr, rho - 1 - dist[u]) for u in range(n)]
    # Check: for each u in K, compute in-balls I_r(u) in K, check if deleting I_r(u) satisfies |I_r| >= sum_{j=0}^{s_r-1} (rho-1-j)
    # Wait: in H = {v} U K, p(v) = rho, and v -> X.
    # For any u in K, let I_r(u) be in-ball in H!
    # v is in I_r(u) iff dist_K(X, u) <= r - 1.
    def f_drop(start_p, s):
        return sum(max(0, start_p - j) for j in range(s) if start_p - j > m_thr)

    hits_H = []
    for u in range(n):
        # in-BFS in K from u
        idist = {u: 0}
        qb = [u]
        while qb:
            cur = qb.pop(0)
            for prev in range(n):
                if adj[prev][cur] and prev not in idist:
                    idist[prev] = idist[cur] + 1
                    qb.append(prev)
        dist_X_to_u = dist[u]  # v is at in-dist dist_X_to_u + 1 from u
        for r in range(1, dist_X_to_u + 1):
            I_r = [w for w, dd in idist.items() if dd <= r]
            s_r = sum(1 for w, dd in idist.items() if dd == r)
            if len(I_r) >= f_drop(rho, s_r):
                hits_H.append((u, r, len(I_r), s_r, f_drop(rho, s_r)))
    print(f"  In-ball deletion hits in H={{v}}UK (keeping v): {len(hits_H)} (sample: {hits_H[:5]})")

    # Test in-ball deletion in K itself (keeping some x in X, target sum_{j=0}^{s_r-1} (rho-1-j)):
    hits_K = []
    for u in range(n):
        idist = {u: 0}
        qb = [u]
        while qb:
            cur = qb.pop(0)
            for prev in range(n):
                if adj[prev][cur] and prev not in idist:
                    idist[prev] = idist[cur] + 1
                    qb.append(prev)
        max_r = max(idist.values())
        for r in range(1, max_r + 1):
            I_r = set(w for w, dd in idist.items() if dd <= r)
            if X.issubset(I_r):
                break
            s_r = sum(1 for w, dd in idist.items() if dd == r)
            if len(I_r) >= f_drop(rho - 1, s_r):
                hits_K.append((u, r, len(I_r), s_r, f_drop(rho - 1, s_r)))
    print(f"  In-ball deletion hits in K (keeping >=1 of X): {len(hits_K)} (sample: {hits_K[:5]})")


if __name__ == "__main__":
    cases = [
        (3, 3, 2, 6),
        (4, 3, 3, 7),
        (4, 4, 3, 10),
        (5, 3, 4, 8),
        (5, 4, 4, 11),
        (5, 4, 4, 12),
        (5, 5, 4, 14),
        (5, 5, 4, 15),
    ]
    for q, rho, T, nK in cases:
        lb = lgl_bound(rho, T) - 1
        cb = clgl_bound(q, rho, T) - 1
        st, dt, adj = solve_sc_core(q, rho, T, nK, time_limit=20.0)
        print(f"=== (q={q}, rho={rho}, T={T}) n_K={nK} (LGL_K={lb}, CLGL_K={cb}) -> {st} ({dt:.2f}s) ===")
        if adj is not None:
            analyze_graph(q, rho, T, adj)
