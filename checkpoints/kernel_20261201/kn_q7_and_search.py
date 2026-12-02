"""
kn_q7_and_search.py --
1. Complete Step 1 (q = 4..7) Case 2 sweep at q = 7: (7, 3, 6) and (7, 4, 6).
2. Resolve the 4 remaining shapes of (q=5, rho=5, t=3, d=2) at n=14 with stronger symmetry breaking.
3. Fast simulated annealing / tabu search for ANY counterexample to (SL_0) at q = 6, 7, 8
   (testing whether (q=6, rho=6, t=3, d=1, n=16), (q=7, rho=7, t=3, d=1, n=19),
    (q=7, rho=7, t=4, d=1, n=23), (q=8, rho=8, t=4, d=1, n=27) have any counterexamples).
"""
import random
from collections import deque
from ortools.sat.python import cp_model


def sl0_bound(rho, t, d):
    return 1 + sum(max(0, rho - i) for i in range(t)) + min(d, max(0, rho - t))


def solve_layered_sl0_strong(q, rho, d, layer_sizes, timeout=30.0):
    t = len(layer_sizes)
    m = sum(layer_sizes)
    layer_of = []
    starts = []
    cur = 0
    for idx, sz in enumerate(layer_sizes, start=1):
        starts.append((cur, cur + sz))
        layer_of.extend([idx] * sz)
        cur += sz

    model = cp_model.CpModel()
    A = [[None] * m for _ in range(m)]
    for i in range(m):
        li = layer_of[i]
        for j in range(m):
            if i == j:
                continue
            lj = layer_of[j]
            if lj >= li + 2:
                continue
            A[i][j] = model.NewBoolVar(f"a_{i}_{j}")

    for i in range(m):
        for j in range(i + 1, m):
            if A[i][j] is not None and A[j][i] is not None:
                model.Add(A[i][j] + A[j][i] <= 1)

    for k in range(2, t + 1):
        ps, pe = starts[k - 2]
        cs, ce = starts[k - 1]
        for v in range(cs, ce):
            model.Add(sum(A[u][v] for u in range(ps, pe)) >= 1)

    for i in range(m):
        li = layer_of[i]
        req = (rho - li) if li < t else d
        arcs = [A[i][j] for j in range(m) if A[i][j] is not None]
        if len(arcs) < req:
            return "INFEASIBLE_TRIV", 0.0, None
        model.Add(sum(arcs) >= req)

    # Symmetry breaking: if |L_1| <= q, L_1 is acyclic so 0 is a sink of L_1 (0 has 0 arcs into L_1!)
    if layer_sizes[0] <= q:
        s1, e1 = starts[0]
        for j in range(s1 + 1, e1):
            model.Add(A[s1][j] == 0)
        # And its out-neighbors in L_2 (at least rho - 1 of them) can be pinned to the first rho-1 vertices of L_2!
        if t >= 2 and layer_sizes[1] >= rho - 1:
            s2, e2 = starts[1]
            for j in range(s2, s2 + rho - 1):
                model.Add(A[s1][j] == 1)

    # Q-free
    R = {}
    for i in range(m):
        for j in range(m):
            if i != j and A[i][j] is not None:
                R[(1, i, j)] = A[i][j]
    for step in range(2, q):
        for i in range(m):
            for j in range(m):
                if i == j or layer_of[j] > layer_of[i] + step:
                    continue
                r = model.NewBoolVar(f"r_{step}_{i}_{j}")
                R[(step, i, j)] = r
                if (step - 1, i, j) in R:
                    model.Add(r >= R[(step - 1, i, j)])
                for k in range(m):
                    if k == i or k == j:
                        continue
                    if (step - 1, i, k) in R and A[k][j] is not None:
                        model.Add(r >= R[(step - 1, i, k)] + A[k][j] - 1)
    for i in range(m):
        for j in range(m):
            if i != j and A[i][j] is not None and (q - 1, j, i) in R:
                model.Add(R[(q - 1, j, i)] + A[i][j] <= 1)

    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = timeout
    solver.parameters.num_search_workers = 4
    status = solver.Solve(model)
    st = solver.StatusName(status)
    if status in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        adj = {i: [j for j in range(m) if A[i][j] is not None and solver.Value(A[i][j]) == 1] for i in range(m)}
        return st, solver.WallTime(), adj
    return st, solver.WallTime(), None


def count_short_cycles_fast(adj_bits, n, q):
    """Count pairs (u, v) where u -> v and v reaches u in <= q-1 steps (using bitsets!)."""
    # R[u] = bitset of vertices reachable from u in 1..q-1 steps
    R = [adj_bits[u] for u in range(n)]
    for _ in range(q - 2):
        newR = list(R)
        for u in range(n):
            bits = R[u]
            acc = bits
            while bits:
                lsb = bits & -bits
                w = lsb.bit_length() - 1
                acc |= adj_bits[w]
                bits ^= lsb
            newR[u] = acc
        R = newR
    bad = 0
    for u in range(n):
        # violations: v in adj[u] such that u in R[v] (wait: or v in R[u] with u in adj[v])
        # Equivalently: bit u set in R[v] for v in adj[u]
        bits = adj_bits[u]
        um = 1 << u
        while bits:
            lsb = bits & -bits
            v = lsb.bit_length() - 1
            if R[v] & um:
                bad += 1
            bits ^= lsb
    return bad


def sa_search_sl0(q, rho, layer_sizes, d, steps=15000, seed=42):
    """Simulated annealing search for a q-free digraph on m = sum(layer_sizes) vertices
    respecting exact layer_sizes and out-degrees."""
    rng = random.Random(seed)
    t = len(layer_sizes)
    m = sum(layer_sizes)
    layer_of = []
    starts = []
    cur = 0
    for idx, sz in enumerate(layer_sizes, start=1):
        starts.append((cur, cur + sz))
        layer_of.extend([idx] * sz)
        cur += sz

    allowed = []
    req = []
    for i in range(m):
        li = layer_of[i]
        req.append((rho - li) if li < t else d)
        al = [j for j in range(m) if j != i and layer_of[j] <= li + 1]
        if len(al) < req[i]:
            return None, 999
        allowed.append(al)

    # Initialize random out-sets of exact size req[i]
    adj_sets = [set(rng.sample(allowed[i], req[i])) for i in range(m)]
    adj_bits = [sum(1 << j for j in adj_sets[i]) for i in range(m)]

    def penalty():
        bad = count_short_cycles_fast(adj_bits, m, q)
        # Also penalize any vertex in L_k (k >= 2) with 0 in-neighbors in L_{k-1}
        no_par = 0
        for k in range(2, t + 1):
            ps, pe = starts[k - 2]
            cs, ce = starts[k - 1]
            cover = 0
            for u in range(ps, pe):
                cover |= adj_bits[u]
            for v in range(cs, ce):
                if not (cover & (1 << v)):
                    no_par += 1
        return bad * 2 + no_par * 5, bad, no_par

    cur_pen, cur_bad, cur_np = penalty()
    best_pen = cur_pen
    for step in range(steps):
        if cur_pen == 0:
            return adj_sets, 0
        u = rng.randrange(m)
        if not adj_sets[u] or len(allowed[u]) == len(adj_sets[u]):
            continue
        old_v = rng.choice(tuple(adj_sets[u]))
        cands = [w for w in allowed[u] if w not in adj_sets[u]]
        new_v = rng.choice(cands)
        adj_sets[u].remove(old_v)
        adj_sets[u].add(new_v)
        adj_bits[u] ^= (1 << old_v) | (1 << new_v)
        new_pen, new_bad, new_np = penalty()
        delta = new_pen - cur_pen
        temp = max(0.05, 3.0 * (1.0 - step / steps))
        if delta <= 0 or rng.random() < (2.718281828 ** (-delta / temp)):
            cur_pen, cur_bad, cur_np = new_pen, new_bad, new_np
            if cur_pen < best_pen:
                best_pen = cur_pen
        else:
            adj_sets[u].remove(new_v)
            adj_sets[u].add(old_v)
            adj_bits[u] ^= (1 << old_v) | (1 << new_v)
    return None, best_pen


if __name__ == "__main__":
    print("=== 1. RESOLVING REMAINING 4 SHAPES OF (q=5, rho=5, t=3, d=2) n=14 ===", flush=True)
    for sh in [(5, 6, 2), (5, 7, 1), (6, 5, 2), (6, 6, 1)]:
        st, tm, adj = solve_layered_sl0_strong(5, 5, 2, sh, timeout=25.0)
        print(f"  shape={sh}: {st} ({tm:.2f}s)", flush=True)
        if adj is not None:
            print(f"    !!! CEX: {adj}", flush=True)

    print("\n=== 2. HEURISTIC SA SEARCH FOR (SL_0) COUNTEREXAMPLES AT q=6, 7, 8 ===", flush=True)
    sa_targets = [
        # (q, rho, layer_sizes, d) -- all strictly below sl0_bound!
        (6, 6, (6, 5, 4), 1),        # n=16 < 17
        (6, 6, (7, 4, 4), 1),        # n=16 < 17
        (6, 6, (6, 6, 3), 1),        # n=16 < 17
        (6, 6, (6, 5, 4, 3), 1),     # n=19 < 20
        (7, 7, (7, 6, 5), 1),        # n=19 < 20
        (7, 7, (7, 6, 5, 4), 1),     # n=23 < 24
        (7, 7, (8, 5, 5, 4), 1),     # n=23 < 24
        (7, 7, (7, 6, 5, 4, 3), 1),  # n=26 < 27
        (8, 8, (8, 7, 6, 5), 1),     # n=27 < 28
    ]
    for q, rho, sh, d in sa_targets:
        n = 1 + sum(sh)
        bnd = sl0_bound(rho, len(sh), d)
        best = 999
        found = None
        for seed in range(3):
            adj, pen = sa_search_sl0(q, rho, sh, d, steps=12000, seed=seed)
            if pen < best:
                best = pen
            if adj is not None:
                found = adj
                break
        print(f"  SA (q={q}, rho={rho}, sh={sh}, d={d}) n={n} < bnd={bnd}: best_pen={best} {'!!! FOUND CEX !!!' if found else ''}", flush=True)
        if found:
            print(f"    adj={found}", flush=True)
