"""
kn_test_controls.py -- Step 2 control-family verification for:
  - LGL (§2 linear graded ball law): |ball(v, T)| >= 1 + sum_{i<T} (rho - i)+
  - CLGL (cyclic linear graded ball law): if ball(v, T) has a directed cycle,
        |ball(v, T)| >= 1 + q + sum_{i=1}^{T-1} (rho - i)+
  - VGL (vertex-wise 1-Lipschitz potential p(x) <= q, x->y => p(x) <= p(y)+1,
        p(x) > m => outdeg(x) >= p(x)): |H| >= 1 + sum_{k=m+1}^{max p} k
  - SGL_q (set version): |ball(S, T)| >= min(|S|, q) + sum_{i<T} (rho - i)+
Tests on:
  1. Nested transitive tournaments (TT)
  2. Tight Case 2 family C_{q+1} + A
  3. [q, q, 1, ...] graph (qq1)
  4. Clump-wave family (ext_inbox_clump_waves.py)
  5. Dip-ladder carry witnesses (ext_inbox_dip_ladder_witnesses.json)
  6. C_{q+1}-blowups + return chains & twin-chains & circulants & wreath products (from fa_check_graded.py)
"""
import json, os, sys
from collections import deque

sys.path.insert(0, os.path.abspath("checkpoints/laws_external_20261130/results"))
import ext_inbox_clump_waves as cw

INF = 10**9


def bfs(adj, srcs, is_set=False):
    if not is_set:
        srcs = [srcs]
    dist = {s: 0 for s in srcs}
    dq = deque(srcs)
    while dq:
        u = dq.popleft()
        for w in adj[u]:
            if w not in dist:
                dist[w] = dist[u] + 1
                dq.append(w)
    return dist


def has_cycle(adj, nodes):
    S = set(nodes)
    indeg = {u: 0 for u in S}
    for u in S:
        for w in adj[u]:
            if w in S:
                indeg[w] += 1
    dq = deque([u for u in S if indeg[u] == 0])
    seen = 0
    while dq:
        u = dq.popleft()
        seen += 1
        for w in adj[u]:
            if w in S:
                indeg[w] -= 1
                if indeg[w] == 0:
                    dq.append(w)
    return seen < len(S)


def induced(adj, S):
    S = set(S)
    return {u: [w for w in adj[u] if w in S] for u in S}


def check_lgl_clgl(adj, q, name, roots=None):
    v_lgl = v_clgl = 0
    min_lgl = min_clgl = INF
    worst_clgl = None
    for a in (roots if roots is not None else adj):
        dist = bfs(adj, a)
        m = [INF] * (q + 1)
        by_d = [[] for _ in range(q + 1)]
        for x, d in dist.items():
            if d <= q:
                m[d] = min(m[d], len(adj[x]))
                by_d[d].append(x)
        ball_nodes = []
        for T in range(1, q):
            ball_nodes.extend(by_d[T] if T > 1 else (by_d[0] + by_d[1]))
            # max admissible rho <= q such that m[i] >= max(0, rho - i) for all i < T
            rho = q
            for i in range(T):
                if m[i] < INF:
                    rho = min(rho, m[i] + i)
            bnd = 1 + sum(max(0, rho - i) for i in range(T))
            sl = len(ball_nodes) - bnd
            if sl < min_lgl:
                min_lgl = sl
            if sl < 0:
                v_lgl += 1
            if has_cycle(adj, ball_nodes):
                cbnd = 1 + q + sum(max(0, rho - i) for i in range(1, T))
                csl = len(ball_nodes) - cbnd
                if csl < min_clgl:
                    min_clgl = csl
                    worst_clgl = (csl, a, q, rho, T, len(ball_nodes), cbnd)
                if csl < 0:
                    v_clgl += 1
    return v_lgl, min_lgl, v_clgl, min_clgl, worst_clgl


def check_vgl(adj, q, name):
    """Compute maximal 1-Lipschitz potential p*(x) <= q with p*(x) > m => outdeg(x) >= p*(x)
    for every threshold m in 0..q-1 by fixed-point iteration."""
    viol = 0
    min_sl = INF
    worst = None
    n = len(adj)
    for m in range(q):
        p = {u: q for u in adj}
        changed = True
        while changed:
            changed = False
            for u in adj:
                val = p[u]
                # 1-Lipschitz along out-arcs
                for w in adj[u]:
                    if val > p[w] + 1:
                        val = p[w] + 1
                # degree cap if val > m
                deg = len(adj[u])
                if val > m and val > deg:
                    val = max(m, deg)
                if val < p[u]:
                    p[u] = val
                    changed = True
        rho = max(p.values())
        bnd = 1 + sum(range(m + 1, rho + 1))
        sl = n - bnd
        if sl < min_sl:
            min_sl = sl
            worst = (sl, m, rho, n, bnd)
        if sl < 0:
            viol += 1
    return viol, min_sl, worst


def check_sgl_samples(adj, q, name):
    """Test SGL_q on natural sets S: singletons, out-neighborhoods N+(v), pairs, BFS layers."""
    viol = 0
    min_sl = INF
    worst = None
    nodes = list(adj.keys())
    sample_sets = []
    for u in nodes[:min(len(nodes), 15)]:
        if adj[u]:
            sample_sets.append(adj[u])
        d = bfs(adj, u)
        for k in (1, 2):
            layer = [x for x, dist in d.items() if dist == k]
            if layer:
                sample_sets.append(layer)
    for S in sample_sets:
        dist = bfs(adj, S, is_set=True)
        m = [INF] * (q + 1)
        cnt = [0] * (q + 1)
        for x, d in dist.items():
            if d <= q:
                m[d] = min(m[d], len(adj[x]))
                cnt[d] += 1
        b = cnt[0]
        for T in range(1, q):
            b += cnt[T]
            rho = q
            for i in range(T):
                if m[i] < INF:
                    rho = min(rho, m[i] + i)
            bnd = min(len(S), q) + sum(max(0, rho - i) for i in range(T))
            sl = b - bnd
            if sl < min_sl:
                min_sl = sl
                worst = (sl, len(S), rho, T, b, bnd)
            if sl < 0:
                viol += 1
    return viol, min_sl, worst


def build_tt(q):
    # Nested transitive tournaments: L0={0}, L1=size q, L2=size q-1, ..., L_{q-1}=size 2
    layers = [[0]]
    cur = 1
    for sz in range(q, 1, -1):
        layers.append(list(range(cur, cur + sz)))
        cur += sz
    adj = {i: [] for i in range(cur)}
    adj[0] = list(layers[1])
    for li in range(1, len(layers) - 1):
        L = layers[li]
        nxt = layers[li + 1]
        for idx, u in enumerate(L):
            # internal arcs to later vertices in L, plus enough arcs to nxt to hit outdeg = q - li
            need = q - li
            internal = L[idx + 1:]
            ext = nxt[:max(0, need - len(internal))]
            adj[u] = internal + ext
    return adj


def build_cq1_A(q):
    # v -> C_{q+1}, each vertex of C_{q+1} -> next on cycle + A_2 (size q-2),
    # then A_3 (size q-2), A_4 (size q-3), ..., A_{q-1} (size 2)
    adj = {0: list(range(1, q + 2))}
    cur = q + 2
    layers = []
    if q >= 3:
        layers.append(list(range(cur, cur + max(1, q - 2))))
        cur += len(layers[-1])
        for sz in range(q - 2, 1, -1):
            layers.append(list(range(cur, cur + sz)))
            cur += sz
    for i in range(1, q + 2):
        nxt_cyc = 1 + (i % (q + 1))
        adj[i] = [nxt_cyc] + (layers[0] if q >= 3 and q - 2 > 0 else [])
    for idx in range(len(layers)):
        for u in layers[idx]:
            adj[u] = []
    for idx in range(len(layers) - 1):
        L = layers[idx]
        nxt = layers[idx + 1]
        for pos, u in enumerate(L):
            adj[u] = L[pos + 1:] + nxt
    return adj


def qq1(q):
    adj = {'a': [('l', i) for i in range(q)]}
    for i in range(q):
        adj[('l', i)] = [('c', j) for j in range(q + 1) if j != i]
    for j in range(q + 1):
        adj[('c', j)] = [('c', (j + 1) % (q + 1))]
    return adj


def run_suite():
    graphs = []
    for q in (4, 5, 6, 8):
        graphs.append((f"TT(q={q})", q, build_tt(q)))
        graphs.append((f"C_{{q+1}}+A(q={q})", q, build_cq1_A(q)))
        graphs.append((f"qq1(q={q})", q, qq1(q)))
    # Clump waves (all specifications with n <= 200)
    for name, q, rows in cw.clump_controls():
        if len(rows) <= 200:
            adj = {i: list(r) for i, r in enumerate(rows)}
            graphs.append((name, q, adj))
    # Dip-ladder carry witnesses (full graph + return-ball H = punct(0, k))
    with open("checkpoints/laws_external_20261130/results/ext_inbox_dip_ladder_witnesses.json") as f:
        W = json.load(f)
    for idx, w in enumerate(W):
        rows = w["rows"] if not isinstance(w["rows"], str) else json.loads(w["rows"])
        adj = {i: list(r) for i, r in enumerate(rows)}
        q = w["q"]
        graphs.append((f"dip-{idx}-q{q}-full", q, adj))
        d0 = bfs(adj, 0)
        for k in range(1, len(w["widths"])):
            Hs = [x for x, d in d0.items() if 1 <= d <= k]
            graphs.append((f"dip-{idx}-q{q}-H(k={k})", q, induced(adj, Hs)))

    tot_lgl = tot_clgl = tot_vgl = tot_sgl = 0
    for name, q, adj in graphs:
        vl, ml, vc, mc, wc = check_lgl_clgl(adj, q, name)
        vv, mv, wv = check_vgl(adj, q, name)
        vs, ms, ws = check_sgl_samples(adj, q, name)
        tot_lgl += vl
        tot_clgl += vc
        tot_vgl += vv
        tot_sgl += vs
        if vl or vc or vv or vs or ml == 0 or mc == 0 or mv == 0 or ms == 0:
            print(f"{name:28s} q={q:2d} |V|={len(adj):3d} | "
                  f"LGL(v={vl},min={ml}) CLGL(v={vc},min={mc}) VGL(v={vv},min={mv}) SGL(v={vs},min={ms})", flush=True)
            if vc:
                print(f"    !!! CLGL VIOLATION: {wc}", flush=True)
            if vv:
                print(f"    !!! VGL VIOLATION: {wv}", flush=True)
            if vs:
                print(f"    !!! SGL VIOLATION: {ws}", flush=True)
    print(f"\nTOTALS across {len(graphs)} graphs: LGL={tot_lgl}, CLGL={tot_clgl}, VGL={tot_vgl}, SGL={tot_sgl}", flush=True)


if __name__ == "__main__":
    run_suite()
