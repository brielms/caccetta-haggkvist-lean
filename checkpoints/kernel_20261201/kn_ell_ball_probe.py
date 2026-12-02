import heapq
from collections import deque
import random

def bfs_layers(adj, root):
    dist = {root: 0}
    q = deque([root])
    while q:
        u = q.popleft()
        for w in adj[u]:
            if w not in dist:
                dist[w] = dist[u] + 1
                q.append(w)
    return dist

def ell_ball_sizes(adj, layer, r):
    # ell(u -> v) = 1 + layer[u] - layer[v] >= 0
    sizes = {}
    for s in adj:
        dist = {s: 0}
        pq = [(0, s)]
        while pq:
            d, u = heapq.heappop(pq)
            if d > dist[u]:
                continue
            if d > r:
                break
            lu = layer[u]
            for v in adj[u]:
                w = 1 + lu - layer[v]
                nd = d + w
                if nd <= r and nd < dist.get(v, 10**9):
                    dist[v] = nd
                    heapq.heappush(pq, (nd, v))
        sizes[s] = len(dist)
    return sizes

def ord_ball_sizes(adj, r):
    sizes = {}
    for s in adj:
        dist = {s: 0}
        q = deque([s])
        while q:
            u = q.popleft()
            if dist[u] == r:
                continue
            for v in adj[u]:
                if v not in dist:
                    dist[v] = dist[u] + 1
                    q.append(v)
        sizes[s] = len(dist)
    return sizes

def make_core_acyclic(q):
    # L_0={0}, |L_i| = q - i + 1 for i=1..q-1, total = 1 + (q + (q-1) + ... + 2) = q(q+1)/2
    # Wait: target at T=q-1, rho=q is 1 + sum_{i=0}^{q-2} (q-i) = 1 + (q + ... + 2) = q(q+1)/2!
    layers = [[0]]
    idx = 1
    for i in range(1, q):
        L = list(range(idx, idx + (q - i + 1)))
        layers.append(L)
        idx += len(L)
    adj = {u: set() for u in range(idx)}
    adj[0].update(layers[1])
    for i in range(1, q - 1):
        # Every vertex in L_i needs outdeg >= q - i.
        # L_{i+1} has size q - i! So L_i -> L_{i+1} gives exact outdeg q - i!
        for u in layers[i]:
            adj[u].update(layers[i + 1])
    # L_{q-1} has size 2; add 1 edge inside L_{q-1} (acyclic) or leave empty
    adj[layers[q - 1][0]].add(layers[q - 1][1])
    return adj

def make_core_with_backarcs(q, back_frac=0.5, seed=0):
    # Start with make_core_acyclic(q) + add maximal random q-free arcs (including backward arcs!)
    rng = random.Random(seed)
    adj = make_core_acyclic(q)
    n = len(adj)
    # Remove some forward arcs? No, keep VGL_0 satisfied, add maximal q-free arcs,
    # OR build a q-free graph where vertices prefer backward arcs!
    pairs = [(u, v) for u in range(n) for v in range(n) if u != v and v not in adj[u]]
    rng.shuffle(pairs)
    for u, v in pairs:
        # Check if dist(v, u) <= q - 1
        d = bfs_layers(adj, v)
        if d.get(u, 10**9) >= q:
            adj[u].add(v)
    return adj

def make_backward_heavy_vgl(q):
    # Construct a q-free VGL_0 graph where early layers have backward/flat arcs if possible!
    # E.g. C_{q+1} with triangular blowup sizes [1, q, q-1, ..., 2, 1]
    sizes = [1] + [q - i + 1 for i in range(1, q)] + [1]
    parts = []
    idx = 0
    for s in sizes:
        parts.append(list(range(idx, idx + s)))
        idx += s
    adj = {u: set() for u in range(idx)}
    for i in range(len(parts)):
        nxt = parts[(i + 1) % len(parts)]
        for u in parts[i]:
            adj[u].update(nxt)
    # Also add transitive tournament inside each part?
    # Wait: if we add transitive tournament inside part i, we can drop some forward edges!
    return adj

def analyze(name, adj, q):
    n = len(adj)
    layer = bfs_layers(adj, 0)
    r = q // 2
    eb = ell_ball_sizes(adj, layer, r)
    ob = ord_ball_sizes(adj, r)
    sum_eb = sum(eb.values())
    sum_ob = sum(ob.values())
    cap = n * (n + 1) / 2.0
    print(f"{name:28s} q={q:2d} n={n:3d} | ord_sum/cap={sum_ob/cap:.4f} | ell_sum/cap={sum_eb/cap:.4f}")
    # Check per-layer minimum of ell_ball vs target remaining tail 1 + sum_{j=i}^{q-2} (q-j)
    by_layer = {}
    for u, l in layer.items():
        by_layer.setdefault(l, []).append(u)
    viol_ell = 0
    min_ratio = 999.0
    for l in sorted(by_layer):
        if l >= q - 1:
            continue
        rem_target = 1 + sum(q - j for j in range(l, q - 1))
        min_e = min(eb[u] for u in by_layer[l])
        if min_e < rem_target:
            viol_ell += 1
        min_ratio = min(min_ratio, min_e / rem_target)
    print(f"    min_l (min|B^ell_{{q/2}}(x)| / rem_target(l)) = {min_ratio:.4f} (layers below rem_target: {viol_ell})")

for q in [8, 12, 16]:
    analyze(f"AcyclicCore(q={q})", make_core_acyclic(q), q)
    analyze(f"TriCycle(q={q})", make_backward_heavy_vgl(q), q)
    analyze(f"MaxBackCore(q={q})", make_core_with_backarcs(q, seed=1), q)
