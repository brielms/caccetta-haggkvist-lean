import random
from collections import deque

def bfs_dist(adj, start):
    dist = {start: 0}
    q = deque([start])
    while q:
        u = q.popleft()
        du = dist[u]
        for w in adj[u]:
            if w not in dist:
                dist[w] = du + 1
                q.append(w)
    return dist

def reverse_adj(adj):
    radj = {u: set() for u in adj}
    for u, ns in adj.items():
        for w in ns:
            radj[w].add(u)
    return radj

def girth(adj):
    best = 10**9
    for s in adj:
        dist = {s: 0}
        q = deque([s])
        while q:
            u = q.popleft()
            du = dist[u]
            if du + 1 >= best:
                continue
            for w in adj[u]:
                if w == s:
                    if du + 1 < best:
                        best = du + 1
                elif w not in dist:
                    dist[w] = du + 1
                    q.append(w)
    return best

def psi(adj, alpha=0.0):
    return sum(1.0 / (len(adj[u]) + alpha) for u in adj)

def pivot_contract(adj, radj, v, k):
    # A_k = B^-_k(v)
    in_dist = bfs_dist(radj, v)
    Ak = {u for u, d in in_dist.items() if d <= k}
    B = adj[v]
    if Ak & B:
        return None  # k+1 >= girth
    U = set(adj.keys()) - Ak
    if not U:
        return {}
    new_adj = {}
    for x in U:
        ns = adj[x]
        if ns & Ak:
            new_adj[x] = (ns & U) | (B - {x})
        else:
            new_adj[x] = ns & U
    # Check sink-free
    if any(len(ns) == 0 for ns in new_adj.values()):
        return None
    return new_adj

def test_graph(name, adj, alpha=0.0):
    g = girth(adj)
    radj = reverse_adj(adj)
    p0 = psi(adj, alpha)
    best_ratio = -1e9
    best_info = None
    best_gain_minus_drop = -1e9
    best_gmd_info = None
    for v in adj:
        in_dist = bfs_dist(radj, v)
        max_k = min(g - 2, max(in_dist.values()))
        for k in range(1, max_k + 1):
            new_adj = pivot_contract(adj, radj, v, k)
            if new_adj is None or len(new_adj) == 0:
                continue
            p1 = psi(new_adj, alpha)
            gain = p0 - p1
            drop = k + 1
            ratio = gain / drop
            if ratio > best_ratio:
                best_ratio = ratio
                best_info = (v, k, len(adj) - len(new_adj), gain, drop, girth(new_adj))
            if gain - drop > best_gain_minus_drop:
                best_gain_minus_drop = gain - drop
                best_gmd_info = (v, k, len(adj) - len(new_adj), gain, drop)
    print(f"{name:28s} n={len(adj):3d} g={g:2d} Psi={p0:6.2f} | best gain/(k+1)={best_ratio:6.3f} {best_info}")

# 1. Blow-ups of C_{q+1}
def blowup_cycle(sizes):
    q1 = len(sizes)
    verts = []
    parts = []
    idx = 0
    for s in sizes:
        part = list(range(idx, idx + s))
        parts.append(part)
        verts.extend(part)
        idx += s
    adj = {u: set() for u in verts}
    for i in range(q1):
        nxt = parts[(i + 1) % q1]
        for u in parts[i]:
            adj[u].update(nxt)
    return adj

# 2. Core(q, q, q-1) — standard graded core
def graded_core(q):
    # Layers 0..q-1, |L_0|=1, |L_i|=q-i+1 for i=1..q-1
    layers = [[0]]
    idx = 1
    for i in range(1, q):
        L = list(range(idx, idx + (q - i + 1)))
        layers.append(L)
        idx += len(L)
    adj = {u: set() for u in range(idx)}
    # L_0 -> L_1 (q edges)
    adj[0].update(layers[1])
    for i in range(1, q - 1):
        L = layers[i]
        # transitive tournament inside L_i? Wait: L_i has size q-i+1,
        # each vertex needs d^+ >= q-i. L_{i+1} has size q-i.
        # So all L_i -> L_{i+1} already gives d^+ = q-i!
        # Plus to make it strongly connected without <=q cycles:
        # L_{q-1} has size 2; put edge from L_{q-1} to L_0? Dist(0, L_{q-1})=q-1, so L_{q-1}->0 makes q-cycle!
        # So add L_q of size 1, L_{q-1}->L_q->0 gives (q+1)-cycle!
        for u in L:
            adj[u].update(layers[i + 1])
    # Add L_q of size 1 with arc to 0
    Lq = idx
    adj[Lq] = {0}
    for u in layers[q - 1]:
        adj[u].add(Lq)
    return adj

# 3. Richer graded core with internal transitive tournament + back-arcs to 0 (girth q+1)
def graded_core_tight(q):
    # Standard extremal SCC for VGL_0 at T=q-1 (size 1 + q(q+1)/2):
    #Wait: L_0={0}, |L_i| = q-i+1 for i=1..q-1 gives total 1 + (q + (q-1) + ... + 2) = q(q+1)/2.
    # For girth q+1, vertices at distance q-1 CANNOT point to 0 (that's length q).
    # Instead, put a transitive tournament inside L_1..L_{q-1} where last vertex of L_i has d^+ = q-i,
    # OR blow up C_{q+1} with triangular profile!
    sizes = [1] + [q - i + 1 for i in range(1, q)] + [1]
    return blowup_cycle(sizes)

# 4. Random maximal q-free digraphs
def random_max_qfree(n, q, seed=0):
    rng = random.Random(seed)
    adj = {u: set() for u in range(n)}
    # Start with a (q+1)-cycle on 0..q and attach rest
    for i in range(q + 1):
        adj[i].add((i + 1) % (q + 1))
    for u in range(q + 1, n):
        adj[u].add(rng.randrange(q + 1))
    # Greedily add random arcs that don't create <=q cycle
    pairs = [(u, v) for u in range(n) for v in range(n) if u != v]
    rng.shuffle(pairs)
    for u, v in pairs:
        if v in adj[u]:
            continue
        # Check if dist(v, u) <= q - 1
        d = bfs_dist(adj, v)
        if d.get(u, 10**9) >= q:
            adj[u].add(v)
    return adj

test_graph("C_11 blowup 3", blowup_cycle([3]*11))
test_graph("C_11 blowup 5", blowup_cycle([5]*11))
test_graph("C_9 [10,10,1,1,1,1,1,1,1]", blowup_cycle([10,10,1,1,1,1,1,1,1]))
test_graph("C_11 [10,9,8,7,6,5,4,3,2,1,1]", blowup_cycle([10,9,8,7,6,5,4,3,2,1,1]))
test_graph("C_15 triangular", blowup_cycle([15-i for i in range(15)]))
test_graph("C_20 triangular", blowup_cycle([20-i for i in range(20)]))
for s in range(5):
    test_graph(f"RandMax(n=35,q=8,s={s})", random_max_qfree(35, 8, s))
for s in range(5):
    test_graph(f"RandMax(n=50,q=10,s={s})", random_max_qfree(50, 10, s))
