import random, math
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

def psi(adj):
    return sum(1.0 / len(adj[u]) for u in adj)

def pivot_contract(adj, radj, v, k):
    in_dist = bfs_dist(radj, v)
    Ak = {u for u, d in in_dist.items() if d <= k}
    B = adj[v]
    if Ak & B:
        return None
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
    if any(len(ns) == 0 for ns in new_adj.values()):
        return None
    return new_adj

def circulant(n, r):
    adj = {u: set((u + j) % n for j in range(1, r + 1)) for u in range(n)}
    return adj

def blowup_circulant(n, r, weights):
    parts = []
    idx = 0
    for w in weights:
        parts.append(list(range(idx, idx + w)))
        idx += w
    adj = {u: set() for u in range(idx)}
    for i in range(n):
        for j in range(1, r + 1):
            nxt = parts[(i + j) % n]
            for u in parts[i]:
                adj[u].update(nxt)
    return adj

def test_rules(name, adj):
    g = girth(adj)
    radj = reverse_adj(adj)
    p0 = psi(adj)
    max_d = max(len(adj[u]) for u in adj)
    max_verts = [u for u in adj if len(adj[u]) == max_d]

    best_all = (-1e9, None)
    best_maxd = (-1e9, None)
    best_gmd_all = (-1e9, None)
    best_gmd_maxd = (-1e9, None)

    for v in adj:
        in_dist = bfs_dist(radj, v)
        max_k = min(g - 2, max(in_dist.values()))
        for k in range(1, max_k + 1):
            na = pivot_contract(adj, radj, v, k)
            if na is None or len(na) == 0:
                continue
            p1 = psi(na)
            gain = p0 - p1
            drop = k + 1
            ratio = gain / drop
            gmd = gain - drop
            if ratio > best_all[0]:
                best_all = (ratio, (v, k, round(gain, 3), drop))
            if gmd > best_gmd_all[0]:
                best_gmd_all = (gmd, (v, k, round(gain, 3), drop))
            if v in max_verts:
                if ratio > best_maxd[0]:
                    best_maxd = (ratio, (v, k, round(gain, 3), drop))
                if gmd > best_gmd_maxd[0]:
                    best_gmd_maxd = (gmd, (v, k, round(gain, 3), drop))
    print(f"{name:30s} n={len(adj):3d} g={g:2d} Psi={p0:6.2f} | ALL: r={best_all[0]:5.3f} g-d={best_gmd_all[0]:+6.2f} | MAXD: r={best_maxd[0]:5.3f} g-d={best_gmd_maxd[0]:+6.2f}")

print("=== Stress test: Circulants & Weighted Circulants ===")
test_rules("Circ(25, 3) [q=8]", circulant(25, 3))
test_rules("Circ(33, 4) [q=8]", circulant(33, 4))
test_rules("Circ(41, 4) [q=10]", circulant(41, 4))
test_rules("Circ(51, 5) [q=10]", circulant(51, 5))
test_rules("Circ(61, 6) [q=10]", circulant(61, 6))
test_rules("WCirc(17, 2) geometric", blowup_circulant(17, 2, [1 + (i % 5) for i in range(17)]))
test_rules("WCirc(17, 2) spike", blowup_circulant(17, 2, [10] + [1]*16))
test_rules("WCirc(17, 2) 2-spike", blowup_circulant(17, 2, [10, 10] + [1]*15))
test_rules("WCirc(17, 2) alt 5/1", blowup_circulant(17, 2, [5 if i%2==0 else 1 for i in range(17)]))
test_rules("WCirc(21, 2) tri", blowup_circulant(21, 2, [max(1, 10 - abs(i-10)) for i in range(21)]))
# Strongly connected graph with a max-degree source-like vertex (in-deg 1, out-deg 20)
def spike_indeg1(q):
    # C_{q+1} blown up by 2, plus one extra vertex v0 with in-deg 1 and out-deg 10 into V_1..V_5
    # Wait: edges into V_1..V_5 would shorten girth! Instead blow up V_1 to size 10, V_0 to size 1, rest size 2.
    sizes = [1, 10] + [2]*(q - 1)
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
    return adj

test_rules("SpikeIndeg2(q=10)", spike_indeg1(10))
# Even nastier: max-degree vertex v0 has in-degree 1, from a chain of size-1 parts, then huge out-deg 20
def nasty_maxd():
    # sizes: [1, 20, 1, 1, 1, 1, 1, 1, 1, 1, 1] -> v0 has d+=20, d-=1, B^-_k(v0) has size k+1 of d+=1!!
    # Wait: u in B^-_k(v0) has d+=1, so sum 1/d+(u) = k!! HUGE!
    # To make B^-_k(v0) have SMALL sum 1/d+(u), vertices in B^-_k(v0) must have LARGE d+!
    # E.g. sizes [20, 20, 20, 20, 20, 20, 1, 1, 1, 1, 1]: v in V_0 has d+=20, in-neighbors in V_10 have d+=20...
    # Try [1, 20, 2, 2, 2, 2, 2, 2, 2, 2, 2]: v in V_0 has d+=20, B^-_1(v)=V_10 (size 2, d+=1 -> Psi=2)!
    # What if V_10 has d+=20 (pointing to V_0 AND 19 other vertices)?
    # Let's make sizes [1, 20, 20, 1, 1, 1, 1, 1, 1, 1, 1]
    sizes = [1, 20, 20, 1, 1, 1, 1, 1, 1, 1, 1]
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
    return adj

test_rules("NastyMaxD [1,20,20,1..1]", nasty_maxd())
