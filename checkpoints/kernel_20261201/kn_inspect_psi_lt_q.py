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

def psi_val(adj):
    return sum(1.0 / len(adj[u]) for u in adj)

def make_psi_minimal(adj):
    adj = {u: set(ns) for u, ns in adj.items()}
    while True:
        radj = reverse_adj(adj)
        deleted = False
        for v in list(adj.keys()):
            if any(len(adj[u]) == 1 for u in radj[v]):
                continue
            gain = 1.0 / len(adj[v])
            loss = sum(1.0 / (len(adj[u]) - 1) - 1.0 / len(adj[u]) for u in radj[v])
            if gain >= loss - 1e-12:
                del adj[v]
                for u in radj[v]:
                    adj[u].remove(v)
                deleted = True
                break
        if not deleted:
            break
    return adj

# Reproduce the EXACT min(Psi / q) graph!
best = (999.0, None)
for q in [5, 7, 9]:
    for n in [3 * q + 5, 5 * q]:
        for seed in range(60):
            rng = random.Random(seed)
            adj = {u: set() for u in range(n)}
            for i in range(q + 1):
                adj[i].add((i + 1) % (q + 1))
            for u in range(q + 1, n):
                adj[u].add(rng.randrange(q + 1))
            prio = [rng.random() ** 3 for _ in range(n)]
            pairs = [(u, v) for u in range(n) for v in range(n) if u != v]
            pairs.sort(key=lambda uv: -(prio[uv[0]] + 0.3 * rng.random()))
            for u, v in pairs:
                if v in adj[u]:
                    continue
                d = bfs_dist(adj, v)
                if d.get(u, 10**9) >= q:
                    adj[u].add(v)
            adj = make_psi_minimal(adj)
            g = girth(adj)
            p0 = psi_val(adj)
            if p0 / q < best[0]:
                best = (p0 / q, (q, n, seed, g, p0, adj))

ratio, (q, n0, seed, g, p0, adj) = best
print(f"BEST: q={q}, orig_n={n0}, seed={seed}, n={len(adj)}, true_girth={g}, Psi={p0:.6f}, Psi/q={ratio:.6f}", flush=True)
# Verify NO self-loops, NO sinks, NO edges to deleted vertices, true girth!
verts = set(adj.keys())
assert all(v in verts and v != u for u, ns in adj.items() for v in ns), "INVALID ARC!"
assert all(len(ns) >= 1 for ns in adj.values()), "HAS SINK!"
# Check exact shortest cycle via Floyd-Warshall!
vlist = sorted(verts)
idx = {v: i for i, v in enumerate(vlist)}
m = len(vlist)
INF = 10**9
D = [[INF] * m for _ in range(m)]
for u, ns in adj.items():
    for v in ns:
        D[idx[u]][idx[v]] = 1
for k in range(m):
    for i in range(m):
        for j in range(m):
            if D[i][k] + D[k][j] < D[i][j]:
                D[i][j] = D[i][k] + D[k][j]
fw_girth = min(D[i][i] for i in range(m))
print(f"VERIFIED Floyd-Warshall girth = {fw_girth} (must be >= {q+1}), n={m}", flush=True)
degs = sorted(len(adj[u]) for u in vlist)
print(f"Out-degrees: {degs}", flush=True)
print(f"sum(1/d+) = {sum(1.0/d for d in degs):.6f}, sum(1/(d++1)) = {sum(1.0/(d+1) for d in degs):.6f}", flush=True)
# Also compute gamma*_out(adj) via scipy!
import numpy as np
from scipy.optimize import linprog
A_ub = np.zeros((m, m))
for u, ns in adj.items():
    for v in ns:
        A_ub[idx[u], idx[v]] = -1.0
res = linprog(np.ones(m), A_ub=A_ub, b_ub=-np.ones(m), bounds=(0, None), method="highs")
print(f"LP fractional domination gamma*_out = {res.fun:.6f} (CH predicts >= {q})", flush=True)
# Check SCC decomposition!
sccs = []
seen = set()
for i in range(m):
    if i in seen:
        continue
    comp = [j for j in range(m) if D[i][j] < INF and D[j][i] < INF]
    if not comp:
        comp = [i]
    for j in comp:
        seen.add(j)
    sccs.append((len(comp), [len(adj[vlist[j]]) for j in comp]))
print(f"SCCs (size, degs): {sccs}", flush=True)
