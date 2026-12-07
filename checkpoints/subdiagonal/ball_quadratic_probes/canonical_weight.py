"""Canonical weight by replicator dynamics started at the uniform weight (inspection only).

W = A_sym + A_sym^T.  The map psi -> psi * (W psi) / (psi^T W psi) never decreases psi^T W psi (Baum-Eagon), so
Q(1) <= Q(s + s^-) <= Q(psi_2) <= ... <= Q(psi_inf), and psi_inf is a deterministic function of the digraph.
Tested on (a) source-heavy towers C_4[H] at q = 3 that defeat pi, 1 + t/r^2, d^- and s + s^-;
(b) k-drop bands; (c) annealed small q-free out-regular digraphs chosen to minimise Q(psi_inf).
CH needs Q > -1/2.
"""
import numpy as np, random, sys
from tower_q3 import build, tower

def sym_weight(A, q):
    n = A.shape[0]; b = q // 2; hi = q - b
    reach = np.zeros((n, n), dtype=bool); cur = A > 0; W = np.zeros((n, n))
    P = cur.copy(); Af = A.astype(np.float32)
    for k in range(1, hi + 1):
        if k > 1: P = P | ((P.astype(np.float32) @ Af) > 0)
        if k == b: W += 0.5 * P
        if k == hi: W += 0.5 * P
    Pq = P.copy()
    for k in range(hi + 1, q + 1): Pq = Pq | ((Pq.astype(np.float32) @ Af) > 0)
    free = not Pq.diagonal().any()
    np.fill_diagonal(W, 0.0)
    return W + W.T, free

def replicator(W, iters=20000, tol=1e-12):
    n = W.shape[0]; p = np.ones(n) / n; hist = []
    for t in range(iters):
        g = W @ p; val = float(p @ g)
        if t in (0, 1, 2, 5, 10, 100, 1000): hist.append((t, val))
        new = p * g / val
        if np.abs(new - p).sum() < tol: p = new; break
        p = new
    return p, float(p @ W @ p), hist, t

def Qof(val, n, q, r): return n * val / 2 - q * r / 2

def show(name, A, q):
    n = A.shape[0]; r = int(A.sum(1)[0]); W, free = sym_weight(A, q)
    p, val, hist, t = replicator(W)
    supp = int((p > 1e-9).sum())
    print(f"{name}: n={n} r={r} free={free} Q(1)={Qof(hist[0][1], n, q, r):+.4f} "
          f"Q after 1,2,10 steps={[round(Qof(v, n, q, r), 3) for (s, v) in hist if s in (1, 2, 10)]} "
          f"Q(psi_inf)={Qof(val, n, q, r):+.4f} support={supp}/{n} iters={t}", flush=True)
    return Qof(val, n, q, r)

def band(q, k, L, bd):
    r = (q + 1) * k + 1; sizes = [r] + [r - k] * bd + [r] * (L - 1 - bd); ik = [k] * bd + [0] * (L - bd)
    offs = [0]
    for s in sizes: offs.append(offs[-1] + s)
    n = offs[-1]; A = np.zeros((n, n), dtype=np.float32)
    for s in range(L):
        sz = sizes[s]; off = offs[s]; nx = offs[(s + 1) % L]
        for i in range(sz):
            for st in range(1, ik[s] + 1): A[off + i, off + (i + st) % sz] = 1
            for j in range(r - ik[s]): A[off + i, nx + j] = 1
    return A

def anneal(q, r, n, steps, seed):
    rng = random.Random(seed)
    def qfree(adj):
        A = np.zeros((n, n), dtype=np.float32)
        for u in range(n): A[u, adj[u]] = 1
        P = A > 0; R = P.copy()
        for _ in range(q - 1): R = R | ((R.astype(np.float32) @ A) > 0)
        return (not R.diagonal().any()), A
    # start: cycle power padded with extra vertices pointing into it
    m = q * r + 1; adj = [[(u + s) % m for s in range(1, r + 1)] for u in range(m)]
    for u in range(m, n): adj.append(rng.sample(range(m), r))
    ok, A = qfree(adj)
    if not ok: return None
    def score(A):
        W, _ = sym_weight(A, q); p, val, _, _ = replicator(W, iters=3000, tol=1e-10); return Qof(val, n, q, r)
    cur = score(A); best = (cur, [list(a) for a in adj]); T = 0.3
    for it in range(steps):
        u = rng.randrange(n); i = rng.randrange(r); v = rng.randrange(n)
        if v == u or v in adj[u]: continue
        old = adj[u][i]; adj[u][i] = v; ok, A2 = qfree(adj)
        if not ok: adj[u][i] = old; continue
        s = score(A2)
        if s <= cur or rng.random() < np.exp((cur - s) / T): cur = s
        else: adj[u][i] = old
        if cur < best[0]: best = (cur, [list(a) for a in adj])
        T = max(0.01, T * 0.999)
    return best

if __name__ == "__main__":
    print("== towers C_4[H], q = 3 ==", flush=True)
    for (j, k, s, g) in [(2, 7, 18, 2), (3, 10, 20, 8), (3, 10, 30, 24), (2, 7, 40, 30)]:
        L, H = build(j, k, s, g); n, A = tower(L, H); show(f"C4[H(j={j},k={k},s={s},g={g})]", A, 3)
    print("== k-drop bands ==", flush=True)
    for (q, k, L, bd) in [(3, 3, 4, 2), (3, 5, 4, 2), (4, 3, 5, 4), (6, 3, 7, 3), (8, 3, 9, 4), (6, 2, 12, 3)]:
        show(f"band(q={q},k={k},L={L},bd={bd})", band(q, k, L, bd), q)
    print("== annealing against the canonical weight ==", flush=True)
    for (q, r, n) in [(3, 2, 9), (3, 2, 11), (3, 3, 12), (3, 3, 14), (4, 2, 11), (4, 2, 13), (4, 3, 15), (3, 4, 16), (5, 2, 14)]:
        worst = None
        for seed in range(6):
            b = anneal(q, r, n, 1500, seed)
            if b is not None and (worst is None or b[0] < worst[0]): worst = b
        print(f"anneal q={q} r={r} n={n}: min Q(psi_inf) found = {worst[0]:+.4f}  adj={worst[1]}", flush=True)
    print("DONE", flush=True)
