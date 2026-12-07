"""Annealing search against the Turan form for even q = 2b (inspection only).

Looks for a q-free r-out-regular digraph on n vertices whose comparability graph G_b (u ~ w when one reaches
the other in at most b steps) has clique number below ceil(n / (n - q r)).  Moves: redirect one arc u -> v to
u -> w, kept only when no closed walk of length <= q appears.  Energy: omega(G_b) + edges(G_b) / n^2.
Starts: the circulant C_n(1..r) and random greedy q-free digraphs.

Output per case: the smallest omega seen, the Turan requirement, and the digraph attaining it.
Usage: python3 turan_anneal.py [steps_per_start] [starts]
"""
import json, math, random, sys
from multiprocessing import Pool
import numpy as np

CASES = [(4, 2, 10), (4, 2, 11), (4, 3, 14), (4, 3, 15), (4, 3, 16), (4, 4, 18), (4, 4, 19), (4, 4, 20),
         (4, 4, 21), (4, 5, 22), (4, 5, 23), (4, 5, 24), (4, 5, 26), (4, 6, 26), (4, 6, 27), (4, 6, 28),
         (4, 6, 30), (4, 8, 34), (4, 8, 36), (4, 8, 40), (6, 3, 20), (6, 3, 21), (6, 3, 22), (6, 4, 26),
         (6, 4, 27), (6, 4, 28), (8, 3, 26), (8, 3, 27), (2, 5, 12), (2, 5, 13)]

def reach_upto(A, k):
    """Boolean matrix: w reached from u by a walk of 1..k arcs."""
    R = A.copy(); P = A.copy()
    for _ in range(k - 1):
        P = (P.astype(np.uint8) @ A.astype(np.uint8)) > 0
        R |= P
    return R

def qfree(A, q):
    return not reach_upto(A, q).diagonal().any()

def clique_number(G):
    n = len(G); nb = [0] * n
    for u in range(n):
        for v in range(n):
            if G[u, v]: nb[u] |= 1 << v
    best = 0
    def rec(P, size):
        nonlocal best
        if size + bin(P).count("1") <= best: return
        if P == 0:
            best = max(best, size); return
        # pivot: vertex of P with most neighbours in P
        piv = max((v for v in range(n) if P >> v & 1), key=lambda v: bin(P & nb[v]).count("1"))
        cand = P & ~nb[piv]
        while cand:
            v = (cand & -cand).bit_length() - 1
            rec(P & nb[v], size + 1)
            P &= ~(1 << v); cand &= ~(1 << v)
            if size + bin(P).count("1") <= best: return
    rec((1 << n) - 1, 0)
    return best

def energy(A, b):
    R = reach_upto(A, b); G = R | R.T
    return clique_number(G), int(G.sum()) // 2

def random_start(n, r, q, rng):
    for _ in range(200):
        A = np.zeros((n, n), dtype=bool); ok = True
        order = list(range(n)); rng.shuffle(order)
        for u in order:
            cands = [w for w in range(n) if w != u]; rng.shuffle(cands); got = 0
            for w in cands:
                if got == r: break
                A[u, w] = True
                if reach_upto(A, q)[u, u]: A[u, w] = False
                else: got += 1
            if got < r: ok = False; break
        if ok and qfree(A, q): return A
    return None

def circulant(n, r):
    A = np.zeros((n, n), dtype=bool)
    for u in range(n):
        for j in range(1, r + 1): A[u, (u + j) % n] = True
    return A

def anneal(args):
    q, r, n, steps, starts, seed = args
    rng = random.Random(seed); b = q // 2; need = -(-n // (n - q * r))
    best = (10 ** 9, None, None)
    for s in range(starts):
        A = circulant(n, r) if s == 0 else random_start(n, r, q, rng)
        if A is None: continue
        om, ed = energy(A, b); E = om + ed / n ** 2
        if om < best[0]: best = (om, ed, A.copy())
        for t in range(steps):
            T = 0.6 * (1 - t / steps) + 0.02
            u = rng.randrange(n); outs = [v for v in range(n) if A[u, v]]
            v = rng.choice(outs); w = rng.randrange(n)
            if w == u or A[u, w]: continue
            A[u, v] = False; A[u, w] = True
            if reach_upto(A, q)[u, u]:
                A[u, v] = True; A[u, w] = False; continue
            om2, ed2 = energy(A, b); E2 = om2 + ed2 / n ** 2
            if E2 <= E or rng.random() < math.exp((E - E2) / T):
                om, ed, E = om2, ed2, E2
                if om < best[0]: best = (om, ed, A.copy())
                if om < need: break
            else:
                A[u, v] = True; A[u, w] = False
        if best[0] < need: break
    om, ed, A = best
    adj = None if A is None else [[int(v) for v in np.nonzero(A[u])[0]] for u in range(n)]
    return dict(q=q, r=r, n=n, turan_need=need, trivial=b + 1, omega_min_seen=om, edges=ed,
                counterexample=bool(om < need), adj=adj)

if __name__ == "__main__":
    steps = int(sys.argv[1]) if len(sys.argv) > 1 else 20000
    starts = int(sys.argv[2]) if len(sys.argv) > 2 else 6
    jobs = [(q, r, n, steps, starts, 1000 * q + 37 * r + n) for (q, r, n) in CASES]
    with Pool(4) as pool, open("/content/turan_anneal.jsonl", "a") as f:
        for res in pool.imap_unordered(anneal, jobs):
            f.write(json.dumps(res) + "\n"); f.flush()
            print(json.dumps({k: v for k, v in res.items() if k != "adj"}), flush=True)
            if res["counterexample"]: print("   adj =", res["adj"], flush=True)
    print("DONE", flush=True)
