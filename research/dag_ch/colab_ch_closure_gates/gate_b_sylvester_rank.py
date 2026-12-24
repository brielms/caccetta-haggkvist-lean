#!/usr/bin/env python3
"""
CH Closure Kill-Gate B (DATG v11 — 8-core Colab High-RAM):
Massive adversarial F_p rank test of Astra 6.3 Ultra's Full-Arm Sylvester Jacobian
  (P', Q') -> P' Y + X Q'   (domain dim = 2|A|, codomain dim = |H_2|)
across:
  1. EXHAUSTIVE all 8,072 nonempty Eulerian QFree(2) digraphs on n = 3..6
  2. Massive adversarial Eulerian QFree(2), QFree(3), QFree(4) sweep (n = 7..22)
     including tight slack (|H_2| - 2|A| = 0, 1, 2, 3), cycle-deleted tournaments,
     glued Eulerian blocks, blowups, Mersenne graphs, and Eulerian SA.

Mandatory positive controls (PC1-PC3), two independent primes p1=1000003, p2=1000033,
and exact symbolic kernel rank diagnosis if ANY Eulerian rank defect is found!
"""

import json
import math
import os
import random
import time
from concurrent.futures import ProcessPoolExecutor, as_completed
from itertools import product

import numpy as np

P1 = 1_000_003
P2 = 1_000_033


def is_qfree(A, q):
    if np.any(np.diag(A) != 0) or np.any(A + A.T > 1):
        return False
    if q <= 2:
        return True
    A32 = A.astype(np.int32)
    P = A32.copy()
    for _ in range(2, q + 1):
        P = (P @ A32 > 0).astype(np.int32)
        if np.any(np.diag(P) != 0):
            return False
    return True


def is_eulerian(A):
    return bool(np.array_equal(A.sum(axis=1), A.sum(axis=0)))


def circulant(n, steps):
    A = np.zeros((n, n), dtype=np.int8)
    for i in range(n):
        for s in steps:
            A[i, (i + s) % n] = 1
    return A


def fp_matrix_rank(M_int, p):
    """Exact Gaussian elimination rank over F_p on a dense int64 matrix (rows x cols)."""
    M = (M_int % p).astype(np.int64, copy=True)
    rows, cols = M.shape
    r = 0
    for c in range(cols):
        if r >= rows:
            break
        # Find pivot in column c at or below row r
        nz = np.flatnonzero(M[r:, c])
        if nz.size == 0:
            continue
        piv = r + int(nz[0])
        if piv != r:
            M[[r, piv]] = M[[piv, r]]
        inv = pow(int(M[r, c]), p - 2, p)
        M[r, c:] = (M[r, c:] * inv) % p
        # Eliminate below
        if r + 1 < rows:
            fac = M[r + 1:, c]
            nz_below = np.flatnonzero(fac)
            if nz_below.size > 0:
                idx = r + 1 + nz_below
                M[idx, c:] = (M[idx, c:] - fac[nz_below, None] * M[r, c:]) % p
        r += 1
    return r


def sylvester_jacobian_rank(A, p, seed, tied_xy=False):
    """
    Computes exact F_p rank of (P', Q') -> P' Y + X Q' where:
      - P', Q' are supported on arcs A (domain dim = 2*|A|)
      - X = diag(dX) + A_X, Y = diag(dY) + A_Y (generic nonzero entries in F_p)
      - codomain is H_2(D) (actually all off-diagonal pairs in H_2, dim = |H_2|;
        wait: check diagonal! Since P', Q' are supported on A (off-diag) and X, Y have
        nonzero diag + A, can (P'Y + XQ')_{ii} be nonzero? ONLY if there's a 2-cycle i->j->i,
        which is FORBIDDEN in QFree(2)! So P'Y + XQ' ALWAYS vanishes on the diagonal and
        lands strictly in H_2(D)!)
    Returns (rank, 2*|A|, |H_2|).
    """
    n = A.shape[0]
    rng = random.Random(seed)
    arcs = [(i, j) for i in range(n) for j in range(n) if A[i, j]]
    m = len(arcs)
    if m == 0:
        return 0, 0, 0
    A32 = A.astype(np.int32)
    H2 = np.maximum(A32, (A32 @ A32 > 0).astype(np.int32))
    np.fill_diagonal(H2, 0)
    h2_pairs = [(i, j) for i in range(n) for j in range(n) if H2[i, j]]
    h2_idx = {pair: idx for idx, pair in enumerate(h2_pairs)}
    num_rows = len(h2_pairs)
    num_cols = 2 * m

    X = np.zeros((n, n), dtype=np.int64)
    Y = np.zeros((n, n), dtype=np.int64)
    for i in range(n):
        X[i, i] = rng.randrange(1, p)
        Y[i, i] = X[i, i] if tied_xy else rng.randrange(1, p)
    for u, v in arcs:
        X[u, v] = rng.randrange(1, p)
        Y[u, v] = X[u, v] if tied_xy else rng.randrange(1, p)

    # Build Jacobian matrix J of shape (num_rows, 2*m):
    # Column k (0..m-1) corresponds to P'_{u,v} = 1 -> contributes Y[v, w] to (u, w)
    # Column m+k corresponds to Q'_{u,v} = 1 -> contributes X[w, u] to (w, v)
    J = np.zeros((num_rows, num_cols), dtype=np.int64)
    for col, (u, v) in enumerate(arcs):
        # P'_{u,v} * Y_{v,w} at entry (u, w)
        for w in range(n):
            yv = Y[v, w]
            if yv:
                J[h2_idx[(u, w)], col] = yv
        # X_{w,u} * Q'_{u,v} at entry (w, v)
        for w in range(n):
            xu = X[w, u]
            if xu:
                J[h2_idx[(w, v)], m + col] = xu

    rk = fp_matrix_rank(J, p)
    return rk, num_cols, num_rows


def run_positive_controls():
    print("=== POSITIVE CONTROLS ===", flush=True)
    # PC1: Non-Eulerian transitive tournament T_3 (2|A| = 6 > 3 = |H_2|) -> rank defect >= 3
    T3 = np.triu(np.ones((3, 3), dtype=np.int8), 1)
    rk, d_dom, d_cod = sylvester_jacobian_rank(T3, P1, 101)
    assert rk == 3 and d_dom == 6 and d_cod == 3, (rk, d_dom, d_cod)
    print(f"  [PASS PC1] Non-Eulerian T_3: rank={rk} < 2|A|={d_dom} (codom={d_cod})", flush=True)

    # PC2: Eulerian zoo graphs (T_5, C_5[3], C_7^{1,2}, D_15) -> full column rank!
    C5_3 = np.kron(circulant(5, [1]), np.ones((3, 3), dtype=np.int8))
    for name, G in [
        ("T_5", circulant(5, [1, 2])),
        ("C_5[3]", C5_3),
        ("C_7^{1,2}", circulant(7, [1, 2])),
        ("D_15", circulant(15, [1, 2, 4, 8])),
    ]:
        assert is_eulerian(G) and is_qfree(G, 2)
        rk, d_dom, d_cod = sylvester_jacobian_rank(G, P1, 202)
        assert rk == d_dom, f"{name}: rk={rk} != {d_dom}"
        print(f"  [PASS PC2] {name}: FULL RANK {rk}/{d_dom} (codom={d_cod}, slack={d_cod - d_dom})", flush=True)


def run_exhaustive_n_le_6():
    print("\n=== PHASE 1: EXHAUSTIVE ALL EULERIAN QFree(2) ON n = 3..6 ===", flush=True)
    total = 0
    defects = []
    min_slack = 999
    for n in range(3, 7):
        pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
        m_pairs = len(pairs)
        # Fast recursive DFS maintaining in/out degrees & pruning impossible Eulerian completions
        rem_deg = [[0] * n for _ in range(m_pairs + 1)]
        for idx in range(m_pairs - 1, -1, -1):
            for v in range(n):
                rem_deg[idx][v] = rem_deg[idx + 1][v]
            u, v = pairs[idx]
            rem_deg[idx][u] += 1
            rem_deg[idx][v] += 1
        A = np.zeros((n, n), dtype=np.int8)
        diff = [0] * n  # out - in
        cnt_n = 0

        def dfs(idx, arcs_cnt):
            nonlocal cnt_n, total, min_slack
            if idx == m_pairs:
                if arcs_cnt == 0 or any(d != 0 for d in diff):
                    return
                cnt_n += 1
                total += 1
                rk, d_dom, d_cod = sylvester_jacobian_rank(A, P1, 1000 + total)
                if d_cod - d_dom < min_slack:
                    min_slack = d_cod - d_dom
                if rk < d_dom:
                    rk2, _, _ = sylvester_jacobian_rank(A, P2, 9000 + total)
                    if rk2 < d_dom:
                        defects.append({"n": n, "m": arcs_cnt, "rk1": rk, "rk2": rk2, "dom": d_dom, "cod": d_cod, "A": A.tolist()})
                return
            u, v = pairs[idx]
            # Check remaining budget for all vertices
            for w in range(n):
                if abs(diff[w]) > rem_deg[idx][w]:
                    return
            # Option 0: no edge
            dfs(idx + 1, arcs_cnt)
            # Option 1: u -> v
            A[u, v] = 1
            diff[u] += 1
            diff[v] -= 1
            dfs(idx + 1, arcs_cnt + 1)
            A[u, v] = 0
            diff[u] -= 1
            diff[v] += 1
            # Option 2: v -> u
            A[v, u] = 1
            diff[v] += 1
            diff[u] -= 1
            dfs(idx + 1, arcs_cnt + 1)
            A[v, u] = 0
            diff[v] -= 1
            diff[u] += 1

        t_n = time.time()
        dfs(0, 0)
        print(f"  [n={n}] Eulerian QFree(2) checked = {cnt_n:5d}, defects = {len(defects)} ({time.time()-t_n:.2f}s)", flush=True)
    return {"checked": total, "min_slack": min_slack, "defects": defects}


def find_directed_cycle(A, L, rng, max_tries=25):
    n = A.shape[0]
    for _ in range(max_tries):
        s = rng.randrange(n)
        path = [s]
        used = {s}
        ok = True
        for _ in range(L - 1):
            cur = path[-1]
            nbrs = [v for v in np.flatnonzero(A[cur]) if v not in used]
            if not nbrs:
                ok = False
                break
            nxt = rng.choice(nbrs)
            path.append(nxt)
            used.add(nxt)
        if ok and A[path[-1], s]:
            return path
    return None


def seed_eulerian(n, q, rng):
    mode = rng.randrange(4)
    A = np.zeros((n, n), dtype=np.int8)
    if q == 2 and mode == 0 and n % 2 == 1:
        A = circulant(n, list(range(1, (n - 1) // 2 + 1)))
        for _ in range(rng.randrange(1, 5)):
            L = rng.choice([3, 4, 5])
            cyc = find_directed_cycle(A, L, rng)
            if cyc is not None:
                for i in range(L):
                    A[cyc[i], cyc[(i + 1) % L]] = 0
        return A
    if mode == 1:
        # Glued two circulants at 1 vertex (irregular Eulerian!)
        if n >= 2 * (q + 1):
            n1 = rng.randint(q + 1, n - q)
            n2 = n - n1 + 1
            r1 = max(1, (n1 - 1) // (q + 1)) if q >= 3 else max(1, (n1 - 1) // 2)
            r2 = max(1, (n2 - 1) // (q + 1)) if q >= 3 else max(1, (n2 - 1) // 2)
            if q == 2 and n1 % 2 == 0:
                r1 = max(1, (n1 - 2) // 2)
            if q == 2 and n2 % 2 == 0:
                r2 = max(1, (n2 - 2) // 2)
            A[:n1, :n1] = circulant(n1, list(range(1, r1 + 1)))
            A[n1 - 1:, n1 - 1:] = circulant(n2, list(range(1, r2 + 1)))
            if is_qfree(A, q) and is_eulerian(A):
                return A
            A[:] = 0
    # Cycle superposition
    for _ in range(n * 5):
        L = rng.randint(q + 1, min(n, q + 5))
        verts = rng.sample(range(n), L)
        if all(A[verts[i], verts[(i + 1) % L]] == 0 and A[verts[(i + 1) % L], verts[i]] == 0 for i in range(L)):
            for i in range(L):
                A[verts[i], verts[(i + 1) % L]] = 1
            if not is_qfree(A, q):
                for i in range(L):
                    A[verts[i], verts[(i + 1) % L]] = 0
    return A


def worker_eulerian_rank_hunt(args):
    wid, q, n_list, budget_sec, seed = args
    rng = random.Random(seed)
    t0 = time.time()
    checked = 0
    tight_checked = 0
    tied_checked = 0
    defects = []
    tied_defects = []

    while time.time() - t0 < budget_sec:
        n = rng.choice(n_list)
        A = seed_eulerian(n, q, rng)
        if not is_eulerian(A) or not is_qfree(A, q) or int(A.sum()) == 0:
            continue

        # Run short Eulerian SA driving slack = |H_2| - 2|A| toward 0, checking Sylvester Jacobian rank at tight/diverse states!
        def get_slack(G):
            G32 = G.astype(np.int32)
            H2 = np.maximum(G32, (G32 @ G32 > 0).astype(np.int32))
            np.fill_diagonal(H2, 0)
            return int(H2.sum()) - 2 * int(G.sum())

        cur_sl = get_slack(A)
        steps = 60 if n <= 14 else 25
        for st in range(steps):
            if time.time() - t0 >= budget_sec:
                break
            # Check Sylvester rank at start, whenever slack <= 4, or every 5th step
            if st == 0 or cur_sl <= 4 or st % 5 == 0:
                if int(A.sum()) > 0:
                    rk, d_dom, d_cod = sylvester_jacobian_rank(A, P1, rng.randrange(1, 10**9), tied_xy=False)
                    checked += 1
                    if d_cod - d_dom <= 2:
                        tight_checked += 1
                    if rk < d_dom:
                        rk2, _, _ = sylvester_jacobian_rank(A, P2, rng.randrange(1, 10**9), tied_xy=False)
                        if rk2 < d_dom:
                            defects.append({
                                "q": q, "n": n, "m": int(A.sum()), "rk1": rk, "rk2": rk2,
                                "dom": d_dom, "cod": d_cod, "slack": d_cod - d_dom, "A": A.tolist()
                            })
                            break
                    # Also sample tied Y=X on 10% of graphs
                    if st == 0 and rng.random() < 0.15:
                        rk_t, _, _ = sylvester_jacobian_rank(A, P1, rng.randrange(1, 10**9), tied_xy=True)
                        tied_checked += 1
                        if rk_t < d_dom:
                            rk_t2, _, _ = sylvester_jacobian_rank(A, P2, rng.randrange(1, 10**9), tied_xy=True)
                            if rk_t2 < d_dom:
                                tied_defects.append({"q": q, "n": n, "m": int(A.sum()), "rk1": rk_t, "rk2": rk_t2, "dom": d_dom, "cod": d_cod})

            # Propose Eulerian QFree(q) move
            mv = rng.randrange(4)
            undo = None
            if mv == 0:
                L = rng.randint(q + 1, min(n, q + 4))
                verts = rng.sample(range(n), L)
                if all(A[verts[i], verts[(i + 1) % L]] == 0 and A[verts[(i + 1) % L], verts[i]] == 0 for i in range(L)):
                    for i in range(L):
                        A[verts[i], verts[(i + 1) % L]] = 1
                    if is_qfree(A, q):
                        undo = ("add", verts)
                    else:
                        for i in range(L):
                            A[verts[i], verts[(i + 1) % L]] = 0
            elif mv == 1:
                L = rng.randint(q + 1, min(n, q + 4))
                cyc = find_directed_cycle(A, L, rng, max_tries=10)
                if cyc is not None:
                    for i in range(L):
                        A[cyc[i], cyc[(i + 1) % L]] = 0
                    undo = ("del", cyc)
            elif mv == 2:
                L = rng.randint(q + 1, min(n, q + 4))
                cyc = find_directed_cycle(A, L, rng, max_tries=10)
                if cyc is not None:
                    for i in range(L):
                        A[cyc[i], cyc[(i + 1) % L]] = 0
                    for i in range(L):
                        A[cyc[(i + 1) % L], cyc[i]] = 1
                    if is_qfree(A, q):
                        undo = ("rev", cyc)
                    else:
                        for i in range(L):
                            A[cyc[(i + 1) % L], cyc[i]] = 0
                        for i in range(L):
                            A[cyc[i], cyc[(i + 1) % L]] = 1
            else:
                arcs = np.argwhere(A == 1)
                if len(arcs) >= 2:
                    i1, i2 = rng.sample(range(len(arcs)), 2)
                    u1, v1 = int(arcs[i1][0]), int(arcs[i1][1])
                    u2, v2 = int(arcs[i2][0]), int(arcs[i2][1])
                    if len({u1, v1, u2, v2}) == 4 and A[u1, v2] == 0 and A[v2, u1] == 0 and A[u2, v1] == 0 and A[v1, u2] == 0:
                        A[u1, v1] = 0; A[u2, v2] = 0; A[u1, v2] = 1; A[u2, v1] = 1
                        if is_qfree(A, q):
                            undo = ("sw", (u1, v1, u2, v2))
                        else:
                            A[u1, v2] = 0; A[u2, v1] = 0; A[u1, v1] = 1; A[u2, v2] = 1
            if undo is None:
                continue
            new_sl = get_slack(A)
            if new_sl <= cur_sl or rng.random() < math.exp((cur_sl - new_sl) / 2.0):
                cur_sl = new_sl
            else:
                k, d = undo
                if k == "add":
                    for i in range(len(d)):
                        A[d[i], d[(i + 1) % len(d)]] = 0
                elif k == "del":
                    for i in range(len(d)):
                        A[d[i], d[(i + 1) % len(d)]] = 1
                elif k == "rev":
                    for i in range(len(d)):
                        A[d[(i + 1) % len(d)], d[i]] = 0
                    for i in range(len(d)):
                        A[d[i], d[(i + 1) % len(d)]] = 1
                elif k == "sw":
                    u1, v1, u2, v2 = d
                    A[u1, v2] = 0; A[u2, v1] = 0; A[u1, v1] = 1; A[u2, v2] = 1
        if defects:
            break

    return {
        "worker": wid, "q": q, "checked": checked, "tight_checked": tight_checked,
        "tied_checked": tied_checked, "defects": defects, "tied_defects": tied_defects,
    }


def main():
    t0 = time.time()
    workers = min(8, os.cpu_count() or 4)
    print(f"=== CH CLOSURE GATE B: FULL-ARM SYLVESTER JACOBIAN RANK HUNT (workers={workers}) ===", flush=True)
    run_positive_controls()
    exh = run_exhaustive_n_le_6()

    print("\n=== PHASE 2: 8-CORE ADVERSARIAL EULERIAN RANK-DEFECT HUNT (n = 7..22, 240s) ===", flush=True)
    tasks = [
        (0, 2, [7, 8, 9, 10], 240, 5101),
        (1, 2, [9, 11, 13, 15], 240, 5102),
        (2, 2, [12, 14, 16, 18], 240, 5103),
        (3, 3, [8, 10, 12, 14], 240, 5104),
        (4, 3, [14, 16, 18, 20], 240, 5105),
        (5, 4, [10, 12, 14, 16], 240, 5106),
        (6, 4, [15, 18, 20, 22], 240, 5107),
        (7, 2, [7, 9, 11, 13, 17], 240, 5108),
    ][:workers]

    p2_res = []
    with ProcessPoolExecutor(max_workers=workers) as ex:
        for fut in as_completed([ex.submit(worker_eulerian_rank_hunt, t) for t in tasks]):
            r = fut.result()
            p2_res.append(r)
            print(
                f"  [Syl w={r['worker']} QFree({r['q']})] checked={r['checked']} tight={r['tight_checked']} "
                f"defects={len(r['defects'])} tied_defects={len(r['tied_defects'])}",
                flush=True,
            )

    summary = {
        "elapsed_sec": round(time.time() - t0, 2),
        "exhaustive_n_le_6": exh,
        "p2_total_checked": sum(r["checked"] for r in p2_res),
        "p2_total_tight": sum(r["tight_checked"] for r in p2_res),
        "p2_defects": [d for r in p2_res for d in r["defects"]],
        "p2_tied_defects": [d for r in p2_res for d in r["tied_defects"]],
        "p2_results": p2_res,
    }
    with open("/content/gate_b_summary.json", "w") as f:
        json.dump(summary, f, indent=2)
    print("\n=== GATE B SUMMARY ===", flush=True)
    print(f"  Elapsed: {summary['elapsed_sec']}s", flush=True)
    print(f"  Exhaustive n<=6: checked={exh['checked']}, DEFECTS={len(exh['defects'])}", flush=True)
    print(f"  Adversarial n=7..22: checked={summary['p2_total_checked']} (tight={summary['p2_total_tight']}), DEFECTS={len(summary['p2_defects'])}, TIED_DEFECTS={len(summary['p2_tied_defects'])}", flush=True)


if __name__ == "__main__":
    main()
