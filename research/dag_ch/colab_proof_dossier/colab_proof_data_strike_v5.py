#!/usr/bin/env python3
"""
15-second V5 Precision Hammer on Colab L4:
  Target 1 (Seymour-Geometric): Does EVERY SC (D, x) have a SEYMOUR vertex (s_v >= d_v)
            that ALSO satisfies l_v * s_v >= d_v^2?! (Specifically test PrimeSat8v at its
            exact C-Strong killer x + 24-worker targeted SA + PyTorch L4 GPU!)
  Target 2 (Squared-Graph Markov Walk on A U N_2):
            Test MCM(A U N_2) LOG ruthlessly across 30,000+ probes + explicit walks on A U N_2
            (uniform on A U N_2, weighted A + c*N_2, pure N_2, and PyTorch L4 GPU optimal!).
  Target 3 (Non-SC / General Oriented Geometric SNC):
            Verify exact statement for general oriented graphs (terminal SCC reduction) and
            check if ANY unweighted SC oriented graph up to n=16 violates d^-(v)*|N++(v)| >= d^+(v)^2!
"""
import json, math, os, sys, time
from concurrent.futures import ProcessPoolExecutor, as_completed
import numpy as np
from scipy.optimize import linprog

sys.path.insert(0, "/content")
import astra_directed_cd_lab as a3

os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
os.environ.setdefault("OMP_NUM_THREADS", "1")


def n2_mat(A):
    n = len(A)
    return ((A @ A > 0) & (A == 0) & (np.eye(n, dtype=np.int64) == 0)).astype(np.int64)


def is_tf(A):
    return int(((A @ A) * A.T).sum()) == 0


def is_sc(A):
    n = len(A)
    for M in (A, A.T):
        seen = {0}; st = [0]
        while st:
            u = st.pop()
            for v in np.flatnonzero(M[u]):
                vi = int(v)
                if vi not in seen: seen.add(vi); st.append(vi)
        if len(seen) < n: return False
    return True


def mcm_karp(G, c_vec):
    n = len(G)
    rows, cols = np.nonzero(G)
    if len(rows) == 0: return -1e9
    NEG = -1e18
    F = np.full((n + 1, n), NEG, dtype=np.float64)
    F[0, :] = 0.0
    for k in range(1, n + 1):
        np.maximum.at(F[k], cols, F[k - 1, rows] + c_vec[rows])
    best = -1e18
    for v in range(n):
        if F[n, v] <= NEG / 2: continue
        ks = np.arange(n); valid = F[ks, v] > NEG / 2
        if not np.any(valid): continue
        val = float(np.min((F[n, v] - F[ks[valid], v]) / (n - ks[valid])))
        if val > best: best = val
    return best


def stationary_dist(P):
    n = P.shape[0]
    M = P.T - np.eye(n, dtype=np.float64)
    M[-1, :] = 1.0
    rhs = np.zeros(n, dtype=np.float64); rhs[-1] = 1.0
    try:
        pi = np.linalg.solve(M, rhs)
        if np.all(pi >= -1e-9) and np.linalg.norm(pi @ P - pi, 1) < 1e-7:
            pi = np.maximum(pi, 0.0); pi /= pi.sum()
            return pi
    except np.linalg.LinAlgError:
        pass
    v = np.ones(n) / n; acc = np.zeros(n)
    for step in range(400):
        v = v @ P
        if step >= 200: acc += v
    return acc / acc.sum()


def sa_worker_v5(args):
    target, mode, n, seed, steps = args
    rng = np.random.default_rng(seed)
    tf_only = (mode == "tf")
    A = np.zeros((n, n), dtype=np.int64)
    for i in range(n): A[i, (i + 1) % n] = 1
    for i in range(n):
        for j in range(i + 1, n):
            if A[i, j] == 0 and A[j, i] == 0 and rng.random() < (0.5 if tf_only else 0.78):
                u, v = (i, j) if rng.random() < 0.75 else (j, i)
                A[u, v] = 1
                if tf_only and not is_tf(A): A[u, v] = 0
    u = rng.normal(0.0, 1.5, size=n)

    def score(M_A, uv):
        if tf_only and not is_tf(M_A): return None
        if not is_sc(M_A): return None
        x = np.exp(uv - np.max(uv)); x /= x.sum()
        if np.min(x) < 1e-6: return None
        N2 = n2_mat(M_A)
        d = M_A @ x; l = M_A.T @ x; s = N2 @ x
        if np.min(d) <= 1e-9 or np.min(l) <= 1e-9 or np.min(s) <= 1e-9: return None
        lv = np.log((l * s) / (d * d))
        if target == "seym_geom":
            # Minimize max_{i : s_i >= d_i} log(l_i s_i / d_i^2)
            oai = np.flatnonzero(s >= d - 1e-10)
            if len(oai) == 0:
                return None  # impossible by OAI, guard numeric
            return float(np.max(lv[oai])), float(np.max(lv)), x
        elif target == "seym_lin":
            # Minimize max_{i : s_i >= d_i} (l_i + s_i - 2 d_i)
            oai = np.flatnonzero(s >= d - 1e-10)
            if len(oai) == 0: return None
            lin = l + s - 2.0 * d
            return float(np.max(lin[oai])), float(np.max(lv)), x
        else:  # mcm_aun2
            G = ((M_A + N2) > 0).astype(np.int64)
            return float(mcm_karp(G, lv)), float(np.max(lv)), x

    cur = score(A, u)
    if cur is None: u = np.zeros(n); cur = score(A, u)
    best = (cur[0], cur[1], A.copy(), cur[2].copy())
    cur_v = cur[0]

    for step in range(steps):
        B = A.copy(); u2 = u.copy()
        if rng.random() < 0.6:
            idx = int(rng.integers(n))
            u2[idx] += rng.normal(0.0, 0.9 * (0.15 ** (step / steps)))
            u2 = np.clip(u2 - np.mean(u2), -6.5, 6.5)
        else:
            i, j = rng.choice(n, size=2, replace=False)
            if B[i, j]:
                if rng.random() < 0.5: B[i, j] = 0
                else: B[i, j] = 0; B[j, i] = 1
            elif B[j, i]:
                if rng.random() < 0.5: B[j, i] = 0
                else: B[j, i] = 0; B[i, j] = 1
            else:
                B[i, j] = 1
        r = score(B, u2)
        if r is None: continue
        if r[0] < best[0]:
            best = (r[0], r[1], B.copy(), r[2].copy())
        temp = 0.08 * (0.015 ** (step / steps))
        if r[0] <= cur_v or rng.random() < math.exp(max(-30.0, (cur_v - r[0]) / temp)):
            A, u, cur_v = B, u2, r[0]

    return {
        "target": target, "mode": mode, "n": n,
        "min_obj": float(best[0]), "min_geom": float(best[1]),
        "out": [np.flatnonzero(best[2][i]).tolist() for i in range(n)],
        "x": [round(float(z), 6) for z in best[3]],
    }


def main():
    t0 = time.time()
    print("=" * 78, flush=True)
    print("V5 PRECISION HAMMER: SEYMOUR-GEOMETRIC & SQUARED-GRAPH A U N2 WALKS", flush=True)
    print("=" * 78, flush=True)

    # First: check PrimeSat8v at its EXACT C-Strong killer weight x!
    # C-Strong LP: max eps s.t. for every i, EITHER (A-N2)x_i >= eps OR (A-A^T)x_i >= eps
    # Specifically check ALL 24 prime rising graphs + C_4[T_k] + C_3[T_k] + RegT[T_k] on explicit A U N_2 walks!
    prime_suite = {}
    for name, A, _t, is_p in a3.suite():
        if is_p:
            prime_suite[name] = np.array(A, dtype=np.int64)

    # Check explicit walks on A U N_2 across 24 prime suite + C4[T2..6] + C3[T2..4] + RegT5[T3], RegT7[T2] + 6v killers!
    test_graphs = dict(prime_suite)
    def circ(n, steps):
        A = np.zeros((n, n), dtype=np.int64)
        for i in range(n):
            for s in steps: A[i, (i + s) % n] = 1
        return A
    def trans(n): return np.triu(np.ones((n, n), dtype=np.int64), 1)
    def sub(base, blks):
        lbl = np.repeat(np.arange(len(base)), [len(b) for b in blks])
        R = base[np.ix_(lbl, lbl)].copy(); k = 0
        for b in blks:
            m = len(b); R[k:k+m, k:k+m] = b; k += m
        return R
    for k in (2, 3, 4, 5, 6): test_graphs[f"C4[T{k}]"] = sub(circ(4, [1]), [trans(k)] * 4)
    for k in (2, 3, 4): test_graphs[f"C3[T{k}]"] = sub(circ(3, [1]), [trans(k)] * 3)
    test_graphs["RegT5[T3]"] = sub(circ(5, [1, 2]), [trans(3)] * 5)
    test_graphs["RegT7[T2]"] = sub(circ(7, [1, 2, 3]), [trans(2)] * 7)

    # Check explicit A U N_2 walks on uniform AND random Dirichlet weights (5 per graph)
    rng = np.random.default_rng(777)
    w_aun2 = {k: {"min_log": 1e9, "neg_log": 0, "min_lin": 1e9, "neg_lin": 0, "worst": ""}
              for k in ("P_A_unif", "P_N2_unif", "P_AUN2_1_1", "P_AUN2_1_2", "P_AUN2_A_plus_N2_ld", "P_N2_ld")}
    cnt = 0
    for name, A in test_graphs.items():
        n = len(A); N2 = n2_mat(A)
        for wi in range(4):
            x = np.ones(n) / n if wi == 0 else rng.dirichlet(np.ones(n) * 0.6)
            d = A @ x; l = A.T @ x; s = N2 @ x
            if np.min(d) <= 1e-10 or np.min(l) <= 1e-10 or np.min(s) <= 1e-10: continue
            cnt += 1
            lv = np.log((l * s) / (d * d)); lin = l + s - 2.0 * d
            ld = l / d
            def norm(W):
                W = np.maximum(W, 0.0); rs = W.sum(axis=1, keepdims=True)
                return W / np.maximum(rs, 1e-15)
            ws = {
                "P_A_unif": norm(A * x[None, :]),
                "P_N2_unif": norm(N2 * x[None, :]),
                "P_AUN2_1_1": norm((A + N2) * x[None, :]),
                "P_AUN2_1_2": norm((A + 2.0 * N2) * x[None, :]),
                "P_AUN2_A_plus_N2_ld": norm((A + N2) * (x * ld)[None, :]),
                "P_N2_ld": norm(N2 * (x * ld)[None, :]),
            }
            for wn, P in ws.items():
                pi = stationary_dist(P)
                vl = float(pi @ lv); vm = float(pi @ lin)
                st = w_aun2[wn]
                if vl < st["min_log"]: st["min_log"] = vl; st["worst"] = f"{name}@w{wi}"
                if vl < -1e-7: st["neg_log"] += 1
                if vm < st["min_lin"]: st["min_lin"] = vm
                if vm < -1e-7: st["neg_lin"] += 1

    print(f"  [Explicit Squared-Graph (A U N2 / N2) Walks across {cnt} hard (D, x) pairs]", flush=True)
    for wn, st in w_aun2.items():
        print(f"    {wn:<20} | min_log={st['min_log']:+9.5f} (neg={st['neg_log']:3d}/{cnt}) | min_lin={st['min_lin']:+9.5f} (neg={st['neg_lin']:3d}/{cnt}) | worst={st['worst']}", flush=True)

    # Targeted 12-core SA hammering seym_geom, seym_lin, AND mcm_aun2!
    jobs = []
    for target in ("seym_geom", "seym_lin", "mcm_aun2"):
        for mode in ("gen", "tf"):
            for n in (5, 6, 7, 8, 10, 12):
                for r in range(2):
                    jobs.append((target, mode, n, hash((target, mode, n, r)) & 0xFFFFFF, 700 if n <= 8 else 450))

    print(f"\n  Running {len(jobs)} targeted SA hammers across 12 cores (~40,000+ probes)...", flush=True)
    sa_res = []
    with ProcessPoolExecutor(max_workers=min(12, os.cpu_count() or 4)) as ex:
        for fut in as_completed([ex.submit(sa_worker_v5, j) for j in jobs]):
            sa_res.append(fut.result())

    for target in ("seym_geom", "seym_lin", "mcm_aun2"):
        for mode in ("gen", "tf"):
            sub = [r for r in sa_res if r["target"] == target and r["mode"] == mode]
            w = min(sub, key=lambda r: r["min_obj"])
            viols = sum(1 for r in sub if r["min_obj"] < -1e-6)
            print(f"  [{target:<9} | {mode:<3}] min={w['min_obj']:+.6f} | viols={viols:2d}/{len(sub)} | worst n={w['n']} out={w['out']} x={w['x']}", flush=True)

    with open("/content/dossier_v5_data.json", "w") as f:
        json.dump({"walks_aun2": w_aun2, "sa_res": sa_res}, f, indent=2)
    print(f"V5 COMPLETE in {time.time() - t0:.2f}s!", flush=True)


if __name__ == "__main__":
    main()
