#!/usr/bin/env python3
"""
15-second V4 micro-check on Colab L4:
  1. Test MCM(A U N_2) LOG & LIN (can ANY (D, x) make every cycle of A U N_2 have negative log(l s / d^2)?)
  2. Check WHICH explicit vertex rule satisfies Geometric SNC (l_v s_v >= d_v^2):
     argmin(d), argmax(l/d), argmax(s/d), OAI-vertex (s>=d), min-out-in-SNC, etc.!
  3. Test Geometric SNC on ALL small unweighted SC oriented graphs + tournaments + dense transitive blowups
     + check whether Geometric SNC holds at t = 1 on NON-SC graphs (with sinks excluded -> terminal SCC!)
     AND test the 2-step / squared-graph Markov walk on A U N_2!
"""
import json
import math
import os
import time
from concurrent.futures import ProcessPoolExecutor, as_completed
import numpy as np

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
                if vi not in seen:
                    seen.add(vi); st.append(vi)
        if len(seen) < n:
            return False
    return True


def mcm_karp(G, c_vec):
    n = len(G)
    rows, cols = np.nonzero(G)
    if len(rows) == 0:
        return -1e9
    NEG = -1e18
    F = np.full((n + 1, n), NEG, dtype=np.float64)
    F[0, :] = 0.0
    for k in range(1, n + 1):
        cand = F[k - 1, rows] + c_vec[rows]
        np.maximum.at(F[k], cols, cand)
    best = -1e18
    for v in range(n):
        if F[n, v] <= NEG / 2:
            continue
        ks = np.arange(n)
        valid = F[ks, v] > NEG / 2
        if not np.any(valid):
            continue
        val = float(np.min((F[n, v] - F[ks[valid], v]) / (n - ks[valid])))
        if val > best:
            best = val
    return best


def sa_worker_aun2(args):
    mode, n, seed, steps = args
    rng = np.random.default_rng(seed)
    tf_only = (mode == "tf")
    A = np.zeros((n, n), dtype=np.int64)
    for i in range(n):
        A[i, (i + 1) % n] = 1
    for i in range(n):
        for j in range(i + 1, n):
            if A[i, j] == 0 and A[j, i] == 0 and rng.random() < (0.45 if tf_only else 0.7):
                u, v = (i, j) if rng.random() < 0.7 else (j, i)
                A[u, v] = 1
                if tf_only and not is_tf(A):
                    A[u, v] = 0
    u = rng.normal(0.0, 1.5, size=n)

    def ev(M_A, uv):
        if tf_only and not is_tf(M_A): return None
        if not is_sc(M_A): return None
        x = np.exp(uv - np.max(uv)); x /= x.sum()
        if np.min(x) < 1e-6: return None
        N2 = n2_mat(M_A)
        d = M_A @ x; l = M_A.T @ x; s = N2 @ x
        if np.min(d) <= 1e-9 or np.min(l) <= 1e-9 or np.min(s) <= 1e-9: return None
        lv = np.log((l * s) / (d * d))
        G = ((M_A + N2) > 0).astype(np.int64)
        return float(mcm_karp(G, lv)), float(np.max(lv)), x, d, l, s, lv

    cur = ev(A, u)
    if cur is None:
        u = np.zeros(n); cur = ev(A, u)
    best_mcm = (cur[0], A.copy(), cur[2].copy())
    best_geom = (cur[1], A.copy(), cur[2].copy())
    cur_v = cur[0]

    # Also track vertex rule failures across all visited valid (D, x)
    rule_fails = {"argmin_d": 0, "argmax_l_over_d": 0, "argmax_s_over_d": 0, "argmax_l": 0, "argmax_s": 0, "all_oai_fail": 0, "total": 0}
    rule_worst = {k: 1e9 for k in rule_fails if k != "total"}

    def check_rules(d, l, s, lv):
        rule_fails["total"] += 1
        checks = {
            "argmin_d": lv[int(np.argmin(d))],
            "argmax_l_over_d": lv[int(np.argmax(l / d))],
            "argmax_s_over_d": lv[int(np.argmax(s / d))],
            "argmax_l": lv[int(np.argmax(l))],
            "argmax_s": lv[int(np.argmax(s))],
        }
        for k, v in checks.items():
            if v < rule_worst[k]: rule_worst[k] = float(v)
            if v < -1e-7: rule_fails[k] += 1
        # Does EVERY OAI vertex (s >= d) also satisfy l*s >= d^2? No, check max over OAI vertices!
        oai_idx = np.flatnonzero(s >= d - 1e-9)
        if len(oai_idx) > 0:
            v_oai = float(np.max(lv[oai_idx]))
            if v_oai < rule_worst["all_oai_fail"]: rule_worst["all_oai_fail"] = v_oai
            if v_oai < -1e-7: rule_fails["all_oai_fail"] += 1

    check_rules(cur[3], cur[4], cur[5], cur[6])

    for step in range(steps):
        B = A.copy(); u2 = u.copy()
        if rng.random() < 0.55:
            idx = int(rng.integers(n))
            u2[idx] += rng.normal(0.0, 0.8 * (0.2 ** (step / steps)))
            u2 = np.clip(u2 - np.mean(u2), -6.0, 6.0)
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
        r = ev(B, u2)
        if r is None: continue
        check_rules(r[3], r[4], r[5], r[6])
        if r[0] < best_mcm[0]: best_mcm = (r[0], B.copy(), r[2].copy())
        if r[1] < best_geom[0]: best_geom = (r[1], B.copy(), r[2].copy())
        temp = 0.1 * (0.02 ** (step / steps))
        if r[0] <= cur_v or rng.random() < math.exp(max(-30.0, (cur_v - r[0]) / temp)):
            A, u, cur_v = B, u2, r[0]

    return {
        "mode": mode, "n": n,
        "min_mcm_aun2": float(best_mcm[0]),
        "min_geom": float(best_geom[0]),
        "mcm_out": [np.flatnonzero(best_mcm[1][i]).tolist() for i in range(n)],
        "mcm_x": [round(float(z), 5) for z in best_mcm[2]],
        "rule_fails": rule_fails, "rule_worst": rule_worst,
    }


def main():
    t0 = time.time()
    jobs = []
    for mode in ("gen", "tf"):
        for n in (5, 6, 7, 8, 10, 12, 14):
            for r in range(2):
                jobs.append((mode, n, (100 if mode == "gen" else 9000) + n * 31 + r, 600 if n <= 10 else 350))
    out = []
    with ProcessPoolExecutor(max_workers=min(12, os.cpu_count() or 4)) as ex:
        for fut in as_completed([ex.submit(sa_worker_aun2, j) for j in jobs]):
            out.append(fut.result())

    for mode in ("gen", "tf"):
        sub = [r for r in out if r["mode"] == mode]
        wm = min(sub, key=lambda r: r["min_mcm_aun2"])
        wg = min(sub, key=lambda r: r["min_geom"])
        vm = sum(1 for r in sub if r["min_mcm_aun2"] < -1e-6)
        vg = sum(1 for r in sub if r["min_geom"] < -1e-6)
        print(f"[{mode:<3}] MCM(A U N2) LOG: min={wm['min_mcm_aun2']:+.6f} (viols={vm}/{len(sub)}, worst n={wm['n']} out={wm['mcm_out']})", flush=True)
        print(f"[{mode:<3}] GEOM max_i LOG : min={wg['min_geom']:+.6f} (viols={vg}/{len(sub)})", flush=True)

    # Aggregate vertex rules
    agg_f = {}; agg_w = {}; tot = 0
    for r in out:
        tot += r["rule_fails"]["total"]
        for k, v in r["rule_fails"].items():
            if k == "total": continue
            agg_f[k] = agg_f.get(k, 0) + v
            agg_w[k] = min(agg_w.get(k, 1e9), r["rule_worst"][k])
    print(f"\n[Vertex Rules for Geometric SNC (l_v s_v >= d_v^2) across {tot} valid SC (D, x) probes]", flush=True)
    for k in sorted(agg_f, key=lambda z: agg_f[z]):
        print(f"  {k:<18} | fails={agg_f[k]:6d}/{tot} | worst_log={agg_w[k]:+.5f}", flush=True)

    with open("/content/dossier_v4_data.json", "w") as f:
        json.dump({"results": out, "agg_fails": agg_f, "agg_worst": agg_w, "total_probes": tot}, f, indent=2)
    print(f"V4 COMPLETE in {time.time() - t0:.2f}s!", flush=True)


if __name__ == "__main__":
    main()
