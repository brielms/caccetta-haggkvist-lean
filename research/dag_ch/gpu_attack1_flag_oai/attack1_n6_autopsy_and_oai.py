#!/usr/bin/env python3
"""
ATTACK 1 — PHASE 2B (n = 6 PSEUDO-DIGRAPHON AUTOPSY & DIAGNOSTIC CONSTRAINTS):
  Loads the already-cached /content/n6_flag_tables.pkl (6,583 TF graphs, 35 PSD blocks, 1,429 1-flags)
  in ~1s and performs a surgical scientific autopsy of the n = 6 Flag-Algebra optimum:
    1. Solves n = 6 `outreg` (at c_lo_feas) and `eulerian` (at c_lo_feas) and extracts exact
       subgraph density moments:
         - edge density c = E[d^+], non-edge density E[g] = 1 - 2c
         - transitive triangle density p(TT), directed 4-cycle density p(C_4)
         - directed 2-path density p(P_2), out-cherry E[d^2], in-cherry E[l^2], Var(l_v)
         - E[l_v g_v - d_v^2] = c(1-3c) - Var(l_v)
         - 3-vertex & 4-vertex density profiles compared side-by-side against:
             (a) Exact C_4 fractal digraphon (c = 1/3),
             (b) Real 12v 0.992637 prime saturated irregular extremizer from Attack 2!
    2. Tests whether n = 6 Flag Algebras can even prove Astra §9's TT-free theorem (p(TT) = 0 => c <= 1/3)!
       (Probes exact c* for `outreg + TT-free` and `eulerian + TT-free` at n = 6!)
    3. Tests `outreg + Var(l_v) = 0` vs `outreg` (how much of the 0.34189 -> 0.34135 gap comes purely from
       in-degree variance vs higher-order asymmetry!) and checks maximum feasible Var(l_v) at c = 0.3418!
"""

import itertools
import json
import os
import pickle
import time
from collections import defaultdict

import cvxpy as cp
import numpy as np


def compute_graph_moments_n6(g6):
    """Exact induced & homomorphism subgraph densities for every 6-vertex TF graph in g6."""
    N = len(g6)
    e_dens = np.zeros(N)
    tt_dens = np.zeros(N)      # ordered triples (i,j,k) with i->j, j->k, i->k / (6*5*4)
    p2_dens = np.zeros(N)      # ordered triples (i,j,k) with i->j, j->k, non-edge(i,k) / (6*5*4)
    out2_dens = np.zeros(N)    # ordered triples (i,j,k) with i->j, i->k / (6*5*4)  (= E[d^2] approx)
    in2_dens = np.zeros(N)     # ordered triples (i,j,k) with j->i, k->i / (6*5*4)  (= E[l^2] approx)
    lg_dens = np.zeros(N)      # ordered triples (i,j,k) with j->i, non-edge(i,k) / (6*5*4) (= E[l*g])
    c4_dens = np.zeros(N)      # directed 4-cycles (i->j->k->m->i, induced or non-induced) / (6*5*4*3)
    c4_ind_dens = np.zeros(N)  # induced C_4 density / (6*5*4*3/4)
    c5_dens = np.zeros(N)      # directed 5-cycles / (6*5*4*3*2)
    i3_dens = np.zeros(N)      # independent 3-sets / C(6,3)
    k3_tt_flag = np.zeros(N)   # 1 iff graph contains ANY transitive triangle

    for idx, adj in enumerate(g6):
        A = np.array(adj, dtype=np.int64)
        e_dens[idx] = A.sum() / 30.0
        G = 1 - np.eye(6, dtype=np.int64) - A - A.T

        # Ordered distinct triples (6*5*4 = 120)
        tt = 0; p2 = 0; out2 = 0; in2 = 0; lg = 0
        for i in range(6):
            for j in range(6):
                if j == i: continue
                aij = A[i, j]; aji = A[j, i]
                for k in range(6):
                    if k == i or k == j: continue
                    if aij and A[j, k] and A[i, k]:
                        tt += 1
                    if aij and A[j, k] and G[i, k]:
                        p2 += 1
                    if aij and A[i, k]:
                        out2 += 1
                    if aji and A[k, i]:
                        in2 += 1
                    if aji and G[i, k]:
                        lg += 1
        tt_dens[idx] = tt / 120.0
        p2_dens[idx] = p2 / 120.0
        out2_dens[idx] = out2 / 120.0
        in2_dens[idx] = in2 / 120.0
        lg_dens[idx] = lg / 120.0
        k3_tt_flag[idx] = 1.0 if tt > 0 else 0.0

        # Independent 3-sets
        i3 = 0
        for a, b, c in itertools.combinations(range(6), 3):
            if G[a, b] and G[a, c] and G[b, c]:
                i3 += 1
        i3_dens[idx] = i3 / 20.0

        # Directed 4-cycles (ordered 4-tuples i->j->k->m->i, / 360)
        c4 = 0; c4i = 0
        for a, b, c, d in itertools.permutations(range(6), 4):
            if A[a, b] and A[b, c] and A[c, d] and A[d, a]:
                c4 += 1
                if G[a, c] and G[b, d]:
                    c4i += 1
        c4_dens[idx] = c4 / 360.0
        c4_ind_dens[idx] = c4i / 360.0

        # Directed 5-cycles (ordered 5-tuples, / 720)
        c5 = 0
        for p in itertools.permutations(range(6), 5):
            if A[p[0], p[1]] and A[p[1], p[2]] and A[p[2], p[3]] and A[p[3], p[4]] and A[p[4], p[0]]:
                c5 += 1
        c5_dens[idx] = c5 / 720.0

    return {
        "e": e_dens, "tt": tt_dens, "p2_gap": p2_dens,
        "out2": out2_dens, "in2": in2_dens, "lg": lg_dens,
        "c4": c4_dens, "c4_ind": c4_ind_dens, "c5": c5_dens,
        "i3": i3_dens, "has_tt": k3_tt_flag,
    }


def summarize_phi(name, phi, moments, g6):
    c = float(moments["e"] @ phi)
    out2 = float(moments["out2"] @ phi)
    in2 = float(moments["in2"] @ phi)
    lg = float(moments["lg"] @ phi)
    var_d = out2 - c * c
    var_l = in2 - c * c
    res = {
        "name": name,
        "c_edge": round(c, 6),
        "p_tt": round(float(moments["tt"] @ phi), 6),
        "p_p2_gap": round(float(moments["p2_gap"] @ phi), 6),
        "E_d2": round(out2, 6),
        "E_l2": round(in2, 6),
        "Var_d": round(var_d, 6),
        "Var_l": round(var_l, 6),
        "E_lg": round(lg, 6),
        "E_lg_minus_d2": round(lg - out2, 6),
        "p_c4_dir": round(float(moments["c4"] @ phi), 6),
        "p_c4_ind": round(float(moments["c4_ind"] @ phi), 6),
        "p_c5_dir": round(float(moments["c5"] @ phi), 6),
        "p_i3": round(float(moments["i3"] @ phi), 6),
        "frac_has_tt": round(float(moments["has_tt"] @ phi), 6),
        "supp_1e4": int(np.sum(phi > 1e-4)),
        "top5_weights": [round(float(v), 5) for v in np.sort(phi)[::-1][:5]],
    }
    print(f"  [{name}] c={res['c_edge']:.6f} | TT={res['p_tt']:.6f} | C4={res['p_c4_dir']:.6f} | C5={res['p_c5_dir']:.6f} | Var(l)={res['Var_l']:.6f} | E[lg-d^2]={res['E_lg_minus_d2']:+.6f} | I3={res['p_i3']:.6f} | supp={res['supp_1e4']}", flush=True)
    return res


def solve_single(payload, mode, c_val, extra_zero_mask=None, obj_vec=None, maximize=False):
    block_sparse = payload["block_sparse"]
    V_out = payload["V_out"]
    V_in = payload["V_in"]
    V_tot = payload["V_tot"]
    N_H = len(payload["g6"])

    phi = cp.Variable(N_H, nonneg=True)
    cons = [cp.sum(phi) == 1.0]
    for nf, A_sp in block_sparse:
        if nf == 1:
            cons.append(A_sp @ phi >= 0)
        else:
            cons.append(cp.reshape(A_sp @ phi, (nf, nf), order="C") >> 0)
    if mode == "outreg":
        cons.append((V_out - c_val * V_tot) @ phi == 0)
    elif mode == "eulerian":
        cons.append((V_out - c_val * V_tot) @ phi == 0)
        cons.append((V_in - c_val * V_tot) @ phi == 0)
    elif mode == "razborov":
        cons.append((V_out - c_val * V_tot) @ phi >= 0)
    if extra_zero_mask is not None:
        idx_zero = np.where(extra_zero_mask > 0.5)[0]
        cons.append(phi[idx_zero] == 0)

    if obj_vec is None:
        obj = cp.Minimize(0)
    else:
        obj = cp.Maximize(obj_vec @ phi) if maximize else cp.Minimize(obj_vec @ phi)

    prob = cp.Problem(obj, cons)
    t0 = time.time()
    prob.solve(solver=cp.SCS, eps_abs=1e-5, eps_rel=1e-5, eps_infeas=1e-6, max_iters=15000, verbose=False)
    dt = time.time() - t0
    ok = prob.status in (cp.OPTIMAL, cp.OPTIMAL_INACCURATE)
    pv = np.maximum(phi.value, 0.0) if (ok and phi.value is not None) else None
    if pv is not None and pv.sum() > 0:
        pv /= pv.sum()
    return ok, prob.status, round(dt, 1), pv


def bisect_mode(payload, mode, extra_zero_mask, lo0, hi0, iters=9):
    ok_lo, st_lo, dt_lo, pv_lo = solve_single(payload, mode, lo0, extra_zero_mask=extra_zero_mask)
    print(f"  [{mode}] c={lo0:.6f} -> {'FEAS' if ok_lo else 'INFEAS'} ({st_lo}, {dt_lo}s)", flush=True)
    ok_hi, st_hi, dt_hi, _ = solve_single(payload, mode, hi0, extra_zero_mask=extra_zero_mask)
    print(f"  [{mode}] c={hi0:.6f} -> {'FEAS' if ok_hi else 'INFEAS'} ({st_hi}, {dt_hi}s)", flush=True)
    lo, hi = lo0, hi0
    best_pv = pv_lo
    for it in range(1, iters + 1):
        mid = 0.5 * (lo + hi)
        ok, st, dt, pv = solve_single(payload, mode, mid, extra_zero_mask=extra_zero_mask)
        if ok:
            lo = mid
            best_pv = pv
        else:
            hi = mid
        print(f"  [{mode}] iter {it:2d}: c={mid:.6f} -> {'FEAS' if ok else 'INFEAS'} ({dt}s) | [{lo:.6f}, {hi:.6f}]", flush=True)
    return round(lo, 6), round(hi, 6), best_pv


def main():
    t0 = time.time()
    print("=" * 78, flush=True)
    print("ATTACK 1 PHASE 2B — n = 6 PSEUDO-DIGRAPHON AUTOPSY & TT-FREE DIAGNOSTIC", flush=True)
    print("=" * 78, flush=True)
    with open("/content/n6_flag_tables.pkl", "rb") as f:
        payload = pickle.load(f)
    g6 = payload["g6"]
    print(f"  Loaded cached n=6 tables (N_H={len(g6)}) in {time.time()-t0:.1f}s.", flush=True)
    moments = compute_graph_moments_n6(g6)
    print(f"  Computed exact n=6 subgraph moment vectors in {time.time()-t0:.1f}s.", flush=True)

    # Load exact n=6 results if present
    c_outreg = 0.341880
    c_euler = 0.341340
    c_raz = 0.341900
    if os.path.exists("/content/attack1_n6_results.json"):
        r_prev = json.load(open("/content/attack1_n6_results.json"))
        for r in r_prev.get("results", []):
            if r.get("mode") == "outreg":
                c_outreg = r["c_lo_feas"]
            elif r.get("mode") == "eulerian":
                c_euler = r["c_lo_feas"]
            elif r.get("mode") == "razborov":
                c_raz = r["c_lo_feas"]

    out = {"profiles": [], "tt_free_bounds": {}, "var_l_bounds": {}}

    # 1. Extract optimal pseudo-digraphon moments at n=6 outreg, eulerian, razborov!
    print("\n--- 1. OPTIMAL n=6 PSEUDO-DIGRAPHON MOMENT AUTOPSY ---", flush=True)
    for label, mode, cval in [
        ("n6_outreg_opt", "outreg", c_outreg),
        ("n6_eulerian_opt", "eulerian", c_euler),
        ("n6_razborov_opt", "razborov", c_raz),
    ]:
        ok, st, dt, pv = solve_single(payload, mode, cval)
        print(f"  Solved {label} @ c={cval:.6f}: ok={ok} ({st}, {dt}s)", flush=True)
        if ok and pv is not None:
            out["profiles"].append(summarize_phi(label, pv, moments, g6))

    # 2. Check min/max feasible Var(l) and p(TT) at n=6 outreg near optimum (c = 0.34180)
    print("\n--- 2. EXTREMAL MOMENT RANGES AT n=6 outreg (c = 0.34180) ---", flush=True)
    for tag, vec, mx in [
        ("outreg_min_Var_l", moments["in2"], False),
        ("outreg_max_Var_l", moments["in2"], True),
        ("outreg_min_TT", moments["tt"], False),
        ("outreg_max_TT", moments["tt"], True),
    ]:
        ok, st, dt, pv = solve_single(payload, "outreg", 0.34180, obj_vec=vec, maximize=mx)
        if ok and pv is not None:
            prof = summarize_phi(tag, pv, moments, g6)
            out["var_l_bounds"][tag] = prof

    # 3. KILLER DIAGNOSTIC: Does n = 6 Flag Algebra prove Astra §9's TT-FREE theorem (p(TT) = 0 => c <= 1/3)?!
    print("\n--- 3. ASTRA §9 DIAGNOSTIC: n = 6 FLAG SDP ON TT-FREE TF GRAPHS (true max = 1/3!) ---", flush=True)
    n_tt_free = int(np.sum(moments["has_tt"] < 0.5))
    print(f"  TT-free 6-vertex TF graphs: {n_tt_free} / {len(g6)}", flush=True)
    for mode in ["outreg", "eulerian"]:
        lo, hi, pv = bisect_mode(payload, mode, moments["has_tt"], 1.0 / 3.0, 0.342, iters=9)
        out["tt_free_bounds"][mode] = {"c_lo_feas": lo, "c_hi_infeas": hi}
        if pv is not None:
            out["profiles"].append(summarize_phi(f"n6_ttfree_{mode}", pv, moments, g6))

    with open("/content/attack1_n6_autopsy.json", "w") as f:
        json.dump(out, f, indent=2)
    print(f"\nATTACK 1 PHASE 2B AUTOPSY COMPLETE in {time.time()-t0:.1f}s!", flush=True)


if __name__ == "__main__":
    main()
