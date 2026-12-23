#!/usr/bin/env python3
"""
Fast 15-second sliced n = 6 TT-free Flag-Algebra SDP diagnostic on /content/n6_flag_tables.pkl:
Tests whether n = 6 local Flag Algebras can prove Astra §9's TT-free theorem (p(TT)=0 => c <= 1/3)
by slicing columns directly to the TT-free 6-vertex TF graphs!
"""
import json
import pickle
import time
import cvxpy as cp
import numpy as np

t0 = time.time()
with open("/content/n6_flag_tables.pkl", "rb") as f:
    payload = pickle.load(f)
g6 = payload["g6"]

# Identify strictly TT-free 6-vertex TF graphs
keep = []
e_dens = []
c4_dens = []
c5_dens = []
in2_dens = []
for idx, adj in enumerate(g6):
    A = np.array(adj, dtype=np.int64)
    if int(((A @ A) * A).sum()) == 0:
        keep.append(idx)
        e_dens.append(A.sum() / 30.0)
        # in-cherry & C4/C5
        in2 = 0
        for i in range(6):
            d_in = int(A[:, i].sum())
            in2 += d_in * (d_in - 1)
        in2_dens.append(in2 / 120.0)
        c4 = int(np.trace(A @ A @ A @ A))
        c4_dens.append(c4 / 360.0)
        c5 = int(np.trace(A @ A @ A @ A @ A))
        c5_dens.append(c5 / 720.0)

keep = np.array(keep, dtype=np.int64)
N_sub = len(keep)
print(f"TT-free 6-vertex TF graphs: {N_sub} / {len(g6)}", flush=True)

# Slice sparse matrices to keep columns (and drop all-zero rows of V_tot / empty blocks!)
blocks_sub = []
for nf, A_sp in payload["block_sparse"]:
    A_s = A_sp[:, keep].tocsc()
    if A_s.nnz > 0:
        # Also restrict to active basis flags (non-zero diagonal indices)
        diag_idx = np.arange(nf) * (nf + 1)
        diag_nnz = np.asarray(np.abs(A_s[diag_idx, :]).sum(axis=1)).ravel() > 1e-12
        act = np.where(diag_nnz)[0]
        if len(act) == 0:
            continue
        sub_nf = len(act)
        row_sel = (act[:, None] * nf + act[None, :]).ravel()
        blocks_sub.append((sub_nf, A_s[row_sel, :].tocsc()))

V_tot = payload["V_tot"][:, keep].tocsc()
V_out = payload["V_out"][:, keep].tocsc()
V_in = payload["V_in"][:, keep].tocsc()
row_keep = np.asarray(np.abs(V_tot).sum(axis=1)).ravel() > 1e-12
V_tot = V_tot[row_keep, :].tocsc()
V_out = V_out[row_keep, :].tocsc()
V_in = V_in[row_keep, :].tocsc()
print(f"Sliced n=6 TT-free SDP: N_sub={N_sub}, blocks={len(blocks_sub)} (max nf={max(nf for nf,_ in blocks_sub)}), 1-flags={V_tot.shape[0]} in {time.time()-t0:.2f}s", flush=True)


def check_c(mode, c_val):
    phi = cp.Variable(N_sub, nonneg=True)
    cons = [cp.sum(phi) == 1.0]
    for nf, A_s in blocks_sub:
        if nf == 1:
            cons.append(A_s @ phi >= 0)
        else:
            cons.append(cp.reshape(A_s @ phi, (nf, nf), order="C") >> 0)
    if mode == "outreg":
        cons.append((V_out - c_val * V_tot) @ phi == 0)
    elif mode == "eulerian":
        cons.append((V_out - c_val * V_tot) @ phi == 0)
        cons.append((V_in - c_val * V_tot) @ phi == 0)
    elif mode == "razborov":
        cons.append((V_out - c_val * V_tot) @ phi >= 0)
    prob = cp.Problem(cp.Minimize(0), cons)
    try:
        prob.solve(solver=cp.CLARABEL, tol_gap_abs=1e-7, tol_gap_rel=1e-7, tol_feas=1e-7, max_iter=300)
        slv = "CLARABEL"
    except BaseException as e:
        if isinstance(e, (KeyboardInterrupt, SystemExit)):
            raise
        prob.solve(solver=cp.SCS, eps_abs=1e-6, eps_rel=1e-6, max_iters=15000)
        slv = "SCS"
    ok = prob.status in (cp.OPTIMAL, cp.OPTIMAL_INACCURATE)
    pv = np.maximum(phi.value, 0.0) if (ok and phi.value is not None) else None
    if pv is not None and pv.sum() > 0:
        pv /= pv.sum()
    return ok, prob.status, slv, pv


e_dens = np.array(e_dens); c4_dens = np.array(c4_dens); c5_dens = np.array(c5_dens); in2_dens = np.array(in2_dens)
results = {}
for mode in ["eulerian", "outreg", "razborov"]:
    ts = time.time()
    lo, hi = 1.0 / 3.0, 0.342
    ok3, st3, slv3, pv3 = check_c(mode, lo)
    okh, sth, slvh, _ = check_c(mode, hi)
    print(f"[{mode}] c=1/3->{ok3}({slv3}) c={hi}->{okh}({slvh})", flush=True)
    best_pv = pv3
    # Quick check at 1/3 + 1e-4 first!
    ok_eps, st_eps, slv_eps, pv_eps = check_c(mode, 1.0 / 3.0 + 1e-4)
    print(f"[{mode}] c=0.333433->{ok_eps}({slv_eps})", flush=True)
    if not ok_eps:
        hi = 1.0 / 3.0 + 1e-4
    else:
        lo = 1.0 / 3.0 + 1e-4
        best_pv = pv_eps
        for it in range(10):
            mid = 0.5 * (lo + hi)
            ok, st, slv, pv = check_c(mode, mid)
            if ok:
                lo = mid; best_pv = pv
            else:
                hi = mid
    c_e = float(e_dens @ best_pv) if best_pv is not None else None
    var_l = float(in2_dens @ best_pv - c_e ** 2) if best_pv is not None else None
    c4 = float(c4_dens @ best_pv) if best_pv is not None else None
    c5 = float(c5_dens @ best_pv) if best_pv is not None else None
    results[mode] = {
        "c_lo_feas": round(lo, 6), "c_hi_infeas": round(hi, 6),
        "c_edge": round(c_e, 6) if c_e is not None else None,
        "Var_l": round(var_l, 6) if var_l is not None else None,
        "C4": round(c4, 6) if c4 is not None else None,
        "C5": round(c5, 6) if c5 is not None else None,
        "sec": round(time.time() - ts, 1),
    }
    print(f">>> TT-FREE n=6 {mode}: c* in [{lo:.6f}, {hi:.6f}] (C4={c4:.5f}, C5={c5:.5f}, Var_l={var_l:.6f}, {time.time()-ts:.1f}s)", flush=True)

with open("/content/attack1_n6_ttfree_results.json", "w") as f:
    json.dump({"N_ttfree_n6": N_sub, "results": results}, f, indent=2)
print(f"DONE in {time.time()-t0:.1f}s!", flush=True)
