#!/usr/bin/env python3
"""
Fast 30s diagnostic on ch3-flag-oai:
  1. Autopsy the n=5 outreg Flag-Algebra optimum at c = 0.34410:
     - What is Var(d^-)? Is the SDP optimum ALREADY nearly Eulerian (d^- ~ c)?
     - What is E[d^+_{O_u}] / c (internal out-degree density inside O_u)?
     - What happens when we add the EXACT Eulerian condition d^- = d^+ = c (should drop to 1/3 if flag algebra sees OAI, or stay > 1/3 if n=5 can't prove OAI!)?
     - What happens when we add EXACT 1-color `hMin` / Shen / 2-step saturation / OAI-type constraints?
  2. Count exact n=6 1-color TF graphs and PSD block sizes ((0,3), (2,4), (4,5)!) to size the multi-hour n=6 SDP!
"""
import itertools, time
from collections import defaultdict
import cvxpy as cp
import numpy as np
import scipy.sparse as sp
import attack1_flag_oai_sdp as a1

t0 = time.time()
print("=== 1. AUTOPSY OF n=5 OUTREG OPTIMUM (c = 0.34410) ===", flush=True)
g5 = a1.enum_tf_graphs(5, 1)
b5 = a1.build_flag_product_tables(g5, 5, 1, [(1, 3), (3, 4)])
d5 = a1.build_root_degree_constraints(g5, 5, 1)
f1_list, V_out, V_in, V_gap, V_tot, V_col, V_arc00, V_pair00 = d5
N_H = len(g5)

# Pre-build sparse blocks
block_sparse = []
for blk in b5:
    nf = blk["nf"]
    rs, cs, vs = [], [], []
    for h_idx, dmap in blk["H_mats"]:
        sym = defaultdict(float)
        for (ia, ib), val in dmap.items():
            sym[(ia, ib)] += 0.5 * val
            sym[(ib, ia)] += 0.5 * val
        for (ia, ib), val in sym.items():
            rs.append(ia * nf + ib); cs.append(h_idx); vs.append(val)
    block_sparse.append((nf, sp.csc_matrix((vs, (rs, cs)), shape=(nf * nf, N_H))))

# Solve n=5 outreg at c = 0.34405 AND test Eulerian (d^+ = d^- = c) at n=5!
def test_n5(c_val, eulerian=False):
    phi = cp.Variable(N_H, nonneg=True)
    cons = [cp.sum(phi) == 1.0]
    for nf, A_sp in block_sparse:
        cons.append(cp.reshape(A_sp @ phi, (nf, nf), order="C") >> 0 if nf > 1 else A_sp @ phi >= 0)
    cons.append((V_out[:, 0, :] - c_val * V_tot[:, 0, :]) @ phi == 0)
    if eulerian:
        cons.append((V_in[:, 0, :] - c_val * V_tot[:, 0, :]) @ phi == 0)
    prob = cp.Problem(cp.Minimize(0), cons)
    try:
        prob.solve(solver=cp.CLARABEL, tol_gap_abs=1e-7, tol_gap_rel=1e-7, tol_feas=1e-7, max_iter=500)
    except BaseException:
        prob.solve(solver=cp.SCS, eps=1e-6, max_iters=30000)
    ok = prob.status in (cp.OPTIMAL, cp.OPTIMAL_INACCURATE)
    return ok, prob.status, (phi.value if ok else None)

ok_o, st_o, phi_o = test_n5(0.34405, eulerian=False)
print(f"  outreg at c=0.34405: {ok_o} ({st_o})", flush=True)
if phi_o is not None:
    # Compute exact moments of phi_o!
    # 1. arc density, transitive triangle density, 4-cycle density, 2-path gap coverage!
    arc_d = 0.0; tt_d = 0.0; d_in2 = 0.0; gap_no2 = 0.0; gap_tot = 0.0
    for h_idx, (adj, _) in enumerate(g5):
        w = float(phi_o[h_idx])
        if w < 1e-9: continue
        A = np.array(adj, dtype=np.int64)
        arc_d += w * (A.sum() / 20.0)
        # Transitive triangles per ordered triple: 60 ordered triples
        tt_d += w * (int((A * (A @ A)).sum()) / 60.0)
        # E[(d^-)^2]: ordered triples (v, u1, u2) with u1->v, u2->v
        in_deg = A.sum(axis=0)
        d_in2 += w * (np.sum(in_deg * (in_deg - 1)) / (5.0 * 4.0 * 3.0))
        # Gaps without 2-path in this 5-vertex sample
        G = 1 - np.eye(5, dtype=np.int64) - A - A.T
        A2 = (A @ A > 0).astype(np.int64)
        gap_tot += w * (G.sum() / 20.0)
        gap_no2 += w * (((G == 1) & (A2 == 0)).sum() / 20.0)
    var_in = d_in2 - arc_d * arc_d
    print(f"  [n=5 outreg optimum stats] arc_d={arc_d:.5f} | Var(d^-)={var_in:.6f} (std={np.sqrt(max(var_in,0)):.5f}) | TT_dens={tt_d:.5f} | gap_tot={gap_tot:.5f}, 5v-uncovered-gap={gap_no2:.5f}", flush=True)

# Bisect EULERIAN (d^+ = d^- = c) at n=5! (Remember: true max for Eulerian TF is 1/3 by OAI!)
lo, hi = 1.0 / 3.0, 0.35
for it in range(10):
    mid = 0.5 * (lo + hi)
    ok, st, _ = test_n5(mid, eulerian=True)
    if ok: lo = mid
    else: hi = mid
print(f"  [n=5 EULERIAN (d^+=d^-=c)] c* in [{lo:.6f}, {hi:.6f}] (compare true OAI=0.333333!)", flush=True)

print("\n=== 2. SIZING n=6 1-COLOR TF FLAG ALGEBRA ===", flush=True)
t6 = time.time()
g6 = a1.enum_tf_graphs(6, 1)
print(f"  n=6 1-color TF graphs: {len(g6)} (enumerated in {time.time()-t6:.1f}s)", flush=True)
for s, k in [(0, 3), (2, 4), (4, 5)]:
    types = a1.enum_types(s, 1)
    nfs = [len(a1.enum_flags_for_type(ta, tc, k, 1)) for ta, tc in types]
    print(f"  type s={s}, flag k={k}: {len(types)} blocks, flag sizes={nfs[:10]}... (max={max(nfs)}, sum_sq={sum(x*x for x in nfs)})", flush=True)
print(f"DIAGNOSTIC DONE in {time.time()-t0:.1f}s", flush=True)
