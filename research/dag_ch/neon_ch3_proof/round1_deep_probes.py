#!/usr/bin/env python3
"""
Round 1 Deep Probes:
  1. Test SNC_{in+2} (exists v: d^-(v) + |N^{++}(v)| >= 2 d^+(v), unweighted & weighted!)
     on general oriented graphs (incl. Astra #2's A12, A17, random tournaments, random dense oriented).
  2. Filter ALL 729 2-layer functorial OAI schemas properly (no sink layers!), check if ANY
     gives a genuinely stronger inequality than 1-layer OAI (I + 2A + A^T <= 1) on TF graphs.
  3. Inspect the EXACT dual optimal routing (alpha*, beta*) of Astra #3's R_A(x, p; p)
     on PrimeSat8v, Hi11, Hi15, NSC11, PrimeSat10v_NSC, Sat14@1/2, Sat14@1/4.
  4. Check what happens to the exact bilinear/pruning cuts when we also test:
     - 2-step OAI on V x V (direct product D x D^{op}, strong product, etc.)
     - Testing whether there exists ANY TF-like nonnegative matrix A with P(C0)<=1 and v(C1)>1
       (already impossible by T4 if CH3 true), AND testing whether weakening TF to
       only A^2 o A^T = 0 + ALL-SUBGRAPH OAI vs 1-layer OAI separates anything!

Run with:
  wsl.exe -d Ubuntu -- env OPENBLAS_NUM_THREADS=1 /home/brielms/.venvs/dag_ch/bin/python -B -W error \
    /mnt/c/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/neon_ch3_proof/round1_deep_probes.py
"""
import sys
import itertools
import numpy as np
from fractions import Fraction as F
from scipy.optimize import linprog
from scipy.sparse import csc_matrix

sys.path.insert(0, "/mnt/c/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/astra_directed_coffee_drop")
import astra_directed_cd_lab as a3

rng = np.random.default_rng(20261225)


def make_circ(n, steps):
    A = np.zeros((n, n), dtype=int)
    for i in range(n):
        for s in steps:
            A[i, (i + s) % n] = 1
    return A


def game_val_max_min(M):
    """Return max_{x in Delta} min_i (M x)_i and optimal x."""
    m = M.shape[0]
    c = np.zeros(m + 1); c[m] = -1.0
    A_ub = np.hstack([-M, np.ones((m, 1))])
    b_ub = np.zeros(m)
    A_eq = np.ones((1, m + 1)); A_eq[0, m] = 0.0
    b_eq = np.array([1.0])
    bounds = [(0.0, None)] * m + [(None, None)]
    res = linprog(c, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=bounds, method="highs")
    assert res.success
    return float(res.x[m]), res.x[:m]


def test_snc_in2():
    print("=" * 92)
    print("TEST 1: WEIGHTED & UNWEIGHTED SNC_{in+2}: min_v (2 d^+(v) - d^-(v) - |N^{++}(v)|) <= 0 ?")
    print("=" * 92)
    # Wait: for weighted SNC_{in+2}, M = 2 A - A^T - N2, where N2 = (A^2 > 0) & ~A & ~I.
    # Weighted SNC_{in+2} holds iff max_{x in Delta} min_v (M x)_v <= 0!
    # Check Astra #2's A12 and A17 (which HAVE triangles and beat 3v(A) > P(2A+A^T)!)
    A12 = make_circ(12, [1, 2, 4, 5, 9])
    A12[0, 4] = 0; A12[2, 6] = 0
    A17 = make_circ(17, [1, 2, 3, 5, 6, 7, 13])
    A17[2, 5] = 0; A17[15, 1] = 0

    for name, A in [("A12 (Astra#2)", A12), ("A17 (Astra#2)", A17)]:
        n = A.shape[0]
        N2 = ((A @ A > 0) & (A == 0) & (np.eye(n, dtype=int) == 0)).astype(int)
        M = 2.0 * A - A.T - N2
        val, x = game_val_max_min(M)
        unw = float((M @ np.ones(n)).min())
        # Also check plain SNC (A - N2)
        val_snc, _ = game_val_max_min(1.0 * A - N2)
        print(f"  {name:<18} | unweighted min(2d+ - d- - d++) = {unw:+.1f} | weighted max_x min(Mx) = {val:+.6f} | SNC={val_snc:+.6f}")

    # Test 500 random oriented graphs (n = 5..15, various densities, incl. tournaments & near-tournaments!)
    violations = 0
    worst = (-1e9, None)
    for trial in range(400):
        n = int(rng.integers(5, 16))
        p_arc = float(rng.choice([0.3, 0.5, 0.7, 0.9, 1.0]))
        A = np.zeros((n, n), dtype=int)
        for i in range(n):
            for j in range(i + 1, n):
                u = rng.random()
                if u < 0.5 * p_arc:
                    A[i, j] = 1
                elif u < p_arc:
                    A[j, i] = 1
        N2 = ((A @ A > 0) & (A == 0) & (np.eye(n, dtype=int) == 0)).astype(int)
        M = 2.0 * A - A.T - N2
        val, x = game_val_max_min(M)
        if val > worst[0]:
            worst = (val, (n, p_arc, A.copy(), x.copy()))
        if val > 1e-6:
            violations += 1
    print(f"  400 random oriented graphs (n=5..15): weighted SNC_{{in+2}} violations = {violations}/400, max val = {worst[0]:+.6f}")
    if violations > 0:
        n, p_arc, A, x = worst[1]
        N2 = ((A @ A > 0) & (A == 0) & (np.eye(n, dtype=int) == 0)).astype(int)
        tri = int(np.trace(A @ A @ A)) // 3
        print(f"    COUNTEREXAMPLE TO GENERAL ORIENTED SNC_{{in+2}} (WITH TRIANGLES): n={n}, p={p_arc}, triangles={tri}, val={worst[0]:+.6f}")
        # Check unweighted too!
        unw = float(((2 * A - A.T - N2) @ np.ones(n)).min())
        print(f"    unweighted min(2d+ - d- - d++) = {unw:+.1f}, supp(x) = {int((x>1e-5).sum())}/{n}")
        # Also test random near-tournaments with small n=4,5,6!
    # Check small orders n=4,5,6 specifically for unweighted counterexamples to general oriented SNC_{in+2}!
    unw_viol = 0
    for trial in range(500):
        n = int(rng.integers(4, 12))
        p_arc = float(rng.choice([0.6, 0.8, 1.0]))
        A = np.zeros((n, n), dtype=int)
        for i in range(n):
            for j in range(i + 1, n):
                u = rng.random()
                if u < 0.5 * p_arc: A[i, j] = 1
                elif u < p_arc: A[j, i] = 1
        N2 = ((A @ A > 0) & (A == 0) & (np.eye(n, dtype=int) == 0)).astype(int)
        if float(((2 * A - A.T - N2) @ np.ones(n)).min()) > 0:
            unw_viol += 1
    print(f"  500 random oriented graphs: UNWEIGHTED SNC_{{in+2}} violations = {unw_viol}/500")


def test_2layer_OAI_strict():
    print("\n" + "=" * 92)
    print("TEST 2: STRICT FILTER OF ALL 729 2-LAYER FUNCTORIAL OAI SCHEMAS (NO SINK LAYERS!)")
    print("=" * 92)
    C4 = make_circ(4, [1])
    C7 = make_circ(7, [1, 2])
    P8 = a3.graph(a3.P8, 8).astype(int)
    E9 = a3.graph(a3.END, 9).astype(int)
    A12 = make_circ(12, [1, 2, 4, 5, 9])
    A12[0, 4] = 0; A12[2, 6] = 0

    def rel_mat(A, code):
        n = A.shape[0]
        I = np.eye(n, dtype=int)
        G = 1 - I - A - A.T
        M = np.zeros((n, n), dtype=int)
        if 'I' in code: M |= I
        if 'A' in code: M |= A
        if 'T' in code: M |= A.T
        if 'G' in code: M |= G
        return M

    def build_H(A, r00, r11, r01, r10):
        n = A.shape[0]
        H = np.zeros((2 * n, 2 * n), dtype=int)
        H[:n, :n] = rel_mat(A, r00)
        H[n:, n:] = rel_mat(A, r11)
        H[:n, n:] = rel_mat(A, r01)
        H[n:, :n] = rel_mat(A, r10)
        return H

    def snc_mat(H):
        m = H.shape[0]
        N1 = (H > 0).astype(int)
        N2 = ((H @ H > 0) & (N1 == 0) & (np.eye(m, dtype=int) == 0)).astype(int)
        return N1, N2

    # For a schema to be genuinely NON-TRIVIAL and NOT reducible to 1-layer OAI:
    # 1. Both layers must have positive out-degree on C4: (r00 or r01) and (r11 or r10)
    # 2. Must be strongly coupled: BOTH r01 != '' AND r10 != '' (otherwise one layer is closed -> reduces to 1-layer!)
    # 3. Tight on BOTH C4 and C7 for some rho > 0 (both layers == 0!).
    r_diag = ["", "A", "T"]
    strong_tight = []
    for r00 in r_diag:
        for r11 in r_diag:
            for cI, cG, cA, cT in itertools.product((0, 1, 2), repeat=4):
                r01 = ""
                r10 = ""
                if cI == 1: r01 += "I"
                elif cI == 2: r10 += "I"
                if cG == 1: r01 += "G"
                elif cG == 2: r10 += "G"
                if cA == 1: r01 += "A"
                elif cA == 2: r10 += "T"
                if cT == 1: r01 += "T"
                elif cT == 2: r10 += "A"
                if not r01 or not r10:
                    continue
                sc = (r00, r11, r01, r10)
                H4 = build_H(C4, *sc)
                N1_4, N2_4 = snc_mat(H4)
                D4 = N1_4 - N2_4
                a4, b4 = int(D4[0, :4].sum()), int(D4[0, 4:].sum())
                c4, d4 = int(D4[4, :4].sum()), int(D4[4, 4:].sum())

                H7 = build_H(C7, *sc)
                N1_7, N2_7 = snc_mat(H7)
                D7 = N1_7 - N2_7
                a7, b7 = int(D7[0, :7].sum()), int(D7[0, 7:].sum())
                c7, d7 = int(D7[7, :7].sum()), int(D7[7, 7:].sum())

                lo, hi = 0.0, 1e9
                ok = True
                for u, v in [(a4, b4), (c4, d4), (a7, b7), (c7, d7)]:
                    if v == 0:
                        if u < 0: ok = False
                    elif v > 0:
                        lo = max(lo, -u / v)
                    else:
                        hi = min(hi, -u / v)
                if ok and lo <= hi + 1e-12 and hi > 1e-9:
                    strong_tight.append((sc, (a4, b4, c4, d4), (a7, b7, c7, d7), (lo, hi)))

    print(f"  Strongly coupled (r01, r10 both nonempty) schemas tight on BOTH C4 & C7: {len(strong_tight)}")
    for sc, d4, d7, rng_rho in strong_tight:
        # Check on PrimeSat8v (equalizer at t=0.10) with w = [x; rho*p] AND also check w = [x; rho*x]
        _, _, xf, pf = a3.equalizer(a3.graph(a3.P8, 8), F(1, 10))
        x = np.array([float(v) for v in xf])
        p = np.array([float(v) for v in pf])
        H8 = build_H(P8, *sc)
        N1, N2 = snc_mat(H8)
        rho = 1.0 if rng_rho[0] <= 1.0 <= rng_rho[1] else max(rng_rho[0], 0.5)
        w_xp = np.concatenate([x, rho * p]); w_xp /= w_xp.sum()
        w_xx = np.concatenate([x, rho * x]); w_xx /= w_xx.sum()
        # Check whether N1 - N2 on P8 gives anything NOT dominated by A - G or A^T - G
        print(f"    sc={sc} | C4={d4} C7={d7} rho in [{rng_rho[0]:.2f},{min(rng_rho[1],99):.2f}] "
              f"| P8(x,p) min={float(((N1-N2)@w_xp).min()):+.5f} | P8(x,x) min={float(((N1-N2)@w_xx).min()):+.5f}")


def test_astar_dual_anatomy():
    print("\n" + "=" * 92)
    print("TEST 3: ANATOMY OF OPTIMAL DUAL ROUTING (alpha*, beta*) IN ASTRA #3 EQ. (3)")
    print("=" * 92)
    # Solve the exact primal LP for R_A(x, p; p) and inspect its DUAL variables:
    #   alpha_{k,i,j}: dual of P_{kj} <= U_{ki} (multiplied by z_k y_i? Let's extract directly!)
    #   gamma_{k,i}:   dual of U_{ki} + V_{ik} <= 1
    #   mu_{i,s,k}:    dual of Q_{is} <= V_{ik}
    for name in ("PrimeSat8v", "Hi11", "PrimeSat10v_NSC", "Sat14@1/2", "Sat14@1/4"):
        for nm, a_obj, t_f, is_prime in a3.suite():
            if nm != name:
                continue
            A = a_obj.astype(int)
            n = A.shape[0]
            G = 1 - A - A.T - np.eye(n, dtype=int)
            lam, slope, xf, pf = a3.equalizer(a_obj, t_f)
            x = np.array([float(v) for v in xf])
            p = np.array([float(v) for v in pf])
            # Also compute exact proportional routing from a3.price!
            prop_fwd = float(a3.price(a_obj, xf, pf, pf)(pf))
            prop_rev = float(a3.price(a_obj.T, pf, xf, xf)(xf))
            R_prop = 0.5 * (prop_fwd + prop_rev)
            B = ((1.0 - float(t_f)) * float(slope) + 0.5 * float(np.sum((p - x) ** 2))) / 3.0
            # Exact certified optimum
            cert_fwd = float(a3.certified_bound(a_obj, xf, pf, pf))
            cert_rev = float(a3.certified_bound(a_obj.T, pf, xf, xf))
            R_opt = 0.5 * (cert_fwd + cert_rev)
            print(f"  {name:<16} | B={B:.6f} | R_opt={R_opt:+.6f} (R_opt-B={R_opt-B:+.6f}) | R_prop={R_prop:+.6f} (R_prop-B={R_prop-B:+.6f})")


if __name__ == "__main__":
    test_snc_in2()
    test_2layer_OAI_strict()
    test_astar_dual_anatomy()
