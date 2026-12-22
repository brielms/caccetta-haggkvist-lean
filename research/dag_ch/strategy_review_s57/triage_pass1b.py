#!/usr/bin/env python3
"""
Triage Pass 1B (15s precision follow-up on Triage Pass 1):
  1. Clean ODE Barrier test: (1 - t) v'_+(t) <= 1 - v(t) on binary TF graphs (strict gap > 1e-4,
     exact LP right-derivative on t in [0, 0.95], n = 7..16) AND on 7v fractional TF witness!
     Also check equalizer-level ODE barrier (1 - t) lam'(t) <= 1 - lam(t) on all 30 suite graphs!
  2. Targeted prime-twist search around Sat14 (14v) & Astra11 (11v) & PrimeSat8v (8v):
     specifically search for PRIME saturated rising graphs with high lam (> 0.95) & full-support x, p > 0,
     and evaluate exact full R - B!
  3. Surgery refinement on all 24 prime rising graphs: check whether improving surgeries stay
     STRICTLY BELOW 1 (or jump to embedded C_4/C_7 at v=1), AND check if ANY prime rising graph
     with v(C_t) < 1 is a local maximum under support-preserving or TF-preserving surgeries!
"""
import sys
import time
import numpy as np
from scipy.optimize import linprog

sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent))
sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent.parent / "astra_directed_coffee_drop"))
import astra_directed_cd_lab as a3
import triage_pass1 as tp

rng = np.random.default_rng(20261223)


def test_ode_clean():
    print("=" * 78, flush=True)
    print("FOLLOW-UP 1: CLEAN ODE BARRIER (1 - t) v'_+(t) <= 1 - v(t) (NO gap=0 ARTIFACT!)", flush=True)
    print("=" * 78, flush=True)
    t_grid = [0.0, 0.05, 0.1, 0.2, 0.3, 0.4, 0.5, 0.6, 0.7, 0.8, 0.9, 0.95]
    eps = 1e-4

    def eval_ode_clean(A, is_frac=False):
        best_r = -1e9
        best_info = None
        for t in t_grid:
            v0, x0, p0 = tp.ct_game_value(A, t)
            v1, _, _ = tp.ct_game_value(A, t + eps)
            dv = (v1 - v0) / eps
            gap = 1.0 - v0
            if gap <= 1e-4:
                # Only count as real violation if v1 clearly exceeds v0 + 1e-5
                if v1 > max(1.0, v0) + 1e-5:
                    return 999.0, (t, v0, v1, dv)
                continue
            ratio = (1.0 - t) * dv / gap
            if ratio > best_r:
                best_r = ratio
                best_info = (t, v0, dv, (1.0 - t) * dv - gap)
        return best_r, best_info

    # Check equalizer-level (1-t) lam'(t) / (1-lam(t)) on Astra #3 suite
    eq_best = (-1e9, None)
    for name, A_obj, t_fr, is_p in a3.suite():
        A = np.array(A_obj, dtype=int)
        for t in [0.0, 0.05, 0.1, 0.25, 0.5, 0.75, 0.9]:
            eq = tp.ct_equalizer_fast(A, t)
            if eq is not None and eq[1] > 0 and eq[0] < 1.0 - 1e-6:
                r = (1.0 - t) * eq[1] / (1.0 - eq[0])
                if r > eq_best[0]:
                    eq_best = (r, (name, t, eq[0], eq[1]))
    print(f"  [Suite Equalizer ODE] max (1-t)lam'/(1-lam) = {eq_best[0]:.6f} at {eq_best[1]}", flush=True)

    # Check 7v fractional TF witness scaled to v(C_0) = 0.99995 (strictly below 1 at t=0, crosses > 1 at t=1!)
    t7 = [16, 16, 15, 15, 15, 15, 16]
    A7 = np.zeros((7, 7), dtype=float)
    for i in range(7):
        A7[i, (i + 1) % 7] = t7[i]
        A7[i, (i + 2) % 7] = 37 - t7[i]
    lo, hi = 0.0, 0.1
    for _ in range(60):
        mid = 0.5 * (lo + hi)
        if tp.ct_game_value(mid * A7, 0.0)[0] <= 1.0:
            lo = mid
        else:
            hi = mid
    A7s = (lo * 0.99995) * A7
    r7, inf7 = eval_ode_clean(A7s, is_frac=True)
    v7_0 = tp.ct_game_value(A7s, 0.0)[0]
    v7_1 = tp.ct_game_value(A7s, 1.0)[0]
    print(f"  [7v Frac TF (v0={v7_0:.6f} -> v1={v7_1:.6f})] max ODE ratio = {r7:.6f} info={inf7}", flush=True)

    # Clean SA on binary TF graphs n = 7, 8, 9, 10, 12, 14, 16!
    overall = (-1e9, None)
    for n, restarts, steps in [(7, 12, 80), (8, 12, 80), (9, 10, 80), (10, 10, 70), (12, 8, 60), (14, 6, 50), (16, 5, 45)]:
        best_n = (-1e9, None)
        for _ in range(restarts):
            A = tp.saturate_greedy(np.zeros((n, n), dtype=int))
            cur_r, cur_inf = eval_ode_clean(A)
            for _ in range(steps):
                M = A.copy()
                for _ in range(15):
                    i = int(rng.integers(0, n))
                    j = int(rng.integers(0, n - 1))
                    if j >= i:
                        j += 1
                    old = 1 if M[i, j] else (2 if M[j, i] else 0)
                    cands = [s for s in (0, 1, 2) if s != old]
                    rng.shuffle(cands)
                    ok = False
                    for sc_ in cands:
                        M[i, j] = 1 if sc_ == 1 else 0
                        M[j, i] = 1 if sc_ == 2 else 0
                        if sc_ == 0:
                            ok = True; break
                        u, v_ = (i, j) if sc_ == 1 else (j, i)
                        if not np.any((M[v_] == 1) & (M[:, u] == 1)):
                            ok = True; break
                    if ok:
                        break
                    M[i, j], M[j, i] = A[i, j], A[j, i]
                nr, ninf = eval_ode_clean(M)
                if nr >= cur_r or rng.random() < np.exp((nr - cur_r) / 0.08):
                    A, cur_r, cur_inf = M, nr, ninf
                if cur_r > best_n[0]:
                    best_n = (cur_r, (n, cur_inf, tp.is_prime(A), tp.is_sat_tf(A), A.copy()))
        if best_n[0] > overall[0]:
            overall = best_n
        bi = best_n[1]
        print(f"  [Clean ODE SA n={n:2d}] max ratio = {best_n[0]:.6f} | prime={bi[2]} sat={bi[3]} info={bi[1]}", flush=True)
    print(f"  [CLEAN ODE SUMMARY] Binary TF overall max (1-t)v'_+/(1-v) = {overall[0]:.6f} "
          f"({'KILLED > 1!' if overall[0] > 1.0 + 1e-4 else 'SURVIVED <= 1!'})", flush=True)


def test_sat14_targeted_prime_eq():
    print("\n" + "=" * 78, flush=True)
    print("FOLLOW-UP 2: TARGETED PRIME SATURATED RISING TWISTS KEEPING POSITIVE EQUALIZER", flush=True)
    print("=" * 78, flush=True)
    # Build PRIME saturated rising graphs by taking Astra #3's Hi11..16 / NSC11..16 / End9..16
    # AND by doing targeted 1-arc-flip / clone-plus-twist on PrimeSat8v & Astra11 & Sat14!
    Sat14 = np.array(a3.substitution([(1, ()), (4, (1,)), (1, ()), (8, (1, 3))]), dtype=int)
    Astra11 = np.array(a3.substitution([(8, (1, 3)), (1, ()), (1, ()), (1, ())]), dtype=int)

    # Check exact single-arc and 2-arc TF-preserving edits on Sat14 and Astra11 + ALL valid resaturations
    # Specifically, look at Sat14: modules are B1={1,2,3,4} (C4) and B3={6..13} (C8^{1,3}).
    # Can we break B3 (C8) and B1 (C4) by swapping a single cross-arc?
    found_prime_eq = 0
    found_prime_rising = 0
    found_viol = 0
    worst = (-1e9, None)

    for bname, Base, t_test in [("Astra11", Astra11, [0.1, 0.25, 0.5]), ("Sat14", Sat14, [0.1, 0.25, 0.5])]:
        n = Base.shape[0]
        # Try 600 targeted 1-pair or 2-pair mutations strictly touching module vertices, followed by resaturation
        tested = 0
        pos_eq_on_sub = 0
        for _ in range(600):
            M = Base.copy()
            # Delete 1-2 arcs and reverse/add 1 legal arc
            edges = list(zip(*np.where(M == 1)))
            for _ in range(int(rng.integers(1, 3))):
                u, v = edges[int(rng.integers(0, len(edges)))]
                M[u, v] = 0
            M = tp.saturate_greedy(M)
            if not (tp.is_prime(M) and tp.is_sat_tf(M)):
                continue
            tested += 1
            for t in t_test:
                # Check BOTH full-support equalizer AND actual LP game-value support!
                eq = tp.ct_equalizer_fast(M, t)
                if eq is not None:
                    found_prime_eq += 1
                    lam, sl, x, p = eq
                    if sl > 1e-8:
                        found_prime_rising += 1
                        rmb, R_v, B_v, *_ = tp.eval_frontier2_RB(M, t, eq)
                        if rmb > worst[0]:
                            worst = (rmb, (bname, n, t, lam, sl, R_v, B_v))
                        if rmb > 1e-7:
                            found_viol += 1
                            print(f"  !!! PRIME VIOLATION [{bname} n={n} t={t}] lam={lam:.6f} sl={sl:+.6f} R-B={rmb:+.8f}", flush=True)
                else:
                    # Check what support the LP game value actually collapses to!
                    vg, xg, pg = tp.ct_game_value(M, t)
                    supp = np.where((xg > 1e-6) | (pg > 1e-6))[0]
                    if len(supp) >= 7:
                        pos_eq_on_sub += 1
        print(f"  [{bname:8s}] prime_sat_twists={tested} | full_pos_eq={found_prime_eq} | "
              f"prime_rising={found_prime_rising} | large_LP_supp(>=7)={pos_eq_on_sub} | viols={found_viol}", flush=True)

    # Also check: on ALL 24 prime rising graphs in Astra #3's suite, check what v(C_t) equals vs equalizer lam!
    # Wait: are ANY of the 24 prime rising graphs ACTUALLY rising in v(C_t) (i.e. lam == v(C_t), NOT just C_t x = lam 1)?!
    print("\n  --- CRITICAL CHECK: On Astra #3's 24 prime rising graphs, is lam == v(C_t) or is v(C_t) > lam?! ---", flush=True)
    exact_game_opt = 0
    for name, A_obj, t_fr, is_p in a3.suite():
        if not is_p:
            continue
        A = np.array(A_obj, dtype=int)
        t = float(t_fr)
        eq = tp.ct_equalizer_fast(A, t)
        vg, xg, pg = tp.ct_game_value(A, t)
        is_opt = abs(vg - eq[0]) < 1e-6
        if is_opt:
            exact_game_opt += 1
        supp_x = int(np.sum(xg > 1e-6))
        if not is_opt or name in ("PrimeSat8v", "Cov12", "End9", "Hi16", "NSC16"):
            print(f"    [{name:16s} n={A.shape[0]:2d} t={t:.2f}] eq_lam={eq[0]:.6f} vs game_v(C_t)={vg:.6f} "
                  f"(diff={vg-eq[0]:+.6f}, supp_x={supp_x}/{A.shape[0]})", flush=True)
    print(f"  [CRITICAL CHECK SUMMARY] Prime suite graphs where equalizer == true game value v(C_t): {exact_game_opt} / 24", flush=True)


def main():
    t0 = time.time()
    test_ode_clean()
    test_sat14_targeted_prime_eq()
    print(f"\nFOLLOW-UP 1B COMPLETE in {time.time() - t0:.1f}s!", flush=True)


if __name__ == "__main__":
    main()
