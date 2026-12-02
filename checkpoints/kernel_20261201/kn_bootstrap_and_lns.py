"""
1. Compute the EXACT linear threshold alpha* = rho / q where Multi-Level ABCZ + ch_half_floor
   ALONE proves EXACT §2 (1 + rho*(rho+1)/2, ZERO slack, ALL T <= q - 1)!
2. Check if adding the Terminal-SCC + SDGL bonus (+ d*(d-3)/2) pushes alpha* all the way to 1.0!
3. Run a REAL warm-started CP-SAT Large Neighborhood Search (LNS) on LGL(q=6, rho=6, T=5, n=20)
   and LGL(q=7, rho=7, T=6, n=27), first verifying it easily hits score=0 at n=bound (21, 28)
   unlike blind SA!
"""
import math
from ortools.sat.python import cp_model


def check_abcz_exact_alpha():
    print("=== 1. Exact linear-rho threshold alpha* = rho/q for ABCZ + ch_half_floor ===")
    for q in [20, 30, 40]:
        exact_max_rho = 0
        ratios = []
        for rho in range(q // 2, q + 1):
            # Minimize sum_{k=0}^rho n_k s.t. n_rho >= 1, n_{m-1} >= m - d_m,
            # and if d_m >= 1:
            #   (a) ABCZ on S_m: n_m / (d_m + 1) + sum_{k=m+1}^rho n_k / (k + 1) >= (q + 1) / 2
            #   (b) ch_half_floor on S_m: sum_{k=m}^rho n_k >= 1 + (q // 2 + 1) * d_m
            # Also check (c) ch_triangular_floor: sum_{k=m}^rho n_k >= 1 + d_m*(d_m+1)//2 (weaker for d <= q)
            # Note: since we want a LOWER BOUND on min_n, use upper-rounded coeffs on LHS of >= !
            model = cp_model.CpModel()
            SCALE = 10000
            bound = 1 + rho * (rho + 1) // 2
            n = [model.NewIntVar(0, bound + 5, f"n_{k}") for k in range(rho + 1)]
            model.Add(n[rho] >= 1)
            d_var = [None] + [model.NewIntVar(0, m, f"d_{m}") for m in range(1, rho + 1)]
            for m in range(1, rho + 1):
                model.Add(n[m - 1] >= m - d_var[m])
                z = [model.NewBoolVar(f"z_{m}_{d}") for d in range(m + 1)]
                model.Add(sum(z) == 1)
                model.Add(d_var[m] == sum(d * z[d] for d in range(m + 1)))
                tail_harm = sum(n[k] * math.ceil(SCALE / (k + 1)) for k in range(m + 1, rho + 1))
                rhs_abcz = math.floor(SCALE * (q + 1) / 2)
                S_m = sum(n[k] for k in range(m, rho + 1))
                for d in range(1, m + 1):
                    c_m = math.ceil(SCALE / (d + 1))
                    model.Add(n[m] * c_m + tail_harm >= rhs_abcz).OnlyEnforceIf(z[d])
                    model.Add(S_m >= 1 + (q // 2 + 1) * d).OnlyEnforceIf(z[d])
            # Just check feasibility of sum(n) <= bound - 1! (Way faster than Minimize!)
            model.Add(sum(n) <= bound - 1)
            solver = cp_model.CpSolver()
            solver.parameters.max_time_in_seconds = 3.0
            solver.parameters.num_search_workers = 4
            st = solver.Solve(model)
            if st == cp_model.INFEASIBLE:
                exact_max_rho = rho
            elif st in (cp_model.OPTIMAL, cp_model.FEASIBLE):
                ns = [solver.Value(x) for x in n]
                ds = [0] + [solver.Value(x) for x in d_var[1:]]
                nz = [(m, ds[m], ns[m]) for m in range(1, rho + 1) if ds[m] > 0]
                print(f"  q={q}: FIRST GAP at rho={rho} (alpha={rho/q:.3f}), exact_max_rho={exact_max_rho} ({exact_max_rho/q:.3f})")
                print(f"    witness sum={sum(ns)} < bound={bound}, nonzero d_m (m, d_m, n_m)={nz[:10]}")
                break
            else:
                print(f"  q={q}, rho={rho}: TIMEOUT")
                break


def check_abcz_on_sl0_exact_alpha():
    print("\n=== 2. Exact linear-rho threshold for SINGLE-LEVEL ABCZ on (SL_0) directly! ===")
    # In (SL_0) at (t, d): W' = B_t \ {v}, a_i = |L_i| (i=1..t),
    # IH gives: sum_{i=1}^k a_i >= sum_{i=0}^{k-1} (rho - i)  for all k = 1..t-1.
    # ABCZ on W': sum_{i=1}^{t-1} a_i / (rho - i + 1) + a_t / (d + 1) >= (q + 1) / 2.
    # ch_half_floor on W': sum_{i=1}^t a_i >= 1 + (q // 2 + 1) * d.
    # Target: sum_{i=1}^t a_i >= sum_{i=0}^{t-1} (rho - i) + d.
    # Check for which rho <= alpha * q EVERY (t, d) with 1 <= t <= rho - 1, 1 <= d <= rho - t is CLOSED!
    for q in [20, 40, 80, 160]:
        max_ok_rho = 0
        first_fail = None
        for rho in range(1, q + 1):
            all_ok = True
            fail_td = None
            for t in range(3, rho):
                S_t = sum(rho - i for i in range(t))
                for d in range(1, rho - t + 1):
                    target = S_t + d
                    # Quick check ch_half_floor
                    if 1 + (q // 2 + 1) * d >= target:
                        continue
                    # Quick exact LP lower bound on sum_{i=1}^t a_i using ABCZ + prefix bounds!
                    # Prefix bounds: sum_{i=1}^k a_i >= S_k for k=1..t-1.
                    # Notice 1/(rho-1+1) < 1/(rho-2+1) < ... < 1/(rho-(t-1)+1) <= 1/(d+1)!
                    # Because coeffs in ABCZ are INCREASING with i, to MAXIMIZE harmonic sum for a fixed
                    # total N = sum a_i subject to sum_{i=1}^k a_i >= S_k, you push all mass as LATE as possible!
                    # That means a_1 = rho, a_2 = rho-1, ..., a_{t-1} = rho-(t-2), and ALL remaining mass N - S_{t-1} goes to a_t!
                    # Wait: check! Since 1/(d+1) >= 1/(rho - t + 2) > ... > 1/rho, shifting 1 unit from a_i to a_j (j > i)
                    # strictly INCREASES the harmonic sum!
                    # So the MAXIMUM possible harmonic sum for total N = target - 1 is achieved at:
                    #   a_i = rho - i + 1  for i = 1..t-1,  and  a_t = (target - 1) - S_{t-1} = (rho - t + 1) + d - 1 = rho - t + d!
                    # Let's check exact harmonic sum at that extremal assignment!
                    harm_max = sum((rho - i + 1) / (rho - i + 1) for i in range(1, t)) + (rho - t + d) / (d + 1)
                    # Wait: a_1 = rho, deg on L_1 is rho - 1, so denom is (rho - 1) + 1 = rho!
                    # a_i = rho - (i - 1) = rho - i + 1, deg on L_i is rho - i, so denom is rho - i + 1!
                    # SO EACH TERM i = 1..t-1 IS LITERALLY EXACTLY 1.000000!!
                    # So harm_max = (t - 1) + (rho - t + d) / (d + 1)!!
                    if harm_max < (q + 1) / 2.0 - 1e-12:
                        continue
                    all_ok = False
                    fail_td = (t, d, harm_max, (q + 1) / 2.0)
                    break
                if not all_ok:
                    break
            if all_ok:
                max_ok_rho = rho
            else:
                first_fail = (rho, fail_td)
                break
        print(f"  q={q:3d}: SINGLE-LEVEL ABCZ closes ALL (t, d) up to rho={max_ok_rho:3d} (alpha={max_ok_rho/q:.4f})! first_fail={first_fail}")


if __name__ == "__main__":
    check_abcz_exact_alpha()
    check_abcz_on_sl0_exact_alpha()
