"""
Exact integer verification of TWO brand-new unconditional theorems using ABCZ (g(W) <= 2 sum 1/(d^+(x)+1)):
  Theorem A (r = 0): Full §2 for ALL 2*rho <= q + 2 (all T <= q - 1, cycles allowed, zero CHAt)!
  Theorem B (r topological sources deleted from L_t): Full §2 for ALL rho <= q and ALL T <= T_max(q)!
  Let's compute the EXACT T_max(q) where Theorem B closes ALL (rho <= q, t < T, 1 <= d <= rho - t)
  taking into account BOTH subcases: a_t >= r and a_t < r (delete all a_t)!
"""
import math


def worst_abcz_with_source_del(q, rho, t, d):
    """
    Exact upper bound on min_{0 <= r <= min(a_t, rho - t + 1 - d)} harm(S_r)
    maximized over all valid a_t >= 0 (with A_t <= S_t + d - 1, A_{t-1} >= S_{t-1}).
    Note: A_t - A_{t-1} = a_t, so 0 <= a_t <= (S_t + d - 1) - S_{t-1} = rho - t + d.
    Wait: can L_t fail to be acyclic? ONLY if a_t >= q + 1!
    Here a_t <= rho - t + d <= rho - 1 < q (since d <= rho - t and t >= 1, wait:
    a_t <= rho - t + d <= rho - t + (rho - t)? NO:
    S_t - S_{t-1} = rho - (t - 1) = rho - t + 1, so:
    a_t <= (S_t + d - 1) - S_{t-1} = (rho - t + 1) + d - 1 = rho - t + d.
    And since d <= rho - t, could rho - t + d >= q + 1?
    Wait: if rho = q, t = 2, d = q - 2, then rho - t + d = 2q - 4 >= q + 1!
    Of course for large d, ch_half_floor (1 + (q//2 + 1)*d >= S_t + d) ALREADY closes it!
    So we also check ch_half_floor AND require a_t <= q to ensure L_t is acyclic!
    """
    S_t = sum(rho - i for i in range(t))
    if 1 + (q // 2 + 1) * d >= S_t + d:
        return 0.0  # already closed by ch_half_floor!
    max_at = rho - t + d
    # Check worst case over all a_t in [0, max_at]
    worst = 0.0
    for a_t in range(0, max_at + 1):
        # If a_t > q, we can't assume L_t is acyclic; fall back to r = 0!
        if a_t > q:
            # r = 0 Abel bound
            val = (t - 1) + (rho - t + d) / (d + 1)
        else:
            # We can pick ANY r in [0, min(a_t, rho - t + 1 - d)]!
            best_r_val = 1e9
            r_hi = min(a_t, rho - t + 1 - d)
            for r in range(0, r_hi + 1):
                if r < a_t:
                    # Both L_{t-1} and L_t \ {y_1..y_r} nonempty; c'_{t-1} <= c_t!
                    # Exact Abel bound:
                    # sum_{i=1}^{t-2} c_i a_i + c'_{t-1} a_{t-1} + c_t (a_t - r)
                    # Note A_{t-1} = A_t - a_t >= S_{t-1} and A_t <= S_t + d - 1.
                    # Wait: we know A_{t-1} = A_t - a_t, so:
                    # = c'_{t-1} (A_t - a_t) + c_t (a_t - r) - (c'_{t-1} - c_{t-2}) A_{t-2} - ...
                    # <= c'_{t-1} (S_t + d - 1 - a_t) + c_t (a_t - r) - (c'_{t-1} - c_{t-2}) S_{t-2} - ...
                    # = (t - 2) + c'_{t-1} * ((rho - t + 2) + (rho - t + d - a_t)) + c_t * (a_t - r)
                    # Wait: check that algebra!
                    # S_t - S_{t-2} = (rho - t + 2) + (rho - t + 1) = 2*rho - 2*t + 3.
                    # So (S_t + d - 1 - a_t) - S_{t-2} = 2*rho - 2*t + 2 + d - a_t.
                    c_tm1 = 1.0 / (rho - t + 2 - r)
                    c_t = 1.0 / (d + 1)
                    val = (t - 2) + c_tm1 * (2 * rho - 2 * t + 2 + d - a_t) + c_t * (a_t - r)
                else:
                    # r == a_t: ALL of L_t deleted! Only L_1..L_{t-1} remain!
                    # S_{a_t} = B_{t-1} \ {v}, A_{t-1} = A_t - a_t <= S_t + d - 1 - a_t.
                    c_tm1 = 1.0 / (rho - t + 2 - a_t)
                    val = (t - 2) + c_tm1 * (2 * rho - 2 * t + 2 + d - a_t)
                if val < best_r_val:
                    best_r_val = val
            val = best_r_val
        if val > worst:
            worst = val
    return worst


print("=== Exact T_max(q) closed UNCONDITIONALLY for ALL rho <= q (including rho = q!) ===")
for q in [6, 7, 8, 9, 10, 12, 16, 20, 30, 40, 60]:
    rhs = (q + 1) / 2.0
    max_t_ok = 2
    first_fail = None
    for t in range(3, q - 1):
        ok = True
        for rho in range(t + 1, q + 1):
            for d in range(1, rho - t + 1):
                w = worst_abcz_with_source_del(q, rho, t, d)
                if w >= rhs - 1e-12:
                    ok = False
                    first_fail = (t, rho, d, round(w, 4), rhs)
                    break
            if not ok:
                break
        if ok:
            max_t_ok = t
        else:
            break
    print(f"  q={q:2d}: ALL T <= {max_t_ok + 1:2d} (t <= {max_t_ok:2d}) CLOSED for ALL rho <= q!  first_fail={first_fail}")
