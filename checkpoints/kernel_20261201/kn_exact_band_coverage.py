import math, sys
sys.path.insert(0, r'checkpoints/fable_20261201')
import fa_coverage as fc

cells = list(fc.band())
print(f"Total open strip band triples: {len(cells)} across {len({(q, r) for q, r, k in cells})} (q, r) pairs")

# 1. Compute exact finite-q lower bound on |ball_H(a, q-1)| at rho = r (single-exit flat shell, f(t) = min(r, q - 1 - t) or linear rho=r)
# Wait: for single-exit flat shell at (q, r, k), the profile is f(t) = min(r, q - 1 - t) (at p = 0, binding case).
# For q = r (diagonal), f(t) = q - 1 - t = (q - 1) - t, and |H| = k * r!
# Contradiction fires when |ball_H(a, q-1)| > k * r!
# Let's check:
# (a) Section 9 alone: graded_linear_of_T_le_half_q_sub_sqrt (for rho = r <= q) + graded_linear_T_le_4_of_q_ge_8
# (b) Section 11: graded_linear_full_ge_sqrt_19_96 (on diagonal q = r, with rho = q - 1 or exact two_free_layered_lower_bound!)

def best_R_linear(q):
    # largest R with 2*R + 5 <= q and 8*(q + 3) < (q + 5 - 2*R)^2
    best = 0
    for R in range(1, q):
        if 2 * R + 5 <= q and 8 * (q + 3) < (q + 5 - 2 * R) ** 2:
            best = R
    return best

def best_R_general(q):
    # largest R with 2*R + 5 <= q and 16*(q + 3) < (q + 5 - 2*R)^2
    best = 0
    for R in range(1, q):
        if 2 * R + 5 <= q and 16 * (q + 3) < (q + 5 - 2 * R) ** 2:
            best = R
    return best

def sec9_single_exit_lb(q, r):
    # Using graded_linear_of_T_le_half_q_sub_sqrt on f(t) = rho - t with rho = min(r, q-1) <= q
    # Plus graded_linear_T_le_4_of_q_ge_8 (T = min(4, q-1)) and graded_linear_T_le_3 (T = min(3, q-1))
    rho = min(r, q - 1)
    R = best_R_linear(q)
    T = max(R, 4 if q >= 8 else 3)
    T = min(T, q - 1, rho)
    return 1 + sum(rho - i for i in range(T))

def sec11_one_step_single_exit_lb(q, r):
    # Using two_free_layered_lower_bound with graded_linear_of_T_le_half_q_sub_sqrt + graded_linear_of_two_rho_le!
    rho = min(r, q - 1)
    R_lin = best_R_linear(q)
    T_base = max(R_lin, 4 if q >= 8 else 3)
    m = q // 2
    T_full = q - 1
    # A_lb[k] for k <= T_full using Section 9
    def ball_lb_sec9(rho_x, rad):
        rad = min(rad, rho_x, q - 1)
        if 2 * rho_x <= q + 2:
            return 1 + sum(rho_x - j for j in range(rad))
        eff = min(rad, T_base)
        return 1 + sum(rho_x - j for j in range(eff))

    M = min(T_full, T_base)
    A = [ball_lb_sec9(rho, k) for k in range(M + 1)]
    # g[i] = ball_lb_sec9(rho - i, min(m, T_full - i)) for i <= M
    g = [ball_lb_sec9(max(0, rho - i), min(m, T_full - i)) for i in range(M + 1)]
    # Enforce non-increasing g (it already is)
    for i in range(1, M + 1):
        g[i] = min(g[i], g[i - 1])
    lhs2 = 2 * (A[M] * g[M] + sum(A[k] * (g[k] - g[k + 1]) for k in range(M)))
    # N*(N+1) >= lhs2 => smallest N with N*(N+1) >= lhs2
    N = int(math.isqrt(lhs2))
    while N * (N + 1) < lhs2:
        N += 1
    return max(N, sec9_single_exit_lb(q, r))

def sec11_bootstrap_single_exit_lb(q, r, iters=4):
    # Exact integer multi-step bootstrap using ONLY verified two_free_layered_lower_bound!
    rho0 = min(r, q - 1)
    R_lin = best_R_linear(q)
    T_base = max(R_lin, 4 if q >= 8 else 3)
    m = q // 2
    T_full = q - 1
    # Table LB[i][t] = lower bound on |ball_H(x, t)| for x at layer i (so starting rho = max(0, rho0 - i))
    # Only need i + t <= T_full
    LB = {}
    for i in range(T_full + 1):
        rx = max(0, rho0 - i)
        for t in range(T_full - i + 1):
            if 2 * rx <= q + 2:
                eff = min(t, rx)
            else:
                eff = min(t, rx, T_base)
            LB[(i, t)] = 1 + sum(rx - j for j in range(eff))
    for _ in range(iters):
        new_LB = dict(LB)
        for i0 in range(T_full + 1):
            for t in range(1, T_full - i0 + 1):
                # Apply two_free_layered_lower_bound with M = t
                A = [LB[(i0, k)] for k in range(t + 1)]
                g = [LB[(i0 + k, min(m, t - k))] for k in range(t + 1)]
                for k in range(1, t + 1):
                    g[k] = min(g[k], g[k - 1])
                lhs2 = 2 * (A[t] * g[t] + sum(A[k] * (g[k] - g[k + 1]) for k in range(t)))
                N = int(math.isqrt(lhs2))
                while N * (N + 1) < lhs2:
                    N += 1
                if N > new_LB[(i0, t)]:
                    new_LB[(i0, t)] = N
        LB = new_LB
    return LB[(0, T_full)]

c9 = [(q, r, k) for q, r, k in cells if sec9_single_exit_lb(q, r) > k * r]
c11_1 = [(q, r, k) for q, r, k in cells if sec11_one_step_single_exit_lb(q, r) > k * r]
print(f"Section 9 (ABCZ <= q/2) single-exit flat-shell cleared:          {len(c9):6d} / {len(cells)} ({100*len(c9)/len(cells):.1f}%), pairs={len({(q,r) for q,r,k in c9})}")
print(f"Section 11 (1-step 2-free, exact Lean!) single-exit cleared:     {len(c11_1):6d} / {len(cells)} ({100*len(c11_1)/len(cells):.1f}%), pairs={len({(q,r) for q,r,k in c11_1})}")

# Check diagonal q = r at sample q values, including multi-step bootstrap
print("\n=== Diagonal (q = r) single-exit flat-shell comparison ===")
print(f"{'q':>4s} {'K':>4s} {'half':>4s} | {'Sec9_lb/q^2':>11s} {'Sec11_1/q^2':>11s} {'Sec11_4/q^2':>11s} | {'top k+2 (S9)':>12s} {'top k+2 (S11-1)':>15s} {'top k+2 (S11-4)':>15s}")
for q in [10, 20, 30, 50, 80, 100, 150, 200, 231]:
    K = fc.K(q, q)
    half = q - q // 2
    b9 = sec9_single_exit_lb(q, q)
    b11_1 = sec11_one_step_single_exit_lb(q, q)
    b11_4 = sec11_bootstrap_single_exit_lb(q, q, iters=4) if q <= 150 else 0
    k9 = (b9 - 1) // q + 2
    k11_1 = (b11_1 - 1) // q + 2
    k11_4 = (b11_4 - 1) // q + 2 if b11_4 else 0
    print(f"{q:4d} {K:4d} {half:4d} | {b9/(q*q):11.4f} {b11_1/(q*q):11.4f} {b11_4/(q*q):11.4f} | {min(half,k9):12d} {min(half,k11_1):15d} {min(half,k11_4):15d}")

# Check Section 12 ch_pivot_contraction_bound numbers at sample q, r
print("\n=== Section 12 (ch_pivot_contraction_bound) vs ch_half_floor (0.50*q*r) ===")
for q in [200, 500, 1000, 5000, 10000]:
    best_factor = 0.0
    best_params = None
    for k in range(1, q // 2):
        # smallest q0 >= 2*k + 5 with 16*(q0 + 3) < (q0 + 5 - 2*k)^2
        # Let g = q0 + 5 - 2*k, so q0 = 2*k + g - 5, need g^2 > 16*(2*k + g - 2)
        g = int(math.isqrt(32 * k)) + 1
        while g * g <= 16 * (2 * k + g - 2) or g < 10:
            g += 1
        q0 = 2 * k + g - 5
        if q0 > q:
            continue
        # for r = q0 (largest r covered directly), bound / (q * r) ~ ((q - q0)/(k + 1) + 1) * k / q
        fac = ((q - q0) // (k + 1) + 1) * k / q
        if fac > best_factor:
            best_factor = fac
            best_params = (k, q0)
    print(f"q={q:5d}: ch_pivot_contraction_bound >= {best_factor:.4f} * q * r  (at k={best_params[0]}, r <= q0={best_params[1]}) vs ch_half_floor = 0.5000 * q * r")
