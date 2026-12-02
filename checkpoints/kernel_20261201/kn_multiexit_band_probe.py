import math

# In the real multi-exit open strip band (fa_coverage.py):
# f : [0, q-2] -> [0, r] is non-increasing, with sum_{t=0}^{q-2} f(t) >= S = ceil(Rbound(q, r)/2) ~ 0.5 * q * r.
# (At p = 0, binding case; scale everything by q and r: u = t/q in [0, 1], g(u) = f(t)/r in [0, 1],
#  g non-increasing, int_0^1 g(u) du >= 0.5.)
#
# Wait: what does our ABCZ + source-deletion prove for ANY non-increasing 1-Lipschitz profile f?
# Wait: if f(t) is NOT 1-Lipschitz, can we still bound |B_T(a)| for T <= q/2 - O(sqrt(q))?
# CHECK! In abcz_sl0_source_del_bound:
# We need sum_{i=1}^{t-2} (B_i - B_{i-1}) / (f(i) + 1) <= sum ...
# Wait: (B_i - B_{i-1}) = f(i-1)!
# If f drops sharply (say f(i-1) = r and f(i) = 0), then f(i-1) / (f(i) + 1) = r! That breaks the 1-Lipschitz sum!
# HOWEVER: for ANY non-increasing f(t) <= r:
# Replace f(t) by its LOWER 1-Lipschitz-or-constant minorant?
# NO! Even simpler! Look at the FIRST t where f(t) drops, OR take ANY threshold h in [0, 1]:
# Let m(h) = max { u : g(u) >= h }!
# Then on [0, m(h)], g(u) >= h CONSTANT!
# Since a constant profile h IS 1-Lipschitz (0-Lipschitz!), our ABCZ + source-deletion theorem proves:
#   |B_u(a)| >= h * u * q * r     for ALL u <= min(0.5, m(h))!!
# EVEN BETTER: take the MAXIMUM 1-Lipschitz (slope <= 1, i.e. f(t-1) <= f(t) + 1 in integer units!) minorant f_tilde <= f!
# In continuous units (r ~ q, so slope 1 in integer units = slope q/r ~ 1 in continuous units):
#   g_tilde(u) = min_{0 <= s <= u} (g(s) + (u - s))? No, non-increasing AND 1-Lipschitz:
#   g_tilde(u) = max_{v >= u} (g(v) - (v - u))? Wait: if g_tilde <= g and g_tilde(u-1) - g_tilde(u) <= 1,
#   then g_tilde(u) = min_{v <= u} ... no, if g drops from 1 to 0 at u=0.5, then to keep g_tilde <= g
#   we need g_tilde(0.5) = 0, so g_tilde(u) <= 0.5 - u for u <= 0.5!
#   NO! We DON'T need g_tilde(0.5) = 0 to prove |B_{0.5}(a)| >= 0.5 * r!
#   Because to prove |B_T(a)| >= sum_{i<T} f(i), we ONLY evaluate f(i) for i < T (NOT at i = T!!)!
#   Wait: in abcz_sl0_source_del_bound, at step t < T, we only use f(0), ..., f(t-1), and f(t) only appears as min(d, f(t))!
#   So for ANY T <= 0.5, we ONLY need g_tilde(u) <= g(u) for u < T, AND g_tilde(u) - g_tilde(u') <= (u' - u) for 0 <= u < u' < T!
#   That is: g_tilde(u) = min_{u <= v < T} (g(v) + (v - u))!

def lip_minorant_integral(g_vals, T_idx, q_over_r=1.0):
    # g_vals has length M (u = i/M for i=0..M-1)
    # Maximize over 1-Lipschitz non-increasing g_tilde <= g on [0, T_idx)
    # Since g is non-increasing, the unique largest 1-Lipschitz minorant on [0, T_idx) is:
    # g_tilde[T_idx - 1] = g_vals[T_idx - 1]
    # g_tilde[i] = min(g_vals[i], g_tilde[i+1] + step)  going backwards!
    M = len(g_vals)
    step = q_over_r / M
    if T_idx == 0:
        return 0.0, []
    gt = [0.0] * T_idx
    gt[T_idx - 1] = g_vals[T_idx - 1]
    for i in range(T_idx - 2, -1, -1):
        gt[i] = min(g_vals[i], gt[i + 1] + step)
    return sum(gt) / M, gt

def best_abcz_bound_for_profile(g_vals, q_over_r=1.0):
    # Best lower bound on |B_u(a)| / (q*r) for all u in [0, 1] using ONLY ABCZ on 1-Lipschitz minorants up to T <= 0.5!
    # For each T <= M//2, we get |B_T(a)| >= lip_minorant_integral(g_vals, T)!
    M = len(g_vals)
    half = M // 2
    B = [0.0] * (M + 1)
    for T in range(1, half + 1):
        val, _ = lip_minorant_integral(g_vals, T, q_over_r)
        B[T] = max(B[T - 1], val)
    for T in range(half + 1, M + 1):
        B[T] = B[T - 1]
    return B

def two_free_bound_for_profile(g_vals, q_over_r=1.0, iters=6):
    # Given profile g_vals[0..M-1] on [0, 1), compute lower bound LB[u][t] on
    # |B^+_H(x, t/M)| / (q*r) for x at layer u/M!
    # Note: for x at layer u, its shifted profile is g_shifted[j] = g_vals[u + j]!
    M = len(g_vals)
    half = M // 2
    LB = [[0.0] * (M + 1) for _ in range(M + 1)]
    for u in range(M):
        shifted = g_vals[u:] + [0.0] * u
        B_u = best_abcz_bound_for_profile(shifted, q_over_r)
        for t in range(M + 1):
            LB[u][t] = B_u[min(t, M - u)]
    # Also include 2*rho <= q + 2! If g_vals[u] <= 0.5 * q_over_r, then FULL 1-Lipschitz minorant works up to t = M - u!
    for u in range(M):
        if g_vals[u] <= 0.5 * q_over_r:
            shifted = g_vals[u:] + [0.0] * u
            for t in range(1, M - u + 1):
                # Wait: graded_linear_of_two_rho_le needs f(t) = 0 for t >= q/2!
                # That holds ONLY if shifted[j] <= max(0, 0.5*q_over_r - j*q_over_r/M)!
                pass

    # Now bootstrap 2-free ball-sum: for W = B_T(a) starting at layer u0:
    for _ in range(iters):
        new_LB = [row[:] for row in LB]
        for u0 in range(M):
            for t in range(1, M - u0 + 1):
                # W = B^+_H(x0, t) for x0 at layer u0; vertices at dist d from x0 are at layer <= u0 + d
                f = [LB[u0 + d][min(half, t - d)] for d in range(t + 1)]
                # Enforce non-increasing lower envelope
                g_env = [0.0] * (t + 1)
                g_env[0] = f[0]
                for d in range(1, t + 1):
                    g_env[d] = min(g_env[d - 1], f[d])
                lhs = sum(LB[u0][d] * (g_env[d] - g_env[d + 1]) for d in range(t))
                N_lb = math.sqrt(2.0 * lhs)
                if N_lb > new_LB[u0][t]:
                    new_LB[u0][t] = N_lb
        LB = new_LB
    return LB[0][M], LB[0][half]

def ode_bound(g_vals, q_over_r=1.0):
    # b' = max(0, g(u) - b)  (in units of q*r, since b/(q) / r = b/(qr))
    M = len(g_vals)
    b = 0.0
    du = 1.0 / M
    for u in range(M):
        b += max(0.0, g_vals[u] - b) * du
    return b

M = 100
print("=== Comparing ODE vs ABCZ vs ABCZ+2-Free across ALL two-level multi-exit profiles (q=r) ===")
print("Profile: g(u) = 1 for u < m, g(u) = v for u >= m, with m + (1-m)*v = 0.5")
print(f"{'m':>5s} {'v':>5s} | {'ODE(CH)':>8s} | {'ABCZ':>8s} | {'ABCZ+2F':>8s} | {'max(ODE,2F)':>11s}")
worst_2f = 1.0
worst_comb = 1.0
for mi in range(0, 51, 5):
    m = mi / 100.0
    v = (0.5 - m) / (1.0 - m) if m < 1.0 else 0.0
    g_vals = [1.0 if i < mi else v for i in range(M)]
    o = ode_bound(g_vals)
    b_full, b_half = two_free_bound_for_profile(g_vals, 1.0, iters=5)
    comb = max(o, b_full)
    worst_2f = min(worst_2f, b_full)
    worst_comb = min(worst_comb, comb)
    print(f"{m:5.2f} {v:5.2f} | {o:8.4f} | {b_half:8.4f} | {b_full:8.4f} | {comb:11.4f}")

# Also test linear profile g(u) = 1 - u
g_lin = [1.0 - (i + 0.5) / M for i in range(M)]
o_lin = ode_bound(g_lin)
bf_lin, bh_lin = two_free_bound_for_profile(g_lin, 1.0, iters=5)
print(f"{'lin':>5s} {'1-u':>5s} | {o_lin:8.4f} | {bh_lin:8.4f} | {bf_lin:8.4f} | {max(o_lin, bf_lin):11.4f}")
print(f"\nWORST two-level profile: ABCZ+2F = {worst_2f:.4f} q*r | max(ODE, ABCZ+2F) = {worst_comb:.4f} q*r")
print("Compare against open strip band range: K(q,q)/q = 0.2500 up to 0.5000!!")
