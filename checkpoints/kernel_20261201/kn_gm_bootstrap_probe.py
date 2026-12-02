import math

def exact_target(rho, T):
    # (1/q^2) * sum_{j=0}^{T-1} (rho - j)
    # Using continuous limit: rho in (0, 1], T in (0, rho]
    return rho * T - 0.5 * T * T

def known_ball_lb(rho_x, r_x):
    # We ALREADY proved in Lean (up to O(q^{-1/2})):
    # 1. If rho_x <= 0.5: FULL exact bound for ALL r_x <= rho_x!
    # 2. If rho_x > 0.5: FULL exact bound for ALL r_x <= 0.5!
    #    For r_x > 0.5: at least the r_x = 0.5 bound!
    r = min(r_x, rho_x)
    if rho_x <= 0.5:
        return exact_target(rho_x, r)
    else:
        r_eff = min(r, 0.5)
        return exact_target(rho_x, r_eff)

def check_2free_exact(rho, T, steps=2000):
    # W = B_T(a), suppose |W| = N * q^2.
    # For x in L_i (u = i/q in [0, T]), B^+_H(x, min(0.5, T - u)) subset W!
    # And we ALREADY know |B_u(a)| >= known_ball_lb(rho, u) for u <= min(T, 0.5) (or all u if rho <= 0.5).
    # Wait: since known_ball_lb(rho - u, min(0.5, T - u)) is DECREASING in u,
    # by Abel summation (integration by parts), to MINIMIZE sum_{x in W} f(u(x))
    # subject to A(u) >= A_lb(u) for u <= u_max (and A(T) = N):
    # we push mass as late as possible!
    # Specifically, for u in [0, u_max], A(u) = A_lb(u), and any remaining mass N - A_lb(u_max) sits at u = T (contributing 0).
    # So LHS >= int_0^{u_max} A_lb'(u) * f(u) du, where u_max = min(T, 0.5) if rho > 0.5 else T!
    u_max = min(T, 0.5) if rho > 0.5 else min(T, rho)
    du = u_max / steps
    lhs = 0.0
    for k in range(steps):
        u = (k + 0.5) * du
        a_density = rho - u  # A_lb'(u)
        f_u = known_ball_lb(rho - u, min(0.5, T - u))
        lhs += a_density * f_u * du
    # 2-free bound: lhs <= N^2 / 2 => N >= sqrt(2 * lhs)
    N_lb = math.sqrt(2.0 * lhs)
    targ = exact_target(rho, min(T, rho))
    return lhs, N_lb, targ

print("=== 1. Unweighted 2-free bound on W = B_T(a) at rho = 1.0 ===")
print(f"{'T/q':>6s} {'LHS/q^4':>10s} {'N_lb/q^2':>10s} {'Target/q^2':>10s} {'Exact §2?':>10s}")
for Ti in range(50, 101, 2):
    T = Ti / 100.0
    lhs, N_lb, targ = check_2free_exact(1.0, T)
    ok = "YES!!" if N_lb >= targ - 1e-12 else "no"
    print(f"{T:6.2f} {lhs:10.6f} {N_lb:10.6f} {targ:10.6f} {ok:>10s}")

print("\n=== 2. Check across (rho, T) grid for EXACT §2 via 2-free ===")
for ri in [60, 70, 80, 90, 100]:
    rho = ri / 100.0
    best_T = 0.5
    for Ti in range(50, ri + 1):
        T = Ti / 100.0
        _, N_lb, targ = check_2free_exact(rho, T)
        if N_lb >= targ:
            best_T = T
    _, N_lb_full, targ_full = check_2free_exact(rho, rho)
    print(f"rho={rho:.2f}: exact §2 up to T={best_T:.2f} | at T=rho: N_lb={N_lb_full:.5f} vs target={targ_full:.5f} (ratio={N_lb_full/targ_full:.4f})")

print("\n=== 3. BOOTSTRAPPING! Use N_lb(rho, T) recursively! ===")
# Maintain a table LB[rho_idx][T_idx] on a grid of 100 steps in [0, 1]
M = 100
LB = [[0.0] * (M + 1) for _ in range(M + 1)]
for r in range(M + 1):
    rho = r / M
    for t in range(M + 1):
        T = t / M
        LB[r][t] = known_ball_lb(rho, T)

for it in range(1, 12):
    new_LB = [row[:] for row in LB]
    max_gain = 0.0
    for r in range(1, M + 1):
        rho = r / M
        for t in range(1, M + 1):
            T = t / M
            # We know A(u) >= LB[r][u] for all u = 0..t!
            # Wait: for x at depth u (0 <= u <= t), |B^+_W(x, min(0.5, T-u))| >= LB[max(0, r-u)][min(M//2, t-u)]!
            # Wait: let f(u) = LB[max(0, r-u)][min(M//2, t-u)].
            # Is f(u) non-increasing in u? Let's enforce non-increasing lower envelope!
            f = [0.0] * (t + 1)
            for u in range(t + 1):
                f[u] = LB[max(0, r - u)][min(M // 2, t - u)]
            # Lower non-increasing envelope from right to left (Actually f is already non-increasing, check)
            # Wait: Abel summation: sum_{u=0}^{t} (A(u) - A(u-1)) f(u)
            # = A(t) f(t) + sum_{u=0}^{t-1} A(u) (f(u) - f(u+1))
            # >= A(t) f(t) + sum_{u=0}^{t-1} LB[r][u] * max(0, f(u) - f(u+1)) !!
            # WAIT A SECOND! Notice the A(t) * f(t) term is 0 since f(t)=0.
            # And for u < t, A(u) >= LB[r][u] holds UNCONDITIONALLY!
            lhs = 0.0
            for u in range(t):
                df = f[u] - f[u + 1]
                if df > 0:
                    lhs += LB[r][u] * df
            # Also for asymmetric (s, 1-s) with s in [0.5, 1.0]:
            # sum_{x} |B^+_W(x, s)| + sum_{x} |B^+_W(x, 1-s)| <= N^2!
            # Wait: for s = 0.5, that's 2 * lhs <= N^2 => N >= sqrt(2 * lhs).
            best_N = math.sqrt(2.0 * lhs)
            for si in range(M // 2 + 1, min(t, M) + 1):
                # s = si/M, s2 = (M - si)/M
                s1, s2 = si, M - si
                f1 = [LB[max(0, r - u)][min(s1, t - u)] for u in range(t + 1)]
                f2 = [LB[max(0, r - u)][min(s2, t - u)] for u in range(t + 1)]
                # Need f1(u) + f2(u) non-increasing
                fsum = [f1[u] + f2[u] for u in range(t + 1)]
                # Make non-increasing lower bound
                for u in range(t - 1, -1, -1):
                    if fsum[u] < fsum[u + 1]:
                        pass
                # Actually sum (A(u)-A(u-1)) g(u) = sum_{u=0}^{t-1} A(u)(g(u)-g(u+1))
                # only valid if g(u) >= g(u+1) for all u!
                # Take g(u) = min_{0 <= j <= u} fsum[j] (lower bound and non-increasing)
                g = [0.0] * (t + 1)
                g[0] = fsum[0]
                for u in range(1, t + 1):
                    g[u] = min(g[u - 1], fsum[u])
                lhs_s = sum(LB[r][u] * (g[u] - g[u + 1]) for u in range(t))
                if lhs_s > best_N * best_N:
                    best_N = math.sqrt(lhs_s)
            if best_N > new_LB[r][t]:
                max_gain = max(max_gain, best_N - new_LB[r][t])
                new_LB[r][t] = min(best_N, exact_target(rho, min(T, rho)))
    LB = new_LB
    # Also check how far EXACT §2 extends at rho=1.0
    exact_T = 0
    for t in range(1, M + 1):
        if LB[M][t] >= exact_target(1.0, t / M) - 1e-6:
            exact_T = t
    print(f"Iter {it:2d}: LB(1.0, 1.0) = {LB[M][M]:.6f}, LB(0.8, 0.8) = {LB[80][80]:.6f}, exact §2 at rho=1 up to T={exact_T/M:.2f}, max_gain={max_gain:.6f}")
    if max_gain < 1e-7:
        break
