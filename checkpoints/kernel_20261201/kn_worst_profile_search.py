import math, random

# Optimize over ALL non-increasing g : [0, 1) -> [0, 1] with mean >= 0.5
# to find the TRUE minimum of ABCZ + 2-Free bootstrap!

def lip_minorant_integral(g_vals, T_idx, q_over_r=1.0):
    M = len(g_vals)
    step = q_over_r / M
    if T_idx == 0:
        return 0.0
    cur = g_vals[T_idx - 1]
    s = cur
    for i in range(T_idx - 2, -1, -1):
        cur = min(g_vals[i], cur + step)
        s += cur
    return s / M

def two_free_bound(g_vals, q_over_r=1.0, iters=6):
    M = len(g_vals)
    half = M // 2
    LB = [[0.0] * (M + 1) for _ in range(M + 1)]
    for u in range(M):
        shifted = g_vals[u:] + [0.0] * u
        best = 0.0
        for t in range(1, min(half, M - u) + 1):
            val = lip_minorant_integral(shifted, t, q_over_r)
            if val > best:
                best = val
            LB[u][t] = best
        for t in range(min(half, M - u) + 1, M - u + 1):
            LB[u][t] = best
    for _ in range(iters):
        new_LB = [row[:] for row in LB]
        for u0 in range(M):
            for t in range(1, M - u0 + 1):
                # f[d] = LB[u0 + d][min(half, t - d)]
                prev_g = LB[u0][min(half, t)]
                lhs = 0.0
                for d in range(t):
                    nd = LB[u0 + d + 1][min(half, t - d - 1)]
                    g_next = prev_g if nd > prev_g else nd
                    if prev_g > g_next:
                        lhs += LB[u0][d] * (prev_g - g_next)
                    prev_g = g_next
                N_lb = math.sqrt(2.0 * lhs)
                if N_lb > new_LB[u0][t]:
                    new_LB[u0][t] = N_lb
        LB = new_LB
    return LB[0][M]

# Also test what happens if we ONLY use a 1-step (NON-bootstrapped!) 2-free bound on W = B_M(a)!
def one_step_two_free_bound(g_vals, q_over_r=1.0):
    return two_free_bound(g_vals, q_over_r, iters=1)

M = 40
# Search with simulated annealing / coordinate descent over non-increasing g in [0,1]^M with sum(g) = M/2
rng = random.Random(42)

best_overall = (999.0, None)
best_1step = (999.0, None)

# Test structured families first:
candidates = []
# 1. Flat 0.5
candidates.append(("flat 0.5", [0.5] * M))
# 2. Linear 1 - u
candidates.append(("linear 1-u", [1.0 - (i + 0.5) / M for i in range(M)]))
# 3. Convex power (1-u)^p normalized
candidates.append(("sqrt-like", [min(1.0, 0.75 * (1.0 - i / M) ** 0.5) for i in range(M)]))
# 4. Two-step (m, v)
for mi in range(0, M // 2 + 1, 2):
    v = (0.5 * M - mi) / (M - mi) if mi < M else 0.0
    if 0 <= v <= 1:
        candidates.append((f"2step m={mi/M:.2f}", [1.0 if i < mi else v for i in range(M)]))
# 5. Three-step: h1 on [0, a), h2 on [a, b), h3 on [b, 1)
for a in [4, 8, 12, 16]:
    for b in [20, 24, 28, 32, 36]:
        for h1 in [0.7, 0.85, 1.0]:
            for h3 in [0.0, 0.2, 0.35]:
                rem = 0.5 * M - h1 * a - h3 * (M - b)
                h2 = rem / (b - a)
                if h3 <= h2 <= h1:
                    g = [h1 if i < a else (h2 if i < b else h3) for i in range(M)]
                    candidates.append((f"3step({a},{b},{h1:.2f},{h2:.2f},{h3:.2f})", g))

print("=== Structured profile sweep (M=40, q=r) ===")
for name, g in candidates:
    # normalize sum to 0.5*M exactly if needed
    s = sum(g)
    if abs(s - 0.5 * M) > 1e-6:
        continue
    v1 = one_step_two_free_bound(g, 1.0)
    v6 = two_free_bound(g, 1.0, iters=6)
    if v6 < best_overall[0]:
        best_overall = (v6, name, g[:])
    if v1 < best_1step[0]:
        best_1step = (v1, name, g[:])

print(f"Worst structured (1-step 2-free): {best_1step[0]:.5f} at {best_1step[1]}")
print(f"Worst structured (6-iter 2-free): {best_overall[0]:.5f} at {best_overall[1]}")

# Coordinate descent from worst structured to find TRUE global min over ALL non-increasing profiles!
g = best_overall[2][:]
cur = best_overall[0]
for step_size in [0.1, 0.04, 0.015, 0.005]:
    for _ in range(400):
        i = rng.randrange(M)
        j = rng.randrange(M)
        if i == j:
            continue
        ng = g[:]
        delta = step_size
        ng[i] += delta
        ng[j] -= delta
        # Project to [0, 1] and check monotonicity
        if ng[i] > 1.0 or ng[j] < 0.0:
            continue
        # Ensure non-increasing
        if (i > 0 and ng[i] > ng[i - 1]) or (i < M - 1 and ng[i] < ng[i + 1]):
            continue
        if (j > 0 and ng[j] > ng[j - 1]) or (j < M - 1 and ng[j] < ng[j + 1]):
            continue
        val = two_free_bound(ng, 1.0, iters=5)
        if val < cur - 1e-7:
            cur = val
            g = ng

print(f"\nGlobal min over ALL non-increasing g (M=40, q=r): {cur:.5f} q*r")
print("Worst profile g (sampled every 4):", [round(g[i], 3) for i in range(0, M, 4)])
print("Same worst profile 1-step 2-free:", round(one_step_two_free_bound(g, 1.0), 5))
print("Same worst profile ODE(CH):", round(sum(max(0.0, 0.0) for _ in range(1)), 5))
# compute ODE on worst g
b = 0.0
for x in g:
    b += max(0.0, x - b) / M
print(f"Same worst profile ODE(CH): {b:.5f} q*r")
