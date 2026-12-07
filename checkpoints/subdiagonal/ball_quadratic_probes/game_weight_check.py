"""Game-weight form on D = C_4[C_4, C_4, K_1, K_1] at q = 3 (10 vertices)."""
import numpy as np
from scipy.optimize import linprog
from fractions import Fraction as F

mods = [4, 4, 1, 1]
V = [(u, i) for u in range(4) for i in range(mods[u])]
idx = {v: k for k, v in enumerate(V)}; n = len(V)
A = np.zeros((n, n), dtype=int)
for (u, i) in V:
    for (v, j) in V:
        if v == (u + 1) % 4: A[idx[u, i], idx[v, j]] = 1
        if v == u and mods[u] == 4 and j == (i + 1) % 4: A[idx[u, i], idx[v, j]] = 1
def reach(k):
    R = A.copy(); P = A.copy()
    for _ in range(k - 1):
        P = ((P @ A) > 0).astype(int); R = ((R + P) > 0).astype(int)
    return R
assert not np.diag(reach(3)).any(), "not 3-free"
M = reach(1) + reach(2)
# game: max t s.t. w(N+(x)) >= t for all x, w in simplex
c = np.zeros(n + 1); c[-1] = -1
Aub = np.hstack([-A, np.ones((n, 1))]); bub = np.zeros(n)
Aeq = np.hstack([np.ones((1, n)), np.zeros((1, 1))]); beq = [1]
res = linprog(c, A_ub=Aub, b_ub=bub, A_eq=Aeq, b_eq=beq, bounds=[(0, None)] * n + [(None, None)])
rho = -res.fun; w = res.x[:n]
print("rho =", rho, " 1/3.5625 =", 1 / 3.5625)
# uniqueness of the optimal strategy: range of each coordinate on the optimal face
lo, hi = [], []
Aub2 = np.hstack([-A, np.zeros((n, 1))]); bub2 = -rho * np.ones(n) + 1e-10
for k in range(n):
    e = np.zeros(n + 1); e[k] = 1
    r1 = linprog(e, A_ub=Aub2, b_ub=bub2, A_eq=Aeq, b_eq=beq, bounds=[(0, None)] * n + [(0, 0)])
    r2 = linprog(-e, A_ub=Aub2, b_ub=bub2, A_eq=Aeq, b_eq=beq, bounds=[(0, None)] * n + [(0, 0)])
    lo.append(r1.fun); hi.append(-r2.fun)
print("max coordinate range on optimal face:", max(h - l for h, l in zip(hi, lo)))
print("w =", np.round(w, 6))
val = w @ M @ w
print("w^T (A<=1 + A<=2) w =", val, "  q*rho =", 3 * rho, "  difference =", val - 3 * rho)
# exact rationals
r = F(16, 57); s = [r, r * F(3, 4), r * F(13, 16), r]
lam = [F(3, 4), F(3, 4), 0, 0]
exact = 1 - sum(si * si * (1 - li) for si, li in zip(s, lam))
print("exact value", exact, "=", float(exact), " q*rho", 3 * r, "=", float(3 * r), " gap", exact - 3 * r)
# Lagrangian optimum for comparison
psi = np.ones(n) / n
print("uniform value", psi @ M @ psi, " (pair-tight: 0.9)")
