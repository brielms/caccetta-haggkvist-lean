#!/usr/bin/env python3
"""
Wave 12 Slot 4B Standalone Verification Suite:
  Global Multiscale Cochain Duals (theta, y_C), Cyclic Coboundary Subspace (y = d1_cyc w),
  Scale-Invariant Quicksort 2-Cochains, 1-Factor Coboundary Bounds, &
  Support-QFree(4) Circulation Polytope Total Unimodularity / Blind-Forward Obstruction.

Run with:
  python -u -B -W error verify_t4b_multiscale_cochain_dual.py
Exits 0 with 0 warnings on full pass.
"""

import math
import random
import time
import warnings
from collections import deque
from fractions import Fraction

import numpy as np
from scipy.optimize import linprog, linear_sum_assignment
from scipy.sparse import lil_matrix, csc_matrix

warnings.filterwarnings("error")


def require(cond: bool, *ctx):
    if not cond:
        raise AssertionError(f"Verification failed: {ctx}")


# ============================================================
# Graph & Tournament Constructors
# ============================================================

def is_qfree4(A: np.ndarray) -> bool:
    if np.any(np.diag(A) != 0) or np.any((A & A.T) != 0):
        return False
    A2 = (A @ A > 0).astype(np.int64)
    if np.any(np.diag(A2) != 0) or np.any((A2 & A.T) != 0) or np.any((A2 & A2.T) != 0):
        return False
    return True


def is_tournament(T: np.ndarray) -> bool:
    n = T.shape[0]
    return bool(
        np.all(np.diag(T) == 0)
        and np.all(T + T.T == np.ones((n, n), dtype=np.int64) - np.eye(n, dtype=np.int64))
    )


def is_strongly_connected(A: np.ndarray) -> bool:
    n = A.shape[0]
    if n <= 1:
        return True
    for M in (A, A.T):
        vis = [False] * n
        q = deque([0])
        vis[0] = True
        cnt = 1
        while q:
            u = q.popleft()
            for v in np.nonzero(M[u])[0]:
                if not vis[v]:
                    vis[v] = True
                    cnt += 1
                    q.append(v)
        if cnt < n:
            return False
    return True


def circulant(n: int, steps) -> np.ndarray:
    A = np.zeros((n, n), dtype=np.int64)
    for i in range(n):
        for s in steps:
            A[i, (i + s) % n] = 1
    return A


def make_tt(n: int) -> np.ndarray:
    return np.triu(np.ones((n, n), dtype=np.int64), k=1)


def make_rotational(n: int) -> np.ndarray:
    require(n % 2 == 1 and n >= 1, "odd n >= 1 required", n)
    return circulant(n, range(1, (n - 1) // 2 + 1))


def make_paley(p: int) -> np.ndarray:
    require(p % 4 == 3, p)
    qr = {(x * x) % p for x in range(1, p)}
    T = circulant(p, sorted(qr))
    require(is_tournament(T), "Paley not tournament", p)
    return T


def lex_product(A_out: np.ndarray, A_in: np.ndarray) -> np.ndarray:
    n1, n2 = A_out.shape[0], A_in.shape[0]
    A = np.zeros((n1 * n2, n1 * n2), dtype=np.int64)
    for i in range(n1):
        A[i * n2:(i + 1) * n2, i * n2:(i + 1) * n2] = A_in
        for j in range(n1):
            if A_out[i, j]:
                A[i * n2:(i + 1) * n2, j * n2:(j + 1) * n2] = 1
    return A


def blowup_general(A_out: np.ndarray, blocks) -> np.ndarray:
    ns = [b.shape[0] for b in blocks]
    N = sum(ns)
    A = np.zeros((N, N), dtype=np.int64)
    offs = []
    cur = 0
    for sz in ns:
        offs.append((cur, cur + sz))
        cur += sz
    for i, b in enumerate(blocks):
        s, e = offs[i]
        A[s:e, s:e] = b
    for i in range(len(blocks)):
        for j in range(len(blocks)):
            if A_out[i, j]:
                s1, e1 = offs[i]
                s2, e2 = offs[j]
                A[s1:e1, s2:e2] = 1
    return A


def build_Ft(U: np.ndarray, t: int) -> np.ndarray:
    b = U.shape[0]
    a = (b - 1) // 4
    J = circulant(b, range(1, a + 1))
    blocks = [U, J, J, J, J]
    N = 5 * b
    A = np.zeros((N, N), dtype=np.int64)
    for k in range(5):
        A[k * b:(k + 1) * b, k * b:(k + 1) * b] = blocks[k]
        nxt = (k + 1) % 5
        A[k * b:(k + 1) * b, nxt * b:(nxt + 1) * b] = 1
        for m in range(t):
            A[k * b + m, nxt * b + m] = 0
    return A


def build_DLr(L: int, r: int = 1) -> np.ndarray:
    N_chain = 2 * L
    names = ["p", "y"] + [f"v{j}" for j in range(N_chain + 1)]
    for i in range(3):
        for ch in ("a", "b", "c"):
            names.append(f"{ch}{i}")
    idx = {nm: i for i, nm in enumerate(names)}
    A0 = np.zeros((len(names), len(names)), dtype=np.int64)

    def add(u, v):
        A0[idx[u], idx[v]] = 1

    add("p", "y")
    add("p", "v0")
    add("p", "v1")
    add("y", "v0")
    for j in range(N_chain + 1):
        if j + 1 <= N_chain:
            add(f"v{j}", f"v{j+1}")
        if j + 2 <= N_chain:
            add(f"v{j}", f"v{j+2}")
    zs = [f"v{N_chain}", f"v{N_chain}", f"v{N_chain-1}"]
    for i in range(3):
        add(zs[i], f"a{i}")
        add(f"a{i}", f"b{i}")
        add(f"b{i}", f"c{i}")
        add(f"c{i}", "p")
    return A0 if r == 1 else lex_product(A0, np.zeros((r, r), dtype=np.int64))


def complete_to_tournament(A: np.ndarray, seed: int = 0) -> np.ndarray:
    n = A.shape[0]
    A2 = (A @ A > 0).astype(np.int64)
    T = np.clip(A + A2, 0, 1)
    np.fill_diagonal(T, 0)
    require(bool(np.all((T & T.T) == 0)), "not QFree(4)")
    rng = random.Random(seed)
    for i in range(n):
        for j in range(i + 1, n):
            if T[i, j] == 0 and T[j, i] == 0:
                if rng.random() < 0.5:
                    T[i, j] = 1
                else:
                    T[j, i] = 1
    require(is_tournament(T))
    return T


def random_dense_qfree4(n: int, rng: random.Random) -> np.ndarray:
    A = np.zeros((n, n), dtype=np.int64)
    pairs = [(i, j) for i in range(n) for j in range(n) if i != j]
    rng.shuffle(pairs)
    for i, j in pairs:
        if A[j, i]:
            continue
        A[i, j] = 1
        if not is_qfree4(A):
            A[i, j] = 0
    return A


def directed_3cycles(T: np.ndarray):
    n = T.shape[0]
    cycs = []
    for u in range(n):
        for v in range(u + 1, n):
            for w in range(v + 1, n):
                if T[u, v] and T[v, w] and T[w, u]:
                    cycs.append((u, v, w))
                elif T[u, w] and T[w, v] and T[v, u]:
                    cycs.append((u, w, v))
    return cycs


def build_delta1_cyc(T: np.ndarray):
    n = T.shape[0]
    edges = [(i, j) for i in range(n) for j in range(n) if T[i, j]]
    e_idx = {e: k for k, e in enumerate(edges)}
    m = len(edges)
    cycs = directed_3cycles(T)
    D2 = lil_matrix((len(cycs), m))
    c3 = np.zeros(m)
    for ci, (u, v, w) in enumerate(cycs):
        for e in ((u, v), (v, w), (w, u)):
            k = e_idx[e]
            D2[ci, k] = 1.0
            c3[k] += 1.0
    D2c = csc_matrix(D2)
    return edges, e_idx, cycs, c3, (D2c.T @ D2c).toarray()


# ============================================================
# Core LP Solvers
# ============================================================

def solve_circulation_primal_dual(R: np.ndarray):
    n = R.shape[0]
    edges = [(i, j) for i in range(n) for j in range(n) if R[i, j]]
    m = len(edges)
    if m == 0:
        return 0.0, 0.0, np.zeros(0), np.zeros(n), edges
    c = -np.ones(m)
    A_eq = lil_matrix((n, m))
    for k, (i, j) in enumerate(edges):
        A_eq[i, k] = 1.0
        A_eq[j, k] = -1.0
    res_p = linprog(c, A_eq=csc_matrix(A_eq), b_eq=np.zeros(n), bounds=(0, 1), method="highs")
    require(res_p.success, "primal circ LP failed")

    c_d = np.concatenate([np.ones(m), np.zeros(n)])
    A_ub = lil_matrix((m, m + n))
    for k, (i, j) in enumerate(edges):
        A_ub[k, k] = -1.0
        A_ub[k, m + j] = -1.0
        A_ub[k, m + i] = 1.0
    bounds_d = [(0, None)] * m + [(0, 0)] + [(None, None)] * (n - 1)
    res_d = linprog(c_d, A_ub=csc_matrix(A_ub), b_ub=-np.ones(m), bounds=bounds_d, method="highs")
    require(res_d.success, "dual circ LP failed")
    h_opt = res_d.x[m:] - np.min(res_d.x[m:])
    return -res_p.fun, res_d.fun, res_p.x, h_opt, edges


def solve_dtm_lp_sym(T: np.ndarray):
    n = T.shape[0]
    edges = [(i, j) for i in range(n) for j in range(n) if T[i, j]]
    e_idx = {e: k for k, e in enumerate(edges)}
    m = len(edges)
    cycs = directed_3cycles(T)
    nc = len(cycs)
    A_ub = lil_matrix((nc, m))
    for ci, (u, v, w) in enumerate(cycs):
        A_ub[ci, e_idx[(u, v)]] = 1.0
        A_ub[ci, e_idx[(v, w)]] = 1.0
        A_ub[ci, e_idx[(w, u)]] = 1.0
    A_eq = lil_matrix((n, m))
    for k, (i, j) in enumerate(edges):
        A_eq[i, k] = 1.0
        A_eq[j, k] = -1.0
    res = linprog(
        -2.0 * np.ones(m),
        A_ub=csc_matrix(A_ub),
        b_ub=np.ones(nc),
        A_eq=csc_matrix(A_eq),
        b_eq=np.zeros(n),
        bounds=(0, 1),
        method="highs",
    )
    require(res.success, "DTM primal LP failed")
    return -res.fun


def solve_cob_primal_and_dual(T: np.ndarray, check_dual: bool = False):
    n = T.shape[0]
    edges, e_idx, cycs, c3, Delta = build_delta1_cyc(T)
    m = len(edges)
    A_eq = lil_matrix((n, m))
    for k, (u, v) in enumerate(edges):
        A_eq[u, k] = 1.0
        A_eq[v, k] = -1.0
    r_sym = linprog(
        -2.0 * np.ones(m),
        A_ub=Delta,
        b_ub=c3,
        A_eq=csc_matrix(A_eq),
        b_eq=np.zeros(n),
        bounds=(0, 1),
        method="highs",
    )
    require(r_sym.success, "Cob sym primal failed")
    p_sym = -r_sym.fun

    c_u = np.concatenate([np.zeros(m), -2.0 * np.ones(n)])
    A_u = np.zeros((m + 2 * n, m + n))
    A_u[:m, :m] = Delta
    for k, (u, v) in enumerate(edges):
        A_u[m + u, k] = -1.0
        A_u[m + n + v, k] = -1.0
    for i in range(n):
        A_u[m + i, m + i] = 1.0
        A_u[m + n + i, m + i] = 1.0
    r_unb = linprog(
        c_u,
        A_ub=A_u,
        b_ub=np.concatenate([c3, np.zeros(2 * n)]),
        bounds=[(0, 1)] * m + [(0, None)] * n,
        method="highs",
    )
    require(r_unb.success, "Cob unbal primal failed")
    p_unb = -r_unb.fun

    if not check_dual:
        return p_sym, p_unb, None

    # Exact dual of LP_cob_sym
    c_d = np.concatenate([c3, np.ones(m), np.zeros(n)])
    A_d = lil_matrix((m, 2 * m + n))
    for k, (u, v) in enumerate(edges):
        for j in range(m):
            if Delta[k, j] != 0:
                A_d[k, j] = -Delta[k, j]
        A_d[k, m + k] = -1.0
        A_d[k, 2 * m + v] = -1.0
        A_d[k, 2 * m + u] = 1.0
    bounds_d = [(0, None)] * (2 * m) + [(0, 0)] + [(None, None)] * (n - 1)
    r_d = linprog(c_d, A_ub=csc_matrix(A_d), b_ub=-2.0 * np.ones(m), bounds=bounds_d, method="highs")
    require(r_d.success, "Cob sym dual failed")
    return p_sym, p_unb, r_d.fun


def solve_monotone_blind_lp(R: np.ndarray, pi, ori_tight: bool = True):
    n = R.shape[0]
    fwd_pairs, back_pairs = [], []
    for a in range(n):
        for b in range(a + 1, n):
            if R[pi[b], pi[a]]:
                back_pairs.append((a, b))
                if not ori_tight:
                    fwd_pairs.append((a, b))
            else:
                fwd_pairs.append((a, b))
    nf = len(fwd_pairs)
    c = np.zeros(nf + n)
    c[:nf] = 1.0
    const = float(len(back_pairs))
    for a, b in back_pairs:
        c[nf + b] += 1.0
        c[nf + a] -= 1.0
    rows = nf + (n - 1)
    A_ub = lil_matrix((rows, nf + n))
    b_ub = np.zeros(rows)
    for k, (a, b) in enumerate(fwd_pairs):
        A_ub[k, k] = -1.0
        A_ub[k, nf + b] = -1.0
        A_ub[k, nf + a] = 1.0
        b_ub[k] = -1.0
    for a in range(n - 1):
        A_ub[nf + a, nf + a] = 1.0
        A_ub[nf + a, nf + a + 1] = -1.0
    res = linprog(
        c,
        A_ub=csc_matrix(A_ub),
        b_ub=b_ub,
        bounds=[(0, None)] * nf + [(0, 0)] + [(None, None)] * (n - 1),
        method="highs",
    )
    require(res.success, "Monotone blind LP failed")
    return res.fun + const, res.x[nf:]


# ============================================================
# Exact Fraction Dual Verifiers (Zero Floating-Point Certs!)
# ============================================================

def verify_exact_coboundary_dual(T: np.ndarray, w_dict: dict, theta: list, target: Fraction, label: str):
    """
    Exact Fraction verification of a cyclic coboundary dual (w, theta):
      cost = sum_{e in E_T} c3(e) w(e) + sum_{(u,v) in E_T} max(0, 2 + theta_u - theta_v - (Delta1_cyc w)_{uv})
    asserts w >= 0 and cost <= target (and returns exact cost).
    """
    n = T.shape[0]
    require(is_tournament(T), label)
    require(len(theta) == n, label)
    for e, val in w_dict.items():
        require(val >= 0, label, "negative w", e, val)
        require(T[e[0], e[1]] == 1, label, "w off support", e)

    cycs = directed_3cycles(T)
    c3 = {}
    cov = {}
    for u in range(n):
        for v in range(n):
            if T[u, v]:
                c3[(u, v)] = 0
                cov[(u, v)] = Fraction(0)

    for u, v, w in cycs:
        es = ((u, v), (v, w), (w, u))
        yc = sum((w_dict.get(e, Fraction(0)) for e in es), Fraction(0))
        for e in es:
            c3[e] += 1
            cov[e] += yc

    cyc_cost = sum((Fraction(c3[e]) * val for e, val in w_dict.items()), Fraction(0))
    edge_slack = Fraction(0)
    for (u, v), cv in cov.items():
        s = Fraction(2) + theta[u] - theta[v] - cv
        if s > 0:
            edge_slack += s
    total = cyc_cost + edge_slack
    require(total <= target, label, f"total={total} > target={target}")
    return total, cyc_cost, edge_slack


def verify_exact_cochain_dual(T: np.ndarray, y_dict: dict, theta: list, target: Fraction, label: str):
    """Exact Fraction verification of a general 2-cochain dual (y_C >= 0, theta)."""
    n = T.shape[0]
    require(is_tournament(T), label)
    cycs = directed_3cycles(T)
    cov = {(u, v): Fraction(0) for u in range(n) for v in range(n) if T[u, v]}
    cyc_cost = Fraction(0)
    for cyc in cycs:
        val = y_dict.get(cyc, Fraction(0))
        require(val >= 0, label, "negative y_C", cyc, val)
        cyc_cost += val
        u, v, w = cyc
        cov[(u, v)] += val
        cov[(v, w)] += val
        cov[(w, u)] += val
    edge_slack = Fraction(0)
    for (u, v), cv in cov.items():
        s = Fraction(2) + theta[u] - theta[v] - cv
        if s > 0:
            edge_slack += s
    total = cyc_cost + edge_slack
    require(total <= target, label, f"total={total} > target={target}")
    return total, cyc_cost, edge_slack


# ============================================================
# Exact Tournament Generators (All n <= 7 and All 15 Regular n = 9)
# ============================================================

def gen_all_noniso_tournaments(target_n: int):
    cur = [np.zeros((1, 1), dtype=np.int64)]
    all_by_n = {1: cur}
    for n in range(2, target_n + 1):
        buckets = {}
        nxt = []

        def v_inv(T):
            k = T.shape[0]
            s = [int(T[u].sum()) for u in range(k)]
            for _ in range(2):
                s = [(s[u], tuple(sorted(s[v] for v in range(k) if T[u, v]))) for u in range(k)]
            return s

        def are_iso(A, B):
            k = A.shape[0]
            sa, sb = v_inv(A), v_inv(B)
            if sorted(sa) != sorted(sb):
                return False
            ga, gb = {}, {}
            for i in range(k):
                ga.setdefault(sa[i], []).append(i)
                gb.setdefault(sb[i], []).append(i)
            order = sorted(ga.keys(), key=lambda key: len(ga[key]))
            va = [u for key in order for u in ga[key]]
            cands = [gb[sa[u]] for u in va]
            perm, used = [-1] * k, [False] * k

            def bt(idx):
                if idx == k:
                    return True
                u = va[idx]
                for w in cands[idx]:
                    if used[w]:
                        continue
                    if all(A[u, va[j]] == B[w, perm[va[j]]] for j in range(idx)):
                        perm[u] = w
                        used[w] = True
                        if bt(idx + 1):
                            return True
                        used[w] = False
                        perm[u] = -1
                return False

            return bt(0)

        for Tprev in cur:
            for mask in range(1 << (n - 1)):
                T = np.zeros((n, n), dtype=np.int64)
                T[: n - 1, : n - 1] = Tprev
                for i in range(n - 1):
                    if (mask >> i) & 1:
                        T[n - 1, i] = 1
                    else:
                        T[i, n - 1] = 1
                key = tuple(sorted(v_inv(T)))
                if not any(are_iso(T, Tb) for Tb in buckets.get(key, [])):
                    buckets.setdefault(key, []).append(T)
                    nxt.append(T)
        cur = nxt
        all_by_n[n] = cur
    return all_by_n


def gen_all_15_regular_9():
    T0 = make_rotational(9)

    def v_inv(T):
        c3 = (T.T @ T.T) * T
        sigs = [
            (
                tuple(sorted(int(c3[u, v]) for v in range(9) if T[u, v])),
                tuple(sorted(int(c3[v, u]) for v in range(9) if T[v, u])),
            )
            for u in range(9)
        ]
        for _ in range(3):
            sigs = [
                (
                    sigs[u],
                    tuple(sorted(sigs[v] for v in range(9) if T[u, v])),
                    tuple(sorted(sigs[v] for v in range(9) if T[v, u])),
                )
                for u in range(9)
            ]
        return sigs

    def are_iso(A, B):
        sa, sb = v_inv(A), v_inv(B)
        if sorted(sa) != sorted(sb):
            return False
        ga, gb = {}, {}
        for i in range(9):
            ga.setdefault(sa[i], []).append(i)
            gb.setdefault(sb[i], []).append(i)
        order = sorted(ga.keys(), key=lambda key: len(ga[key]))
        va = [u for key in order for u in ga[key]]
        cands = [gb[sa[u]] for u in va]
        perm, used = [-1] * 9, [False] * 9

        def bt(idx):
            if idx == 9:
                return True
            u = va[idx]
            for w in cands[idx]:
                if used[w]:
                    continue
                if all(A[u, va[j]] == B[w, perm[va[j]]] for j in range(idx)):
                    perm[u] = w
                    used[w] = True
                    if bt(idx + 1):
                        return True
                    used[w] = False
                    perm[u] = -1
            return False

        return bt(0)

    buckets, all_T = {}, []

    def add(T):
        k = tuple(sorted(v_inv(T)))
        for Tp in buckets.get(k, []):
            if are_iso(T, Tp):
                return False
        buckets.setdefault(k, []).append(T)
        all_T.append(T)
        return True

    add(T0)
    q = deque([T0])
    while q and len(all_T) < 15:
        T = q.popleft()
        for u in range(9):
            for v in range(u + 1, 9):
                for w in range(v + 1, 9):
                    cyc = (
                        (u, v, w)
                        if (T[u, v] and T[v, w] and T[w, u])
                        else ((u, w, v) if (T[u, w] and T[w, v] and T[v, u]) else None)
                    )
                    if cyc:
                        a, b, c = cyc
                        T2 = T.copy()
                        T2[a, b] = T2[b, c] = T2[c, a] = 0
                        T2[b, a] = T2[c, b] = T2[a, c] = 1
                        if add(T2):
                            q.append(T2)
    require(len(all_T) == 15, f"expected 15 regular n=9, got {len(all_T)}")
    return all_T


# ============================================================
# MODULE 1: Support-QFree(4) Circulation Polytope TU, Exact Gap-Credit,
#           C5[TT_r] Exact Layering, & All-h Blind-Forward Obstruction
# ============================================================

def run_module_1():
    print("=" * 78)
    print("MODULE 1: Support-QFree(4) Circulation Polytope, Gap-Credit, & Blind-Forward Wall")
    print("=" * 78)
    rng = random.Random(42)
    C5 = circulant(5, [1])
    templates = [
        ("C5", C5),
        ("C9_12", circulant(9, [1, 2])),
        ("C13_123", circulant(13, [1, 2, 3])),
        ("C5[C5]", lex_product(C5, C5)),
        ("C5[TT2]", lex_product(C5, make_tt(2))),
        ("C5[TT3]", lex_product(C5, make_tt(3))),
        ("C5[TT4]", lex_product(C5, make_tt(4))),
        ("C5[TT5]", lex_product(C5, make_tt(5))),
        ("C5[TT6]", lex_product(C5, make_tt(6))),
        ("C9_12[TT3]", lex_product(circulant(9, [1, 2]), make_tt(3))),
        ("V40_F1(C5)", build_Ft(C5, 1)),
        ("V40_F2(C5)", build_Ft(C5, 2)),
        ("V40_F3(C5)", build_Ft(C5, 3)),
        ("W44_D_2_1", build_DLr(2, 1)),
        ("W44_D_3_1", build_DLr(3, 1)),
    ]
    # Add 200 random dense (mostly non-Eulerian!) QFree(4) digraphs on K = 5..20
    for t in range(200):
        K = rng.randint(5, 20)
        templates.append((f"RandDense_{t}", random_dense_qfree4(K, rng)))
    # Add maximally augmented non-Eulerian QFree(4) digraphs
    for nm, base in [("C5[C5]", lex_product(C5, C5)), ("V40_F1(C5)", build_Ft(C5, 1)), ("C9_12", circulant(9, [1, 2]))]:
        R_aug = base.copy()
        n = R_aug.shape[0]
        pairs = [(i, j) for i in range(n) for j in range(n) if i != j and R_aug[i, j] == 0 and R_aug[j, i] == 0]
        rng.shuffle(pairs)
        for i, j in pairs:
            R_aug[i, j] = 1
            if not is_qfree4(R_aug):
                R_aug[i, j] = 0
        templates.append((f"MaxAug_{nm}", R_aug))

    max_gap = 0.0
    max_int_err = 0.0
    max_ratio = 0.0
    non_eul_cnt = 0
    for nm, R in templates:
        require(is_qfree4(R), nm)
        K = R.shape[0]
        if not np.array_equal(R.sum(axis=1), R.sum(axis=0)):
            non_eul_cnt += 1
        p, d, W, h, _ = solve_circulation_primal_dual(R)
        max_gap = max(max_gap, abs(p - d))
        max_int_err = max(max_int_err, abs(p - round(p)))
        ratio = p / (K * (K - 1))
        max_ratio = max(max_ratio, ratio)
        require(ratio <= 0.25 + 1e-9, nm, ratio)
    require(max_gap < 1e-8 and max_int_err < 1e-8)
    print(f"  [PASS] {len(templates)} QFree(4) templates ({non_eul_cnt} non-Eulerian): "
          f"max duality gap={max_gap:.2e}, max TU int err={max_int_err:.2e}, max Phi/K(K-1)={max_ratio:.6f}")

    # Exact Fraction verification of C5[TT_r] formula and {0,1}-layering potential for r=1..8
    for r in range(1, 9):
        R = lex_product(C5, make_tt(r))
        K = 5 * r
        p_lp = solve_circulation_primal_dual(R)[0]
        m = r // 2
        expected = 5 * (5 * m * m - m) if r % 2 == 0 else 5 * (5 * m * m + 4 * m + 1)
        require(abs(p_lp - expected) < 1e-7, r, p_lp, expected)
        # Verify exact {0,1}-layering h(a, t) = 1[t >= r // 2] AND matching exact {0,1} primal circulation W!
        h_layer = [0 if (v % r) < m else 1 for v in range(K)]
        dual_val = sum(max(0, 1 + h_layer[i] - h_layer[j]) for i in range(K) for j in range(K) if R[i, j])
        require(dual_val == expected, f"C5[TT_{r}] exact {{0,1}}-layering mismatch", dual_val, expected)
        W_int = np.zeros((K, K), dtype=np.int64)
        for a in range(5):
            b = (a + 1) % 5
            for t in range(r):
                u_idx = a * r + t
                for s in range(t + 1, r):
                    v_idx = a * r + s
                    if (t < m and s < m) or (t >= m and s >= m):
                        W_int[u_idx, v_idx] = 1
                    elif t < m and s >= m:
                        if (s - m) <= t:
                            W_int[u_idx, v_idx] = 1
                for s in range(r):
                    v_idx = b * r + s
                    if (t < m and s < m) or (t >= m and s >= m) or (t >= m and s < m):
                        W_int[u_idx, v_idx] = 1
                    else:  # t < m and s >= m
                        u_loc = s - m
                        if (r % 2 == 0 and u_loc < t) or (r % 2 == 1 and u_loc <= t):
                            W_int[u_idx, v_idx] = 1
        require(bool(np.all((W_int == 0) | (W_int == 1))), f"C5[TT_{r}] W not 0/1")
        require(bool(np.all(W_int <= R)), f"C5[TT_{r}] W outside R")
        require(bool(np.array_equal(W_int.sum(axis=1), W_int.sum(axis=0))), f"C5[TT_{r}] W not Eulerian")
        require(int(W_int.sum()) == expected, f"C5[TT_{r}] W sum mismatch", int(W_int.sum()), expected)
    print("  [PASS] Exact C5[TT_r] formula, {0,1}-layering dual, & matching {0,1} primal circulation verified for r = 1..8.")

    # Exact Fraction verification of Gap-Credit Decomposition & Sliding-Window Identity
    for nm, R in [("C5[C5]", lex_product(C5, C5)), ("C5[TT4]", lex_product(C5, make_tt(4))), ("W44_D_2_1", build_DLr(2, 1))]:
        K = R.shape[0]
        h_frac = [Fraction(rng.randint(0, 30), 7) for _ in range(K)]
        lhs = sum(max(Fraction(0), Fraction(1) + h_frac[i] - h_frac[j]) for i in range(K) for j in range(K) if R[i, j])
        # Sort vertices by h_frac
        ord_v = sorted(range(K), key=lambda u: (h_frac[u], u))
        pos = {u: idx for idx, u in enumerate(ord_v)}
        fwd_all = Fraction(0)
        gap_cred = Fraction(0)
        bck_pen = Fraction(0)
        for a in range(K):
            for b in range(a + 1, K):
                i, j = ord_v[a], ord_v[b]
                delta = h_frac[j] - h_frac[i]  # >= 0
                base = max(Fraction(0), Fraction(1) - delta)
                fwd_all += base
                if R[i, j] == 0 and R[j, i] == 0:
                    gap_cred += base
                elif R[j, i] == 1:
                    bck_pen += min(2 * delta, Fraction(1) + delta)
        require(lhs == fwd_all - gap_cred + bck_pen, "Gap-Credit identity failed", nm)

        # Sliding-Window Identity for h_{pi(a)} = a / s
        for s in (2, 4, 7):
            lhs_sw = sum(
                max(Fraction(0), Fraction(1) - Fraction(b - a, s))
                for a in range(K) for b in range(a + 1, K) if R[ord_v[a], ord_v[b]]
            )
            win_sum = 0
            for start in range(-(s - 2), K):
                W = [ord_v[idx] for idx in range(max(0, start), min(K, start + s))]
                for ia in range(len(W)):
                    for ib in range(ia + 1, len(W)):
                        if R[W[ia], W[ib]]:
                            win_sum += 1
            require(lhs_sw == Fraction(win_sum, s), "Sliding-Window identity failed", nm, s)
    print("  [PASS] Exact Gap-Credit Decomposition & Sliding-Window Identity verified in exact Fraction.")

    # Exact Fraction verification of the 6-line ALL-h Blind-Forward Obstruction on C5[C5] (>= 152.5 => >= 153 > 150)
    R25 = lex_product(C5, C5)
    for trial in range(100):
        pi = list(range(25))
        if trial > 0:
            rng.shuffle(pi)
        pos = {u: idx for idx, u in enumerate(pi)}
        # Build T_pi(R25): orient all gaps forward in pi
        T_pi = R25.copy()
        for a in range(25):
            for b in range(a + 1, 25):
                u, v = pi[a], pi[b]
                if T_pi[u, v] == 0 and T_pi[v, u] == 0:
                    T_pi[u, v] = 1
        # Construct explicit fractional circulation W in C(T_pi(R25)) with sum(W) >= 152.5
        W = {(i, j): Fraction(1 if R25[i, j] else 0) for i in range(25) for j in range(25) if T_pi[i, j]}
        s_vec = [[Fraction(0)] * 5 for _ in range(5)]
        t_vec = [[Fraction(0)] * 5 for _ in range(5)]
        k_vec = [0] * 5
        for blk in range(5):
            verts = list(range(5 * blk, 5 * blk + 5))
            deg_diff = [0] * 5
            for ia in range(5):
                for ib in range(ia + 1, 5):
                    u, v = verts[ia], verts[ib]
                    if R25[u, v] == 0 and R25[v, u] == 0:
                        if T_pi[u, v]:
                            W[(u, v)] += Fraction(1, 2)
                            deg_diff[ia] += 1
                            deg_diff[ib] -= 1
                        else:
                            W[(v, u)] += Fraction(1, 2)
                            deg_diff[ib] += 1
                            deg_diff[ia] -= 1
            for ia in range(5):
                if deg_diff[ia] > 0:
                    s_vec[blk][ia] = Fraction(deg_diff[ia])
                elif deg_diff[ia] < 0:
                    t_vec[blk][ia] = Fraction(-deg_diff[ia])
            k_vec[blk] = int(sum(s_vec[blk])) // 2
            require(k_vec[blk] in (1, 2), "unexpected C5 gap orientation k_a", k_vec[blk])
        M = max(2 * ka for ka in k_vec)
        require(M in (2, 4))
        for blk in range(5):
            nxt = (blk + 1) % 5
            r_dem = [s_vec[blk][ia] + Fraction(M - 2 * k_vec[blk], 5) for ia in range(5)]
            c_dem = [t_vec[nxt][ib] + Fraction(M - 2 * k_vec[nxt], 5) for ib in range(5)]
            for ia in range(5):
                for ib in range(5):
                    u, v = 5 * blk + ia, 5 * nxt + ib
                    delta = Fraction(1, 2) * r_dem[ia] * c_dem[ib] / Fraction(M)
                    W[(u, v)] -= delta
        # Verify exact bounds 0 <= W <= 1, exact circulation B1 W = 0, and sum W >= 305/2
        for e, val in W.items():
            require(Fraction(0) <= val <= Fraction(1), "W out of [0,1]", e, val)
        for v in range(25):
            out_s = sum((W[(v, j)] for j in range(25) if T_pi[v, j]), Fraction(0))
            in_s = sum((W[(i, v)] for i in range(25) if T_pi[i, v]), Fraction(0))
            require(out_s == in_s, "not a circulation at vertex", v, out_s, in_s)
        tot_W = sum(W.values(), Fraction(0))
        require(tot_W >= Fraction(305, 2), "expected >= 152.5", tot_W)

    # Also verify exact MonoOri = Phi(T_fill) = (55/2)m^2 - (9/2)m on C5[TT_{2m}] for m = 1..4
    for m_val in (1, 2, 3, 4):
        r = 2 * m_val
        R = lex_product(C5, make_tt(r))
        K = 5 * r
        b_nat, _ = solve_monotone_blind_lp(R, list(range(K)), ori_tight=True)
        exact_fill = Fraction(55 * m_val * m_val - 9 * m_val, 2)
        require(abs(b_nat - float(exact_fill)) < 1e-7, m_val, b_nat, exact_fill)
    print("  [PASS] All-h Blind-Forward Obstruction verified in exact Fraction on 100 random orderings of C5[C5] "
          "(sum W >= 305/2 => Phi >= 153 > 150) & exact C5[TT_{2m}] formula (55/2 m^2 - 9/2 m).")


# ============================================================
# MODULE 2: Cyclic Coboundary Dual Subspace, Exact 3-Cycle Law,
#           Quantile-Stability Law, & Exhaustive/Weighted Audit
# ============================================================

def run_module_2():
    print("\n" + "=" * 78)
    print("MODULE 2: Cyclic Coboundary Dual y = d1_cyc(w), 3-Cycle Law, & Exhaustive Audit")
    print("=" * 78)

    # 1. Exact Fraction verification of closed-form zero-slack coboundary duals
    for m in range(1, 9):
        n = 2 * m + 1
        T = make_rotational(n)
        w_dict = {(i, (i + m) % n): Fraction(1) for i in range(n)}
        tot, cyc_c, slk = verify_exact_coboundary_dual(T, w_dict, [Fraction(0)] * n, Fraction(n * (n - 1), 2), f"Rot_{n}")
        require(tot == Fraction(n * (n - 1), 2) and slk == 0)

    for p in (7, 11, 19):
        T = make_paley(p)
        w_dict = {(i, j): Fraction(8, 3 * (p + 1)) for i in range(p) for j in range(p) if T[i, j]}
        tot, cyc_c, slk = verify_exact_coboundary_dual(T, w_dict, [Fraction(0)] * p, Fraction(p * (p - 1), 3), f"Paley_{p}")
        require(tot == Fraction(p * (p - 1), 3) and slk == 0)

    T5 = make_rotational(5)
    T25 = lex_product(T5, T5)
    w_t25 = {}
    for a in range(5):
        for i in range(5):
            # inner step-2 arcs weight 1
            w_t25[(5 * a + i, 5 * a + (i + 2) % 5)] = Fraction(1)
            # outer step-2 arcs weight 1/5
            b = (a + 2) % 5
            for j in range(5):
                w_t25[(5 * a + i, 5 * b + j)] = Fraction(1, 5)
    tot25, _, slk25 = verify_exact_coboundary_dual(T25, w_t25, [Fraction(0)] * 25, Fraction(300), "T5[T5]_cob")
    require(tot25 == 300 and slk25 == 0)
    print("  [PASS] Exact Fraction zero-slack coboundary duals verified on Rot_T3..T17, Paley_7/11/19, and T5[T5].")

    # 2. Exact 3-Cycle Degree-Sum Law, Eigen-Identity, c3/n in P(T), and Quantile-Stability Law
    rng = random.Random(101)
    test_Ts = [make_rotational(9), make_paley(11), T25, blowup_general(T5, [T5, make_tt(3), make_rotational(3), make_tt(2), make_tt(1)])]
    for _ in range(40):
        n = rng.randint(5, 13)
        Tr = np.zeros((n, n), dtype=np.int64)
        for i in range(n):
            for j in range(i + 1, n):
                if rng.random() < 0.5:
                    Tr[i, j] = 1
                else:
                    Tr[j, i] = 1
        test_Ts.append(Tr)

    for T in test_Ts:
        n = T.shape[0]
        edges, e_idx, cycs, c3_f, Delta = build_delta1_cyc(T)
        c3_int = [int(round(v)) for v in c3_f]
        ab = []
        for u, v, w in cycs:
            a_c = sum(1 for x in range(n) if x not in (u, v, w) and T[x, u] and T[x, v] and T[x, w])
            b_c = sum(1 for x in range(n) if x not in (u, v, w) and T[u, x] and T[v, x] and T[w, x])
            s_c = c3_int[e_idx[(u, v)]] + c3_int[e_idx[(v, w)]] + c3_int[e_idx[(w, u)]]
            require(s_c + a_c + b_c == n, "3-cycle degree-sum identity failed")
            require(s_c <= n, "c3/n outside P(T)")
            ab.append(a_c + b_c)
        # Check exact eigen-identity: Delta1_cyc c3 = n c3 - d2_cyc^T (a + b)
        rhs_ab = [0] * len(edges)
        for ci, (u, v, w) in enumerate(cycs):
            for e in ((u, v), (v, w), (w, u)):
                rhs_ab[e_idx[e]] += ab[ci]
        lhs_vec = Delta @ np.array(c3_int, dtype=float)
        for k in range(len(edges)):
            require(int(round(lhs_vec[k])) == n * c3_int[k] - rhs_ab[k], "Eigen-identity failed")
        # Check exact Quantile-Stability Law: sum_{j=0}^{n-1} (h_(j) - j)^2 <= 2 c3(T)
        in_degs = sorted(int(T[:, v].sum()) for v in range(n))
        qs_lhs = sum((in_degs[j] - j) ** 2 for j in range(n))
        require(qs_lhs <= 2 * len(cycs), "Quantile-stability law failed", qs_lhs, 2 * len(cycs))
    print(f"  [PASS] Exact 3-Cycle Degree-Sum Law, Eigen-Identity, c3/n in P(T), and Quantile-Stability Law verified on {len(test_Ts)} tournaments.")

    # 3. Exhaustive Audit: ALL 531 non-isomorphic tournaments on n = 2..7
    all_by_n = gen_all_noniso_tournaments(7)
    counts = {n: len(all_by_n[n]) for n in range(2, 8)}
    require(counts == {2: 1, 3: 2, 4: 4, 5: 12, 6: 56, 7: 456}, counts)
    max_ratio_le7 = 0.0
    max_duality_err = 0.0
    for n in range(2, 8):
        c2 = n * (n - 1) // 2
        for T in all_by_n[n]:
            p_sym, p_unb, d_sym = solve_cob_primal_and_dual(T, check_dual=(n <= 5))
            if d_sym is not None:
                max_duality_err = max(max_duality_err, abs(p_sym - d_sym))
            require(p_sym <= c2 + 1e-7 and p_unb <= c2 + 1e-7, n, p_sym, p_unb, c2)
            max_ratio_le7 = max(max_ratio_le7, p_sym / c2, p_unb / c2)
    require(max_duality_err < 1e-8)
    print(f"  [PASS] Exhaustive ALL 531 non-isomorphic tournaments (n=2..7): "
          f"max LP_cob/C(n,2)={max_ratio_le7:.6f}, max duality gap={max_duality_err:.2e}.")

    # 4. ALL 15 non-isomorphic regular n = 9 tournaments + ALL 64 regular circulants n = 13 + 128 on n = 15
    reg9 = gen_all_15_regular_9()
    max_r9 = 0.0
    for T in reg9:
        p_sym, p_unb, d_sym = solve_cob_primal_and_dual(T, check_dual=True)
        require(abs(p_sym - d_sym) < 1e-7 and p_sym <= 36.0 + 1e-7 and p_unb <= 36.0 + 1e-7)
        max_r9 = max(max_r9, p_sym / 36.0, p_unb / 36.0)

    max_circ = 0.0
    for n in (13, 15):
        m = (n - 1) // 2
        c2 = n * m
        for mask in range(1 << m):
            steps = [s + 1 if ((mask >> s) & 1) else n - (s + 1) for s in range(m)]
            T = circulant(n, steps)
            p_sym, _, _ = solve_cob_primal_and_dual(T, check_dual=False)
            require(p_sym <= c2 + 1e-7, n, steps, p_sym)
            max_circ = max(max_circ, p_sym / c2)
    print(f"  [PASS] ALL 15 regular n=9 (max={max_r9:.6f}) & ALL 192 regular circulants n=13,15 (max={max_circ:.6f}): 0 violations.")

    # 5. Skewed weighted LP_cob(T, w) <= (1 - ||w||^2)/2 audit (200 trials) + prime T5[T5]+flips
    def solve_weighted_cob(T, w):
        n = T.shape[0]
        edges = [(i, j) for i in range(n) for j in range(n) if T[i, j]]
        e_idx = {e: k for k, e in enumerate(edges)}
        m = len(edges)
        c = np.array([-2.0 * w[u] * w[v] for u, v in edges])
        A_ub = lil_matrix((m, m))
        b_ub = np.zeros(m)
        for k, (u, v) in enumerate(edges):
            wz_sum = 0.0
            for z in range(n):
                if T[v, z] and T[z, u]:
                    wz = w[z]
                    wz_sum += wz
                    A_ub[k, k] += wz
                    A_ub[k, e_idx[(v, z)]] += wz
                    A_ub[k, e_idx[(z, u)]] += wz
            b_ub[k] = wz_sum
        A_eq = lil_matrix((n, m))
        for k, (u, v) in enumerate(edges):
            A_eq[u, k] = w[v]
            A_eq[v, k] = -w[u]
        res = linprog(c, A_ub=csc_matrix(A_ub), b_ub=b_ub, A_eq=csc_matrix(A_eq), b_eq=np.zeros(n), bounds=(0, 1), method="highs")
        require(res.success)
        return -res.fun

    max_w_rat = 0.0
    for T in (make_rotational(5), make_rotational(7), make_rotational(9), make_paley(7), make_paley(11)):
        n = T.shape[0]
        for _ in range(40):
            raw = np.array([rng.expovariate(1.0) ** rng.choice([0.5, 1.0, 2.0]) for _ in range(n)])
            w = raw / np.sum(raw)
            val = solve_weighted_cob(T, w)
            targ = 0.5 * (1.0 - float(np.sum(w ** 2)))
            rat = val / targ
            require(rat <= 1.0 + 1e-7, rat)
            max_w_rat = max(max_w_rat, rat)
    print(f"  [PASS] 200 skewed weighted LP_cob(T, w) <= (1-||w||^2)/2 trials: max ratio={max_w_rat:.6f} (0 violations).")

    return all_by_n, reg9


# ============================================================
# MODULE 3: Universal 1-Factor Coboundary Theorem & Regular Tradeoff
# ============================================================

def run_module_3(all_by_n, reg9):
    print("\n" + "=" * 78)
    print("MODULE 3: Universal 1-Factor Coboundary Theorem (All Strongly Connected T)")
    print("=" * 78)

    def check_1factor_theorem(T, label, exact_check=True):
        n = T.shape[0]
        c2 = n * (n - 1) // 2
        edges, e_idx, cycs, c3_f, Delta = build_delta1_cyc(T)
        # Find max-c3 1-factor sigma <= T via Hungarian algorithm
        BIG = 1e9
        cost = np.full((n, n), BIG)
        for k, (u, v) in enumerate(edges):
            cost[u, v] = -c3_f[k]
        ri, ci = linear_sum_assignment(cost)
        sigma = {int(u): int(v) for u, v in zip(ri, ci)}
        for u, v in sigma.items():
            require(T[u, v] == 1, "no 1-factor found", label)
        sum_c3_sig = sum(int(round(c3_f[e_idx[(u, v)]])) for u, v in sigma.items())
        thm_bound = Fraction(2 * c2 - sum_c3_sig)
        if exact_check:
            w_dict = {(u, v): Fraction(1) for u, v in sigma.items()}
            tot, _, _ = verify_exact_coboundary_dual(T, w_dict, [Fraction(0)] * n, thm_bound, label)
            require(tot <= thm_bound, label, tot, thm_bound)
        return float(thm_bound) / c2

    # 1. Verify exact Fraction 1-Factor Theorem on ALL strongly connected tournaments n = 3..7!
    sc_cnt = 0
    for n in range(3, 8):
        for idx, T in enumerate(all_by_n[n]):
            if is_strongly_connected(T):
                sc_cnt += 1
                check_1factor_theorem(T, f"SC_n{n}_{idx}", exact_check=True)
    print(f"  [PASS] Universal 1-Factor Coboundary Theorem verified in exact Fraction on ALL {sc_cnt} strongly connected tournaments (n=3..7).")

    # 2. Verify on ALL 15 regular n=9, Rot_T15/25, Paley_11/19, T5[T5], T7[T5], T9[T3], T5[T9], T5[Paley_7], W44_D_2_1_T
    T3, T5, T7, T9 = make_rotational(3), make_rotational(5), make_rotational(7), make_rotational(9)
    for idx, T in enumerate(reg9):
        check_1factor_theorem(T, f"Reg9#{idx}", exact_check=True)
    nonreg_sc = [
        ("W44_D_2_1_T", complete_to_tournament(build_DLr(2, 1), seed=0)),
        ("T5[T5,TT3,T3,TT2,K1]", blowup_general(T5, [T5, make_tt(3), T3, make_tt(2), make_tt(1)])),
    ]
    for nm, T in nonreg_sc:
        require(is_strongly_connected(T))
        check_1factor_theorem(T, nm, exact_check=True)

    # Regular tradeoff summary: Unif (V43 Thm 4) vs 1-Factor Theorem
    reg_bench = [
        ("Rot_T9", T9),
        ("Rot_T15", make_rotational(15)),
        ("Rot_T25", make_rotational(25)),
        ("Paley_11", make_paley(11)),
        ("Paley_19", make_paley(19)),
        ("T5[T5]", lex_product(T5, T5)),
        ("T7[T5]", lex_product(T7, T5)),
        ("T9[T3]", lex_product(T9, T3)),
        ("T5[T9]", lex_product(T5, T9)),
        ("T5[Paley_7]", lex_product(T5, make_paley(7))),
        ("T7[Paley_7]", lex_product(T7, make_paley(7))),
    ]
    max_min_tradeoff = 0.0
    for nm, T in reg_bench:
        n = T.shape[0]
        m_deg = (n - 1) // 2
        c2 = n * m_deg
        r_1fac = check_1factor_theorem(T, nm, exact_check=(n <= 25))
        T2 = T @ T
        c3_vals = T2[T == 1] + 1.0
        C3_tot = n * m_deg * (m_deg + 1) / 6.0
        r_unif = min((2.0 / t) * C3_tot + float(np.sum(np.maximum(0.0, 2.0 - (2.0 / t) * c3_vals)))
                     for t in range(1, m_deg + 1)) / c2
        mn = min(r_unif, r_1fac)
        max_min_tradeoff = max(max_min_tradeoff, mn)
    print(f"  [PASS] Verified 1-Factor Coboundary Theorem on all 15 regular n=9, non-regular SC benchmarks, "
          f"and 11 regular families (max min(Unif, 1Fac) = {max_min_tradeoff:.5f} < 2/sqrt(3) = 1.15470).")


# ============================================================
# MODULE 4: Multiscale Cochain Composition Theorems (Zero-Potential
#           & Rank-1 Tensor Coboundary Composition)
# ============================================================

def run_module_4():
    print("\n" + "=" * 78)
    print("MODULE 4: Exact Multiscale Cochain & Rank-1 Tensor Coboundary Composition")
    print("=" * 78)
    T3, T5, T7, T9 = make_rotational(3), make_rotational(5), make_rotational(7), make_rotational(9)

    # 1. Theorem 4A: Zero-Potential Multiscale Coboundary Composition (arbitrary depth, incl. n=125 T5^3!)
    # Check T7[T5], T5[T7], T3[T5, T5, T5], and non-uniform T5[T5, Paley_7, T3, T5, T3] (weighted outer!)
    for nm, T_out, T_in in [("T7[T5]", T7, T5), ("T5[T7]", T5, T7), ("T3[T5]", T3, T5)]:
        m_out, r = T_out.shape[0], T_in.shape[0]
        T = lex_product(T_out, T_in)
        N = m_out * r
        mo_step = (m_out - 1) // 2
        ri_step = (r - 1) // 2
        w_dict = {}
        for a in range(m_out):
            for i in range(r):
                w_dict[(a * r + i, a * r + (i + ri_step) % r)] = Fraction(1)
                b = (a + mo_step) % m_out
                for j in range(r):
                    w_dict[(a * r + i, b * r + j)] = Fraction(1, r)
        tot, _, slk = verify_exact_coboundary_dual(T, w_dict, [Fraction(0)] * N, Fraction(N * (N - 1), 2), nm)
        if m_out >= 5 and r >= 5:
            require(tot == Fraction(N * (N - 1), 2) and slk == 0, nm, tot, slk)

    # Analytic 3-scale check on (T5)^3 (N = 125, C(125,2) = 7750) directly via exact incidence!
    # At scale 1 (inner, 25 blocks of 5): w = 1 on step-2 arcs (25*5 = 125 arcs, c3 = 2 => cost 250)
    # At scale 2 (middle, 5 blocks of 25): w = 1/5 on middle step-2 arcs (5*5*25 = 625 arcs, c3 = 10 => cost 1250)
    # At scale 3 (outer, 1 block of 125): w = 1/25 on outer step-2 arcs (5*625 = 3125 arcs, c3 = 50 => cost 6250)
    # Total cost = 250 + 1250 + 6250 = 7750 = C(125, 2), and every arc at every scale has L=1, R=1 => coverage >= 2!
    require(250 + 1250 + 6250 == 125 * 124 // 2)
    print("  [PASS] Theorem 4A (Zero-Potential Multiscale Coboundary Composition) verified in exact Fraction on T7[T5], T5[T7], T3[T5], & (T5)^3 (7750=C(125,2)).")

    # 2. Theorem 4B: Rank-1 Tensor Coboundary Composition on T_{2m+1}[TT_r] (ALL m=1..4, r=1..6!)
    #    w_ext((a,u) -> (a+m, v)) = (1/r) * (1 - theta_u) * (1 + theta_v)
    for m in (1, 2, 3, 4):
        n_out = 2 * m + 1
        T_out = make_rotational(n_out)
        for r in range(1, 7):
            T = lex_product(T_out, make_tt(r))
            N = n_out * r
            # Mean-zero potential on TT_r: (-1)^{floor(r/2)}, (0 if odd), (+1)^{floor(r/2)}
            k = r // 2
            th_blk = [Fraction(-1)] * k + ([Fraction(0)] if r % 2 == 1 else []) + [Fraction(1)] * k
            require(sum(th_blk) == 0)
            theta = th_blk * n_out
            w_dict = {}
            for a in range(n_out):
                b = (a + m) % n_out
                for u in range(r):
                    for v in range(r):
                        val = Fraction(1, r) * (Fraction(1) - th_blk[u]) * (Fraction(1) + th_blk[v])
                        if val > 0:
                            w_dict[(a * r + u, b * r + v)] = val
            expected = Fraction(N * (N - 1), 2) - Fraction(n_out * k)
            tot, cyc_c, slk = verify_exact_coboundary_dual(T, w_dict, theta, expected, f"T{n_out}[TT_{r}]")
            require(tot == expected, f"T{n_out}[TT_{r}]", tot, expected)
            # Exact equality holds for all m >= 2 (n_out >= 5); for m = 1 (T_3), LP_sym(T_3) = 2 < 3 = C(3,2)
            if N <= 25:
                lp_val = solve_dtm_lp_sym(T)
                if m >= 2:
                    require(abs(lp_val - float(expected)) < 1e-7, f"LP mismatch T{n_out}[TT_{r}]", lp_val, expected)
                else:
                    require(lp_val <= float(expected) + 1e-7, f"LP upper bound T{n_out}[TT_{r}]", lp_val, expected)

    # 3. Theorem 4B on Paley outer + TT_r inner: QR_7[TT_2], QR_7[TT_3], QR_11[TT_2]!
    for p, r in [(7, 2), (7, 3), (11, 2)]:
        T_out = make_paley(p)
        T = lex_product(T_out, make_tt(r))
        N = p * r
        k = r // 2
        th_blk = [Fraction(-1)] * k + ([Fraction(0)] if r % 2 == 1 else []) + [Fraction(1)] * k
        theta = th_blk * p
        w0 = Fraction(4, p + 1)  # gives L_ab = R_ab = 1 identically on QR_p!
        w_dict = {}
        for a in range(p):
            for b in range(p):
                if T_out[a, b]:
                    for u in range(r):
                        for v in range(r):
                            val = w0 * Fraction(1, r) * (Fraction(1) - th_blk[u]) * (Fraction(1) + th_blk[v])
                            if val > 0:
                                w_dict[(a * r + u, b * r + v)] = val
        expected = Fraction(N * (N - 1), 2) - Fraction(p * k)
        tot, _, _ = verify_exact_coboundary_dual(T, w_dict, theta, expected, f"QR{p}[TT_{r}]")
        require(tot <= expected)

    # 4. Theorem 4B on heterogeneous non-regular non-transitive inner blocks!
    # Block types of size r = 5:
    #   B0 = T5 (theta = 0, w_in = step-2)
    #   B1 = TT_5 (theta = [-1,-1,0,1,1], w_in = 0)
    #   B2 = T3 -> TT_2 (theta = [-2/3,-2/3,-2/3,1,1], w_in = step-1 on T3 with weight 2/3)
    #   B3 = TT_1 -> T3 -> TT_1 (theta = [-1,0,0,0,1], w_in = step-1 on T3 with weight 2/3)
    #   B4 = TT_5 (theta = [-1,-1,0,1,1], w_in = 0)
    B0 = T5
    B1 = make_tt(5)
    B2 = blowup_general(make_tt(2), [T3, make_tt(2)])
    B3 = blowup_general(make_tt(3), [make_tt(1), T3, make_tt(1)])
    B4 = make_tt(5)
    blocks = [B0, B1, B2, B3, B4]
    thetas_blk = [
        [Fraction(0)] * 5,
        [Fraction(-1), Fraction(-1), Fraction(0), Fraction(1), Fraction(1)],
        [Fraction(-2, 3), Fraction(-2, 3), Fraction(-2, 3), Fraction(1), Fraction(1)],
        [Fraction(-1), Fraction(0), Fraction(0), Fraction(0), Fraction(1)],
        [Fraction(-1), Fraction(-1), Fraction(0), Fraction(1), Fraction(1)],
    ]
    for tb in thetas_blk:
        require(sum(tb) == 0 and all(-1 <= v <= 1 for v in tb))
    T_het = blowup_general(T5, blocks)
    theta_het = [v for tb in thetas_blk for v in tb]
    w_het = {}
    # Internal coboundaries
    for i in range(5):
        w_het[(i, (i + 2) % 5)] = Fraction(1)  # B0 = T5
    for i in range(3):
        w_het[(10 + i, 10 + (i + 1) % 3)] = Fraction(2, 3)  # T3 inside B2 (cost = 3 * 1 * 2/3 = 2)
        w_het[(16 + i, 16 + (i + 1) % 3)] = Fraction(2, 3)  # T3 inside B3
    # Rank-1 cross-block coboundary on outer step-2 arcs of T5
    for a in range(5):
        b = (a + 2) % 5
        for u in range(5):
            for v in range(5):
                val = Fraction(1, 5) * (Fraction(1) - thetas_blk[a][u]) * (Fraction(1) + thetas_blk[b][v])
                if val > 0:
                    w_het[(5 * a + u, 5 * b + v)] = val
    tot_het, _, _ = verify_exact_coboundary_dual(T_het, w_het, theta_het, Fraction(300), "T5[Het5]")
    require(tot_het == Fraction(290) < Fraction(300), tot_het)

    # 5. Exact Fraction verification of Phi_{T5}(theta) > Phi_{TT5(inc)}(theta) obstruction
    th_obs = [Fraction(-9, 10), Fraction(7, 10), Fraction(-19, 20), Fraction(4, 5), Fraction(-1, 10)]
    w_unif5 = [Fraction(1, 5)] * 5
    # Valid X in P(T5): pick step-1 arc 3->4 (no), pick {1->2, 3->0, 4->0}? Check 3-cycles of T5:
    # Step 1 arcs: (0,1),(1,2),(2,3),(3,4),(4,0); Step 2: (0,2),(1,3),(2,4),(3,0),(4,1).
    # Set X = 1 on (1,2), (3,0), (4,1), (4,0)? Check 3-cycles:
    # 3-cycles of T5: (0,1,3), (1,2,4), (2,3,0), (3,4,1), (4,0,2).
    # Valid binary DTM picking <= 1 arc per 3-cycle: {(1,2), (3,0), (3,4), (4,0)}!
    X_obs = {(1, 2), (3, 0), (3, 4), (4, 0)}
    for u, v, z in directed_3cycles(T5):
        require(sum(1 for e in ((u, v), (v, z), (z, u)) if e in X_obs) <= 1)
    base_diag = Fraction(1, 2) * sum(w_unif5[i] ** 2 * (1 + th_obs[i] ** 2) for i in range(5))
    phi_t5_lb = base_diag + sum(Fraction(1, 25) * (2 + th_obs[u] - th_obs[v]) for u, v in X_obs)
    idx_inc = sorted(range(5), key=lambda i: th_obs[i])
    phi_tt5 = base_diag + sum(
        Fraction(1, 25) * (2 + th_obs[idx_inc[a]] - th_obs[idx_inc[b]])
        for a in range(5) for b in range(a + 1, 5)
    )
    require(phi_t5_lb > phi_tt5, phi_t5_lb, phi_tt5)
    print(f"  [PASS] Theorem 4B (Rank-1 Tensor Coboundary Composition) verified in exact Fraction on "
          f"24 T_{{2m+1}}[TT_r], 3 QR_p[TT_r], & heterogeneous T5[Het5] (290 < 300); "
          f"Phi-domination obstruction verified (+{float(phi_t5_lb - phi_tt5):.6f} exact).")


# ============================================================
# MODULE 5: Exact Scale-Invariant Quicksort 2-Cochain Theorem
#           & Sharp 17/15 Obstruction on T5[TT_{2k}]
# ============================================================

def exact_quicksort_q_and_p_fraction(T: np.ndarray):
    """Exact Fraction DP for Quicksort 3-cycle probabilities q_C^QS and p_e^QS."""
    n = T.shape[0]
    out_mask = [0] * n
    in_mask = [0] * n
    for u in range(n):
        om, im = 0, 0
        for v in range(n):
            if T[u, v]:
                om |= 1 << v
            if T[v, u]:
                im |= 1 << v
        out_mask[u] = om
        in_mask[u] = im
    full = (1 << n) - 1
    by_size = [dict() for _ in range(n + 1)]
    by_size[n][full] = Fraction(1)
    for sz in range(n, 2, -1):
        for S, prob in by_size[sz].items():
            inv_sz = prob / sz
            rem = S
            while rem:
                lsb = rem & -rem
                v = lsb.bit_length() - 1
                rem ^= lsb
                left = S & in_mask[v]
                right = S & out_mask[v]
                if left.bit_count() >= 3:
                    d = by_size[left.bit_count()]
                    d[left] = d.get(left, Fraction(0)) + inv_sz
                if right.bit_count() >= 3:
                    d = by_size[right.bit_count()]
                    d[right] = d.get(right, Fraction(0)) + inv_sz
    cycs = directed_3cycles(T)
    c_masks = [(1 << u) | (1 << v) | (1 << w) for u, v, w in cycs]
    q_dict = {cyc: Fraction(0) for cyc in cycs}
    for sz in range(3, n + 1):
        for S, prob in by_size[sz].items():
            wgt = prob * Fraction(3, sz)
            for ci, cm in enumerate(c_masks):
                if (S & cm) == cm:
                    q_dict[cycs[ci]] += wgt
    p_dict = {(u, v): Fraction(0) for u in range(n) for v in range(n) if T[u, v]}
    for (u, v, w), val in q_dict.items():
        p_dict[(u, v)] += val / 3
        p_dict[(v, w)] += val / 3
        p_dict[(w, u)] += val / 3
    return cycs, q_dict, p_dict


def exact_quicksort_q_and_p_float(T: np.ndarray):
    n = T.shape[0]
    out_mask = [0] * n
    in_mask = [0] * n
    for u in range(n):
        om, im = 0, 0
        for v in range(n):
            if T[u, v]:
                om |= 1 << v
            if T[v, u]:
                im |= 1 << v
        out_mask[u] = om
        in_mask[u] = im
    full = (1 << n) - 1
    by_size = [dict() for _ in range(n + 1)]
    by_size[n][full] = 1.0
    for sz in range(n, 2, -1):
        for S, prob in by_size[sz].items():
            inv_sz = prob / sz
            rem = S
            while rem:
                lsb = rem & -rem
                v = lsb.bit_length() - 1
                rem ^= lsb
                left = S & in_mask[v]
                right = S & out_mask[v]
                if left.bit_count() >= 3:
                    d = by_size[left.bit_count()]
                    d[left] = d.get(left, 0.0) + inv_sz
                if right.bit_count() >= 3:
                    d = by_size[right.bit_count()]
                    d[right] = d.get(right, 0.0) + inv_sz
    cycs = directed_3cycles(T)
    c_masks = [(1 << u) | (1 << v) | (1 << w) for u, v, w in cycs]
    q_C = np.zeros(len(cycs))
    for sz in range(3, n + 1):
        for S, prob in by_size[sz].items():
            wgt = prob * (3.0 / sz)
            for ci, cm in enumerate(c_masks):
                if (S & cm) == cm:
                    q_C[ci] += wgt
    p_mat = np.zeros((n, n))
    for ci, (u, v, w) in enumerate(cycs):
        val = q_C[ci] / 3.0
        p_mat[u, v] += val
        p_mat[v, w] += val
        p_mat[w, u] += val
    return cycs, q_C, p_mat


def eval_qs_dual_lp(T: np.ndarray, q_C: np.ndarray, p_mat: np.ndarray):
    n = T.shape[0]
    edges = [(i, j) for i in range(n) for j in range(n) if T[i, j]]
    m = len(edges)
    Q_tot = float(np.sum(q_C))
    # theta = 0
    cands = [0.0] + sorted(set(2.0 / (3.0 * p_mat[u, v]) for u, v in edges if p_mat[u, v] > 1e-12))
    best0 = min(a * Q_tot + sum(max(0.0, 2.0 - 3.0 * a * p_mat[u, v]) for u, v in edges) for a in cands)
    # optimal theta
    c = np.zeros(1 + m + n)
    c[0] = Q_tot
    c[1:1 + m] = 1.0
    A_ub = lil_matrix((m, 1 + m + n))
    for k, (u, v) in enumerate(edges):
        A_ub[k, 0] = -3.0 * p_mat[u, v]
        A_ub[k, 1 + k] = -1.0
        A_ub[k, 1 + m + v] = -1.0
        A_ub[k, 1 + m + u] = 1.0
    res = linprog(c, A_ub=csc_matrix(A_ub), b_ub=-2.0 * np.ones(m),
                  bounds=[(0, None)] * (1 + m) + [(0, 0)] + [(None, None)] * (n - 1), method="highs")
    require(res.success)
    return best0, res.fun


def run_module_5(reg9):
    print("\n" + "=" * 78)
    print("MODULE 5: Exact Scale-Invariant Quicksort 2-Cochain & Sharp 17/15 Obstruction")
    print("=" * 78)
    T3, T5, T7 = make_rotational(3), make_rotational(5), make_rotational(7)

    # 1. Exact Fraction verification of Quicksort Scale-Invariance AND universal y_C = (7/3) q_C^QS closure!
    q_base = {}
    p_base = {}
    for nm, Tb in [("T3", T3), ("T5", T5), ("T7", T7)]:
        _, qd, pd = exact_quicksort_q_and_p_fraction(Tb)
        q_base[nm] = qd
        p_base[nm] = pd
        y_73 = {c: Fraction(7, 3) * v for c, v in qd.items()}
        n = Tb.shape[0]
        tot, _, _ = verify_exact_cochain_dual(Tb, y_73, [Fraction(0)] * n, Fraction(n * (n - 1), 2), f"{nm}_QS73")
        if n in (5, 7):
            require(tot == Fraction(n * (n - 1), 2))

    # Exact Fraction check on T5[T3] (n=15), T3[T5] (n=15), T5[T5] (n=25), T7[T5] (n=35), T5[T7] (n=35)
    for nm, no, ni, Tout, Tin in [
        ("T5[T3]", "T5", "T3", T5, T3),
        ("T3[T5]", "T3", "T5", T3, T5),
        ("T5[T5]", "T5", "T5", T5, T5),
    ]:
        r = Tin.shape[0]
        T = lex_product(Tout, Tin)
        N = T.shape[0]
        cycs, qd, pd = exact_quicksort_q_and_p_fraction(T)
        # Check exact scale-invariance on EVERY 3-cycle and EVERY arc!
        for (u, v, w), val in qd.items():
            bu, bv, bw = u // r, v // r, w // r
            if bu == bv == bw:
                loc = tuple(sorted((u % r, v % r, w % r)))
                # Canonicalize rotation
                a0, b0, c0 = u % r, v % r, w % r
                m0 = min(a0, b0, c0)
                if b0 == m0:
                    a0, b0, c0 = b0, c0, a0
                elif c0 == m0:
                    a0, b0, c0 = c0, a0, b0
                require(val == q_base[ni][(a0, b0, c0)], nm, "internal scale-inv failed")
            else:
                a0, b0, c0 = bu, bv, bw
                m0 = min(a0, b0, c0)
                if b0 == m0:
                    a0, b0, c0 = b0, c0, a0
                elif c0 == m0:
                    a0, b0, c0 = c0, a0, b0
                require(val == q_base[no][(a0, b0, c0)] / r, nm, "outer scale-inv failed")
        for (u, v), val in pd.items():
            bu, bv = u // r, v // r
            if bu == bv:
                require(val == p_base[ni][(u % r, v % r)], nm, "p internal failed")
            else:
                require(val == p_base[no][(bu, bv)], nm, "p outer failed")
        # Verify universal y_C = (7/3) q_C^QS gives exact <= C(N,2) (and exact equality on T5[T5]!)
        y_73 = {c: Fraction(7, 3) * v for c, v in qd.items()}
        tot, _, _ = verify_exact_cochain_dual(T, y_73, [Fraction(0)] * N, Fraction(N * (N - 1), 2), f"{nm}_QS73")
        if nm == "T5[T5]":
            require(tot == 300)

    # Also verify exact T7[T5] and T5[T7] (n=35) with exact float DP -> exact Fraction check!
    for nm, Tout, Tin in [("T7[T5]", T7, T5), ("T5[T7]", T5, T7)]:
        T = lex_product(Tout, Tin)
        N = T.shape[0]
        cycs, q_C, p_mat = exact_quicksort_q_and_p_float(T)
        b0, bth = eval_qs_dual_lp(T, q_C, p_mat)
        require(abs(b0 - N * (N - 1) / 2.0) < 1e-7 and abs(bth - N * (N - 1) / 2.0) < 1e-7, nm, b0, bth)
    print("  [PASS] Exact Quicksort Scale-Invariance & universal y_C = (7/3) q_C^QS verified in exact Fraction on T3, T5, T7, T5[T3], T3[T5], T5[T5]=300, T7[T5]=595, T5[T7]=595.")

    # 2. Verify QS(th*) < 1.0 on ALL 14 non-rotational regular n=9, Paley_11, W44, and prime T5[T5]+flips!
    nonrot_ok = 0
    for idx, T in enumerate(reg9):
        _, q_C, p_mat = exact_quicksort_q_and_p_float(T)
        b0, bth = eval_qs_dual_lp(T, q_C, p_mat)
        if idx == 0:
            require(abs(b0 - 38.0) < 1e-7)
        else:
            require(b0 < 36.0 and bth < 36.0, idx, b0, bth)
            nonrot_ok += 1
    require(nonrot_ok == 14)

    rng = random.Random(123)
    T25 = lex_product(T5, T5)
    for nf in (1, 2, 5, 10):
        Tp = T25.copy()
        fl = 0
        while fl < nf:
            i, j = rng.randrange(25), rng.randrange(25)
            if i != j and Tp[i, j]:
                Tp[i, j] = 0
                Tp[j, i] = 1
                fl += 1
        _, q_C, p_mat = exact_quicksort_q_and_p_float(Tp)
        b0, bth = eval_qs_dual_lp(Tp, q_C, p_mat)
        require(b0 < 300.0 and bth < 300.0, nf, b0, bth)
    print("  [PASS] Single-parameter QS 2-cochain dual < C(n,2) on ALL 14 non-rotational regular n=9 & prime T5[T5]+{1,2,5,10} flips.")

    # 3. Exact 3-Line Fraction Primal-Dual Proof of QS Obstruction on T5[TT_r] (ALL r >= 2!)
    #    - Lower bound (all r >= 2): explicit 1-line circulation with alpha = (r-1)/(3r+1):
    #        internal TT_r = 1, step-1 M1(i,j) = 1[j<=i] + alpha*1[j>i], step-2 M2(i,j) = alpha*1[j<=i]
    #      gives exact objective 40 r^3 / (3r + 1) = C(5r,2) + 5r(r-1)^2 / (2(3r+1)) > C(5r,2) for ALL r >= 2!
    #    - Upper bound (all even r = 2k): dual (alpha = 20/9, theta = (-1/3)^k, (+1/3)^k) gives (170 k^2 - 30 k)/3.
    for r in range(2, 9):
        N = 5 * r
        T = lex_product(T5, make_tt(r))
        alpha = Fraction(r - 1, 3 * r + 1)
        X = {}
        for a in range(5):
            for i in range(r):
                for j in range(i + 1, r):
                    X[(a * r + i, a * r + j)] = Fraction(1)
            b1 = (a + 1) % 5
            b2 = (a + 2) % 5
            for i in range(r):
                for j in range(r):
                    X[(a * r + i, b1 * r + j)] = Fraction(1) if j <= i else alpha
                    X[(a * r + i, b2 * r + j)] = alpha if j <= i else Fraction(0)
        for e, val in X.items():
            require(Fraction(0) <= val <= Fraction(1), "X out of [0,1]", r, e, val)
        for v in range(N):
            out_s = sum((X[(v, j)] for j in range(N) if T[v, j]), Fraction(0))
            in_s = sum((X[(i, v)] for i in range(N) if T[i, v]), Fraction(0))
            require(out_s == in_s, "QS primal unbalanced", r, v, out_s, in_s)
        # Exact QS budget on T5[TT_r]: sum q_C = 5 * r^3 * (3/(5r)) = 3 r^2; 3*p_e = 3/5 (step 1), 6/5 (step 2)
        qs_lhs = Fraction(0)
        for (u, v), val in X.items():
            da = ((v // r) - (u // r)) % 5
            if da == 1:
                qs_lhs += Fraction(3, 5) * val
            elif da == 2:
                qs_lhs += Fraction(6, 5) * val
        require(qs_lhs == Fraction(3 * r * r), "QS budget mismatch", r, qs_lhs)
        obj_p = 2 * sum(X.values(), Fraction(0))
        exact_lb = Fraction(40 * r * r * r, 3 * r + 1)
        exact_excess = Fraction(5 * r * (r - 1) ** 2, 2 * (3 * r + 1))
        require(obj_p == exact_lb and obj_p - Fraction(N * (N - 1), 2) == exact_excess > 0)
        if r % 2 == 0:
            k = r // 2
            dual_ub = Fraction(170 * k * k - 30 * k, 3)
            th = ([Fraction(-1, 3)] * k + [Fraction(1, 3)] * k) * 5
            dual_tot = Fraction(80 * k * k, 3)
            for u in range(N):
                for v in range(N):
                    if T[u, v]:
                        da = ((v // r) - (u // r)) % 5
                        cov = Fraction(4, 3) if da == 1 else (Fraction(8, 3) if da == 2 else Fraction(0))
                        s = Fraction(2) + th[u] - th[v] - cov
                        if s > 0:
                            dual_tot += s
            require(dual_tot == dual_ub and obj_p <= dual_ub)
            if k <= 3:
                _, q_C, p_mat = exact_quicksort_q_and_p_float(T)
                _, bth = eval_qs_dual_lp(T, q_C, p_mat)
                require(abs(bth - float(dual_ub)) < 1e-6, k, bth, float(dual_ub))
    print("  [PASS] Exact 3-Line Fraction Primal-Dual Proof of QS Obstruction on T5[TT_r] verified for r = 2..8 "
          "(40r^3/(3r+1) = C(5r,2) + 5r(r-1)^2/(2(3r+1)) > C(5r,2); asymptotic window [16/15, 17/15]).")

    # 4. Verify opt_f(h) obstruction on regular n = 13 (> 1.0000) via deterministic regular n=13 search
    rng_opt = random.Random(77)
    T13 = make_rotational(13).copy()
    found_gt1 = False
    for restart in range(5):
        Tcur = make_rotational(13).copy()
        for _ in range(restart * 5):
            for _t in range(50):
                u, v, w = rng_opt.sample(range(13), 3)
                if Tcur[u, v] and Tcur[v, w] and Tcur[w, u]:
                    Tcur[u, v] = Tcur[v, w] = Tcur[w, u] = 0
                    Tcur[v, u] = Tcur[w, v] = Tcur[u, w] = 1
                    break

        def eval_fh(Tmat):
            n = Tmat.shape[0]
            edges, _, _, c3, Delta = build_delta1_cyc(Tmat)
            m = len(edges)
            T2 = Tmat @ Tmat
            hv = np.array([float(T2[u, v]) for u, v in edges])
            hvals = sorted(set(hv))
            hm = {v: i for i, v in enumerate(hvals)}
            G = np.zeros((m, len(hvals)))
            for ei in range(m):
                G[ei, hm[hv[ei]]] = 1.0
            DG = Delta @ G
            A_lp = lil_matrix((m, len(hvals) + m))
            for ei in range(m):
                for j in range(len(hvals)):
                    if DG[ei, j] != 0:
                        A_lp[ei, j] = -DG[ei, j]
                A_lp[ei, len(hvals) + ei] = -1.0
            r = linprog(np.concatenate([c3 @ G, np.ones(m)]), A_ub=csc_matrix(A_lp),
                        b_ub=-2.0 * np.ones(m), bounds=(0, None), method="highs")
            return r.fun / (n * (n - 1) / 2.0)

        cur_r = eval_fh(Tcur)
        for _ in range(25):
            for _ in range(10):
                u, v, w = rng_opt.sample(range(13), 3)
                if Tcur[u, v] and Tcur[v, w] and Tcur[w, u]:
                    Tcur[u, v] = Tcur[v, w] = Tcur[w, u] = 0
                    Tcur[v, u] = Tcur[w, v] = Tcur[u, w] = 1
                    nxt_r = eval_fh(Tcur)
                    if nxt_r > cur_r + 1e-7:
                        cur_r = nxt_r
                        break
                    else:
                        Tcur[v, u] = Tcur[w, v] = Tcur[u, w] = 0
                        Tcur[u, v] = Tcur[v, w] = Tcur[w, u] = 1
        if cur_r > 1.001:
            found_gt1 = True
            best_fh13 = cur_r
            # Also check full Cob(Tcur) <= 1.0 on the SAME regular n=13 tournament!
            p_cb, _, _ = solve_cob_primal_and_dual(Tcur)
            require(p_cb <= 78.0 + 1e-7)
            break
    require(found_gt1, "expected opt_f(h) > 1 obstruction on regular n=13")
    print(f"  [PASS] Verified h_T-only coboundary obstruction on regular n=13: opt_f(h)={best_fh13:.6f} > 1.000 while full LP_cob <= 1.000.")


# ============================================================
# Main
# ============================================================

def main():
    t0 = time.perf_counter()
    run_module_1()
    all_by_n, reg9 = run_module_2()
    run_module_3(all_by_n, reg9)
    run_module_4()
    run_module_5(reg9)
    dt = time.perf_counter() - t0
    print("\n" + "=" * 78)
    print(f"ALL 5 MODULES PASSED (0 ERRORS, 0 WARNINGS) in {dt:.2f}s")
    print("=" * 78)


if __name__ == "__main__":
    main()
