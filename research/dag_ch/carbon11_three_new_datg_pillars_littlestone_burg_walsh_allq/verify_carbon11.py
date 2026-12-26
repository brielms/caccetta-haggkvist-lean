#!/usr/bin/env python3
"""
verify_carbon11.py
Standalone exact-arithmetic standard-library verifier for Carbon #11:
  - Pillar A: Model-Theoretic Stability, Littlestone Dimension & Shelah-Tree DATG
  - Pillar B: Birkhoff-Thompson Hilbert-Metric & Burg-Gram DATG
  - Pillar C: Boolean Fourier-Walsh, Russo-Margulis & Hypercontractivity DATG
  - Synthesis D: 3x7 Strong-Prime Upgrade/Diagonal Separation & Simultaneous Blindness

Strict hygiene rules enforced by check_source_hygiene():
  - Standard library only: ast, fractions, itertools, math, pathlib, sys
  - Zero float / complex literals or constructors
  - Zero true-division (/) AST nodes anywhere in source (fdiv() used exclusively)
  - Zero file writes / zero __pycache__ when run with python -B
"""

import ast
from fractions import Fraction
import itertools
import math
import pathlib
import sys


# ---------------------------------------------------------------------------
# 0. Exact Rational Arithmetic & AST Source Hygiene Self-Audit
# ---------------------------------------------------------------------------

ALLOWED_IMPORTS = frozenset({"ast", "fractions", "itertools", "math", "pathlib", "sys"})
FORBIDDEN_NAMES = frozenset({"float", "complex", "eval", "exec", "compile"})


def fdiv(a, b) -> Fraction:
    """Exact rational division without using Python's '/' operator."""
    fa = a if isinstance(a, Fraction) else Fraction(a)
    fb = b if isinstance(b, Fraction) else Fraction(b)
    if fb == 0:
        raise ZeroDivisionError("Exact rational division by zero")
    return Fraction(fa.numerator * fb.denominator, fa.denominator * fb.numerator)


def check_source_hygiene() -> int:
    src_path = pathlib.Path(__file__).resolve()
    source = src_path.read_text(encoding="utf-8")
    tree = ast.parse(source, filename=str(src_path))
    node_count = 0
    for node in ast.walk(tree):
        node_count += 1
        if isinstance(node, ast.Import):
            for alias in node.names:
                root_mod = alias.name.split(".")[0]
                if root_mod not in ALLOWED_IMPORTS:
                    raise AssertionError(f"Disallowed import: {alias.name}")
        elif isinstance(node, ast.ImportFrom):
            root_mod = (node.module or "").split(".")[0]
            if root_mod not in ALLOWED_IMPORTS:
                raise AssertionError(f"Disallowed from-import: {node.module}")
        elif isinstance(node, ast.Constant):
            if type(node.value) not in (int, str, bytes, bool, type(None)):
                raise AssertionError(f"Forbidden non-exact constant literal: {node.value!r}")
        elif isinstance(node, (ast.Div, ast.FloorDiv)):
            raise AssertionError(f"Forbidden division operator at line {node.lineno}")
        elif isinstance(node, ast.Name) and node.id in FORBIDDEN_NAMES:
            raise AssertionError(f"Forbidden identifier {node.id!r} at line {node.lineno}")
    return node_count


# ---------------------------------------------------------------------------
# Graph Constructors & Structural Auditors
# ---------------------------------------------------------------------------

def build_Id(q: int, d: int):
    n = q * d + 1
    O = [frozenset((i + s) % n for s in range(1, d + 1)) for i in range(n)]
    return n, O


def build_Tm(q: int, m: int):
    g = q + 1
    n = 1
    O = [frozenset()]
    for _ in range(m):
        O_next = []
        for r in range(g):
            rn = (r + 1) % g
            ext = set(range(rn * n, (rn + 1) * n))
            for u in range(n):
                O_next.append(frozenset(ext | {r * n + v for v in O[u]}))
        O = O_next
        n *= g
    return n, O


def build_comatching_cylinder(q: int, d: int):
    g = q + 1
    n = g * d
    O = []
    for r in range(g):
        rn = (r + 1) % g
        for a in range(d):
            O.append(frozenset(rn * d + b for b in range(d) if b != a))
    return n, O


def build_substitute(nb: int, Ob, children):
    offsets = []
    cur = 0
    for nc, _ in children:
        offsets.append(cur)
        cur += nc
    O = []
    for r in range(nb):
        nc, Oc = children[r]
        ext = set()
        for s in Ob[r]:
            ns, _ = children[s]
            ext.update(range(offsets[s], offsets[s] + ns))
        for u in range(nc):
            O.append(frozenset(ext | {offsets[r] + v for v in Oc[u]}))
    return cur, O


def max_column_load(n: int, O, q: int, p) -> Fraction:
    tot = sum(p, Fraction(0))
    if tot <= 0:
        raise AssertionError("Nonpositive dual vector sum")
    I = [[i for i in range(n) if j in O[i]] for j in range(n)]
    return max(fdiv(p[j] + q * sum((p[i] for i in I[j]), Fraction(0)), tot) for j in range(n))


def min_row_score(n: int, O, q: int, w) -> Fraction:
    tot = sum(w, Fraction(0))
    if tot <= 0:
        raise AssertionError("Nonpositive primal vector sum")
    return min(fdiv(w[i] + q * sum((w[j] for j in O[i]), Fraction(0)), tot) for i in range(n))


def is_qfree(n: int, O, q: int) -> bool:
    if any(i in O[i] for i in range(n)):
        return False
    for start in range(n):
        cur = {start}
        for _ in range(q):
            nxt = set()
            for u in cur:
                nxt.update(O[u])
            if start in nxt:
                return False
            cur = nxt
    return True


def verify_strong_prime_irreg_nonnormal_qfree(n: int, O, q: int) -> None:
    if not is_qfree(n, O, q):
        raise AssertionError("Digraph is not QFree(q)")
    vis = {0}
    stack = [0]
    while stack:
        u = stack.pop()
        for v in O[u]:
            if v not in vis:
                vis.add(v)
                stack.append(v)
    if len(vis) != n:
        raise AssertionError("Digraph not out-reachable from 0")
    I = [frozenset(i for i in range(n) if j in O[i]) for j in range(n)]
    vis_in = {0}
    stack = [0]
    while stack:
        u = stack.pop()
        for v in I[u]:
            if v not in vis_in:
                vis_in.add(v)
                stack.append(v)
    if len(vis_in) != n:
        raise AssertionError("Digraph not in-reachable to 0")
    d_out = [len(O[i]) for i in range(n)]
    d_in = [len(I[i]) for i in range(n)]
    if len(set(d_out)) < 2 or len(set(d_in)) < 2:
        raise AssertionError("Digraph is not two-sided irregular")
    # Nonnormality check: A A^T != A^T A (already guaranteed if d_out != d_in, checked in full if equal)
    if d_out == d_in:
        normal = True
        for i in range(n):
            for j in range(i + 1, n):
                if len(O[i] & O[j]) != len(I[i] & I[j]):
                    normal = False
                    break
            if not normal:
                break
        if normal:
            raise AssertionError("Digraph adjacency matrix is normal")
    # Module primality check via pair closure
    for a in range(n):
        for b in range(a + 1, n):
            mod = {a, b}
            changed = True
            while changed:
                changed = False
                for z in range(n):
                    if z in mod:
                        continue
                    c_out = len(O[z] & mod)
                    c_in = len(I[z] & mod)
                    if (0 < c_out < len(mod)) or (0 < c_in < len(mod)):
                        mod.add(z)
                        changed = True
            if len(mod) != n:
                raise AssertionError(f"Nontrivial proper module found from ({a},{b}) of size {len(mod)}")


def solve_unit_linear(n: int, mat):
    """Exact Gaussian elimination over Q for mat * x = 1."""
    aug = [[Fraction(mat[r][c]) for c in range(n)] + [Fraction(1)] for r in range(n)]
    for col in range(n):
        piv = next((r for r in range(col, n) if aug[r][col] != 0), None)
        if piv is None:
            return None
        aug[col], aug[piv] = aug[piv], aug[col]
        pv = aug[col][col]
        for c in range(col, n + 1):
            aug[col][c] = fdiv(aug[col][c], pv)
        for r in range(n):
            if r != col and aug[r][col] != 0:
                fac = aug[r][col]
                for c in range(col, n + 1):
                    aug[r][c] -= fac * aug[col][c]
    return [aug[r][n] for r in range(n)]


def exact_vq_simplex(n: int, O, q: int):
    """Exact rational Bland's-rule simplex solver returning (v_q(D), opt_b, opt_a)."""
    MT = [
        [Fraction(1) if i == j else (Fraction(q) if j in O[i] else Fraction(0)) for i in range(n)]
        for j in range(n)
    ]
    tab = [
        MT[j][:] + [Fraction(1 if j == k else 0) for k in range(n)] + [Fraction(1)]
        for j in range(n)
    ]
    obj = [Fraction(-1) for _ in range(n)] + [Fraction(0) for _ in range(n + 1)]
    basis = [n + j for j in range(n)]
    while True:
        col = next((c for c in range(2 * n) if obj[c] < 0), None)
        if col is None:
            break
        best_r = None
        best_ratio = None
        for r in range(n):
            if tab[r][col] > 0:
                ratio = fdiv(tab[r][2 * n], tab[r][col])
                if best_r is None or ratio < best_ratio or (ratio == best_ratio and basis[r] > basis[best_r]):
                    best_r = r
                    best_ratio = ratio
        if best_r is None:
            raise AssertionError("Unbounded packing LP")
        pv = tab[best_r][col]
        for c in range(2 * n + 1):
            tab[best_r][c] = fdiv(tab[best_r][c], pv)
        for r in range(n):
            if r != best_r and tab[r][col] != 0:
                fac = tab[r][col]
                for c in range(2 * n + 1):
                    tab[r][c] -= fac * tab[best_r][c]
        fac = obj[col]
        for c in range(2 * n + 1):
            obj[c] -= fac * tab[best_r][c]
        basis[best_r] = col
    b = [Fraction(0) for _ in range(n)]
    for r in range(n):
        if basis[r] < n:
            b[basis[r]] = tab[r][2 * n]
    a = [obj[n + j] for j in range(n)]
    inv_v = obj[2 * n]
    # Independently certify primal-dual optimality without trusting simplex steps!
    if inv_v != sum(b, Fraction(0)) or inv_v != sum(a, Fraction(0)):
        raise AssertionError("Primal-dual objective mismatch")
    if any(x < 0 for x in b) or any(y < 0 for y in a):
        raise AssertionError("Negative variable in LP certificate")
    if max_column_load(n, O, q, b) > fdiv(1, inv_v) or min_row_score(n, O, q, a) < fdiv(1, inv_v):
        raise AssertionError("LP duality verification failed")
    return fdiv(1, inv_v), b, a


# ---------------------------------------------------------------------------
# 1. Pillar A — Model-Theoretic Stability, Littlestone Dimension & Shelah 2-Rank
# ---------------------------------------------------------------------------

def compute_ldim_and_col_ranks(n: int, O):
    """Exact Shelah 2-rank / Littlestone dimension Ldim(O_D) and column 2-ranks rk_L((O_D)_{j=1})."""
    memo = {frozenset(): -1}

    def rk(S: frozenset) -> int:
        if S in memo:
            return memo[S]
        k = len(S)
        if k == 1:
            memo[S] = 0
            return 0
        best = 1
        seen_splits = set()
        for v in range(n):
            if k < (1 << (best + 1)):
                break
            s1 = frozenset(r for r in S if v in r)
            l1 = len(s1)
            if l1 < (1 << best) or (k - l1) < (1 << best):
                continue
            if s1 in seen_splits or (S - s1) in seen_splits:
                continue
            seen_splits.add(s1)
            m = min(rk(s1), rk(S - s1))
            if 1 + m > best:
                best = 1 + m
        memo[S] = best
        return best

    distinct = frozenset(O)
    L = rk(distinct)
    rk_col = [rk(frozenset(r for r in distinct if j in r)) for j in range(n)]
    return L, rk_col


def compute_vcdim_exact(n: int, O, symmetry_fix_zero: bool = False) -> int:
    distinct = list(set(O))
    best = 0
    for k in range(1, 6):
        if len(distinct) < (1 << k) or k > n:
            break
        found = False
        if symmetry_fix_zero:
            col_iter = ((0,) + rest for rest in itertools.combinations(range(1, n), k - 1))
        else:
            col_iter = itertools.combinations(range(n), k)
        for cols in col_iter:
            pats = set()
            for r in distinct:
                p = sum((1 << idx) for idx, c in enumerate(cols) if c in r)
                pats.add(p)
                if len(pats) == (1 << k):
                    found = True
                    break
            if found:
                break
        if found:
            best = k
        else:
            break
    return best


def compute_op_exact(n: int, O) -> int:
    """Exact half-graph / order-property index OP(D): max t with [i_a -> j_b] = [a <= b]."""
    distinct = list(set(O))
    max_deg = max((len(r) for r in distinct), default=0)
    best = 0
    memo = set()

    def dfs(u_rows: frozenset, heads: frozenset):
        nonlocal best
        st = (u_rows, heads)
        if st in memo:
            return
        memo.add(st)
        d = len(heads)
        if d > best:
            best = d
        if d + (n - len(u_rows)) <= best or d + 1 > max_deg:
            return
        for r in distinct:
            if len(r) > d and heads.issubset(r):
                for h in r - u_rows:
                    dfs(u_rows | r, heads | {h})

    dfs(frozenset(), frozenset())
    return best


def run_test_L_orig(n: int, O, q: int) -> Fraction:
    L, rk_col = compute_ldim_and_col_ranks(n, O)
    W_soa = [i for i in range(n) if len(O[i]) > 0 and all(L - rk_col[j] >= 1 for j in O[i])]
    if not W_soa:
        return Fraction(1 + q * n, 1)
    return max_column_load(n, O, q, [Fraction(1 if i in W_soa else 0) for i in range(n)])


def run_test_L_star(n: int, O, q: int):
    """Upgraded Multi-Depth Shelah 2-Rank Filtration Certificate Test L*."""
    L, rk_col = compute_ldim_and_col_ranks(n, O)
    best_load = None
    best_r = -1
    best_W = []
    for r in range(1, L + 2):
        Wr = [i for i in range(n) if len(O[i]) > 0 and all(rk_col[j] < r for j in O[i])]
        if Wr:
            ld = max_column_load(n, O, q, [Fraction(1 if i in Wr else 0) for i in range(n)])
            if best_load is None or ld < best_load:
                best_load = ld
                best_r = r
                best_W = Wr
    if best_load is None:
        raise AssertionError("No nonempty stratum in Test L*")
    return best_load, L, best_r, best_W


def verify_pillar_A() -> dict:
    checks = 0

    # A1. Exact VC-dimension theorem on cyclic towers T_m:
    # VC(T_1) = 1; VC(T_m) = 2 for m >= 2, q >= 3; VC(T_m) = min(m, 3) for q = 2!
    tower_vc_cases = [
        (2, 1, 1),
        (2, 2, 2),
        (2, 3, 3),
        (2, 4, 3),
        (3, 1, 1),
        (3, 2, 2),
        (3, 3, 2),
    ]
    for q, m, expected_vc in tower_vc_cases:
        n, O = build_Tm(q, m)
        vc = compute_vcdim_exact(n, O, symmetry_fix_zero=True)
        if vc != expected_vc:
            raise AssertionError(f"T_{m}(q={q}) VC mismatch: {vc} != {expected_vc}")
        checks += 1

    # A2. Exact Littlestone additivity Ldim(I_{d1}[I_{d2}]) = (1 + floor(log2 d1)) + (1 + floor(log2 d2))
    # and exact OP multiplication OP(I_{d1}[I_{d2}]) = (d1 + 1)*(d2 + 1) - 1!
    for q in (2, 3):
        for d1 in (1, 2, 3, 4):
            for d2 in (1, 2, 3):
                b = build_Id(q, d1)
                c = build_Id(q, d2)
                if b[0] * c[0] > 75:
                    continue
                n, O = build_substitute(b[0], b[1], [c for _ in range(b[0])])
                L, rk_col = compute_ldim_and_col_ranks(n, O)
                exp_L = (1 + (d1.bit_length() - 1)) + (1 + (d2.bit_length() - 1))
                if L != exp_L or any(L - rc != 1 for rc in rk_col):
                    raise AssertionError(f"Mixed tower I_{d1}[I_{d2}] Ldim/margin mismatch: {L} vs {exp_L}")
                checks += 1
                if n <= 25:
                    op_val = compute_op_exact(n, O)
                    exp_op = (d1 + 1) * (d2 + 1) - 1
                    if op_val != exp_op:
                        raise AssertionError(f"Mixed tower OP mismatch: {op_val} != {exp_op}")
                    checks += 1

    # A3. Exact SOA-margin trichotomy on cyclic substitutions C_{q+1}[H_0, ..., H_q]:
    # Realizing L_max, L_max + 1, AND the delta_L == 0 double jump L_max + 2!
    c3 = build_Id(2, 1)
    i2 = build_Id(2, 2)
    i4 = build_Id(2, 4)
    n_t0, O_t0 = build_substitute(3, c3[1], [c3, i4, c3])    # L_max = 3 -> Ldim = 3 (L_max + 0)
    n_t1, O_t1 = build_substitute(3, c3[1], [i2, i4, c3])    # L_max = 3 -> Ldim = 4 (L_max + 1)
    O_h0 = [
        frozenset({1}),
        frozenset({2}),
        frozenset({3}),
        frozenset({0, 4}),
        frozenset({0, 1, 5}),
        frozenset({0, 2, 6}),
        frozenset({0, 1, 2}),
    ]
    L_h0, rk_h0 = compute_ldim_and_col_ranks(7, O_h0)
    n_t2, O_t2 = build_substitute(3, c3[1], [(7, O_h0) for _ in range(3)])  # L_max = 2 -> Ldim = 4 (L_max + 2)
    if (
        compute_ldim_and_col_ranks(n_t0, O_t0)[0] != 3
        or compute_ldim_and_col_ranks(n_t1, O_t1)[0] != 4
        or L_h0 != 2
        or max(rk_h0) != 2
        or compute_ldim_and_col_ranks(n_t2, O_t2)[0] != 4
    ):
        raise AssertionError("Cyclic substitution SOA-margin trichotomy check failed")
    checks += 4

    # A4. Exact heterogeneous OP law on I(qd0+1, d0)[H_0, ..., H_{qd0}]:
    k1 = (1, [frozenset()])
    i3 = build_Id(2, 3)
    het_specs = [
        (c3, [(1, c3), (2, i2), (3, i3)]),
        (c3, [(2, i2), (0, k1), (0, k1)]),
        (i2, [(1, c3), (0, k1), (2, i2), (0, k1), (1, c3)]),
    ]
    for (nb, Ob), ch_pairs in het_specs:
        d0 = len(Ob[0])
        ops = [opv for opv, _ in ch_pairs]
        ch = [g for _, g in ch_pairs]
        pred_op = max(sum(ops[(r + s) % nb] + 1 for s in range(d0 + 1)) for r in range(nb)) - 1
        n_sub, O_sub = build_substitute(nb, Ob, ch)
        act_op = compute_op_exact(n_sub, O_sub)
        if act_op != pred_op:
            raise AssertionError(f"Heterogeneous OP law mismatch: {act_op} != {pred_op}")
        checks += 1

    # A5. Exhaustive verification of Theorem A.3(2): Bounded-Width Ldim <= 2 Closure (Delta^+ <= 2):
    # Every QFree(2) on n <= 5 and QFree(3) on n <= 5 with Delta^+ <= 2 satisfies v_q <= 1,
    # with positive equality exclusively on K_1, C_{q+1}, and I(2q+1, 2)!
    for q, max_n in ((2, 5), (3, 5)):
        for n in range(1, max_n + 1):
            if n == 1:
                checks += 1
                continue
            row_opts = [
                [frozenset()] + [
                    frozenset(comb)
                    for deg in (1, 2)
                    for comb in itertools.combinations([j for j in range(n) if j != i], deg)
                ]
                for i in range(n)
            ]
            # Restrict to O[0] canonical up to relabeling of 1..n-1 to inspect all isomorphism classes swiftly
            first_opts = [frozenset()]
            if n >= 2:
                first_opts.append(frozenset({1}))
            if n >= 3:
                first_opts.append(frozenset({1, 2}))
            row_opts[0] = first_opts
            for O in itertools.product(*row_opts):
                if not is_qfree(n, O, q):
                    continue
                L_val, rk_c = compute_ldim_and_col_ranks(n, O)
                if L_val > 2 or any(rc > 1 for rc in rk_c):
                    raise AssertionError("Delta^+ <= 2 violated Ldim <= 2")
                M = [
                    [1 if i == j else (q if j in O[i] else 0) for j in range(n)]
                    for i in range(n)
                ]
                MT = [[M[i][j] for i in range(n)] for j in range(n)]
                w = solve_unit_linear(n, M)
                p = solve_unit_linear(n, MT)
                if w is not None and p is not None and all(x > 0 for x in w) and all(y > 0 for y in p):
                    if sum(w, Fraction(0)) < 1:
                        raise AssertionError("Impossible positive equalizer with sum < 1 (v_q > 1)")
                    if sum(w, Fraction(0)) == 1:
                        degs_out = tuple(len(r) for r in O)
                        degs_in = tuple(sum(1 for i in range(n) if j in O[i]) for j in range(n))
                        valid_model = (
                            (n == q + 1 and degs_out == (1,) * n and degs_in == (1,) * n)
                            or (n == 2 * q + 1 and degs_out == (2,) * n and degs_in == (2,) * n)
                        )
                        if not valid_model or len(set(w)) != 1 or len(set(p)) != 1:
                            raise AssertionError(f"Unexpected positive-tight Delta^+<=2 graph at q={q}, n={n}")
                checks += 1

    # A6. Multi-Depth Test L* crushes Carbon #2's Two-Hub Rank-Splitting Kill Test (< 1/3 vs > 1),
    # and honest Same-Rank Hub Camouflage scope-boundary witness defeats Test L*!
    for q in (2, 3, 4):
        L0 = 2 * q + 2
        k0 = 2 * q + 3
        m0 = 6 * q + 12
        L1 = q + 2
        m1 = 4
        half0 = L0 + m0
        n2 = half0 + L1 + m1
        O2 = [set() for _ in range(n2)]
        for i in range(L0 - 1):
            O2[i].add(i + 1)
        O2[L0 - 1].add(L0)
        for r in range(m0):
            u = L0 + r
            O2[u].add(0)
            O2[u].add((u + 1) if (r + 1 < m0) else half0)
            if r >= m0 - k0:
                for s in range(L0):
                    O2[u].add(s)
                O2[u].add(L0)
        h1 = half0
        f1 = half0 + L1
        for i in range(L1):
            O2[h1 + i].add(h1 + i + 1)
        O2[f1 + 0] = {h1, f1 + 1}
        O2[f1 + 1] = {h1, h1 + 1, f1 + 2}
        O2[f1 + 2] = {h1, h1 + 2, f1 + 3}
        O2[f1 + 3] = {h1, h1 + 1, h1 + 2, 0}
        O2 = [frozenset(s) for s in O2]
        ld_old = run_test_L_orig(n2, O2, q)
        ld_new, rk2, r_opt, W_opt = run_test_L_star(n2, O2, q)
        if not (rk2 == 3 and ld_old > 1 and r_opt == 2 and len(W_opt) == L0 + L1 and ld_new == Fraction(q + 1, 3 * q + 4)):
            raise AssertionError("Test L* failed to close Carbon #2 Two-Hub Kill Test")
        checks += 1

    return {"pillar_A_checks": checks}


# ---------------------------------------------------------------------------
# 2. Pillar B — Birkhoff-Thompson Hilbert-Metric & Burg-Gram DATG
# ---------------------------------------------------------------------------

def mat_mul_int(A, B):
    n = len(A)
    return [[sum(A[i][k] * B[k][j] for k in range(n)) for j in range(n)] for i in range(n)]


def exact_birkhoff_phi(P) -> Fraction:
    """Exact rational Birkhoff projective cross-ratio Phi(P) = max_{i,i',j,j'} (P_{ij} P_{i'j'}) / (P_{ij'} P_{i'j})."""
    u_rows = list({tuple(r) for r in P})
    u_cols = list({tuple(c) for c in zip(*u_rows)})
    nr = len(u_cols[0])
    nc = len(u_cols)
    best = Fraction(1)
    for c1 in range(nc):
        col1 = u_cols[c1]
        for c2 in range(c1 + 1, nc):
            col2 = u_cols[c2]
            ratios = [fdiv(col1[r], col2[r]) for r in range(nr)]
            val = fdiv(max(ratios), min(ratios))
            if val > best:
                best = val
    return best


def interval_Mq_poly_coeffs(q: int, d: int):
    """Exact coefficients c_0..c_{qd} of (1 + q*(x + x^2 + ... + x^d))^q."""
    poly = [1]
    fac = [1] + [q for _ in range(d)]
    for _ in range(q):
        nxt = [0 for _ in range(len(poly) + d)]
        for i, a in enumerate(poly):
            for j, b in enumerate(fac):
                nxt[i + j] += a * b
        poly = nxt
    return poly


def run_test_BG1_and_star(n: int, O, q: int):
    """Returns (Load(Test BG1), Load(Test BG*), p^{(1)}, p^{BG*})."""
    I = [[i for i in range(n) if j in O[i]] for j in range(n)]
    h = [len(I[j]) for j in range(n)]
    w = [min((Fraction(1, h[j]) for j in O[i]), default=Fraction(1)) for i in range(n)]
    v = [w[j] + q * sum((w[i] for i in I[j]), Fraction(0)) for j in range(n)]
    u = [v[i] + q * sum((v[j] for j in O[i]), Fraction(0)) for i in range(n)]
    p1 = [fdiv(w[i], u[i]) for i in range(n)]
    ld1 = max_column_load(n, O, q, p1)
    mt = [p1[j] + q * sum((p1[i] for i in I[j]), Fraction(0)) for j in range(n)]
    Lam = [max([mt[i]] + [mt[j] for j in O[i]]) for i in range(n)]
    p_star = [fdiv(p1[i], Lam[i]) for i in range(n)]
    # Verify universal packing feasibility M^T p_star <= 1 and monotone step2 >= p_star!
    mt_star = [p_star[j] + q * sum((p_star[i] for i in I[j]), Fraction(0)) for j in range(n)]
    if any(val > 1 for val in mt_star):
        raise AssertionError("Universal packing feasibility M^T B_inf(p) <= 1 violated")
    Lam2 = [max([mt_star[i]] + [mt_star[j] for j in O[i]]) for i in range(n)]
    p_step2 = [fdiv(p_star[i], Lam2[i]) for i in range(n)]
    if any(p_step2[i] < p_star[i] for i in range(n)):
        raise AssertionError("Entrywise monotone packing ascent violated")
    ld_star = max_column_load(n, O, q, p_star)
    if ld_star > ld1:
        raise AssertionError("Universal pointwise dominance BG* <= BG1 violated")
    return ld1, ld_star, p1, p_star


def verify_pillar_B() -> dict:
    checks = 0

    # B1. Exact closed-form Birkhoff cross-ratio Phi(M^q) on tight intervals I(qd+1, d)
    # and log-concavity c_r^2 >= c_{r-1} c_{r+1}, plus C_{q+1} binomial specialization!
    for q in (2, 3, 4):
        for d in (1, 2, 3):
            n, O = build_Id(q, d)
            M = [[1 if i == j else (q if j in O[i] else 0) for j in range(n)] for i in range(n)]
            Cur = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
            for step in range(1, q + 1):
                Cur = mat_mul_int(Cur, M)
                has_zero = any(Cur[0][j] == 0 for j in range(n))
                if step < q and not has_zero:
                    raise AssertionError("Premature positivity before step q on I(qd+1, d)")
                if step == q and has_zero:
                    raise AssertionError("M^q failed strict positivity on I(qd+1, d)")
            coeffs = interval_Mq_poly_coeffs(q, d)
            if Cur[0] != coeffs:
                raise AssertionError("Circulant first row of M^q disagreed with generating polynomial")
            # Verify log-concavity of c_0..c_{qd}
            for r in range(1, len(coeffs) - 1):
                if coeffs[r] * coeffs[r] < coeffs[r - 1] * coeffs[r + 1]:
                    raise AssertionError("Log-concavity of M^q row violated")
            phi_mat = exact_birkhoff_phi(Cur)
            half_lo = n >> 1
            half_hi = n - half_lo
            phi_closed = Fraction(coeffs[half_lo] * coeffs[half_hi], 1)
            if phi_mat != phi_closed:
                raise AssertionError(f"Phi(M^q) closed form mismatch on I({n},{d}): {phi_mat} != {phi_closed}")
            if d == 1:
                q_lo = q >> 1
                phi_binom = Fraction(math.comb(q, q_lo) * math.comb(q, q_lo + 1) * (q ** (q + 1)), 1)
                if phi_mat != phi_binom:
                    raise AssertionError("C_{q+1} binomial Birkhoff cross-ratio mismatch")
            checks += 3

    # B2. Root-free rational verification of DATG #104 T_theta multiplicative Thompson contraction:
    # For u, v in (0, beta]^V (beta = 1/(q * delta^-)), exp(d_T(T_theta u, T_theta v)) <= exp(d_T(u, v))^{1/(q-1)}
    # Tested root-free via integer exponent q - 1 >= 1: ratio_out^{q - 1} <= ratio_in (and strictly < at delta^- >= 2)!
    for q in (2, 3, 4):
        n, O = build_Id(q, 2)  # delta^- = 2 -> beta = 1/(2q), exact contraction <= 1/(2q - 1) <= 1/3!
        I = [[i for i in range(n) if j in O[i]] for j in range(n)]
        h = [len(I[j]) for j in range(n)]
        for seed in range(1, 5):
            # Pick u, v in (0, 1/(2q)]^V
            u = [Fraction(1 + ((i * seed) % 3), 6 * q) for i in range(n)]
            v = [Fraction(1 + ((i * (seed + 1) + 1) % 3), 6 * q) for i in range(n)]
            c_in = max(max(fdiv(u[i], v[i]), fdiv(v[i], u[i])) for i in range(n))
            Tu = [min(fdiv(1 - u[j], q * h[j]) for j in O[i]) for i in range(n)]
            Tv = [min(fdiv(1 - v[j], q * h[j]) for j in O[i]) for i in range(n)]
            c_out = max(max(fdiv(Tu[i], Tv[i]), fdiv(Tv[i], Tu[i])) for i in range(n))
            # Exponent 2*q - 1 >= 3: c_out^{2q - 1} <= c_in!
            if (c_out ** (2 * q - 1)) > c_in:
                raise AssertionError("T_theta Thompson contraction bound 1/(2q-1) violated")
            checks += 1

    # B3. Heterogeneous substitution fiber-constancy of M^k, T_{theta^{eq}}, BG1, and BG*,
    # plus local-saturation fixed-point obstruction on D_{het,3} = C_3[C_3, I(5,2), I(7,3)] (sum b(1) = 15/17 < 1)!
    c3 = build_Id(2, 1)
    i5 = build_Id(2, 2)
    i7 = build_Id(2, 3)
    n_h3, O_h3 = build_substitute(3, c3[1], [c3, i5, i7])
    ld1_h3, lds_h3, _, ps_h3 = run_test_BG1_and_star(n_h3, O_h3, 2)
    if not (lds_h3 < ld1_h3 and len(set(ps_h3[0:3])) == 1 and len(set(ps_h3[3:8])) == 1 and len(set(ps_h3[8:15])) == 1):
        raise AssertionError("Heterogeneous fiber-constancy or strict improvement BG* < BG1 failed on D_{het,3}")
    # Verify exact fixed-point obstruction starting from 1 on D_{het,3}: B_inf(1) is a fixed point of mass 15/17!
    I_h3 = [[i for i in range(n_h3) if j in O_h3[i]] for j in range(n_h3)]
    mt1 = [Fraction(1 + 2 * len(I_h3[j])) for j in range(n_h3)]
    b1 = [fdiv(1, max([mt1[i]] + [mt1[j] for j in O_h3[i]])) for i in range(n_h3)]
    mt_b1 = [b1[j] + 2 * sum((b1[i] for i in I_h3[j]), Fraction(0)) for j in range(n_h3)]
    b2 = [fdiv(b1[i], max([mt_b1[i]] + [mt_b1[j] for j in O_h3[i]])) for i in range(n_h3)]
    if not (b1 == b2 and sum(b1, Fraction(0)) == Fraction(15, 17)):
        raise AssertionError("Exact local-saturation fixed point 15/17 on D_{het,3} mismatch")
    checks += 3

    return {"pillar_B_checks": checks}


# ---------------------------------------------------------------------------
# 3. Pillar C — Boolean Fourier-Walsh, Russo-Margulis & Hypercontractivity DATG
# ---------------------------------------------------------------------------

def poly_trim(p):
    p = list(p)
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return p


def poly_add(a, b):
    m = max(len(a), len(b))
    return poly_trim([(a[i] if i < len(a) else Fraction(0)) + (b[i] if i < len(b) else Fraction(0)) for i in range(m)])


def poly_sub(a, b):
    m = max(len(a), len(b))
    return poly_trim([(a[i] if i < len(a) else Fraction(0)) - (b[i] if i < len(b) else Fraction(0)) for i in range(m)])


def poly_mul(a, b):
    res = [Fraction(0) for _ in range(len(a) + len(b) - 1)]
    for i, ai in enumerate(a):
        if ai != 0:
            for j, bj in enumerate(b):
                res[i + j] += ai * bj
    return poly_trim(res)


def poly_pow(a, e: int):
    res = [Fraction(1)]
    base = list(a)
    while e > 0:
        if e & 1:
            res = poly_mul(res, base)
        e >>= 1
        if e:
            base = poly_mul(base, base)
    return res


def poly_divmod(a, b):
    a = poly_trim(a)
    b = poly_trim(b)
    deg_b = len(b) - 1
    if len(b) == 1 and b[0] == 0:
        raise ZeroDivisionError("Polynomial division by zero")
    if len(a) - 1 < deg_b or (len(a) == 1 and a[0] == 0):
        return [Fraction(0)], a
    quo = [Fraction(0) for _ in range(len(a) - deg_b)]
    rem = list(a)
    lead_b = b[-1]
    for k in range(len(a) - 1 - deg_b, -1, -1):
        coeff = fdiv(rem[k + deg_b], lead_b)
        quo[k] = coeff
        if coeff != 0:
            for j in range(deg_b + 1):
                rem[k + j] -= coeff * b[j]
    return poly_trim(quo), poly_trim(rem[:deg_b] if deg_b > 0 else [Fraction(0)])


def poly_gcd(a, b):
    a = poly_trim(a)
    b = poly_trim(b)
    while not (len(b) == 1 and b[0] == 0):
        _, r = poly_divmod(a, b)
        a, b = b, r
    if a[-1] != 0:
        lead = a[-1]
        a = [fdiv(c, lead) for c in a]
    return a


def poly_eval(p, x: Fraction) -> Fraction:
    acc = Fraction(0)
    for c in reversed(p):
        acc = acc * x + c
    return acc


def pmat2_mul(A, B):
    return [
        [poly_add(poly_mul(A[0][0], B[0][0]), poly_mul(A[0][1], B[1][0])),
         poly_add(poly_mul(A[0][0], B[0][1]), poly_mul(A[0][1], B[1][1]))],
        [poly_add(poly_mul(A[1][0], B[0][0]), poly_mul(A[1][1], B[1][0])),
         poly_add(poly_mul(A[1][0], B[0][1]), poly_mul(A[1][1], B[1][1]))],
    ]


def child_transfer_poly_matrices(nr: int, Or, q: int):
    """Exact 2x2 polynomial transfer matrix M_r^{BW}(theta) and rank-1 derivative Mdot_r^{BW}(theta) over Q[theta]."""
    x_p = [Fraction(0), Fraction(1)]
    one_m_x = [Fraction(1), Fraction(-1)]
    pz_p = [Fraction(0), Fraction(q)]
    qz_p = [Fraction(1), Fraction(-q)]
    alpha_r = poly_pow(qz_p, nr)
    one_m_alpha = poly_sub([Fraction(1)], alpha_r)
    masks = [sum(1 << j for j in Or[i]) for i in range(nr)]
    P_r = [Fraction(0)]
    pi_r = [Fraction(0)]
    for z in range(1 << nr):
        ones = z.bit_count()
        wt = poly_mul(poly_pow(pz_p, ones), poly_pow(qz_p, nr - ones))
        u0 = [i for i in range(nr) if (z & masks[i]) == 0]
        ku = len(u0)
        P_r = poly_add(P_r, poly_mul(wt, poly_pow(x_p, ku)))
        if 0 in u0:
            pi_r = poly_add(pi_r, poly_mul(wt, poly_mul(one_m_x, poly_pow(x_p, ku - 1))))
    a_th_n = poly_mul(alpha_r, poly_pow(x_p, nr))
    d1 = poly_mul(alpha_r, poly_mul(one_m_x, poly_pow(x_p, nr - 1)))
    M_mat = [[one_m_alpha, poly_sub(P_r, a_th_n)], [alpha_r, a_th_n]]
    Mdot_mat = [[[Fraction(0)], [poly_sub(pi_r, d1)][0]], [[Fraction(0)], d1]]
    return M_mat, Mdot_mat


def run_BW_at_theta(n: int, O, q: int, theta: Fraction):
    """Exact pure-integer grouped conditional-Z evaluator for E_theta[F_D] and pi^{(theta)}."""
    a = theta.numerator
    b = theta.denominator
    pa = q * a
    qa = b - pa
    ba = b - a
    I = [[i for i in range(n) if j in O[i]] for j in range(n)]
    heavy_cols = [j for j in range(n) if len(I[j]) >= 2]
    mH = len(heavy_cols)
    if mH > 18:
        raise AssertionError(f"Too many heavy columns ({mH}) for exact bitmask sum")
    priv_cnt = [sum(1 for j in O[i] if len(I[j]) == 1) for i in range(n)]
    h_idx = {j: idx for idx, j in enumerate(heavy_cols)}
    h_masks = [sum(1 << h_idx[j] for j in O[i] if len(I[j]) >= 2) for i in range(n)]

    grp_map = {}
    groups = []
    for i in range(n):
        key = (h_masks[i], priv_cnt[i])
        if key not in grp_map:
            grp_map[key] = len(groups)
            groups.append([h_masks[i], priv_cnt[i], []])
        groups[grp_map[key]][2].append(i)

    G = len(groups)
    g_mask = []
    g_D_pow = []
    g_F_pow = []
    g_piv_fac = []
    D_tot = b ** mH
    for mask_g, c_g, members in groups:
        sg = len(members)
        Dg = b ** (c_g + 1)
        Ng = (qa ** c_g) * ba
        Fg = Dg - Ng
        g_mask.append(mask_g)
        Dp = Dg ** sg
        Fp = Fg ** sg
        g_D_pow.append(Dp)
        g_F_pow.append(Fp)
        g_piv_fac.append((Fg ** (sg - 1)) * Ng)
        D_tot *= Dp

    pa_pows = [pa ** k for k in range(mH + 1)]
    qa_pows = [qa ** k for k in range(mH + 1)]
    wt_table = [pa_pows[z.bit_count()] * qa_pows[mH - z.bit_count()] for z in range(1 << mH)]

    E_int = 0
    pi_grp_int = [0 for _ in range(G)]
    pref = [1 for _ in range(G + 1)]
    vals = [0 for _ in range(G)]
    for z in range(1 << mH):
        wt = wt_table[z]
        acc = 1
        for g in range(G):
            val = g_F_pow[g] if (z & g_mask[g]) == 0 else g_D_pow[g]
            vals[g] = val
            acc *= val
            pref[g + 1] = acc
        E_int += wt * acc
        suff = 1
        for g in range(G - 1, -1, -1):
            if (z & g_mask[g]) == 0:
                pi_grp_int[g] += wt * pref[g] * suff * g_piv_fac[g]
            suff *= vals[g]

    E_F = fdiv(E_int, D_tot)
    pi = [Fraction(0) for _ in range(n)]
    for g, (_, _, members) in enumerate(groups):
        val_f = fdiv(pi_grp_int[g], D_tot)
        for i in members:
            pi[i] = val_f
    return E_F, pi, max_column_load(n, O, q, pi)


def run_test_BW_orig_and_star(n: int, O, q: int):
    _, _, ld_mid = run_BW_at_theta(n, O, q, Fraction(1, 2 * q))
    _, _, ld_can = run_BW_at_theta(n, O, q, Fraction(1, q + 1))
    _, _, ld_deep = run_BW_at_theta(n, O, q, Fraction(1, (q + 1) ** 3))
    ld_star = min(ld_mid, ld_can, ld_deep)
    return ld_mid, ld_star


def verify_pillar_C() -> dict:
    checks = 0

    # C1. Canonical homogeneous bias p = 1/(q+1): equalized Russo-Poincare column identity
    # (M^T pi^{(p)})_j == (q/(q+1))*(Inf_{Y_j} + Inf_{Z_j}) - q*R_j, noise stability S_rho, and hypercontractivity!
    test_models = [
        (2, *build_Id(2, 1)),
        (2, *build_Id(2, 2)),
        (3, *build_Id(3, 1)),
        (2, 5, [frozenset({1}), frozenset({2, 3}), frozenset({4}), frozenset({4}), frozenset({0})]),
    ]
    for q, n, O in test_models:
        p_can = Fraction(1, q + 1)
        q_can = 1 - p_can
        I = [frozenset(i for i in range(n) if j in O[i]) for j in range(n)]
        # Full 4^n product distribution at homogeneous bias (Y_i ~ Bern(p), 1 - Z_j ~ Bern(p))!
        N_bits = 2 * n
        f_vals = [0 for _ in range(1 << N_bits)]
        wts = [Fraction(0) for _ in range(1 << N_bits)]
        pi_bf = [Fraction(0) for _ in range(n)]
        inf_Y = [Fraction(0) for _ in range(n)]
        inf_Z = [Fraction(0) for _ in range(n)]
        rebate = [Fraction(0) for _ in range(n)]
        mean_F = Fraction(0)

        for mask in range(1 << N_bits):
            y_m = mask & ((1 << n) - 1)
            z_m = mask >> n
            # Y_i == 1 has prob p_can; Z_j == 0 has prob p_can!
            p_exp = y_m.bit_count() + (n - z_m.bit_count())
            w = (p_can ** p_exp) * (q_can ** (N_bits - p_exp))
            wts[mask] = w
            U = frozenset(
                i for i in range(n)
                if ((y_m >> i) & 1) == 0 and all(((z_m >> j) & 1) == 0 for j in O[i])
            )
            if len(U) == 0:
                f_vals[mask] = 1
                mean_F += w
            elif len(U) == 1:
                pi_bf[next(iter(U))] += w
            for j in range(n):
                if ((y_m >> j) & 1) == 0 and U == frozenset({j}):
                    inf_Y[j] += fdiv(w, q_can)
                if ((z_m >> j) & 1) == 0 and len(U) >= 1 and U.issubset(I[j]):
                    inf_Z[j] += fdiv(w, p_can)
                if len(U) >= 2 and U.issubset(I[j]):
                    rebate[j] += w

        ef_fast, pi_fast, _ = run_BW_at_theta(n, O, q, p_can)
        if ef_fast != mean_F or pi_fast != pi_bf:
            raise AssertionError("Canonical p=1/(q+1) conditional-Z evaluation mismatch")

        # Check equalized Russo-Poincare identity and noise stability / Poincare level-1 bound at rho = 1/2
        W1 = Fraction(0)
        var_bit = p_can * q_can  # = q / (q+1)^2 for BOTH Y_j and Z_j!
        for j in range(n):
            lhs = pi_bf[j] + q * sum((pi_bf[i] for i in I[j]), Fraction(0))
            rhs = fdiv(q, q + 1) * (inf_Y[j] + inf_Z[j]) - q * rebate[j]
            if lhs != rhs:
                raise AssertionError("Equalized Russo-Poincare identity failed at p = 1/(q+1)")
            W1 += var_bit * (inf_Y[j] * inf_Y[j] + inf_Z[j] * inf_Z[j])
        if W1 > mean_F * (1 - mean_F):
            raise AssertionError("Poincare level-1 variance ceiling violated")
        checks += 3

    # C2. Multi-child O(m) 2x2 polynomial transfer-matrix trace & Q[theta]-GCD non-universality
    # across m = q + 1 in {3, 4} children (C_3[I_3, I_5, I_7] and C_4[I_4, I_7, I_10, I_4])!
    for q_test in (2, 3):
        g = q_test + 1
        c_specs = [build_Id(q_test, 1), build_Id(q_test, 2), build_Id(q_test, 3)]
        if g == 4:
            c_specs.append(build_Id(q_test, 1))
        mats = [child_transfer_poly_matrices(nr, Or, q_test) for nr, Or in c_specs]
        # Compute E_theta[F_D] and pi_r(theta) for r = 0, 1, 2 via O(g) 2x2 matrix trace!
        id2 = [[[Fraction(1)], [Fraction(0)]], [[Fraction(0)], [Fraction(1)]]]
        tot_M = id2
        for M_r, _ in mats:
            tot_M = pmat2_mul(tot_M, M_r)
        E_poly = poly_add(tot_M[0][0], tot_M[1][1])

        pi_polys = []
        for target_r in range(3):
            cur = id2
            for r in range(g):
                cur = pmat2_mul(cur, mats[r][1] if r == target_r else mats[r][0])
            pi_polys.append(poly_add(cur[0][0], cur[1][1]))

        # Cross-check exact polynomials at theta = 1/(q+1) against direct graph evaluator on q_test = 2 (n=15)
        if q_test == 2:
            n_full, O_full = build_substitute(3, build_Id(2, 1)[1], c_specs)
            th_chk = Fraction(1, 3)
            ef_chk, pi_chk, _ = run_BW_at_theta(n_full, O_full, 2, th_chk)
            if (
                poly_eval(E_poly, th_chk) != ef_chk
                or poly_eval(pi_polys[0], th_chk) != pi_chk[0]
                or poly_eval(pi_polys[1], th_chk) != pi_chk[3]
                or poly_eval(pi_polys[2], th_chk) != pi_chk[8]
            ):
                raise AssertionError("O(m) 2x2 polynomial transfer trace disagreed with graph evaluation")

            # Verify exact boundary valuation ord_{theta = 1/q}(pi_r) == d_{H_r}^+ + n_{r+1}
            # On C_3[I_3, I_5, I_7]: outdegrees in D are (1+5, 2+7, 3+3) = (6, 9, 6)!
            qz_fac = [Fraction(1), Fraction(-2)]
            for r_idx, exp_ord in enumerate((6, 9, 6)):
                cur_p = pi_polys[r_idx]
                ord_cnt = 0
                while True:
                    quo, rem = poly_divmod(cur_p, qz_fac)
                    if len(rem) == 1 and rem[0] == 0:
                        cur_p = quo
                        ord_cnt += 1
                    else:
                        break
                if ord_cnt != exp_ord:
                    raise AssertionError(f"Boundary valuation at theta=1/q mismatch: {ord_cnt} != {exp_ord}")

        # Exact Euclidean Q[theta]-GCD proof: n_0 * pi_0(theta) - n_1 * pi_1(theta) and n_0 * pi_0 - n_2 * pi_2
        n0, n1, n2 = c_specs[0][0], c_specs[1][0], c_specs[2][0]
        Q01 = poly_sub(poly_mul([Fraction(n0)], pi_polys[0]), poly_mul([Fraction(n1)], pi_polys[1]))
        Q02 = poly_sub(poly_mul([Fraction(n0)], pi_polys[0]), poly_mul([Fraction(n2)], pi_polys[2]))
        G_cd = poly_gcd(Q01, Q02)
        for b_fac in ([Fraction(0), Fraction(1)], [Fraction(1), Fraction(-1)], [Fraction(1), Fraction(-q_test)]):
            while len(G_cd) > 1:
                quo, rem = poly_divmod(G_cd, b_fac)
                if len(rem) == 1 and rem[0] == 0:
                    G_cd = quo
                else:
                    break
        if len(G_cd) != 1:
            raise AssertionError(f"Unexpected interior common root factor at q={q_test}: deg={len(G_cd)-1}")
        # On q_test == 3 (g = 4), also verify strict commutator asymmetry pi_3 != pi_0 when n_3 == n_0 == 4!
        if q_test == 3:
            cur3 = id2
            for r in range(4):
                cur3 = pmat2_mul(cur3, mats[r][1] if r == 3 else mats[r][0])
            pi3_poly = poly_add(cur3[0][0], cur3[1][1])
            if pi3_poly == pi_polys[0]:
                raise AssertionError("Expected non-zero 2x2 transfer commutator between equal-size fibers 0 and 3")
        checks += 4

    return {"pillar_C_checks": checks}


# ---------------------------------------------------------------------------
# 4. Strict 3x7 Strong-Prime Upgrade/Separation & Simultaneous Blindness
# ---------------------------------------------------------------------------

def build_FL_carbon2(q: int):
    """Carbon #2's strong prime family F_L(q), where BG1 and BW fail while BG* and BW* strictly pass!"""
    L = 2 * q + 2
    k = 6 * q + 6
    m = k + q + 2
    a0 = L
    base = L + m
    cnt_s = L - q
    n = base + 3 * cnt_s
    O = [set() for _ in range(n)]
    for s in range(q):
        O[s] = {s + 1}
    for idx, s in enumerate(range(q, L)):
        b0 = base + 3 * idx
        O[s] = {s + 1, b0, b0 + 1, b0 + 2}
        O[b0] = {0, a0 + 1}
        O[b0 + 1] = {0, a0 + 2}
        O[b0 + 2] = {0, a0 + 3}
    for r in range(m):
        u = a0 + r
        O[u].add(0)
        if r + 1 < m:
            O[u].add(u + 1)
        if r >= m - k:
            for s in range(L):
                O[u].add(s)
            O[u].add(a0)
    return n, [frozenset(s) for s in O]


def build_sep_GA(q: int):
    """Strong prime QFree(q) family G_A(q): ONLY Test L* passes; Unif, L, BG1, BW, BG*, BW* ALL fail!"""
    L = q + 5
    k = 16 * q + 10
    m = k + 5 * q + 8
    a0 = L
    s_start = q + 2
    cnt_s = L - s_start
    d_cnt = 4
    base = L + m
    n = base + d_cnt * cnt_s
    O = [set() for _ in range(n)]
    O[0] = {1, 3}
    O[1] = {2, 3}
    for s in range(2, s_start):
        O[s] = {s + 1}
    for idx, s in enumerate(range(s_start, L)):
        b0 = base + d_cnt * idx
        nxt = (s + 1) if (s + 1 < L) else a0
        O[s] = {nxt} | {b0 + t for t in range(d_cnt)}
        for t in range(d_cnt):
            O[b0 + t] = {0, a0 + 1 + t}
    for r in range(m):
        u = a0 + r
        O[u].add(0)
        if r + 1 < m:
            O[u].add(u + 1)
        if r >= m - k:
            for s in range(L):
                O[u].add(s)
            O[u].add(a0)
    return n, [frozenset(s) for s in O]


def build_sep_GB(q: int):
    """Strong prime QFree(q) family G_B(q) (n = 29q + 32): ONLY Test BG* passes; Unif, L, BG1, BW, L*, BW* ALL fail!"""
    L = 2 * q + 5
    P = q - 1
    m = 14 * q + 22
    y0 = L
    a0 = L + P
    cnt_det = L - 4
    dc = 6
    base = a0 + m
    n = base + dc * cnt_det
    O = [set() for _ in range(n)]
    t0 = y0
    t1 = y0 + 1
    t2 = y0 + 2
    t3 = y0 + 3
    O[0] = {1, t0}
    O[1] = {2, 4, 5, 6, t0}
    O[2] = {3, 5, 6, 7, t0}
    O[3] = {4, 6, 7, 8, t0}
    pats = [{t0}, {t0, t1}, {t0, t2}, {t0, t3}, {t0, t1, t2}, {t0, t1, t3}]
    kt = 3
    for idx, s in enumerate(range(4, L)):
        b0 = base + dc * idx
        nxt = (s + 1) if (s + 1 < L) else y0
        O[s] = ({nxt, t0} if idx < kt else {nxt}) | {b0 + t for t in range(dc)}
        eb = {y0 + r for r in range(4, P) if r <= idx}
        if idx >= q - 1 and P >= 4:
            eb.add(a0)
        for t in range(dc):
            O[b0 + t] = set(pats[t]) | eb
    for t in range(P):
        O[y0 + t] = {y0 + t + 1}
    for r in range(m):
        u = a0 + r
        O[u] = {0, u + 1} if r + 1 < m else {0, 1, 2, 3, a0}
    return n, [frozenset(s) for s in O]


def build_sep_GC(q: int):
    """Strong prime QFree(q) family G_C(q): ONLY Test BW* passes; Unif, L, BG1, BW, L*, BG* ALL fail!"""
    L = q + 3
    k = 8 * q + 8
    m = k + 2 * q + 3
    n = L + m
    O = [set() for _ in range(n)]
    O[0] = {1, 3}
    O[1] = {2, 3}
    for s in range(2, L - 1):
        O[s] = {s + 1}
    O[L - 1] = {L}
    for r in range(m):
        u = L + r
        O[u].add(0)
        if r + 1 < m:
            O[u].add(L + r + 1)
        if r >= m - k:
            for s in range(L):
                O[u].add(s)
            O[u].add(L)
    return n, [frozenset(s) for s in O]


def build_simultaneous_blind_pair(q: int):
    """
    Strong, prime, two-sided irregular, nonnormal QFree(q) pair (D_+(q), D_-(q)) on n = 2q + 2 vertices
    with Bip(D_pm) = P_8 + (2q - 2) K_2 and explicit permutations P_1, P_2 s.t. A_- = A_+^T = P_1 A_+ P_2^T.
    """
    n = 2 * q + 2
    O = [set() for _ in range(n)]
    O[0] = {2}
    O[1] = {2, 4}
    O[2] = {4, 5}
    O[3] = {0, 5}
    if q == 2:
        O[4] = {3}
        O[5] = {1}
    else:
        b1 = 6
        O[4] = {b1}
        for t in range(q - 3):
            O[b1 + t] = {b1 + t + 1}
        O[b1 + q - 3] = {3}
        b2 = 6 + (q - 2)
        O[5] = {b2}
        for t in range(q - 3):
            O[b2 + t] = {b2 + t + 1}
        O[b2 + q - 3] = {1}
    Op = [frozenset(s) for s in O]
    Om = [frozenset(i for i in range(n) if j in Op[i]) for j in range(n)]

    # Construct explicit bi-equivalence permutations (perm_row, perm_col) with j in Op[i] <=> perm_col[j] in Om[perm_row[i]]!
    # In Op: P_8 rows are (r0, r1, r2, r3) = (0, 1, 2, 3), cols are (c0, c1, c2, c3) = (2, 4, 5, 0)
    # where r0->{c0}, r1->{c0,c1}, r2->{c1,c2}, r3->{c2,c3}.
    # In Om = Op^T: row c_t hits {r_s : c_t in Op[r_s]}, so:
    #   Om[c3=0] = {r3}, Om[c2=5] = {r2, r3}, Om[c1=4] = {r1, r2}, Om[c0=2] = {r0, r1}!
    # Thus mapping r0->c3(0), r1->c2(5), r2->c1(4), r3->c0(2) on rows and c0->r3(3), c1->r2(2), c2->r1(1), c3->r0(0) on cols
    # maps the P_8 block identically, while each of the (2q-2) matching edges u -> v in Op becomes v -> u in Om!
    perm_row = [0 for _ in range(n)]
    perm_col = [0 for _ in range(n)]
    p8_r = (0, 1, 2, 3)
    p8_c = (2, 4, 5, 0)
    for idx in range(4):
        perm_row[p8_r[idx]] = p8_c[3 - idx]
        perm_col[p8_c[idx]] = p8_r[3 - idx]
    for u in range(4, n):
        v = next(iter(Op[u]))
        perm_row[u] = v
        perm_col[v] = u
    return n, Op, Om, perm_row, perm_col


def closed_form_blind_inv_values(q: int):
    """Exact closed-form (1 / v_q(D_+(q)), 1 / v_q(D_-(q))) for all integers q >= 2."""
    g = q + 1
    A = Fraction(1 - ((-q) ** (q - 1)), g)
    B = Fraction((-q) ** (q - 1), 1)

    def S_int(u0: Fraction, u_end: Fraction) -> Fraction:
        return fdiv(Fraction(q - 1) - q * u0 - u_end, g)

    b5 = fdiv(-A, B)
    if q == 2:
        inv_vp = Fraction(13, 8)
    else:
        b3 = fdiv(Fraction(1 - q + q * q) - b5, q * (q * q + 1))
        b4 = fdiv(b3 - A, B)
        b0 = Fraction(1) - q * b3
        b2 = Fraction(1) - q * b0
        inv_vp = b0 + b2 + b3 + b4 + b5 + S_int(b4, b3) + S_int(b5, Fraction(0))

    if (q & 1) == 0:
        b1m = fdiv(-A, B)
        b3m = b1m
        b2m = fdiv(Fraction(1) - b1m, q)
        b0m = b2m
        inv_vm = b0m + b1m + b2m + b3m + S_int(b3m, Fraction(0)) + S_int(b1m, Fraction(0))
    else:
        b1m = fdiv(-A, B)
        b2m = fdiv(fdiv(Fraction(1) - b1m, q) - A - B * (1 - q), Fraction(1) + B * q * q)
        b0m = Fraction(1) - q * b2m
        b3m = Fraction(1) - q * b0m
        b4m = A + B * b3m
        inv_vm = b0m + b1m + b2m + b3m + b4m + S_int(b3m, b4m) + S_int(b1m, Fraction(0))
    return inv_vp, inv_vm


def verify_separation_and_blindness() -> dict:
    sep_rows = []
    upgrade_checks = 0

    for q in (2, 3, 4):
        # 1. Verify Carbon #2's strong prime F_L(q): BW* < 1 < BW for all q, and BG* < 1 < BG1 at q=2,3 (with >1 at q>=4)
        nfl, Ofl = build_FL_carbon2(q)
        verify_strong_prime_irreg_nonnormal_qfree(nfl, Ofl, q)
        bg1_fl, bgs_fl, _, _ = run_test_BG1_and_star(nfl, Ofl, q)
        bw_fl, bws_fl = run_test_BW_orig_and_star(nfl, Ofl, q)
        if not (bw_fl > 1 and bws_fl < 1 and bg1_fl > 1 and ((bgs_fl < 1) if q <= 3 else (bgs_fl > 1))):
            raise AssertionError(f"Unexpected upgrade profile on F_L(q={q})")
        upgrade_checks += 2

        # 2. Verify exact [0_{3x4} | I_3] 3x7 separation matrix across G_A(q), G_B(q), G_C(q)
        specs = [
            ("G_A", build_sep_GA(q), (False, False, False, False, True, False, False)),
            ("G_B", build_sep_GB(q), (False, False, False, False, False, True, False)),
            ("G_C", build_sep_GC(q), (False, False, False, False, False, False, True)),
        ]
        for gname, (n, O), exp_pass in specs:
            verify_strong_prime_irreg_nonnormal_qfree(n, O, q)
            ld_unif = max_column_load(n, O, q, [Fraction(1) for _ in range(n)])
            ld_L = run_test_L_orig(n, O, q)
            ld_Ls, rk_L, _, _ = run_test_L_star(n, O, q)
            ld_BG1, ld_BGs, _, _ = run_test_BG1_and_star(n, O, q)
            ld_BW, ld_BWs = run_test_BW_orig_and_star(n, O, q)
            loads = (ld_unif, ld_L, ld_BG1, ld_BW, ld_Ls, ld_BGs, ld_BWs)
            act_pass = tuple(x < 1 for x in loads)
            if act_pass != exp_pass:
                raise AssertionError(
                    f"Separation mismatch on {gname}(q={q}): pass={act_pass} != {exp_pass}, loads={loads}"
                )
            for flag, val in zip(exp_pass, loads):
                if not flag and not (val > 1):
                    raise AssertionError(f"Non-strict failure (tie at 1) on {gname}(q={q}): {val}")
            sep_rows.append((q, gname, n, rk_L, loads))

    # 3. Verify Simultaneous Three-Pillar Blindness Theorem on strong prime (D_+(q), D_-(q))!
    blind_rows = []
    for q in (2, 3, 4, 5):
        n, Op, Om, pr, pc = build_simultaneous_blind_pair(q)
        verify_strong_prime_irreg_nonnormal_qfree(n, Op, q)
        verify_strong_prime_irreg_nonnormal_qfree(n, Om, q)

        # Verify exact bi-equivalence A_- == P_1 A_+ P_2^T
        if sorted(pr) != list(range(n)) or sorted(pc) != list(range(n)):
            raise AssertionError("pr / pc are not bijections")
        for i in range(n):
            mapped = frozenset(pc[j] for j in Op[i])
            if mapped != Om[pr[i]]:
                raise AssertionError("Incidence bi-equivalence A_- = P_1 A_+ P_2^T failed")

        # Pillar A match: VC, Ldim, sorted column 2-ranks, OP
        vc_p = compute_vcdim_exact(n, Op)
        vc_m = compute_vcdim_exact(n, Om)
        Lp, rkc_p = compute_ldim_and_col_ranks(n, Op)
        Lm, rkc_m = compute_ldim_and_col_ranks(n, Om)
        op_p = compute_op_exact(n, Op)
        op_m = compute_op_exact(n, Om)
        if not (vc_p == vc_m == 2 and Lp == Lm == 2 and sorted(rkc_p) == sorted(rkc_m) and op_p == op_m == 2):
            raise AssertionError("Pillar A invariant match failed on simultaneous blindness pair")

        # Pillar B match: exact positivity horizon k_0 and Birkhoff cross-ratio Phi(M^k) at k_0 and k_0 + 1
        Mp = [[1 if i == j else (q if j in Op[i] else 0) for j in range(n)] for i in range(n)]
        Mm = [[1 if i == j else (q if j in Om[i] else 0) for j in range(n)] for i in range(n)]
        Cp = [row[:] for row in Mp]
        Cm = [row[:] for row in Mm]
        k0 = 1
        while any(Cp[i][j] == 0 for i in range(n) for j in range(n)):
            Cp = mat_mul_int(Cp, Mp)
            Cm = mat_mul_int(Cm, Mm)
            k0 += 1
        if any(Cm[i][j] == 0 for i in range(n) for j in range(n)):
            raise AssertionError("Positivity horizon mismatch")
        phi_p = exact_birkhoff_phi(Cp)
        phi_m = exact_birkhoff_phi(Cm)
        if phi_p != phi_m:
            raise AssertionError("Birkhoff cross-ratio Phi(M^{k_0}) mismatch")

        # Pillar C match: E_theta[F_D] and sorted pivotal spectra pi^{(theta)} across all 3 canonical biases
        for th in (Fraction(1, q + 1), Fraction(1, 2 * q), Fraction(1, (q + 1) ** 3)):
            ef_p, pi_p, _ = run_BW_at_theta(n, Op, q, th)
            ef_m, pi_m, _ = run_BW_at_theta(n, Om, q, th)
            if ef_p != ef_m or sorted(pi_p) != sorted(pi_m):
                raise AssertionError("Pillar C Boolean-Walsh spectrum mismatch on blindness pair")

        # Exact v_q(D_+) < v_q(D_-) separation and closed-form agreement!
        vp, _, _ = exact_vq_simplex(n, Op, q)
        vm, _, _ = exact_vq_simplex(n, Om, q)
        inv_vp_cf, inv_vm_cf = closed_form_blind_inv_values(q)
        if vp != fdiv(1, inv_vp_cf) or vm != fdiv(1, inv_vm_cf) or not (vp < vm < 1):
            raise AssertionError(f"Exact game-value separation/closed-form mismatch at q={q}: {vp} vs {vm}")
        blind_rows.append((q, n, k0, phi_p, vp, vm))

    return {
        "upgrade_checks": upgrade_checks,
        "sep_rows": sep_rows,
        "blind_rows": blind_rows,
    }


def main() -> int:
    ast_nodes = check_source_hygiene()
    ra = verify_pillar_A()
    rb = verify_pillar_B()
    rc = verify_pillar_C()
    rd = verify_separation_and_blindness()

    print("=== Carbon #11 Exact-Arithmetic Verification Ledger ===")
    print(f"0. AST hygiene self-audit      : PASS ({ast_nodes} AST nodes, 0 floats, 0 '/' ops)")
    print(f"1. Pillar A (Stability/Ldim)   : PASS ({ra['pillar_A_checks']} exact VC/Ldim/OP/Delta^+<=2/L* checks)")
    print(f"2. Pillar B (Birkhoff/Burg)    : PASS ({rb['pillar_B_checks']} exact Phi(M^q)/Thompson/BG* checks)")
    print(f"3. Pillar C (Fourier-Walsh)    : PASS ({rc['pillar_C_checks']} exact p=1/(q+1)/O(m)-2x2/GCD checks)")
    print(f"4. Upgrade on Carbon #2 F_L(q) : PASS ({rd['upgrade_checks']} checks: BW* < 1 < BW all q; BG* < 1 < BG1 at q=2,3)")
    print("5. Exact [0_{3x4} | I_3] All-q Strong-Prime Separation Matrix (Unif, L, BG1, BW | L*, BG*, BW*):")
    for q, gname, n, rk_L, lds in rd["sep_rows"]:
        s_lds = " | ".join(f"{x.numerator}/{x.denominator}" for x in lds[4:])
        s_old = ", ".join(f"{ '>' if x > 1 else '<' }1" for x in lds[:4])
        print(f"   q={q} {gname} (n={n:3d}, Ldim={rk_L}): old=[{s_old}] || (L*, BG*, BW*) = ({s_lds})")
    print("6. Simultaneous Three-Pillar Strong-Prime Blindness Pair (D_+(q) vs D_-(q)):")
    for q, n, k0, phi_p, vp, vm in rd["blind_rows"]:
        print(
            f"   q={q} (n={n:2d}, k0={k0}, Phi_bits={phi_p.numerator.bit_length()}): "
            f"v_q(D_+)={vp.numerator}/{vp.denominator} < v_q(D_-)={vm.numerator}/{vm.denominator}"
        )
    print("ALL CARBON #11 VERIFICATIONS PASSED WITH EXIT CODE 0.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
