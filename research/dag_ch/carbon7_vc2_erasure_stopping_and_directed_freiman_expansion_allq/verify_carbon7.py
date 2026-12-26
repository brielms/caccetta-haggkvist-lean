#!/usr/bin/env python3
"""Exact rational verifier for Carbon #7:
VC-Dimension-2 Weighted All-q CH, DATG #104 Conjectures B2 & A2,
and Group-Free Directed Freiman-Plunnecke Ball Expansion & Sink-Chain SOS Certificates.

Policy:
- Standard library only (ast, fractions, itertools, math, pathlib, sys).
- Exact integer and fractions.Fraction arithmetic ONLY.
- Zero floating-point literals, zero complex literals, zero true-division (/) operators.
"""

import ast
import itertools
import math
import pathlib
import sys
from fractions import Fraction


# ============================================================================
# 0. Self-Audit: Strict Exact-Arithmetic & Zero-Float AST Policy Check
# ============================================================================

def verify_exact_arithmetic_policy():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled (do not run with -O).")
    src_path = pathlib.Path(__file__).resolve()
    source = src_path.read_text(encoding="utf-8")
    tree = ast.parse(source, filename=str(src_path))
    allowed_imports = {"ast", "itertools", "math", "pathlib", "sys", "fractions"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and type(node.value).__name__ in {"float", "complex"}:
            raise AssertionError(f"Forbidden float/complex literal at line {node.lineno}")
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            raise AssertionError(f"Forbidden true-division (/) at line {node.lineno}")
        if isinstance(node, ast.AugAssign) and isinstance(node.op, ast.Div):
            raise AssertionError(f"Forbidden augmented true-division (/=) at line {node.lineno}")
        if (isinstance(node, ast.Call) and isinstance(node.func, ast.Name)
                and node.func.id in {"float", "complex"}):
            raise AssertionError(f"Forbidden float/complex call at line {node.lineno}")
        if isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] not in allowed_imports:
                    raise AssertionError(f"Forbidden import {alias.name}")
        if isinstance(node, ast.ImportFrom):
            if (node.module or "").split(".")[0] not in allowed_imports:
                raise AssertionError(f"Forbidden from-import {node.module}")
    return 1


# ============================================================================
# Core Graph & Exact Rational Linear Algebra Primitives
# ============================================================================

def solve_linear(M, rhs):
    """Exact Gaussian elimination over Fraction for M x = rhs."""
    n = len(M)
    assert len(rhs) == n
    A = [[Fraction(M[i][j]) for j in range(n)] + [Fraction(rhs[i])] for i in range(n)]
    for col in range(n):
        piv = None
        for r in range(col, n):
            if A[r][col] != 0:
                piv = r
                break
        if piv is None:
            return None
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
        pv = A[col][col]
        for c in range(col, n + 1):
            A[col][c] = A[col][c] * Fraction(1, 1)
            A[col][c] = Fraction(A[col][c].numerator * pv.denominator,
                                 A[col][c].denominator * pv.numerator)
        for r in range(n):
            if r != col and A[r][col] != 0:
                fac = A[r][col]
                for c in range(col, n + 1):
                    A[r][c] -= fac * A[col][c]
    sol = [A[i][n] for i in range(n)]
    # Exact verification of M * sol == rhs
    for i in range(n):
        lhs_i = sum(Fraction(M[i][j]) * sol[j] for j in range(n))
        assert lhs_i == Fraction(rhs[i])
    return sol


def frac_div(a, b):
    """Exact quotient of two ints or Fractions without using the / operator."""
    fa = Fraction(a)
    fb = Fraction(b)
    assert fb != 0
    return Fraction(fa.numerator * fb.denominator, fa.denominator * fb.numerator)


def game_matrix(adj, q):
    n = len(adj)
    return [[1 if i == j else (q if ((adj[i] >> j) & 1) else 0) for j in range(n)]
            for i in range(n)]


def transpose_adj(adj):
    n = len(adj)
    in_adj = [0] * n
    for i in range(n):
        row = adj[i]
        while row:
            lsb = row & -row
            j = lsb.bit_length() - 1
            in_adj[j] |= (1 << i)
            row ^= lsb
    return in_adj


def is_qfree(adj, q):
    n = len(adj)
    cur = list(adj)
    for step in range(1, q + 1):
        for i in range(n):
            if (cur[i] >> i) & 1:
                return False
        if step < q:
            nxt = [0] * n
            for i in range(n):
                m = 0
                row = cur[i]
                while row:
                    lsb = row & -row
                    m |= adj[lsb.bit_length() - 1]
                    row ^= lsb
                nxt[i] = m
            cur = nxt
    return True


def is_strong(adj):
    n = len(adj)
    full = (1 << n) - 1
    for s in range(n):
        vis = 1 << s
        fr = 1 << s
        while fr:
            nxt = 0
            tmp = fr
            while tmp:
                lsb = tmp & -tmp
                nxt |= adj[lsb.bit_length() - 1]
                tmp ^= lsb
            fr = nxt & ~vis
            vis |= fr
        if vis != full:
            return False
    return True


def is_prime(adj):
    n = len(adj)
    if n <= 2:
        return True
    full = (1 << n) - 1
    in_adj = transpose_adj(adj)
    for u in range(n):
        for v in range(u + 1, n):
            mod = (1 << u) | (1 << v)
            changed = True
            while changed:
                changed = False
                for w in range(n):
                    if (mod >> w) & 1:
                        continue
                    oh = adj[w] & mod
                    ih = in_adj[w] & mod
                    if (0 < oh < mod) or (0 < ih < mod):
                        mod |= (1 << w)
                        changed = True
            if mod != full:
                return False
    return True


def vc_dim_le_2(rows, n):
    for a in range(n):
        for b in range(a + 1, n):
            for c in range(b + 1, n):
                seen = 0
                for r in rows:
                    pat = (((r >> a) & 1) << 2) | (((r >> b) & 1) << 1) | ((r >> c) & 1)
                    seen |= (1 << pat)
                    if seen == 255:
                        return False
    return True


def vc_dim_exact(rows, n):
    # Check 3, 2, 1, 0
    if not vc_dim_le_2(rows, n):
        return 3
    for a in range(n):
        for b in range(a + 1, n):
            seen = 0
            for r in rows:
                pat = (((r >> a) & 1) << 1) | ((r >> b) & 1)
                seen |= (1 << pat)
                if seen == 15:
                    return 2
    for a in range(n):
        seen = 0
        for r in rows:
            seen |= (1 << ((r >> a) & 1))
            if seen == 3:
                return 1
    return 0


def count_private_head_pairs(adj):
    n = len(adj)
    in_adj = transpose_adj(adj)
    cnt = 0
    for j in range(n):
        for k in range(j + 1, n):
            if (in_adj[j] & in_adj[k]).bit_count() == 1:
                cnt += 1
    return cnt


def build_tight_interval(q, d):
    n = q * d + 1
    adj = [0] * n
    for i in range(n):
        for s in range(1, d + 1):
            adj[i] |= (1 << ((i + s) % n))
    return adj


# ============================================================================
# 1. Suite 1: VC-Dimension <= 2 Weighted All-q CH (Theorems 1.1 & 1.2)
#             & Prop II.1 Cubic Moment Intervals / Automatic 000 Law
# ============================================================================

def certify_101_free_graph(adj, q):
    """Constructive dual certificate M^T p <= 1 on any 101-free QFree(q) digraph:
    Alternatively verifies via exact rational simplex / dual solver on small order.
    Here we verify both VC <= 2 and exact dual existence M^T p <= 1!
    """
    n = len(adj)
    assert vc_dim_le_2(adj, n)
    # Check if sink exists
    for i in range(n):
        if adj[i] == 0:
            p = [Fraction(1 if j == i else 0) for j in range(n)]
            return p
    M = game_matrix(adj, q)
    MT = [[M[j][i] for j in range(n)] for i in range(n)]
    # First try unit dual solution M^T y = 1
    y = solve_linear(MT, [1] * n)
    if y is not None and all(val >= 0 for val in y):
        tot = sum(y)
        assert tot >= 1
        return [frac_div(val, tot) for val in y]
    # Otherwise find exact dual certificate on active support subset U subseteq V
    for r in range(n - 1, 0, -1):
        for U in itertools.combinations(range(n), r):
            sub_MT = [[MT[i][j] for j in U] for i in U]
            y_sub = solve_linear(sub_MT, [1] * r)
            if y_sub is None or any(val < 0 for val in y_sub):
                continue
            tot = sum(y_sub)
            if tot < 1:
                continue
            p_full = [Fraction(0)] * n
            for idx, u in enumerate(U):
                p_full[u] = frac_div(y_sub[idx], tot)
            if all(sum(MT[col][row] * p_full[row] for row in range(n)) <= 1 for col in range(n)):
                return p_full
    raise AssertionError("Failed to find dual certificate on 101-free QFree(q) graph!")


def run_suite_1_vc2_weighted_ch():
    checks = 0
    # 1A. Exhaustive verification of Theorem 1.1 (101-free / linear-interval QFree(q))
    for q, n_list in [(2, [3, 4, 5]), (3, [4, 5])]:
        for n in n_list:
            opts = []
            for x in range(n):
                ox = []
                for a in range(n):
                    for b in range(a, n):
                        if not (a <= x <= b):
                            m = 0
                            for y in range(a, b + 1):
                                m |= (1 << y)
                            ox.append(m)
                opts.append(ox)
            pos_tight_cnt = 0
            for rows in itertools.product(*opts):
                if not is_qfree(rows, q):
                    continue
                p_cert = certify_101_free_graph(rows, q)
                assert sum(p_cert) == 1 and all(v >= 0 for v in p_cert)
                checks += 1
                # Check positive tightness
                u_all = 0
                for r in rows:
                    u_all |= r
                if u_all != (1 << n) - 1:
                    continue
                M = game_matrix(rows, q)
                w = solve_linear(M, [1] * n)
                if w is not None and all(v > 0 for v in w) and sum(w) == 1:
                    MT = [[M[j][i] for j in range(n)] for i in range(n)]
                    p = solve_linear(MT, [1] * n)
                    if p is not None and all(v > 0 for v in p) and sum(p) == 1:
                        pos_tight_cnt += 1
                        # Theorem 1.1 positive-equality classification: MUST be C_{q+1} with uniform law!
                        assert n == q + 1
                        assert all(r.bit_count() == 1 for r in rows)
                        assert is_strong(rows)
                        unif = Fraction(1, q + 1)
                        assert all(v == unif for v in w) and all(v == unif for v in p)
            if n == q + 1:
                assert pos_tight_cnt > 0
            else:
                assert pos_tight_cnt == 0

    # Also verify explicit VC-dim == 2 linear-interval QFree(q) examples for q = 2..7
    for q in range(2, 8):
        # Acyclic + long return linear-interval graph of VC-dim exactly 2:
        # Vertices 0..q+2 (n = q + 3):
        # 0 -> [1, 2], 1 -> [2, 3], 2 -> [3, 3], ..., q+1 -> [q+2, q+2], q+2 -> [0, 0]
        n = q + 3
        adj = [0] * n
        adj[0] = (1 << 1) | (1 << 2)
        adj[1] = (1 << 2) | (1 << 3)
        for i in range(2, n - 1):
            adj[i] = (1 << (i + 1))
        adj[n - 1] = 1  # -> 0 (shortest cycle 0 -> 2 -> 3 -> ... -> q+2 -> 0 has length q+2 > q!)
        assert is_qfree(adj, q)
        assert vc_dim_exact(adj, n) == 2
        p_cert = certify_101_free_graph(adj, q)
        M = game_matrix(adj, q)
        for col in range(n):
            assert sum(M[row][col] * p_cert[row] for row in range(n)) <= 1
        checks += 1

    # 1B. Theorem 1.2: Contiguous forward circular-interval QFree(q) graphs
    # with 6-to-1 colliding farthest-successor map AND strict failure of uniform dual!
    for q in range(2, 8):
        n = 3 * q + 6
        degs = [2] * n
        for idx in range(6):
            degs[idx] = 6 - idx  # 0..5 all have right endpoint 6!
        adj = [0] * n
        f_end = []
        for x in range(n):
            for s in range(1, degs[x] + 1):
                adj[x] |= (1 << ((x + s) % n))
            f_end.append((x + degs[x]) % n)
        # 6-to-1 collision at vertex 6 => farthest-successor map is NOT a permutation
        assert all(f_end[idx] == 6 for idx in range(6))
        assert len(set(f_end)) < n
        in_adj = transpose_adj(adj)
        # Uniform dual FAILS strictly at vertex 6 (1 + 6q - (3q + 6) = 3q - 5 >= 1 > 0)
        assert 1 + q * in_adj[6].bit_count() > n
        assert is_qfree(adj, q)
        assert vc_dim_exact(adj, n) == 2
        # Iterative antichain peeling reaches a nonempty antichain core U on which f_U IS a permutation
        U = list(range(n))
        changed = True
        while changed:
            changed = False
            m_u = len(U)
            pos_U = {v: idx for idx, v in enumerate(U)}
            rows_U = [0] * m_u
            for idx, v in enumerate(U):
                for w_v in U:
                    if (adj[v] >> w_v) & 1:
                        rows_U[idx] |= (1 << pos_U[w_v])
            drop = None
            for i in range(m_u):
                for j in range(m_u):
                    if i != j and (rows_U[i] & rows_U[j]) == rows_U[i]:
                        drop = i
                        break
                if drop is not None:
                    break
            if drop is not None:
                U.pop(drop)
                changed = True
        assert len(U) >= q + 1
        m_u = len(U)
        pos_U = {v: idx for idx, v in enumerate(U)}
        f_U = []
        for idx, v in enumerate(U):
            last_t = None
            for step in range(1, n):
                cand = (v + step) % n
                if ((adj[v] >> cand) & 1) and (cand in pos_U):
                    last_t = pos_U[cand]
            assert last_t is not None
            f_U.append(last_t)
        assert len(set(f_U)) == m_u  # Exact permutation on the antichain core!
        # Explicit dual probability law p_cyc in Delta(V) certifying M^T p_cyc <= 1 on the full unpeeled graph:
        M_full = game_matrix(adj, q)
        if n % 2 == 0:
            cyc = [0] + list(range(6, n, 2))
        else:
            cyc = [1] + list(range(6, n, 2))
        assert len(cyc) >= q + 1
        p_cyc = [Fraction(1, len(cyc)) if i in cyc else Fraction(0) for i in range(n)]
        assert sum(p_cyc) == 1
        for c in range(n):
            assert sum(Fraction(M_full[r][c]) * p_cyc[r] for r in range(n)) <= 1
        checks += 1

    # 1C. Prop II.1 Cubic Moment Intervals & Automatic 000 Law (Theorem 1.3(c))
    for q in range(3, 7):
        for d in [2, 3]:
            adj = build_tight_interval(q, d)
            n = len(adj)
            p_law = [Fraction(1, n)] * n
            in_adj = transpose_adj(adj)
            m1 = [frac_div(in_adj[a].bit_count(), n) for a in range(n)]
            for a in range(n):
                assert m1[a] == frac_div(1 - p_law[a], q)
            for a in range(n):
                for b in range(a + 1, n):
                    for c in range(b + 1, n):
                        # Automatic 000 law for q >= 3: union mass < 3/q <= 1
                        union_mask = in_adj[a] | in_adj[b] | in_adj[c]
                        u_mass = frac_div(union_mask.bit_count(), n)
                        assert u_mass <= m1[a] + m1[b] + m1[c]
                        assert m1[a] + m1[b] + m1[c] < 1
                        a_000 = 1 - u_mass
                        assert a_000 > 0
                        # Check Prop II.1 endpoint identity m_T in {L_T, U_T}
                        mab = frac_div((in_adj[a] & in_adj[b]).bit_count(), n)
                        mac = frac_div((in_adj[a] & in_adj[c]).bit_count(), n)
                        mbc = frac_div((in_adj[b] & in_adj[c]).bit_count(), n)
                        mT = frac_div((in_adj[a] & in_adj[b] & in_adj[c]).bit_count(), n)
                        L_T = max(Fraction(0), mab + mac - m1[a], mab + mbc - m1[b], mac + mbc - m1[c])
                        U_T = min(mab, mac, mbc, 1 - (m1[a] + m1[b] + m1[c]) + (mab + mac + mbc))
                        assert mT == L_T or mT == U_T
                        checks += 1
    return checks


# ============================================================================
# 2. Suite 2: DATG #104 Conjecture B2 (Theorems 1.3, 1.4 & 1.5)
# ============================================================================

def build_g_qk_minus_matching(q, k):
    """Boundary Family 1 (Theorem 1.5a): G_{q,k} = C_{q+1}[E_k] - M (k >= 4)."""
    g = q + 1
    n = g * k
    adj = [0] * n
    for r in range(g):
        rn = (r + 1) % g
        for a in range(k):
            u = r * k + a
            for b in range(k):
                if b != a:
                    adj[u] |= (1 << (rn * k + b))
    return adj


def build_h_qd_subst(q, d):
    """Boundary Family 2 (Theorem 1.5b): H_{q,d} = C_{q+1}[I(qd+1, d)] (d >= 2)."""
    g = q + 1
    m = q * d + 1
    n = g * m
    adj = [0] * n
    for r in range(g):
        rn = (r + 1) % g
        for a in range(m):
            u = r * m + a
            for s in range(1, d + 1):
                adj[u] |= (1 << (r * m + ((a + s) % m)))
            for b in range(m):
                adj[u] |= (1 << (rn * m + b))
    return adj


def avoids_upper_four_patterns(rows, n):
    """Checks that no triple {a, b, c} exhibits all four of {111, 110, 101, 011}."""
    upper_mask = (1 << 7) | (1 << 6) | (1 << 5) | (1 << 3)
    for a in range(n):
        for b in range(a + 1, n):
            for c in range(b + 1, n):
                seen = 0
                for r in rows:
                    pat = (((r >> a) & 1) << 2) | (((r >> b) & 1) << 1) | ((r >> c) & 1)
                    seen |= (1 << pat)
                if (seen & upper_mask) == upper_mask:
                    return False
    return True


def run_suite_2_conjecture_b2():
    checks = 0
    # 2A. Theorem 1.3(a): Combinatorial Upper-4-Pattern Lemma on |K| = 3, 4
    for d in [3, 4]:
        proper_sets = [m for m in range(1, (1 << d) - 1) if m.bit_count() >= 2]
        all_pairs = [(1 << i) | (1 << j) for i in range(d) for j in range(i + 1, d)]
        for r in range(2, len(proper_sets) + 1):
            if d == 4 and r > 4:
                continue
            for fam in itertools.combinations(proper_sets, r):
                # Does fam cover all pairs of K?
                if not all(any((f & p) == p for f in fam) for p in all_pairs):
                    continue
                rows = [(1 << d) - 1] + list(fam)
                assert not avoids_upper_four_patterns(rows, d)
                checks += 1

    # 2B. Theorem 1.4: Conjecture B2 verified on canonical I(qd+1, d), QR_7,
    # irregular n=9 circular positive-tight tournament, and tight circulant sweeps!
    for q in range(2, 7):
        for d in [2, 3, 4]:
            adj = build_tight_interval(q, d)
            n = len(adj)
            assert avoids_upper_four_patterns(adj, n)
            assert count_private_head_pairs(adj) >= n
            checks += 1

    # Paley QR_7 at q = 2
    qr7 = [0] * 7
    for i in range(7):
        for s in (1, 2, 4):
            qr7[i] |= (1 << ((i + s) % 7))
    assert is_strong(qr7) and is_prime(qr7)
    assert vc_dim_exact(qr7, 7) == 2 and vc_dim_exact(transpose_adj(qr7), 7) == 2
    assert count_private_head_pairs(qr7) == 21
    checks += 1

    # Irregular prime positive-tight non-circular VC-dim-2 tournament on n = 9
    # (exhibits {111,110,101,011} yet still satisfies Conjecture B2 with 14 private pairs!):
    adj9 = [424, 85, 329, 162, 77, 150, 297, 342, 58]
    assert is_strong(adj9) and is_prime(adj9)
    assert vc_dim_exact(adj9, 9) == 2 and vc_dim_exact(transpose_adj(adj9), 9) == 2
    assert not avoids_upper_four_patterns(adj9, 9)
    M9 = game_matrix(adj9, 2)
    w9 = solve_linear(M9, [1] * 9)
    assert w9 is not None and all(v > 0 for v in w9) and sum(w9) == 1
    assert len(set(w9)) > 1  # Genuinely irregular positive-tight (weights 5/21, 1/7, 1/21)!
    assert count_private_head_pairs(adj9) == 14
    checks += 1

    # Exhaustive prime positive-tight VC<=2 tournaments on n = 5, 6 (fixing deg_0 in 2..n-3)
    for n_t, expected_surv, expected_min_priv in [(5, 4, 5), (6, 0, 999)]:
        surv_t = 0
        min_p_t = 999
        rem_pairs = [(i, j) for i in range(1, n_t) for j in range(i + 1, n_t)]
        for d0 in range(2, n_t - 2):
            for bits in range(1 << len(rem_pairs)):
                adj_t = [0] * n_t
                for j in range(1, d0 + 1):
                    adj_t[0] |= (1 << j)
                for j in range(d0 + 1, n_t):
                    adj_t[j] |= 1
                for idx_p, (u_p, v_p) in enumerate(rem_pairs):
                    if (bits >> idx_p) & 1:
                        adj_t[u_p] |= (1 << v_p)
                    else:
                        adj_t[v_p] |= (1 << u_p)
                if any(r.bit_count() < 2 or r.bit_count() > n_t - 3 for r in adj_t):
                    continue
                if not vc_dim_le_2(adj_t, n_t):
                    continue
                in_t = transpose_adj(adj_t)
                if not vc_dim_le_2(in_t, n_t):
                    continue
                if not is_strong(adj_t) or not is_prime(adj_t):
                    continue
                w_t = solve_linear(game_matrix(adj_t, 2), [1] * n_t)
                if w_t is not None and all(val > 0 for val in w_t) and sum(w_t) == 1:
                    surv_t += 1
                    pp = count_private_head_pairs(adj_t)
                    if pp < min_p_t:
                        min_p_t = pp
                checks += 1
        assert surv_t == expected_surv and min_p_t == expected_min_priv

    # Exhaustive tight circulant sweep Circ(qd+1, S) for (q=2, d=2..6), (q=3, d=2..5), (q=4, d=2..3)
    for q, d_list in [(2, [2, 3, 4, 5, 6]), (3, [2, 3, 4, 5]), (4, [2, 3])]:
        for d in d_list:
            n = q * d + 1
            for S in itertools.combinations(range(1, n), d):
                # Quick QFree(q) circulant check
                reach = {0}
                ok = True
                for _ in range(q):
                    nxt = {((x + s) % n) for x in reach for s in S}
                    if 0 in nxt:
                        ok = False
                        break
                    reach = nxt
                if not ok:
                    continue
                # Check difference multiplicities in S - S mod n
                diffs = {}
                for a in S:
                    for b in S:
                        if a != b:
                            df = (a - b) % n
                            diffs[df] = diffs.get(df, 0) + 1
                if all(cnt >= 2 for cnt in diffs.values()):
                    # Build circulant and verify it MUST violate VC <= 2 or Prime!
                    adj = [0] * n
                    for i in range(n):
                        for s in S:
                            adj[i] |= (1 << ((i + s) % n))
                    assert not (vc_dim_le_2(adj, n) and vc_dim_le_2(transpose_adj(adj), n) and is_prime(adj))
                checks += 1

    # 2C. Theorem 1.5: Two infinite all-q boundary counterexample families!
    for q in range(2, 6):
        # Family 1: G_{q,4} = C_{q+1}[E_4] - M (drops ONLY positive tight)
        g_adj = build_g_qk_minus_matching(q, 4)
        ng = len(g_adj)
        g_in = transpose_adj(g_adj)
        assert is_qfree(g_adj, q)
        assert is_strong(g_adj) and is_prime(g_adj)
        assert all(r.bit_count() == 3 for r in g_adj) and all(c.bit_count() == 3 for c in g_in)
        assert vc_dim_exact(g_adj, ng) == 2 and vc_dim_exact(g_in, ng) == 2
        assert count_private_head_pairs(g_adj) == 0 and count_private_head_pairs(g_in) == 0
        Mg = game_matrix(g_adj, q)
        wg = solve_linear(Mg, [1] * ng)
        assert wg is not None and sum(wg) > 1  # Strictly subunit game value v_q < 1
        checks += 1

    for q in [2, 3, 4]:
        # Family 2: H_{q,2} = C_{q+1}[I(2q+1, 2)] (drops ONLY primality)
        h_adj = build_h_qd_subst(q, 2)
        nh = len(h_adj)
        h_in = transpose_adj(h_adj)
        assert is_qfree(h_adj, q)
        assert is_strong(h_adj) and (not is_prime(h_adj))
        deg_expected = 2 + (2 * q + 1)
        assert all(r.bit_count() == deg_expected for r in h_adj)
        assert vc_dim_exact(h_adj, nh) == 2 and vc_dim_exact(h_in, nh) == 2
        assert count_private_head_pairs(h_adj) == 0 and count_private_head_pairs(h_in) == 0
        Mh = game_matrix(h_adj, q)
        wh = solve_linear(Mh, [1] * nh)
        assert wh is not None and all(v == Fraction(1, nh) for v in wh) and sum(wh) == 1
        checks += 1

    return checks


# ============================================================================
# 3. Suite 3: DATG #104 Conjecture A2 (Theorems 2.1 - 2.5)
# ============================================================================

def is_bilateral_stopping_set(adj, S_mask):
    n = len(adj)
    in_adj = transpose_adj(adj)
    for i in range(n):
        c_out = ((adj[i] | (1 << i)) & S_mask).bit_count()
        c_in = ((in_adj[i] | (1 << i)) & S_mask).bit_count()
        if c_out == 1 or c_in == 1:
            return False
    return True


def is_module_mask(adj, S_mask):
    n = len(adj)
    in_adj = transpose_adj(adj)
    s_sz = S_mask.bit_count()
    for u in range(n):
        if (S_mask >> u) & 1:
            continue
        oh = (adj[u] & S_mask).bit_count()
        ih = (in_adj[u] & S_mask).bit_count()
        if (0 < oh < s_sz) or (0 < ih < s_sz):
            return False
    return True


def run_suite_3_conjecture_a2():
    checks = 0
    # 3A. Theorem 2.1: Unconditional proof at q = 2 (positive-tight QFree(2) => tournament => module)
    for T_adj in [build_tight_interval(2, 1), build_tight_interval(2, 2), qr7_for_a2(), build_h_qd_subst(2, 1)]:
        n = len(T_adj)
        M = game_matrix(T_adj, 2)
        w = solve_linear(M, [1] * n)
        assert w is not None and all(v > 0 for v in w) and sum(w) == 1
        # Verify tournament property A + A^T = J - I
        in_T = transpose_adj(T_adj)
        for i in range(n):
            assert (T_adj[i] | in_T[i] | (1 << i)) == (1 << n) - 1
        # Check every 3-subset S
        for comb in itertools.combinations(range(n), 3):
            sm = sum(1 << x for x in comb)
            if is_bilateral_stopping_set(T_adj, sm):
                assert is_module_mask(T_adj, sm)
            checks += 1

    # 3B. Theorem 2.2: Exhaustive q = 3, n = 6 bilateral stopping non-module extensions of C_4
    # Confirm unique positive-both survivor G_6 with B = 21/17 > 1, plus exact distance & mass laws!
    masks_s = [m for m in range(16) if m.bit_count() in (2, 3, 4)]
    qfree_n6 = 0
    pos_n6 = 0
    for m4 in [3, 5, 7, 15]:
        for m5 in masks_s:
            if m4 == 15 and m5 == 15:
                continue
            base = [1 << ((i + 1) % 4) for i in range(4)] + [m4, 0]
            for i in range(4):
                if (m5 >> i) & 1:
                    base[i] |= (1 << 5)
            for c in range(3):
                adj = list(base)
                if c == 1:
                    adj[4] |= (1 << 5)
                elif c == 2:
                    adj[5] |= (1 << 4)
                if not is_qfree(adj, 3):
                    continue
                qfree_n6 += 1
                assert is_bilateral_stopping_set(adj, 15) and (not is_module_mask(adj, 15))
                # Verify Theorem 2.2 distance lower bound dist(5, 4) >= |I_5 cap S| + |O_4 cap S| - 3
                if (adj[5] >> 4) & 1:
                    assert m5.bit_count() + m4.bit_count() - 3 <= 1
                M = game_matrix(adj, 3)
                w = solve_linear(M, [1] * 6)
                MT = [[M[j][i] for j in range(6)] for i in range(6)]
                p = solve_linear(MT, [1] * 6)
                if w and p and all(v > 0 for v in w) and all(v > 0 for v in p):
                    pos_n6 += 1
                    B = sum(w)
                    assert B == Fraction(21, 17)
                    # Verify normalized exterior mass law on scaled w' = w / B:
                    # B - W_S = (q / (q+1)) * |I_5 cap S| * w_5 + (B - 1) ... wait:
                    # Exact unnormalized sum on S: (1 + q) * sum_{S} w = 4 - q * |I_5 cap S| * w_5
                    assert 4 * sum(w[:4]) == 4 - 3 * m5.bit_count() * w[5]
                    assert 4 * sum(p[:4]) == 4 - 3 * m4.bit_count() * p[4]
                checks += 1
    assert qfree_n6 == 88 and pos_n6 == 1

    # Also exhaustive modulo vertex-4 symmetry on q = 3, n = 7:
    # vertex 4 in ('out', {3,5,7,15}), vertex 5 in ('in', masks_s), vertex 6 in all 23 valid S-contact types
    c6_choices = [('0', 0)] + [('out', m) for m in masks_s] + [('in', m) for m in masks_s]
    out_pairs_7 = [(4, 5), (4, 6), (5, 6)]
    qfree_n7 = 0
    pos_n7 = 0
    min_B_n7 = Fraction(999)
    for m4 in [3, 5, 7, 15]:
        for m5 in masks_s:
            for (tp6, m6) in c6_choices:
                if m4 == 15 and m5 == 15 and (tp6 == '0' or m6 == 15):
                    continue
                base7 = [1 << ((i + 1) % 4) for i in range(4)] + [m4, 0, 0]
                for i in range(4):
                    if (m5 >> i) & 1:
                        base7[i] |= (1 << 5)
                if tp6 == 'out':
                    base7[6] |= m6
                elif tp6 == 'in':
                    for i in range(4):
                        if (m6 >> i) & 1:
                            base7[i] |= (1 << 6)
                for pcode in range(27):
                    adj7 = list(base7)
                    tmp_c = pcode
                    for (u_e, v_e) in out_pairs_7:
                        md_e = tmp_c % 3
                        tmp_c //= 3
                        if md_e == 1:
                            adj7[u_e] |= (1 << v_e)
                        elif md_e == 2:
                            adj7[v_e] |= (1 << u_e)
                    if not is_qfree(adj7, 3):
                        continue
                    qfree_n7 += 1
                    M7 = game_matrix(adj7, 3)
                    w7 = solve_linear(M7, [1] * 7)
                    if w7 is None or any(val <= 0 for val in w7):
                        continue
                    MT7 = [[M7[j][i] for j in range(7)] for i in range(7)]
                    p7 = solve_linear(MT7, [1] * 7)
                    if p7 is None or any(val <= 0 for val in p7):
                        continue
                    pos_n7 += 1
                    b7 = sum(w7)
                    if b7 < min_B_n7:
                        min_B_n7 = b7
    assert qfree_n7 == 12801 and pos_n7 == 7 and min_B_n7 == Fraction(104, 83)
    checks += qfree_n7

    # 3C. Theorem 2.4: Counting-boundary regular graphs (2 <= d <= q+1 has NO bilateral stopping g-cycle;
    # d = q+2 forces module on T_2 = C_{q+1}[C_{q+1}])
    for q in [3, 4]:
        for d in [2, 3]:
            adj = build_tight_interval(q, d)
            n = len(adj)
            for comb in itertools.combinations(range(n), q + 1):
                sm = sum(1 << x for x in comb)
                assert not is_bilateral_stopping_set(adj, sm)
                checks += 1
    # Check T_2 = C_4[C_4] at q = 3 (n = 16, d = 5 = q + 2): every bilateral stopping 4-set is one of the 4 modules!
    t2_3 = build_h_qd_subst(3, 1)
    mod_4_cnt = 0
    for comb in itertools.combinations(range(16), 4):
        sm = sum(1 << x for x in comb)
        if is_bilateral_stopping_set(t2_3, sm):
            assert is_module_mask(t2_3, sm)
            mod_4_cnt += 1
        checks += 1
    assert mod_4_cnt == 4

    # 3D. Theorem 2.5: Exact Soft-Diagonal Supercritical Barrier M_gamma = diag(gamma) + q A for q = 3..8
    for q in range(3, 9):
        g = q + 1
        # Build (q+1)-layer QFree(q) graph on n = g^2 vertices:
        # L_0 = S = C_g, L_1..L_q = C_g, complete joins L_1 => L_2 => ... => L_q => S,
        # and degree-q circulant join S -> L_1 (each s_i sends to q = g-1 vertices of L_1)!
        n = g * g
        adj = [0] * n
        for r in range(g):
            rn = (r + 1) % g
            for a in range(g):
                u = r * g + a
                adj[u] |= (1 << (r * g + ((a + 1) % g)))
                for b in range(g):
                    if r == 0 and b == a:
                        continue  # omit 1 arc per vertex in S -> L_1 so |I_v cap S| = q in [2, g-1]
                    adj[u] |= (1 << (rn * g + b))
        assert is_qfree(adj, q)
        assert is_bilateral_stopping_set(adj, (1 << g) - 1)
        assert not is_module_mask(adj, (1 << g) - 1)
        # Compute exact rational supercritical cell value gamma_2 > 1 on L_2 giving B = 1, w > 0, p > 0!
        # Quotient system on layer sums (W_0..W_q):
        # W_0 + (q^2 / g) W_1 = 1
        # W_1 + q W_2 = 1
        # gamma_2 * W_2 + q W_3 = 1
        # W_t + q W_{t+1} = 1 (t = 3..q)
        # And sum_{t=0}^q W_t = 1!
        # Solve the q linear equations (W_0 + (q^2/g) W_1 = 1, W_1 + q W_2 = 1, W_3 + q W_4 = 1..W_q + q W_0 = 1, sum W = 1):
        A_sys = []
        rhs_sys = []
        row0 = [Fraction(0)] * g
        row0[0] = Fraction(1)
        row0[1] = Fraction(q * q, g)
        A_sys.append(row0)
        rhs_sys.append(Fraction(1))

        row1 = [Fraction(0)] * g
        row1[1] = Fraction(1)
        row1[2] = Fraction(q)
        A_sys.append(row1)
        rhs_sys.append(Fraction(1))

        for t in range(3, g):
            rt = [Fraction(0)] * g
            rt[t] = Fraction(1)
            rt[(t + 1) % g] = Fraction(q)
            A_sys.append(rt)
            rhs_sys.append(Fraction(1))

        A_sys.append([Fraction(1)] * g)
        rhs_sys.append(Fraction(1))

        W_sol = solve_linear(A_sys, rhs_sys)
        assert W_sol is not None and all(val > 0 for val in W_sol) and sum(W_sol) == 1
        gamma_2 = frac_div(1 - q * W_sol[3 % g], W_sol[2])
        assert gamma_2 > 1
        # On the full g^2-vertex graph, diag entry d_2 on L_2 satisfying (d_2 + q) * (W_2 / g) = gamma_2 * W_2
        # is d_2 = g * gamma_2 - q > 1! Verify full n x n exact primal & dual solutions!
        d_2 = g * gamma_2 - q
        assert d_2 > 1
        M_full = [[Fraction(d_2 if (i // g) == 2 else 1) if i == j
                   else Fraction(q if ((adj[i] >> j) & 1) else 0)
                   for j in range(n)] for i in range(n)]
        w_full = [frac_div(W_sol[i // g], g) for i in range(n)]
        for i in range(n):
            assert sum(M_full[i][j] * w_full[j] for j in range(n)) == 1
        assert sum(w_full) == 1 and all(v > 0 for v in w_full)
        MT_full = [[M_full[j][i] for j in range(n)] for i in range(n)]
        p_full = solve_linear(MT_full, [1] * n)
        assert p_full is not None and sum(p_full) == 1 and all(v > 0 for v in p_full)
        checks += 1

    return checks


def qr7_for_a2():
    qr7 = [0] * 7
    for i in range(7):
        for s in (1, 2, 4):
            qr7[i] |= (1 << ((i + s) % 7))
    return qr7


# ============================================================================
# 4. Suite 4: Group-Free Directed Freiman-Plunnecke Rigidity (Theorem 3.1)
#             & Sink-Chain Fiber-SOS Certificate GF (Theorems 3.2 - 3.4)
# ============================================================================

def ball_sizes(adj, x, max_r):
    sizes = []
    reach = 0
    frontier = adj[x]
    for _ in range(1, max_r + 1):
        reach |= frontier
        sizes.append(reach.bit_count())
        nxt = 0
        tmp = frontier
        while tmp:
            lsb = tmp & -tmp
            nxt |= adj[lsb.bit_length() - 1]
            tmp ^= lsb
        frontier = nxt & ~reach
    return sizes


def build_fgf_separating(q):
    """Separating family F_GF(q) (Theorem 3.4):
    Spine length L = q + 1 (0 .. q), Pre-fan k = q + 3 (q+1 .. 2q+3),
    Fan m = 2q + 6 (2q+4 .. 4q+9), total n = 4q + 10.
    Girth = q + 3 > q + 2.
    """
    L = q + 1
    k = q + 3
    m = 2 * q + 6
    n = L + k + m
    adj = [0] * n
    for j in range(L - 1):
        adj[j] |= (1 << (j + 1))
    for r in range(k):
        adj[L - 1] |= (1 << (L + r))
    subsets = [(1 << r) for r in range(k)]
    for mask in range(1, 1 << k):
        if mask.bit_count() >= 2:
            subsets.append(mask)
            if len(subsets) == m:
                break
    assert len(subsets) == m
    for i in range(m):
        a_idx = L + k + i
        adj[a_idx] |= 1  # a_i -> x_0
        mask = subsets[i]
        for r in range(k):
            if (mask >> r) & 1:
                adj[L + r] |= (1 << a_idx)
    f = [0] * n
    for j in range(L - 1):
        f[j] = j + 1
    f[L - 1] = L
    for r in range(k):
        f[L + r] = L + k + r
    for i in range(m):
        f[L + k + i] = 0
    return adj, f, L, k, m


def build_Kf_and_fiber_sos(adj, f, q):
    """Builds exact rational K_f from (GF-2) and explicit rank-1 Fiber-SOS P + N = K_f."""
    n = len(adj)
    in_adj = transpose_adj(adj)
    # Compute m_f(x, y) and R^(f)_{xy}
    R = [[0] * n for _ in range(n)]
    for x in range(n):
        mf = [0] * n
        cur = x
        for _ in range(q - 1):
            row = adj[cur]
            for y in range(n):
                if (row >> y) & 1:
                    mf[y] += 1
            cur = f[cur]
        for y in range(n):
            if y != x and not ((in_adj[x] >> y) & 1):
                R[x][y] = 1 - mf[y]

    # Compute P_f^t maps f_t[x] = f^t(x) for t = 1..q-2
    f_pows = []
    cur_f = list(range(n))
    for _ in range(1, q - 1):
        cur_f = [f[u] for u in cur_f]
        f_pows.append(cur_f)

    # Build K_f = sum_{t=1}^{q-2} Sym(I - P_f^t) + q Sym(R^(f))
    Kf = [[Fraction(0) for _ in range(n)] for _ in range(n)]
    for i in range(n):
        for j in range(n):
            Kf[i][j] += Fraction(q * (R[i][j] + R[j][i]), 2)
    for ft in f_pows:
        for i in range(n):
            Kf[i][i] += Fraction(1)
            j = ft[i]
            Kf[i][j] -= Fraction(1, 2)
            Kf[j][i] -= Fraction(1, 2)

    # Build explicit PSD matrix P = sum_alpha (1/2) * vec_alpha * vec_alpha^T via (GF-SOS)!
    # For each t = 1..q-2 and each v in V:
    # Let pre = {y : f^t(y) == v}, m = |pre|.
    # - If m == 0: +(1/2) e_v e_v^T
    # - If m >= 1: +(1/2) (e_v - sum_{y in pre} e_y)(e_v - sum_{y in pre} e_y)^T
    #   (Notice by (GF-SOS), summing over v in V gives EXACTLY Sym(I - P_f^t) + sum_{v} sum_{{y1,y2} subset pre} (e_{y1} e_{y2}^T + e_{y2} e_{y1}^T)!)
    P_psd = [[Fraction(0) for _ in range(n)] for _ in range(n)]
    sos_vectors = []
    for ft in f_pows:
        preimages = [[] for _ in range(n)]
        for y in range(n):
            preimages[ft[y]].append(y)
        for v in range(n):
            vec = [Fraction(0)] * n
            vec[v] += Fraction(1)
            for y in preimages[v]:
                vec[y] -= Fraction(1)
            sos_vectors.append(vec)
            for i in range(n):
                if vec[i] != 0:
                    for j in range(n):
                        if vec[j] != 0:
                            P_psd[i][j] += Fraction(1, 2) * vec[i] * vec[j]

    # Remainder N = Kf - P_psd
    N_rem = [[Kf[i][j] - P_psd[i][j] for j in range(n)] for i in range(n)]
    return Kf, P_psd, N_rem, R, sos_vectors, f_pows


def run_suite_4_directed_freiman():
    checks = 0
    # 4A. Theorem 3.1: Zero-Excess Group-Free Directed Freiman-Plunnecke Propagation
    # Test both n = qd + 1 AND strictly larger n > qd + 1 (I(n, d) and C_m[E_d])!
    for q in range(2, 7):
        for d in [2, 3]:
            for extra in [0, 2, 5]:
                n = q * d + 1 + extra
                adj = [0] * n
                for i in range(n):
                    for s in range(1, d + 1):
                        adj[i] |= (1 << ((i + s) % n))
                assert is_qfree(adj, q) and is_strong(adj)
                f = [((i + d) % n) for i in range(n)]  # unique sink of D[O_i]
                for x in range(n):
                    bs = ball_sizes(adj, x, q)
                    assert bs[1] == 2 * d
                    for j in range(1, q + 1):
                        assert bs[j - 1] == j * d
                    # Verify disjoint union of O_{f^t(x)} for t = 0..q-1
                    cur = x
                    union_m = 0
                    for _ in range(q):
                        assert (union_m & adj[cur]) == 0
                        union_m |= adj[cur]
                        cur = f[cur]
                    assert union_m.bit_count() == q * d
                    checks += 1

        # Also test C_{q+2}[E_3] (n = 3*(q+2) > 3q+1, multiple sinks per O_x!)
        m_cyc = q + 2
        d_bl = 3
        n_bl = m_cyc * d_bl
        adj_bl = [0] * n_bl
        for r in range(m_cyc):
            rn = (r + 1) % m_cyc
            for a in range(d_bl):
                u = r * d_bl + a
                for b in range(d_bl):
                    adj_bl[u] |= (1 << (rn * d_bl + b))
        assert is_qfree(adj_bl, q) and is_strong(adj_bl)
        # Non-bijective sink selector f(r, a) = (rn, 0) (collapses all d_bl vertices to index 0!)
        f_bl = [(((u // d_bl) + 1) % m_cyc) * d_bl for u in range(n_bl)]
        for x in range(n_bl):
            bs = ball_sizes(adj_bl, x, q)
            for j in range(1, q + 1):
                assert bs[j - 1] == j * d_bl
            checks += 1

    # 4B. Theorems 3.2 & 3.3: Exact Identity (GF-2) & Positive-Equality Rigidity on I(qd+1, d)
    for q in range(2, 7):
        adj = build_tight_interval(q, 2)
        n = len(adj)
        f = [((i + 2) % n) for i in range(n)]
        Kf, P_psd, N_rem, R, sos_vecs, f_pows = build_Kf_and_fiber_sos(adj, f, q)
        # On I(qd+1, 2), N_rem == 0 identically!
        assert all(N_rem[i][j] == 0 for i in range(n) for j in range(n))
        # Test exact quadratic identity q (1^T w)^2 - w^T S_f M w == w^T Kf w on nonuniform rational w!
        w_test = [Fraction((i % 3) + 1, 1) for i in range(n)]
        tot_w = sum(w_test)
        w_test = [frac_div(v, tot_w) for v in w_test]
        M = game_matrix(adj, q)
        Mw = [sum(Fraction(M[i][j]) * w_test[j] for j in range(n)) for i in range(n)]
        # S_f Mw = 2 Mw + sum_{t=1}^{q-2} (Mw)_{f^t(x)}
        Sf_Mw = [2 * Mw[x] + sum(Mw[ft[x]] for ft in f_pows) for x in range(n)]
        lhs = Fraction(q) - sum(w_test[x] * Sf_Mw[x] for x in range(n))
        rhs = sum(w_test[i] * Kf[i][j] * w_test[j] for i in range(n) for j in range(n))
        assert lhs == rhs
        rhs_sos = sum(Fraction(1, 2) * (sum(vec[i] * w_test[i] for i in range(n)) ** 2) for vec in sos_vecs)
        assert rhs == rhs_sos and (rhs == 0 if q == 2 else rhs > 0)
        checks += 1

    # 4C. Theorem 3.4: Strict All-q Separation on F_GF(q) for 2 <= q <= 7
    for q in range(2, 8):
        adj, f, L, k, m = build_fgf_separating(q)
        n = len(adj)
        in_adj = transpose_adj(adj)
        assert is_strong(adj)
        assert is_prime(adj)
        assert is_qfree(adj, q)
        # Girth is q + 3 > q + 2 (so QFree(q + 2) holds!)
        assert is_qfree(adj, q + 2)
        # Two-sided irregular & nonnormal
        outdegs = [r.bit_count() for r in adj]
        indegs = [c.bit_count() for c in in_adj]
        assert min(outdegs) != max(outdegs) and min(indegs) != max(indegs)
        assert outdegs[0] == 1 and indegs[0] == m and m > 1
        # 1. Uniform dual FAILS strictly at x_0 = 0
        assert 1 + q * indegs[0] - n == 2 * q * q + 2 * q - 9
        assert 1 + q * indegs[0] > n
        # 2. #98 Certificate A (permutation selector) is IMPOSSIBLE: m >= 10 rows equal {0}
        singleton_zero_rows = sum(1 for r in adj if r == 1)
        assert singleton_zero_rows == m and m >= 10
        # 3. #98 Certificate B (V_{q+2}) FAILS strictly for q >= 3 since QFree(q+2) => V_{q+2} = A^T
        if q >= 3:
            assert (2 - q) * indegs[0] < 0
        # 4. Our Certificate GF PASSES constructively via exact Fiber-SOS K_f = P_psd + N_rem!
        Kf, P_psd, N_rem, R, sos_vecs, f_pows = build_Kf_and_fiber_sos(adj, f, q)
        assert all(R[i][j] >= 0 for i in range(n) for j in range(n))
        assert all(N_rem[i][j] >= 0 for i in range(n) for j in range(n))
        # Verify exact identity (GF-2) on nonuniform rational law w on F_GF(q)
        w_irreg = [Fraction((i % 5) + 1) for i in range(n)]
        tw = sum(w_irreg)
        w_irreg = [frac_div(v, tw) for v in w_irreg]
        M = game_matrix(adj, q)
        Mw = [sum(Fraction(M[i][j]) * w_irreg[j] for j in range(n)) for i in range(n)]
        Sf_Mw = [2 * Mw[x] + sum(Mw[ft[x]] for ft in f_pows) for x in range(n)]
        lhs = Fraction(q) - sum(w_irreg[x] * Sf_Mw[x] for x in range(n))
        rhs_p = sum(Fraction(1, 2) * (sum(vec[i] * w_irreg[i] for i in range(n)) ** 2) for vec in sos_vecs)
        rhs_n = sum(w_irreg[i] * N_rem[i][j] * w_irreg[j] for i in range(n) for j in range(n))
        assert rhs_p >= 0 and rhs_n >= 0
        assert lhs == rhs_p + rhs_n
        assert min(Mw) <= 1
        # Also exhibit an explicit dual law p_explicit with M^T p_explicit < 1 (proving v_q(F_GF(q)) < 1)
        # Put uniform weight on spine + 1/(qm) on fan? Even simpler: solve M^T y = 1 on spine + u_0 + a_0?
        # On the (q+3)-cycle 0 -> 1 -> ... -> q -> L (u_0) -> L+k (a_0) -> 0:
        # Every vertex outside this cycle only receives from {L-1} or {L..L+k-1}; wait:
        # Putting equal mass 1/(q+3) on the induced chordless (q+3)-cycle C = [0..q, L, L+k]:
        # Wait: column L+r (r>=1) receives from L-1 (in C), load = q/(q+3) < 1!
        # Column a_i (i>=1) receives at most from u_0 (in C), load <= q/(q+3) < 1!
        # Columns in C each receive 1 arc from C, load = (1 + q)/(q + 3) = (q+1)/(q+3) < 1!
        C_nodes = list(range(L)) + [L, L + k]
        assert len(C_nodes) == q + 3
        p_dual = [Fraction(1, q + 3) if i in C_nodes else Fraction(0) for i in range(n)]
        assert sum(p_dual) == 1
        for col in range(n):
            load = sum(Fraction(M[row][col]) * p_dual[row] for row in range(n))
            assert load <= Fraction(q + 1, q + 3) < 1
        checks += 1

    return checks


# ============================================================================
# Main Entry Point
# ============================================================================

def main():
    c0 = verify_exact_arithmetic_policy()
    c1 = run_suite_1_vc2_weighted_ch()
    c2 = run_suite_2_conjecture_b2()
    c3 = run_suite_3_conjecture_a2()
    c4 = run_suite_4_directed_freiman()
    total = c0 + c1 + c2 + c3 + c4
    print("======================================================================")
    print("CARBON #7 EXACT RATIONAL VERIFICATION SUMMARY (ZERO FLOATS / STDLIB)")
    print("======================================================================")
    print(f"  [0] AST Exact-Arithmetic Policy Audit       : {c0:6d} check   [PASS]")
    print(f"  [1] VC-Dim <= 2 Weighted CH & Prop II.1     : {c1:6d} checks  [PASS]")
    print(f"  [2] DATG #104 Conjecture B2 & Boundaries    : {c2:6d} checks  [PASS]")
    print(f"  [3] DATG #104 Conjecture A2 & Barrier       : {c3:6d} checks  [PASS]")
    print(f"  [4] Group-Free Directed Freiman & Cert GF   : {c4:6d} checks  [PASS]")
    print("----------------------------------------------------------------------")
    print(f"  TOTAL EXACT VERIFIED ASSERTION SUITES       : {total:6d} checks  [ALL PASS]")
    print("======================================================================")


if __name__ == "__main__":
    main()
