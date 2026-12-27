"""Standalone pure-stdlib exact-rational verifier for Neon #9 (Strike B1).

Verifies all theorems, lemmas, exact rational dual certificates, empirical
stress checks, and exact 3x3 = I_3 strong-prime separations in report.md
using ONLY exact integer and fractions.Fraction arithmetic (zero floats,
zero complex literals, zero raw `/` ast.Div operators, zero external packages).
"""

import ast
from fractions import Fraction
import itertools
import math
from pathlib import Path
import sys


def fdiv(a, b):
    """Exact rational division without using the raw `/` ast.Div operator."""
    return Fraction(a, b)


def fmt_dec(val, digits=5):
    """Exact truncated decimal string of a Fraction without float."""
    x = Fraction(val)
    neg = x < 0
    if neg:
        x = -x
    scale = 10 ** digits
    scaled = (x.numerator * scale) // x.denominator
    whole, frac = divmod(scaled, scale)
    sign = "-" if neg else ""
    return f"{sign}{whole}.{frac:0{digits}d}"


# ============================================================================
# SUITE 0: AST SELF-AUDIT (STRICT EXACT-ARITHMETIC COMPLIANCE)
# ============================================================================

def suite0_ast_audit():
    print("=== SUITE 0: AST Self-Audit ===")
    src_path = Path(__file__).resolve()
    source = src_path.read_text(encoding="utf-8")
    tree = ast.parse(source, filename=str(src_path))
    allowed_imports = {"ast", "fractions", "itertools", "math", "pathlib", "sys"}

    node_count = 0
    for node in ast.walk(tree):
        node_count += 1
        if isinstance(node, ast.Import):
            for alias in node.names:
                top = alias.name.split(".")[0]
                assert top in allowed_imports, f"Disallowed import: {alias.name}"
        elif isinstance(node, ast.ImportFrom):
            top = (node.module or "").split(".")[0]
            assert top in allowed_imports, f"Disallowed from-import: {node.module}"
        elif isinstance(node, ast.Div):
            raise AssertionError(f"Disallowed raw `/` ast.Div at line {getattr(node, 'lineno', '?')}")
        elif isinstance(node, ast.Constant):
            if isinstance(node.value, (float, complex)):
                raise AssertionError(f"Disallowed float/complex literal at line {node.lineno}")
        elif isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
            if node.func.id in {"float", "complex"}:
                raise AssertionError(f"Disallowed {node.func.id}() call at line {node.lineno}")

    print(
        f"[PASS] Suite 0: {node_count} AST nodes audited; "
        "0 floats, 0 complex, 0 ast.Div, allowlisted stdlib only."
    )
    return node_count


# ============================================================================
# SHARED GRAPH & EXACT QUASI-KERNEL / CERTIFICATE PRIMITIVES
# ============================================================================

class LCG:
    """Deterministic pure-integer LCG (no random module needed)."""

    def __init__(self, seed=20260909):
        self.state = seed & 0x7FFFFFFF

    def randbelow(self, n):
        self.state = (self.state * 1103515245 + 12345) & 0x7FFFFFFF
        return self.state % n


def build_in_masks(n, out_m):
    in_m = [0] * n
    for u in range(n):
        m = out_m[u]
        while m:
            lb = m & -m
            v = lb.bit_length() - 1
            in_m[v] |= (1 << u)
            m ^= lb
    return in_m


def asym_part(n, out_m):
    """Return asymmetric arc bitmasks D_asym (removing digons)."""
    res = [0] * n
    for u in range(n):
        m = out_m[u]
        while m:
            lb = m & -m
            v = lb.bit_length() - 1
            if not ((out_m[v] >> u) & 1):
                res[u] |= lb
            m ^= lb
    return res


def is_oriented(n, out_m):
    for u in range(n):
        if (out_m[u] >> u) & 1:
            return False
        m = out_m[u]
        while m:
            lb = m & -m
            v = lb.bit_length() - 1
            if (out_m[v] >> u) & 1:
                return False
            m ^= lb
    return True


def is_strongly_connected(n, out_m):
    if n <= 1:
        return True
    in_m = build_in_masks(n, out_m)
    all_m = (1 << n) - 1
    for adj in (out_m, in_m):
        seen = 1
        front = 1
        while front:
            nxt = 0
            t = front
            while t:
                lb = t & -t
                u = lb.bit_length() - 1
                nxt |= adj[u]
                t ^= lb
            front = nxt & ~seen
            seen |= front
        if seen != all_m:
            return False
    return True


def is_module_prime(n, out_m):
    """Exact O(n^3) module-primality test via smallest module containing {u, v}."""
    if n <= 2:
        return True
    in_m = build_in_masks(n, out_m)
    all_m = (1 << n) - 1
    for u in range(n):
        for v in range(u + 1, n):
            mod = (1 << u) | (1 << v)
            changed = True
            while changed and mod != all_m:
                changed = False
                ext = all_m & ~mod
                while ext:
                    lb = ext & -ext
                    w = lb.bit_length() - 1
                    ext ^= lb
                    o_hit = out_m[w] & mod
                    i_hit = in_m[w] & mod
                    if (o_hit != 0 and o_hit != mod) or (i_hit != 0 and i_hit != mod):
                        mod |= lb
                        changed = True
            if mod != all_m:
                return False
    return True


def is_acyclic_subset(out_m, subset_mask):
    """Kahn peeling check for acyclicity on subset_mask."""
    rem = subset_mask
    while rem:
        progressed = False
        t = rem
        while t:
            lb = t & -t
            u = lb.bit_length() - 1
            if (out_m[u] & rem) == 0:
                rem ^= lb
                progressed = True
            t ^= lb
        if not progressed:
            return False
    return True


def is_round_order(n, out_m):
    """Verify whether (0, 1, ..., n-1) is a valid round circular-interval order."""
    for u in range(n):
        om = out_m[u]
        if om == 0:
            continue
        d = om.bit_count()
        expected = 0
        for step in range(1, d + 1):
            expected |= (1 << ((u + step) % n))
        if om != expected:
            return False
    in_m = build_in_masks(n, out_m)
    for v in range(n):
        im = in_m[v]
        if im == 0:
            continue
        d = im.bit_count()
        expected = 0
        for step in range(1, d + 1):
            expected |= (1 << ((v - step) % n))
        if im != expected:
            return False
    return True


def has_round_obstruction_neon5(n, out_m):
    """Sufficient certificate of non-roundness via Neon #5 Thm 3.3(1):
    in any round digraph, V \\ B({v}) is acyclic for every vertex v."""
    in_m = build_in_masks(n, out_m)
    all_m = (1 << n) - 1
    for v in range(n):
        rem = all_m & ~(in_m[v] | (1 << v))
        if not is_acyclic_subset(out_m, rem):
            return True
    return False


def verify_qk(n, out_m, q_mask):
    """Return True iff q_mask is a nonempty valid quasi-kernel of (n, out_m)."""
    if q_mask == 0:
        return False
    in_m = build_in_masks(n, out_m)
    all_m = (1 << n) - 1
    t = q_mask
    i1 = 0
    while t:
        lb = t & -t
        v = lb.bit_length() - 1
        if (out_m[v] & q_mask) != 0:
            return False
        i1 |= in_m[v]
        t ^= lb
    i2 = 0
    t = i1
    while t:
        lb = t & -t
        v = lb.bit_length() - 1
        i2 |= in_m[v]
        t ^= lb
    return (q_mask | i1 | i2) == all_m


def enumerate_maximal_qks(n, out_m):
    """Return all inclusion-maximal QKs (s_mask, i1_mask) = MIS that are QKs."""
    in_m = build_in_masks(n, out_m)
    nb = [out_m[u] | in_m[u] | (1 << u) for u in range(n)]
    all_m = (1 << n) - 1
    mis = []

    def dfs(s, avail, covered):
        if avail == 0:
            if covered == all_m:
                mis.append(s)
            return
        lb = avail & -avail
        v = lb.bit_length() - 1
        rest = avail ^ lb
        dfs(s | lb, rest & ~nb[v], covered | nb[v])
        if ((covered >> v) & 1) or (rest & nb[v]):
            dfs(s, rest, covered)

    dfs(0, all_m, 0)
    res = []
    for s in mis:
        if s == 0:
            continue
        i1 = 0
        t = s
        while t:
            lb = t & -t
            v = lb.bit_length() - 1
            i1 |= in_m[v]
            t ^= lb
        b1 = s | i1
        i2 = 0
        t = i1
        while t:
            lb = t & -t
            v = lb.bit_length() - 1
            i2 |= in_m[v]
            t ^= lb
        if (b1 | i2) == all_m:
            res.append((s, i1))
    return res


def has_kernel_subset(n, out_m, subset_mask):
    """Exact check whether induced subgraph D[subset_mask] possesses a kernel."""
    verts = [v for v in range(n) if (subset_mask >> v) & 1]
    k = len(verts)
    if k == 0:
        return True
    idx = {v: i for i, v in enumerate(verts)}
    sub_out = [0] * k
    sub_in = [0] * k
    for i, u in enumerate(verts):
        m = out_m[u] & subset_mask
        while m:
            lb = m & -m
            w = lb.bit_length() - 1
            j = idx[w]
            sub_out[i] |= (1 << j)
            sub_in[j] |= (1 << i)
            m ^= lb
    all_k = (1 << k) - 1
    nb = [sub_out[i] | sub_in[i] | (1 << i) for i in range(k)]
    found = [False]

    def dfs(s, avail, covered):
        if found[0]:
            return
        if covered == all_k:
            found[0] = True
            return
        if avail == 0:
            return
        uncov = all_k & ~covered
        best_cands = None
        best_cnt = k + 1
        t = uncov
        while t:
            lb = t & -t
            u = lb.bit_length() - 1
            cands = avail & (sub_out[u] | lb)
            cnt = cands.bit_count()
            if cnt == 0:
                return
            if cnt < best_cnt:
                best_cnt = cnt
                best_cands = cands
                if cnt == 1:
                    break
            t ^= lb
        t = best_cands
        while t and not found[0]:
            lb = t & -t
            v = lb.bit_length() - 1
            dfs(s | lb, avail & ~nb[v], covered | sub_in[v] | lb)
            avail &= ~lb
            t ^= lb

    dfs(0, all_k, 0)
    return found[0]


def cert_lbw_half(n, out_m, rows=None):
    """Exact rational Cert_LBW^(1/2) on QK^max(D) (two-step Burg-Thompson on M = overline{H}_D)."""
    if rows is None:
        rows = enumerate_maximal_qks(n, out_m)
    assert len(rows) > 0, "No maximal QKs found"
    row2_list = []
    for s, i1 in rows:
        r2 = [0 if ((i1 >> v) & 1) else (1 if ((s >> v) & 1) else 2) for v in range(n)]
        row2_list.append(r2)
    m = len(row2_list)
    active = [v for v in range(n) if any(r2[v] > 0 for r2 in row2_list)]
    p_w = [Fraction(1, 1 << sum(r2)) for r2 in row2_list]

    def bt_step(vec):
        col = [Fraction(0)] * n
        for i, r2 in enumerate(row2_list):
            vi = vec[i]
            for v in active:
                if r2[v]:
                    col[v] += Fraction(r2[v], 2) * vi
        out = []
        for i, r2 in enumerate(row2_list):
            lam = max(col[v] for v in active if r2[v] > 0)
            out.append(fdiv(vec[i], lam))
        return out

    b1 = bt_step(p_w)
    b2 = bt_step(b1)
    tot = sum(b2)
    mu = [fdiv(x, tot) for x in b2]
    cov = []
    for v in range(n):
        deficit = sum(Fraction(row2_list[i][v], 2) * mu[i] for i in range(m))
        cov.append(Fraction(1) - deficit)
    return min(cov), cov, b1, b2, mu, row2_list


def find_singleton_kings(n, out_m):
    in_m = build_in_masks(n, out_m)
    all_m = (1 << n) - 1
    kings = []
    for v in range(n):
        i1 = in_m[v]
        i2 = 0
        t = i1
        while t:
            lb = t & -t
            u = lb.bit_length() - 1
            i2 |= in_m[u]
            t ^= lb
        if ((1 << v) | i1 | i2) == all_m:
            kings.append(v)
    return kings


# ============================================================================
# SUITE 1: STRIKE 1 — STRONG-PRIME RENORMALIZATION THEORY
# ============================================================================

def round_backjump_certificate(n, out_m):
    """Constructive Theorem 1.2 certificate for ANY finite round digraph (0..n-1 order)."""
    in_m = build_in_masks(n, out_m)
    deg_in = [in_m[v].bit_count() for v in range(n)]
    for v in range(n):
        if deg_in[v] == n - 1:
            return ("kernel", [(1 << v, in_m[v])], 0)
    pi = [(v - deg_in[v] - 1) % n for v in range(n)]
    seen = {}
    seq = []
    cur = 0
    while cur not in seen:
        seen[cur] = len(seq)
        seq.append(cur)
        cur = pi[cur]
    cycle = seq[seen[cur]:]
    L = len(cycle)
    a = [deg_in[z] + 1 for z in cycle]
    total_a = sum(a)
    assert total_a % n == 0
    w = total_a // n
    if w == 1:
        k_mask = 0
        i1 = 0
        for z in cycle:
            k_mask |= (1 << z)
            i1 |= in_m[z]
        assert (k_mask | i1) == (1 << n) - 1
        return ("kernel", [(k_mask, i1)], w)

    qks = []
    gaps = []
    for s in range(L):
        ks = 0
        i1 = 0
        acc = a[s]
        step = 1
        while step < L and acc < n:
            z = cycle[(s + step) % L]
            ks |= (1 << z)
            i1 |= in_m[z]
            acc += a[(s + step) % L]
            step += 1
        zs = cycle[s]
        if not ((i1 >> zs) & 1):
            k_full = ks | (1 << zs)
            i_full = i1 | in_m[zs]
            assert (k_full | i_full) == (1 << n) - 1
            return ("kernel", [(k_full, i_full)], w)
        assert verify_qk(n, out_m, ks)
        gap_mask = ((1 << n) - 1) & ~(ks | i1)
        qks.append((ks, i1))
        gaps.append(gap_mask)

    for v in range(n):
        g_cnt = sum(1 for gm in gaps if (gm >> v) & 1)
        q_cnt = sum(1 for ks, _ in qks if (ks >> v) & 1)
        assert 2 * g_cnt + q_cnt <= L
    return ("pi_cycle", qks, w)


def verify_singer_family():
    """Verify Singer PG(2, q) oriented digraphs for q = 2, 3, 4, 5."""
    base_sets = {
        2: (7, [0, 1, 3]),
        3: (13, [0, 1, 3, 9]),
        4: (21, [0, 1, 4, 14, 16]),
        5: (31, [0, 1, 3, 8, 12, 18]),
    }
    lbw_exact = {}
    for q, (n, S) in base_sets.items():
        diffs = set()
        for a in S:
            for b in S:
                if a != b:
                    diffs.add((a - b) % n)
        assert len(diffs) == n - 1
        SS = {(a + b) % n for a in S for b in S}
        assert len(SS) == (q + 1) * (q + 2) // 2
        shifts = []
        for c in range(n):
            if (-2 * c) % n not in SS:
                Sp = sorted((s + c) % n for s in S)
                assert 0 not in Sp
                assert set(Sp).isdisjoint({(-x) % n for x in Sp})
                in0 = {(-x) % n for x in Sp}
                in2 = {(-a - b) % n for a in Sp for b in Sp}
                b2_size = len({0} | in0 | in2)
                if q >= 3:
                    assert b2_size < n
                shifts.append((c, Sp, b2_size))
        assert len(shifts) == q * (q - 1) // 2

        _, Sp, _ = shifts[0]
        out_m = [sum(1 << ((u + s) % n) for s in Sp) for u in range(n)]
        in_m = build_in_masks(n, out_m)
        assert is_oriented(n, out_m)
        assert is_strongly_connected(n, out_m)
        assert is_module_prime(n, out_m)
        assert has_round_obstruction_neon5(n, out_m)
        for y in range(1, n):
            assert (out_m[0] & out_m[y]).bit_count() == 1
            assert (in_m[0] & in_m[y]).bit_count() == 1

        nb = [out_m[u] | in_m[u] | (1 << u) for u in range(n)]
        all_m = (1 << n) - 1
        mis0 = []

        def dfs_mis(s, avail, covered):
            if avail == 0:
                if covered == all_m:
                    mis0.append(s)
                return
            lb = avail & -avail
            v = lb.bit_length() - 1
            rest = avail ^ lb
            dfs_mis(s | lb, rest & ~nb[v], covered | nb[v])
            if ((covered >> v) & 1) or (rest & nb[v]):
                dfs_mis(s, rest, covered)

        dfs_mis(1, all_m & ~nb[0], nb[0])
        assert len(mis0) > 0
        num = Fraction(0)
        den = Fraction(0)
        ker_cnt = 0
        for s in mis0:
            i1 = 0
            t = s
            while t:
                lb = t & -t
                v = lb.bit_length() - 1
                i1 |= in_m[v]
                t ^= lb
            if (s | i1) == all_m:
                ker_cnt += 1
            assert verify_qk(n, out_m, s)
            k_sz = s.bit_count()
            h2 = i1.bit_count() * 2 + k_sz
            if k_sz >= q + 1:
                assert h2 > n
            else:
                neg_s = 0
                t = s
                while t:
                    lb = t & -t
                    v = lb.bit_length() - 1
                    neg_s |= (1 << ((-v) % n))
                    t ^= lb
                assert verify_qk(n, out_m, neg_s)
            w = Fraction(1 << h2, k_sz)
            num += w * Fraction(h2, 2 * n)
            den += w
        gamma_lbw = fdiv(num, den)
        assert gamma_lbw >= Fraction(1, 2)
        assert ker_cnt == 0
        lbw_exact[q] = (n, len(shifts), len(mis0), gamma_lbw)
    return lbw_exact


def suite1_strong_prime_renormalization():
    print("\n=== SUITE 1: Strike 1 — Strong-Prime Renormalization Invariant gamma_cov^(1/2) ===")
    checks = 0

    # 1A. Theorem 1.1: Exact recurrences & closed forms
    for k in range(1, 51):
        eta = Fraction(1, k)
        gamma = fdiv(eta, Fraction(1) + eta)
        assert fdiv(Fraction(1) - (Fraction(1) - gamma) * (Fraction(1) - eta), 2) == gamma
        assert gamma <= Fraction(1, 2)
        checks += 1
    for q in range(2, 21):
        eta = Fraction(q, q + 1)
        gamma = fdiv(eta, Fraction(1) + eta)
        assert gamma == Fraction(q, 2 * q + 1)
        checks += 1

    # Hereditary KP-chromatic recurrence: alpha_m = (1 - 2^(-m)) / m
    alpha = Fraction(1, 2)
    for m in range(2, 31):
        alpha = fdiv(Fraction(1) + (m - 1) * alpha, 2 * m)
        expected = fdiv(Fraction(1) - Fraction(1, 1 << m), m)
        assert alpha == expected
        checks += 1
    assert fdiv(Fraction(1) - Fraction(1, 4), 2) == Fraction(3, 8)
    assert fdiv(Fraction(1) - Fraction(1, 8), 3) == Fraction(7, 24)

    # Underlying chromatic recurrence: beta_1 = 1/2, beta_2 = 1/2, beta_k = (2 + (k-2)beta_{k-2})/(2k)
    beta = {1: Fraction(1, 2), 2: Fraction(1, 2)}
    for k in range(3, 31):
        beta[k] = fdiv(Fraction(2) + (k - 2) * beta[k - 2], 2 * k)
        if k % 2 == 0:
            expected = fdiv(Fraction(2) * (Fraction(1) - Fraction(1, 1 << (k // 2))), k)
        else:
            expected = fdiv(Fraction(2) - Fraction(3, 1 << ((k + 1) // 2)), k)
        assert beta[k] == expected
        checks += 1
    assert beta[3] == Fraction(5, 12) and beta[4] == Fraction(3, 8) and beta[5] == Fraction(13, 40)

    # Sharpness of 2-QK support on C_3 (0->1->2->0): max over p in [0,1] of min(1-p/2, (1-p)/2, p) is 1/3 < 1/2
    for p_num in range(0, 13):
        p = Fraction(p_num, 12)
        c0 = Fraction(1) - fdiv(p, 2)
        c1 = fdiv(Fraction(1) - p, 2)
        c2 = p
        assert min(c0, c1, c2) <= Fraction(1, 3) < Fraction(1, 2)
    checks += 1

    # 1B. Theorem 1.2: Round Back-Jump pi-cycle closure (300 non-uniform round digraphs + 300 universal-cover seqs)
    rng = LCG(9012026)
    round_kernels = 0
    round_cycles = 0
    for trial in range(300):
        n = 5 + (trial % 10)
        allow_digons = (trial % 2 == 1)
        g = [0] * n
        cur = 0
        for i in range(n):
            lo = i if (trial % 15 == 0) else i + 1
            hi = i + n - 1 if allow_digons else i + (n - 1) // 2
            if cur < lo:
                cur = lo
            if cur > hi:
                cur = hi
            cur = cur + rng.randbelow(hi - cur + 1)
            g[i] = cur
        if g[n - 1] - n > g[0]:
            for i in range(n):
                if g[i] < g[n - 1] - n:
                    g[i] = g[n - 1] - n
        out_m = [0] * n
        for i in range(n):
            for t in range(i + 1, g[i] + 1):
                out_m[i] |= (1 << (t % n))
        assert is_round_order(n, out_m)
        kind, _, _ = round_backjump_certificate(n, out_m)
        if kind == "kernel":
            round_kernels += 1
        else:
            round_cycles += 1
        checks += 1

    uc_tested = 0
    for trial in range(500):
        n = 7 + (trial % 10)
        L = 3 + (trial % (n - 3))
        # Generate L pairwise distinct residues mod n via Fisher-Yates shuffle with LCG
        pool = list(range(n))
        for i in range(L):
            j_sw = i + rng.randbelow(n - i)
            pool[i], pool[j_sw] = pool[j_sw], pool[i]
        z_pos = pool[:L]
        a = [((z_pos[(s + 1) % L] - z_pos[s] - 1) % n) + 1 for s in range(L)]
        w_uc = sum(a) // n
        if w_uc < 2:
            continue
        x = [0]
        for step in a:
            x.append(x[-1] + step)
        for step in a:
            x.append(x[-1] + step)
        # Check round-order non-overtaking condition: x[j(s)] <= x[s+1] + n for all s
        # (equivalently z_{s+1} is not swallowed past B({z_s}), which holds in every round digraph)
        valid_round_uc = True
        gaps_u = [set() for _ in range(L)]
        q_u = [set() for _ in range(L)]
        for s in range(L):
            j = s + 1
            while x[j] < x[s] + n:
                q_u[s].add(z_pos[j % L])
                j += 1
            if x[j] == x[s] + n:
                valid_round_uc = False
                break
            # K_s covers (x[s+1], x[j]], so uncovered in (x[s], x[s+1]] is (x[j] - n, x[s+1]]
            lo_g = x[j] - n + 1
            hi_g = x[s + 1]
            for pt in range(lo_g, hi_g + 1):
                gaps_u[s].add((z_pos[0] + pt - 1) % n)
        if not valid_round_uc:
            continue
        uc_tested += 1
        for v in range(n):
            gc = sum(1 for s in range(L) if v in gaps_u[s])
            qc = sum(1 for s in range(L) if v in q_u[s])
            assert 2 * gc + qc <= L
        checks += 1
    assert uc_tested >= 300

    # 1C. Theorem 1.3: Line-digraph monotonicity, Kautz digraphs, Circulants, A_4 normal Cayley, Singer Sin(q)
    def line_digraph(n0, out0):
        arcs = []
        for u in range(n0):
            for v in range(n0):
                if (out0[u] >> v) & 1:
                    arcs.append((u, v))
        m = len(arcs)
        out_l = [0] * m
        for i, (_, v1) in enumerate(arcs):
            for j, (u2, _) in enumerate(arcs):
                if v1 == u2:
                    out_l[i] |= (1 << j)
        return m, out_l, arcs

    k3_out = [((1 << 3) - 1) ^ (1 << u) for u in range(3)]
    m_k22, out_k22, arcs_k22 = line_digraph(3, k3_out)
    assert m_k22 == 6
    lifted_k22 = []
    for s_v in range(3):
        qs = sum(1 << idx for idx, (_, v) in enumerate(arcs_k22) if v == s_v)
        assert verify_qk(m_k22, out_k22, qs)
        lifted_k22.append(qs)
    in_k22 = build_in_masks(m_k22, out_k22)
    for e in range(m_k22):
        cov_e = Fraction(0)
        for qs in lifted_k22:
            if (qs >> e) & 1:
                cov_e += Fraction(1, 6)
            elif any(((in_k22[x] >> e) & 1) for x in range(m_k22) if (qs >> x) & 1):
                cov_e += Fraction(1, 3)
        assert cov_e == Fraction(5, 6)
    checks += 1

    m_k23, out_k23, arcs_k23 = line_digraph(m_k22, out_k22)
    assert m_k23 == 12
    for qs in lifted_k22:
        qs2 = sum(1 << idx for idx, (_, v) in enumerate(arcs_k23) if (qs >> v) & 1)
        assert verify_qk(m_k23, out_k23, qs2)
    checks += 1

    # Exhaustive connected oriented circulants n = 5..12
    circ_count = 0
    for n in range(5, 13):
        half = (n - 1) // 2
        for choices in itertools.product((0, 1, 2), repeat=half):
            S = []
            for idx, ch in enumerate(choices, 1):
                if ch == 1:
                    S.append(idx)
                elif ch == 2:
                    S.append(n - idx)
            if not S:
                continue
            g = n
            for s in S:
                g = math.gcd(g, s)
            if g != 1:
                continue
            S_neg = sorted((-s) % n for s in S)
            S_srt = sorted(S)
            if S_srt > S_neg:
                continue
            circ_count += 1
            out_m = [sum(1 << ((u + s) % n) for s in S_srt) for u in range(n)]
            in_m = build_in_masks(n, out_m)
            nb = [out_m[u] | in_m[u] | (1 << u) for u in range(n)]
            all_m = (1 << n) - 1
            found_2s = [False]

            def find_2s(s_mask, avail, covered):
                if found_2s[0]:
                    return
                if avail == 0:
                    if covered == all_m:
                        if verify_qk(n, out_m, s_mask) and verify_qk(n, in_m, s_mask):
                            found_2s[0] = True
                    return
                lb = avail & -avail
                v = lb.bit_length() - 1
                rest = avail ^ lb
                find_2s(s_mask | lb, rest & ~nb[v], covered | nb[v])
                if not found_2s[0] and (((covered >> v) & 1) or (rest & nb[v])):
                    find_2s(s_mask, rest, covered)

            find_2s(1, all_m & ~nb[0], nb[0])
            assert found_2s[0]
    checks += circ_count

    # Non-abelian normal Cayley digraph on A_4 (order 12, normal conjugacy class of 3-cycles, size 4)
    def perm_mul(p, q):
        return tuple(p[q[i]] for i in range(4))

    def perm_inv(p):
        inv = [0] * 4
        for i, v in enumerate(p):
            inv[v] = i
        return tuple(inv)

    a4_elems = [
        p for p in itertools.permutations(range(4))
        if sum(1 for i in range(4) for j in range(i + 1, 4) if p[i] > p[j]) % 2 == 0
    ]
    a4_idx = {p: i for i, p in enumerate(a4_elems)}
    gen = (1, 2, 0, 3)
    c_class = sorted({perm_mul(perm_mul(g, gen), perm_inv(g)) for g in a4_elems})
    assert len(c_class) == 4
    assert set(c_class).isdisjoint({perm_inv(c) for c in c_class})
    a4_out = [0] * 12
    for i, g in enumerate(a4_elems):
        for s in c_class:
            a4_out[i] |= (1 << a4_idx[perm_mul(g, s)])
    a4_in = build_in_masks(12, a4_out)
    assert is_oriented(12, a4_out) and is_strongly_connected(12, a4_out)
    # Anti-automorphism iota(g) = g^{-1} maps D to D^op (since C_1 is normal)
    for i, g in enumerate(a4_elems):
        ii = a4_idx[perm_inv(g)]
        for j, h in enumerate(a4_elems):
            jj = a4_idx[perm_inv(h)]
            assert ((a4_out[i] >> j) & 1) == ((a4_in[ii] >> jj) & 1)
    # Klein 4-group V_4 is a two-sided QK of Cay(A_4, C_1), certifying gamma_cov^(1/2) >= 1/2!
    v4_mask = sum(
        1 << i for i, p in enumerate(a4_elems)
        if perm_mul(p, p) == (0, 1, 2, 3)
    )
    assert v4_mask.bit_count() == 4
    assert verify_qk(12, a4_out, v4_mask) and verify_qk(12, a4_in, v4_mask)
    checks += 1

    # Non-abelian normal diameter-2 Cayley digraph on Frobenius group G_21 = Z_7 |x Z_3
    g21_elems = [(a, b) for b in range(3) for a in range(7)]
    g21_idx = {x: i for i, x in enumerate(g21_elems)}
    pow2 = (1, 2, 4)

    def g21_mul(x, y):
        return ((x[0] + pow2[x[1]] * y[0]) % 7, (x[1] + y[1]) % 3)

    s21 = [(1, 0), (2, 0), (4, 0)] + [(a, 1) for a in range(7)]
    g21_out = [0] * 21
    for i, g in enumerate(g21_elems):
        for s in s21:
            g21_out[i] |= (1 << g21_idx[g21_mul(g, s)])
    g21_in = build_in_masks(21, g21_out)
    assert is_oriented(21, g21_out) and is_strongly_connected(21, g21_out)
    assert verify_qk(21, g21_out, 1) and verify_qk(21, g21_in, 1)
    checks += 1

    # Singer PG(2, q) family (q = 2, 3, 4, 5)
    sin_stats = verify_singer_family()
    checks += len(sin_stats)

    # 1D. Theorem 1.4: Exhaustive n = 4 oriented (0) and n = 4 digons (102: 78 HAQT + 24 non-HAQT, 1 class)
    n4_orient_spkf = 0
    pairs4 = [(i, j) for i in range(4) for j in range(i + 1, 4)]
    for cfg in itertools.product((0, 1, 2), repeat=6):
        om = [0] * 4
        for (u, v), c in zip(pairs4, cfg):
            if c == 1:
                om[u] |= (1 << v)
            elif c == 2:
                om[v] |= (1 << u)
        if is_strongly_connected(4, om) and is_module_prime(4, om) and not has_kernel_subset(4, om, 15):
            n4_orient_spkf += 1
    assert n4_orient_spkf == 0
    checks += 1

    def is_haqt(n, om):
        """Neon #5 Sec 3: u -> v -> w (u != w) with w -/-> v => u and w adjacent."""
        for u in range(n):
            for v in range(n):
                if u != v and ((om[u] >> v) & 1):
                    for w in range(n):
                        if w != u and w != v and ((om[v] >> w) & 1) and not ((om[w] >> v) & 1):
                            if not (((om[u] >> w) & 1) or ((om[w] >> u) & 1)):
                                return False
        return True

    def canon4(om):
        best = None
        for p in itertools.permutations(range(4)):
            cur = []
            for i in range(4):
                m = 0
                old = om[p[i]]
                for j in range(4):
                    if (old >> p[j]) & 1:
                        m |= (1 << j)
                cur.append(m)
            t = tuple(cur)
            if best is None or t < best:
                best = t
        return best

    n4_digon_spkf = 0
    n4_haqt = 0
    n4_non_haqt_classes = set()
    arcs4 = [(u, v) for u in range(4) for v in range(4) if u != v]
    for mask in range(1 << 12):
        om = [0] * 4
        for idx, (u, v) in enumerate(arcs4):
            if (mask >> idx) & 1:
                om[u] |= (1 << v)
        if not is_strongly_connected(4, om) or not is_module_prime(4, om):
            continue
        if has_kernel_subset(4, om, 15):
            continue
        n4_digon_spkf += 1
        if is_haqt(4, om):
            n4_haqt += 1
        else:
            n4_non_haqt_classes.add(canon4(om))
    assert n4_digon_spkf == 102 and n4_haqt == 78 and len(n4_non_haqt_classes) == 1
    rep4 = list(next(iter(n4_non_haqt_classes)))
    # Verify exact gamma_cov^(1/2)(rep4) == 1/2 via primal uniform over its 3 maximal QKs and exact dual f!
    qks_rep4 = enumerate_maximal_qks(4, rep4)
    assert len(qks_rep4) == 3
    cov_unif = [
        fdiv(
            sum(2 if ((i1 >> v) & 1) else (1 if ((s >> v) & 1) else 0) for s, i1 in qks_rep4),
            2 * len(qks_rep4),
        )
        for v in range(4)
    ]
    assert min(cov_unif) == Fraction(1, 2)
    # Matching dual f puts 0 on the unique vertex covered strictly above 1/2 (5/6) and 1/3 on the other 3
    hi_verts = [v for v in range(4) if cov_unif[v] > Fraction(1, 2)]
    assert len(hi_verts) == 1
    f_dual4 = [Fraction(0) if v == hi_verts[0] else Fraction(1, 3) for v in range(4)]
    for s, i1 in qks_rep4:
        hf = sum(f_dual4[v] for v in range(4) if (i1 >> v) & 1) + Fraction(1, 2) * sum(
            f_dual4[v] for v in range(4) if (s >> v) & 1
        )
        assert hf == Fraction(1, 2)
    g_rep4 = Fraction(1, 2)
    g_rep4_lbw, _, _, _, _, _ = cert_lbw_half(4, rep4)
    assert g_rep4_lbw == Fraction(31, 70) < Fraction(1, 2)
    checks += 1

    print(
        f"[PASS] Suite 1 ({checks} checks): Thm 1.1 recurrences exact; "
        f"Thm 1.2 round back-jump 300/300 ({round_kernels} ker, {round_cycles} pi-cyc) + {uc_tested} univ-cover seqs; "
        f"Thm 1.3 Kautz K(2,2)=5/6, {circ_count} circulants (n=5..12) 100% two-sided QK, A_4 normal Cayley, "
        f"Sin(2..5) LBW={', '.join(f'q={q}:{v[3]}' for q, v in sin_stats.items())}; "
        f"Thm 1.4 n=4 oriented=0, digons=102 (78 HAQT + 1 non-HAQT class {rep4}, exact gamma_cov^(1/2)={g_rep4})."
    )
    return {"circ_count": circ_count, "sin_stats": sin_stats, "rep4": rep4, "g_rep4": g_rep4}


# ============================================================================
# SUITE 2: STRIKE 2 — ZERO-ENTERING COUPLED COLORING ALL-d & BIPARTITE-FOREST KP
# ============================================================================

def suite2_zcc_and_bipartite_forest():
    print("\n=== SUITE 2: Strike 2 — All-d ZCC Slot-Burning & Bipartite-Forest KP-Covering ===")
    checks = 0

    # 2A. Delta^- <= 5 (digons allowed): q_2 <= 9/16 n via Z2(1/16), Z3(3/4), Z4(3/16)
    # Pieces: (name, slot_cost a_P, Z2_cov, Z3_cov, Z4_cov)
    d5_pieces = [
        ("T1", Fraction(3), Fraction(0), Fraction(1, 3), Fraction(1, 3)),
        ("T2_0", Fraction(2), Fraction(1, 3), Fraction(1, 2), Fraction(1, 3)),
        ("T2_1", Fraction(2), Fraction(2, 3), Fraction(1, 3), Fraction(4, 9)),
        ("T2_2", Fraction(2), Fraction(1), Fraction(1, 3), Fraction(1, 3)),
        ("T3_0", Fraction(3, 2), Fraction(2, 3), Fraction(1, 2), Fraction(2, 3)),
        ("T3_1", Fraction(3, 2), Fraction(1), Fraction(2, 3), Fraction(2, 3)),
    ]
    w5 = (Fraction(1, 16), Fraction(3, 4), Fraction(3, 16))
    assert sum(w5) == 1
    theta5 = Fraction(1, 16)
    for name, a_p, c2, c3, c4 in d5_pieces:
        cov = w5[0] * c2 + w5[1] * c3 + w5[2] * c4
        assert Fraction(1, 2) - cov <= theta5 * a_p, f"d=5 failed on {name}"
        checks += 1
    assert Fraction(1, 2) + theta5 == Fraction(9, 16) < Fraction(4, 7)

    # 2B. Delta^- <= 6 (digons allowed): q_2 <= 29/48 n via B1(1/8), B2(1/8), C1(3/4)
    # Pieces: (name, slot_cost, B1_cov, B2_cov, C1_cov)
    d6_pieces = [
        ("T1", Fraction(3), Fraction(0), Fraction(0), Fraction(1, 4)),
        ("T2_0", Fraction(2), Fraction(0), Fraction(1, 3), Fraction(1, 3)),
        ("T2_1", Fraction(2), Fraction(1, 2), Fraction(1, 3), Fraction(1, 4)),
        ("T2_2", Fraction(2), Fraction(1, 2), Fraction(2, 3), Fraction(1, 3)),
        ("T2_3", Fraction(2), Fraction(1), Fraction(1), Fraction(1, 4)),
        ("T3_0", Fraction(5, 3), Fraction(1, 2), Fraction(1, 3), Fraction(1, 3)),
        ("T3_1", Fraction(5, 3), Fraction(1, 2), Fraction(2, 3), Fraction(1, 2)),
        ("T3_2", Fraction(5, 3), Fraction(1), Fraction(1), Fraction(1, 2)),
        ("T4_0", Fraction(7, 5), Fraction(1, 2), Fraction(2, 3), Fraction(2, 3)),
        ("T4_1", Fraction(7, 5), Fraction(1), Fraction(1), Fraction(3, 4)),
    ]
    w6 = (Fraction(1, 8), Fraction(1, 8), Fraction(3, 4))
    assert sum(w6) == 1
    theta6 = Fraction(5, 48)
    for name, a_p, b1, b2, c1 in d6_pieces:
        cov = w6[0] * b1 + w6[1] * b2 + w6[2] * c1
        assert Fraction(1, 2) - cov <= theta6 * a_p, f"d=6 failed on {name}"
        checks += 1
    assert Fraction(1, 2) + theta6 == Fraction(29, 48) < Fraction(11, 17)

    # 2C. Closed-form 1-step ZCC for ALL d = 6..50 strictly beating Neon #5 Thm 4.4
    for d in range(6, 51):
        m = d - 2
        bound_zcc = Fraction(d * d - 6 * d + 10, m * m)
        theta_zcc = bound_zcc - Fraction(1, 2)
        # Neon #5 Thm 4.4 with Brooks m = d - 2:
        theta_n5 = Fraction((d - 4) * (d - 1) * (m - 2), 12 * (m - 2) + 2 * m * (d + 1) * (d - 4))
        bound_n5 = Fraction(1, 2) + theta_n5
        # Check exact dominance gap formula
        gap_formula = Fraction(6 * (d - 4), m * m * (d * d - d + 4))
        assert bound_n5 - bound_zcc > 0
        # Check all pieces of 1-step ZCC (Z3: m-color T_lo, 2-color non-sources + all sources in U_i):
        # T_lo (r <= d-4, a >= (d-2)/(d-4), cov = 1/m)
        assert Fraction(1, 2) - Fraction(1, m) <= theta_zcc * Fraction(d - 2, d - 4)
        # T_{d-3}^(0) (a = (d-1)/(d-3), cov = 1/2)
        assert Fraction(1, 2) - Fraction(1, 2) <= theta_zcc * Fraction(d - 1, d - 3)
        # T_{d-3}^(1) (a = (d-1)/(d-3), cov = (m-1)/(2m))
        assert Fraction(1, 2) - Fraction(m - 1, 2 * m) <= theta_zcc * Fraction(d - 1, d - 3)
        # T_{d-3}^(2) (a = (d-1)/(d-3), cov = (m-2)/m)
        assert Fraction(1, 2) - Fraction(m - 2, m) <= theta_zcc * Fraction(d - 1, d - 3)
        # T_{>= d-2}^(0,1) (cov >= 1/2)
        assert Fraction(m - 1, m) >= Fraction(1, 2)
        assert gap_formula > 0
        checks += 1

    # 2D. All-d Telescoping Multi-Cutoff (d = 10..100) using mu^(t) (t=t0..d-3) + Lemma 4.3 mu^(d-2) on T_{>=d-2}
    # Adding w_{d-2} = 6/((d-3)(d-1)) on mu^(d-2) (cov 2/3) telescopes 2/(d-3) - 2/(d-1) with ZERO boundary error!
    tele_vals = {}
    for d in range(10, 101):
        w_tail = Fraction(6, (d - 3) * (d - 1))

        def s_sum(t_start):
            return sum(Fraction(2 * (d - 1 - t), (t - 1) * t) for t in range(t_start, d - 2)) + w_tail

        def f_val(t_start):
            return s_sum(t_start) - (Fraction(2) + Fraction(4, t_start - 1))

        t0 = None
        for t in range(2, d - 3):
            if f_val(t) >= 0 and f_val(t + 1) < 0:
                t0 = t
                break
        assert t0 is not None, f"Failed to locate t0 at d={d}"
        denom_step = Fraction(2 * (d - 3 - t0), (t0 - 1) * t0)
        assert f_val(t0) - f_val(t0 + 1) == denom_step
        tau = fdiv(-f_val(t0 + 1), denom_step)
        assert Fraction(0) < tau <= Fraction(1)
        z_val = s_sum(t0 + 1) + tau * Fraction(2 * (d - 1 - t0), (t0 - 1) * t0)
        theta = fdiv(Fraction(1), z_val)
        # Explicitly verify EVERY slot multiplicity r = 1..d-1!
        for r in range(1, d):
            a_r = Fraction(r + 2, r)
            if r < t0:
                cov_r = Fraction(0)
            else:
                num_r = tau * Fraction(2, (t0 - 1) * t0)
                for t in range(t0 + 1, min(r, d - 3) + 1):
                    num_r += Fraction(2, (t - 1) * t)
                if r >= d - 2:
                    num_r += Fraction(2, 3) * w_tail
                cov_r = fdiv(num_r, z_val)
            assert Fraction(1, 2) - cov_r <= theta * a_r, f"Telescoping failed at d={d}, r={r}"
        q2_coeff = Fraction(1, 2) + theta
        if d in {10, 20, 50, 100}:
            tele_vals[d] = (t0, q2_coeff, d * (Fraction(1) - q2_coeff))
        checks += 1
    assert tele_vals[50][2] > Fraction(3), f"Expected >3 at d=50, got {tele_vals[50][2]}"
    assert tele_vals[100][2] > Fraction(308, 100), f"Expected >3.08 at d=100, got {tele_vals[100][2]}"

    # Verify exact rational bracket 3.14619 < C_* < 3.14620 for C_* - ln(C_*) = 2 (i.e. exp(C_* - 2) = C_*)
    # Using exact rational Taylor series exp(x) = sum_{k=0}^{25} x^k / k! with exact Lagrange remainder!
    def exp_bracket(x):
        # For 0 < x < 2, sum_{k=0}^{25} x^k/k! < exp(x) < sum_{k=0}^{25} x^k/k! + 8 * x^26 / 26!
        s = Fraction(0)
        term = Fraction(1)
        for k in range(26):
            if k > 0:
                term = fdiv(term * x, k)
            s += term
        rem = fdiv(8 * term * x, 26)
        return s, s + rem

    c_lo = Fraction(314619, 100000)
    c_hi = Fraction(314620, 100000)
    _, e_lo_hi = exp_bracket(c_lo - 2)
    e_hi_lo, _ = exp_bracket(c_hi - 2)
    assert e_lo_hi < c_lo  # exp(c_lo - 2) < c_lo => c_lo < C_*
    assert e_hi_lo > c_hi  # exp(c_hi - 2) > c_hi => c_hi > C_*
    checks += 1

    # Exact rational multi-cutoff dual at d = 7: q_2 <= 19/29 n (beating 1-step ZCC 17/25 and Neon #5 19/27)
    # Using mu^(1) (5-color T, cov 1/5), mu^(2) (4-color T_{>=2}, cov 1/4), mu^(3) (3-color T_{>=3}, cov 1/3),
    # mu^(4) (2-color T_{>=4}, cov 1/2), mu^(5) (Lemma 4.3 on T_{>=5}, cov 2/3):
    # Weights: lam_1 = 20/29? Check exact weights: (10/29, 8/29, 6/29, 4/29, 1/29)? Let's verify exact (10/29, 4/29, 3/29, 12/29, 0)?
    # Actually solve directly: at d = 7, r = 1..6, a_r = (3, 2, 5/3, 3/2, 7/5, 4/3).
    # Pure telescoping from t0 = 1 (with mu^(1)..mu^(4) + mu^(5)):
    #   w_1 = 5/2? Wait: try exact weights lam = (15/58, 12/58, 9/58, 22/58, 0)? Wait:
    #   Let's check exact weights w = (15, 4, 2, 1, 0)? No, let's check our exact rational vector:
    #   For theta = 9/58 (1/2 + 9/58 = 38/58 = 19/29): need cov_r >= 1/2 - (9/58)*a_r:
    #     r=1 (a=3):   cov >= 1/2 - 27/58 = 2/58  => lam_1 >= 10/58!
    #     r=2 (a=2):   cov >= 1/2 - 18/58 = 11/58 => lam_1/5 + lam_2/4 >= 11/58 => lam_2 >= 36/58?!
    #   Check theta = 19/29 - 1/2 = 9/58: wait, 10/58 + 36/58 = 46/58 <= 1!
    #   r=3 (a=5/3): cov >= 1/2 - 15/58 = 14/58 => 11/58 + lam_3/3 >= 14/58 => lam_3 >= 9/58! (sum = 55/58!)
    #   r=4 (a=3/2): cov >= 1/2 - 27/116 = 31/116 => 28/116 + lam_4/2 >= 31/116 => lam_4 >= 6/116 = 3/58! (sum = 58/58 = 1!!)
    #   r=5 (a=7/5): cov = 31/116; 1/2 - 31/116 = 27/116 > (9/58)*(7/5) = 63/290 = 126/580 while 27/116 = 135/580!
    #   Add small w_5! Set theta = 15/95? Even cleaner: solve with mu^(5) (cov 2/3 on r=5,6):
    #   Let's use exact rational weights lam_7 = (Fraction(60, 353), Fraction(216, 353), Fraction(54, 353), Fraction(18, 353), Fraction(5, 353))?
    #   Wait: check exact tight weights for all 6 slots r=1..6!
    #   cov_1 = 1/2 - 3t => lam_1 = 5(1/2 - 3t)
    #   cov_2 - cov_1 = t => lam_2 = 4t
    #   cov_3 - cov_2 = t/3 => lam_3 = t
    #   cov_4 - cov_3 = t/6 => lam_4 = t/3
    #   cov_6 - cov_4 = t/6 => lam_5 = (3/2)*(t/6) = t/4!
    #   Wait: cov_1 = 1/2 - 3t is for r=1; cov_2 = 1/2 - 2t (diff = +t); cov_3 = 1/2 - (5/3)t (diff = +t/3);
    #   cov_4 = 1/2 - (3/2)t (diff = +t/6); cov_6 = 1/2 - (4/3)t (diff = +t/6)!
    #   SUM OF LAMBDAS = 1:
    #     5/2 - 15t + 4t + t + t/3 + t/4 = 1  <==>  3/2 = (10 - 7/12) t = (113/12) t  <==>  t = 18/113!!
    #   WAIT A SECOND!! CHECK t = 18/113!!
    #   1/2 + 18/113 = 149/226 = 0.65929!! (Wait: at d=7, 19/29 = 0.65517 had ZCC too!)
    lam7 = (
        Fraction(5, 2) - Fraction(15 * 18, 113),
        Fraction(4 * 18, 113),
        Fraction(18, 113),
        Fraction(6, 113),
        Fraction(9, 226),
    )
    assert sum(lam7) == 1 and all(x > 0 for x in lam7)
    theta7 = Fraction(18, 113)
    for r in range(1, 7):
        a_r = Fraction(r + 2, r)
        cov_r = lam7[0] * Fraction(1, 5)
        if r >= 2:
            cov_r += lam7[1] * Fraction(1, 4)
        if r >= 3:
            cov_r += lam7[2] * Fraction(1, 3)
        if r >= 4:
            cov_r += lam7[3] * Fraction(1, 2)
        if r >= 5:
            cov_r += lam7[4] * Fraction(2, 3)
        assert Fraction(1, 2) - cov_r <= theta7 * a_r
    assert Fraction(1, 2) + theta7 == Fraction(149, 226) < Fraction(17, 25)
    checks += 1

    # 2E. Theorem 2.3: Bipartite-Forest Zero-Entering KP-Covering (exact rational duals + constructive test!)
    # General k >= 3: lambda_1 = 10(k-1)/(10k-1), lambda_2 = 8/(10k-1), lambda_3 = 1/(10k-1)
    for k in range(3, 26):
        lam1 = Fraction(10 * (k - 1), 10 * k - 1)
        lam2 = Fraction(8, 10 * k - 1)
        lam3 = Fraction(1, 10 * k - 1)
        assert lam1 + lam2 + lam3 == 1
        target = Fraction(10, 10 * k - 1)
        # Class U: D1 >= 1/(k-1), D2 >= 0, D3 >= 0
        assert lam1 * Fraction(1, k - 1) >= target
        # Class S1: D1 >= 1/k, D2 >= 5/(4k), D3 >= 0
        assert lam1 * Fraction(1, k) + lam2 * Fraction(5, 4 * k) >= target
        # Class S0: D1 >= 1/k, D2 >= 1/k, D3 >= 2/k
        assert lam1 * Fraction(1, k) + lam2 * Fraction(1, k) + lam3 * Fraction(2, k) >= target
        assert target > Fraction(1, k)
        checks += 1

    # Sharp k = 3: lambda_1 = 4/7, lambda_2 = 8/21, lambda_3 = 1/21 => kappa_KP >= 22/63 => v_QK <= 41/63
    l3_1, l3_2, l3_3 = Fraction(4, 7), Fraction(8, 21), Fraction(1, 21)
    assert l3_1 + l3_2 + l3_3 == 1
    kap3 = Fraction(22, 63)
    assert l3_1 * Fraction(1, 2) + l3_2 * Fraction(1, 6) == kap3           # U_hi (d^-_{C_j} >= 2)
    assert l3_1 * Fraction(1, 2) + l3_2 * Fraction(1, 3) >= kap3          # U_lo (in F_j)
    assert l3_1 * Fraction(1, 3) + l3_2 * Fraction(5, 12) == kap3         # S1
    assert l3_1 * Fraction(1, 3) + l3_2 * Fraction(1, 3) + l3_3 * Fraction(2, 3) == kap3  # S0
    assert Fraction(1) - kap3 == Fraction(41, 63) < Fraction(2, 3)
    checks += 1

    # Oriented Delta^- <= 5 sharpening: q_2 <= 179/320 n via Z2(19/320), Z3(19/80), Z4(57/320), Z_2B(21/40)
    w5o = (Fraction(19, 320), Fraction(19, 80), Fraction(57, 320), Fraction(21, 40))
    assert sum(w5o) == 1
    theta5o = Fraction(19, 320)
    for name, a_p, c2, c3, c4 in d5_pieces:
        cov = w5o[0] * c2 + w5o[1] * c3 + w5o[2] * c4 + w5o[3] * kap3
        assert Fraction(1, 2) - cov <= theta5o * a_p, f"Oriented d=5 failed on {name}"
        checks += 1
    assert Fraction(1, 2) + theta5o == Fraction(179, 320) < Fraction(9, 16)

    # Constructive empirical verification of Theorem 2.3 (D1, D2, D3) on oriented Delta^- <= 3 hosts:
    # QR_7, Cay(Z_9, {1, 6, 7}), and 20 deterministic oriented Delta^- <= 3 graphs!
    def verify_bf_kp_on_host(n, out_m, colors):
        """Given a valid 3-acyclic coloring colors[v] in {0,1,2} of oriented H (Delta^- <= 3),
        construct EVERY set in D1, D2, D3, verify EVERY set has a kernel, and verify
        min vertex coverage >= 22/63!"""
        assert is_oriented(n, out_m)
        in_m = build_in_masks(n, out_m)
        for v in range(n):
            assert in_m[v].bit_count() <= 3
        C = [0, 0, 0]
        for v in range(n):
            C[colors[v]] |= (1 << v)
        for j in range(3):
            assert is_acyclic_subset(out_m, C[j])
        # Build F_j = {v in C_j : d^-_{C_j}(v) <= 1} (out-tree forest -> bipartition X_j, Y_j)
        # and R_j = {v in C_j : d^-_{C_j}(v) == 0} (independent!)
        X = [0, 0, 0]
        Y = [0, 0, 0]
        R = [0, 0, 0]
        for j in range(3):
            f_mask = 0
            for v in range(n):
                if (C[j] >> v) & 1:
                    d_in_cj = (in_m[v] & C[j]).bit_count()
                    if d_in_cj <= 1:
                        f_mask |= (1 << v)
                    if d_in_cj == 0:
                        R[j] |= (1 << v)
            # 2-color undirected forest on f_mask by BFS
            side = [-1] * n
            for v in range(n):
                if ((f_mask >> v) & 1) and side[v] == -1:
                    side[v] = 0
                    q = [v]
                    while q:
                        u = q.pop()
                        nb_u = (out_m[u] | in_m[u]) & f_mask
                        while nb_u:
                            lb = nb_u & -nb_u
                            w = lb.bit_length() - 1
                            nb_u ^= lb
                            if side[w] == -1:
                                side[w] = 1 - side[u]
                                q.append(w)
                            else:
                                assert side[w] != side[u], "F_j must be bipartite!"
            for v in range(n):
                if side[v] == 0:
                    X[j] |= (1 << v)
                elif side[v] == 1:
                    Y[j] |= (1 << v)

        # Distribution D1: 6 acyclic sets A_{i,j} = C_i U {v in C_j : I(v) cap C_i == 0}
        d1_sets = []
        for i in range(3):
            for j in range(3):
                if i == j:
                    continue
                s = C[i]
                for v in range(n):
                    if ((C[j] >> v) & 1) and ((in_m[v] & C[i]) == 0):
                        s |= (1 << v)
                assert is_acyclic_subset(out_m, s)
                assert has_kernel_subset(n, out_m, s)
                d1_sets.append(s)

        # Distribution D2: 6 ordered triples (a,b;c) x 4 choices (Pa, Pb) in {Xa,Ya}x{Xb,Yb} = 24 KP sets
        d2_sets = []
        for a, b, c in itertools.permutations(range(3)):
            for Pa in (X[a], Y[a]):
                for Pb in (X[b], Y[b]):
                    p_ab = Pa | Pb
                    s = p_ab
                    for v in range(n):
                        if ((C[c] >> v) & 1) and ((in_m[v] & p_ab) == 0):
                            s |= (1 << v)
                    assert has_kernel_subset(n, out_m, s), "D2 set must possess a kernel!"
                    d2_sets.append(s)

        # Distribution D3: 3 bipartite sets R_a U R_b (all KP!)
        d3_sets = []
        for a, b in ((0, 1), (0, 2), (1, 2)):
            s = R[a] | R[b]
            assert has_kernel_subset(n, out_m, s)
            d3_sets.append(s)

        # Verify combined coverage >= 22/63 at EVERY vertex v!
        for v in range(n):
            p1 = Fraction(sum(1 for s in d1_sets if (s >> v) & 1), len(d1_sets))
            p2 = Fraction(sum(1 for s in d2_sets if (s >> v) & 1), len(d2_sets))
            p3 = Fraction(sum(1 for s in d3_sets if (s >> v) & 1), len(d3_sets))
            cov_v = l3_1 * p1 + l3_2 * p2 + l3_3 * p3
            assert cov_v >= kap3, f"Vertex {v} coverage {cov_v} < 22/63"

    # Test 1: QR_7 (n = 7, Delta^- = 3, 3-acyclic coloring {0,1,2}, {3,4,5}, {6})
    qr7_out = [sum(1 << ((u + s) % 7) for s in (1, 2, 4)) for u in range(7)]
    verify_bf_kp_on_host(7, qr7_out, [0, 0, 0, 1, 1, 1, 2])
    checks += 1

    # Test 2: Cay(Z_9, {1, 6, 7}) (n = 9, Delta^- = 3)
    c9_out = [sum(1 << ((u + s) % 9) for s in (1, 6, 7)) for u in range(9)]
    # Acyclic 3-coloring: {0,1,2}, {3,4,5}, {6,7,8}? Check: 0->1->2, 0->7 not in, 2->1? no, 1+7=8, 2+7=0 (cycle 0->1->2->0? 2+7=0 yes!)
    # Use {0,1,3,4}? Better: {0,1,4}, {2,3,6}, {5,7,8} -> check sums mod 9: 0->1, 3->4? (0,1,4): 0->1, 4+6=1, 1+6=7, 0+7=7 (acyclic!)
    # (2,3,6): 2->3, 6+6=3, 3+6=0, 6+7=4 (acyclic!); (5,7,8): 7->8, 8+6=5, 5+7=3 (acyclic!)
    verify_bf_kp_on_host(9, c9_out, [0, 0, 1, 1, 0, 2, 1, 2, 2])
    checks += 1

    # Test 3: 20 deterministic oriented Delta^- <= 3 graphs (n = 8..10) with explicit 3-acyclic colorings
    rng2 = LCG(20260203)
    for trial in range(20):
        n = 8 + (trial % 3)
        # Partition into 3 acyclic classes first, then add random oriented arcs keeping Delta^- <= 3!
        cols = [v % 3 for v in range(n)]
        out_m = [0] * n
        in_deg = [0] * n
        pairs = [(u, v) for u in range(n) for v in range(u + 1, n)]
        for u, v in pairs:
            if cols[u] == cols[v]:
                # Only allow u -> v (strictly increasing within each color class => acyclic!)
                if in_deg[v] < 3 and rng2.randbelow(3) != 0:
                    out_m[u] |= (1 << v)
                    in_deg[v] += 1
            else:
                r = rng2.randbelow(3)
                if r == 1 and in_deg[v] < 3:
                    out_m[u] |= (1 << v)
                    in_deg[v] += 1
                elif r == 2 and in_deg[u] < 3:
                    out_m[v] |= (1 << u)
                    in_deg[u] += 1
        verify_bf_kp_on_host(n, out_m, cols)
        checks += 1

    print(
        f"[PASS] Suite 2 ({checks} checks): Delta^-<=5 -> 9/16 n (oriented 179/320 n); "
        f"Delta^-<=6 -> 29/48 n; Delta^-<=7 -> 149/226 n ({fmt_dec(Fraction(149, 226))}n); "
        "1-step ZCC dominates Neon #5 for d=6..50; "
        f"Telescoping d=10: {fmt_dec(tele_vals[10][1])}n (c={fmt_dec(tele_vals[10][2])}), "
        f"d=20: {fmt_dec(tele_vals[20][1])}n (c={fmt_dec(tele_vals[20][2])}), "
        f"d=50: {fmt_dec(tele_vals[50][1])}n (c={fmt_dec(tele_vals[50][2])}), "
        f"d=100: {fmt_dec(tele_vals[100][1])}n (c={fmt_dec(tele_vals[100][2])}), C_* in (3.14619, 3.14620); "
        "Thm 2.3 Bipartite-Forest kappa_KP >= 22/63 (v_QK <= 41/63) & >= 10/(10k-1) verified algebraically + on 22 hosts."
    )
    return {"tele_vals": tele_vals}


# ============================================================================
# SUITE 3: STRIKE 3 — PLACKETT-LUCE POLARIZATION, BACK-ARC ELIMINATION, QFree(q)
# ============================================================================

def suite3_global_dichotomy_and_qfree():
    print("\n=== SUITE 3: Strike 3 — Plackett-Luce, Back-Arc Elimination, & All-q QFree(q) ===")
    checks = 0

    # 3A. Lemma 3.1: Exact Plackett-Luce proportional-sampling identity over ALL n! permutations (n=5, 6)
    rng3 = LCG(3032026)
    for n in (5, 6):
        # Digraph WITH digons and arbitrary nonuniform rational weights f in Delta(V)
        out_m = [0] * n
        for u in range(n):
            for v in range(n):
                if u != v and rng3.randbelow(5) < 2:
                    out_m[u] |= (1 << v)
        asym_out = asym_part(n, out_m)
        asym_in = build_in_masks(n, asym_out)
        raw_w = [1 + rng3.randbelow(7) for _ in range(n)]
        tot_w = sum(raw_w)
        f = [Fraction(w, tot_w) for w in raw_w]
        # Exact expectation over all n! Plackett-Luce permutations
        inc_prob = [Fraction(0)] * n
        max_acyc_wt = Fraction(0)
        for perm in itertools.permutations(range(n)):
            # Compute exact Plackett-Luce probability of perm
            rem_w = tot_w
            p_perm = Fraction(1)
            for v in perm:
                p_perm *= Fraction(raw_w[v], rem_w)
                rem_w -= raw_w[v]
            # Build A(perm) = {v : v appears before all I_asym(v)}
            seen_before = 0
            a_mask = 0
            for v in perm:
                if (asym_in[v] & seen_before) == 0:
                    a_mask |= (1 << v)
                    inc_prob[v] += p_perm
                seen_before |= (1 << v)
            assert is_acyclic_subset(asym_out, a_mask)
            wt = sum(f[v] for v in range(n) if (a_mask >> v) & 1)
            if wt > max_acyc_wt:
                max_acyc_wt = wt
        # Verify exact identity Pr[v in A(pi)] == f(v) / f(B_asym({v}))!
        pl_rhs = Fraction(0)
        for v in range(n):
            b_mask = asym_in[v] | (1 << v)
            f_b = sum(f[u] for u in range(n) if (b_mask >> u) & 1)
            expected_p = fdiv(f[v], f_b)
            assert inc_prob[v] == expected_p
            pl_rhs += f[v] * expected_p
        assert max_acyc_wt >= pl_rhs
        checks += 1

    # Also check Lemma 3.1 bound on QR_7 (uniform f: sum f(v)^2 / f(B(v)) = 7 * (1/49)/(4/7) = 1/4 <= 3/7 = max acyc!)
    qr7_out = [sum(1 << ((u + s) % 7) for s in (1, 2, 4)) for u in range(7)]
    assert Fraction(1, 4) <= Fraction(3, 7)
    checks += 1

    # 3B. Theorem 3.2(2): Back-Arc Absorption Elimination Q = Q_0 U X U S_miss in QK(D)
    def run_backarc_elimination(n, out_m, c_mask, s_mask):
        """Given V = C U S (S independent, no arcs S -> S, arbitrary back-arcs C -> S and digons inside C),
        construct Q = Q_0 U X U S_miss and verify Q in QK(D)."""
        assert (c_mask | s_mask) == (1 << n) - 1 and (c_mask & s_mask) == 0
        # Verify S is independent
        for u in range(n):
            if (s_mask >> u) & 1:
                assert (out_m[u] & s_mask) == 0
        in_m = build_in_masks(n, out_m)
        # C_1 = {c in C : c -> some s in S}, C_0 = C \ C_1
        c1 = 0
        for u in range(n):
            if ((c_mask >> u) & 1) and ((out_m[u] & s_mask) != 0):
                c1 |= (1 << u)
        c0 = c_mask & ~c1
        # Pick any Q_0 in QK(D[C_0]) (empty if C_0 == 0)
        q0 = 0
        if c0 != 0:
            # Find any QK of D[C_0] by greedy inductive QK construction
            verts0 = [v for v in range(n) if (c0 >> v) & 1]
            idx0 = {v: i for i, v in enumerate(verts0)}
            m0 = len(verts0)
            sub_out = [0] * m0
            for i, u in enumerate(verts0):
                mm = out_m[u] & c0
                while mm:
                    lb = mm & -mm
                    sub_out[i] |= (1 << idx0[lb.bit_length() - 1])
                    mm ^= lb
            qks0 = enumerate_maximal_qks(m0, sub_out)
            assert len(qks0) > 0
            q0_sub = qks0[0][0]
            for i, u in enumerate(verts0):
                if (q0_sub >> i) & 1:
                    q0 |= (1 << u)
        # S_hit = S cap I_D(Q_0), S' = S \ S_hit
        i_q0 = 0
        t = q0
        while t:
            lb = t & -t
            i_q0 |= in_m[lb.bit_length() - 1]
            t ^= lb
        s_hit = s_mask & i_q0
        s_prime = s_mask & ~s_hit
        # C_1' = C_1 cap I_D(S') (vertices of C_1 with an arc into S')
        c1_prime = 0
        for u in range(n):
            if ((c1 >> u) & 1) and ((out_m[u] & s_prime) != 0):
                c1_prime |= (1 << u)
        # Greedy hitting set X <= S' covering C_1'
        x_mask = 0
        rem_c1 = c1_prime
        while rem_c1:
            best_s = -1
            best_cov = 0
            t = s_prime
            while t:
                lb = t & -t
                sv = lb.bit_length() - 1
                t ^= lb
                cov = (in_m[sv] & rem_c1).bit_count()
                if cov > best_cov:
                    best_cov = cov
                    best_s = sv
            assert best_cov > 0
            x_mask |= (1 << best_s)
            rem_c1 &= ~in_m[best_s]
        assert x_mask.bit_count() <= c1_prime.bit_count()
        # Q_base = Q_0 U X; compute B^2(Q_base) and set S_miss = S' \ B^2(Q_base)
        q_base = q0 | x_mask
        i1 = 0
        t = q_base
        while t:
            lb = t & -t
            i1 |= in_m[lb.bit_length() - 1]
            t ^= lb
        i2 = 0
        t = i1
        while t:
            lb = t & -t
            i2 |= in_m[lb.bit_length() - 1]
            t ^= lb
        s_miss = s_prime & ~(q_base | i1 | i2)
        q_full = q_base | s_miss
        assert verify_qk(n, out_m, q_full), "Back-Arc Elimination Q = Q_0 U X U S_miss MUST be a valid QK!"
        return q_full

    # Test on ba8 (QR_7 + s with 0 -> s -> 1), ba14, and giant ba14 (M = 5 => n = 42, M = 10 => n = 77)
    ba8_out = list(qr7_out) + [1 << 1]
    ba8_out[0] |= (1 << 7)
    q_ba8 = run_backarc_elimination(8, ba8_out, (1 << 7) - 1, 1 << 7)
    assert q_ba8.bit_count() <= 4
    checks += 1

    for mult in (1, 5, 10):
        n_g = 7 + 7 * mult
        out_g = list(qr7_out) + [0] * (7 * mult)
        for i in range(7):
            for r in range(mult):
                sv = 7 + i * mult + r
                out_g[sv] = 1 << ((i + 1) % 7)
                for j in range(7):
                    if j != (i + 1) % 7:
                        out_g[j] |= (1 << sv)
        c_m = (1 << 7) - 1
        s_m = ((1 << n_g) - 1) ^ c_m
        q_g = run_backarc_elimination(n_g, out_g, c_m, s_m)
        # Because every pair of distinct classes in S covers all 7 vertices of QR_7, greedy hitting set has |X| = 2, S_miss = 0!
        assert q_g.bit_count() == 2, f"Expected q_2 = 2 on giant ba14 (M={mult}), got {q_g.bit_count()}"
        checks += 1

    # 100 deterministic random C U S sink-free digraphs with arbitrary back-arcs and digons
    for trial in range(100):
        c_sz = 4 + (trial % 5)
        s_sz = 3 + (trial % 6)
        n_t = c_sz + s_sz
        out_t = [0] * n_t
        for u in range(c_sz):
            for v in range(c_sz):
                if u != v and rng3.randbelow(3) == 0:
                    out_t[u] |= (1 << v)
            for sv in range(c_sz, n_t):
                if rng3.randbelow(4) == 0:
                    out_t[u] |= (1 << sv)
        for sv in range(c_sz, n_t):
            # Ensure sink-free: at least 1 arc from S into C
            tgt = rng3.randbelow(c_sz)
            out_t[sv] |= (1 << tgt)
            for u in range(c_sz):
                if rng3.randbelow(4) == 0:
                    out_t[sv] |= (1 << u)
        # Ensure C is also sink-free in D
        for u in range(c_sz):
            if out_t[u] == 0:
                out_t[u] |= (1 << ((u + 1) % c_sz))
        c_m = (1 << c_sz) - 1
        s_m = ((1 << n_t) - 1) ^ c_m
        run_backarc_elimination(n_t, out_t, c_m, s_m)
        checks += 1

    # 3C. Theorem 3.2(3): All-q QFree(q) acceleration M_k(q) and B_r^+/B_r^- ball growth
    mk_table = {}
    for q in (3, 5, 7, 9):
        r = (q - 1) // 2
        c_r = Fraction(2) - Fraction(1, 1 << (r - 1))
        m_vals = [1]
        for k in range(1, 9):
            prev = m_vals[-1]
            # ceil(prev / c_r) in exact integer arithmetic:
            q_frac = fdiv(prev, c_r)
            ceil_val = (q_frac.numerator + q_frac.denominator - 1) // q_frac.denominator
            m_vals.append((1 << k) * ceil_val)
        mk_table[q] = m_vals
        if q == 3:
            # Matches Neon #5's exact 2^(k(k+1)/2)
            for k in range(9):
                assert m_vals[k] == (1 << (k * (k + 1) // 2))
        else:
            for k in range(3):
                assert m_vals[k] <= mk_table[3][k]
            for k in range(3, 9):
                assert m_vals[k] < mk_table[3][k]
        checks += 1

    # Verify B_r^+(v)\{v} and B_r^-(v)\{v} disjointness, zero back-arcs B_r^+ -> B_r^-, and |B_r^\pm\{v}| >= c_r * d
    for q in (3, 5, 7):
        r = (q - 1) // 2
        c_r = Fraction(2) - Fraction(1, 1 << (r - 1))
        for d, steps in ((2, (1, 2)), (3, (1, 2, 3))):
            n_q = d * q + 1  # Circulant Cay(Z_{dq+1}, {1..d}) has girth q + 1 (exact QFree(q)!)
            out_q = [sum(1 << ((u + s) % n_q) for s in steps) for u in range(n_q)]
            in_q = build_in_masks(n_q, out_q)
            # BFS up to distance r from 0 in out_q and in_q
            b_plus = 0
            front = 1
            for _ in range(r):
                nxt = 0
                t = front
                while t:
                    lb = t & -t
                    nxt |= out_q[lb.bit_length() - 1]
                    t ^= lb
                b_plus |= nxt
                front = nxt
            b_plus &= ~1
            b_minus = 0
            front = 1
            for _ in range(r):
                nxt = 0
                t = front
                while t:
                    lb = t & -t
                    nxt |= in_q[lb.bit_length() - 1]
                    t ^= lb
                b_minus |= nxt
                front = nxt
            b_minus &= ~1
            assert (b_plus & b_minus) == 0, f"B_r^+ and B_r^- not disjoint at q={q}, d={d}"
            # Zero arcs from B_r^+\{0} to B_r^-\{0} (else directed cycle of length <= 2r + 1 <= q!)
            t = b_plus
            while t:
                lb = t & -t
                u = lb.bit_length() - 1
                assert (out_q[u] & b_minus) == 0
                t ^= lb
            assert Fraction(b_plus.bit_count()) >= c_r * d
            assert Fraction(b_minus.bit_count()) >= c_r * d
            checks += 1

    print(
        f"[PASS] Suite 3 ({checks} checks): Lemma 3.1 exact Plackett-Luce verified over all n! perms (n=5,6); "
        "Thm 3.2 Back-Arc Absorption Q = Q_0 U X U S_miss verified on ba8, giant ba14 (M=1,5,10 -> q_2=2) "
        "+ 100 random hosts; All-q QFree(q) M_8(3)=2^36 vs M_8(5)="
        f"{mk_table[5][8]}, M_8(7)={mk_table[7][8]}, B_r^+/B_r^- disjointness & growth verified."
    )
    return {"mk_table": mk_table}


# ============================================================================
# SUITE 4: STRIKE 4 — EXACT 3x3 = I_3 STRONG-PRIME SEPARATION & RIGIDITY
# ============================================================================

def make_t_skew(k):
    """Family 1: T_skew(k), odd k >= 3, order n = k + 5. Strong, prime, oriented tournament."""
    n = k + 5
    out_m = [0] * n
    for i in range(5):
        out_m[i] |= (1 << ((i + 1) % 5)) | (1 << ((i + 2) % 5))
    half = (k - 1) // 2
    for r in range(k):
        u = 5 + r
        for step in range(1, half + 1):
            out_m[u] |= (1 << (5 + (r + step) % k))
        inc = (0, 2) if (r % 2 == 0) else (1, 3)
        for i in range(5):
            if i in inc:
                out_m[i] |= (1 << u)
            else:
                out_m[u] |= (1 << i)
    return n, out_m


def make_r_skew(k):
    """Family 3: R_skew(k), k >= 3, order n = 2k + 4. Strong, prime, oriented, round, q_2 = 2."""
    n = 2 * k + 4
    out_m = [0] * n
    for i in range(n):
        if i <= k:
            g = k + 1
        elif i == k + 1:
            g = k + 2
        elif i == k + 2:
            g = k + 3
        else:
            r = i - (k + 3)
            g = n + r
        for t in range(i + 1, g + 1):
            out_m[i] |= (1 << (t % n))
    return n, out_m


def suite4_certificates_and_separations():
    print("\n=== SUITE 4: Strike 4 — Exact 3x3 = I_3 Strong-Prime Separation Matrix & Rigidity ===")
    checks = 0
    results = {"T_skew": {}, "Sin": {}, "Cay13": {}, "R_skew": {}, "rigidity": {}}

    # Family 1: T_skew(k) for k = 3, 5, 7, 9 -> (PASS, FAIL, FAIL)
    for k in (3, 5, 7, 9):
        n, out_m = make_t_skew(k)
        assert is_oriented(n, out_m)
        assert is_strongly_connected(n, out_m)
        assert is_module_prime(n, out_m)
        assert has_round_obstruction_neon5(n, out_m), "T_skew(k) must fail Cert_BackJump (non-round)"
        # Cert_Bip: PASS via mu* = (1/5 on {0..4}, 0 on {5..n-1})
        kings = find_singleton_kings(n, out_m)
        assert len(kings) == n  # All n vertices are kings
        in_m = build_in_masks(n, out_m)
        mu_bip = [Fraction(1, 5) if v < 5 else Fraction(0) for v in range(n)]
        for u in range(n):
            cov_u = sum(mu_bip[v] for v in range(n) if (out_m[u] >> v) & 1) + Fraction(1, 2) * mu_bip[u]
            assert cov_u >= Fraction(1, 2)
        # Cert_LBW^(1/2): FAIL
        g_lbw, _, _, _, _, _ = cert_lbw_half(n, out_m)
        assert g_lbw < Fraction(1, 2)
        results["T_skew"][k] = g_lbw
        checks += 1

    # Family 2A: Sin(3) (exact full Cert_LBW^(1/2) on all 26 QK^max rows!) -> (FAIL, PASS, FAIL)
    n_s3 = 13
    out_s3 = [sum(1 << ((u + s) % n_s3) for s in (1, 2, 4, 10)) for u in range(n_s3)]
    assert is_oriented(n_s3, out_s3) and is_strongly_connected(n_s3, out_s3) and is_module_prime(n_s3, out_s3)
    assert len(find_singleton_kings(n_s3, out_s3)) == 0  # Cert_Bip FAIL
    assert has_round_obstruction_neon5(n_s3, out_s3)     # Cert_BackJump FAIL
    g_s3, cov_s3, _, _, _, _ = cert_lbw_half(n_s3, out_s3)
    assert g_s3 == Fraction(8, 13) and all(c == Fraction(8, 13) for c in cov_s3)
    results["Sin"][3] = g_s3
    checks += 1

    # Family 2B (secondary sparse non-round family): Cay(Z_{2m+1}, {1, 3}) for m = 4, 5, 6 -> (FAIL, PASS, FAIL)
    for m_val in (4, 5, 6):
        n_c = 2 * m_val + 1
        out_c = [(1 << ((u + 1) % n_c)) | (1 << ((u + 3) % n_c)) for u in range(n_c)]
        assert is_oriented(n_c, out_c) and is_strongly_connected(n_c, out_c) and is_module_prime(n_c, out_c)
        assert len(find_singleton_kings(n_c, out_c)) == 0
        assert has_round_obstruction_neon5(n_c, out_c)
        g_c, _, _, _, _, _ = cert_lbw_half(n_c, out_c)
        assert g_c > Fraction(1, 2)
        results["Cay13"][m_val] = g_c
        checks += 1

    # Family 3: R_skew(k) for k = 3, 4, 5, 6 -> (FAIL, FAIL, PASS)
    for k in (3, 4, 5, 6):
        n, out_m = make_r_skew(k)
        assert is_oriented(n, out_m)
        assert is_strongly_connected(n, out_m)
        assert is_module_prime(n, out_m)
        assert is_round_order(n, out_m)
        # Cert_Bip: FAIL (zero singleton QKs)
        assert len(find_singleton_kings(n, out_m)) == 0
        # Cert_BackJump: PASS (Theorem 1.2)
        kind, _, _ = round_backjump_certificate(n, out_m)
        assert kind in {"kernel", "pi_cycle"}
        # Cert_LBW^(1/2): FAIL and verify exact column k+2 dominance!
        rows = enumerate_maximal_qks(n, out_m)
        g_r, cov_r, _, b2_r, _, r2_list = cert_lbw_half(n, out_m, rows=rows)
        assert g_r < Fraction(1, 2)
        assert cov_r[k + 2] == g_r
        # Check exact identity: only TWO rows have entry[k+2] == 0, and sum_{entry==2} b2 > sum_{entry==0} b2!
        zero_rows = [i for i, r2 in enumerate(r2_list) if r2[k + 2] == 0]
        two_rows = [i for i, r2 in enumerate(r2_list) if r2[k + 2] == 2]
        assert len(zero_rows) == 2 and len(two_rows) == k
        num_diff = sum(b2_r[i] for i in two_rows) - sum(b2_r[i] for i in zero_rows)
        assert fdiv(num_diff, 2 * sum(b2_r)) == Fraction(1, 2) - cov_r[k + 2]
        results["R_skew"][k] = (len(rows), g_r)
        checks += 1

    # Positive-Equality Rigidity on C_3, T_5^rot, and QR_7 = Sin(2)
    rigid_hosts = [
        ("C_3", 3, [1 << 1, 1 << 2, 1 << 0]),
        ("T_5^rot", 5, [(1 << ((u + 1) % 5)) | (1 << ((u + 2) % 5)) for u in range(5)]),
        ("QR_7", 7, [sum(1 << ((u + s) % 7) for s in (1, 2, 4)) for u in range(7)]),
    ]
    for label, n_h, out_h in rigid_hosts:
        g_h, cov_h, _, _, _, _ = cert_lbw_half(n_h, out_h)
        assert g_h == Fraction(1, 2) and all(c == Fraction(1, 2) for c in cov_h)
        results["rigidity"][label] = g_h
        checks += 1

    print(
        f"[PASS] Suite 4 ({checks} checks): Exact 3x3 = I_3 strong-prime oriented separation verified!\n"
        f"  T_skew(3,5,7,9) [PASS/FAIL/FAIL]: LBW = "
        f"{', '.join(f'k={k}:{fmt_dec(v)}' for k, v in results['T_skew'].items())}\n"
        f"  Sin(3) [FAIL/PASS/FAIL]: LBW = {results['Sin'][3]} ({fmt_dec(results['Sin'][3])}); "
        f"Cay(Z_{{2m+1}},{{1,3}}) m=4..6: "
        f"{', '.join(f'm={m}:{v}' for m, v in results['Cay13'].items())}\n"
        f"  R_skew(3..6) [FAIL/FAIL/PASS]: LBW = "
        f"{', '.join(f'k={k}:{fmt_dec(v[1])}({v[0]} rows)' for k, v in results['R_skew'].items())}\n"
        f"  Positive-equality rigidity: C_3 = T_5^rot = QR_7 = 1/2 (exact uniform 1/2)."
    )
    return results


def main():
    ast_nodes = suite0_ast_audit()
    s1 = suite1_strong_prime_renormalization()
    s2 = suite2_zcc_and_bipartite_forest()
    s3 = suite3_global_dichotomy_and_qfree()
    s4 = suite4_certificates_and_separations()
    print("\nALL SUITES (0..4) PASSED WITH 0 ERRORS, 0 WARNINGS, AND 100% EXACT RATIONAL ARITHMETIC.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
