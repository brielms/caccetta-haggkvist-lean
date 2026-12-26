"""Carbon #8 exact-arithmetic verifier: Gate 2 (MasterDNN) beyond shortcut-free & all-q PSD certificates.

Strict policy:
- Pure Python standard library only (int, fractions.Fraction, math.gcd, math.lcm, ast/pathlib/sys for self-audit).
- ZERO floats, ZERO TrueDivision (/), ZERO numpy/scipy/sympy, ZERO external files or solvers.
- Every PSD/DNN certificate and Gram probe verified by explicit rational rank-1 factors AND/OR exact rational LDL^T.
"""

import ast
from fractions import Fraction as F
from math import gcd, lcm
from pathlib import Path
import sys

assert __debug__, "Assertions must be enabled"


def self_audit():
    src_path = Path(__file__).resolve()
    tree = ast.parse(src_path.read_text(encoding="utf-8"), filename=str(src_path))
    allowed_modules = {"ast", "fractions", "math", "pathlib", "sys"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            raise AssertionError(f"Forbidden float/complex literal at line {node.lineno}")
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            raise AssertionError(f"Forbidden true-division operator '/' at line {node.lineno}")
        if isinstance(node, ast.AugAssign) and isinstance(node.op, ast.Div):
            raise AssertionError(f"Forbidden augmented true-division '/=' at line {node.lineno}")
        if isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] not in allowed_modules:
                    raise AssertionError(f"Forbidden import {alias.name}")
        if isinstance(node, ast.ImportFrom):
            if (node.module or "").split(".")[0] not in allowed_modules:
                raise AssertionError(f"Forbidden import from {node.module}")


STATS = {}


def bump(key, inc=1):
    STATS[key] = STATS.get(key, 0) + inc


def walk_profile(q):
    """Exact walk budget recurrence (DATG #108 eq. (3)) for all q >= 2."""
    s = (q + 1) // 2
    p = [F(0)] * (s + 1)
    for j in range(s, 0, -1):
        tj = 1 + int(2 * j <= q)
        p[j - 1] = F(tj - p[j], q)
    alpha = F(1) - p[0]
    b = F(alpha, q + 1)
    gamma = q * b
    lq = F(1) - b
    assert sum(p[:-1], F(0)) == lq
    assert p[0] + b + gamma == F(1)
    assert min(p) >= F(0)
    if q == 2:
        assert p[0] == F(1) and b == F(0)
    else:
        assert b > F(0) and p[1] >= F(1, q) > b and gamma < F(1)
    return p, alpha, b, gamma, lq


def bilateral_ramp_weights(q):
    """Exact bilateral arithmetic-ramp kernel c_k^(q) (Theorem 2.3) for all q >= 2."""
    s = (q + 1) // 2
    if q == 2:
        return {0: F(1)}
    coeffs = {}
    if q % 2 == 0:
        denom = q * (q - 1)
        for k in range(-(s - 1), s):
            coeffs[k] = F(2 * (s + k), denom)
    else:
        denom = q * (q - 1)
        for k in range(-(s - 1), s - 1):
            coeffs[k] = F(q + 2 * k, denom)
        coeffs[s - 1] = F(1, q)
    assert sum(coeffs.values(), F(0)) == F(1)
    assert all(w > F(0) for w in coeffs.values())
    return coeffs


def gram_from_factors(n, factors):
    """Accumulate K = sum_{wt, col} wt * col * col^T in cleared exact integers, returning Fraction matrix."""
    factors = list(factors)
    if not factors:
        return [[F(0)] * n for _ in range(n)]
    scale = 1
    for wt, col in factors:
        assert wt >= F(0)
        scale = lcm(scale, wt.denominator)
        for val in col.values():
            scale = lcm(scale, F(val).denominator)
    # Use scale_wt for wt and scale_v for vector entries so total denominator is scale_wt * scale_v^2
    scale_wt = 1
    scale_v = 1
    for wt, col in factors:
        scale_wt = lcm(scale_wt, F(wt).denominator)
        for val in col.values():
            scale_v = lcm(scale_v, F(val).denominator)
    tot_denom = scale_wt * scale_v * scale_v
    acc = [[0] * n for _ in range(n)]
    for wt, col in factors:
        wt_f = F(wt)
        w_int = wt_f.numerator * (scale_wt // wt_f.denominator)
        if w_int == 0 or not col:
            continue
        scaled_items = []
        for idx, val in col.items():
            vf = F(val)
            if vf != 0:
                scaled_items.append((idx, vf.numerator * (scale_v // vf.denominator)))
        for i, xi in scaled_items:
            wxi = w_int * xi
            row_i = acc[i]
            for j, xj in scaled_items:
                row_i[j] += wxi * xj
        bump("gram_columns")
    return [[F(x, tot_denom) if x else F(0) for x in row] for row in acc]


def exact_ldl_psd(mat, require_pd=False):
    """Exact rational symmetric LDL^T factorization certifying PSD (or PD) with full reconstruction check.

    Handles rank-deficient PSD matrices cleanly: when D[k] == 0, verifies the entire trailing pivot row/col
    vanishes (necessary and sufficient for PSD). Reconstructs L * diag(D) * L^T == mat exactly.
    """
    n = len(mat)
    for i in range(n):
        assert len(mat[i]) == n
        for j in range(i + 1, n):
            assert mat[i][j] == mat[j][i], f"Non-symmetric entry ({i},{j})"

    # Working copy as Fraction
    a = [[F(mat[i][j]) for j in range(n)] for i in range(n)]
    L = [[F(1 if i == j else 0) for j in range(n)] for i in range(n)]
    D = [F(0)] * n

    for k in range(n):
        piv = a[k][k]
        if require_pd:
            assert piv > F(0), f"Matrix not PD at pivot {k}: {piv}"
        else:
            assert piv >= F(0), f"Negative pivot at {k}: {piv}"
        D[k] = piv
        if piv == F(0):
            for i in range(k + 1, n):
                assert a[i][k] == F(0), f"Nonzero off-diagonal {a[i][k]} under zero pivot {k}"
        else:
            inv_piv = F(piv.denominator, piv.numerator)
            for i in range(k + 1, n):
                lik = a[i][k] * inv_piv
                L[i][k] = lik
                if lik != F(0):
                    for j in range(k + 1, i + 1):
                        a[i][j] -= lik * a[j][k]
                        a[j][i] = a[i][j]

    # Exact reconstruction L * diag(D) * L^T == mat with precomputed LD[j][k] = L[j][k] * D[k]
    LD = [[L[j][k] * D[k] for k in range(j + 1)] for j in range(n)]
    for i in range(n):
        li = L[i]
        for j in range(i + 1):
            ldj = LD[j]
            s = F(0)
            for k in range(j + 1):
                lik = li[k]
                if lik != F(0) and ldj[k] != F(0):
                    s += lik * ldj[k]
            assert s == F(mat[i][j]), f"LDL^T mismatch at ({i},{j}): {s} != {mat[i][j]}"
    bump("ldl_factorizations")
    bump("ldl_entries_reconstructed", n * n)
    return L, D


def solve_spd_via_ldl(L, D, rhs_cols):
    """Given exact L, D with D[k] > 0 from exact_ldl_psd(A, require_pd=True), solve A X = B exactly."""
    n = len(D)
    m = len(rhs_cols[0])
    # Forward substitution L Y = B
    Y = [[F(rhs_cols[i][c]) for c in range(m)] for i in range(n)]
    for i in range(n):
        yi = Y[i]
        for k in range(i):
            lik = L[i][k]
            if lik != F(0):
                yk = Y[k]
                for c in range(m):
                    if yk[c] != F(0):
                        yi[c] -= lik * yk[c]
    # Diagonal scaling Z = D^{-1} Y
    for i in range(n):
        inv_d = F(D[i].denominator, D[i].numerator)
        yi = Y[i]
        for c in range(m):
            if yi[c] != F(0):
                yi[c] *= inv_d
    # Backward substitution L^T X = Z
    X = Y
    for i in range(n - 1, -1, -1):
        xi = X[i]
        for k in range(i + 1, n):
            lki = L[k][i]
            if lki != F(0):
                xk = X[k]
                for c in range(m):
                    if xk[c] != F(0):
                        xi[c] -= lki * xk[c]
    return X


class Digraph:
    def __init__(self, q, out_sets):
        self.q = q
        self.out = [set(s) for s in out_sets]
        self.n = len(self.out)
        self.V = range(self.n)
        self.inc = [set() for _ in self.V]
        for i in self.V:
            assert self.out[i], f"Sink at vertex {i}"
            assert i not in self.out[i], f"Loop at vertex {i}"
            for j in self.out[i]:
                assert 0 <= j < self.n
                self.inc[j].add(i)
        # Positive reachability H_0 .. H_q
        self.H = [[set() for _ in self.V]]
        for step in range(1, q + 1):
            prev = self.H[-1]
            cur = []
            for i in self.V:
                reach = set(self.out[i])
                for j in self.out[i]:
                    reach |= prev[j]
                assert i not in reach, f"Closed walk of length <= {step} at vertex {i} (violates QFree({q}))"
                cur.append(reach)
            self.H.append(cur)
        self.r = q // 2
        self.s = (q + 1) // 2
        self.two_omega = self._build_two_mask(with_twins=False)
        self.two_S = self._build_two_mask(with_twins=True)
        bump("graphs_built")

    def _build_two_mask(self, with_twins):
        hs = self.H[self.s]
        hr = self.H[self.r]
        raw = []
        for i in self.V:
            oi, ii = self.out[i], self.inc[i]
            row = []
            for j in self.V:
                ok = (i == j) or (j in hs[i]) or (i in hr[j])
                if not ok and with_twins:
                    ok = bool((oi & self.out[j]) or (ii & self.inc[j]))
                row.append(1 if ok else 0)
            raw.append(row)
        return [[raw[i][j] + raw[j][i] for j in self.V] for i in self.V]

    def count_transitive_triangles(self):
        cnt = 0
        for i in self.V:
            oi = self.out[i]
            for j in oi:
                cnt += len(oi & self.out[j])
        return cnt

    def horizon_sink_walk(self, root):
        """Select canonical horizon-sinks i_j in H_j(root) for 1 <= j < s (Lemma 2.1)."""
        chosen = [root]
        for j in range(1, self.s):
            hj = self.H[j][root]
            sinks = sorted(v for v in hj if not (self.out[v] & hj))
            assert sinks, f"No horizon-sink in H_{j}({root})"
            sj = sinks[0]
            # Verify exact depth j
            assert sj not in self.H[j - 1][root]
            chosen.append(sj)
        return chosen

    def verify_primal_gate2(self, rows, K_mat, level=F(1), forward=False, check_ldl=False):
        """Verify Q >= 0, Q 1 = level 1, Sym(Q M) + K <= S entrywise in cleared exact integers."""
        assert len(rows) == self.n and len(K_mat) == self.n
        if check_ldl:
            exact_ldl_psd(K_mat, require_pd=False)
        d = F(level).denominator
        for i, row in enumerate(rows):
            s_row = F(0)
            for u, val in row.items():
                vf = F(val)
                assert vf >= F(0), f"Negative Q[{i},{u}] = {vf}"
                s_row += vf
                d = lcm(d, vf.denominator)
                if forward and vf > F(0):
                    assert u == i or u in self.H[self.s - 1][i], f"Non-forward entry ({i},{u})"
            assert s_row == F(level), f"Row {i} sum {s_row} != {level}"
            for j in self.V:
                kf = F(K_mat[i][j])
                assert kf == F(K_mat[j][i])
                d = lcm(d, kf.denominator)

        # W = d * Q * M in exact integers
        W = [[0] * self.n for _ in self.V]
        for i, row in enumerate(rows):
            wi = W[i]
            for u, val in row.items():
                vf = F(val)
                if vf == F(0):
                    continue
                t = vf.numerator * (d // vf.denominator)
                wi[u] += t
                qt = self.q * t
                for v in self.out[u]:
                    wi[v] += qt

        for i in self.V:
            wi = W[i]
            ki = K_mat[i]
            si = self.two_S[i]
            for j in self.V:
                kf = F(ki[j])
                k_int = kf.numerator * (d // kf.denominator)
                lhs = wi[j] + W[j][i] + 2 * k_int
                rhs = d * si[j]
                assert lhs <= rhs, f"Gate 2 violation at ({i},{j}): {lhs} > {rhs} (scale {d})"
        bump("gate2_certificates_verified")
        bump("gate2_ordered_entries_checked", self.n * self.n)

    def verify_dual_ratio(self, Y_mat, forward=False):
        """Given symmetric Y >= 0, compute (<S, Y>, D_E(Y)) in exact Fractions."""
        n = self.n
        cost_twice = F(0)
        for i in self.V:
            for j in self.V:
                yij = F(Y_mat[i][j])
                assert yij >= F(0) and yij == F(Y_mat[j][i])
                if yij != F(0) and self.two_S[i][j]:
                    cost_twice += yij * self.two_S[i][j]
        cost = cost_twice * F(1, 2)
        denom = F(0)
        for i in self.V:
            allowed = ({i} | self.H[self.s - 1][i]) if forward else set(self.V)
            best = None
            yi = Y_mat[i]
            for j in allowed:
                score = F(yi[j])
                for w in self.out[j]:
                    score += self.q * F(yi[w])
                if best is None or score < best:
                    best = score
            denom += best
        bump("dual_probes_evaluated")
        return cost, denom

    def verify_strong_prime_irregular_nonnormal(self):
        """Exact verification of strong connectivity, period 1, 2-sided irregularity, nonnormality, and primality."""
        for rel in (self.out, self.inc):
            vis = {0: 0}
            queue = [0]
            for u in queue:
                for v in rel[u]:
                    if v not in vis:
                        vis[v] = vis[u] + 1
                        queue.append(v)
            assert len(vis) == self.n, "Digraph not strongly connected"
            assert len({len(s) for s in rel}) > 1, "Degrees not irregular"
        # Period 1 via BFS tree cycle differences
        dist = {0: 0}
        queue = [0]
        for u in queue:
            for v in self.out[u]:
                if v not in dist:
                    dist[v] = dist[u] + 1
                    queue.append(v)
        per = 0
        for u in self.V:
            for v in self.out[u]:
                per = gcd(per, abs(dist[u] + 1 - dist[v]))
        assert per == 1, f"Period {per} != 1"
        # Nonnormality: AA^T != A^T A
        nonnorm = any(
            len(self.out[i] & self.out[j]) != len(self.inc[i] & self.inc[j])
            for i in self.V
            for j in range(i + 1)
        )
        assert nonnorm, "Adjacency matrix is normal"
        # Exact pairwise bitmask module closure for primality
        o_bits = [sum(1 << k for k in self.out[i]) for i in self.V]
        i_bits = [sum(1 << k for k in self.inc[i]) for i in self.V]
        full = (1 << self.n) - 1
        for i in self.V:
            split = [(o_bits[i] ^ o_bits[j]) | (i_bits[i] ^ i_bits[j]) for j in self.V]
            below = (1 << i) - 1
            for j in range(i):
                mod = (1 << i) | (1 << j)
                todo = 1 << j
                while todo:
                    lsb = todo & -todo
                    v = lsb.bit_length() - 1
                    todo ^= lsb
                    add = split[v] & ~mod
                    mod |= add
                    if mod & below < (1 << j):
                        # Reaches an anchor pair (< i) already certified to close to V
                        mod = full
                        break
                    todo |= add
                assert mod == full, f"Proper nonsingleton module found starting from ({j},{i})"
        bump("prime_digraphs_certified")


# ==============================================================================
# SUITE 1: Horizon-Sink Lemma 2.1 & Unified Clean-Saddle Rerouted Theorem 2.2
# ==============================================================================

def build_two_rail_dense_tt_inserted_prime(q):
    """Strong, prime, period-1, irregular, nonnormal QFree(q) digraph with dense transitive triangles
    AND c_P = L_q < 1, failing #108 A, #108 B, #104 II.2, #105 (1.11), and uniform dual,
    yet passing Theorem 2.2 at exact c_D = 1!
    """
    s = (q + 1) // 2
    t = q + 2
    ell = 3 * q + s + 6
    h = 2 * ell
    # Vertices:
    # - 1-wide prefix v_0, v_1, ..., v_s (s + 1 vertices)
    # - 2-wide rails v_{i,0}, v_{i,1} for s + 1 <= i <= ell - 2 (2 * (ell - s - 2) vertices)
    # - h parallel closing arcs U_0..U_{h-1} at layer ell - 1
    # - h shortcut arcs V_0..V_{h-1} from junction 0 to junction t (entering layer t)
    # - s shortcut arcs S_1..S_s from junctions ell - j to junction t (1 <= j <= s)
    # - inserted point o with v_0 -> o -> v_1 (retaining v_0 -> v_1)
    names = []
    layer_out = {}  # junction -> list of vertex names starting at junction
    layer_in = {}   # junction -> list of vertex names ending at junction

    def reg_arc(name, tail_j, head_j):
        names.append(name)
        layer_out.setdefault(tail_j, []).append(name)
        layer_in.setdefault(head_j, []).append(name)

    for i in range(s + 1):
        reg_arc(f"v_{i}", i, i + 1)
    for i in range(s + 1, ell - 1):
        reg_arc(f"v_{i}_0", i, i + 1)
        reg_arc(f"v_{i}_1", i, i + 1)
    for k in range(h):
        reg_arc(f"U_{k}", ell - 1, 0)
    for k in range(h):
        reg_arc(f"V_{k}", 0, t)
    for j in range(1, s + 1):
        reg_arc(f"S_{j}", ell - j, t)

    names.append("o")
    idx = {nm: k for k, nm in enumerate(names)}
    n = len(names)
    out = [set() for _ in range(n)]

    # Base junction transitions (except U_k -/-> V_k for 1 <= k < h, and rail-1 symmetry breaker at ell-2 -> U_1)
    for junc in range(ell):
        ins = layer_in.get(junc, [])
        outs = layer_out.get(junc, [])
        for a in ins:
            for b in outs:
                if a.startswith("U_") and b.startswith("V_"):
                    ka = int(a.split("_")[1])
                    kb = int(b.split("_")[1])
                    if ka == kb and ka >= 1:
                        continue
                out[idx[a]].add(idx[b])

    # Inserted non-junction triangle v_0 -> o -> v_1
    y_id = idx["v_0"]
    o_id = idx["o"]
    v1_id = idx["v_1"]
    out[y_id].add(o_id)
    out[o_id].add(v1_id)

    # Dense transitive triangles along Rail 1: v_{i,1} -> v_{i+2,1} for s+1 <= i <= ell-4,
    # v_{ell-3, 1} -> U_1, and break {v_{ell-2, 0}, v_{ell-2, 1}} symmetry by omitting v_{ell-2, 1} -> U_2!
    for i in range(s + 1, ell - 2):
        u_id = idx[f"v_{i}_1"]
        if i + 2 <= ell - 2:
            w_id = idx[f"v_{i + 2}_1"]
        else:
            w_id = idx["U_1"]
        out[u_id].add(w_id)
    out[idx[f"v_{ell - 2}_1"]].discard(idx["U_2"])

    G = Digraph(q, out)
    return G, idx, ell, t, h, layer_in


def run_suite1_unified_clean_saddle():
    for q in range(3, 7):
        G, idx, ell, t, h, layer_in = build_two_rail_dense_tt_inserted_prime(q)
        s = G.s
        tt = G.count_transitive_triangles()
        assert tt >= 2 * q + 4
        G.verify_strong_prime_irregular_nonnormal()

        # Verify uniform dual fails: 1 + q * Delta^- > n
        max_indeg = max(len(inc_s) for inc_s in G.inc)
        assert 1 + q * max_indeg > G.n

        # Verify exact pure linear optimum c_P = L_q < 1 via closed-form indefinite pure witness Y_pure
        p_prof, alpha, b, gamma, lq = walk_profile(q)
        # u_j = (1 - (-1/q)^j) / (q + 1)
        u_vals = [F(0)]
        for j in range(1, s + 1):
            u_vals.append(F(1) - F((-1) ** j, q ** j))
            u_vals[-1] *= F(1, q + 1)
        o_id = idx["o"]
        zero_set = {o_id}
        for step in range(1, s + 1):
            # predecessors of o through distance s
            for v in G.V:
                if o_id in G.H[step][v]:
                    zero_set.add(v)
        x_vec = [F(1)] * G.n
        for v in zero_set:
            x_vec[v] = F(0)
        for j in range(1, s + 1):
            x_vec[idx[f"v_{j}"]] = u_vals[j]
        # Check M x >= 1 everywhere
        for i in G.V:
            score = x_vec[i] + sum(q * x_vec[w] for w in G.out[i])
            assert score >= F(1), f"Pure witness score < 1 at {i}: {score}"
        # Evaluate Y_pure = e_o x^T + x e_o^T (nonnegative symmetric, proving c_P <= L_q)
        Y_pure = [[F(0)] * G.n for _ in G.V]
        for j in G.V:
            Y_pure[o_id][j] += x_vec[j]
            Y_pure[j][o_id] += x_vec[j]
        cost_p, denom_p = G.verify_dual_ratio(Y_pure, forward=False)
        assert denom_p == F(1) and cost_p == lq and lq < F(1)

        # Now build Theorem 2.2 Unified Rerouted + Horizon-Sink + Clean-Saddle Certificate (Q, K) at level 1!
        # Build induced core digraph C = V \ {o} (indices 0 .. G.n - 2, since o is the last vertex!)
        assert o_id == G.n - 1
        y_id = idx["v_0"]
        C_graph = Digraph(q, [G.out[u] - {o_id} for u in range(o_id)])

        # Rerouted core horizon-sink walk rows R'_i (Theorem 2.2)
        R_rows = []
        for i in G.V:
            base = y_id if i == o_id else i
            hw = C_graph.horizon_sink_walk(base)
            row = {}
            init_atom = o_id if base == y_id else base
            row[init_atom] = row.get(init_atom, F(0)) + p_prof[0]
            for j in range(1, s):
                row[hw[j]] = row.get(hw[j], F(0)) + p_prof[j]
            R_rows.append(row)

        # Clean-Saddle Packing & Covering of equal total tau = ell!
        # For each junction junc in 0..ell-1:
        # - Clean cover set C_junc: all core arcs ending at junc (and include o in C_0 alongside y=v_0?
        #   Wait: y=v_0 starts at junction 0 and ends at junction 1, so y is in C_1, hence duplicate o in C_1!).
        #   Wait: with Rail-1 skips, every arc in C_junc ends at junc in the base multigraph, so they all share
        #   successor v_{junc, 0} (or v_{junc}, or U_0 at ell-1)! AND are members of C_junc pairwise
        #   short-incomparable in G?!
        #   Check C_junc: members of C_junc all sit in the SAME base layer (junc - 1), EXCEPT at junc = t where
        #   V_k (layer 0) and S_1..S_s (layers ell-s..ell-1) also end at t! Wait: V_k and S_j and v_{t-1,a}
        #   span distance t + s < ell - q? NO: S_s starts at ell - s, and ell - s -> ... -> 0 -> V_0 takes s + 1 > s steps!
        #   From layer 0 (V_k) to v_{t-1, a} takes t - 1 = q + 1 > s steps!
        #   So even at junc = t, EVERY pair in C_t has directed distance >= min(s + 1, q + 1) > s in G!!
        # - Clean packed vertices lambda (1 per junction, total tau = ell, all exit-clean in G!):
        #   At junc = 1 (arc v_0, marked!): reroute packed weight from y = v_0 to o_y = o (O_G(o) = {v_1}, singleton => exit-clean!).
        #   At junc = 2..s+1: v_1 .. v_s (each has O_G(v_i) in single layer i+1 => exit-clean!).
        #   At junc = s+2..ell-1: v_{s+1, 0} .. v_{ell-2, 0} (Rail 0 has NO skips, O_G in single layer => exit-clean!).
        #   At junc = 0: U_0 (O_G(U_0) = {v_0, V_0..V_{h-1}}, all starting at junction 0 => pairwise distance > s => exit-clean!).
        cover_sets = []
        for junc in range(ell):
            cset = [idx[nm] for nm in layer_in[junc]]
            if y_id in cset:
                cset.append(o_id)
            # Assert short-incomparability and shared successor in G!
            for a_u in cset:
                for b_u in cset:
                    if a_u != b_u:
                        assert bool(G.out[a_u] & G.out[b_u]), f"Cover pair ({a_u},{b_u}) missing common successor"
                        if not ({a_u, b_u} <= {y_id, o_id}):
                            assert b_u not in G.H[s][a_u], f"Cover pair ({a_u},{b_u}) short-comparable!"
            cover_sets.append(cset)

        # Verify cover_sets partitions V!
        assert sum(len(cs) for cs in cover_sets) == G.n

        packed_clean = [o_id] + [idx[f"v_{i}"] for i in range(1, s + 1)] + [
            idx[f"v_{i}_0"] for i in range(s + 1, ell - 1)
        ] + [idx["U_0"]]
        assert len(packed_clean) == ell
        # Verify packing <= 1 at every column and exit-cleanliness in G
        hit_cols = set()
        for k_u in packed_clean:
            ok_set = G.out[k_u]
            assert not (hit_cols & ok_set), "Packing exit sets overlap"
            hit_cols |= ok_set
            for a_u in ok_set:
                for b_u in ok_set:
                    if a_u != b_u:
                        assert b_u not in G.H[s][a_u], f"Packed vertex {k_u} not exit-clean"

        tau = F(ell)
        # Q = R' + b T, K = K_b from eq. (7)
        Q_rows = []
        t_weight = F(b, ell)
        for i in G.V:
            row = dict(R_rows[i])
            for k_u in packed_clean:
                row[k_u] = row.get(k_u, F(0)) + t_weight
            Q_rows.append(row)

        wt_pair = F(b, 2 * ell)
        factors = []
        for cset in cover_sets:
            for k_u in packed_clean:
                col0 = {u: F(1) for u in cset}
                col0[k_u] = col0.get(k_u, F(0)) - F(1)
                factors.append((wt_pair, col0))
                col1 = {u: F(1) for u in cset}
                for w_u in G.out[k_u]:
                    col1[w_u] = col1.get(w_u, F(0)) - F(1)
                factors.append((q * wt_pair, col1))

        K_mat = gram_from_factors(G.n, factors)
        # Verify entrywise Gate 2 AND exact rational LDL^T!
        G.verify_primal_gate2(Q_rows, K_mat, level=F(1), forward=False, check_ldl=(q == 3))


def run_suite1b_skip_source_clean_saddle():
    for q in (5, 6):
        m_arm = q + 3
        base_out = {0: [1, m_arm]}
        for i in range(1, m_arm - 1):
            base_out[i] = [i + 1]
        base_out[m_arm - 1] = [0]
        for i in range(m_arm, 2 * m_arm - 1):
            base_out[i] = [i + 1]
        base_out[2 * m_arm - 1] = [0]
        nb = 2 * m_arm
        n_core = 7 * nb
        dup_id = n_core       # skip-bearing vertex alongside clean (1, 0), distinguished by extra incoming from (0, 1)!
        src_id = n_core + 1   # source vertex starting transitive triangles!
        n_tot = n_core + 2
        out = [set() for _ in range(n_tot)]
        for bu, bvs in base_out.items():
            for lbl in range(7):
                u = 7 * bu + lbl
                for bv in bvs:
                    for shift in (0, 1, 3):
                        out[u].add(7 * bv + ((lbl + shift) % 7))
        # dup_id sits in Layer(1): receives from (0, 0), (0, 1) and src_id; sends to Layer(2) {0,1,3} PLUS transitive skip to Layer(3) {0, 1}!
        for pre_lbl in (0, 1):
            out[7 * 0 + pre_lbl].add(dup_id)
        for sh in (0, 1, 3):
            out[dup_id].add(7 * 2 + sh)
        out[dup_id].add(7 * 3 + 0)
        out[dup_id].add(7 * 3 + 1)
        # src_id points to Layer(1) {0,1,2}, dup_id, AND Layer(2) {0} -> dense transitive triangles out of both dup_id and src_id!
        for lbl in (0, 1, 2):
            out[src_id].add(7 * 1 + lbl)
        out[src_id].add(dup_id)
        out[src_id].add(7 * 2 + 0)

        G_skip = Digraph(q, out)
        assert G_skip.count_transitive_triangles() == 5
        p_prof, _, b, _, _ = walk_profile(q)
        R_rows = []
        for i in G_skip.V:
            hw = G_skip.horizon_sink_walk(i)
            row = {}
            for j, u in enumerate(hw):
                row[u] = row.get(u, F(0)) + p_prof[j]
            R_rows.append(row)

        cover_cols = []
        for bu in range(nb - 1):
            bv = base_out[bu][0]
            for l_head in range(7):
                members = [7 * bu + ((l_head - sh) % 7) for sh in (0, 1, 3)]
                if bu == m_arm - 1:
                    # Merge final layer 2*m_arm - 1 of arm 2 into I(0, l_head) as well!
                    members.extend(7 * (2 * m_arm - 1) + ((l_head - sh) % 7) for sh in (0, 1, 3))
                if bu == 1 and l_head in (0, 1, 3):
                    members.append(dup_id)
                if bu == 0 and bv == 1 and l_head in (0, 1, 2):
                    members.append(src_id)
                for a_u in members:
                    for b_u in members:
                        if a_u != b_u:
                            assert (7 * bv + l_head) in (G_skip.out[a_u] & G_skip.out[b_u])
                            assert b_u not in G_skip.H[G_skip.s][a_u]
                cover_cols.append((F(1, 3), members))

        a_cov = [F(0)] * n_tot
        for mu_w, mem in cover_cols:
            for u in mem:
                a_cov[u] += mu_w
        assert all(x == F(1) for x in a_cov)
        tau = sum((mu_w for mu_w, _ in cover_cols), F(0))
        assert tau == F(7 * (nb - 1), 3)

        # Clean packing: 1/6 on both final arm layers (m_arm - 1 and 2*m_arm - 1), 1/3 on all other clean base layers!
        lam = {}
        for bu in range(nb):
            wt_l = F(1, 6) if bu in (m_arm - 1, 2 * m_arm - 1) else F(1, 3)
            for lbl in range(7):
                lam[7 * bu + lbl] = wt_l
        assert sum(lam.values(), F(0)) == tau
        for v in G_skip.V:
            col_load = sum((lam.get(k_u, F(0)) for k_u in G_skip.inc[v]), F(0))
            assert col_load <= F(1)
        for k_u in lam:
            ok_set = G_skip.out[k_u]
            for a_u in ok_set:
                for b_u in ok_set:
                    if a_u != b_u:
                        assert b_u not in G_skip.H[G_skip.s][a_u]

        Q_rows = []
        inv_tau = F(tau.denominator, tau.numerator)
        for i in G_skip.V:
            row = dict(R_rows[i])
            for k_u, lk in lam.items():
                row[k_u] = row.get(k_u, F(0)) + b * lk * inv_tau
            Q_rows.append(row)
        factors = []
        for mu_w, mem in cover_cols:
            for k_u, lk in lam.items():
                wt = F(1, 2) * b * inv_tau * mu_w * lk
                col0 = {u: F(1) for u in mem}
                col0[k_u] = col0.get(k_u, F(0)) - F(1)
                factors.append((wt, col0))
                col1 = {u: F(1) for u in mem}
                for w_u in G_skip.out[k_u]:
                    col1[w_u] = col1.get(w_u, F(0)) - F(1)
                factors.append((q * wt, col1))

        K_mat = gram_from_factors(n_tot, factors)
        G_skip.verify_primal_gate2(Q_rows, K_mat, level=F(1), forward=False, check_ldl=False)


# ==============================================================================
# SUITE 2: Bilateral Arithmetic-Ramp (Thm 2.3) & Multi-Skip Quotient PSD (Thm 2.5)
# ==============================================================================

def run_suite2_bilateral_and_multiskip_quotient():
    # 2A. Bilateral Arithmetic-Ramp Theorem 2.3 across q = 2..10, d = 2, 3, 4
    ZeroCache = {}
    for q in range(2, 11):
        coeffs = bilateral_ramp_weights(q)
        for d in (2, 3, 4):
            # Irregular nonnormal multi-skip layered graph with L = q*d + 2 layers of size m = 3
            L = q * d + 2
            m = 3
            n = L * m
            out = [set() for _ in range(n)]
            sigma = {}
            inv_sigma = {}
            for lay in range(L):
                for u in range(m):
                    cur = lay * m + u
                    v_u = (u + (1 if lay == 0 else 0)) % m
                    nxt = ((lay + d) % L) * m + v_u
                    sigma[cur] = nxt
                    inv_sigma[nxt] = cur
                    out[cur].add(nxt)
                    for step in range(1, d):
                        nlay = (lay + step) % L
                        for w in range(m):
                            # Omit one non-spine arc at lay=0, u=0 to enforce irregularity & nonnormality
                            if lay == 0 and u == 0 and step == 1 and w == m - 1:
                                continue
                            out[cur].add(nlay * m + w)
            G = Digraph(q, out)
            assert G.count_transitive_triangles() >= L * m
            Q_rows = []
            for i in G.V:
                row = {}
                for k, wt in coeffs.items():
                    cur = i
                    if k >= 0:
                        for _ in range(k):
                            cur = sigma[cur]
                    else:
                        for _ in range(-k):
                            cur = inv_sigma[cur]
                    row[cur] = row.get(cur, F(0)) + wt
                Q_rows.append(row)
            if n not in ZeroCache:
                ZeroCache[n] = [[F(0)] * n for _ in range(n)]
            G.verify_primal_gate2(Q_rows, ZeroCache[n], level=F(1), forward=False, check_ldl=False)

    # 2B. Forward Multi-Skip Quotient Laplacian PSD Theorem 2.5 on Imbalanced All-Skip + Sources (V_clean = empty!)
    for q in range(2, 9):
        for d in (2, 3):
            L = q * d + 2
            # Layer 0 has size 5, layers 1..L-1 have size 2, plus source cell of size 2 -> no cycle cover, V_clean = empty!
            sizes = [5] + [2] * (L - 1) + [2]  # last cell index L is V_src
            offsets = [0]
            for sz in sizes:
                offsets.append(offsets[-1] + sz)
            n = offsets[-1]
            out = [set() for _ in range(n)]
            for cell in range(L + 1):
                base_lay = 0 if cell == L else cell
                for u in range(offsets[cell], offsets[cell + 1]):
                    for step in range(1, d + 1):
                        nlay = (base_lay + step) % L
                        for v in range(offsets[nlay], offsets[nlay + 1]):
                            out[u].add(v)
            G = Digraph(q, out)
            # Confirm V_clean == empty (EVERY vertex has short-comparable out-neighbors!)
            for u in G.V:
                ou = G.out[u]
                has_comp = any(b_u in G.H[G.s][a_u] for a_u in ou for b_u in ou if a_u != b_u)
                assert has_comp, f"Vertex {u} unexpectedly exit-clean"

            # Downstairs quotient H on L + 1 cells (0..L-1 core, L source)
            m_cells = L + 1
            Td_next = [((0 if c == L else c) + d) % L for c in range(m_cells)]
            QH = [[F(0)] * m_cells for _ in range(m_cells)]
            for c in range(m_cells):
                cur = c
                for k in range(G.s):
                    tk = 1 + int(2 * (k + 1) <= q)
                    QH[c][cur] += F(tk, q)
                    cur = Td_next[cur]
            # Explicit rank-1 difference-square decomposition of K_H = 1/2 (diag(1 + z) - Q_H - Q_H^T):
            # Note: sum_{x,y} QH[x][y] * 1/2 [e_x - e_y] = 1/2 (diag(row_sums + col_sums) - Q_H - Q_H^T) = K_H since row_sums == 1!
            cell_of = [0] * n
            for c in range(m_cells):
                for u in range(offsets[c], offsets[c + 1]):
                    cell_of[u] = c

            factors = []
            for cx in range(m_cells):
                for cy in range(m_cells):
                    if cx != cy and QH[cx][cy] > F(0):
                        wt = F(1, 2) * QH[cx][cy]
                        col = {}
                        for u in range(offsets[cx], offsets[cx + 1]):
                            col[u] = F(1)
                        for v in range(offsets[cy], offsets[cy + 1]):
                            col[v] = F(-1)
                        factors.append((wt, col))
            K_mat = gram_from_factors(n, factors)
            Q_rows = []
            for u in G.V:
                cu = cell_of[u]
                row = {}
                for cy in range(m_cells):
                    q_val = QH[cu][cy]
                    if q_val > F(0):
                        inv_sz = F(1, sizes[cy])
                        for v in range(offsets[cy], offsets[cy + 1]):
                            row[v] = q_val * inv_sz
                Q_rows.append(row)
            G.verify_primal_gate2(Q_rows, K_mat, level=F(1), forward=False, check_ldl=(q <= 4 and d == 2))


# ==============================================================================
# SUITE 3: Master Relay Difference-Square Identity & All-q Horizon-Sink l-Coloring
# ==============================================================================

def run_suite3_relay_identity_and_coloring():
    # 3A. Verify Master Relay Difference-Square Identity (Theorem 3.1) entry-by-entry + LDL^T!
    for q in (2, 3, 4, 5):
        # Irregular 2-skip graph on L = 2*q + 3 layers
        L = 2 * q + 3
        out = [{(i + 1) % L, (i + 2) % L} for i in range(L)]
        out[0].add(3 % L)  # extra skip making degrees irregular & nonnormal
        G = Digraph(q, out)
        # Canonical harmonic forward transition F_star with theta_{0,v} = 1, theta_{1,v} = max_{j in O(v)} d^-(j)
        theta0 = [F(1)] * L
        theta1 = [F(max(len(G.inc[j]) for j in G.out[v])) for v in G.V]
        kappa = [theta0[v] + q * theta1[v] for v in G.V]
        F_mat = [[F(0)] * L for _ in G.V]
        for i in G.V:
            denom_inv = sum((F(kappa[v].denominator, kappa[v].numerator) for v in G.out[i]), F(0))
            scale = F(denom_inv.denominator, denom_inv.numerator)
            for v in G.out[i]:
                F_mat[i][v] = F(kappa[v].denominator, kappa[v].numerator) * scale
            assert sum(F_mat[i], F(0)) == F(1)

        u_val = F(1, q + 1)
        factors = []
        for v in G.V:
            inv_t0 = F(theta0[v].denominator, theta0[v].numerator)
            inv_t1 = F(theta1[v].denominator, theta1[v].numerator)
            col0 = {i: F_mat[i][v] for i in G.V if F_mat[i][v] != F(0)}
            col0[v] = col0.get(v, F(0)) - inv_t0
            factors.append((F(1, 2) * u_val * theta0[v], col0))

            col1 = {i: F_mat[i][v] for i in G.V if F_mat[i][v] != F(0)}
            for w in G.out[v]:
                col1[w] = col1.get(w, F(0)) - inv_t1
            factors.append((F(1, 2) * u_val * q * theta1[v], col1))

        K_relay = gram_from_factors(L, factors)
        exact_ldl_psd(K_relay, require_pd=False)

        # Verify Sym(u F M) + K_relay == E(F; theta0, theta1) IDENTICALLY on every entry!
        for i in G.V:
            for j in G.V:
                ufm_ij = u_val * (F_mat[i][j] + q * sum((F_mat[i][v] for v in G.inc[j]), F(0)))
                ufm_ji = u_val * (F_mat[j][i] + q * sum((F_mat[j][v] for v in G.inc[i]), F(0)))
                lhs = F(1, 2) * (ufm_ij + ufm_ji) + K_relay[i][j]
                rhs = F(0)
                for v in G.V:
                    inv_t0 = F(theta0[v].denominator, theta0[v].numerator)
                    inv_t1 = F(theta1[v].denominator, theta1[v].numerator)
                    rhs += kappa[v] * F_mat[i][v] * F_mat[j][v]
                    if i == v and j == v:
                        rhs += inv_t0
                    if i in G.out[v] and j in G.out[v]:
                        rhs += q * inv_t1
                rhs *= F(1, 2) * u_val
                assert lhs == rhs, f"Master Relay Identity mismatch at ({i},{j}): {lhs} != {rhs}"
        bump("relay_identities_verified")

    # 3B. Verify All-q Horizon-Sink l-Colored Bound c_D >= 1 - (1 - 1/l)*b (Theorem 3.2) for q = 2..8, l = 2, 3!
    for q in range(2, 9):
        p_prof, _, b, _, lq = walk_profile(q)
        for l_col in (2, 3):
            target_level = F(1) - (F(1) - F(1, l_col)) * b
            L = l_col * q + 2
            # Circulant C(L; {1..l_col}) where every star is partitioned into l_col singleton (hence incomparable!) colors!
            out = [{(i + step) % L for step in range(1, l_col + 1)} for i in range(L)]
            G = Digraph(q, out)
            u_res = F(b, l_col)
            assert lq + u_res == target_level
            # Optimal fractional packing & covering on C(L; {1..l_col}): lambda_k = 1/l_col, mu_j = 1/l_col, tau = L / l_col
            Q_rows = []
            for i in G.V:
                hw = G.horizon_sink_walk(i)
                row = {}
                for idx_h, u in enumerate(hw):
                    row[u] = row.get(u, F(0)) + p_prof[idx_h]
                for k_u in G.V:
                    row[k_u] = row.get(k_u, F(0)) + F(u_res, L)
                Q_rows.append(row)

            # l-colored difference squares: split h_j (predecessors of j, size l_col) into l_col singletons scaled by l_col,
            # and w_k (successors of k, size l_col) into l_col singletons scaled by l_col!
            factors = []
            if u_res > F(0):
                # mu_j * lambda_k / tau = (1/l_col)*(1/l_col) / (L/l_col) = 1 / (L * l_col)
                # Averaging uniformly over c1 in 0..l_col-1 and c2 in 0..l_col-1 adds factor 1 / l_col^2
                wt_base = F(1, 2) * u_res * F(1, L * (l_col ** 3))
                for j in G.V:
                    preds_j = sorted(G.inc[j])
                    for k_u in G.V:
                        succs_k = sorted(G.out[k_u])
                        for c1 in range(l_col):
                            hj_piece = preds_j[c1]
                            col0 = {hj_piece: F(l_col)}
                            col0[k_u] = col0.get(k_u, F(0)) - F(1)
                            factors.append((wt_base * F(l_col), col0))
                            for c2 in range(l_col):
                                wk_piece = succs_k[c2]
                                col1 = {hj_piece: F(l_col)}
                                col1[wk_piece] = col1.get(wk_piece, F(0)) - F(l_col)
                                factors.append((q * wt_base, col1))
            K_col = gram_from_factors(L, factors)
            G.verify_primal_gate2(Q_rows, K_col, level=target_level, forward=False, check_ldl=(q <= 4))


# ==============================================================================
# SUITE 4: Universal n <= q + 2 Closure, Rank-2 CP Factorization & Dual Controls
# ==============================================================================

def prove_and_verify_order_q_plus_2(q, out):
    """Constructive Theorem 4.1 Gate 2 certificate for EVERY sinkless QFree(q) digraph of order n = q + 2."""
    G = Digraph(q, out)
    n = G.n
    assert n == q + 2
    zero_K = [[F(0)] * n for _ in range(n)]
    if q == 2:
        G.verify_primal_gate2([{i: F(1)} for i in G.V], zero_K, level=F(1), forward=True)
        return

    # Check if C_{q+2} (all outdegrees == 1 and indegrees == 1, single cycle of length q+2)
    if all(len(G.out[i]) == 1 and len(G.inc[i]) == 1 for i in G.V):
        p_prof, _, b, _, _ = walk_profile(q)
        a = F(q * b, q - 1)
        rows = []
        for i in G.V:
            hw = G.horizon_sink_walk(i)
            row = {}
            for idx_h, u in enumerate(hw):
                row[u] = row.get(u, F(0)) + p_prof[idx_h]
            row[i] -= F(a, q)
            pred = next(iter(G.inc[i]))
            row[pred] = row.get(pred, F(0)) + a
            rows.append(row)
        G.verify_primal_gate2(rows, zero_K, level=F(1), forward=False)
        return

    # Otherwise G = C_{q+1} on 0..q plus external vertex w = q + 1
    w = q + 1
    # Check if S == J (two_S[i][j] == 2 for all i, j)
    full_mask = all(G.two_S[i][j] == 2 for i in G.V for j in G.V)
    if not G.inc[w]:
        # Subcase B1: w is a source
        if full_mask:
            u_c = {j: F(1, q + 1) for j in range(q + 1)}
            G.verify_primal_gate2([dict(u_c) for _ in G.V], zero_K, level=F(1), forward=False)
            return
        # Otherwise g_max >= s: find j1 in O(w) preceded by >= s non-neighbors on C_{q+1}
        chosen_j1 = None
        for j1 in sorted(G.out[w]):
            if all(((j1 - step) % (q + 1)) not in G.out[w] for step in range(1, G.s + 1)):
                chosen_j1 = j1
                break
        assert chosen_j1 is not None
        p_prof, _, b, _, _ = walk_profile(q)
        R_rows = []
        for i in G.V:
            hw = G.horizon_sink_walk(i)
            row = {}
            for idx_h, u in enumerate(hw):
                row[u] = row.get(u, F(0)) + p_prof[idx_h]
            R_rows.append(row)
        cover_sets = []
        for j in range(q + 1):
            pred = (j - 1) % (q + 1)
            if j == chosen_j1:
                assert pred not in G.H[G.s][w]
                cover_sets.append([pred, w])
            else:
                cover_sets.append([pred])
        packed = list(range(q + 1))
        Q_rows = []
        for i in G.V:
            row = dict(R_rows[i])
            for k_u in packed:
                row[k_u] = row.get(k_u, F(0)) + F(b, q + 1)
            Q_rows.append(row)
        wt = F(b, 2 * (q + 1))
        factors = []
        for cset in cover_sets:
            for k_u in packed:
                c0 = {u: F(1) for u in cset}
                c0[k_u] = c0.get(k_u, F(0)) - F(1)
                factors.append((wt, c0))
                c1 = {u: F(1) for u in cset}
                for wu in G.out[k_u]:
                    c1[wu] = c1.get(wu, F(0)) - F(1)
                factors.append((q * wt, c1))
        K_mat = gram_from_factors(n, factors)
        G.verify_primal_gate2(Q_rows, K_mat, level=F(1), forward=False, check_ldl=True)
        return

    # Subcase B2: I(w) != empty
    if len(G.inc[w]) == 1 and len(G.out[w]) == 1:
        a_pre = next(iter(G.inc[w]))
        b_suc = next(iter(G.out[w]))
        if b_suc == (a_pre + 1) % (q + 1):
            # Inserted triangle a_pre -> w -> b_suc: Construction B forward certificate (eq. (11))!
            p_prof, _, b, gamma, _ = walk_profile(q)
            F_sel = [0] * n
            for i in range(q + 1):
                F_sel[i] = (i + 1) % (q + 1)
            F_sel[w] = b_suc
            Q_rows = []
            for i in G.V:
                base = a_pre if i == w else i
                init_u = w if base == a_pre else base
                row = {init_u: p_prof[0] + b}
                cur = base
                for j in range(1, G.s):
                    cur = (cur + 1) % (q + 1)
                    row[cur] = row.get(cur, F(0)) + p_prof[j]
                Q_rows.append(row)
            factors = []
            for col_j in G.V:
                cvec = {col_j: F(1)}
                for row_i in G.V:
                    if F_sel[row_i] == col_j:
                        cvec[row_i] = cvec.get(row_i, F(0)) - F(1)
                factors.append((F(1, 2) * gamma, cvec))
            K_mat = gram_from_factors(n, factors)
            G.verify_primal_gate2(Q_rows, K_mat, level=F(1), forward=True, check_ldl=True)
            return
        else:
            # Parallel twin ear a_pre -> w -> a_pre + 2: full mask S == J!
            assert b_suc == (a_pre + 2) % (q + 1) and full_mask
            mid = (a_pre + 1) % (q + 1)
            law = {j: (F(1, 2 * (q + 1)) if j in (mid, w) else F(1, q + 1)) for j in G.V}
            G.verify_primal_gate2([dict(law) for _ in G.V], zero_K, level=F(1), forward=False)
            return

    if len(G.inc[w]) == 1 and len(G.out[w]) == 2:
        assert full_mask
        law = {j: F(1, q + 1) for j in range(q + 1)}
        G.verify_primal_gate2([dict(law) for _ in G.V], zero_K, level=F(1), forward=False)
        return

    if len(G.inc[w]) == 2 and len(G.out[w]) == 1:
        assert full_mask
        b_suc = next(iter(G.out[w]))
        skip_u = (b_suc - 1) % (q + 1)
        assert G.inc[w] == {(b_suc - 2) % (q + 1), skip_u}
        law = {j: F(1, q + 1) for j in G.V if j != skip_u}
        G.verify_primal_gate2([dict(law) for _ in G.V], zero_K, level=F(1), forward=False)
        return

    raise AssertionError("Unreachable case on order q + 2")


def run_suite4_small_order_and_extremal_cones():
    # 4A. Exhaustive constructive Theorem 4.1 verification across ALL valid C_{q+1}+w graphs (q=2..5) + C_{q+2}!
    for q in range(2, 6):
        n = q + 2
        # C_{q+2}
        prove_and_verify_order_q_plus_2(q, [{(i + 1) % n} for i in range(n)])
        # All 2^(q+1) - 1 nonempty out-masks and 2^(q+1) in-masks for w on C_{q+1}
        for out_mask in range(1, 1 << (q + 1)):
            for in_mask in range(0, 1 << (q + 1)):
                out = [{(i + 1) % (q + 1)} for i in range(q + 1)] + [set()]
                for j in range(q + 1):
                    if (out_mask >> j) & 1:
                        out[q + 1].add(j)
                    if (in_mask >> j) & 1:
                        out[j].add(q + 1)
                # Test if QFree(q)
                try:
                    prove_and_verify_order_q_plus_2(q, out)
                except AssertionError as exc:
                    if "violates QFree" not in str(exc):
                        raise

    # 4B. Verify Rank-2 DNN = CP Bipartite Zero-Graph Identity & 5x5 Non-CP Pentagon Horn/LDL^T Controls!
    # Construct rational rank-2 DNN matrix Y = V V^T with mixed-sign V in Q^{6x2} yet Y >= 0,
    # and rotate rationally (Pythagorean rotation 3/5, 4/5!) into nonnegative factors X_cp >= 0!
    # Take u_i in {(3, 4), (-4, 3), (0, 5), (3, 4), (7, 1), (-1, 7)}? Check dot((-4,3), (7,1)) = -25 < 0.
    # Valid <= 90-degree cone rotated by (3/5, 4/5): start from nonnegative C_cp in Q_+^{6x2}, rotate by R = [[3/5, -4/5],[4/5, 3/5]]
    C_cp = [
        (F(5), F(0)),
        (F(3), F(0)),
        (F(0), F(5)),
        (F(0), F(2)),
        (F(2), F(3)),
        (F(4), F(1)),
    ]
    V_mixed = [(F(3, 5) * x - F(4, 5) * y, F(4, 5) * x + F(3, 5) * y) for x, y in C_cp]
    assert any(vx < F(0) for vx, _ in V_mixed)  # genuinely mixed-sign Gram coordinates!
    Y_rk2 = [[V_mixed[i][0] * V_mixed[j][0] + V_mixed[i][1] * V_mixed[j][1] for j in range(6)] for i in range(6)]
    exact_ldl_psd(Y_rk2, require_pd=False)
    for i in range(6):
        for j in range(6):
            cp_ij = C_cp[i][0] * C_cp[j][0] + C_cp[i][1] * C_cp[j][1]
            assert Y_rk2[i][j] == cp_ij and Y_rk2[i][j] >= F(0)
            # Zero-graph is EXACTLY complete bipartite {0,1} x {2,3}!
            is_zero = (Y_rk2[i][j] == F(0))
            in_bip = (i in (0, 1) and j in (2, 3)) or (i in (2, 3) and j in (0, 1))
            assert is_zero == in_bip

    # 5x5 Non-CP DNN Pentagon Matrix W = I + (3/5) A(C_5) (rank 5 PD) and Horn boundary matrix H_5 (rank 3 PSD, non-CP!):
    # Rational rank-5 pentagon W: pivots 1, 16/25, 35/64? In 5*W: 5, 16/5, 35/16, 31/35, 11/31
    W_pent = [
        [F(1) if i == j else (F(3, 5) if (i - j) % 5 in (1, 4) else F(0)) for j in range(5)]
        for i in range(5)
    ]
    _, D_pent = exact_ldl_psd(W_pent, require_pd=True)
    assert D_pent == [F(1), F(16, 25), F(7, 16), F(31, 175), F(11, 155)]

    # Adversarial dual Y = V V^T exact rational sweeps on dense-TT prime graph (I_3 + shortcut hub, q=5,6):
    for q in (5, 6):
        n_c = 3 * q + 1
        out = [{(i + 1) % n_c, (i + 2) % n_c, (i + 3) % n_c} for i in range(n_c)] + [{0, 1, 2, 3}]
        out[n_c - 2].add(n_c)
        out[n_c - 1].add(n_c)
        G_ctrl = Digraph(q, out)
        G_ctrl.verify_strong_prime_irregular_nonnormal()
        # Test 60 rank-2 and rank-3 nonnegative/signed DNN Gram matrices Y = V V^T >= 0
        for shift in range(0, n_c, 2):
            for t_amp in (0, 1, 3):
                V_rows = []
                for i in range(n_c):
                    in_arc = ((i - shift) % n_c) < (n_c // 2)
                    V_rows.append((F(4), F(t_amp if in_arc else -t_amp), F(1 if (i - shift) % 3 == 0 else 0)))
                V_rows.append((F(2), F(1 if t_amp else 0), F(1)))
                Y = [
                    [sum((V_rows[i][c] * V_rows[j][c] for c in range(3)), F(0)) for j in range(n_c + 1)]
                    for i in range(n_c + 1)
                ]
                cost, denom = G_ctrl.verify_dual_ratio(Y, forward=False)
                assert cost >= denom, f"Unexpected Gate 2 dual violation: {cost} < {denom}"
                if t_amp == 0:
                    # Also test exact equality control with zero hub vector & zero 3rd coordinate
                    V_eq = [(F(1), F(0)) for _ in range(n_c)] + [(F(0), F(0))]
                    Y_eq = [[V_eq[i][0] * V_eq[j][0] for j in range(n_c + 1)] for i in range(n_c + 1)]
                    c_eq, d_eq = G_ctrl.verify_dual_ratio(Y_eq, forward=False)
                    assert c_eq == d_eq


# ==============================================================================
# SUITE 5: Two New Parameter-Free Ridge-Leverage Twin-Gram PSD Certificates
# ==============================================================================

def diag_inv_from_ldl(L, D):
    """Exact diagonal of (L D L^T)^{-1} = U^T D^{-1} U where L U = I (lower triangular)."""
    n = len(D)
    U = [[F(1 if i == c else 0) for c in range(i + 1)] for i in range(n)]
    for i in range(n):
        ui = U[i]
        for k in range(i):
            lik = L[i][k]
            if lik != F(0):
                uk = U[k]
                for c in range(k + 1):
                    if uk[c] != F(0):
                        ui[c] -= lik * uk[c]
    inv_d = [F(d_val.denominator, d_val.numerator) for d_val in D]
    diag = [F(0)] * n
    for k in range(n):
        uk = U[k]
        idk = inv_d[k]
        for c in range(k + 1):
            ukc = uk[c]
            if ukc != F(0):
                diag[c] += ukc * ukc * idk
    return diag


def evaluate_ridge_leverage_certificates(G, check_r_ldl=False):
    """Exact rational evaluation of C_out (G_out = I + J + A A^T) and C_in (G_in = I + J + A^T A) via LDL^T."""
    n = G.n
    G_out = [
        [F((1 if i == j else 0) + 1 + len(G.out[i] & G.out[j])) for j in G.V]
        for i in G.V
    ]
    G_in = [
        [F((1 if i == j else 0) + 1 + len(G.inc[i] & G.inc[j])) for j in G.V]
        for i in G.V
    ]
    L_out, D_out = exact_ldl_psd(G_out, require_pd=True)
    L_in, D_in = exact_ldl_psd(G_in, require_pd=True)

    if check_r_ldl:
        I_mat = [[F(1 if i == j else 0) for j in G.V] for i in G.V]
        inv_out = solve_spd_via_ldl(L_out, D_out, I_mat)
        inv_in = solve_spd_via_ldl(L_in, D_in, I_mat)
        R_out = [[I_mat[i][j] - inv_out[i][j] for j in G.V] for i in G.V]
        R_in = [[I_mat[i][j] - inv_in[i][j] for j in G.V] for i in G.V]
        exact_ldl_psd(R_out, require_pd=False)
        exact_ldl_psd(R_in, require_pd=False)
        diag_out = [R_out[i][i] for i in G.V]
        diag_in = [R_in[i][i] for i in G.V]
    else:
        d_inv_out = diag_inv_from_ldl(L_out, D_out)
        d_inv_in = diag_inv_from_ldl(L_in, D_in)
        diag_out = [F(1) - x for x in d_inv_out]
        diag_in = [F(1) - x for x in d_inv_in]
    assert all(F(0) < x < F(1) for x in diag_out)
    assert all(F(0) < x < F(1) for x in diag_in)
    tr_out = sum(diag_out, F(0))
    tr_in = sum(diag_in, F(0))
    inv_tr_out = F(tr_out.denominator, tr_out.numerator)
    inv_tr_in = F(tr_in.denominator, tr_in.numerator)
    p_out = [x * inv_tr_out for x in diag_out]
    p_in = [x * inv_tr_in for x in diag_in]
    assert sum(p_out, F(0)) == F(1) and sum(p_in, F(0)) == F(1)

    loads_out = [p_out[j] + G.q * sum((p_out[i] for i in G.inc[j]), F(0)) for j in G.V]
    loads_in = [p_in[j] + G.q * sum((p_in[i] for i in G.inc[j]), F(0)) for j in G.V]
    bump("ridge_psd_certificates_evaluated", 2)
    return max(loads_out), max(loads_in), p_out, p_in, loads_out, loads_in


def build_G_out_separation(q, m):
    L = 2 * q + 3
    n = L + 2 * m
    out = [set() for _ in range(n)]
    for i in range(L - 1):
        out[i].add(i + 1)
    out[1].add(3)
    for i in range(m):
        u = L + i
        a = L + m + i
        out[L - 1].add(u)
        out[u].add(a)
        out[a].add(0)
        out[a].add(1)
        if i < q + 2:
            out[u].add(0)
    return Digraph(q, out)


def build_G_in_separation(q, m):
    L = 2 * q + 3
    K = 2 * q + 2
    x0 = L
    base_z = L + 1
    base_a = base_z + K + 1
    base_b = base_a + m
    n = base_b + m
    out = [set() for _ in range(n)]
    for i in range(L - 1):
        out[i].add(i + 1)
    out[1].add(3)
    out[x0].add(base_z)
    for t in range(K):
        out[base_z + t].add(base_z + t + 1)
    out[base_z + K].add(0)
    for i in range(m):
        a = base_a + i
        b = base_b + i
        out[L - 1].add(a)
        out[a].add(x0)
        out[a].add(b)
        t = i % K
        out[b].add(base_z + t)
        out[b].add(base_z + t + 1)
        if i <= L:
            out[b].add(x0)
    return Digraph(q, out)


def run_suite5_ridge_leverage_psd_certificates():
    # 5A. Exact positive-equality characterization on tight regular & tower graphs (C_{q+1}, I_d, T_2) for q = 2..6
    for q in range(2, 7):
        for d in (1, 2, 3):
            n = q * d + 1
            Id_graph = Digraph(q, [{(i + step) % n for step in range(1, d + 1)} for i in range(n)])
            ml_out, ml_in, p_out, p_in, loads_out, loads_in = evaluate_ridge_leverage_certificates(
                Id_graph, check_r_ldl=(q <= 4 and d <= 2)
            )
            assert ml_out == F(1) and ml_in == F(1)
            assert all(x == F(1) for x in loads_out) and all(x == F(1) for x in loads_in)
            assert all(x == F(1, n) for x in p_out) and all(x == F(1, n) for x in p_in)

        if q <= 4:
            # 2-level tower T_2 = C_g[C_g] of order g^2
            g = q + 1
            n_t = g * g
            out_t = [set() for _ in range(n_t)]
            for b_i in range(g):
                nb_i = (b_i + 1) % g
                for u in range(g):
                    cur = b_i * g + u
                    out_t[cur].add(b_i * g + ((u + 1) % g))
                    for v in range(g):
                        out_t[cur].add(nb_i * g + v)
            T2 = Digraph(q, out_t)
            ml_out, ml_in, _, _, loads_out, loads_in = evaluate_ridge_leverage_certificates(T2, check_r_ldl=(q == 2))
            assert ml_out == F(1) and ml_in == F(1)
            assert all(x == F(1) for x in loads_out) and all(x == F(1) for x in loads_in)

    # 5B. Strict bidirectional separation on strong, prime, irregular, nonnormal, dense-TT QFree(q) families (q = 2..4)!
    for q in range(2, 5):
        L = 2 * q + 3
        m = q * q + 4 * q + 10
        G_out_fam = build_G_out_separation(q, m)
        G_out_fam.verify_strong_prime_irregular_nonnormal()
        assert G_out_fam.count_transitive_triangles() == m + q + 3
        assert 1 + q * max(len(s) for s in G_out_fam.inc) > G_out_fam.n
        l1_out, l1_in, _, _, _, _ = evaluate_ridge_leverage_certificates(G_out_fam, check_r_ldl=(q == 2))
        assert l1_out < F(1) and l1_in > F(1), f"Separation failed on G_out at q={q}: {l1_out}, {l1_in}"

        G_in_fam = build_G_in_separation(q, m)
        G_in_fam.verify_strong_prime_irregular_nonnormal()
        assert G_in_fam.count_transitive_triangles() == m + L + 4
        assert 1 + q * max(len(s) for s in G_in_fam.inc) > G_in_fam.n
        l2_out, l2_in, _, _, _, _ = evaluate_ridge_leverage_certificates(G_in_fam, check_r_ldl=(q == 2))
        assert l2_out > F(1) and l2_in < F(1), f"Separation failed on G_in at q={q}: {l2_out}, {l2_in}"


def main():
    self_audit()
    run_suite1_unified_clean_saddle()
    run_suite1b_skip_source_clean_saddle()
    run_suite2_bilateral_and_multiskip_quotient()
    run_suite3_relay_identity_and_coloring()
    run_suite4_small_order_and_extremal_cones()
    run_suite5_ridge_leverage_psd_certificates()

    print("CARBON #8 EXACT RATIONAL VERIFICATION PASSED (0 warnings, 0 floats, 0 tolerances)")
    for k in sorted(STATS):
        print(f"  {k}: {STATS[k]}")


if __name__ == "__main__":
    main()
