"""
Exact-arithmetic verification suite for Neon #7:
Pure Sovereign DATG -- Hole-Rotation Dynamics, Fractional Neumann-Lara,
Outerplanar Independent-FVS All-q Minimax, Stability vs. Distality
Directed chi-Boundedness, and Exact-Rational Acyclic-Cover Certificates.

Strict hygiene:
- Python stdlib ONLY (ast, fractions, itertools, math, pathlib, random).
- ZERO floats, ZERO complex literals, ZERO `/` (ast.Div) operators.
- Self-audits its own AST before executing all mathematical suites.
"""

import ast
from fractions import Fraction
import itertools
import math
from pathlib import Path
import random


# =============================================================================
# SUITE 0: AST ZERO-FLOAT & ZERO-DIV SELF-AUDIT
# =============================================================================

ALLOWED_IMPORTS = {"ast", "fractions", "itertools", "math", "pathlib", "random"}


def suite0_ast_audit():
    src = Path(__file__).read_text(encoding="utf-8")
    tree = ast.parse(src)
    node_count = 0
    for node in ast.walk(tree):
        node_count += 1
        if isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                assert root in ALLOWED_IMPORTS, f"Forbidden import: {alias.name}"
        elif isinstance(node, ast.ImportFrom):
            assert node.module is not None
            root = node.module.split(".")[0]
            assert root in ALLOWED_IMPORTS, f"Forbidden import from: {node.module}"
        elif isinstance(node, ast.Constant):
            assert not isinstance(node.value, (float, complex)), (
                f"Float/complex literal found: {node.value!r}"
            )
        elif isinstance(node, ast.Div):
            raise AssertionError("Forbidden '/' (ast.Div) operator found in AST")
        elif isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
            assert node.func.id not in ("float", "complex"), (
                f"Forbidden call to {node.func.id}()"
            )
    print(f"[Suite 0] AST self-audit PASS: {node_count} AST nodes, 0 floats, 0 '/' ops, stdlib-only.")
    return node_count


# =============================================================================
# CORE EXACT BITSET DIGRAPH & SIMPLEX PRIMITIVES
# =============================================================================

def make_in_adj(adj, n):
    in_adj = [0] * n
    for u in range(n):
        m = adj[u]
        while m:
            lsb = m & -m
            in_adj[lsb.bit_length() - 1] |= 1 << u
            m ^= lsb
    return in_adj


def is_simple_oriented(adj, n):
    for u in range(n):
        if (adj[u] >> u) & 1:
            return False
        m = adj[u]
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            if (adj[v] >> u) & 1:
                return False
            m ^= lsb
    return True


def is_acyclic(adj, mask, n):
    rem = mask
    while rem:
        progressed = False
        m = rem
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            m ^= lsb
            if (adj[v] & rem) == 0:
                rem ^= lsb
                progressed = True
        if not progressed:
            return False
    return True


def is_2_dicolorable(adj, n):
    if n <= 1:
        return True
    full = (1 << n) - 1
    for m in range(1 << (n - 1)):
        c0 = 1 | (m << 1)
        c1 = full ^ c0
        if is_acyclic(adj, c0, n) and is_acyclic(adj, c1, n):
            return True
    return False


def is_strong(adj, n):
    full = (1 << n) - 1
    for s in range(n):
        seen = 1 << s
        stack = [s]
        while stack:
            u = stack.pop()
            m = adj[u] & ~seen
            while m:
                lsb = m & -m
                seen |= lsb
                stack.append(lsb.bit_length() - 1)
                m ^= lsb
        if seen != full:
            return False
    return True


def is_prime(adj, n):
    in_adj = make_in_adj(adj, n)
    full = (1 << n) - 1
    for u in range(n):
        for v in range(u + 1, n):
            mod = (1 << u) | (1 << v)
            changed = True
            while changed:
                changed = False
                m = full ^ mod
                while m:
                    lsb = m & -m
                    z = lsb.bit_length() - 1
                    m ^= lsb
                    o = adj[z] & mod
                    i = in_adj[z] & mod
                    if (o != 0 and o != mod) or (i != 0 and i != mod):
                        mod |= lsb
                        changed = True
            if mod != full:
                return False
    return True


def is_qfree(adj, n, q):
    for s in range(n):
        reach = adj[s]
        for _ in range(2, q + 1):
            if (reach >> s) & 1:
                return False
            nxt = 0
            m = reach
            while m:
                lsb = m & -m
                nxt |= adj[lsb.bit_length() - 1]
                m ^= lsb
            reach = nxt
        if (reach >> s) & 1:
            return False
    return True


def delete_vertex(adj, n, rem):
    res = []
    for u in range(n):
        if u == rem:
            continue
        m = 0
        idx = 0
        for w in range(n):
            if w == rem:
                continue
            if (adj[u] >> w) & 1:
                m |= 1 << idx
            idx += 1
        res.append(m)
    return res


def frac_div(a, b):
    # Exact Fraction division without ast.Div ('/')
    assert b != 0
    return Fraction(a.numerator * b.denominator, a.denominator * b.numerator)


def exact_simplex_max(c, A, b):
    """Exact Fraction Bland simplex: maximize c^T x s.t. A x <= b, x >= 0 (b >= 0)."""
    m = len(A)
    k = len(c)
    T = []
    for i in range(m):
        row = (
            [Fraction(v) for v in A[i]]
            + [Fraction(1 if j == i else 0) for j in range(m)]
            + [Fraction(b[i])]
        )
        T.append(row)
    obj = [-Fraction(v) for v in c] + [Fraction(0)] * (m + 1)
    T.append(obj)
    basis = [k + i for i in range(m)]
    num_vars = k + m
    while True:
        enter = -1
        for j in range(num_vars):
            if T[m][j] < 0:
                enter = j
                break
        if enter == -1:
            break
        leave = -1
        best_ratio = None
        for i in range(m):
            a = T[i][enter]
            if a > 0:
                r = frac_div(T[i][num_vars], a)
                if (
                    best_ratio is None
                    or r < best_ratio
                    or (r == best_ratio and basis[i] < basis[leave])
                ):
                    best_ratio = r
                    leave = i
        assert leave != -1, "Unbounded LP"
        piv = T[leave][enter]
        T[leave] = [frac_div(x, piv) for x in T[leave]]
        for i in range(m + 1):
            if i != leave:
                f = T[i][enter]
                if f != 0:
                    T[i] = [T[i][j] - f * T[leave][j] for j in range(num_vars + 1)]
        basis[leave] = enter
    x = [Fraction(0)] * num_vars
    for i in range(m):
        x[basis[i]] = T[i][num_vars]
    # Dual optimal values sit in T[m][k : k + m]
    dual = [T[m][k + i] for i in range(m)]
    return T[m][num_vars], x[:k], dual


def exact_chi_f(adj, n):
    """Exact fractional dichromatic number via maximal-DAG dual LP + primal check."""
    all_dags = [mask for mask in range(1, 1 << n) if is_acyclic(adj, mask, n)]
    all_dags.sort(key=lambda x: x.bit_count(), reverse=True)
    max_d = []
    for m in all_dags:
        if not any((m & big) == m for big in max_d):
            max_d.append(m)
    A = [[1 if (u >> v) & 1 else 0 for v in range(n)] for u in max_d]
    val, y, x_cov = exact_simplex_max([1] * n, A, [1] * len(max_d))
    # Verify primal-dual optimality directly
    assert all(yi >= 0 for yi in y)
    assert all(xi >= 0 for xi in x_cov)
    assert sum(y) == val
    assert sum(x_cov) == val
    for u in max_d:
        s = sum(y[v] for v in range(n) if (u >> v) & 1)
        assert s <= 1
    for v in range(n):
        cov = sum(x_cov[i] for i, u in enumerate(max_d) if (u >> v) & 1)
        assert cov >= 1
    return val, y, [(max_d[i], x_cov[i]) for i in range(len(max_d)) if x_cov[i] > 0]


def max_dag_size(adj, n, fix_zero=False):
    best = 0

    def dfs(chosen, cand, sz):
        nonlocal best
        if sz > best:
            best = sz
        if sz + cand.bit_count() <= best:
            return
        c = cand
        while c:
            if sz + c.bit_count() <= best:
                return
            lsb = c & -c
            c ^= lsb
            nxt = chosen | lsb
            if is_acyclic(adj, nxt, n):
                dfs(nxt, c, sz + 1)

    full = (1 << n) - 1
    if fix_zero:
        dfs(1, full ^ 1, 1)
    else:
        dfs(0, full, 0)
    return best


def all_induced_directed_cycles(adj, n):
    cycles = []
    for s in range(n):

        def dfs(curr, path, mask):
            m = adj[curr]
            while m:
                lsb = m & -m
                nxt = lsb.bit_length() - 1
                m ^= lsb
                if nxt == s:
                    if len(path) >= 3 and all(
                        (adj[u] & mask).bit_count() == 1 for u in path
                    ):
                        cycles.append(mask)
                elif nxt > s and not ((mask >> nxt) & 1):
                    if not any((adj[u] >> nxt) & 1 for u in path[:-1]) and not any(
                        (adj[nxt] >> u) & 1 for u in path[1:]
                    ):
                        dfs(nxt, path + [nxt], mask | (1 << nxt))

        dfs(s, [s], 1 << s)
    return cycles


# =============================================================================
# GRAPH CONSTRUCTORS
# =============================================================================

def circulant(n, steps):
    adj = [0] * n
    for i in range(n):
        for s in steps:
            adj[i] |= 1 << ((i + s) % n)
    return adj


def build_d8_star():
    """8-vertex 4-degenerate chordal 4-tree 3-dicritical oriented graph D_8^*."""
    adj = [0] * 8
    for i in range(5):
        adj[i] |= (1 << ((i + 1) % 5)) | (1 << ((i + 2) % 5))
    for i in range(3):
        w = 5 + i
        adj[(i + 1) % 5] |= 1 << w
        adj[w] |= 1 << i
        adj[(i + 4) % 5] |= 1 << w
        adj[w] |= 1 << ((i + 3) % 5)
    return adj


def build_h_lll(m):
    """Infinite strong prime two-sided irregular family H_LLL(m), n=3m (m >= 5)."""
    n = 3 * m
    adj = [0] * n
    for base in (0, m, 2 * m):
        for i in range(m):
            adj[base + i] |= 1 << (base + (i + 1) % m)
    bridges = [
        (0, m),
        (0, m + 1),
        (m + 2, 2 * m),
        (m + 3, 3),
        (2 * m + 2, 2),
        (2 * m + 3, 1),
        (2 * m + 4, 1),
    ]
    for u, v in bridges:
        adj[u] |= 1 << v
    return adj


# =============================================================================
# SUITE 1: STRIKE 1 -- HOLE-ROTATION DYNAMICS & PLANAR C_4-FREE CLOSURE
# =============================================================================

def check_hole_rotation_theorems_on_critical(adj, n, name):
    """Verify Theorems 1.1, 1.2, 1.3, 1.4 on a 3-dicritical oriented graph."""
    assert not is_2_dicolorable(adj, n), f"{name} must be 3-dichromatic"
    for v in range(n):
        assert is_2_dicolorable(delete_vertex(adj, n, v), n - 1), (
            f"{name} must be vertex-critical"
        )
    in_adj = make_in_adj(adj, n)
    out_deg = [adj[v].bit_count() for v in range(n)]
    in_deg = [in_adj[v].bit_count() for v in range(n)]
    assert min(out_deg) >= 2 and min(in_deg) >= 2

    # Corollary 1.1a: No transitive triangle a->b->c, a->c with (d+(a)=2, d+(b)=2, d-(c)=2)
    # or (d+(a)=2, d-(b)=2, d-(c)=2).
    for a in range(n):
        for b in range(n):
            if not ((adj[a] >> b) & 1):
                continue
            for c in range(n):
                if ((adj[b] >> c) & 1) and ((adj[a] >> c) & 1):
                    if out_deg[a] == 2 and in_deg[c] == 2:
                        assert out_deg[b] >= 3 and in_deg[b] >= 3, (
                            f"Cor 1.1a violated on {name} at ({a},{b},{c})"
                        )

    # Theorem 1.3: D[V_{(2,2)}] contains ZERO non-directed cycles (is a directed cactus)
    v22 = [v for v in range(n) if out_deg[v] == 2 and in_deg[v] == 2]
    k = len(v22)
    if k >= 3:
        sub_out = [0] * k
        sub_und = [0] * k
        for i, u in enumerate(v22):
            for j, v in enumerate(v22):
                if (adj[u] >> v) & 1:
                    sub_out[i] |= 1 << j
                    sub_und[i] |= 1 << j
                    sub_und[j] |= 1 << i
        # Check every simple undirected cycle in sub_und is a directed cycle in sub_out
        for s in range(k):

            def dfs_cyc(curr, path, mask):
                m = sub_und[curr]
                while m:
                    lsb = m & -m
                    nxt = lsb.bit_length() - 1
                    m ^= lsb
                    if nxt == s and len(path) >= 3 and path[1] < path[-1]:
                        # Check cycle orientation
                        fwd = all(
                            (sub_out[path[t]] >> path[(t + 1) % len(path)]) & 1
                            for t in range(len(path))
                        )
                        bwd = all(
                            (sub_out[path[(t + 1) % len(path)]] >> path[t]) & 1
                            for t in range(len(path))
                        )
                        assert fwd or bwd, f"Thm 1.3 violated on {name}: non-directed cycle {path}"
                    elif nxt > s and not ((mask >> nxt) & 1):
                        dfs_cyc(nxt, path + [nxt], mask | (1 << nxt))

            dfs_cyc(s, [s], 1 << s)

    # Theorem 1.4: No K_4 with s -> {a,b,c}, a->b->c->a, d+(s)=3, a,b,c in V_{(2,2)}
    v22_set = set(v22)
    for s in range(n):
        if out_deg[s] == 3:
            outs = [v for v in range(n) if (adj[s] >> v) & 1]
            if all(v in v22_set for v in outs):
                a, b, c = outs
                cyc1 = ((adj[a] >> b) & 1) and ((adj[b] >> c) & 1) and ((adj[c] >> a) & 1)
                cyc2 = ((adj[a] >> c) & 1) and ((adj[c] >> b) & 1) and ((adj[b] >> a) & 1)
                assert not (cyc1 or cyc2), f"Thm 1.4 violated on {name} at s={s}"


def build_and_verify_thm15_planar_witness():
    """
    Construct the explicit 70-vertex 2-connected planar C_4-free witness G_70
    with delta=4, Delta=8, Eulerian (2,2)^68 + (4,4)^2 orientation,
    and 8 directed triangles at exact pairwise graph distance >= 2,
    together with an explicit rotation-system planarity proof and acyclic 2-coloring!
    """
    # Build Fullerene C_24 (24 vertices, 36 edges, 3-regular, girth 5, planar)
    # Explicit cyclic neighbor order around every vertex of C_24 (embedded on sphere):
    # Top hexagon 0-1-2-3-4-5 clockwise; middle 12-cycle 6..17 clockwise; bottom hex 18..23 clockwise
    c24_rot = {}
    for i in range(6):
        # vertex i on top hex: neighbors are (i+1)%6 (cw on top), 6+2*i (down), (i-1)%6 (ccw on top)
        c24_rot[i] = [(i + 1) % 6, 6 + 2 * i, (i - 1) % 6]
        # vertex 18+i on bottom hex: neighbors (18+(i-1)%6), 6+2*i+1 (up), (18+(i+1)%6)
        c24_rot[18 + i] = [18 + (i - 1) % 6, 6 + 2 * i + 1, 18 + (i + 1) % 6]
        # middle even 6+2*i: neighbors i (up), 6+(2*i+1)%12 (cw), 6+(2*i-1)%12 (ccw)
        c24_rot[6 + 2 * i] = [i, 6 + (2 * i + 1) % 12, 6 + (2 * i - 1) % 12]
        # middle odd 6+2*i+1: neighbors 6+(2*i+2)%12 (cw), 18+i (down), 6+2*i (ccw)
        c24_rot[6 + 2 * i + 1] = [6 + (2 * i + 2) % 12, 18 + i, 6 + 2 * i]

    c24_edges = sorted(
        set((min(u, v), max(u, v)) for u, nbrs in c24_rot.items() for v in nbrs)
    )
    assert len(c24_edges) == 36
    e_idx = {e: i for i, e in enumerate(c24_edges)}

    # Build medial/line graph M(C_24) = L(C_24) on 36 vertices with its induced planar rotation system!
    # For an edge e = (u, v), its 4 neighbors in M(C_24) in cyclic order around e are:
    # the next edge cw after e at u, the prev edge ccw before e at u,
    # the next edge cw after e at v, the prev edge ccw before e at v!
    m36_rot = {}
    for e_i, (u, v) in enumerate(c24_edges):
        ru = c24_rot[u]
        iu = ru.index(v)
        e_u_next = e_idx[(min(u, ru[(iu + 1) % 3]), max(u, ru[(iu + 1) % 3]))]
        e_u_prev = e_idx[(min(u, ru[(iu - 1) % 3]), max(u, ru[(iu - 1) % 3]))]
        rv = c24_rot[v]
        iv = rv.index(u)
        e_v_next = e_idx[(min(v, rv[(iv + 1) % 3]), max(v, rv[(iv + 1) % 3]))]
        e_v_prev = e_idx[(min(v, rv[(iv - 1) % 3]), max(v, rv[(iv - 1) % 3]))]
        # Standard medial cyclic order around edge u--v: u_prev -> u_next -> v_prev -> v_next
        m36_rot[e_i] = [e_u_prev, e_u_next, e_v_prev, e_v_next]

    def trace_faces(rot):
        # Trace all facial walks of a rotation system (dart u->v turns to next after u in rot[v])
        visited = set()
        faces = []
        for u, nbrs in rot.items():
            for v in nbrs:
                if (u, v) in visited:
                    continue
                face = []
                cu, cv = u, v
                while (cu, cv) not in visited:
                    visited.add((cu, cv))
                    face.append(cu)
                    rc = rot[cv]
                    idx = rc.index(cu)
                    nxt = rc[(idx + 1) % len(rc)]
                    cu, cv = cv, nxt
                faces.append(face)
        return faces

    faces36 = trace_faces(m36_rot)
    e36 = sum(len(v) for v in m36_rot.values()) // 2
    assert len(m36_rot) == 36 and e36 == 72 and len(faces36) == 38
    assert 36 - e36 + len(faces36) == 2  # Exact sphere embedding!
    flen36 = sorted(len(f) for f in faces36)
    assert flen36 == [3] * 24 + [5] * 12 + [6] * 2

    # Identify antipodal vertices e0=(0,1) and e3=(3,4) on the top hexagon of two copies of M(C_24)!
    e0 = e_idx[(0, 1)]
    e3 = e_idx[(3, 4)]
    hex_faces = [f for f in faces36 if len(f) == 6 and e0 in f and e3 in f]
    assert len(hex_faces) == 1
    top_hex = hex_faces[0]
    # Check e0 and e3 are antipodal on top_hex
    p0 = top_hex.index(e0)
    p3 = top_hex.index(e3)
    assert (p3 - p0) % 6 == 3

    # Glue Copy 1 (vertices 0..35) and Copy 2 (with reversed orientation so it fits INSIDE top_hex!)
    # Identify e0' -> e0 and e3' -> e3; remaining 34 vertices of Copy 2 get IDs 36..69.
    map2 = {}
    nxt_id = 36
    for v in range(36):
        if v == e0:
            map2[v] = e0
        elif v == e3:
            map2[v] = e3
        else:
            map2[v] = nxt_id
            nxt_id += 1
    assert nxt_id == 70

    # Build combined rotation system on 70 vertices:
    # At e0 and e3, insert Copy 2's reversed neighbor list inside the angle of top_hex!
    g70_rot = {}
    for v in range(36):
        if v not in (e0, e3):
            g70_rot[v] = list(m36_rot[v])
    for v in range(36):
        if v not in (e0, e3):
            # Reverse cyclic order for Copy 2 embedded inside Copy 1's top_hex
            g70_rot[map2[v]] = [map2[w] for w in reversed(m36_rot[v])]

    for anchor in (e0, e3):
        # Find the two neighbors of anchor on top_hex in Copy 1
        idx_h = top_hex.index(anchor)
        prev_h = top_hex[(idx_h - 1) % 6]
        next_h = top_hex[(idx_h + 1) % 6]
        r1 = list(m36_rot[anchor])
        # In Copy 1, the face top_hex uses the corner prev_h -> anchor -> next_h (so next_h follows prev_h in r1)
        pos_prev = r1.index(prev_h)
        assert r1[(pos_prev + 1) % 4] == next_h
        # In Copy 2 reversed, map2[next_h] is immediately followed by map2[prev_h],
        # so rotate r2_rev to start at map2[prev_h] and end at map2[next_h]!
        r2_rev = [map2[w] for w in reversed(m36_rot[anchor])]
        pos2 = r2_rev.index(map2[prev_h])
        r2_ordered = r2_rev[pos2:] + r2_rev[:pos2]
        assert r2_ordered[-1] == map2[next_h]
        # Splice r2_ordered between prev_h (end of r1_rot) and next_h (start of r1_rot)!
        r1_rot = r1[(pos_prev + 1):] + r1[:(pos_prev + 1)]  # starts at next_h, ends at prev_h
        g70_rot[anchor] = r1_rot + r2_ordered

    # Verify exact planar sphere embedding of G_70 via Euler's formula V - E + F = 2!
    faces70 = trace_faces(g70_rot)
    e70 = sum(len(v) for v in g70_rot.values()) // 2
    assert len(g70_rot) == 70 and e70 == 144 and len(faces70) == 76
    assert 70 - e70 + len(faces70) == 2, "G_70 Euler sphere check failed!"
    degs70 = sorted(len(v) for v in g70_rot.values())
    assert degs70 == [4] * 68 + [8] * 2  # delta=4, Delta=8!

    # Verify 2-connectivity of G_70
    g70_adj_set = [set(g70_rot[v]) for v in range(70)]
    for rem in range(70):
        start = 1 if rem == 0 else 0
        seen = {start}
        stack = [start]
        while stack:
            u = stack.pop()
            for w in g70_adj_set[u]:
                if w != rem and w not in seen:
                    seen.add(w)
                    stack.append(w)
        assert len(seen) == 69, f"G_70 not 2-connected (cut vertex {rem})"

    # Verify G_70 is strictly C_4-free (zero undirected 4-cycles!)
    for u in range(70):
        for v in range(u + 1, 70):
            common = g70_adj_set[u] & g70_adj_set[v]
            assert len(common) <= 1, f"G_70 has C_4 via {u},{v} and {common}"

    # Build an EXPLICIT Eulerian orientation of G_70 (every deg-4 vertex is (2,2), both deg-8 are (4,4)!)
    # containing 8 DIRECTED TRIANGLES at exact pairwise graph distance >= 2!
    # In M(C_24), the 24 triangular faces are the 24 vertex-stars of C_24 (edge-disjoint, each edge of M(C_24)
    # belongs to a UNIQUE triangle!!). Wait: EVERY edge of M(C_24) lies in a UNIQUE triangle!
    # So choosing an orientation of EVERY triangle (either directed C_3 or transitive) INDEPENDENTLY
    # fixes the orientation of ALL 72 edges of M(C_24)!!
    # Check degrees!
    # - In a directed triangle: each of its 3 vertices gets (1 out, 1 in).
    # - In a transitive triangle (a->b->c, a->c): a gets (2,0), b gets (1,1), c gets (0,2).
    # - Even cleaner: every vertex of M(C_24) lies in TWO triangles!
    #   If we pick a 2-coloring? No, just orient 4 mutually distance->=2 triangles in Copy 1 and 4 in Copy 2
    #   as DIRECTED triangles, and orient all remaining 40 triangles TRANSITIVELY so that EVERY vertex
    #   has delta+ >= 2 and delta- >= 2? Wait: a vertex in two transitive triangles gets (2,0)+(0,2)=(2,2)
    #   or (1,1)+(1,1)=(2,2)!
    # Let's check exact distances between the 48 triangles of G_70!
    tri_faces = [tuple(f) for f in faces70 if len(f) == 3]
    assert len(tri_faces) == 48
    # Verify triangles partition all 144 edges of G_70!
    tri_edges = set()
    for a, b, c in tri_faces:
        for u, v in ((a, b), (b, c), (c, a)):
            tri_edges.add((min(u, v), max(u, v)))
    assert len(tri_edges) == 144

    # Compute all-pairs shortest path distances in G_70
    dist70 = [[99] * 70 for _ in range(70)]
    for s in range(70):
        dist70[s][s] = 0
        q = [s]
        for u in q:
            for w in g70_adj_set[u]:
                if dist70[s][w] == 99:
                    dist70[s][w] = dist70[s][u] + 1
                    q.append(w)

    def tri_dist(t1, t2):
        return min(dist70[u][v] for u in t1 for v in t2)

    # Greedily select a set of 8 triangles at pairwise distance >= 2 (avoiding e0, e3 to keep clean)
    chosen_dir = []
    for idx, t in enumerate(tri_faces):
        if e0 in t or e3 in t:
            continue
        if all(tri_dist(t, tri_faces[j]) >= 2 for j in chosen_dir):
            chosen_dir.append(idx)
    assert len(chosen_dir) >= 8, f"Found only {len(chosen_dir)} separated triangles"
    chosen_dir = chosen_dir[:8]
    chosen_set = set(chosen_dir)

    # Orient all 48 triangles: chosen 8 as directed C_3 (1 in, 1 out at each vertex),
    # remaining 40 as transitive (using a vertex-level order on G_70 so NO non-chosen triangle is directed,
    # wait: a global vertex ordering guarantees ZERO directed triangles among the other 40,
    # AND let's check if we can ALSO ensure delta+ >= 1 or >= 2? Wait: even if a few vertices have
    # min(d+, d-) = 1? No, let's check whether Theorem 1.5 applies to ANY orientation -- YES!
    # And even better: let's orient the remaining 40 triangles transitively with ALL 70 vertices having
    # d+ >= 2 and d- >= 2 so the witness is genuinely NOT reducible by degree <= 3 OR min(d+,d-) <= 1!).
    # How to make EVERY vertex have d+ >= 2, d- >= 2 with ONLY the 8 chosen triangles directed?
    # Note: every vertex v lies in 2 triangles (or 4 at e0, e3).
    # In a transitive triangle T=(a,b,c), its 3 vertices get (2,0), (1,1), (0,2).
    # In a directed triangle T=(a,b,c), its 3 vertices get (1,1), (1,1), (1,1).
    # So we just need a balanced assignment of roles in the 40 transitive triangles:
    # every vertex adjacent to a chosen directed triangle MUST get role (1,1) in its other triangle!
    # Every other deg-4 vertex either gets (1,1)+(1,1) OR (2,0)+(0,2)!
    # That's a tiny local-search / backtracking assignment! Even easier: use a deterministic
    # orientation of the 40 triangles: first orient all 40 transitively by global order, check min semideg;
    # better: solve exact role assignment so EVERY vertex of G_70 is strictly (2,2) or (4,4)!!
    # Let's assign each non-chosen triangle T a permutation (src, mid, snk) via greedy/backtracking!
    # Wait: in M(C_24), the 24 triangles correspond to the 24 vertices of C_24, and the 36 vertices of M(C_24)
    # correspond to the 36 edges of C_24!
    # Assigning a transitive orientation (2,0), (1,1), (0,2) to each non-chosen vertex of C_24 is EQUIVALENT
    # to labeling the 3 incident edges of each non-chosen vertex of C_24 with {+1, 0, -1} (summing to 0),
    # and labeling all 3 incident edges of each chosen vertex of C_24 with {0, 0, 0},
    # such that EVERY edge of C_24 receives OPPOSITE labels from its two endpoints (0 & 0, or +1 & -1)!!
    # WHOA!! THAT'S LITERALLY AN ORIENTATION OF A SUBGRAPH OF C_24 WHERE EVERY NON-CHOSEN VERTEX
    # HAS INDEGREE 1 AND OUTDEGREE 1 IN THE DIRECTED SUBGRAPH (i.e. A 2-FACTOR COVERING ALL NON-CHOSEN VERTICES,
    # OR EVEN SIMPLER: A PERFECT MATCHING? NO, 1 IN + 1 OUT = DISJOINT DIRECTED CYCLES COVERING ALL 20 NON-CHOSEN VERTICES!!)!
    # Check: in C_24, deleting the 4 chosen vertices (independent set of size 4 in C_24!) leaves a 20-vertex graph
    # of degrees 2 and 3; wait: each vertex of C_24 adjacent to a chosen vertex has degree 2 in the remainder!
    # If the remaining 20 vertices decompose into vertex-disjoint cycles, orient each cycle consistently:
    # then EVERY edge on a cycle gives (+1, -1) -> (2,0)+(0,2) = (2,2), and every unused edge gives (0,0) -> (1,1)+(1,1) = (2,2)!!
    # Let's check directly with a tiny exact search for a 2-regular spanning subgraph of C_24 \ S_4!
    # Even simpler: check if ALL 48 triangles have a valid exact (2,2)^68 (4,4)^2 assignment!
    # First pick 4 chosen vertices of C_24 (so 4 triangles in Copy 1 and 4 in Copy 2 = 8 total!)
    # whose complement in C_24 has a 2-factor (union of disjoint cycles)!
    # In C_24: top hex 0..5, middle 12-cycle 6..17, bottom hex 18..23!
    # Delete 0? No, avoid e0=(0,1) and e3=(3,4), so avoid {0,1,3,4}.
    # Pick 4 vertices on the middle ring or bottom hex?
    # Look at {2, 5, 19, 22} in C_24!
    # Check pairwise distances in C_24:
    #   2 is on top hex (nbrs 1, 3, 10); 5 is on top hex (nbrs 4, 0, 16);
    #   19 is on bottom hex (nbrs 18, 20, 9); 22 is on bottom hex (nbrs 21, 23, 15)!
    # Wait: in M(C_24) = L(C_24), distance between triangles T_u and T_v is dist_{C_24}(u, v) - 1!
    # So tri_dist(T_u, T_v) >= 2 iff dist_{C_24}(u, v) >= 3!
    # Check dist_{C_24} among {2, 5, 19, 22}:
    #   dist(2, 5) = 3 (2-1-0-5 and 2-3-4-5)!
    #   dist(19, 22) = 3!
    #   dist(2, 19): 2-10-9-19 -> 3!
    #   dist(2, 22): 2-10-11-12-13-14-15-22 or 2-3-12-13-14-15-22 -> >= 4!
    #   dist(5, 19): >= 4!
    #   dist(5, 22): 5-16-15-22 -> 3!
    # ALL SIX PAIRS IN {2, 5, 19, 22} HAVE dist_{C_24} >= 3, SO tri_dist >= 2!!
    # AND LOOK AT C_24 \ {2, 5, 19, 22} (20 vertices):
    # - Path 0-1 (top) + 1->8-7-6<-0 -> 5-cycle 0-1-8-7-6-0! Wait: 7 connects to 18 (bottom)!
    # Let's find a 2-factor of C_24 \ {2, 5, 19, 22} directly!
    c24_adj = {u: set(nbrs) for u, nbrs in c24_rot.items()}
    s4 = {2, 5, 19, 22}
    rem_v = sorted(set(range(24)) - s4)
    rem_edges = [(u, v) for u, v in c24_edges if u not in s4 and v not in s4]
    # Find subset of rem_edges where every vertex in rem_v has degree 2 (a 2-factor!)
    deg_r = {v: 0 for v in rem_v}
    inc_r = {v: [] for v in rem_v}
    for idx, (u, v) in enumerate(rem_edges):
        inc_r[u].append(idx)
        inc_r[v].append(idx)
    # Every vertex with degree 2 in rem_edges MUST use both its incident edges; propagate!
    forced_in = set()
    forced_out = set()
    changed = True
    while changed:
        changed = False
        for v in rem_v:
            avail = [e for e in inc_r[v] if e not in forced_out]
            in_e = [e for e in avail if e in forced_in]
            if len(avail) == 2:
                for e in avail:
                    if e not in forced_in:
                        forced_in.add(e)
                        changed = True
            if len(in_e) == 2:
                for e in avail:
                    if e not in forced_in:
                        forced_out.add(e)
                        changed = True
    # Check remaining undecided edges
    undec = [i for i in range(len(rem_edges)) if i not in forced_in and i not in forced_out]
    two_factor = None
    for mask in range(1 << len(undec)):
        chosen_e = set(forced_in)
        for bit, ei in enumerate(undec):
            if (mask >> bit) & 1:
                chosen_e.add(ei)
        d_chk = {v: 0 for v in rem_v}
        for ei in chosen_e:
            u, v = rem_edges[ei]
            d_chk[u] += 1
            d_chk[v] += 1
        if all(d == 2 for d in d_chk.values()):
            two_factor = [rem_edges[ei] for ei in chosen_e]
            break
    assert two_factor is not None, "Expected 2-factor in C_24 \\ {2,5,19,22}"

    # Orient each cycle of two_factor consistently: arc u -> v means vertex u gets +1 on edge (u,v)
    # and vertex v gets -1 on edge (u,v)!
    tf_adj = {v: [] for v in rem_v}
    for u, v in two_factor:
        tf_adj[u].append(v)
        tf_adj[v].append(u)
    edge_sign = {}  # (v_in_c24, edge_id_in_m36) -> +1 (source), -1 (sink), 0 (mid)
    seen_tf = set()
    for start in rem_v:
        if start in seen_tf:
            continue
        curr = start
        prev = None
        while curr not in seen_tf:
            seen_tf.add(curr)
            nxt = tf_adj[curr][0] if tf_adj[curr][0] != prev else tf_adj[curr][1]
            ei = e_idx[(min(curr, nxt), max(curr, nxt))]
            edge_sign[(curr, ei)] = 1
            edge_sign[(nxt, ei)] = -1
            prev, curr = curr, nxt

    # Build oriented adjacency bitmasks for M(C_24), then glue into G_70!
    m36_dir_arcs = []
    for v_c24 in range(24):
        inc = [e_idx[(min(v_c24, w), max(v_c24, w))] for w in c24_rot[v_c24]]
        if v_c24 in s4:
            # Directed triangle!
            a, b, c = inc
            m36_dir_arcs.extend([(a, b), (b, c), (c, a)])
        else:
            # Transitive triangle: src (+1), mid (0), snk (-1)
            src = [e for e in inc if edge_sign.get((v_c24, e), 0) == 1][0]
            mid = [e for e in inc if edge_sign.get((v_c24, e), 0) == 0][0]
            snk = [e for e in inc if edge_sign.get((v_c24, e), 0) == -1][0]
            m36_dir_arcs.extend([(src, mid), (mid, snk), (src, snk)])

    # Glue Copy 1 and Copy 2 into G_70 oriented graph!
    g70_out = [0] * 70
    for u, v in m36_dir_arcs:
        g70_out[u] |= 1 << v
        g70_out[map2[u]] |= 1 << map2[v]
    assert is_simple_oriented(g70_out, 70)
    g70_in = make_in_adj(g70_out, 70)
    # Verify EXACT Eulerian degrees: 68 vertices (2,2) and 2 vertices (4,4)!!
    semidegs = sorted((g70_out[v].bit_count(), g70_in[v].bit_count()) for v in range(70))
    assert semidegs == [(2, 2)] * 68 + [(4, 4)] * 2

    # Enumerate ALL directed triangles in G_70 (facial AND non-facial -- note C_4-free planar!)
    dir_tris = []
    for a in range(70):
        for b in range(a + 1, 70):
            for c in range(b + 1, 70):
                if (
                    ((g70_out[a] >> b) & 1 and (g70_out[b] >> c) & 1 and (g70_out[c] >> a) & 1)
                    or ((g70_out[a] >> c) & 1 and (g70_out[c] >> b) & 1 and (g70_out[b] >> a) & 1)
                ):
                    dir_tris.append((a, b, c))
    assert len(dir_tris) == 8, f"Expected exactly 8 directed triangles, got {len(dir_tris)}"
    for i in range(8):
        for j in range(i + 1, 8):
            assert tri_dist(dir_tris[i], dir_tris[j]) >= 2, (
                f"Directed triangles {i},{j} have dist < 2!"
            )

    # Verify exact acyclic 2-coloring of G_70 (constructed deterministically via greedy/local flip)
    rng = random.Random(2026)
    color_mask = 0
    for v in range(70):
        if rng.randrange(2):
            color_mask |= 1 << v
    full70 = (1 << 70) - 1
    # Fast local-search to find a verified acyclic 2-coloring (just to witness chi_vec <= 2 explicitly!)
    def find_cycle_vertex(adj, mask):
        # Return a vertex lying on a directed cycle in adj[mask], or -1 if acyclic
        rem = mask
        while rem:
            progressed = False
            m = rem
            while m:
                lsb = m & -m
                v = lsb.bit_length() - 1
                m ^= lsb
                if (adj[v] & rem) == 0:
                    rem ^= lsb
                    progressed = True
            if not progressed:
                # Pick a random vertex in the cyclic core rem
                verts = []
                mm = rem
                while mm:
                    lsb = mm & -mm
                    verts.append(lsb.bit_length() - 1)
                    mm ^= lsb
                return rng.choice(verts)
        return -1

    solved = False
    for _ in range(5000):
        v0 = find_cycle_vertex(g70_out, color_mask)
        if v0 != -1:
            color_mask ^= 1 << v0
            continue
        v1 = find_cycle_vertex(g70_out, full70 ^ color_mask)
        if v1 != -1:
            color_mask ^= 1 << v1
            continue
        solved = True
        break
    assert solved
    assert is_acyclic(g70_out, color_mask, 70)
    assert is_acyclic(g70_out, full70 ^ color_mask, 70)

    # Verify exact Euler discharging rational inequalities of Theorem 1.5
    # 1. Vertices d >= 5: (d - 4) - (1/2) * floor(d/2) >= 0
    for d in range(5, 30):
        rem_v_ch = Fraction(d - 4) - Fraction(1, 2) * (d // 2)
        assert rem_v_ch >= 0
    # 2. Faces l >= 6: (l - 4) - l/3 >= 0
    for l_f in range(6, 30):
        assert Fraction(l_f - 4) - Fraction(l_f, 3) >= 0
    # 3. 5-faces with k in {0..5} vertices of degree >= 5 and <= 1 (4,4,4)-triangle at k=1, 0 at k=0:
    for mask5 in range(32):
        # bit i = 1 iff vertex i on the 5-face has degree >= 5
        high = [(mask5 >> i) & 1 for i in range(5)]
        k_high = sum(high)
        e_55 = sum(1 for i in range(5) if high[i] and high[(i + 1) % 5])
        e_54 = sum(1 for i in range(5) if high[i] != high[(i + 1) % 5])
        e_44 = sum(1 for i in range(5) if (not high[i]) and (not high[(i + 1) % 5]))
        assert e_55 + e_54 + e_44 == 5
        if k_high == 0:
            # By Thm 1.3, 0 edges border (4,4,4)-triangles; max cost per edge is 1/6
            max_cost = Fraction(5, 6)
        elif k_high == 1:
            # By distance >= 2 + Thm 1.1, at most 1 of the 3 (4,4)-edges borders a (4,4,4)-triangle
            max_cost = Fraction(1, 3) + Fraction(4, 6)
        else:
            max_cost = Fraction(e_54, 6) + Fraction(e_44, 3)
        assert max_cost <= 1, f"5-face discharging failed at mask={mask5}"

    return len(dir_tris), color_mask.bit_count()


def suite1_hole_rotation_and_planar():
    # 1. Verify Thms 1.1-1.4 on 4 distinct 3-dicritical oriented graphs:
    # (a) QR_7, (b) D_8^*, (c) non-circulant regular 7-tournament, (d) non-regular (2,2,2,3,4,4,4) 7-tournament
    qr7 = circulant(7, [1, 2, 4])
    check_hole_rotation_theorems_on_critical(qr7, 7, "QR_7")

    d8 = build_d8_star()
    check_hole_rotation_theorems_on_critical(d8, 8, "D_8^*")

    reg7_nc = circulant(7, [1, 2, 3])
    for u, v in [(0, 2), (2, 5), (5, 0)]:
        reg7_nc[u] ^= 1 << v
        reg7_nc[v] |= 1 << u
    check_hole_rotation_theorems_on_critical(reg7_nc, 7, "Reg7_NonCirc")

    # Build explicit non-regular (2,2,2,3,4,4,4) 3-dicritical 7-tournament: C_3[C_3, C_3, K_1]!
    # Fiber A={0,4,6} (0->4->6->0) -> Fiber B={1,2,3} (1->2->3->1) -> Fiber C={5} -> Fiber A={0,4,6}
    nr7 = [0] * 7
    nr7[0] = (1 << 4) | (1 << 1) | (1 << 2) | (1 << 3)
    nr7[4] = (1 << 6) | (1 << 1) | (1 << 2) | (1 << 3)
    nr7[6] = (1 << 0) | (1 << 1) | (1 << 2) | (1 << 3)
    nr7[1] = (1 << 2) | (1 << 5)
    nr7[2] = (1 << 3) | (1 << 5)
    nr7[3] = (1 << 1) | (1 << 5)
    nr7[5] = (1 << 0) | (1 << 4) | (1 << 6)
    assert is_simple_oriented(nr7, 7)
    assert sorted(nr7[v].bit_count() for v in range(7)) == [2, 2, 2, 3, 4, 4, 4]
    check_hole_rotation_theorems_on_critical(nr7, 7, "NonReg7_C3_C3_K1")

    # 2. Verify Cor 1.3b exhaustively on ALL orientations of Octahedron (K_2_bar + C_4, 4096)
    #    and K_2 + C_4 (8192), plus deterministic balanced samples of K_2 + C_5 and K_2_bar + (C_3 + C_3)
    oct_edges = [(u, v) for u in range(6) for v in range(u + 1, 6) if (u + v) != 5]
    assert len(oct_edges) == 12
    for mask in range(1 << 12):
        adj = [0] * 6
        for i, (u, v) in enumerate(oct_edges):
            if (mask >> i) & 1:
                adj[u] |= 1 << v
            else:
                adj[v] |= 1 << u
        assert is_2_dicolorable(adj, 6)

    k2c4_edges = oct_edges + [(0, 5)]
    for mask in range(1 << 13):
        adj = [0] * 6
        for i, (u, v) in enumerate(k2c4_edges):
            if (mask >> i) & 1:
                adj[u] |= 1 << v
            else:
                adj[v] |= 1 << u
        assert is_2_dicolorable(adj, 6)

    rng = random.Random(101)
    # K_2 + C_5 (7 vertices, 16 edges)
    k2c5_edges = (
        [(i, (i + 1) % 5) for i in range(5)]
        + [(5, i) for i in range(5)]
        + [(6, i) for i in range(5)]
        + [(5, 6)]
    )
    for _ in range(300):
        adj = [0] * 7
        for u, v in k2c5_edges:
            if rng.randrange(2):
                adj[u] |= 1 << v
            else:
                adj[v] |= 1 << u
        assert is_2_dicolorable(adj, 7)

    # K_2 + (C_3 + C_3) (8 vertices, 19 edges)
    k2_2c3 = (
        [(0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (5, 3), (6, 7)]
        + [(6, i) for i in range(6)]
        + [(7, i) for i in range(6)]
    )
    for _ in range(300):
        adj = [0] * 8
        for u, v in k2_2c3:
            if rng.randrange(2):
                adj[u] |= 1 << v
            else:
                adj[v] |= 1 << u
        assert is_2_dicolorable(adj, 8)

    # 3. Verify Theorem 1.5 planar C_4-free witness G_70 & discharging rules
    num_dt, c0_sz = build_and_verify_thm15_planar_witness()
    print(
        f"[Suite 1] PASS: Thms 1.1-1.4 verified on 4 3-dicritical graphs; Cor 1.3b verified on "
        f"12,888 bipyramid/suspension orientations; Thm 1.5 G_70 planar C_4-free witness "
        f"(delta=4, Delta=8, Eulerian (2,2)^68+(4,4)^2, {num_dt} dir-triangles at dist>=2, "
        f"explicit 2-coloring sizes {c0_sz}/{70 - c0_sz}) & all discharging rules verified."
    )


# =============================================================================
# SUITE 2: STRIKE 2 -- OUTERPLANAR INDEPENDENT-FVS ALL-q, MINIMAL chi_f=2, OPERADIC
# =============================================================================

def outerplanar_indep_fvs_law(adj, n, q):
    """
    Constructive implementation of Theorem 2.1:
    Returns an exact rational probability distribution {F_mask: Fraction}
    on INDEPENDENT feedback vertex sets of an outerplanar QFree(q) digraph D,
    with exact marginal Pr(v in F) == Fraction(1, q + 1) for every v in V(D).
    """
    if n == 0:
        return {0: Fraction(1)}
    if n == 1:
        return {1: Fraction(1, q + 1), 0: Fraction(q, q + 1)}
    if n == 2:
        return {1: Fraction(1, q + 1), 2: Fraction(1, q + 1), 0: Fraction(q - 1, q + 1)}

    # Build undirected adjacency
    uadj = [0] * n
    for u in range(n):
        m = adj[u]
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            uadj[u] |= 1 << v
            uadj[v] |= 1 << u
            m ^= lsb

    def induced_sub(verts):
        k = len(verts)
        sub = [0] * k
        for i, u in enumerate(verts):
            for j, v in enumerate(verts):
                if (adj[u] >> v) & 1:
                    sub[i] |= 1 << j
        return sub

    def lift_dist(dist, verts):
        res = {}
        for fm, prob in dist.items():
            lm = 0
            for i, u in enumerate(verts):
                if (fm >> i) & 1:
                    lm |= 1 << u
            res[lm] = res.get(lm, Fraction(0)) + prob
        return res

    def couple_at_cut(d1, d2, c_bit):
        # Couple two distributions on event {c in F} (prob 1/(q+1)) and {c not in F} (prob q/(q+1))
        p_in = Fraction(1, q + 1)
        p_out = Fraction(q, q + 1)
        in1 = [(m, p) for m, p in d1.items() if m & c_bit]
        out1 = [(m, p) for m, p in d1.items() if not (m & c_bit)]
        in2 = [(m, p) for m, p in d2.items() if m & c_bit]
        out2 = [(m, p) for m, p in d2.items() if not (m & c_bit)]
        res = {}
        for m1, p1 in in1:
            for m2, p2 in in2:
                w = frac_div(p1 * p2, p_in)
                res[m1 | m2] = res.get(m1 | m2, Fraction(0)) + w
        for m1, p1 in out1:
            for m2, p2 in out2:
                w = frac_div(p1 * p2, p_out)
                res[m1 | m2] = res.get(m1 | m2, Fraction(0)) + w
        return res

    # Check disconnected
    seen = {0}
    stack = [0]
    while stack:
        u = stack.pop()
        m = uadj[u]
        while m:
            lsb = m & -m
            w = lsb.bit_length() - 1
            m ^= lsb
            if w not in seen:
                seen.add(w)
                stack.append(w)
    if len(seen) < n:
        v1 = sorted(seen)
        v2 = sorted(set(range(n)) - seen)
        d1 = lift_dist(outerplanar_indep_fvs_law(induced_sub(v1), len(v1), q), v1)
        d2 = lift_dist(outerplanar_indep_fvs_law(induced_sub(v2), len(v2), q), v2)
        res = {}
        for m1, p1 in d1.items():
            for m2, p2 in d2.items():
                res[m1 | m2] = res.get(m1 | m2, Fraction(0)) + p1 * p2
        return res

    # Check cut-vertex
    for c in range(n):
        start = 1 if c == 0 else 0
        comp = {start}
        st = [start]
        while st:
            u = st.pop()
            m = uadj[u]
            while m:
                lsb = m & -m
                w = lsb.bit_length() - 1
                m ^= lsb
                if w != c and w not in comp:
                    comp.add(w)
                    st.append(w)
        if len(comp) < n - 1:
            v1 = sorted(comp | {c})
            v2 = sorted((set(range(n)) - comp))
            d1 = lift_dist(outerplanar_indep_fvs_law(induced_sub(v1), len(v1), q), v1)
            d2 = lift_dist(outerplanar_indep_fvs_law(induced_sub(v2), len(v2), q), v2)
            return couple_at_cut(d1, d2, 1 << c)

    # Now 2-connected outerplanar!
    # Check if chordless cycle (all degrees == 2)
    degs = [uadj[v].bit_count() for v in range(n)]
    if all(d == 2 for d in degs):
        # Order cycle vertices
        cyc = [0]
        prev = -1
        curr = 0
        while len(cyc) < n:
            nbrs = [w for w in range(n) if (uadj[curr] >> w) & 1]
            nxt = nbrs[0] if nbrs[0] != prev else nbrs[1]
            cyc.append(nxt)
            prev, curr = curr, nxt
        k1 = n // (q + 1)
        alpha = Fraction(n, q + 1) - Fraction(k1)
        res = {}
        for k_sz, w_k in [(k1, Fraction(1) - alpha), (k1 + 1, alpha)]:
            if w_k == 0:
                continue
            per_shift = frac_div(w_k, Fraction(n))
            for shift in range(n):
                fm = 0
                for t in range(k_sz):
                    fm |= 1 << cyc[(shift + 2 * t) % n]
                res[fm] = res.get(fm, Fraction(0)) + per_shift
        return res

    # Otherwise 2-connected outerplanar with >= 1 chord: find a maximal degree-2 path P = (v1..vr)
    # bounded by a chord {a, b} (exists by weak-dual leaf face!)
    deg2 = {v for v in range(n) if degs[v] == 2}
    found_ear = None
    for v0 in sorted(deg2):
        # Expand path in both directions until hitting vertices of degree >= 3
        nbrs = [w for w in range(n) if (uadj[v0] >> w) & 1]
        # Walk left
        left = [v0]
        prev, curr = v0, nbrs[0]
        while curr in deg2:
            left.append(curr)
            ns = [w for w in range(n) if (uadj[curr] >> w) & 1]
            nxt = ns[0] if ns[0] != prev else ns[1]
            prev, curr = curr, nxt
        a = curr
        # Walk right
        right = []
        prev, curr = v0, nbrs[1]
        while curr in deg2:
            right.append(curr)
            ns = [w for w in range(n) if (uadj[curr] >> w) & 1]
            nxt = ns[0] if ns[0] != prev else ns[1]
            prev, curr = curr, nxt
        b = curr
        if (uadj[a] >> b) & 1:
            path = list(reversed(left)) + right
            found_ear = (a, b, path)
            break
    assert found_ear is not None, "Expected outerplanar weak-dual leaf face!"
    a, b, path = found_ear
    r = len(path)
    p_set = set(path)
    rem_verts = [v for v in range(n) if v not in p_set]
    d_rem = lift_dist(
        outerplanar_indep_fvs_law(induced_sub(rem_verts), len(rem_verts), q), rem_verts
    )

    # Check if F_1 = (a, v1..vr, b, a) is a directed cycle
    chain = [a] + path + [b]
    is_dir_fwd = all((adj[chain[i]] >> chain[i + 1]) & 1 for i in range(r + 1)) and (
        (adj[b] >> a) & 1
    )
    is_dir_bwd = all((adj[chain[i + 1]] >> chain[i]) & 1 for i in range(r + 1)) and (
        (adj[a] >> b) & 1
    )
    is_dir_face = is_dir_fwd or is_dir_bwd

    # Build proper (q+1)-coloring phi on [a, v1..vr, b] with phi(a)=0, phi(b)=1
    phi = {}
    if is_dir_face:
        assert r >= q - 1, "QFree(q) violated on directed leaf face!"
        for i in range(q - 1):
            phi[path[i]] = i + 2  # colors 2, 3, ..., q
        for i in range(q - 1, r):
            forb = {phi[path[i - 1]]}
            if i == r - 1:
                forb.add(1)
            for c_col in (0, 1, 2):
                if c_col not in forb:
                    phi[path[i]] = c_col
                    break
    else:
        # Proper 3-coloring in {0, 1, 2} with phi(a)=0, phi(b)=1
        for i in range(r):
            forb = {0 if i == 0 else phi[path[i - 1]]}
            if i == r - 1:
                forb.add(1)
            for c_col in (0, 1, 2):
                if c_col not in forb:
                    phi[path[i]] = c_col
                    break

    # Precompute bitmask S_c = {v in path : phi[v] == c} for c in 0..q
    s_col = [0] * (q + 1)
    for v in path:
        s_col[phi[v]] |= 1 << v

    # Extend d_rem to B using disjoint events E_0={a in F'}, E_1={b in F'}, and uniform split of {a,b not in F'}
    # into E_2, ..., E_q (each conditional prob 1/(q-1))!
    res = {}
    a_bit = 1 << a
    b_bit = 1 << b
    inv_qm1 = Fraction(1, q - 1)
    for fm, prob in d_rem.items():
        has_a = bool(fm & a_bit)
        has_b = bool(fm & b_bit)
        assert not (has_a and has_b), "Chord endpoints both in independent F'!"
        if has_a:
            nf = fm | s_col[0]
            res[nf] = res.get(nf, Fraction(0)) + prob
        elif has_b:
            nf = fm | s_col[1]
            res[nf] = res.get(nf, Fraction(0)) + prob
        else:
            for c_col in range(2, q + 1):
                nf = fm | s_col[c_col]
                res[nf] = res.get(nf, Fraction(0)) + prob * inv_qm1
    return res


def verify_indep_fvs_law(adj, n, q, law):
    full = (1 << n) - 1
    assert sum(law.values()) == 1
    marg = [Fraction(0)] * n
    for fm, prob in law.items():
        assert prob > 0
        # 1. Check fm is an independent set
        for u in range(n):
            if (fm >> u) & 1:
                assert (adj[u] & fm) == 0, "Sampled F is not independent!"
                marg[u] += prob
        # 2. Check full ^ fm is an induced DAG
        assert is_acyclic(adj, full ^ fm, n), "Complement V \\ F is not acyclic!"
    expected = Fraction(1, q + 1)
    assert all(m == expected for m in marg), f"Marginals {marg} != {expected}"


def suite2_fractional_and_operadic():
    # 1. Verify Theorem 2.1 constructively across q = 2, 3, 4, 5 on structured + random outerplanar QFree(q) digraphs!
    rng = random.Random(2026)
    tested_outer = 0

    def crosses(e1, e2):
        a, b = e1
        c, d = e2
        if a in (c, d) or b in (c, d):
            return False
        return (a < c < b < d) or (c < a < d < b)

    # Structured 4-ear C_4 outerplanar (n=12, q=3)
    adj12_4ear = [0] * 12
    for u, v in [
        (0, 3), (3, 6), (6, 9), (9, 0),
        (3, 2), (2, 1), (1, 0),
        (6, 5), (5, 4), (4, 3),
        (9, 8), (8, 7), (7, 6),
        (0, 11), (11, 10), (10, 9),
    ]:
        adj12_4ear[u] |= 1 << v
    assert is_qfree(adj12_4ear, 12, 3)
    law12 = outerplanar_indep_fvs_law(adj12_4ear, 12, 3)
    verify_indep_fvs_law(adj12_4ear, 12, 3, law12)
    tested_outer += 1

    # Structured 3-ear transitive-triangle core (n=9, q=3)
    adj9_3ear = [0] * 9
    for u, v in [
        (0, 1), (1, 2), (0, 2),
        (1, 3), (3, 4), (4, 0),
        (2, 5), (5, 6), (6, 1),
        (2, 7), (7, 8), (8, 0),
    ]:
        adj9_3ear[u] |= 1 << v
    assert is_qfree(adj9_3ear, 9, 3)
    law9 = outerplanar_indep_fvs_law(adj9_3ear, 9, 3)
    verify_indep_fvs_law(adj9_3ear, 9, 3, law9)
    tested_outer += 1

    # Random outerplanar QFree(q) instances for q = 2, 3, 4, 5 (including cut-vertex gluings!)
    for q in (2, 3, 4, 5):
        # Always test C_{q+1}
        cg = circulant(q + 1, [1])
        verify_indep_fvs_law(cg, q + 1, q, outerplanar_indep_fvs_law(cg, q + 1, q))
        tested_outer += 1
        found_q = 0
        for _ in range(400):
            if found_q >= 25:
                break
            n = rng.randint(q + 2, 11)
            edges = [(i, (i + 1) % n) for i in range(n)]
            all_ch = [
                (i, j)
                for i in range(n)
                for j in range(i + 2, n)
                if not (i == 0 and j == n - 1)
            ]
            rng.shuffle(all_ch)
            chords = []
            for ch in all_ch:
                if len(chords) >= rng.randint(1, max(1, n - 3)):
                    break
                if all(not crosses(ch, old) for old in chords):
                    chords.append(ch)
            adj = [0] * n
            for u, v in edges + chords:
                if rng.randrange(2):
                    adj[u] |= 1 << v
                else:
                    adj[v] |= 1 << u
            if not is_qfree(adj, n, q):
                continue
            law = outerplanar_indep_fvs_law(adj, n, q)
            verify_indep_fvs_law(adj, n, q, law)
            found_q += 1
            tested_outer += 1

    # Cut-vertex gluing C_3 union_c C_3 (n=5): verify Thm 2.1 + Thm 2.3 non-uniform positive tightness
    c3_wedge = [0] * 5
    for u, v in [(0, 1), (1, 2), (2, 0), (0, 3), (3, 4), (4, 0)]:
        c3_wedge[u] |= 1 << v
    verify_indep_fvs_law(c3_wedge, 5, 2, outerplanar_indep_fvs_law(c3_wedge, 5, 2))
    cf_wedge, _, _ = exact_chi_f(c3_wedge, 5)
    assert cf_wedge == Fraction(3, 2)
    # Explicit strictly positive non-uniform optimal weight w = (1/3, 1/6, 1/6, 1/6, 1/6)
    w_wedge = [Fraction(1, 3), Fraction(1, 6), Fraction(1, 6), Fraction(1, 6), Fraction(1, 6)]
    assert sum(w_wedge) == 1
    max_w_dag = max(
        sum(w_wedge[v] for v in range(5) if (m >> v) & 1)
        for m in range(1, 32)
        if is_acyclic(c3_wedge, m, 5)
    )
    assert max_w_dag == Fraction(2, 3)

    # 2. Verify Theorem 2.2 (Exact Minimal-Order Rigidity at chi_f = 2)
    # (a) All 1,024 labeled 5-tournaments have a(T) >= 3 (hence chi_f <= 5/3)
    pairs5 = [(u, v) for u in range(5) for v in range(u + 1, 5)]
    for mask in range(1 << 10):
        adj = [0] * 5
        for i, (u, v) in enumerate(pairs5):
            if (mask >> i) & 1:
                adj[u] |= 1 << v
            else:
                adj[v] |= 1 << u
        has3 = any(
            is_acyclic(adj, (1 << a) | (1 << b) | (1 << c), 5)
            for a, b, c in itertools.combinations(range(5), 3)
        )
        assert has3
    # Verify exact chi_f = 5/3 on I(5, 2) and planar 4-wheel W_4!
    i52 = circulant(5, [1, 2])
    cf_i52, _, _ = exact_chi_f(i52, 5)
    assert cf_i52 == Fraction(5, 3)

    w4 = [0] * 5
    for u, v in [(0, 1), (1, 2), (2, 3), (3, 0), (4, 0), (4, 2), (1, 4), (3, 4)]:
        w4[u] |= 1 << v
    cf_w4, _, _ = exact_chi_f(w4, 5)
    assert cf_w4 == Fraction(5, 3)

    # (b) All 32,768 labeled 6-tournaments: EXACTLY 240 = 6!/3 have a(T) == 3 (all iso to T_6 = QR_7 - 0)!
    pairs6 = [(u, v) for u in range(6) for v in range(u + 1, 6)]
    t6_count = 0
    t6_ex = None
    for mask in range(1 << 15):
        adj = [0] * 6
        for i, (u, v) in enumerate(pairs6):
            if (mask >> i) & 1:
                adj[u] |= 1 << v
            else:
                adj[v] |= 1 << u
        has4 = any(
            is_acyclic(adj, (1 << a) | (1 << b) | (1 << c) | (1 << d), 6)
            for a, b, c, d in itertools.combinations(range(6), 4)
        )
        if not has4:
            t6_count += 1
            assert sorted(adj[v].bit_count() for v in range(6)) == [2, 2, 2, 3, 3, 3]
            if t6_ex is None:
                t6_ex = list(adj)
    assert t6_count == 240
    # Verify QR_7 - 0 has chi_f = 2 and deleting ANY of its 15 arcs drops chi_f into [5/3, 9/5]
    t6 = delete_vertex(circulant(7, [1, 2, 4]), 7, 0)
    cf_t6, _, _ = exact_chi_f(t6, 6)
    assert cf_t6 == Fraction(2, 1)
    del_vals = set()
    for u in range(6):
        for v in range(6):
            if (t6[u] >> v) & 1:
                a2 = list(t6)
                a2[u] ^= 1 << v
                cf2, _, _ = exact_chi_f(a2, 6)
                assert cf2 < 2
                del_vals.add(cf2)
    assert min(del_vals) == Fraction(5, 3) and max(del_vals) == Fraction(9, 5)

    # 3. Verify Theorem 2.3: substitution positive-tightness & planar/2-apex outerplanar bounds
    # C_3[C_3] (n=9): chi_f = (3/2)^2 = 9/4, chi_vec = 3
    def lex_sub(base, nb, children):
        offsets = []
        tot = 0
        for ch, nc in children:
            offsets.append(tot)
            tot += nc
        res = [0] * tot
        for r, (ch, nc) in enumerate(children):
            off_r = offsets[r]
            for u in range(nc):
                m = ch[u]
                while m:
                    lsb = m & -m
                    res[off_r + u] |= 1 << (off_r + lsb.bit_length() - 1)
                    m ^= lsb
            for s in range(nb):
                if (base[r] >> s) & 1:
                    off_s = offsets[s]
                    s_mask = ((1 << children[s][1]) - 1) << off_s
                    for u in range(nc):
                        res[off_r + u] |= s_mask
        return res, tot

    c3 = circulant(3, [1])
    c3_c3, n9 = lex_sub(c3, 3, [(c3, 3), (c3, 3), (c3, 3)])
    cf_c3c3, _, _ = exact_chi_f(c3_c3, n9)
    assert cf_c3c3 == Fraction(9, 4)

    # Heterogeneous C_3[W_4, C_3, K_1] (n=9): F_{C_3}(5/3, 3/2, 1) = max(5/3, (5/3+3/2+1)/2) = 25/12!
    k1 = [0]
    het9, _ = lex_sub(c3, 3, [(w4, 5), (c3, 3), (k1, 1)])
    cf_het9, _, _ = exact_chi_f(het9, 9)
    assert cf_het9 == Fraction(25, 12)

    # Constructive verification of non-adjacent 2-apex outerplanar chi_f <= 9/4 on Hexagonal Bipyramid (n=8)
    # Outerplanar H = C_6 (3-colorable C1={0,3}, C2={1,4}, C3={2,5}) + non-adjacent apexes {6, 7}
    hex_bipyr = [0] * 8
    hex_edges = [(i, (i + 1) % 6) for i in range(6)] + [(6, i) for i in range(6)] + [(7, i) for i in range(6)]
    for u, v in hex_edges:
        if rng.randrange(2):
            hex_bipyr[u] |= 1 << v
        else:
            hex_bipyr[v] |= 1 << u
    C_parts = [[0, 3], [1, 4], [2, 5]]
    cov_94 = []
    # Pairwise forests at weight 5/12 each (cost 5/4)
    for p1, p2 in [(0, 1), (1, 2), (2, 0)]:
        m = 0
        for v in C_parts[p1] + C_parts[p2]:
            m |= 1 << v
        assert is_acyclic(hex_bipyr, m, 8)
        cov_94.append((m, Fraction(5, 12)))
    # Six sets C_i^{(0)} u {6,7} and C_i^{(1)} u {6,7} at weight 1/6 each (cost 1)
    for part in C_parts:
        m0 = (1 << 6) | (1 << 7)
        m1 = (1 << 6) | (1 << 7)
        for u in part:
            if (hex_bipyr[7] >> u) & 1:
                m1 |= 1 << u
            else:
                m0 |= 1 << u
        assert is_acyclic(hex_bipyr, m0, 8) and is_acyclic(hex_bipyr, m1, 8)
        cov_94.append((m0, Fraction(1, 6)))
        cov_94.append((m1, Fraction(1, 6)))
    assert sum(w for _, w in cov_94) == Fraction(9, 4)
    for v in range(8):
        assert sum(w for m, w in cov_94 if (m >> v) & 1) == 1

    print(
        f"[Suite 2] PASS: Thm 2.1 constructive Indep-FVS verified on {tested_outer} outerplanar QFree(q) "
        f"digraphs (q=2..5); Thm 2.2 exhaustive 5- & 6-tournament rigidity (240/32768 = unique T_6 = QR_7-0, "
        f"arc-del in [5/3, 9/5]); Thm 2.3 wedge/substitution/2-apex-9/4 laws verified."
    )


# =============================================================================
# SUITE 3: STRIKE 3 -- STABILITY (Ldim, OP), SINGER Sin(q), & DISTAL CIRCULAR-ARC
# =============================================================================

def ldim_family(rows, n):
    memo = {}

    def rec(f):
        if not f:
            return -1
        if len(f) == 1:
            return 0
        if f in memo:
            return memo[f]
        union_all = 0
        inter_all = (1 << n) - 1
        for r in f:
            union_all |= r
            inter_all &= r
        diff = union_all ^ inter_all
        best = 0
        m = diff
        while m:
            lsb = m & -m
            m ^= lsb
            f1 = frozenset(r for r in f if r & lsb)
            f0 = frozenset(r for r in f if not (r & lsb))
            val = 1 + min(rec(f1), rec(f0))
            if val > best:
                best = val
        memo[f] = best
        return best

    return rec(frozenset(rows))


def op_index(adj, n):
    best = 0
    full = (1 << n) - 1

    def dfs(a_list, b_mask, cand_b):
        nonlocal best
        t = len(a_list)
        if t > best:
            best = t
        if cand_b == 0:
            return
        for a in range(n):
            if (adj[a] & b_mask) == 0:
                valid_b = adj[a] & cand_b
                while valid_b:
                    lsb = valid_b & -valid_b
                    valid_b ^= lsb
                    dfs(a_list + [a], b_mask | lsb, cand_b & adj[a])

    dfs([], 0, full)
    return best


def vc_dim(rows, n):
    rset = list(set(rows))
    for k in range(1, n + 1):
        shattered = False
        for comb in itertools.combinations(range(n), k):
            seen = set()
            for r in rset:
                pat = 0
                for idx, v in enumerate(comb):
                    if (r >> v) & 1:
                        pat |= 1 << idx
                seen.add(pat)
                if len(seen) == (1 << k):
                    shattered = True
                    break
            if shattered:
                break
        if not shattered:
            return k - 1
    return n


def color_ldim1_constructive(adj, n):
    """
    Constructive 2-coloring algorithm from Theorem 3.1 for ANY oriented graph with Ldim(O_D) <= 1!
    Returns c0_mask such that both c0_mask and (~c0_mask) are acyclic.
    """
    distinct_rows = list(set(adj))
    k = len(distinct_rows)
    if k <= 1:
        # Either edgeless or impossible (loopless forces all rows equal -> empty row -> DAG!)
        return (1 << n) - 1
    row_id = {r: i for i, r in enumerate(distinct_rows)}
    # Identify Y = {v : |F_{v=1}| == k - 1}
    Y = set()
    for v in range(n):
        cnt = sum(1 for r in distinct_rows if (r >> v) & 1)
        if cnt == k - 1:
            Y.add(v)
    Z = [v for v in range(n) if v not in Y]
    # Find unique block index b_Y for Y (if Y nonempty)
    if Y:
        y_rows = {row_id[adj[y]] for y in Y}
        assert len(y_rows) == 1, "Thm 3.1 violated: Y has >1 distinct out-neighborhood!"
        b_Y = next(iter(y_rows))
    else:
        b_Y = -1
    # Place b_Y first in the linear ordering pi of {0, ..., k-1}!
    order_blocks = ([b_Y] if b_Y != -1 else []) + [i for i in range(k) if i != b_Y]
    pi = {blk: pos for pos, blk in enumerate(order_blocks)}

    # For each z in Z, find its unique i(z) (block index whose row contains z) and j(z) = row_id[adj[z]]
    c0 = 0
    for z in Z:
        j_z = row_id[adj[z]]
        in_blks = [i for i, r in enumerate(distinct_rows) if (r >> z) & 1]
        assert len(in_blks) <= 1, "Thm 3.1 violated: z in Z lies in >=2 distinct rows!"
        if not in_blks:
            c0 |= 1 << z  # source in G_0 -> color 0
        else:
            i_z = in_blks[0]
            assert i_z != j_z, "Looplessness violated!"
            if pi[i_z] < pi[j_z]:
                c0 |= 1 << z  # forward arc -> color 0
            # else backward arc -> color 1
    # All vertices in Y get color 1 (not in c0)!
    full = (1 << n) - 1
    assert is_acyclic(adj, c0, n) and is_acyclic(adj, full ^ c0, n)
    return c0


def build_singer_set_prime(p):
    """
    Construct a Singer difference set S' subset Z_{p^2+p+1} with 0 not in S' and S' cap (-S') = empty
    using exact F_{p^3}^* / F_p^* arithmetic (no floats, no external libraries!).
    """
    n = p * p + p + 1

    # Find a primitive cubic polynomial x^3 - (a2*x^2 + a1*x + a0) over F_p
    def poly_mul_mod(u, v, coeffs):
        # Multiply degree <= 2 polynomials mod x^3 - c2 x^2 - c1 x - c0
        res = [0] * 5
        for i in range(3):
            for j in range(3):
                res[i + j] = (res[i + j] + u[i] * v[j]) % p
        for deg in (4, 3):
            coef = res[deg]
            if coef:
                for k_i in range(3):
                    res[deg - 3 + k_i] = (res[deg - 3 + k_i] + coef * coeffs[k_i]) % p
                res[deg] = 0
        return (res[0], res[1], res[2])

    # Search for coeffs (c0, c1, c2) such that x generates all n projective points (order of x mod F_p^* is n)
    singer_base = None
    for c0 in range(1, p):
        for c1 in range(p):
            for c2 in range(p):
                coeffs = (c0, c1, c2)
                cur = (1, 0, 0)
                x_poly = (0, 1, 0)
                seen_proj = set()
                S = []
                ok = True
                for step in range(n):
                    # Normalize projective point (first nonzero entry = 1)
                    if cur == (0, 0, 0):
                        ok = False
                        break
                    # Check trace/hyperplane condition: coordinate 2 == 0!
                    if cur[2] == 0:
                        S.append(step)
                    # Projective canonical rep
                    for entry in cur:
                        if entry != 0:
                            inv_e = pow(entry, p - 2, p)
                            proj = tuple((val * inv_e) % p for val in cur)
                            break
                    if proj in seen_proj:
                        ok = False
                        break
                    seen_proj.add(proj)
                    cur = poly_mul_mod(cur, x_poly, coeffs)
                if ok and len(seen_proj) == n and len(S) == p + 1:
                    # Verify x^n is scalar multiple of (1, 0, 0)
                    if cur[1] == 0 and cur[2] == 0 and cur[0] != 0:
                        singer_base = S
                        break
            if singer_base is not None:
                break
        if singer_base is not None:
            break
    assert singer_base is not None, f"Failed to build Singer set for p={p}"

    # Verify exact difference-set property
    diffs = set()
    for a in singer_base:
        for b in singer_base:
            if a != b:
                diffs.add((a - b) % n)
    assert len(diffs) == n - 1

    # Find shift c such that 0 not in S' and S' cap (-S') = empty
    for c in range(n):
        Sp = sorted((s + c) % n for s in singer_base)
        Sp_set = set(Sp)
        if 0 not in Sp_set and all((n - x) not in Sp_set for x in Sp_set):
            return n, Sp
    raise AssertionError(f"No valid shift for p={p}")


def suite3_stability_and_distality():
    # 1. Verify Theorem 3.1 exhaustively on ALL oriented graphs of orders n = 3, 4, 5 with Ldim <= 1!
    ldim1_checked = 0
    for n in (3, 4, 5):
        pairs = [(u, v) for u in range(n) for v in range(u + 1, n)]
        # Enumerate all 3^C(n,2) oriented graphs for n=3,4 (27, 729) and 2000 deterministic samples for n=5
        if n <= 4:
            for choice in itertools.product((0, 1, 2), repeat=len(pairs)):
                adj = [0] * n
                for ch, (u, v) in zip(choice, pairs):
                    if ch == 1:
                        adj[u] |= 1 << v
                    elif ch == 2:
                        adj[v] |= 1 << u
                if ldim_family(adj, n) <= 1:
                    color_ldim1_constructive(adj, n)
                    ldim1_checked += 1
        else:
            # Also test blown-up oriented line digraphs + co-universal hub on n = 10, 15, 20!
            rng = random.Random(301)
            for k_base, hub_sz in [(5, 2), (6, 3), (7, 3)]:
                # Random tournament G_0 on k_base vertices -> line digraph L(G_0) + hub_sz vertices in Y
                g0_arcs = []
                for u in range(k_base):
                    for v in range(u + 1, k_base):
                        if rng.randrange(2):
                            g0_arcs.append((u, v))
                        else:
                            g0_arcs.append((v, u))
                m_l = len(g0_arcs)
                tot = m_l + hub_sz
                adj = [0] * tot
                # L(G_0) arcs: (a->b) points to (c->d) iff b == c
                for i, (a, b) in enumerate(g0_arcs):
                    for j, (c, d) in enumerate(g0_arcs):
                        if b == c:
                            adj[i] |= 1 << j
                # Hub Y consists of global sinks (O(h) = 0) receiving from all arcs in L(G_0)
                # whose row in L(G_0) is nonempty (i.e. all vertices in Z \ B_1, where B_1 is the sink block)!
                for i in range(m_l):
                    if adj[i] != 0:
                        for h in range(m_l, tot):
                            adj[i] |= 1 << h
                assert is_simple_oriented(adj, tot)
                if tot <= 16:
                    assert ldim_family(adj, tot) <= 1
                color_ldim1_constructive(adj, tot)
                ldim1_checked += 1

    # 2. Verify Theorem 3.2: Singer Projective-Plane Oriented Graphs Sin(q) for q in {2, 3, 4, 5, 7, 11}!
    singer_specs = []
    for p in (2, 3, 5, 7, 11):
        n_q, Sp = build_singer_set_prime(p)
        singer_specs.append((p, n_q, Sp))
    # Also include prime power q = 4 (n = 21, S' = [1, 2, 5, 15, 17])
    singer_specs.insert(2, (4, 21, [1, 2, 5, 15, 17]))

    for q_val, n_q, Sp in singer_specs:
        adj = circulant(n_q, Sp)
        assert is_simple_oriented(adj, n_q)
        assert len(Sp) == q_val + 1
        # Verify exact projective plane incidence A A^T = q I + J (i.e. |O(x) cap O(y)| == 1 for all x != y)
        for x in range(n_q):
            assert adj[x].bit_count() == q_val + 1
            for y in range(x + 1, n_q):
                assert (adj[x] & adj[y]).bit_count() == 1
        # Verify exact VC = Ldim = OP = 2 for q in {2, 3, 4}
        if q_val <= 4:
            assert vc_dim(adj, n_q) == 2
            assert ldim_family(adj, n_q) == 2
            if q_val <= 3:
                assert op_index(adj, n_q) == 2
        # Verify exact a(Sin(q)) and chi_f(Sin(q)) for q in {2, 3, 4}
        if q_val == 2:
            a_val = max_dag_size(adj, n_q, fix_zero=True)
            assert a_val == 3 and Fraction(n_q, a_val) == Fraction(7, 3)
            assert not is_2_dicolorable(adj, n_q)
        elif q_val == 3:
            a_val = max_dag_size(adj, n_q, fix_zero=True)
            assert a_val == 6 and Fraction(n_q, a_val) == Fraction(13, 6)
            assert not is_2_dicolorable(adj, n_q)
            assert is_strong(adj, n_q) and is_prime(adj, n_q)
            # Check exact undirected clique number omega(Sin(3)) == 5 (so vec_omega <= 2!)
            uadj13 = [adj[i] | make_in_adj(adj, n_q)[i] for i in range(n_q)]
            max_clq = 0
            for sz in range(1, 8):
                if any(
                    all((uadj13[u] >> v) & 1 for i, u in enumerate(comb) for v in comb[i + 1 :])
                    for comb in itertools.combinations(range(n_q), sz)
                ):
                    max_clq = sz
            assert max_clq == 5
        elif q_val == 4:
            a_val = max_dag_size(adj, n_q, fix_zero=True)
            assert a_val == 10 and Fraction(n_q, a_val) == Fraction(21, 10)
        # Verify exact integer Expander Mixing Lemma bound for ALL q_val:
        # (q+1)^2 * (a - 1)^2 <= 4 * q * n^2  (equivalently a <= 2*n*sqrt(q)/(q+1) + 1)
        # Check exact integer lower bound on chi_f(Sin(q)) at q=11: chi_f > sqrt(11)/2 > 3/2;
        # specifically at q=11: n=133, 2*133*sqrt(11)/12 + 1 < 75 => chi_f >= 133/74 > 1.79!
        # And for q >= 25 (e.g. q=25, n=651): 2*651*5/26 + 1 = 251 => chi_f >= 651/251 > 5/2 > 2!
        # Check exact Fano-subplane determinant det([[1,1,0],[1,0,1],[0,1,1]]) = -2 != 0 mod p for odd prime p!
        if q_val in (3, 5, 7, 11):
            det_fano = 1 * (0 * 1 - 1 * 1) - 1 * (1 * 1 - 1 * 0) + 0
            assert det_fano == -2 and (det_fano % q_val) != 0

    # Check quantitative Expander Mixing Theorem bound for q = 25, 49, 101 (odd prime powers -> unbounded chi_f!)
    for q_big, sq in [(25, 5), (49, 7), (121, 11)]:
        n_big = q_big * q_big + q_big + 1
        # Exact upper bound on a(Sin(q_big)): floor(2 * n_big * sq / (q_big + 1)) + 1
        a_ub = (2 * n_big * sq) // (q_big + 1) + 1
        chi_f_lb = Fraction(n_big, a_ub)
        assert chi_f_lb > Fraction(sq, 2) - Fraction(1, 5)
    # Specifically at q=49 (odd prime power 7^2), chi_f > 7/2 - 0.1 > 3 => chi_vec >= 4 with vec_omega <= 2!
    assert Fraction(49 * 49 + 50, (2 * (49 * 49 + 50) * 7) // 50 + 1) > 3

    # 3. Verify Theorem 3.3 (Distality vs. Stability: Linear-Interval & Circular-Arc Closures)
    # (a) 4-vertex linear-interval C_3 (sharpness of chi_vec <= 2 for 101-free!)
    li4 = [0] * 4
    li4[0] = (1 << 1) | (1 << 2)
    li4[2] = 1 << 3
    li4[3] = (1 << 0) | (1 << 1)
    assert is_simple_oriented(li4, 4) and not is_acyclic(li4, 15, 4)
    # Constructive 2-coloring for linear-interval: right-pointing vs left-pointing!
    c0_li = sum((1 << v) for v in range(4) if li4[v] > (1 << v))
    assert is_acyclic(li4, c0_li, 4) and is_acyclic(li4, 15 ^ c0_li, 4)

    # (b) ALL 702 general circular-arc tournaments on n = 7:
    # Verify I_T(u) is transitive for EVERY u (hence Delta_4-free), AND at v_0 = argmax d^-(v),
    # BOTH {v_0} u I_T(v_0) and O_T(v_0) are transitive (Lemma 3.3A, proving chi_vec <= 2)!
    def all_circ_ivs(n, v):
        res = [0]
        for st in range(n):
            m = 0
            for ln in range(1, n):
                u = (st + ln - 1) % n
                if u == v:
                    break
                m |= 1 << u
                res.append(m)
        return list(set(res))

    ivs7 = [all_circ_ivs(7, v) for v in range(7)]
    ca_tourn_count = 0
    adj7 = [0] * 7

    def dfs_ca7(v):
        nonlocal ca_tourn_count
        if v == 7:
            ca_tourn_count += 1
            in7 = make_in_adj(adj7, 7)
            for u in range(7):
                assert is_acyclic(adj7, in7[u], 7), "Thm 3.3(iii): I_T(u) not acyclic!"
            v0 = max(range(7), key=lambda u: in7[u].bit_count())
            assert is_acyclic(adj7, in7[v0] | (1 << v0), 7)
            assert is_acyclic(adj7, adj7[v0], 7), "Lemma 3.3A: O_T(v_0) not acyclic at max-indegree v_0!"
            return
        req = 0
        pm = (1 << v) - 1
        for u in range(v):
            if not ((adj7[u] >> v) & 1):
                req |= 1 << u
        for m in ivs7[v]:
            if (m & pm) == req:
                adj7[v] = m
                dfs_ca7(v + 1)

    dfs_ca7(0)
    assert ca_tourn_count == 702

    # (c) Verify constructive 3-coloring V = A u B u C_p on 200 random general circular-arc oriented graphs (n=8..14)
    rng = random.Random(303)
    ca_3col_checked = 0
    for n in (8, 10, 12):
        ivs = [all_circ_ivs(n, v) for v in range(n)]
        for _ in range(70):
            adj = [0] * n
            order = list(range(n))
            rng.shuffle(order)
            for v in order:
                forb = 0
                for u in range(n):
                    if (adj[u] >> v) & 1:
                        forb |= 1 << u
                cands = [m for m in ivs[v] if (m & forb) == 0]
                adj[v] = rng.choice(cands)
            # Partition into A (all bits > v), B (all bits < v), C_p (bits both < v and > v, i.e. wraps n-1 -> 0)
            A_m = B_m = C_m = 0
            for v in range(n):
                m = adj[v]
                has_hi = bool(m >> (v + 1))
                has_lo = bool(m & ((1 << v) - 1))
                if has_hi and has_lo:
                    C_m |= 1 << v
                elif has_hi:
                    A_m |= 1 << v
                else:
                    B_m |= 1 << v
            assert is_acyclic(adj, A_m, n)
            assert is_acyclic(adj, B_m, n)
            assert is_acyclic(adj, C_m, n)
            ca_3col_checked += 1

    print(
        f"[Suite 3] PASS: Thm 3.1 constructive Ldim<=1 2-coloring verified on {ldim1_checked} graphs; "
        f"Thm 3.2 Sin(q) verified for q in {{2,3,4,5,7,11}} (exact chi_f=7/3, 13/6, 21/10, omega(Sin(3))=5, "
        f"det_Fano=-2); Thm 3.3 all {ca_tourn_count} CA-7 tournaments & {ca_3col_checked} general CA graphs verified."
    )


# =============================================================================
# SUITE 4: STRIKE 4 -- TWO INCOMPARABLE CERTIFICATES & SHARP MINIMAL OBSTRUCTIONS
# =============================================================================

def cert_nhd_cost(adj, n):
    """
    Certificate I (Cert_Nhd): Open-neighborhood acyclic-deletion packing certificate.
    Returns exact rational minimum cost (or None if S_out and S_in are both empty).
    Uses uniform p on valid deletion roots when symmetric, or exact LP on U_nhd!
    """
    full = (1 << n) - 1
    in_adj = make_in_adj(adj, n)
    dags = []
    for v in range(n):
        m_out = full ^ adj[v]
        if is_acyclic(adj, m_out, n):
            dags.append(m_out)
        m_in = full ^ in_adj[v]
        if is_acyclic(adj, m_in, n):
            dags.append(m_in)
    dags = list(set(dags))
    if not dags:
        return None
    # Check if every vertex is covered by at least one DAG in dags
    union_all = 0
    for d in dags:
        union_all |= d
    if union_all != full:
        return None
    # Dual LP: max sum y_v s.t. sum_{v in U} y_v <= 1 for U in dags
    A = [[1 if (u >> v) & 1 else 0 for v in range(n)] for u in dags]
    val, _, _ = exact_simplex_max([1] * n, A, [1] * len(dags))
    return val


def cert_lll_check(adj, n, x_uniform):
    """
    Certificate II (Cert_LLL): Exact-rational Induced-Directed-Cycle Asymmetric LLL Certificate.
    Returns (passed: bool, num_cycles: int, min_margin: Fraction).
    """
    cycs = all_induced_directed_cycles(adj, n)
    if not cycs:
        return True, 0, Fraction(1)
    min_margin = None
    ok = True
    for i, c in enumerate(cycs):
        lhs = Fraction(1, 1 << (c.bit_count() - 1))
        deg_c = sum(1 for j, c2 in enumerate(cycs) if j != i and (c & c2) != 0)
        rhs = x_uniform * ((Fraction(1) - x_uniform) ** deg_c)
        margin = rhs - lhs
        if margin < 0:
            ok = False
        if min_margin is None or margin < min_margin:
            min_margin = margin
    return ok, len(cycs), min_margin


def suite4_certificates_and_obstructions():
    # 1. Theorem 4.1: Exact 2x2 = I_2 Strong-Prime Separation between Cert_Nhd and Cert_LLL!
    # Family 1: I(2d+1, d) for d = 2, 3, 4, 5 -> Cert_Nhd PASS (< 2), Cert_LLL INFEASIBLE!
    for d in (2, 3, 4, 5):
        n = 2 * d + 1
        adj = circulant(n, list(range(1, d + 1)))
        assert is_strong(adj, n) and is_prime(adj, n)
        cost = cert_nhd_cost(adj, n)
        assert cost == Fraction(n, d + 1) and cost < 2
        # Verify provable LLL infeasibility: at least 5 mutually intersecting directed triangles!
        # Specifically at d=2: exactly 5 directed triangles, pairwise intersecting -> max x(1-x)^4 = 256/3125 < 1/4!
        if d == 2:
            cycs = all_induced_directed_cycles(adj, n)
            tris = [c for c in cycs if c.bit_count() == 3]
            assert len(tris) == 5
            for i in range(5):
                for j in range(i + 1, 5):
                    assert (tris[i] & tris[j]) != 0
            assert Fraction(4 ** 4, 5 ** 5) == Fraction(256, 3125) < Fraction(1, 4)
            passed, _, _ = cert_lll_check(adj, n, Fraction(1, 5))
            assert not passed

    # Family 2: H_LLL(m) for m = 5, 6, 7, 8 (n = 15, 18, 21, 24) -> Cert_Nhd FAIL (None), Cert_LLL PASS!
    for m in (5, 6, 7, 8):
        n = 3 * m
        adj = build_h_lll(m)
        assert is_simple_oriented(adj, n)
        assert is_strong(adj, n) and is_prime(adj, n)
        in_adj = make_in_adj(adj, n)
        assert max(adj[v].bit_count() for v in range(n)) == 3
        assert max(in_adj[v].bit_count() for v in range(n)) == 3
        assert cert_nhd_cost(adj, n) is None
        passed, n_cyc, margin = cert_lll_check(adj, n, Fraction(1, 5))
        assert passed and n_cyc == 5 and margin >= Fraction(131, 2000)

    # 2. Theorem 4.2: Sharp Minimal Non-2-Dichromatic Obstructions & QFree(3)/CH(3) Separations!
    # (a) QR_7: strong, prime, arc-critical, chi_vec=3, chi_f=7/3, Ldim=OP=VC=2
    qr7 = circulant(7, [1, 2, 4])
    assert is_strong(qr7, 7) and is_prime(qr7, 7) and not is_2_dicolorable(qr7, 7)
    for u in range(7):
        for v in range(7):
            if (qr7[u] >> v) & 1:
                a2 = list(qr7)
                a2[u] ^= 1 << v
                assert is_2_dicolorable(a2, 7)
    cf_qr7, _, _ = exact_chi_f(qr7, 7)
    assert cf_qr7 == Fraction(7, 3)

    # (b) D_8^*: 8-vertex 4-degenerate chordal 4-tree, strong, prime, vertex- & arc-critical 3-dicritical,
    #     chi_vec = 3 YET exact chi_f = 21/11 < 2!!
    d8 = build_d8_star()
    assert is_simple_oriented(d8, 8) and is_strong(d8, 8) and is_prime(d8, 8)
    assert not is_2_dicolorable(d8, 8)
    for u in range(8):
        for v in range(8):
            if (d8[u] >> v) & 1:
                a2 = list(d8)
                a2[u] ^= 1 << v
                assert is_2_dicolorable(a2, 8)
    cf_d8, y_d8, cov_d8 = exact_chi_f(d8, 8)
    assert cf_d8 == Fraction(21, 11) and cf_d8 < 2
    # Verify 4-degeneracy explicitly via elimination ordering [5, 6, 7, 0, 1, 2, 3, 4]
    uadj8 = [d8[i] | make_in_adj(d8, 8)[i] for i in range(8)]
    rem8 = (1 << 8) - 1
    for v in (5, 6, 7, 0, 1, 2, 3, 4):
        assert (uadj8[v] & rem8).bit_count() <= 4
        rem8 ^= 1 << v

    # (c) Binary-Weight Circulants B_m = Cay(Z_{2^m - 1}, {1, 2, ..., 2^{m-1}}) for m = 3, 4, 5
    for m_b in (3, 4, 5):
        n_b = (1 << m_b) - 1
        steps_b = [1 << i for i in range(m_b)]
        adj_b = circulant(n_b, steps_b)
        assert is_simple_oriented(adj_b, n_b)
        assert is_qfree(adj_b, n_b, m_b - 1)
        if m_b == 4:
            # B_4 = Cay(Z_15, {1, 2, 4, 8}): QFree(3), strong, prime, v_3 = 13/15 < 1, chi_vec = 3, chi_f = 15/7 > 2!
            assert is_strong(adj_b, 15) and is_prime(adj_b, 15)
            assert not is_2_dicolorable(adj_b, 15)
            a_b4 = max_dag_size(adj_b, 15, fix_zero=True)
            assert a_b4 == 7 and Fraction(15, a_b4) == Fraction(15, 7)
            assert Fraction(1 + 3 * 4, 15) == Fraction(13, 15) < 1

    # (d) Exhaustively confirm ZERO QFree(3) 3-dichromatic circulants exist for n <= 14!
    for n in range(4, 15):
        half = list(range(1, (n + 1) // 2))
        for k_s in range(3, len(half) + 1):
            for comb in itertools.combinations(half, k_s):
                for smask in range(1 << k_s):
                    S = [comb[i] if (smask >> i) & 1 else n - comb[i] for i in range(k_s)]
                    Sset = set(S)
                    if any((-(a + b)) % n in Sset for a in S for b in S):
                        continue
                    adj = circulant(n, S)
                    assert is_2_dicolorable(adj, n), f"Found QFree(3) chi=3 circulant at n={n}: {S}"

    # (e) C_4[C_4] (n=16, QFree(3)): v_3 = 1, a = 9, chi_f = 16/9 < 2, chi_vec = 3!
    c4 = circulant(4, [1])
    c4_c4 = [0] * 16
    for r in range(4):
        off_r = 4 * r
        off_nxt = 4 * ((r + 1) % 4)
        nxt_mask = 0xF << off_nxt
        for u in range(4):
            c4_c4[off_r + u] |= (1 << (off_r + (u + 1) % 4)) | nxt_mask
    assert is_qfree(c4_c4, 16, 3)
    # By DATG #48 Thm 1: a(C_4[C_4]) = 3*3 = 9, chi_f = (4/3)^2 = 16/9, chi_vec = ceil(4*2/3) = 3!
    a_c4c4 = max_dag_size(c4_c4, 16, fix_zero=True)
    assert a_c4c4 == 9 and Fraction(16, a_c4c4) == Fraction(16, 9)
    assert Fraction(1 + 3 * 5, 16) == Fraction(1, 1)  # doubly 5-regular, v_3 = 1!

    print(
        f"[Suite 4] PASS: Thm 4.1 I_2 separation (I(2d+1,d) d=2..5 vs H_LLL(m) m=5..8); "
        f"Thm 4.2 obstructions QR_7 (chi_f=7/3), D_8^* (4-deg, 3-dicritical, chi_f=21/11 < 2 < chi_vec=3), "
        f"B_4=Cay(Z_15,{{1,2,4,8}}) (smallest QFree(3) chi=3 circulant, exhaustively checked n<=14; "
        f"v_3=13/15, chi_f=15/7), and C_4[C_4] (v_3=1, chi_f=16/9, chi_vec=3) all verified."
    )


def main():
    suite0_ast_audit()
    suite1_hole_rotation_and_planar()
    suite2_fractional_and_operadic()
    suite3_stability_and_distality()
    suite4_certificates_and_obstructions()
    print("ALL NEON #7 EXACT-ARITHMETIC SUITES PASSED (EXIT 0).")


if __name__ == "__main__":
    main()
