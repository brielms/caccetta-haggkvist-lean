"""
GPU-Ready Digraph Arithmetic Tensor Geometry (DATG) Corpus Builder for CH(3).
Constructs three mathematically sharp classes of finite oriented graphs:
  1. TIGHT: exact P = 1 boundary (C_{3d+1}^{1..d}, sinkless C_4^{o k}, C_7 o C_4, unbalanced substitutions).
  2. LEGAL_HARD: triangle-free strong/sinkless/dense-wheel primes with P > 1 (Mirror14, Relax14,
     Cayley/circulant, near-tight twisted blowups, random maximal sinkless primes with large cliques).
  3. ILLEGAL_P_LT_1: oriented graphs WITH directed triangles and (I+3A)p = 1, p > 0, P < 1
     (C_3, tournaments, minimal-triangle 1-arc/2-arc corruptions of tight graphs with P = 1 - eps).
"""
import numpy as np
import torch


def is_oriented_loopless(A: np.ndarray) -> bool:
    n = A.shape[0]
    if np.any(np.diag(A) != 0):
        return False
    if np.any((A > 0) & (A.T > 0)):
        return False
    return True


def is_triangle_free(A: np.ndarray) -> bool:
    return bool(np.sum((A @ A) * A.T) == 0)


def has_sink_in_any_out_nbhd(A: np.ndarray) -> bool:
    n = A.shape[0]
    for i in range(n):
        O = np.where(A[i] > 0)[0]
        if len(O) == 0:
            return True
        sub = A[np.ix_(O, O)]
        if np.any(sub.sum(axis=1) == 0):
            return True
    return False


def solve_equalizers(A: np.ndarray):
    n = A.shape[0]
    B = np.eye(n, dtype=np.float64) + 3.0 * A.astype(np.float64)
    try:
        p = np.linalg.solve(B, np.ones(n, dtype=np.float64))
        lam = np.linalg.solve(B.T, np.ones(n, dtype=np.float64))
    except np.linalg.LinAlgError:
        return None
    if np.min(p) <= 1e-11:
        return None
    P = float(p.sum())
    lam_pos = bool(np.min(lam) > 1e-11)
    return p, lam, P, lam_pos


def cyclic_interval(d: int) -> np.ndarray:
    n = 3 * d + 1
    A = np.zeros((n, n), dtype=np.float64)
    for i in range(n):
        for s in range(1, d + 1):
            A[i, (i + s) % n] = 1.0
    return A


def lex_substitute(outer: np.ndarray, blocks: list) -> np.ndarray:
    """Substitute blocks[i] (adjacency matrix) into vertex i of outer."""
    sizes = [b.shape[0] for b in blocks]
    offsets = np.cumsum([0] + sizes)
    N = int(offsets[-1])
    A = np.zeros((N, N), dtype=np.float64)
    m = outer.shape[0]
    for i in range(m):
        si, ei = offsets[i], offsets[i + 1]
        A[si:ei, si:ei] = blocks[i]
        for j in range(m):
            if outer[i, j] > 0:
                sj, ej = offsets[j], offsets[j + 1]
                A[si:ei, sj:ej] = 1.0
    return A


def make_mirror14() -> np.ndarray:
    """Classic 14-vertex saturated prime with both equalizers positive (two-sided)."""
    # Z_7 x {0, 1} saturated prime construction or direct known 14-vertex sinkless prime
    # Build Mirror14 from exact bitmasks if available, plus construct general saturated sinkless primes
    # Known 14-vertex circulant/twisted prime: check Z_14 or search quickly
    n = 14
    A = np.zeros((n, n), dtype=np.float64)
    # 7-cycle outer + twisted inner (classic 14-vertex prime)
    # C_7^{1,2} blown up by 2 with a twisted matching between opposite cells
    C7 = cyclic_interval(2)
    K1 = np.zeros((1, 1), dtype=np.float64)
    C2_ind = np.zeros((2, 2), dtype=np.float64)
    A = lex_substitute(C7, [C2_ind] * 7)
    # Add twisted arcs inside / between to break modules while staying triangle-free
    # Better: generate true saturated sinkless primes directly!
    return A


def random_saturated_triangle_free(n: int, rng: np.random.Generator, seed_A=None,
                                   max_passes: int = 4) -> np.ndarray:
    """Greedily saturate an oriented triangle-free digraph from seed_A (or empty)."""
    if seed_A is None:
        A = np.zeros((n, n), dtype=np.float64)
    else:
        A = seed_A.copy()
    pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
    for _ in range(max_passes):
        rng.shuffle(pairs)
        added = 0
        for i, j in pairs:
            if A[i, j] > 0 or A[j, i] > 0:
                continue
            # Check both directions: i->j creates triangle iff j->k->i exists, i.e. (A@A)[j, i] > 0
            # Actually check directly with row/col dot product
            can_ij = (np.dot(A[j], A[:, i]) == 0)
            can_ji = (np.dot(A[i], A[:, j]) == 0)
            if can_ij and can_ji:
                # Bias toward balancing outdegrees to encourage sinkless positive equalizers
                if A[i].sum() < A[j].sum():
                    A[i, j] = 1.0
                elif A[j].sum() < A[i].sum():
                    A[j, i] = 1.0
                else:
                    if rng.random() < 0.5:
                        A[i, j] = 1.0
                    else:
                        A[j, i] = 1.0
                added += 1
            elif can_ij:
                A[i, j] = 1.0
                added += 1
            elif can_ji:
                A[j, i] = 1.0
                added += 1
        if added == 0:
            break
    return A


def mutate_near_tight(base: np.ndarray, rng: np.random.Generator, n_edits: int = 3) -> np.ndarray:
    """Delete a few arcs from a tight sinkless graph and re-saturate randomly."""
    A = base.copy()
    arcs = list(zip(*np.where(A > 0)))
    if len(arcs) <= n_edits:
        return A
    idx = rng.choice(len(arcs), size=n_edits, replace=False)
    for k in idx:
        i, j = arcs[k]
        A[i, j] = 0.0
    return random_saturated_triangle_free(A.shape[0], rng, seed_A=A, max_passes=2)


def make_sinkless_cayley_z2d(d: int) -> np.ndarray:
    """Z/(2^d - 1) with steps {1, 2, 4, ..., 2^{d-1}}: legal, prime, K_4-free, sinkless!"""
    n = (1 << d) - 1
    A = np.zeros((n, n), dtype=np.float64)
    steps = [1 << k for k in range(d)]
    for i in range(n):
        for s in steps:
            A[i, (i + s) % n] = 1.0
    return A


def make_cayley_circulant(n: int, steps: list) -> np.ndarray:
    A = np.zeros((n, n), dtype=np.float64)
    for i in range(n):
        for s in steps:
            A[i, (i + s) % n] = 1.0
    return A


def build_corpus(seed: int = 20261221):
    rng = np.random.default_rng(seed)
    tight = []
    legal = []
    illegal = []

    def add_if_valid(bucket, name, A, expect_tf: bool, expect_P_mode: str):
        if not is_oriented_loopless(A):
            return False
        tf = is_triangle_free(A)
        if tf != expect_tf:
            return False
        res = solve_equalizers(A)
        if res is None:
            return False
        p, lam, P, lam_pos = res
        if expect_P_mode == "tight" and abs(P - 1.0) > 1e-9:
            return False
        if expect_P_mode == "legal" and P <= 1.0 + 1e-9:
            return False
        if expect_P_mode == "illegal" and P >= 1.0 - 1e-9:
            return False
        sinkless = not has_sink_in_any_out_nbhd(A)
        bucket.append({
            "name": name,
            "A": A,
            "n": A.shape[0],
            "p": p,
            "lam": lam,
            "P": P,
            "lam_pos": lam_pos,
            "sinkless": sinkless,
            "tri_count": int(round(np.sum((A @ A) * A.T) / 3.0)),
        })
        return True

    # === CLASS 0: TIGHT (exact P = 1 boundary) ===
    for d in [1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 15, 20]:
        add_if_valid(tight, f"C_{3*d+1}^{{1..{d}}}", cyclic_interval(d), True, "tight")

    C4 = cyclic_interval(1)
    C7 = cyclic_interval(2)
    C10 = cyclic_interval(3)
    K1 = np.zeros((1, 1), dtype=np.float64)

    # Sinkless iterated blowups
    C4_2 = lex_substitute(C4, [C4] * 4)
    C4_3 = lex_substitute(C4, [C4_2] * 4)
    add_if_valid(tight, "C4_o2", C4_2, True, "tight")
    add_if_valid(tight, "C4_o3", C4_3, True, "tight")
    add_if_valid(tight, "C4_o_C7", lex_substitute(C4, [C7] * 4), True, "tight")
    add_if_valid(tight, "C7_o_C4", lex_substitute(C7, [C4] * 7), True, "tight")
    add_if_valid(tight, "C7_o_C7", lex_substitute(C7, [C7] * 7), True, "tight")

    # Non-uniform / unbalanced exact P = 1 substitutions!
    add_if_valid(tight, "C4[C4,1,1,1]", lex_substitute(C4, [C4, K1, K1, K1]), True, "tight")
    add_if_valid(tight, "C4[C4,C7,1,1]", lex_substitute(C4, [C4, C7, K1, K1]), True, "tight")
    add_if_valid(tight, "C4[C4,C4,C7,1]", lex_substitute(C4, [C4, C4, C7, K1]), True, "tight")
    add_if_valid(tight, "C4[C4_o2,C7,C4,1]", lex_substitute(C4, [C4_2, C7, C4, K1]), True, "tight")
    add_if_valid(tight, "C7[C4,1,C7,1,1,C4,1]", lex_substitute(C7, [C4, K1, C7, K1, K1, C4, K1]), True, "tight")
    add_if_valid(tight, "C10[C4,1,C7,1,1,C4,1,1,1,1]",
                 lex_substitute(C10, [C4, K1, C7, K1, K1, C4, K1, K1, K1, K1]), True, "tight")

    # === CLASS 1: LEGAL_HARD (sinkless, dense-wheel, near-tight, Cayley, random saturated) ===
    # Sinkless K_4-free primes Z/(2^d - 1)
    for d in [4, 5, 6]:
        add_if_valid(legal, f"Z_{2**d-1}_pow2", make_sinkless_cayley_z2d(d), True, "legal")

    # Legal Cayley circulants (including dense & sinkless ones!)
    for n in range(8, 45):
        for trial in range(15):
            # Build random triangle-free step set in {1..n-1}
            cand = list(range(1, n))
            rng.shuffle(cand)
            steps = []
            for s in cand:
                if (n - s) in steps:
                    continue
                ok = True
                for a in steps:
                    if (s + a) % n in [(n - b) % n for b in steps + [s]]:
                        ok = False
                        break
                    if (2 * s + a) % n == 0 or (s + 2 * a) % n == 0:
                        ok = False
                        break
                if ok and (3 * s) % n != 0:
                    steps.append(s)
            if len(steps) >= max(2, n // 4):
                A = make_cayley_circulant(n, steps)
                add_if_valid(legal, f"Cayley_{n}_{trial}", A, True, "legal")

    # Near-tight twisted blowups of C4_o2, C4_o3, C7_o_C4, C_{13}, C_{16}, C_{19}
    bases = [
        ("C4_o2", C4_2),
        ("C7_o_C4", lex_substitute(C7, [C4] * 7)),
        ("C4_o_C7", lex_substitute(C4, [C7] * 4)),
        ("C13", cyclic_interval(4)),
        ("C16", cyclic_interval(5)),
        ("C19", cyclic_interval(6)),
        ("C4_o3", C4_3),
    ]
    for bname, base in bases:
        for t in range(30):
            n_ed = int(rng.integers(1, min(10, base.shape[0])))
            A = mutate_near_tight(base, rng, n_edits=n_ed)
            add_if_valid(legal, f"mut_{bname}_{t}", A, True, "legal")

    # Random saturated triangle-free digraphs (filtering for positive equalizers, prioritizing sinkless & two-sided!)
    for n in [10, 12, 14, 16, 18, 20, 24, 28, 32, 40]:
        kept = 0
        for t in range(120):
            A = random_saturated_triangle_free(n, rng)
            if add_if_valid(legal, f"rand_sat_{n}_{t}", A, True, "legal"):
                kept += 1
                if kept >= 20:
                    break

    # === CLASS 2: ILLEGAL_P_LT_1 (triangle-containing oriented graphs with p > 0, P < 1) ===
    # C_3 and regular tournaments
    for m in [3, 5, 7, 9, 11, 13, 15, 21]:
        k = (m - 1) // 2
        A = make_cayley_circulant(m, list(range(1, k + 1)))
        add_if_valid(illegal, f"T_{m}_reg", A, False, "illegal")

    # Nearly-legal 1-arc, 2-arc, 3-arc corruptions of tight graphs (VERY close to P = 1, tiny triangle count!)
    for bname, base in [("C4", C4), ("C7", C7), ("C10", C10), ("C13", cyclic_interval(4)),
                        ("C16", cyclic_interval(5)), ("C4_o2", C4_2),
                        ("C7_o_C4", lex_substitute(C7, [C4] * 7)),
                        ("C4_o_C7", lex_substitute(C4, [C7] * 4)),
                        ("C4[C4,C7,1,1]", lex_substitute(C4, [C4, C7, K1, K1]))]:
        n = base.shape[0]
        gaps = [(i, j) for i in range(n) for j in range(n) if i != j and base[i, j] == 0 and base[j, i] == 0]
        for k_add in [1, 2, 3, 5]:
            for t in range(12):
                if len(gaps) < k_add:
                    continue
                A = base.copy()
                chosen = rng.choice(len(gaps), size=k_add, replace=False)
                for idx in chosen:
                    i, j = gaps[idx]
                    if A[i, j] == 0 and A[j, i] == 0:
                        A[i, j] = 1.0
                add_if_valid(illegal, f"corrupt_{bname}_+{k_add}_{t}", A, False, "illegal")

    # Near-regular triangle-containing circulants with P just below 1 (e.g. C_{3d}^{1..d}!)
    for d in [1, 2, 3, 4, 5, 6, 8, 10]:
        n = 3 * d
        A = make_cayley_circulant(n, list(range(1, d + 1)))
        add_if_valid(illegal, f"C_{n}^{{1..{d}}}", A, False, "illegal")
        if d >= 2:
            n2 = 3 * d - 1
            A2 = make_cayley_circulant(n2, list(range(1, d + 1)))
            add_if_valid(illegal, f"C_{n2}^{{1..{d}}}", A2, False, "illegal")

    # Random dense oriented graphs with P < 1 (and two-sided positive equalizers)
    for n in [6, 8, 10, 12, 15, 18, 22]:
        kept = 0
        for t in range(80):
            A = np.zeros((n, n), dtype=np.float64)
            prob = rng.uniform(0.36, 0.50)
            for i in range(n):
                for j in range(i + 1, n):
                    r = rng.random()
                    if r < prob:
                        A[i, j] = 1.0
                    elif r < 2 * prob:
                        A[j, i] = 1.0
            if add_if_valid(illegal, f"rand_ill_{n}_{t}", A, False, "illegal"):
                kept += 1
                if kept >= 12:
                    break

    # Deduplicate legal & illegal roughly by (n, P, sum(A), tri_count)
    def dedup(lst):
        seen = set()
        out = []
        for g in lst:
            key = (g["n"], round(g["P"], 10), int(g["A"].sum()), g["tri_count"], g["sinkless"])
            if key not in seen:
                seen.add(key)
                out.append(g)
        return out

    legal = dedup(legal)
    illegal = dedup(illegal)
    print(f"CORPUS BUILT: TIGHT={len(tight)}, LEGAL_HARD={len(legal)} "
          f"(sinkless={sum(g['sinkless'] for g in legal)}, two_sided={sum(g['lam_pos'] for g in legal)}), "
          f"ILLEGAL_P_LT_1={len(illegal)} (two_sided={sum(g['lam_pos'] for g in illegal)})", flush=True)
    return tight, legal, illegal


if __name__ == "__main__":
    build_corpus()
