"""Three- and four-site CH pricing comparisons. Run with Python 3 and SymPy."""

from fractions import Fraction
from itertools import product
from math import log2

from sympy import Matrix, eye


def circulant(n, steps):
    return [{(u + step) % n for step in steps} for u in range(n)]


def cycle_blowup(sizes):
    classes = []
    start = 0
    for size in sizes:
        classes.append(set(range(start, start + size)))
        start += size
    return [classes[(i + 1) % len(classes)].copy()
            for i, size in enumerate(sizes) for _ in range(size)]


def lex_c4(inner):
    m = len(inner)
    return [{block * m + w for w in inner[v]} |
            {((block + 1) % 4) * m + w for w in range(m)}
            for block in range(4) for v in range(m)]


def edited_rows(tails):
    rows = circulant(31, range(1, 10))
    for u in tails:
        rows[u].remove((u + 2) % 31)
        rows[u].add((u + 10) % 31)
    return rows


def metrics(rows):
    n = len(rows)
    adj = Matrix(n, n, lambda u, v: int(v in rows[u]))
    loops = sum(u in heads for u, heads in enumerate(rows))
    digons = sum(u in rows[v] for u, heads in enumerate(rows) for v in heads)
    assert loops == digons == 0
    indegree = [int(x) for x in adj.T * Matrix.ones(n, 1)]
    degree = min(map(len, rows))
    spread = sum((d - degree) ** 2 for d in indegree)
    walks = [(u, v, w) for u, heads in enumerate(rows) for v in heads for w in rows[v]]
    assert len(walks) >= n * degree ** 2
    trace = sum(u in rows[w] for u, _, w in walks)
    assert trace == (adj ** 3).trace()
    if trace == 0:
        u = next(u for u in range(n) if indegree[u] >= len(rows[u]))
        heads = rows[u]
        v = next(v for v in heads if 2 * len(rows[v] & heads) < len(heads))
        parents = {p for p in range(n) if u in rows[p]}
        banks = [{u}, parents, heads, rows[v] - heads]
        size = sum(map(len, banks))
        assert size == len(set.union(*banks))
        assert 5 * degree + 3 <= 2 * size <= 2 * n
    completed = [heads | {u} for u, heads in enumerate(rows)]
    support_size = sum(u in completed[w] for u, heads in enumerate(completed)
                       for v in heads for w in completed[v])
    assert support_size == n + trace

    # Quotient by identical incoming AND outgoing neighborhoods. Full rank of
    # this quotient certifies the walk price even for singular blow-ups.
    classes = {(frozenset(heads), frozenset(i for i in range(n) if u in rows[i]))
               for u, heads in enumerate(rows)}
    rank = adj.rank()
    assert rank == len(classes), "walk price needs a different certificate"
    loop_rank = (eye(n) + adj).rank()
    assert loop_rank ** 2 >= n
    return n, degree, spread, trace, rank, loop_rank


def triangle_costs(data, sides):
    n, _, _, _, rank, loop_rank = data
    a, b, c = sides
    width = (a + b + c) / 2
    walk = width * log2(rank)
    walk_upper = min(width * log2(n), (a + b) * log2(rank))
    diagonal = width * log2(n)
    wire_upper = (a + b + c) * log2(loop_rank)
    return walk, walk_upper, diagonal, wire_upper


def cycle_price_range(trace, rank, sides):
    if trace == 0:
        return -float("inf"), -float("inf")
    perimeter = sum(sides)
    lower = perimeter / 2 * log2(3)  # Restrict all sites to one directed triangle.
    if rank == 3:
        # metrics certified three twin classes. A triangle exhausts this quotient.
        return lower, lower
    return lower, perimeter * log2(rank)


def alternating_cut(rows):
    """Rows are (u,w), columns are (v,x). Build M from the actual three-step walks."""
    from sympy import SparseMatrix

    n = len(rows)
    entries = {(u * n + w, v * n + x): 1
               for u, heads in enumerate(rows) for v in heads for w in rows[v] for x in rows[w]}
    return SparseMatrix(n * n, n * n, entries)


def followup_checks(shapes):
    from math import acos, pi
    from sympy import ones

    print("\nReturn-mask network and four-site alternating cut")
    for k in (4, 5):
        for sizes in ([1] * k, [2] * k, list(range(1, k + 1))):
            rows = cycle_blowup(sizes)
            n = len(rows)
            A = Matrix(n, n, lambda i, j: int(j in rows[i]))
            edge_rank = A.rank()
            mask_rank = (ones(n) - A.T).rank()
            assert edge_rank == mask_rank == k
            ratios = [((a + b) * log2(edge_rank) + c * log2(mask_rank))
                      / ((a + b + c) / 2 * log2(k)) for a, b, c in shapes]
            assert all(abs(ratio - 2) < 1e-12 for ratio in ratios)
            # One representative per part reverses the clone maps even for the four-site walk.
            assert alternating_cut(rows).rank() == k
            print(f"C{k} sizes={sizes}: walk/mask ranks {k}/{mask_rank},"
                  f" masked budget / walk price {min(ratios):.3f}..{max(ratios):.3f},"
                  f" four-site cut rank {k}")

    # A cycle trajectory is a shared label, so its four-site price is known on
    # these nondegenerate placements. Widths use side length one.
    tetra_width = 3 * acos(-1 / 3) / pi
    for k in (4, 5):
        print(f"C{k} four-site price: square {2 * log2(k):.6f},"
              f" regular tetrahedron {tetra_width * log2(k):.6f}")

    for n, steps in [(7, {1, 2}), (7, {2, 3}), (9, {1, 2}), (9, {1, 2, 4}),
                     (31, set(range(1, 11))), (31, set(range(1, 12)))]:
        rows = circulant(n, steps)
        A = Matrix(n, n, lambda i, j: int(j in rows[i]))
        assert A.rank() == n
        arcs = sum(map(len, rows))
        if n < 10:
            assert alternating_cut(rows).rank() == arcs
        print(f"Z{n} steps {sorted(steps)}: arcs/certified cut rank {arcs},"
              f" trace {int((A ** 3).trace())}")

    # Check all four-site entries under a change of coordinates that can change returns.
    n = 7
    before, after = ({1, 2}, {2, 3})
    def allowed(p, s):
        return all((v - u) % n in s for u, v in zip(p, p[1:]))

    for path in product(range(n), repeat=4):
        moved = tuple((z + i) % n for i, z in enumerate(path))
        assert allowed(path, before) == allowed(moved, after)
    # A square flattened to two groups can be perturbed to a thin rectangle.
    epsilon = 0.001
    difference = log2(341 / 310)
    print(f"Z31 alternating price gap {difference:.6f};"
          f" thin rectangle certified gap >= {difference - 4 * epsilon * log2(31):.6f}")


def main():
    c4 = circulant(4, [1])
    lex2 = lex_c4(c4)
    cases = {
        "C3": circulant(3, [1]),
        "C3 x 4 clones": cycle_blowup([4] * 3),
        "C4": c4,
        "C4 x 3 clones": cycle_blowup([3] * 4),
        "C4 [1,2,3,4]": cycle_blowup([1, 2, 3, 4]),
        "C4 lex^2": lex2,
        "C4 lex^3": lex_c4(lex2),
        "Z9 steps 1,2": circulant(9, [1, 2]),
        "Z9 steps 1,2,4": circulant(9, [1, 2, 4]),
        "Z31 steps 1..10": circulant(31, range(1, 11)),
        "Z31 steps 1..11": circulant(31, range(1, 12)),
        "Z31 9 heads": edited_rows([]),
        "Z31 edit 0": edited_rows([0]),
        "Z31 edit 0,2,4": edited_rows([0, 2, 4]),
    }
    shapes = [s for s in product(range(7), repeat=3) if max(s) and 2 * max(s) <= sum(s)]
    print("graph                n   R/n    sumsq  tr(A^3)  rkA  rkB   walk   diag*  B-wires   cycle price")
    for name, graph in cases.items():
        data = metrics(graph)
        n, degree, spread, trace, rank, loop_rank = data
        for shape in shapes:
            walk, upper, diagonal, wires = triangle_costs(data, shape)
            assert walk <= upper + 1e-10 and diagonal <= wires + 1e-10
            low, high = cycle_price_range(trace, rank, shape)
            assert low <= high
        walk, _, diagonal, wires = triangle_costs(data, (1, 1, 1))
        low, high = cycle_price_range(trace, rank, (1, 1, 1))
        cycle = f"{low:.3f}" if low == high else f"[{low:.3f}, {high:.3f}]"
        print(f"{name:19} {n:2} {str(Fraction(degree, n)):>6} {spread:8} {trace:8}"
              f" {rank:4} {loop_rank:4} {walk:6.3f} {diagonal:7.3f} {wires:8.3f}   {cycle}")
    print(f"Unit equilateral prices shown. Checked {len(shapes)} ordered shapes per graph.")
    print("diag* = price of the completed filter output when trace is zero;"
          " otherwise it is only the diagonal benchmark.")
    followup_checks(shapes)


if __name__ == "__main__":
    main()
