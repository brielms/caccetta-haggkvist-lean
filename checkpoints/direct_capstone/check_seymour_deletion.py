"""Exact finite checks for SeymourDeletion.md. Run with Python 3."""

from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product


def score_matrix(out):
    return tuple(
        tuple(int(i == j) + 2 * (j in out[i]) + (i in out[j]) - 1 for j in range(len(out)))
        for i in range(len(out))
    )


def check_degree_witnesses(score):
    forward = {i for i, row in enumerate(score) if sum(row) <= 0}
    reverse = {i for i, col in enumerate(zip(*score)) if sum(col) <= 0}
    assert any(i != j for i in forward for j in reverse)
    return reverse


def solve_on_columns(rows, columns):
    """Solve the kernel and normalization equations on independent support columns."""
    target = [0] * (len(rows) - 1) + [1]
    system = [
        [Fraction(row[j]) for j in columns] + [Fraction(rhs)]
        for row, rhs in zip(rows, target)
    ]
    for i in range(len(columns)):
        pivot = next((k for k in range(i, len(system)) if system[k][i]), None)
        if pivot is None:
            return None
        system[i], system[pivot] = system[pivot], system[i]
        divisor = system[i][i]
        system[i] = [v / divisor for v in system[i]]
        for k, row in enumerate(system):
            if k != i and row[i]:
                system[k] = [v - row[i] * w for v, w in zip(row, system[i])]
    if any(row[-1] for row in system[len(columns):]):
        return None
    solution = [Fraction(0)] * len(rows[0])
    for i, j in enumerate(columns):
        solution[j] = system[i][-1]
    return tuple(solution) if min(solution) >= 0 else None


@lru_cache(None)
def kernel_probability(child):
    n = len(child)
    rows = child + ((1,) * n,)
    for size in range(1, n + 1):
        for columns in combinations(range(n), size):
            solution = solve_on_columns(rows, columns)
            if solution is not None:
                return solution
    raise AssertionError(f"No kernel probability on {child}")


def labeled_three_free(n):
    pairs = list(combinations(range(n), 2))
    for orientations in product(range(3), repeat=len(pairs)):
        out = [set() for _ in range(n)]
        for (i, j), direction in zip(pairs, orientations):
            if direction == 1:
                out[i].add(j)
            elif direction == 2:
                out[j].add(i)
        if not any(i in out[k] for i in range(n) for j in out[i] for k in out[j]):
            yield out


def exhaustive():
    graphs = unique = cuts = multiple = 0
    for n in range(2, 6):
        vertices = range(n)
        retained_sets = [
            retained for size in range(1, n) for retained in combinations(vertices, size)
        ]
        for out in labeled_three_free(n):
            score = score_matrix(out)
            graphs += 1
            unique += len(check_degree_witnesses(score)) == 1
            for price in ((1,) * n, tuple(range(1, n + 1))):
                margins = [sum(b * f for b, f in zip(price, col)) for col in zip(*score)]
                for retained in retained_sets:
                    deleted_mass = sum(price) - sum(price[j] for j in retained)
                    if any(margins[j] < deleted_mass for j in retained):
                        continue
                    child = tuple(tuple(score[i][j] for j in retained) for i in retained)
                    z = kernel_probability(child)
                    assert sum(z) == 1 and min(z) >= 0
                    assert all(
                        sum(score[i][j] * mass for j, mass in zip(retained, z)) == int(i not in retained)
                        for i in vertices
                    )
                    cuts += 1
                    multiple += len(retained) < n - 1
    print(f"{graphs} graphs, {unique} unique reverse witnesses, {cuts} cuts, {multiple} multiple deletions")
    assert (graphs, unique, cuts, multiple) == (31112, 998, 10624, 8664)


def sharp_families():
    for r in range(1, 33):
        n = 3 * r + 1
        tight = [{(i + d) % n for d in range(1, r + 1)} for i in range(n)]
        assert len(check_degree_witnesses(score_matrix(tight))) == n
        # A source over the tight circle. Uniform mass on the circle gives Fz = e_u.
        joined = score_matrix(tight + [set(range(n))])
        assert [sum(row[:n]) for row in joined] == [0] * n + [n]
        if r >= 2:
            n = 3 * r + 2
            out = [{(i + d) % n for d in range(1, r + 1)} for i in range(n)]
            out[0].remove(r)
            out[0].add(r + 1)
            assert not any(i in out[k] for i in range(n) for j in out[i] for k in out[j])
            assert [i for i in range(n) if sum(i in row for row in out) < r] == [r]
            check_degree_witnesses(score_matrix(out))
    for n in range(2, 66):
        check_degree_witnesses(score_matrix([set(range(i + 1, n)) for i in range(n)]))
    nested = [
        {4 * ((a + 1) % 4) + j for j in range(4)} | {4 * a + (i + 1) % 4}
        for a, i in product(range(4), repeat=2)
    ]
    assert len(check_degree_witnesses(score_matrix(nested))) == 16


if __name__ == "__main__":
    exhaustive()
    sharp_families()
