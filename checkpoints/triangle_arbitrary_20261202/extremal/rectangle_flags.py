"""Test exact row degrees conditioned on a pair, using three-vertex marginals.

The two distinguished roots are neutral. Each remaining vertex has one of
nine types, defined by its relation to each root. The LP samples up to three
additional distinct vertices. An LP witness gives local marginals only.
"""
from collections import Counter, defaultdict
from fractions import Fraction
import argparse
import ast
from itertools import combinations_with_replacement, permutations, product
from math import lcm, perm, prod
from pathlib import Path
import re
from time import monotonic

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

# A positive entry means the corresponding root points to the vertex.
TYPES = [(0, 0), (1, 1), (1, -1), (1, 0), (-1, 1),
         (-1, -1), (-1, 0), (0, 1), (0, -1)]
PAIRS = [(0, 1), (0, 2), (1, 2)]


class Constraints:
    def __init__(self):
        self.coefficients = []
        self.rhs = []

    def add(self, row, rhs):
        for col, value in row.items():
            if value:
                self.coefficients.append((len(self.rhs), col, value))
        self.rhs.append(rhs)

    def matrix(self, columns):
        rows, cols, data = zip(*self.coefficients)
        return coo_matrix((data, (rows, cols)), shape=(len(self.rhs), columns)).tocsr()


def allowed(first, second):
    return all(x != 1 or y != -1 for x, y in zip(first, second))


def status(pattern, a, b):
    if a > b:
        return -status(pattern, b, a)
    return pattern[PAIRS.index((a, b))]


def moment_maps(cells, pop, triples, pair_index):
    """Linear formulas for E[Z_a Z_b], where Z is a vertex's neighbor profile."""
    models = []
    for i in cells:
        features = [(j, s) for j in cells if pop[j] > (i == j) for s in (1, -1)]
        terms = []
        for a, (j, s) in enumerate(features, 1):
            terms.append((0, a, pair_index(i, j, s), 1.0))
            for b, (k, t) in enumerate(features[:a], 1):
                size = pop[j] - (i == j)
                same = j == k
                if same and s == t:
                    terms.append((b, a, pair_index(i, j, s), 1 / size))
                if same and size == 1:
                    continue
                labels = sorted([(i, 0), (j, 1), (k, 2)])
                pos = {role: u for u, (_, role) in enumerate(labels)}
                patterns = triples[tuple(label for label, _ in labels)]
                for pattern, col in patterns.items():
                    if status(pattern, pos[0], pos[1]) == s and status(pattern, pos[0], pos[2]) == t:
                        terms.append((b, a, col, (size - 1) / size if same else 1.0))
        aa, bb, cols, coeff = zip(*terms)
        models.append((len(features) + 1, np.array(aa), np.array(bb), np.array(cols), np.array(coeff)))
    return models


def add_square_cuts(models, values, inequalities, seen):
    added = 0
    worst = 0
    for vertex_type, (size, a, b, cols, coeff) in enumerate(models):
        upper = np.zeros((size, size))
        upper[0, 0] = 1
        np.add.at(upper, (a, b), coeff * values[cols])
        matrix = upper + upper.T - np.diag(np.diag(upper))
        eigenvalues, vectors = np.linalg.eigh(matrix)
        worst = min(worst, eigenvalues[0])
        for idx in np.where(eigenvalues < -0.00001)[0]:
            weights = np.round(vectors[:, idx] * 256).astype(int)
            key = (vertex_type, tuple(weights))
            if key in seen or weights @ matrix @ weights >= -0.01:
                continue
            seen.add(key)
            cut = np.bincount(cols, weights=-weights[a] * weights[b] * coeff * (1 + (a != b)))
            inequalities.add({c: cut[c] for c in cut.nonzero()[0]}, weights[0] ** 2)
            added += 1
    return added, worst


def semidefinite(eq, ub, bounds, models):
    import cvxpy as cp

    columns = len(bounds)
    weights = cp.Variable(columns)
    constraints = [weights >= 0, weights <= np.array([hi for _, hi in bounds]),
                   eq.matrix(columns) @ weights == np.array(eq.rhs),
                   ub.matrix(columns) @ weights <= np.array(ub.rhs)]
    for size, a, b, cols, coeff in models:
        upper = coo_matrix((coeff, (a*size+b, cols)), shape=(size*size, columns)).tocsr()
        constant = np.zeros((size, size))
        constant[0, 0] = 1
        matrix = cp.reshape(upper @ weights, (size, size), order='C') + constant
        constraints.append(matrix + matrix.T - cp.diag(cp.diag(matrix)) >> 0)
    problem = cp.Problem(cp.Minimize(0.0), constraints)
    problem.solve(solver='SCS', eps=0.00001, max_iters=12000)
    info = problem.solver_stats.extra_stats['info']
    print(f'  SDP status={problem.status} iterations={info["iter"]} '
          f'primal_residual={info["res_pri"]} dual_residual={info["res_dual"]}', flush=True)
    return problem.status, weights.value


def lattice_candidates(cells, pop, models, witness):
    """Select necessary E[(L-k)(L-k-1)] >= 0 cuts for integral neighbour counts."""
    values = np.array([float(f) for f in witness])
    for i, (size, a, b, cols, coeff) in zip(cells, models):
        sizes = np.array([1] + [pop[j] - (i == j) for j in cells
                                if pop[j] > (i == j) for _ in (1, -1)])
        raw = np.rint(coeff * sizes[a] * sizes[b]).astype(np.int64)
        assert np.max(np.abs(raw - coeff * sizes[a] * sizes[b])) < 1e-8
        moment = np.zeros((size, size))
        np.add.at(moment, (a, b), raw * values[cols])
        moment += moment.T - np.diag(np.diag(moment))
        mean = moment[0, 1:]
        covariance = moment[1:, 1:] - np.outer(mean, mean)
        _, vectors = np.linalg.eigh(covariance / np.outer(sizes[1:], sizes[1:]))
        candidates = {tuple(row) for row in np.eye(size - 1, dtype=int)}
        for vec in vectors.T:
            for scale in (2, 4, 8, 16, 32, 64):
                row = np.rint(scale * vec / sizes[1:]).astype(int)
                if np.any(row):
                    candidates.add(tuple(row // np.gcd.reduce(np.abs(row))))
        bad = []
        for direction in sorted(candidates):
            weights = np.array(direction)
            avg = weights @ mean
            k = int(np.floor(avg))
            gap = weights @ covariance @ weights - (avg-k)*(k+1-avg)
            if gap < -1e-6:
                bad.append((gap, direction, k))
        for _, direction, k in sorted(bad)[:12]:
            w = np.array([0, *direction])
            factors = w[a] * w[b] * (1 + (a != b)) - (2*k+1) * (a == 0) * w[b]
            row = np.zeros(len(values), dtype=np.int64)
            np.add.at(row, cols, raw * factors)
            terms = {int(c): int(row[c]) for c in np.flatnonzero(row)}
            rhs = -k*(k+1)
            if sum(v*witness[c] for c, v in terms.items()) < rhs:
                yield terms, rhs


def add_lattice_inequalities(cells, pop, models, values, ub, seen):
    added = 0
    for row, rhs in lattice_candidates(cells, pop, models, values):
        key = ('integer', tuple(sorted(row.items())), rhs)
        if key not in seen:
            seen.add(key)
            ub.add({c: -v for c, v in row.items()}, -rhs)
            added += 1
    return added


def integer_counts(eq, ub, bounds, pop, pair, triples, seconds, cells, models, rounds):
    """Count labelled occurrences, dividing by type-preserving symmetries."""
    from ortools.sat.python import cp_model

    scales = [0] * len(bounds)
    for (i, j, s), index in pair.items():
        count = pop[i] * (pop[j] - (i == j))
        scales[index] = count // (2 if i == j and s == 0 else 1)
    for types, patterns in triples.items():
        count = prod(perm(pop[i], k) for i, k in Counter(types).items())
        allowed_perms = [order for order in permutations(range(3))
                         if tuple(types[k] for k in order) == types]
        for pattern, index in patterns.items():
            symmetry = sum(all(status(pattern, order[a], order[b]) == status(pattern, a, b)
                               for a, b in PAIRS) for order in allowed_perms)
            assert count % symmetry == 0
            scales[index] = count // symmetry
    model = cp_model.CpModel()
    counts = [model.new_int_var(0, cap * scale, f'c{i}')
              for i, ((_, cap), scale) in enumerate(zip(bounds, scales))]
    def scaled(row):
        multiple = lcm(*(coeff.denominator for _, coeff in row))
        return sum(int(coeff * multiple) * counts[col] for col, coeff in row), multiple

    for block in (eq, ub):
        rows = [[] for _ in block.rhs]
        for row, col, value in block.coefficients:
            rows[row].append((col, Fraction(value, scales[col])))
        for row, rhs in zip(rows, block.rhs):
            lhs, multiple = scaled(row)
            model.add(lhs == rhs * multiple if block is eq else lhs <= rhs * multiple)
    solver = cp_model.CpSolver()
    solver.parameters.num_search_workers = 1
    deadline = monotonic() + seconds
    for step in range(rounds + 1):
        solver.parameters.max_time_in_seconds = max(0.01, deadline - monotonic())
        outcome = solver.solve(model)
        print(f'  integer multiplicities {solver.status_name(outcome)} iteration={step} '
              f'seconds={solver.wall_time:.2f} branches={solver.num_branches}', flush=True)
        if outcome not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
            break
        witness = [Fraction(solver.value(var), scale) for var, scale in zip(counts, scales)]
        for block in (eq, ub):
            lhs = [Fraction(0) for _ in block.rhs]
            for row, col, value in block.coefficients:
                lhs[row] += value * witness[col]
            assert all(a == b if block is eq else a <= b for a, b in zip(lhs, block.rhs))
        if step == rounds:
            break
        cuts = list(lattice_candidates(cells, pop, models, witness))
        print(f'  separating integer-neighbour inequalities={len(cuts)}', flush=True)
        if not cuts:
            break
        for terms, rhs in cuts:
            lhs, multiple = scaled([(c, Fraction(v, scales[c])) for c, v in terms.items()])
            model.add(lhs >= rhs * multiple)
    return outcome


def test(n, degree, ceiling, pop, rounds=0, use_sdp=False, peel=0, integer_seconds=0,
         rank_bounds=False, lattice_lp=False, sdp_cuts=0):
    start = monotonic()
    assert sum(pop) + 2 == n
    for i in range(2):
        assert sum(p for p, s in zip(pop, TYPES) if s[i] == 1) == degree
        assert sum(p for p, s in zip(pop, TYPES) if s[i] == -1) <= ceiling
    original = tuple(pop)
    pop = list(pop)
    kinds = list(TYPES)
    light = {}
    for group in (2, 4):
        # The opposite path sets are induced triangle-free digraphs. A
        # previous rung gives a vertex with at most (size-1)//3 heads
        # in the current set; removing that vertex permits another choice.
        witnesses = []
        for _ in range(min(peel, pop[group])):
            remaining = pop[group]
            assert (remaining - 1)//3 + 1 <= 17
            witnesses.append(len(pop))
            light[len(pop)] = (group, (remaining - 1)//3)
            pop.append(1)
            kinds.append(TYPES[group])
            pop[group] -= 1
        for rank, vertex in enumerate(witnesses):
            group_id, cap = light[vertex]
            light[vertex] = ({group_id, *witnesses[rank:]}, cap)
    cells = [i for i, size in enumerate(pop) if size]
    out = {i: degree - kinds[i].count(-1) for i in cells}
    income = {i: ceiling - kinds[i].count(1) for i in cells}
    rank_cap = {}
    if rank_bounds:
        # RankClass.rectangle_row_of_rung gives 2*m + 3*indegree < 3*base
        # when the vertex has a nonneighbor outside the opposite path set.
        # With no such nonneighbor head_floor_local forces m=0.
        for g, opp in ((2, 4), (4, 2)):
            base = n - 1 - degree - original[opp]
            min_holes = max(0, base - ceiling)
            assert original[g] - 1 - min_holes <= 17
            for i in cells:
                if kinds[i] == TYPES[g]:
                    rank_cap[i] = 3*base - int(min_holes > 0)
    eq, ub = Constraints(), Constraints()
    bounds = []
    pair = {}
    triples = {}

    for i, j in combinations_with_replacement(cells, 2):
        if i == j and pop[i] < 2:
            continue
        row = {}
        for s in (-1, 0, 1):
            idx = len(bounds)
            pair[i, j, s] = idx
            is_allowed = (s == 0 or (allowed(kinds[i], kinds[j]) if s == 1 else allowed(kinds[j], kinds[i])))
            bounds.append((0, 1 if is_allowed else 0))
            row[idx] = 1
        eq.add(row, 1)
        if i == j:
            eq.add({pair[i, j, 1]: 1, pair[i, j, -1]: -1}, 0)

    def pair_index(i, j, s):
        return pair[i, j, s] if i <= j else pair[j, i, -s]

    for i in cells:
        outgoing, incoming = {}, {}
        for j in cells:
            multiplicity = pop[j] - (i == j)
            if multiplicity:
                outgoing[pair_index(i, j, 1)] = multiplicity
                incoming[pair_index(i, j, -1)] = multiplicity
        eq.add(outgoing, out[i])
        ub.add(incoming, income[i])
        if i in light:
            group, cap = light[i]
            ub.add({pair_index(i, j, 1): pop[j] - (i == j) for j in group
                    if pop[j] > (i == j)}, cap)

    for t in combinations_with_replacement(cells, 3):
        if any(v > pop[i] for i, v in Counter(t).items()):
            continue
        patterns = {}
        for pat in product((-1, 0, 1), repeat=3):
            if pat in ((1, -1, 1), (-1, 1, -1)):
                continue
            if any(bounds[pair_index(t[a], t[b], pat[k])][1] == 0
                   for k, (a, b) in enumerate(PAIRS)):
                continue
            patterns[pat] = len(bounds)
            bounds.append((0, 1))
        triples[t] = patterns
        for a, b in PAIRS:
            for s in (-1, 0, 1):
                row = {idx: 1 for pat, idx in patterns.items() if status(pat, a, b) == s}
                row[pair_index(t[a], t[b], s)] = -1
                eq.add(row, 0)
        for perm in permutations(range(3)):
            if tuple(t[k] for k in perm) != t:
                continue
            for pat, idx in patterns.items():
                permuted = tuple(status(pat, perm[a], perm[b]) for a, b in PAIRS)
                if idx < patterns[permuted]:
                    eq.add({idx: 1, patterns[permuted]: -1}, 0)

    for (i, j, s), idx in pair.items():
        for side in (0, 1):
            root = (i, j)[side]
            direction_to_other = s if side == 0 else -s
            outgoing = defaultdict(int, {idx: int(direction_to_other == 1) - out[root]})
            incoming = defaultdict(int, {idx: int(direction_to_other == -1) - income[root]})
            if root in rank_cap:
                other = (i, j)[1-side]
                initial = (2 * int(kinds[other] == kinds[root] and direction_to_other == 1)
                           + 3 * (kinds[root].count(1) + int(direction_to_other == -1)))
                rank = defaultdict(int, {idx: initial - rank_cap[root]})
            if root in light:
                group, cap = light[root]
                other = (i, j)[1-side]
                restricted = defaultdict(int, {idx: int(other in group and direction_to_other == 1) - cap})
            for k in cells:
                count = pop[k] - (k == i) - (k == j)
                if not count:
                    continue
                labels = sorted([(i, 0), (j, 1), (k, 2)])
                triple = tuple(label for label, _ in labels)
                pos = {role: a for a, (_, role) in enumerate(labels)}
                for pat, col in triples[triple].items():
                    if status(pat, pos[0], pos[1]) != s:
                        continue
                    arc = status(pat, pos[side], pos[2])
                    if root in rank_cap:
                        if arc == -1:
                            rank[col] += 3*count
                        elif arc == 1 and kinds[k] == kinds[root]:
                            rank[col] += 2*count
                    if arc == 1:
                        outgoing[col] += count
                        if root in light and k in group:
                            restricted[col] += count
                    elif arc == -1:
                        incoming[col] += count
            eq.add(outgoing, 0)
            ub.add(incoming, 0)
            if root in light:
                ub.add(restricted, 0)
            if root in rank_cap:
                ub.add(rank, 0)

    if integer_seconds:
        print(f'n={n} d={degree} h={ceiling} pop={original} peel={peel} variables={len(bounds)}', flush=True)
        moments = moment_maps(cells, pop, triples, pair_index) if rounds else []
        result = integer_counts(eq, ub, bounds, pop, pair, triples,
                                integer_seconds, cells, moments, rounds)
        from ortools.sat.python import cp_model
        return 0 if result in (cp_model.OPTIMAL, cp_model.FEASIBLE) else 1

    equality_matrix = eq.matrix(len(bounds))
    models = moment_maps(cells, pop, triples, pair_index) if rounds or use_sdp or sdp_cuts else []
    seen = set()
    for iteration in range(rounds + 1):
        result = linprog(np.zeros(len(bounds)), A_ub=ub.matrix(len(bounds)), b_ub=ub.rhs,
                         A_eq=equality_matrix, b_eq=eq.rhs, bounds=bounds,
                         method='highs', options={'time_limit': 60})
        if not result.success or iteration == rounds:
            break
        added, lowest = add_square_cuts(models, result.x, ub, seen)
        if lattice_lp:
            added += add_lattice_inequalities(cells, pop, models, result.x, ub, seen)
        print(f'  n={n} h={ceiling} iteration={iteration} added={added} min_eigenvalue={lowest:.6g}', flush=True)
        if not added:
            break
    print(f'n={n} d={degree} h={ceiling} pop={original} peel={peel} variables={len(bounds)} '
          f'status={result.status} seconds={monotonic()-start:.2f}', flush=True)
    if result.success:
        print(f'  max equality residual {np.abs(result.eqlin.residual).max():.2g}', flush=True)
    if (use_sdp or sdp_cuts) and result.status in (0, 1):
        for step in range(sdp_cuts + 1):
            outcome, values = semidefinite(eq, ub, bounds, models)
            if outcome != 'optimal' or step == sdp_cuts:
                break
            added = add_lattice_inequalities(cells, pop, models, values, ub, seen)
            print(f'  SDP integer-neighbour inequalities={added}', flush=True)
            if not added:
                break
    return result.status


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--rounds', type=int, default=0)
    parser.add_argument('--sdp', action='store_true')
    parser.add_argument('--peel', type=int, default=0)
    parser.add_argument('--limit', type=int, default=12)
    parser.add_argument('--integer-seconds', type=int, default=0)
    parser.add_argument('--rank-bounds', action='store_true')
    parser.add_argument('--lattice-lp', action='store_true')
    parser.add_argument('--sdp-cuts', type=int, default=0)
    parser.add_argument('--profiles', type=Path, default=Path(__file__).with_name('rectangle_densities.log'))
    args = parser.parse_args()
    # A real triangle-free cyclic orientation at n=7 is a positive control.
    steps = {1, 2}
    def kind(root, x):
        return int((x-root) % 7 in steps) - int((root-x) % 7 in steps)
    control = Counter((kind(0,x), kind(3,x)) for x in range(7) if x not in (0,3))
    assert test(7, 2, 2, [control[t] for t in TYPES], args.rounds, args.sdp,
                args.peel, args.integer_seconds, args.rank_bounds, args.lattice_lp, args.sdp_cuts) == 0
    for line in args.profiles.read_text().splitlines()[:args.limit]:
        record = re.fullmatch(r'exact feasible (\d+) (\d+) (\d+) .*populations (\[.*\])', line)
        n, degree, ceiling = map(int, record.groups()[:3])
        populations = ast.literal_eval(record[4])
        test(n, degree, ceiling, populations[:1]+populations[3:], args.rounds, args.sdp,
             args.peel, args.integer_seconds, args.rank_bounds, args.lattice_lp, args.sdp_cuts)
