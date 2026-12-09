"""Exact witnesses for CompletedPivots.md. Use --stress for the seeded LP searches."""

import argparse
from collections import Counter
from fractions import Fraction
from itertools import combinations
from random import Random

import numpy as np
from scipy.optimize import linprog, minimize
from scipy.sparse import block_diag, csr_matrix, hstack, vstack
from scipy.sparse.csgraph import connected_components

from check_neighborhood_weights import circulant, layers, matrix
from check_prime_transfers import CE, is_prime
from check_square_roots import square_certificate


PRIME = [2, 508, 536, 560, 608, 704, 896, 772, 1548, 1, 573]
PRICE = [16, 16, 2, 2, 2, 2, 2, 2, 2, 17, 1]
SEVEN = [22, 36, 40, 112, 34, 64, 1]


def distances(a):
    n = len(a)
    dist = np.where(a, 1, n + 1)
    np.fill_diagonal(dist, 0)
    for k in range(n):
        dist = np.minimum(dist, dist[:, k, None] + dist[k, None, :])
    return dist


def check_support(a, q, prime=True):
    dist = distances(a)
    assert not np.diag(a).any() and np.max(dist) < len(a)
    assert np.all(dist.T[a.astype(bool)] >= q)
    assert np.all((a + a.T + np.eye(len(a)) > 0) | (dist < q))
    if prime:
        assert is_prime(a)


def complete(a, q, rng):
    a = a.copy()
    dist = distances(a)
    missing = [(i, j) for i, j in np.ndindex(a.shape) if i != j and not (a[i, j] or a[j, i])]
    rng.shuffle(missing)
    for i, j in missing:
        if dist[j, i] >= q:
            a[i, j] = 1
            dist = np.minimum(dist, dist[:, i, None] + 1 + dist[j, None, :])
    return a


def nonedges(a):
    return [(i, j) for i, j in combinations(range(len(a)), 2) if not (a[i, j] or a[j, i])]


def sink_pairs(a, diagonals):
    eligible = set()
    for s, v in diagonals:
        x = np.flatnonzero(a[s]*a[:, v])
        y = np.flatnonzero(a[v]*a[:, s])
        for i in x:
            for j in y:
                if not a[i, x].any() or not a[j, y].any():
                    eligible.add(tuple(sorted((i, j))))
    return eligible


def check_arc_witness():
    a = matrix(PRIME)
    w = np.array(PRICE)
    check_support(a, 3)
    d, e, b = a @ w, a.T @ w, layers(a, 3) @ w
    i, j = np.nonzero(a)
    pay = e[i] * d[j] - d[i]**2
    fit = (b[i] - 2*d[i]) * d[j] + d[i]**2
    assert np.max(np.minimum(pay, fit)) == -4
    costs = w + 3*d
    assert w.sum() == 64 and np.flatnonzero(costs <= 64).tolist() == [0, 1]
    # Even a randomized successor has its reciprocal average outside the interval.
    for u in (0, 1):
        ratios = [Fraction(int(d[u]**2), int(d[v])) for v in np.flatnonzero(a[u])]
        assert min(ratios) > e[u] or max(ratios) < 2*d[u] - b[u]
    assert [(i, j) for i, j in nonedges(a) if costs[i] + costs[j] <= 128] == [(1, 9)]

    # Pair multiplicities for a price-independent primal certificate.
    counts = np.zeros(len(a), dtype=int)
    for i, j, count in [(0, k, 1) for k in range(2, 9)] + [(1, 9, 7)]:
        assert not (a[i, j] or a[j, i])
        counts[[i, j]] += count
    assert np.max(counts + 3*a.T @ counts) == counts.sum() == 28


def check_pair_gap():
    a = matrix(SEVEN)
    check_support(a, 3)
    m = np.eye(7, dtype=int) + 3*a
    root = np.array([87, 0, 60, 0, 20, 81, 78])
    price = np.array([81, 20, 60, 0, 0, 87, 78])
    assert root.sum() == price.sum() == 326 and max(m.T @ root) == min(m @ price) == 321
    assert (0, 5) in nonedges(a) and (2, 6) in nonedges(a)
    pair_root = np.array([1, 0, 1, 0, 0, 1, 1])
    pair_price = np.array([0, 0, 0, 0, 0, 1, 1])
    costs = m @ pair_price
    assert max(m.T @ pair_root) == pair_root.sum()
    assert min(costs[i] + costs[j] for i, j in nonedges(a)) == 2*pair_price.sum()


def check_hall_deficits():
    cases = [
        (4, [130, 4, 1032, 3440, 8161, 4417, 129, 1282, 512, 5122, 2048, 4128, 67],
         7, [0, 1, 0, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0], [(1, 6), (8, 10)]),
        (5, [2, 1028, 3336, 8080, 16288, 16321, 16259, 8448, 512, 9216, 2048, 4096, 8320, 1],
         6, [4, 4, 0, 0, 0, 0, 1, 4, 4, 0, 4, 4, 0, 4], [(0, 10), (1, 8), (11, 13)]),
    ]
    for q, rows, v, counts, pairs in cases:
        a, p = matrix(rows), np.array(counts)
        check_support(a, q)
        partners = [j for j in range(len(a)) if j != v and not (a[v, j] or a[j, v])]
        assert max(p + q*a.T @ p) <= sum(p)
        assert p[v] > sum(p[partners])
        repaired = np.zeros(len(a), dtype=int)
        for i, j in pairs:
            assert not (a[i, j] or a[j, i])
            repaired[[i, j]] += 1
        assert max(repaired + q*a.T @ repaired) <= sum(repaired)


def check_harmonic_marginal():
    a = circulant(7, 2)
    w = np.array([1, 1, 1, 1, 1, 2, 2])
    d, e, b = a @ w, a.T @ w, layers(a, 3) @ w
    old = sum(Fraction(int(w[i]*e[i]), int(d[i])) for i in range(7))
    new = sum(Fraction(int(w[i]*d[i]), int(d[(i+2) % 7])) for i in range(7))
    assert old == 10 and new == Fraction(61, 6)
    assert np.array_equal(b, np.roll(d, -2)) and np.array_equal(e, np.roll(d, 3))


def check_return_witness():
    a = matrix([26, 28, 264, 48, 96, 192, 132, 263, 25])
    w = np.array([0, 0, 1039, 882, 528, 588, 646, 568, 594])
    check_support(a, 3)
    costs = w + 3*a @ w

    def minimum(s):
        # A universal sink forces the entire child law onto itself.
        for j in s:
            if all(i == j or a[i, j] for i in s):
                return Fraction(int(costs[j]))
        if set(s) == {0, 1, 2, 8}:
            child = a[np.ix_(s, s)]
            assert np.all(child.sum(axis=1) == 1) and np.all(child.sum(axis=0) == 1)
            return Fraction(int(sum(costs[s])), 4)
        assert set(s) == {8, 0, 1}
        assert np.array_equal(a[np.ix_([8, 0, 1], [8, 0, 1])],
                              [[0, 1, 0], [0, 0, 1], [0, 0, 0]])
        last, middle, first = map(int, costs[[1, 0, 8]])
        return min(Fraction(last), Fraction(first + 2*last, 3),
                   Fraction(2*first + middle + 4*last, 7))

    bounds, diagonals = [], nonedges(a)
    for s, v in diagonals:
        x = np.flatnonzero(a[s]*a[:, v])
        y = np.flatnonzero(a[v]*a[:, s])
        bounds.append(minimum(x) + minimum(y))
    assert min(bounds) == 9697 > 2*sum(w) == 9690
    assert [(i, j) for i, j in diagonals if costs[i] + costs[j] <= 2*sum(w)] == [(0, 5), (5, 8)]
    eligible = sink_pairs(a, diagonals)
    pairs = [(0, 5), (2, 4), (2, 5), (3, 6), (3, 7), (4, 7), (6, 8)]
    counts = np.zeros(len(a), dtype=int)
    for i, j in pairs:
        assert (i, j) in eligible
        counts[[i, j]] += 1
    assert max(counts + 3*a.T @ counts) == sum(counts) == 14


def row_value(rows):
    if not len(rows):
        return float('inf')
    k = len(rows)
    heads = rows.shape[1]
    res = linprog(np.r_[np.zeros(k), 1], A_ub=np.c_[rows.T, -np.ones(heads)],
                  b_ub=np.zeros(heads), A_eq=[np.r_[np.ones(k), 0]], b_eq=[1])
    assert res.success, res.message
    return res.fun


def root_value(a, q, pairs=False):
    m = np.eye(len(a)) + q*a
    return row_value(np.array([(m[i] + m[j])/2 for i, j in nonedges(a)]) if pairs else m)


def family_value(a, q, families):
    """Mix families freely. All children within one family get equal total mass."""
    m = np.eye(len(a)) + q*a
    sets = [s for family in families for s in family]
    occurrences = np.concatenate(sets)
    k = len(occurrences)
    local = block_diag([csr_matrix(m[np.ix_(s, s)].T - 1) for s in sets], format='csr')
    parent = csr_matrix(np.c_[m[occurrences].T, -np.ones(len(a))])
    constraints = vstack((parent, hstack((local, csr_matrix((k, 1))))), format='csr')
    rows, cols, coefficients = [], [], []
    start = 0
    eq_count = 0
    for family in families:
        first = range(start, start + len(family[0]))
        start = first.stop
        for s in family[1:]:
            second = range(start, start + len(s))
            cols.extend(first)
            cols.extend(second)
            rows.extend([eq_count] * (len(first) + len(second)))
            coefficients.extend([1]*len(first) + [-1]*len(second))
            start = second.stop
            eq_count += 1
    equal = csr_matrix((coefficients, (rows, cols)), shape=(eq_count, k+1))
    equal = vstack((equal, csr_matrix([np.r_[np.ones(k), 0]])), format='csr')
    res = linprog(np.r_[np.zeros(k), 1], A_ub=constraints, b_ub=np.zeros(len(a) + k),
                  A_eq=equal, b_eq=np.r_[np.zeros(eq_count), 1])
    assert res.success, res.message
    return res.fun


def child_value(a, q, sets):
    return family_value(a, q, [(s,) for s in sorted({tuple(sorted(s)) for s in sets if len(s)})])


def return_value(a, four_blocks=False, free_endpoint=False):
    families = set()
    for s, v in nonedges(a):
        x = tuple(np.flatnonzero(a[s] * a[:, v]))
        y = tuple(np.flatnonzero(a[v] * a[:, s]))
        assert x and y and not a[np.ix_(x, y)].any() and not a[np.ix_(y, x)].any()
        if free_endpoint:
            families.update(tuple(sorted((x, (j,)))) for j in y)
            families.update(tuple(sorted((y, (i,)))) for i in x)
        else:
            family = (x, y, (s,), (v,)) if four_blocks else (x, y)
            families.add(tuple(sorted(family)))
    return family_value(a, 3, sorted(families))


def check_join_example():
    # Across {0,1,2} | {3,4,5}, the rows are 001, 010 and 101.
    a = matrix([32, 16, 41, 35, 5, 2])
    check_support(a, 3)
    assert a[:3, :3].any() and np.all((a + a.T)[:3, 3:] == 1)
    r = a[:3, 3:]
    minimal = [i for i in range(3) if not any(np.all(row <= r[i]) and np.any(row < r[i]) for row in r)]
    maximal = [j for j in range(3) if not any(np.all(col >= r[:, j]) and np.any(col > r[:, j]) for col in r.T)]
    assert minimal == [0, 1] and maximal == [1, 2]
    p = np.zeros(6, dtype=int)
    p[minimal + [3+j for j in maximal]] = 1
    assert np.max(p + 3*a.T @ p) == p.sum()


def check_two_cliques():
    a = matrix([102, 228, 200, 464, 483, 68, 128, 256, 33])
    check_support(a, 3)
    holes = 1 - np.eye(len(a), dtype=int) - a - a.T
    assert connected_components(csr_matrix(holes), directed=False)[0] == 1
    for clique in ([0, 1, 2, 5, 6], [3, 4, 7, 8]):
        assert not holes[np.ix_(clique, clique)].any()
    orbit = np.array([6, 7, 8, 5])
    for u, j in zip(orbit, np.roll(orbit, -1)):
        assert a[u, j] and all(v == j or a[v, j] for v in np.flatnonzero(a[u]))
    p = np.zeros(len(a), dtype=int)
    p[orbit] = 1
    assert max(p + 3*a.T @ p) == sum(p)


def check_join_core(a):
    holes = csr_matrix(1 - np.eye(len(a), dtype=int) - a - a.T)
    count, component = connected_components(holes, directed=False)
    if count == 1:
        return False
    k, l = np.flatnonzero(component == 0), np.flatnonzero(component != 0)
    r = a[np.ix_(k, l)]
    u = [i for i in k if not any(np.all(row <= a[i, l]) and np.any(row < a[i, l]) for row in r)]
    v = [j for j in l if not any(np.all(col >= a[k, j]) and np.any(col > a[k, j]) for col in r.T)]
    assert not a[np.ix_(u, k)].any() and not a[np.ix_(v, l)].any()
    core = u + v
    for h in set(range(len(a))) - set(core):
        assert any(np.all(a[core, h] <= a[core, t]) for t in core)
    square_certificate(a[np.ix_(core, core)])
    return True


def check_sharp_separators():
    for q in range(4, 9):
        a = circulant(q + 1, 1)
        holes = 1 - np.eye(len(a), dtype=int) - a - a.T
        for removed in combinations(range(len(a)), q - 3):
            keep = sorted(set(range(len(a))) - set(removed))
            assert connected_components(csr_matrix(holes[np.ix_(keep, keep)]), directed=False)[0] == 1
        keep = np.flatnonzero(holes[0] == 0)
        assert len(a) - len(keep) == q - 2
        assert connected_components(csr_matrix(holes[np.ix_(keep, keep)]), directed=False)[0] > 1


def blocks(a, i):
    x, y = np.flatnonzero(a[i]), np.flatnonzero(a[:, i])
    z = [j for j in range(len(a)) if j != i and not (a[i, j] or a[j, i])]
    return [i], x, y, z


def pivot_values(a):
    parts = [blocks(a, i) for i in range(len(a))]
    four = min(child_value(a, 3, part) for part in parts)
    two = min(child_value(a, 3, [x, z]) for _, x, _, z in parts)
    pooled = child_value(a, 3, [x for _, x, _, _ in parts])
    return four, two, pooled


def panel():
    for r in (1, 2, 3, 5):
        yield f"C{3*r + 1}", circulant(3*r + 1, r)
    fano = np.zeros((14, 14), dtype=int)
    for i, j in np.ndindex(7, 7):
        fano[i, j+7] = (j-i) % 7 in (0, 1, 3)
        fano[j+7, i] = 1 - fano[i, j+7]
    yield "Fano", fano
    yield "A8", complete(matrix([44, 1, 24, 176, 130, 208, 6, 66]), 3, Random(219))
    rows = list(CE)
    for size in range(13, 17):
        yield f"CE{size}", complete(matrix(rows), 3, Random(219))
        rows[1 if size == 13 else size-1] = 1 << size
        rows.append(8)
    yield "prime arc witness", matrix(PRIME)


def planted(n, q, rng):
    a = circulant(n, 1)
    for i, j in combinations(range(rng.randrange(2, n-q+2)), 2):
        a[i, j] = 1
    return complete(a, q, rng)


def mutate(a, q, rng):
    h = a.copy()
    extras = [(i, j) for i, j in zip(*np.nonzero(a)) if j != (i+1) % len(a)]
    if extras:
        count = rng.randint(1, max(2, len(extras)//3)) if len(extras) > 1 else 1
        for i, j in rng.sample(extras, count):
            h[i, j] = 0
    return complete(h, q, rng)


def search_pairs(q, seed, attempts):
    rng, seen, archive = Random(seed), set(), []
    counts, maximum = Counter(), 0.
    for k in range(attempts):
        if not archive or k % 10 < 4:
            n = rng.randint(max(q+2, 7), 20)
            a = planted(n, q, rng) if k % 2 else complete(circulant(n, 1), q, rng)
        else:
            a = mutate(rng.choice(archive)[1], q, rng)
        key = a.tobytes()
        if key in seen:
            continue
        seen.add(key)
        if not is_prime(a):
            continue
        check_support(a, q, prime=False)
        ordinary, paired = root_value(a, q), root_value(a, q, pairs=True)
        counts['prime'] += 1
        counts['binding'] += int(paired > ordinary + 1e-7)
        counts['above_one'] += int(paired > 1 + 1e-7)
        maximum = max(maximum, paired)
        score = (paired if k % 2 else paired - ordinary) + rng.random()*.055
        archive.append((score, a))
        if len(archive) > 35:
            archive.pop(min(range(len(archive)), key=lambda i: archive[i][0]))
    print(f"q={q}", dict(counts), f"maximum={maximum:.9f}")


def search_pivots():
    rng, counts = Random(31155), Counter()
    for k in range(1200):
        n = rng.randint(7, 17)
        a = planted(n, 3, rng) if k % 3 == 0 else complete(circulant(n, 1), 3, rng)
        if not is_prime(a):
            continue
        check_support(a, 3, prime=False)
        counts['join_cores_checked'] += int(check_join_core(a))
        pooled = child_value(a, 3, [np.flatnonzero(row) for row in a])
        counts['pooled_tested'] += 1
        counts['pooled_above_one'] += int(pooled > 1 + 1e-7)
        if k < 300:
            four, two, _ = pivot_values(a)
            counts['fixed_tested'] += 1
            counts['four_above_one'] += int(four > 1 + 1e-7)
            counts['two_above_one'] += int(two > 1 + 1e-7)
    print("pivots", dict(counts))


def search_returns():
    rng, counts = Random(38127), Counter()
    for k in range(1050):
        n = rng.randint(7, 18)
        a = planted(n, 3, rng) if k % 3 == 0 else complete(circulant(n, 1), 3, rng)
        if not is_prime(a):
            continue
        counts['tested'] += 1
        counts['return_above_one'] += int(return_value(a) > 1 + 1e-7)
        if k < 250:
            counts['four_tested'] += 1
            counts['four_above_one'] += int(return_value(a, four_blocks=True) > 1 + 1e-7)
    print("return paths", dict(counts))


def search_sink_pairs():
    rng, seen, archive, counts = Random(54974), set(), [], Counter()
    for k in range(3500):
        if k % 7 < 3 or not archive:
            n = rng.randint(7, 20)
            a = planted(n, 3, rng) if k % 2 else complete(circulant(n, 1), 3, rng)
        else:
            a = mutate(rng.choice(archive)[1], 3, rng)
        if a.tobytes() in seen:
            continue
        seen.add(a.tobytes())
        if not is_prime(a):
            continue
        possible = nonedges(a)
        eligible = sink_pairs(a, possible)
        m = np.eye(len(a)) + 3*a
        value = row_value(np.array([(m[i] + m[j])/2 for i, j in eligible]))
        counts['prime'] += 1
        counts['some_excluded'] += int(len(eligible) < len(possible))
        if value > 1 + 1e-7:
            counts['sink_above_one'] += 1
            counts['free_endpoint_above_one'] += int(return_value(a, free_endpoint=True) > 1 + 1e-7)
        score = (min(value, 2) if k % 2 else 1-len(eligible)/len(possible)) + rng.random()*.09
        archive.append((score, a))
        if len(archive) > 35:
            archive.pop(min(range(len(archive)), key=lambda i: archive[i][0]))
    print("sink and free endpoint", dict(counts))


def arc_search():
    """Optimize positive prices, then check a negative margin with integer arithmetic."""
    originals = matrix(PRIME)[:-1, :-1]
    for targeted, seed, attempts in ((False, 410, 900), (True, 3765, 2000)):
        rng, noise, counts = Random(seed), np.random.default_rng(seed), Counter()
        for k in range(attempts):
            if targeted:
                n = len(originals) + rng.choice((1, 1, 2, 3, 4))
                a = np.zeros((n, n), dtype=int)
                a[:len(originals), :len(originals)] = originals
                a = complete(a, 3, rng)
                if np.max(distances(a)) >= n or not is_prime(a):
                    continue
                base = [8, 8, 1, 1, 1, 1, 1, 1, 1, 9]
                starts = [np.log(np.r_[base, np.full(n-len(base), s)]) + noise.normal(0, .09, n)
                          for s in (.5, 2.5, 9)]
            else:
                n = rng.randint(8, 20)
                if k % 5 == 0:
                    a = np.zeros((10, 10), dtype=int)
                    a[:8, :8] = complete(matrix([44, 1, 24, 176, 130, 208, 6, 66]), 3, Random(219))
                    a[0, 8] = a[8, 9] = a[9, 1] = 1
                    a = complete(a, 3, rng)
                else:
                    a = planted(n, 3, rng) if k % 4 == 0 else complete(circulant(n, 1), 3, rng)
                if not is_prime(a):
                    continue
                n = len(a)
                starts = [noise.normal(0, s, n) for s in (.6, 1.8)]
                equalizer = np.linalg.solve(np.eye(n) + 3*a, np.ones(n))
                if min(equalizer) > 0:
                    starts.append(np.log(equalizer))
            check_support(a, 3, prime=False)
            i, j = np.nonzero(a)

            def weights(logs):
                w = np.exp(np.clip(logs - max(logs), -36, 0))
                return w/w.sum()

            def margin(logs):
                w = weights(logs)
                d, e = a @ w, a.T @ w
                b = w.sum() - w - d - e
                ratio = d[i]**2/d[j]
                return max(np.minimum(e[i] - ratio, b[i] - 2*d[i] + ratio))

            counts['prime'] += 1
            for start in starts:
                counts['starts'] += 1
                fit = minimize(margin, start, method='Nelder-Mead',
                               options={'maxiter': 550 if targeted else 300})
                if fit.fun >= -1e-7:
                    continue
                w = 1 + np.rint(weights(fit.x)*10**6).astype(np.int64)
                d, e = a @ w, a.T @ w
                b = w.sum() - w - d - e
                exact = max(np.minimum(e[i]*d[j] - d[i]**2, (b[i] - 2*d[i])*d[j] + d[i]**2))
                if exact < 0:
                    counts['integer_witnesses'] += 1
                    break
            if targeted and counts['integer_witnesses']:
                break
        print("prime extensions" if targeted else "random arc tests", dict(counts))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--stress', action='store_true')
    parser.add_argument('--arc-search', action='store_true')
    args = parser.parse_args()
    check_arc_witness()
    check_pair_gap()
    check_hall_deficits()
    check_harmonic_marginal()
    check_return_witness()
    check_join_example()
    check_two_cliques()
    check_sharp_separators()
    print("Exact arc, pair, harmonic and join checks passed.")
    for name, graph in panel():
        check_support(graph, 3, prime=False)
        values = [root_value(graph, 3), root_value(graph, 3, pairs=True), *pivot_values(graph)]
        print(name, "prime" if is_prime(graph) else "composite", *(f"{v:.7f}" for v in values))
    if args.stress:
        for settings in ((3, 661, 3800), (4, 662, 2800), (5, 663, 2600)):
            search_pairs(*settings)
        search_pivots()
        search_returns()
        search_sink_pairs()
    if args.arc_search:
        arc_search()
