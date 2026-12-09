"""Integer witnesses and seeded LP searches for SeparatorTransport.md."""

import argparse
from collections import Counter
from itertools import combinations
from random import Random

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import connected_components

from check_completed_pivots import (
    PRIME, SEVEN, check_support, circulant, complete, distances, is_prime, matrix,
    mutate, nonedges, panel, planted, return_value, root_value, row_value, sink_pairs,
)
from check_neighborhood_weights import substitute


NINE = [26, 28, 264, 48, 96, 192, 132, 263, 25]
FLOW = [18, 4, 88, 17, 32, 66, 9]
CUT = [62, 4, 8, 112, 34, 66, 130, 23]
TOL = 1e-7


def holes(a):
    return 1 - np.eye(len(a), dtype=int) - a - a.T


def hard(a):
    h = holes(a)
    if connected_components(csr_matrix(h), directed=False)[0] != 1:
        return False
    # In a connected graph the distances from vertex zero two-color a
    # bipartite graph. An edge within one parity certifies an odd cycle.
    parity = distances(h)[0] % 2
    return (np.any(h & (parity[:, None] == parity))
            and np.max(distances(a)) < len(a) and is_prime(a))


def return_sides(a, s, v):
    return np.flatnonzero(a[s] * a[:, v]), np.flatnonzero(a[v] * a[:, s])


def budget_rows(a):
    """Twice the endpoint price, with the entire sink-side return set paid."""
    n = len(a)
    eye = np.eye(n, dtype=int)
    costs = eye + 3*a
    rows = set()
    for s, v in nonedges(a):
        left, right = return_sides(a, s, v)
        for side, opposite in ((left, right), (right, left)):
            charge = eye[side].sum(axis=0)
            for x in side:
                if a[x, side].any():
                    continue
                for y in opposite:
                    rows.add(tuple(charge + 3*a[x] + costs[y]))
    return np.array(sorted(rows), dtype=int).reshape(-1, n)


def check_greedy():
    cases = [
        ("union", [10, 36, 72, 16, 98, 68, 1], [25, 8, 9, 6, 2, 0, 8], (1, 6), 118),
        ("sum", SEVEN, [5, 0, 0, 0, 0, 3, 0], (2, 4), 18),
        ("lex", [270, 4, 8, 1424, 4066, 2247, 2439, 2306, 514, 3110, 2274, 7],
         [0, 17, 18, 15, 0, 0, 0, 2, 6, 0, 8, 0], (2, 7), 134),
    ]
    for rule, masks, nums, expected, price in cases:
        a, w = matrix(masks), np.array(nums)
        check_support(a, 3)
        assert hard(a)
        closed = np.eye(len(a), dtype=int) + a.T
        b, costs = closed @ w, w + 3*a @ w
        scores = {}
        for s, v in nonedges(a):
            union = np.maximum(closed[s], closed[v]) @ w
            if rule == "lex":
                scores[s, v] = max(b[s], b[v]), union
            else:
                scores[s, v] = union if rule == "union" else b[s] + b[v]
        assert [e for e in scores if scores[e] == max(scores.values())] == [expected]
        s, v = expected
        x, y = return_sides(a, s, v)
        assert min(len(x), len(y)) == 1  # Certify the singleton, leave the other side free.
        assert min(costs[x]) + min(costs[y]) == costs[s] + costs[v] == price > 2*sum(w)
        assert min(budget_rows(a) @ w) <= 2*sum(w)


def check_stationary():
    a = matrix(FLOW)
    check_support(a, 3)
    assert hard(a)
    w = np.array([6, 4, 0, 0, 5, 0, 16])
    potential = np.array([0, -1, -30, 0, 0, -28, -1])
    costs = w + 3*a @ w
    i, j = np.nonzero(a)
    assert min(costs[i] + potential[i] - potential[j]) == 33 > sum(w) == 31
    flow = np.zeros(a.shape, dtype=int)
    for i, j, amount in [(0, 4, 6), (1, 2, 3), (2, 3, 2), (2, 4, 1), (3, 4, 8),
                         (4, 5, 15), (5, 1, 3), (5, 6, 12), (6, 0, 6), (6, 3, 6)]:
        assert a[i, j]
        flow[i, j] = amount
    p = flow.sum(axis=0)
    assert np.array_equal(p, flow.sum(axis=1))
    assert sum(p) == 62 and max(p + 3*a.T @ p) == 66
    assert all(np.any(a[j] > a[i]) and np.any(a[:, i] > a[:, j])
               for i, j in zip(*np.nonzero(a)))
    p = np.zeros(7, dtype=int)
    two = a @ a
    for i, j in [(1, 4), (3, 5)]:
        assert holes(a)[i, j] and two[i, j] and two[j, i]
        p[[i, j]] += 1
    assert (p + 3*a.T @ p).tolist() == [3, 4, 3, 1, 4, 4, 3]
    tested = 0
    for size in range(1, len(a)+1):
        for subset in combinations(range(len(a)), size):
            side = list(subset)
            b = a[np.ix_(side, side)]
            if np.max(distances(b)) >= size:
                continue
            undirected = b+b.T
            parity = distances(undirected)[0] % 2
            if np.any(undirected & (parity[:, None] == parity)):
                continue
            tested += 1
            outside = set(range(len(a))) - set(side)
            assert any(all(np.any(a[side, h] > a[side, v]) for v in side) for h in outside)
    assert tested == 13


def profiles(a, q, k, l, boundary):
    dist = np.minimum(distances(a), q-1)
    survivors = set(range(len(a)))
    for side, opposite in ((k, l), (l, k)):
        for i in side:
            for j in side:
                if not (np.all(a[j, opposite] <= a[i, opposite])
                        and np.any(a[j, opposite] < a[i, opposite])):
                    continue
                allowed = (np.all(dist[i, boundary] <= dist[j, boundary])
                           and np.all(dist[boundary, j] <= dist[boundary, i]))
                dominated = a[i, j] and np.all(a[j] <= a[i]) and np.all(a[:, i] <= a[:, j])
                assert bool(allowed) == bool(dominated)
                if allowed:
                    survivors.discard(i)
    return sorted(survivors)


def separator_partitions(a):
    """All cuts with a full component on each side, including every way to group components."""
    n, h = len(a), holes(a)
    for size in range(1, n-1):
        for boundary in combinations(range(n), size):
            t = np.array(boundary)
            rest = np.array(sorted(set(range(n)) - set(boundary)))
            count, labels = connected_components(csr_matrix(h[np.ix_(rest, rest)]), directed=False)
            if count == 1:
                continue
            blocks = [rest[labels == i] for i in range(count)]
            full = [h[np.ix_(t, block)].any(axis=1).all() for block in blocks]
            if sum(full) < 2:
                continue
            for code in range(1, 1 << count, 2):  # Put component zero on the first side.
                first = [j for j in range(count) if code >> j & 1]
                other = [j for j in range(count) if not (code >> j & 1)]
                if any(full[j] for j in first) and any(full[j] for j in other):
                    yield np.concatenate([blocks[j] for j in first]), np.concatenate(
                        [blocks[j] for j in other]), t


def naive_core(a, k, l, boundary):
    retained = list(boundary)
    for side, opposite in ((k, l), (l, k)):
        rows = a[np.ix_(side, opposite)]
        for i, row in zip(side, rows):
            if not np.any(np.all(rows <= row, axis=1) & np.any(rows < row, axis=1)):
                retained.append(i)
    return sorted(retained)


def check_cut():
    a = matrix(CUT)
    check_support(a, 3)
    assert hard(a)
    k, l, t = np.array([0, 2, 4, 5, 6, 7]), np.array([1]), np.array([3])
    assert any(set(s) == set(t) and {frozenset(x), frozenset(y)} == {frozenset(k), frozenset(l)}
               for x, y, s in separator_partitions(a))
    core = naive_core(a, k, l, t)
    assert core == [1, 2, 3]
    m = np.eye(8, dtype=int) + 3*a
    p, w = np.array([7, 6, 9]), np.array([0, 0, 9, 6, 7, 0, 0, 0])
    assert sum(p) == sum(w) == 22 and max(m[core].T @ p) == min(m[core] @ w) == 27
    keep = profiles(a, 3, k, l, t)
    assert keep == list(range(1, 8))
    p = np.array([0, 7, 7, 7, 2, 1, 4, 0])
    assert max(m.T @ p) == sum(p) == 28


def cliques(a):
    """Yield every nonempty transitive clique, including singletons."""
    adjacent = a + a.T

    def extend(prefix, candidates):
        for k, vertex in enumerate(candidates):
            clique = prefix + [vertex]
            yield clique
            later = [u for u in candidates[k+1:] if adjacent[vertex, u]]
            yield from extend(clique, later)

    yield from extend([], list(range(len(a))))


def check_hall_bounds(a, p, q):
    """Check the cut and double-layer estimates with integer numerators."""
    h = holes(a)
    keep = np.flatnonzero(p)
    sub = a[np.ix_(keep, keep)]
    dist = distances(sub)
    loads = p + q*a.T @ p
    high, low = max(loads), min(loads[keep])
    assert 9*low >= 8*high
    for k, b in enumerate(keep):
        s1 = sum(p[keep[dist[:, k] == 1]])
        s3 = sum(p[keep[(dist[:, k] >= 1) & (dist[:, k] <= 3)]])
        assert 80**2*q*(s3-s1) >= 139*(80*low-21*q*s1)
    for local in cliques(sub):
        clique = keep[local]
        ordered = sorted(clique, key=lambda u: -sum(a[u, clique]))
        b, d = ordered[0], ordered[-1]
        neighbors = h[clique].any(axis=0)
        gap = sum(p[neighbors]) - sum(p[clique])
        assert gap > 0
        middle = (~neighbors) & a[b].astype(bool) & a[:, d].astype(bool)
        middle[clique] = False
        extra = p[middle].sum() + p @ (neighbors * (a[b] + a[:, d]))
        assert q*gap == q*(h[b] @ p + extra) + loads[b] - loads[d] - p[b] - (q-1)*p[d]


def check_nearly_equal():
    for q in (4, 5, 8):
        for r in (1, 2, 3):
            a = circulant(q*r+1, r)
            p = np.arange(len(a)) % 3 + 20
            check_hall_bounds(a, p, q)
        # A second cycle with zero mass tests heads off the support.
        base = circulant(q+1, 1)
        a = np.zeros((2*len(base), 2*len(base)), dtype=int)
        a[:len(base), :len(base)] = a[len(base):, len(base):] = base
        a[0, len(base)] = 1
        check_hall_bounds(a, np.r_[np.ones(len(base), dtype=int), np.zeros(len(base), dtype=int)], q)


def stationary_value(a, q, relation, renewal=False):
    """Minimize peak head load (or peak renewal debt) over normalized circulations."""
    i, j = np.nonzero(relation)
    n, eye = len(a), np.eye(len(a))
    if renewal:
        dist = distances(a)
        returns = np.min(np.where(a, 1 + dist.T, 2*n+1), axis=1)
        gap = dist[j].copy()
        gap[np.arange(len(j)), j] = returns[j]
        costs = a[i] * (q + (j[:, None] == np.arange(n)) - gap)
    else:
        costs = (eye + q*a)[i]
    balance = np.c_[(eye[i] - eye[j]).T, np.zeros(n)]
    norm = np.r_[np.ones(len(i)), 0]
    result = linprog(np.r_[np.zeros(len(i)), 1], A_ub=np.c_[costs.T, -np.ones(n)],
                     b_ub=np.zeros(n), A_eq=np.vstack((balance, norm)), b_eq=np.r_[np.zeros(n), 1],
                     bounds=[(0, None)]*len(i) + [(None, None)])
    assert result.success, result.message
    return result.fun


def search_budget(seed, attempts):
    rng, seen, archive = Random(seed), set(), []
    counts, high = Counter(), 0.
    for k in range(attempts):
        if archive and k % 6 >= 2:
            a = mutate(rng.choice(archive)[1], 3, rng)
        else:
            n = rng.randint(7, 20)
            a = planted(n, 3, rng) if k % 2 else complete(circulant(n, 1), 3, rng)
        key = a.tobytes()
        if key in seen:
            continue
        seen.add(key)
        if not hard(a):
            continue
        value = row_value(budget_rows(a)/2)
        counts["tested"] += 1
        high = max(high, value)
        if value > 1 + TOL:
            counts["budget_above_one"] += 1
            m = np.eye(len(a)) + 3*a
            pairs = sink_pairs(a, nonedges(a))
            sink = row_value(np.array([(m[i]+m[j])/2 for i, j in pairs]))
            if sink > 1 + TOL:
                counts["sink_above_one"] += 1
                counts["free_above_one"] += int(return_value(a, free_endpoint=True) > 1 + TOL)
            if counts["budget_above_one"] == 1:
                print("first budget witness", [sum(int(x) << j for j, x in enumerate(row)) for row in a])
        gap = value - root_value(a, 3, pairs=True)
        score = (value if k % 2 else gap) + .04*rng.random()
        archive.append((score, a))
        if len(archive) > 35:
            archive.pop(min(range(len(archive)), key=lambda j: archive[j][0]))
    print("budget", seed, dict(counts), f"maximum={high:.10f}")


def search_extensions(seed, attempts):
    """Mutate the named counterexamples, using asymmetric extensions and cyclic blocks."""
    rng, seen, archive, counts = Random(seed), set(), [], Counter()
    bases = [matrix(x) for x in (SEVEN, PRIME, NINE, [2, 20, 8, 17, 32, 5])]
    for k in range(attempts):
        if k % 9 < 3:
            base = rng.choice(bases)
            if k % 9 == 2:
                marked = rng.sample(range(len(base)), rng.randint(1, 3))
                blocks = [circulant(rng.choice([4, 7]), 1) if i in marked
                          else np.zeros((1, 1), dtype=int) for i in range(len(base))]
                base = complete(substitute(base, blocks), 3, rng)
                padding = 2
            else:
                padding = rng.choice([1, 1, 2, 3])
            a = complete(np.pad(base, ((0, padding), (0, padding))), 3, rng)
        elif k % 9 in (3, 4) or not archive:
            n = rng.randint(7, 22)
            a = planted(n, 3, rng) if k % 2 else complete(circulant(n, 1), 3, rng)
        else:
            a = rng.choice(archive)[1].copy()
            edges = list(zip(*np.nonzero(a)))
            for i, j in rng.sample(edges, rng.randint(1, max(2, len(edges)//6))):
                a[i, j] = 0
            a = complete(a, 3, rng)
        key = a.tobytes()
        if key in seen:
            continue
        seen.add(key)
        if not hard(a):
            continue
        m = np.eye(len(a)) + 3*a
        all_pairs = nonedges(a)
        allowed = sink_pairs(a, all_pairs)
        value = row_value(np.array([(m[i]+m[j])/2 for i, j in sorted(allowed)]))
        counts["tested"] += 1
        if value > 1 + TOL:
            counts["sink_above_one"] += 1
            counts["free_above_one"] += int(return_value(a, free_endpoint=True) > 1 + TOL)
            if counts["sink_above_one"] == 1:
                print("first sink witness", [sum(int(x) << j for j, x in enumerate(row)) for row in a])
        score = (value, 1-len(allowed)/len(all_pairs), value-root_value(a, 3, pairs=True))[k % 3]
        archive.append((score + .09*rng.random(), a))
        if len(archive) > 40:
            archive.pop(min(range(len(archive)), key=lambda j: archive[j][0]))
    print("targeted extensions", seed, dict(counts))


def search_transport():
    rng, counts = Random(43972), Counter()
    for k in range(1400):
        n = rng.randint(7, 18)
        a = planted(n, 3, rng) if k % 4 == 0 else complete(circulant(n, 1), 3, rng)
        if not hard(a):
            continue
        counts["tested"] += 1
        for name, relation in [("arcs", a), ("two", a @ a > 0)]:
            counts[name + "_above_one"] += int(stationary_value(a, 3, relation) > 1 + TOL)
    print("stationarity", dict(counts))
    rng, renewal_counts = Random(43972), Counter()
    for k in range(800):
        n = rng.randint(7, 19)
        a = planted(n, 3, rng) if k % 2 else complete(circulant(n, 1), 3, rng)
        if hard(a):
            renewal_counts["tested"] += 1
            renewal_counts["arc_pays"] += int(stationary_value(a, 3, a) <= 1 + TOL)
            renewal_counts["renewal_pays"] += int(stationary_value(a, 3, a, renewal=True) <= TOL)
    print("renewal", dict(renewal_counts))
    for name, a in list(panel()) + [("seven", matrix(SEVEN)), ("nine", matrix(NINE))]:
        print(name, "arc / two-step / sink budget",
              *(round(x, 9) for x in (stationary_value(a, 3, a),
                    stationary_value(a, 3, a @ a > 0), row_value(budget_rows(a)/2))))


def search_separators():
    rng, counts = Random(3951), Counter()
    for k in range(220):
        n = rng.randint(7, 11)
        q = (3, 3, 4, 5)[k % 4]
        a = complete(circulant(n, 1), q, rng)
        if not hard(a):
            continue
        m = np.eye(n) + q*a
        optimum = row_value(m)
        for left, right, cut in separator_partitions(a):
            keep = profiles(a, q, left, right, cut)
            counts[q, "partitions"] += 1
            if len(keep) < n:
                counts[q, "pruned"] += 1
                assert abs(row_value(m[keep]) - optimum) < TOL
            naive = naive_core(a, left, right, cut)
            counts[q, "naive_above_one"] += int(row_value(m[naive]) > 1 + TOL)
    print("separators", dict(sorted(counts.items())))


def stretch(a, lengths):
    n = sum(lengths)
    graph = np.zeros((n, n), dtype=int)
    ends = np.cumsum(lengths) - 1
    starts = np.r_[0, ends[:-1]+1]
    for start, end in zip(starts, ends):
        vertices = np.arange(start, end)
        graph[vertices, vertices+1] = 1
    i, j = np.nonzero(a)
    graph[ends[i], starts[j]] = 1
    return graph


def search_pairs(q, seed, attempts):
    rng, seen, archive, counts = Random(seed), set(), [], Counter()
    bases = [matrix(x) for x in (SEVEN, NINE, FLOW)] + [circulant(7, 2), circulant(4, 1)]
    for k in range(attempts):
        if archive and k % 7 >= 3:
            a = rng.choice(archive)[1].copy()
            edges = list(zip(*np.nonzero(a)))
            for i, j in rng.sample(edges, rng.randint(1, max(2, len(edges)//5))):
                a[i, j] = 0
            a = complete(a, q, rng)
        elif k % 12:
            base = rng.choice(bases)
            a = stretch(base, [rng.choice([1, 1, 1, 2, 2, 3]) for _ in base])
            if np.min(distances(a).T[a.astype(bool)]) < q:
                continue
            a = complete(a, q, rng)
        else:
            a = planted(rng.randint(q+3, 24), q, rng)
        key = a.tobytes()
        if key in seen:
            continue
        seen.add(key)
        if not hard(a):
            continue
        n = len(a)
        m = np.eye(n) + q*a
        result = linprog(np.r_[np.zeros(n), 1], A_ub=np.c_[m.T, -np.ones(n)],
                         b_ub=np.zeros(n), A_eq=[np.r_[np.ones(n), 0]], b_eq=[1])
        assert result.success
        p, t = result.x[:-1], result.fun
        gap = root_value(a, q, pairs=True) - t
        counts["tested"] += 1
        loads = m.T @ p
        counts["selected_optimum_nearly_equal"] += int(min(loads[p > TOL]) >= 8*t/9-TOL)
        counts["gap"] += int(gap > TOL)
        score = gap + .12*(max(p - holes(a) @ p) if k % 4 else t) + .014*rng.random()
        archive.append((score, a))
        if len(archive) > 36:
            archive.pop(min(range(len(archive)), key=lambda j: archive[j][0]))
    print("fair-pair optima", q, dict(counts))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stress", choices=["budget", "extensions", "transport", "separators", "pairs", "all"])
    args = parser.parse_args()
    check_greedy()
    check_stationary()
    check_cut()
    check_nearly_equal()
    print("exact coverage, flow, separator and near-equal Hall checks passed")
    if args.stress in ("budget", "all"):
        search_budget(7551, 8000)
        search_budget(3765, 5800)
    if args.stress in ("extensions", "all"):
        search_extensions(7551, 6000)
        search_extensions(3765, 4000)
    if args.stress in ("transport", "all"):
        search_transport()
    if args.stress in ("separators", "all"):
        search_separators()
    if args.stress in ("pairs", "all"):
        search_pairs(4, 41817, 3500)
        search_pairs(5, 51817, 3500)
