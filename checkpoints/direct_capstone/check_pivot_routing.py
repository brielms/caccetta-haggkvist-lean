"""Exact pivot witnesses and optional seeded searches for PivotRouting.md."""

import argparse
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import gcd
from random import Random

import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import connected_components, maximum_flow

from check_completed_pivots import (
    PRICE, PRIME, SEVEN, check_support, child_value, circulant, complete, matrix,
    nonedges, panel, planted, root_value, row_value,
)
from check_neighborhood_weights import substitute
from check_separator_transport import FLOW, NINE, TOL, hard, holes


def neighborhoods(relation):
    return [tuple(np.flatnonzero(row)) for row in relation]


def check_mixture(a, permitted, pieces, total):
    parent = np.eye(len(a), dtype=int) + 3*a
    root = np.zeros(len(a), dtype=int)
    for side, counts in pieces:
        assert tuple(side) in permitted
        local = parent[np.ix_(side, side)]
        assert min(counts) >= 0 and max(local.T @ counts) <= sum(counts)
        root[list(side)] += counts
    assert sum(root) == total
    return root, parent.T @ root


def check_nine():
    a = matrix(NINE)
    check_support(a, 3)
    assert hard(a)
    out = neighborhoods(a)
    w = np.array([0, 0, 925, 940, 832, 1039, 868, 970, 936])
    c = w + 3*a @ w
    assert sum(w) == 6510
    for side in out:
        local = a[np.ix_(side, side)]
        sinks = np.flatnonzero(local.sum(axis=0) == len(side)-1)
        if len(sinks):
            assert c[side[sinks[0]]] == 6553
        elif side == (0, 1, 2, 8):
            assert np.all(local.sum(axis=0) == 1) and np.all(local.sum(axis=1) == 1)
            assert sum(c[list(side)]) == 4*6553
        else:
            assert side == (2, 3, 4) and np.all(c[list(side)] == 6553)
    pieces = [
        ((0, 1, 2, 8), [301]*4), ((0, 3, 4), [0, 0, 664]),
        ((2, 7), [627, 0]), ((3, 8), [1060, 0]), ((4, 5), [0, 1381]),
        ((5, 6), [0, 418]), ((6, 7), [0, 1156]),
    ]
    assert max(check_mixture(a, out, pieces, 6510)[1]) == 6553
    extra = neighborhoods(holes(a))[1]
    assert extra == (5, 6, 8)
    pieces = [
        ((2, 3, 4), [2, 1, 4]), ((2, 7), [2, 0]), ((3, 8), [3, 0]),
        ((4, 5), [0, 4]), ((5, 6), [0, 4]), ((6, 7), [0, 4]), (extra, [0, 0, 4]),
    ]
    root, load = check_mixture(a, out + [extra], pieces, 28)
    assert root.tolist() == [0, 0] + [4]*7 and max(load) == 28


def check_harmonic_repair():
    a, w = matrix(PRIME), np.array(PRICE)
    check_support(a, 3)
    d, e, b = a @ w, a.T @ w, holes(a) @ w
    margins = []
    for i in (0, 1):
        side = np.flatnonzero(a[i])
        child_load = (np.eye(len(side), dtype=int) + 3*a[np.ix_(side, side)]).sum(axis=0)
        assert max(child_load) <= len(side)
        transfer = sum(Fraction(int(d[i]**2), int(d[j])) for j in side) / len(side)
        margins.append((int(e[i])-transfer, int(b[i]-2*d[i])+transfer))
    assert margins == [(Fraction(-2, 7), Fraction(2, 7)), (Fraction(74, 11), Fraction(-8, 11))]
    assert tuple((4*x+y)/5 for x, y in zip(*margins)) == (Fraction(86, 77), Fraction(32, 385))


def check_critical_margins():
    # A directed n-cycle has first critical coefficient s=n-1.
    # The transport theorem needs only the strict proper cuts, which these
    # cycles realize. At a higher cutoff their proper children are acyclic.
    for n in range(4, 10):
        closed = np.eye(n, dtype=int) + circulant(n, 1)
        s = n-1
        for u in range(n):
            sources = np.flatnonzero(np.arange(n) != u)
            heads = np.flatnonzero(closed[u] == 0)
            relation = closed[np.ix_(sources, heads)]
            for size in range(1, len(sources)):
                for subset in combinations(range(len(sources)), size):
                    assert s*np.any(relation[list(subset)], axis=0).sum() > (s-1)*size
            # Reserve one unit on every allowed incidence before routing.
            network = np.zeros((2*n+2, 2*n+2), dtype=np.int64)
            network[-2, sources] = (s-1) - relation.sum(axis=1)
            network[n+heads, -1] = s - relation.sum(axis=0)
            network[np.ix_(sources, n+heads)] = n*n*relation
            res = maximum_flow(csr_matrix(network), 2*n, 2*n+1)
            assert res.flow_value == network[-2].sum()
            routed = relation + res.flow[np.ix_(sources, n+heads)].toarray()
            assert np.all(routed.sum(axis=1) == s-1) and np.all(routed.sum(axis=0) == s)
            assert np.array_equal(routed > 0, relation > 0)


def square_incidences(arcs, diagonals, a):
    for d, (u, h) in enumerate(diagonals):
        for e, (i, j) in enumerate(arcs):
            if ((i == u and a[j, h]) or (i == h and a[j, u])
                    or (j == u and a[h, i]) or (j == h and a[u, i])):
                yield e, d


def subset_weights(vertices, w):
    return [sum(w[i] for i in subset) for size in range(len(vertices)+1)
            for subset in combinations(vertices, size)]


def check_square_matching():
    cases = [
        (FLOW, [85, 70, 109, 40, 34, 121, 22], 397),
        ([44, 1, 24, 176, 130, 208, 6, 66],
         [2771, 2621, 716, 1241, 2165, 764, 923, 302], 10934),
    ]
    for masks, weights, constant in cases:
        a, w = matrix(masks), np.array(weights)
        check_support(a, 3)
        assert np.all(w + 3*a @ w == constant)
        arcs, diagonals = list(zip(*np.nonzero(a))), nonedges(a)
        m = len(arcs)
        supply = [w[i]*w[j] for i, j in arcs]
        n = m + len(diagonals) + 2
        graph = np.zeros((n, n), dtype=np.int64)
        graph[-2, :m] = supply
        for k, (u, h) in enumerate(diagonals, m):
            graph[k, -1] = 2*w[u]*w[h]
        for e, d in square_incidences(arcs, diagonals, a):
            graph[e, m+d] = supply[e]
        assert maximum_flow(csr_matrix(graph), n-2, n-1).flow_value == sum(supply)
        if masks == FLOW:
            assert (a @ w)[4] == 121 and (holes(a) @ w)[4] == 92
        for u, h in diagonals:
            left, right = np.flatnonzero(a[u]*a[:, h]), np.flatnonzero(a[h]*a[:, u])
            assert len(left) and len(right) and np.all(holes(a)[np.ix_(left, right)])
            x, y = w[left].sum(), w[right].sum()
            demand = (w[u]+w[h])*(x+y)
            capacity = 2*(w[u]*w[h]+x*y)
            left_weights, right_weights = subset_weights(left, w), subset_weights(right, w)
            fits = all((w[u]+w[h])*(r+z) <= 2*(w[u]*w[h]+r*y+x*z-r*z)
                       for r in left_weights for z in right_weights)
            assert fits == (demand <= capacity)
            if len(a) == 8 and (u, h) == (0, 6):
                assert (demand, capacity) == (12504190, 9120154)


def check_routing(a, q, w):
    """Exercise all successor cuts and each possible location of the extra supply."""
    n = len(a)
    d, out = a @ w, neighborhoods(a)
    costs = w + q*d
    for u, side in enumerate(out):
        if not side or costs[u] > min(costs[list(side)]):
            continue
        x = np.zeros(n, dtype=bool)
        x[list(side)] = True
        for size in range(1, len(side)+1):
            for subset in combinations(side, size):
                reached = np.any(a[list(subset)], axis=0)
                missed = x & ~reached
                missed[list(subset)] = False
                assert not reached[u]
                assert q*w[reached & ~x].sum() >= (q-1)*w[list(subset)].sum() + w[u] + q*w[missed].sum()
        for marked in side:
            network = np.zeros((2*n+2, 2*n+2), dtype=np.int64)
            for j in side:
                network[-2, j] = (q-1)*w[j] + (w[u] if j == marked else 0)
                network[j, n+np.flatnonzero(a[j] & ~x)] = q*sum(w) + 1
            network[n:2*n, -1] = q*w
            value = maximum_flow(csr_matrix(network), 2*n, 2*n+1).flow_value
            assert value == network[-2].sum()

    def check_path(path):
        if len(path) < q-1:
            for j in out[path[-1]]:
                check_path(path + [j])
            return
        protected = {path[0]}
        missed = 0
        for i, j in zip(path, path[1:]):
            block = {h for h in out[i] if h == j or a[h, j]}
            assert protected.isdisjoint(block)
            protected.update(block)
            missed += d[i] - sum(w[h] for h in block)
        last = out[path[-1]]
        assert protected.isdisjoint(last) and not a[np.ix_(last, list(protected))].any()
        t = min(costs)
        rhs = q*(q-1)*w[path[0]] - q*sum(w[i] for i in path[1:-1])
        rhs -= (q-1)*w[path[-1]] + t + q*q*missed
        assert q*q*(sum(w)-t) >= rhs

    for u in range(n):
        check_path([u])


def proposal(k, rng, archive):
    if k % 12 in (0, 1):
        base = matrix(rng.choice([SEVEN, PRIME, NINE, FLOW, [2, 20, 8, 17, 32, 5]]))
        if k % 12 == 0:
            marked = rng.sample(range(len(base)), rng.randint(1, 3))
            blocks = [circulant(rng.choice([4, 7]), 1) if i in marked
                      else np.zeros((1, 1), dtype=int) for i in range(len(base))]
            base = substitute(base, blocks)
            pad = 2
        else:
            pad = rng.randint(1, 3)
        return complete(np.pad(base, ((0, pad), (0, pad))), 3, rng)
    if k % 12 < 6 or not archive:
        n = rng.randint(7, 19)
        return planted(n, 3, rng) if k % 2 else complete(circulant(n, 1), 3, rng)
    a = rng.choice(archive)[1].copy()
    edges = list(zip(*np.nonzero(a)))
    for i, j in rng.sample(edges, rng.randint(1, max(2, len(edges)//6))):
        a[i, j] = 0
    return complete(a, 3, rng)


def search(seed, attempts):
    rng, seen, archive, counts = Random(seed), set(), [], Counter()
    for k in range(attempts):
        a = proposal(k, rng, archive)
        key = a.tobytes()
        if key in seen:
            continue
        seen.add(key)
        if not hard(a):
            continue
        counts["graphs"] += 1
        ordinary = root_value(a, 3)
        pair = root_value(a, 3, pairs=True)
        counts["pair_gap"] += int(pair > ordinary + TOL)
        counts["pair_above_one"] += int(pair > 1 + TOL)
        # Each marked vertex is a sink of at least one outgoing child.
        terminal = np.flatnonzero(np.any(a.astype(bool) & (a @ a.T == 0), axis=0))
        rows = np.eye(len(a)) + 3*a
        singletons = row_value(rows[terminal]) if len(terminal) else 3
        out = neighborhoods(a)
        value = child_value(a, 3, out) if singletons > 1 + TOL else singletons
        if value > 1 + TOL:
            counts["out_above_one"] += 1
            second = neighborhoods(holes(a))
            counts["out_second_above_one"] += int(child_value(a, 3, out + second) > 1 + TOL)
            counts["out_in_above_one"] += int(child_value(a, 3, out + neighborhoods(a.T)) > 1 + TOL)
            counts["one_extra_insufficient"] += int(all(
                child_value(a, 3, out + [part]) > 1 + TOL for part in second if part))
        score = (min(singletons, 1.5), value-ordinary, 1-len(terminal)/len(a), pair-ordinary)[k % 4]
        archive.append((score + .035*rng.random(), a))
        if len(archive) > 48:
            archive.pop(min(range(len(archive)), key=lambda i: archive[i][0]))
    print(seed, dict(counts), flush=True)


def reduce_candidate(a, rng, q=3):
    """Produce samples by recompleting after removing dominated vertices."""
    while len(a) > 3:
        count, labels = connected_components(csr_matrix(a), directed=True, connection="strong")
        if count > 1:
            keep = max((np.flatnonzero(labels == k) for k in range(count)), key=len)
        else:
            dominated = [i for i, j in zip(*np.nonzero(a))
                         if np.all(a[j] <= a[i]) and np.all(a[:, i] <= a[:, j])]
            if not dominated:
                break
            keep = np.flatnonzero(np.arange(len(a)) != rng.choice(dominated))
        a = complete(a[np.ix_(keep, keep)], q, rng)
    return a


def flat_weights(a, q):
    from sympy import Matrix, ones

    m = Matrix(np.eye(len(a), dtype=int) + q*a)
    x, den = m.to_DM().solve_den(ones(len(a), 1).to_DM())
    nums = [int(v) * (1 if den > 0 else -1) for v in x.to_Matrix()]
    divisor = gcd(*nums)
    w = [v//divisor for v in nums]
    values = m*Matrix(w)
    assert len(set(values)) == 1
    return w, int(values[0])


def square_candidates(attempts, counts, q=3, seed=79467):
    rng, seen = Random(seed), set()
    archive = ([matrix(x) for x in (SEVEN, PRIME, NINE, FLOW, [44, 1, 24, 176, 130, 208, 6, 66])]
               if q == 3 else [])
    archive += [circulant(q*r+1, r) for r in (1, 2, 3, 4)]
    seeds = len(archive)
    for k in range(attempts):
        if k % 6 in (3, 4):
            n = rng.randint(max(7, q+3), 22)
            a = planted(n, q, rng) if k % 6 == 3 else complete(circulant(n, 1), q, rng)
        else:
            a = rng.choice(archive).copy()
            if k % 6 == 5:
                if len(a) > 18:
                    continue
                u, fiber = rng.randrange(len(a)), rng.choice([circulant(q+1, 1), circulant(2*q+1, 2)])
                a = substitute(a, [fiber if i == u else np.zeros((1, 1), dtype=int)
                                   for i in range(len(a))])
                deletions = rng.randint(1, 5)
            else:
                if k % 6 != 1 and len(a) < 22:
                    pad = rng.randrange(1, 4)
                    a = np.pad(a, ((0, pad), (0, pad)))
                deletions = rng.randint(1, min(7, int(a.sum())))
            for i, j in rng.sample(list(zip(*np.nonzero(a))), deletions):
                a[i, j] = 0
            a = complete(a, q, rng)
        a = reduce_candidate(a, rng, q)
        key = a.tobytes()
        if key in seen or len(a) <= q or not hard(a):
            continue
        seen.add(key)
        counts["prime_completions"] += 1
        w, constant = flat_weights(a, q)
        if min(w) <= 0:
            continue
        counts["positive_equalizers"] += 1
        yield a, w, constant
        archive.append(a)
        if len(archive) > 60:
            archive.pop(rng.randrange(seeds, len(archive)))


def square_search(attempts):
    # Arbitrary precision matters: capacities are products of equalizer numerators.
    import networkx as nx

    counts = Counter()
    for a, w, _ in square_candidates(attempts, counts):
        arcs, diagonals = list(zip(*np.nonzero(a))), nonedges(a)
        graph = nx.DiGraph()
        demand = [w[i]*w[j] for i, j in arcs]
        for e, amount in enumerate(demand):
            graph.add_edge("start", e, capacity=amount)
        for d, (u, h) in enumerate(diagonals, len(arcs)):
            graph.add_edge(d, "end", capacity=2*w[u]*w[h])
        for e, d in square_incidences(arcs, diagonals, a):
            graph.add_edge(e, len(arcs)+d, capacity=demand[e])
        if nx.maximum_flow_value(graph, "start", "end") < sum(demand):
            print("deficient square cut", [sum(int(v) << j for j, v in enumerate(row))
                                           for row in a], w)
            raise AssertionError("square matching below total arc demand")
    print("square matching", dict(counts), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stress", action="store_true")
    parser.add_argument("--square-stress", action="store_true")
    args = parser.parse_args()
    check_nine()
    check_harmonic_repair()
    check_critical_margins()
    check_square_matching()
    for q, a in ([(3, a) for _, a in panel()] + [(3, matrix(NINE)), (3, matrix(FLOW))]
                 + [(q, circulant(q*r+1, r)) for q in (4, 5) for r in (1, 2, 3)]):
        for price in (np.ones(len(a), dtype=int), np.arange(1, len(a)+1)):
            check_routing(a, q, price)
    print("Exact pivot, transport, path and harmonic checks passed.", flush=True)
    if args.stress:
        search(92663, 5000)
        search(95359, 7500)
    if args.square_stress:
        square_search(7000)
