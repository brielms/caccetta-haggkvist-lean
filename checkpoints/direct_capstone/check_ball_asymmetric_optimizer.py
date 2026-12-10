"""Exact checks for BallAsymmetricOptimizer.md; use --stress for the weighted LPs."""

import argparse
from itertools import product

import numpy as np
from scipy.optimize import linprog

from check_ball_blowup_envelope import ball_relation
from check_ball_erosion import FRAGMENT_NINE, all_images
from check_completed_pivots import PRIME, SEVEN, complete
from check_cyclic_overlap import members
from check_cyclic_pivots import bit_rows
from check_neighborhood_weights import circulant, matrix, substitute
from check_predecessor_cuts import union_rows
from check_separator_transport import NINE


def transpose(rows):
    return [sum(1 << j for j, row in enumerate(rows) if row >> i & 1) for i in range(len(rows))]


def compose(left, right):
    return [union_rows(right, row) for row in left]


def size(rows):
    return sum(row.bit_count() for row in rows)


def split(a, b):
    n = len(a)
    full = (1 << n)-1
    assert b == [full ^ (row | (1 << i)) for i, row in enumerate(transpose(a))]
    c = compose(a, b)
    assert c == compose(b, a)
    ct = transpose(c)
    uncovered_arcs = [a[i] & ~c[i] for i in range(n)]
    cold = [a[i] & ~ct[i] for i in range(n)]
    free = [row | (1 << i) for i, row in enumerate(transpose(cold))]
    assert all(x.bit_count() <= 1 for x in uncovered_arcs+transpose(uncovered_arcs))
    assert [full ^ row for row in c] == [x | y for x, y in zip(uncovered_arcs, free)]
    assert all(not (row & ~cold[i]) for i, row in enumerate(compose(cold, cold)))
    for v in range(n):
        orbit = [v]
        while uncovered_arcs[orbit[-1]]:
            successor = uncovered_arcs[orbit[-1]].bit_length()-1
            if successor == v:
                outside = full ^ sum(1 << u for u in orbit)
                for x in members(outside):
                    assert len({(a[u] >> x & 1, a[x] >> u & 1) for u in orbit}) == 1
                if not outside:
                    for j in range(n):
                        assert a[orbit[j]] == sum(1 << orbit[(j+k+1) % n] for k in range(a[orbit[j]].bit_count()))
                break
            orbit.append(successor)
    return uncovered_arcs, cold, free


def check_optimizers(a, b, q, exhaust_ties):
    n = len(a)
    arcs, cold, free = split(a, b)
    inc, at, ct = transpose(arcs), transpose(a), transpose(cold)
    essential = [(p, j) for p, row in enumerate(arcs) for j in members(row)]
    if exhaust_ties:
        choices = product(range(3), repeat=len(essential))
    else:
        choices = [(k,)*len(essential) for k in range(3)]
        choices += [tuple((j+1) % 3 for _, j in essential)]
    for modes in choices:
        left, right = free.copy(), transpose(free)
        activated = set()
        for choice, (p, j) in zip(modes, essential):
            if choice == 1:
                left[p] |= 1 << j
            if choice == 2:
                right[j] |= 1 << p
            if choice:
                activated.add(j)
        l = compose(at, left)
        r = compose(right, b)
        assert all(not (x & y) for x, y in zip(l, r))
        objective = size(left)+size(right)+n*n-size(l)-size(r)
        assert objective == 2*size(free)+n
        ll = compose(transpose(b), l)
        rr = compose(r, a)
        margin = size(left)+size(right)+size(ll)+size(rr)-2*(size(l)+size(r))
        assert margin == sum(2-arcs[i].bit_count()-inc[i].bit_count() for i in range(n) if i not in activated)
        for j, column in enumerate(transpose(left)):
            x = union_rows(a, column)
            assert column == sum(1 << i for i, row in enumerate(a) if not (row & ~x))
            u = (x >> j) & 1
            bj = arcs[j].bit_count()
            score = (q-1)*column.bit_count()+union_rows(b, x).bit_count()-q*x.bit_count()
            assert score == n+q-2-q*a[j].bit_count()+(q-1)*cold[j].bit_count()-ct[j].bit_count()-bj+u*(bj-1)
    return len(essential)


def variable_product(a, weights):
    low = list(np.cumsum([0]+weights[:-1]).astype(int))
    fibers = [((1 << k)-1) << int(start) for start, k in zip(low, weights)]
    result = []
    for i, row in enumerate(a):
        external = union_rows(fibers, row)
        for j in range(weights[i]):
            later = fibers[i] & ~((1 << (int(low[i])+j+1))-1)
            result.append(external | later)
    return result


def check_fibers(a, q, radius, weights):
    b = ball_relation(a, radius)
    arcs, cold, _ = split(a, b)
    ct = transpose(cold)
    big = variable_product(a, weights)
    big_b = ball_relation(big, radius)
    big_full_ball = ball_relation(big, q) if radius == q-1 else None
    _, _, big_free = split(big, big_b)
    columns = transpose(big_free)
    first = 0
    scores = []
    for i, k in enumerate(weights):
        observed = []
        for j in range(first, first+k):
            s = columns[j]
            x = union_rows(big, s)
            observed.append((q-1)*s.bit_count()+union_rows(big_b, x).bit_count()-q*x.bit_count())
        inc = [h for h in range(len(a)) if h != i and not ((cold[i] | ct[i]) >> h & 1)]
        hot = a[i] & ~cold[i]
        score = sum(weights[h] for h in inc)-q*sum(weights[h] for h in members(hot))+q-1-arcs[i].bit_count()
        assert max(observed) == observed[-1] == score
        if big_full_ball is not None:
            singletons = [big_full_ball[j].bit_count()-q*big[j].bit_count() for j in range(first, first+k)]
            cold_mass = sum(weights[h] for h in members(cold[i]))
            assert max(singletons) == singletons[-1] == score-q+1+arcs[i].bit_count()-(q-1)*cold_mass
        scores.append(score)
        first += k
    return scores


def matched_control(q):
    k = q-1
    short = bit_rows(circulant(q, 1))
    sharp = bit_rows(circulant(q+1, 1))
    assert check_fibers(short, q, q-2, [k]*q) == [-1]*q
    assert check_fibers(sharp, q, q-1, [k]*(q+1)) == [q-2]*(q+1)
    a = variable_product(short, [k]*q)
    b = ball_relation(a, q-2)
    image, ball = all_images(a), all_images(b)
    best = max((q-1)*s.bit_count()+ball[image[s]].bit_count()-q*image[s].bit_count() for s in range(1, len(image)-1))
    assert best == -1
    return len(a), best


def hot_scores(a, q, weights):
    _, cold, _ = split(a, ball_relation(a, q-1))
    ct = transpose(cold)
    scores = []
    for i, row in enumerate(a):
        others = sum(w for j, w in enumerate(weights) if j != i and not ((cold[i] | ct[i]) >> j & 1))
        scores.append(others-q*sum(weights[j] for j in members(row & ~cold[i])))
    return scores


def check_weighted_cycle(a, q, weights):
    unbypassed, cold, _ = split(a, ball_relation(a, q-1))
    n = len(a)
    orbit = [0]
    for _ in range(n-1):
        orbit.append(unbypassed[orbit[-1]].bit_length()-1)
    assert len(set(orbit)) == n and unbypassed[orbit[-1]] == 1
    inc = transpose(cold)
    last = [u for u in orbit if not cold[u]]
    shifted = [0]*n
    for u in last:
        shifted[u] = weights[u]+sum(weights[v] for v in members(inc[u]))
    assert sum(shifted) == sum(weights)
    initial, final = hot_scores(a, q, weights), hot_scores(a, q, shifted)
    for v in last:
        assert initial[v] >= final[v] == sum(weights)-shifted[v]-q*sum(shifted[i] for i in members(a[v]))
    assert max(final[v] for v in last) >= 0


def check_substitution():
    c4 = circulant(4, 1)
    children = [matrix(SEVEN), c4, circulant(5, 1), matrix(FRAGMENT_NINE)]
    # The five-cycle needs its maximal 3-free completion for the containment identities.
    children[2] = complete(children[2], 3, np.random.default_rng(41))
    a = bit_rows(substitute(c4, children))
    weights = [1+((i*i+7*i) % 13) for i in range(len(a))]
    original = hot_scores(a, 3, weights)
    offsets = list(np.cumsum([0]+[len(child) for child in children]))
    parts = [weights[lo:hi] for lo, hi in zip(offsets, offsets[1:])]
    outer = hot_scores(bit_rows(c4), 3, [sum(part) for part in parts])
    reconstructed = []
    for i, child in enumerate(children):
        reconstructed.extend(outer[i]+value for value in hot_scores(bit_rows(child), 3, parts[i]))
    assert reconstructed == original


def weighted_scan():
    rng = np.random.default_rng(179313)
    count = 0
    for q in (3, 4, 5):
        for n in range(q+1, 19):
            for _ in range(60):
                a = complete(circulant(n, 1), q, rng)
                rows = bit_rows(a)
                _, cold_rows, _ = split(rows, ball_relation(rows, q-1))
                cold = matrix(cold_rows)
                hot = a-cold
                incomparable = np.ones((n, n), int)-np.eye(n, dtype=int)-cold-cold.T
                payoff = q*hot-incomparable
                opt = linprog(np.r_[np.zeros(n), -1], A_ub=np.c_[-payoff, np.ones(n)], b_ub=np.zeros(n),
                              A_eq=[np.r_[np.ones(n), 0]], b_eq=[1], bounds=[(0, None)]*n+[(None, None)])
                assert opt.success and -opt.fun <= 1e-9
                count += 1
    return count


def main(stress):
    c4 = circulant(4, 1)
    controls = [(bit_rows(c4), 3), (bit_rows(circulant(7, 2)), 3), (SEVEN, 3), (NINE, 3),
                (PRIME, 3), (FRAGMENT_NINE, 3), (bit_rows(substitute(c4, [c4]*4)), 3),
                (bit_rows(circulant(9, 2)), 4), (bit_rows(circulant(11, 2)), 5)]
    for rows, q in controls:
        count = check_optimizers(rows, ball_relation(rows, q-1), q, len(rows) <= 7)
        check_fibers(rows, q, q-1, [1+i % 3 for i in range(len(rows))])
        print("vertices", len(rows), "q", q, "unbypassed", count)
    for q in (3, 4, 5):
        print("short-cycle matched control", q, matched_control(q))
        circle = bit_rows(circulant(2*q+1, 2))
        graph = variable_product(circle, [1+i % 3 for i in range(len(circle))])
        for salt in range(9):
            check_weighted_cycle(graph, q, [(i*i+salt*i+3) % 19 for i in range(len(graph))])
    check_substitution()
    if stress:
        print("weighted LP checks", weighted_scan())


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--stress", action="store_true")
    main(parser.parse_args().stress)
