"""Reconstruct dual witnesses. Use --details for the LP's labelled multipliers on each graph."""
import argparse
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import gcd, lcm
from random import Random

import numpy as np
from scipy.optimize import linprog

from check_neighborhood_weights import degree_certificate, layers, matrix, mixed_certificate, seeded_degree_graphs


CE = [7056, 8, 7088, 1125, 2818, 7057, 4916, 2, 2690, 2178, 4436, 130, 18]
PRICES = [105, 1219, 206, 1390, 370, 282, 286, 137, 263, 95, 454, 96, 485]


def integral(values):
    ratios = [Fraction(float(x)).limit_denominator(10**7) for x in values]
    scale = lcm(*(x.denominator for x in ratios))
    nums = [int(x * scale) for x in ratios]
    divisor = gcd(*nums)
    return np.array([x // divisor for x in nums], dtype=object)


def mixture(rows):
    if not len(rows):
        return False
    rows = np.asarray(rows)
    if np.any(rows.min(axis=1) >= 0):
        return True
    count, heads = rows.shape
    result = linprog(np.zeros(count), A_ub=-rows.T, b_ub=np.zeros(heads),
                     A_eq=[np.ones(count)], b_eq=[1])
    if result.success:
        coeff = integral(result.x)
        assert min(coeff) >= 0 and sum(coeff) > 0 and min(coeff @ rows) >= 0
        return True
    # The strict separating price verifies infeasibility of the proposed generator set.
    result = linprog(np.zeros(heads), A_ub=rows, b_ub=-np.ones(count))
    assert result.success
    prices = integral(result.x)
    assert min(prices) >= 0 and max(rows @ prices) < 0
    return False


def is_prime(a):
    incidence = a + 2*a.T
    for i, j in combinations(range(len(a)), 2):
        closure, queue = {i, j}, [j]
        while queue and len(closure) < len(a):
            new = set(np.flatnonzero(incidence[i] != incidence[queue.pop()])) - closure
            closure.update(new)
            queue.extend(new)
        if len(closure) < len(a):
            return False
    return True


def cycles(a, q):
    def extend(path):
        if len(path) == q+1:
            if a[path[-1], path[0]]:
                yield path
            return
        for j in np.flatnonzero(a[path[-1]]):
            if j > path[0] and j not in path:
                yield from extend(path + (int(j),))
    for i in range(len(a)):
        yield from extend((i,))


def cycle_rows(a, q, score):
    for cycle in cycles(a, q):
        original = score[list(cycle)].sum(axis=0)
        yield cycle, None, original
        for i, j in zip(cycle, cycle[1:] + cycle[:1]):
            for v in np.flatnonzero(a[i] & a[:, j]):
                row = original + q * (a[i] - a[v])
                row[v] -= 1
                yield cycle, (i, int(v)), row


def absorption(a):
    return next(((i, j) for i, j in zip(*np.nonzero(a)) if np.all(a[i] >= a[j])), None)


def structural_rule(a, q, score):
    plain, marked, diagonals = [], [], set()
    for c, move, row in cycle_rows(a, q, score):
        if move is None:
            if min(row) >= 0:
                return "cycle"
            plain.append(row)
            diagonals.update((min(i,j),max(i,j)) for i,j in combinations(c,2)
                             if not (a[i,j] or a[j,i]))
        else:
            marked.append(row)
    if any(min(row) >= 0 for row in marked):
        return "detour"
    if mixture(plain):
        return "cycle mixture"
    rows = plain + marked
    if mixture(rows):
        return "detour mixture"
    rows.extend(score[i]+score[j] for i,j in sorted(diagonals))
    if mixture(rows):
        return "diagonal mixture"
    if absorption(a) is not None:
        return "absorption"
    rows.extend(score[i]+score[j] for i,j in combinations(range(len(a)),2)
                if not (a[i,j] or a[j,i]) and (i,j) not in diagonals)
    return "nonedge mixture" if mixture(rows) else "open"


def sparse(v):
    return {i: int(x) for i, x in enumerate(v) if x}


def hall_rows(a, q, effective=None):
    """Columns [p,alpha,beta] for replay on extra vertices of every predecessor type."""
    n = len(a)
    eye = np.eye(n, dtype=int)
    reach = eye.copy()
    for _ in range(q-2):
        reach |= (reach @ a > 0).astype(int)
    for j in range(n):
        preds = np.flatnonzero(a[:,j] if effective is None else a[:,j] * (effective > 0))
        for size in range(1, len(preds)+1):
            for tails in combinations(preds, size):
                cover = np.maximum(a[j], reach[:,tails].max(axis=1))
                demand = q * eye[list(tails)].sum(axis=0)
                yield np.r_[cover-demand, demand, -demand]


def audit(details):
    counters = {}
    for index, (a, q) in enumerate(seeded_degree_graphs()):
        count = counters.setdefault(q, Counter())
        score = layers(a, q) + a.T - (q-1)*a
        assert mixture(score)
        cuts = np.array(list(hall_rows(a, q)))
        assert mixture(np.r_[score.T, cuts[:,:len(a)]].T)
        p, alpha, beta = degree_certificate(a, q)
        kind = "pure roots" if not sum(beta) else "pure transfers" if not sum(p) else "mixed LP"
        count[kind] += 1
        if is_prime(a):
            count["prime"] += 1
        rule = structural_rule(a, q, score)
        count[rule] += 1
        singleton = absorption(a)
        if singleton is not None:
            count["single absorption available"] += 1
        else:
            transfer_rows = [q*(a[i]-a[j]) - np.eye(len(a), dtype=int)[j]
                             for i in range(len(a)) for j in range(len(a)) if i != j]
            if mixture(transfer_rows):
                count["other transfer-only available"] += 1
        if details:
            print(q, index % 480, kind, "p", sparse(p), "alpha", sparse(alpha),
                  "beta", sparse(beta), "absorption", singleton, "rule", rule)
    for q, count in counters.items():
        print(q, dict(sorted(count.items())))


def regular_lift(seed, rows=CE):
    a = matrix(rows)
    extra = 7 - a.sum(axis=1)
    successors = [list(np.flatnonzero(row)) for row in a]
    sizes = np.ones(len(a), dtype=int)
    for i, heads in enumerate(successors):
        sizes[heads[0]] = max(sizes[heads[0]], 1+extra[i])
    sizes += 1
    types = np.repeat(np.arange(len(a)), sizes)
    principal = np.r_[0, np.cumsum(sizes)[:-1]]
    b = np.zeros((len(types), len(types)), dtype=int)
    rng = Random(seed)
    for v, i in enumerate(types):
        b[v, principal[successors[i]]] = 1
        choices = [k for k,j in enumerate(types) if a[i,j] and k != principal[j]]
        b[v, rng.sample(choices, int(extra[i]))] = 1
    keep, queue = set(principal), list(principal)
    while queue:
        new = set(np.flatnonzero(b[queue.pop()])) - keep
        keep.update(new)
        queue.extend(new)
    order = sorted(keep)
    return b[np.ix_(order, order)], [order.index(i) for i in principal]


def hard_controls():
    a = matrix(CE)
    roots, donor, receiver = [0,8,1,3], 8, 7
    p = np.isin(np.arange(len(a)), roots).astype(int)
    alpha = np.eye(len(a), dtype=int)[donor]
    beta = np.eye(len(a), dtype=int)[receiver]
    assert min((layers(a,3)+a.T-2*a).T @ p+3*a.T@(alpha-beta)-beta) >= 0
    assert all(row @ np.r_[p,alpha,beta] >= 0 for row in hall_rows(a,3,p-alpha+beta))
    for q in range(3,7):
        assert absorption(a) is not None
        print("CE", len(a), "cutoff", q, "prime", is_prime(a), "absorption", absorption(a))
        rows = [sum(int(v) << j for j,v in enumerate(row)) for row in a]
        rows[1 if q == 3 else len(a)-1] = 1 << len(a)
        a = matrix(rows + [8])
    a = matrix([44, 1, 24, 176, 130, 208, 6, 66])
    assert is_prime(a)
    print("prime A8", structural_rule(a, 3, layers(a, 3)+a.T-2*a))
    original = mixed_certificate(matrix(CE), PRICES)
    print("original lift", next((c, t) for c,t,row in cycle_rows(original,3,layers(original,3)+original.T-2*original)
                                if min(row) >= 0))
    primes, marked = 0, 0
    for seed in range(64):
        b, principal = regular_lift(seed)
        assert np.all(b.sum(axis=1) == 7) and not np.diag(b @ b).any() and not np.diag(b @ b @ b).any()
        primes += is_prime(b)
        score = layers(b, 3) + b.T - 2*b
        lifted = score[[principal[i] for i in roots]].sum(axis=0) + 3 * (
            b[principal[donor]] - b[principal[receiver]])
        lifted[principal[receiver]] -= 1
        assert min(lifted) >= 0
        w = np.ones(len(b), dtype=int)
        w[principal] += 1000*np.array(PRICES)
        assert max(score @ w) < 0
        cert = next(((c, t, row) for c,t,row in cycle_rows(b,3,score) if min(row) >= 0), None)
        if cert is not None:
            marked += 1
        if seed == 0:
            c, (u,v), row = cert
            print("seed zero", len(b), "cycle", c, "move", (u,v), "slack", sparse(row),
                  "max root row at witness", int(max(score @ w)))
    assert primes == 57 and marked == 64
    print("regular lifts", 64, "prime", primes, "single cycle with detour", marked)

    rows = CE.copy()
    rows[1] = 1 << 13
    rows.append(8)
    prices = np.array([5661,59148,10122,63429,18675,14337,15537,6748,11455,5179,21813,
                       5179,21341,66123])
    a = matrix(rows)
    assert np.all((layers(a,3)+a.T-2*a) @ prices == -240)
    for seed in range(64):
        b, principal = regular_lift(seed, rows)
        if is_prime(b):
            break
    assert is_prime(b) and np.all(b.sum(axis=1) == 7)
    power = np.eye(len(b),dtype=int)
    for _ in range(4):
        power = (power @ b > 0).astype(int)
        assert not np.diag(power).any()
    score = layers(b,3)+b.T-2*b
    w = np.ones(len(b),dtype=int)
    w[principal] += 1000*prices
    assert max(score @ w) < 0
    c = [principal[i] for i in (0,8,1,13,3)]
    u,v = principal[8],principal[7]
    row = score[c].sum(axis=0) + 3*(b[u]-b[v])
    row[v] -= 1
    assert min(row) >= 0
    print("square-free prime lift", seed, len(b), c, (u,v), "max root score", max(score @ w))


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--details", action="store_true")
    audit(parser.parse_args().details)
    hard_controls()
