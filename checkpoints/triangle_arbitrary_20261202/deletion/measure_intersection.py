"""Search for obstructions to using one distribution for both vertex inequalities."""

import itertools
import random
import sys

import numpy as np
from scipy.optimize import linprog


def matrices(adj):
    n = len(adj)
    second = ((adj @ adj > 0) & (adj == 0) & (np.eye(n) == 0)).astype(int)
    if "--neutral" in sys.argv:
        second = np.ones_like(adj) - np.eye(n, dtype=int) - adj - adj.T
    return (adj - second).T, adj.T - adj


def feasible(adj, *idx):
    n = len(adj)
    choices = matrices(adj)
    a = np.vstack([choices[i] for i in idx])
    return linprog(np.zeros(n), A_ub=a, b_ub=np.zeros(len(a)),
                   A_eq=[np.ones(n)], b_eq=[1], method="highs").success


def exact_separator(adj):
    import sympy as sp
    a = np.vstack(matrices(adj))
    n = len(adj)
    result = linprog(np.ones(len(a)), A_ub=-a.T, b_ub=-np.ones(n), method="highs")
    assert result.success
    weights = [sp.Rational(float(x)).limit_denominator(10000) for x in result.x]
    scale = sp.ilcm(*(x.q for x in weights))
    integers = np.array([int(scale * x) for x in weights], dtype=np.int64)
    margins = integers @ a
    assert min(margins) > 0 and min(integers) >= 0
    return integers.tolist(), margins.tolist()


def strong(adj):
    reach = np.eye(len(adj)) + adj
    for _ in range(len(adj)):
        reach = (reach @ reach > 0).astype(int)
    return reach.all()


def main():
    rng = random.Random(120217)
    if "--regular" in sys.argv:
        for d in range(2, 7):
            for n in range(3*d+1, 3*d+9):
                adj = np.zeros((n, n), dtype=int)
                for i in range(n):
                    for j in range(1, d+1):
                        adj[i, (i+j) % n] = 1
                for trial in range(1200):
                    u = rng.randrange(n)
                    v = rng.choice(np.flatnonzero(adj[u]).tolist())
                    w = rng.randrange(n)
                    if w == u or adj[u, w] or adj[w, u] or adj[w] @ adj[:, u]:
                        continue
                    adj[u, v] = 0
                    adj[u, w] = 1
                    if strong(adj) and not feasible(adj, 0, 1):
                        assert feasible(adj, 0) and feasible(adj, 1)
                        assert (adj.sum(axis=1) == d).all()
                        assert not np.diag(adj @ adj).any() and not np.diag(adj @ adj @ adj).any()
                        print("order", n, "regular degree", d, "trial", trial,
                              "rows", [np.flatnonzero(row).tolist() for row in adj])
                        weights, margins = exact_separator(adj)
                        print("nonnegative multipliers", weights, "positive column margins", margins)
                        return
                print("completed regular degree", d, "order", n, flush=True)
        print("No regular obstruction found in this search")
        return
    for n in range(4, 16):
        tested = 0
        for _ in range(600):
            adj = np.zeros((n, n), dtype=int)
            pairs = list(itertools.permutations(range(n), 2))
            rng.shuffle(pairs)
            for u, v in pairs:
                if not adj[v, u] and not (adj[v] @ adj[:, u]) and rng.random() < .72:
                    adj[u, v] = 1
            if not strong(adj):
                continue
            tested += 1
            if not feasible(adj, 0, 1):
                assert feasible(adj, 0) and feasible(adj, 1)
                assert not np.diag(adj @ adj).any() and not np.diag(adj @ adj @ adj).any()
                weights, margins = exact_separator(adj)
                print("order", n, "rows", [np.flatnonzero(row).tolist() for row in adj])
                print("nonnegative multipliers", weights, "positive column margins", margins)
                return
        print("order", n, "strong orientations tested", tested, flush=True)
    print("No common-measure obstruction found in this search")


if __name__ == "__main__":
    main()
