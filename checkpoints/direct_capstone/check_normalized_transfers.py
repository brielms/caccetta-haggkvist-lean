"""Replay return-mass transfers at positive normalized interior crossings."""

import argparse
from collections import Counter

import networkx as nx
import numpy as np
import sympy as sp

from check_child_slack import CYCLIC_TEN
from check_diagonal_cuts import interior_crossing, matrix, square_candidates, successor_amount


TOL = 2e-8


def stage_throughputs(a, w):
    # Prices can be algebraic. Use a common positive integer scale solely
    # for the fractional Hall-rate routine, then restore unit total mass.
    ticks = [max(1, round(float(x)*10**12)) for x in w]
    return np.array([float(successor_amount(a, i, ticks)/sum(ticks)) for i in range(len(a))])


def unsent(cap, balance, relay):
    """Unpaid demand for directed capacities, optionally allowing intermediate vertices."""
    graph = nx.DiGraph()
    graph.add_nodes_from(("s", "t"))
    for i, surplus in enumerate(balance):
        if surplus > 0:
            graph.add_edge("s", i, capacity=surplus)
        if surplus < 0:
            graph.add_edge(i if relay else (i,), "t", capacity=-surplus)
    for i, j in zip(*np.nonzero(cap)):
        graph.add_edge(i, j if relay else (j,), capacity=float(cap[i, j]))
    return max(0., np.maximum(-balance, 0).sum()-nx.maximum_flow_value(graph, "s", "t"))


def fixed_requests(cap, balance):
    """Minimal total requests when each head splits requests in proportion to its incoming limits."""
    budget = cap.sum(axis=0)
    assert np.all(budget > 0)
    q = cap/budget
    def requests_on(allowed):
        active = allowed & (balance < -1e-13)
        t = np.zeros(len(balance))
        while np.any(active):
            if np.all(active):
                return None
            sub = np.ix_(active, active)
            t[active] = np.linalg.solve(np.eye(sum(active))-q[sub], -balance[active])
            add = allowed & ~active & ((balance-q@t) < -1e-12)
            if not np.any(add):
                break
            active |= add
        return t
    vertices = np.arange(len(balance))
    t = requests_on(np.ones(len(balance), dtype=bool))
    if t is None:
        # Every proper principal system omits a vertex. Taking the maximum
        # of the grounded requests evaluates the same finite formula even
        # when a negative global balance makes local feasibility impossible.
        t = np.max([requests_on(vertices != i) for i in vertices], axis=0)
    routed = q*t
    assert t.min() > -1e-10
    return max(0., (t-budget).max()), max(0., -(balance+t-q@t).min()), routed


def examine(a, s, w):
    d, e = a@w, a.T@w
    assert abs(sum(w)-1) < 1e-9 and max(abs(w+s*d-1)) < 1e-8
    p = stage_throughputs(a, w)
    balance = w*(p-d)
    waste = w@(1-w-d-e-p)
    assert min(1-w-d-e-p) > -1e-9 and abs(sum(balance)-(s-3)*(w@d)+waste) < 1e-8

    # m[b,i] = w(N+(i) minus N+(b)) for b -> i.
    m = a*np.maximum(d[None, :]-(a*w)@a.T, 0.)
    assert np.all(m[a != 0] > 0) and min(p-m.max(axis=1)) >= -1e-9
    cap = w[:, None]*m*w/d[:, None]
    assert max(cap.sum(axis=1)-w*p) < 1e-9
    high = e >= d-1e-9
    need, give = np.maximum(-balance, 0), np.maximum(balance, 0)
    dest = m*(need > 1e-12)
    dest /= np.where(dest.sum(axis=1) > 0, dest.sum(axis=1), 1)[:, None]
    result = {
        "global": -sum(balance),
        "high pivot": -max((p+e-2*d)[high]),
        "direct donors": unsent(a, balance, False),
        "two-step donors": unsent((a+a@a) > 0, balance, False),
        "donors split by return mass": np.maximum(need-give@dest, 0).sum(),
        "bounded relays": unsent(cap, balance, True),
    }
    excess, unpaid, _ = fixed_requests(cap, balance)
    result["fixed incoming proportions"] = excess
    result["fixed request unpaid"] = unpaid
    return result


def replay(graphs):
    counts, worst = Counter(), Counter()
    for a in graphs:
        crossing = interior_crossing(a)
        if crossing is None:
            continue
        s, _, w = crossing
        counts["interior"] += 1
        counts["at three"] += int(abs(s-3) < 1e-8)
        counts["below three"] += int(s < 3-1e-8)
        for name, deficit in examine(a, s, w).items():
            counts[name] += int(deficit > TOL)
            worst[name] = max(worst[name], float(deficit))
    return dict(counts), dict(worst)


def exact_ten():
    """Verify the normalized algebraic price and the unpaid two-step cut."""
    a = matrix(CYCLIC_TEN)
    groups = ((0,), (1,), (2, 4, 6, 7), (3, 5, 8, 9))
    def quotient(arcs):
        rows = []
        for group in groups:
            values = {tuple(int(sum(arcs[i, j] for j in dest)) for dest in groups) for i in group}
            assert len(values) == 1
            rows.append(values.pop())
        return sp.Matrix(rows)
    s = sp.Symbol("s")
    q = quotient(a)
    sizes = sp.Matrix([len(group) for group in groups])
    price = (sp.eye(4)+s*q).inv()*sp.ones(4, 1)
    reverse = (sp.eye(4)+s*quotient(a.T)).inv()*sp.ones(4, 1)
    u, v, x, y = price
    assert all(sp.cancel(lhs-rhs) == 0 for lhs, rhs in zip(reverse, (v, u, y, x)))
    den = 8*s**4+s**2-2*s-1
    poly = 8*s**4-31*s**3+13*s**2-11*s+9
    assert sp.cancel((sizes.dot(price)-1)*den+poly) == 0
    assert sp.Poly(poly, s).count_roots(1, sp.oo) == 1
    assert poly.subs(s, sp.Rational(3496, 1000)) < 0 < poly.subs(s, sp.Rational(3497, 1000))
    assert sp.factor(den*(v-u-x-y)) == s+2
    assert sp.factor(den*(y-u)) == s*(s+2)
    for j in groups[3]:
        sources = np.flatnonzero(a[j])
        heads = {k: {h for h in range(len(a)) if a[k, h] and not a[j, h] and not a[h, j] and h != j}
                 for k in sources}
        assert heads[0] == {1}
        pair = [k for k in sources if k != 0]
        assert heads[pair[0]] == heads[pair[1]]
        assert all(len(heads[pair[0]] & set(g)) == 1 for g in groups[2:])
    for j in groups[2]:
        holes = {h for h in range(len(a)) if h != j and not a[j, h] and not a[h, j]}
        assert [len(holes & set(g)) for g in groups] == [1, 0, 1, 1]
    assert not (a+a@a)[1, 0]
    unpaid = sp.cancel((u*(v-4*x)-4*y*(v-u-x-y))*den**2)
    assert unpaid == 15*s**5-23*s**4-18*s**3-10*s**2-5*s+5
    assert min(sp.Poly(unpaid.subs(s, s+3), s).all_coeffs()) > 0


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--attempts", type=int, default=0)
    parser.add_argument("--seed", type=int, default=79467)
    args = parser.parse_args()
    if args.attempts:
        graphs = (a for a, _, _ in square_candidates(args.attempts, Counter(), 3, args.seed))
    else:
        exact_ten()
        _, unpaid, _ = fixed_requests(matrix([2, 4, 8, 1]), -np.ones(4))
        assert abs(unpaid-1) < 1e-10
        graphs = [matrix(CYCLIC_TEN)]
    counts, worst = replay(graphs)
    print("counts", counts)
    print("maximum unpaid or excess", worst)
