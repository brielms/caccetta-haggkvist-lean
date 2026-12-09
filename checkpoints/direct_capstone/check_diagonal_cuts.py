"""Price arc families on square diagonals and on shortest-cycle chords."""

import argparse
from collections import Counter
from fractions import Fraction
from itertools import combinations

import networkx as nx
import numpy as np
from scipy.linalg import eigvals
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

from check_completed_pivots import circulant, matrix, nonedges
from check_pivot_routing import flat_weights, square_candidates


def square_sides(a):
    arcs = [(int(i), int(j)) for i, j in zip(*np.nonzero(a))]
    holes = set(nonedges(a))
    forward, backward = [], []
    for i, j in arcs:
        forward.append({(i, int(h)) for h in np.flatnonzero(a[j])
                        if tuple(sorted((i, int(h)))) in holes})
        backward.append({(int(h), j) for h in np.flatnonzero(a[:, i])
                         if tuple(sorted((int(h), j))) in holes})
    return arcs, forward, backward


def unordered(side):
    return {tuple(sorted(edge)) for edge in side}


def cycle_chords(a, q):
    """All cycle chords, and the subfamily incident to one end of the marked arc."""
    arcs = [(int(i), int(j)) for i, j in zip(*np.nonzero(a))]
    index = {edge: k for k, edge in enumerate(arcs)}
    all_chords, anchored = [set() for _ in arcs], [set() for _ in arcs]
    out = [np.flatnonzero(row) for row in a]

    def extend(path):
        if len(path) == q+1:
            if not a[path[-1], path[0]]:
                return
            edges = list(zip(path, path[1:]+path[:1]))
            chords = {tuple(sorted((i, j))) for i, j in combinations(path, 2)
                      if not (a[i, j] or a[j, i])}
            assert len(chords) == (q+1)*(q-2)//2
            for i, j in edges:
                k = index[i, j]
                all_chords[k].update(chords)
                anchored[k].update(d for d in chords if i in d or j in d)
            return
        for j in out[path[-1]]:
            if j > path[0] and j not in path:
                extend(path+[int(j)])

    for i in range(len(a)):
        extend([i])
    return arcs, all_chords, anchored


def cut_network(supply, capacity, allowed):
    graph = nx.DiGraph()
    total = sum(supply)
    infinity = total + sum(capacity.values()) + 1
    graph.add_nodes_from(("source", "sink"))
    for e, (amount, options) in enumerate(zip(supply, allowed)):
        graph.add_edge("source", e, capacity=amount)
        for d in options:
            graph.add_edge(e, d, capacity=infinity)
    for d, amount in capacity.items():
        graph.add_edge(d, "sink", capacity=amount)
    return graph


def tightest_cut(supply, capacity, allowed, nonempty=False):
    """Exact minimum surplus. Force each possible arc in turn for nonempty cuts."""
    graph = cut_network(supply, capacity, allowed)
    total = sum(supply)
    best = None
    for forced in range(len(supply)) if nonempty else [None]:
        if forced is not None:
            graph["source"][forced]["capacity"] = total + sum(capacity.values()) + 1
        residual = nx.algorithms.flow.preflow_push(graph, "source", "sink")
        value = residual.graph["flow_value"]-total
        if best is None or value <= best[0]:
            reachable, todo = {"source"}, ["source"]
            while todo:
                for v, edge in residual[todo.pop()].items():
                    if v not in reachable and edge["flow"] < edge["capacity"]:
                        reachable.add(v)
                        todo.append(v)
            family = tuple(e for e in range(len(supply)) if e in reachable)
            diagonals = set().union(*(allowed[e] for e in family))
            assert value == sum(capacity[d] for d in diagonals) - sum(supply[e] for e in family)
            if all(supply):
                assert set(family) == {e for e, ds in enumerate(allowed) if ds <= diagonals}
            if best is None or (value, len(family), family) < (best[0], len(best[1]), best[1]):
                best = (value, family, diagonals)
        if forced is not None:
            graph["source"][forced]["capacity"] = supply[forced]
    return best


def cut_data(a, p, w, mode):
    arcs, forward, backward = square_sides(a)
    if mode == "ordered":
        choices = [f | b for f, b in zip(forward, backward)]
        supply = [p[i]*w[j] for i, j in arcs]
        capacity = {(i, j): p[i]*w[j] for u, h in nonedges(a) for i, j in [(u, h), (h, u)]}
    else:
        choices = [unordered(f | b) for f, b in zip(forward, backward)]
        if mode == "ordinary":
            supply = [w[i]*w[j] for i, j in arcs]
            capacity = {(i, j): 2*w[i]*w[j] for i, j in nonedges(a)}
        elif mode == "symmetric":
            supply = [p[i]*w[j]+w[i]*p[j] for i, j in arcs]
            capacity = {(i, j): 2*(p[i]*w[j]+p[j]*w[i]) for i, j in nonedges(a)}
        else:
            assert mode == "pooled"
            supply = [p[i]*w[j] for i, j in arcs]
            capacity = {(i, j): p[i]*w[j]+p[j]*w[i] for i, j in nonedges(a)}
    return arcs, forward, backward, supply, capacity, choices


def interior_price(m):
    n = len(m)
    optimum = linprog(np.r_[np.zeros(n), -1], A_ub=np.c_[-np.eye(n), np.ones(n)],
                      b_ub=np.zeros(n), A_eq=np.block([[m, np.zeros((n, 1))],
                                                       [np.ones((1, n)), np.zeros((1, 1))]]),
                      b_eq=np.r_[np.zeros(n), 1])
    if optimum.success and optimum.x[-1] > 1e-8:
        return optimum.x[:-1]
    return None


def interior_crossing(a):
    n = len(a)
    j_minus_i = np.ones((n, n)) - np.eye(n)
    roots = eigvals(j_minus_i, a)
    candidates = sorted({round(z.real, 12) for z in roots
                         if np.isfinite(z) and abs(z.imag) < 1e-8 and z.real > 1})
    for s in candidates:
        m = s*a - j_minus_i
        w, p = interior_price(m), interior_price(m.T)
        if w is not None and p is not None:
            assert max(abs(m @ w)) < 1e-7 and max(abs(m.T @ p)) < 1e-7
            return s, p, w
    return None


def kernel_split(a, p, w, s, theta=None, pool=False, forward_only=False,
                 positive_floor=0, shared_columns=False, capacity_law="mixed",
                 column_discount=1, witness=False):
    """Minimize maximum diagonal load at a fixed split, subject to both kernel budgets.

    Each variable is a stochastic row entry. When the equalizer price is
    below its total, the local column inequalities permit the excess capacity.
    At a normalized crossing row conservation forces equality in every column.
    """
    n = len(a)
    p, w = np.asarray(p, dtype=float)/sum(p), np.asarray(w, dtype=float)/sum(w)
    arcs, _, _ = square_sides(a)
    split = {edge: (1.0 if forward_only else .5) for edge in arcs}
    if theta is not None:
        split.update(zip(arcs, theta))
    hole = (np.eye(n, dtype=int) + a + a.T) == 0
    diag = nonedges(a) if pool else list(zip(*np.nonzero(hole)))
    diagonal_id = {d: i for i, d in enumerate(diag)}
    cols, local_caps, row_count = [], [], 0
    shared_ids = {}
    labels = []
    for backward in ([False] if forward_only else [False, True]):
        graph = a.T if backward else a
        prices = p if backward else w
        for u in range(n):
            heads = [h for h in range(n) if u != h and not graph[u, h]]
            local_id, multiplier = {}, {}
            for h in heads:
                if shared_columns and hole[u, h]:
                    d = tuple(sorted((u, h)))
                    key = backward, d
                    if key not in shared_ids:
                        shared_ids[key] = len(local_caps)
                        local_caps.append(s/(s-1))
                    local_id[h] = shared_ids[key]
                    normal = p[h]*w[u] if backward else p[u]*w[h]
                    multiplier[h] = normal/(p[u]*w[h]+p[h]*w[u])
                else:
                    local_id[h] = len(local_caps)
                    local_caps.append(s/(s-1))
                    multiplier[h] = 1.
            for i in range(n):
                if i == u:
                    continue
                reach = [h for h in heads if h == i or graph[i, h]]
                if not reach:
                    return None
                for h in reach:
                    endpoint = (h, u) if backward else (u, h)
                    edge = (i, u) if backward else (u, i)
                    dest = None
                    payment = 0.
                    if graph[u, i]:
                        assert hole[endpoint]
                        if pool:
                            endpoint = tuple(sorted(endpoint))
                        dest = diagonal_id[endpoint]
                        x, y = endpoint
                        capacity = p[x]*w[y] + (p[y]*w[x] if pool else 0)
                        if capacity_law == "same":
                            assert pool
                            capacity = p[x]*p[y]+w[x]*w[y]
                        payment = p[edge[0]]*w[edge[1]]/capacity
                    cols.append((row_count, local_id[h], multiplier[h]*prices[i]/prices[h],
                                 dest, payment, edge, backward, positive_floor/len(reach)))
                    if witness:
                        labels.append((backward, u, i, h))
                row_count += 1
    count = len(cols)
    erows, ecols = [], []
    ur, uc, values = [], [], []
    for k, (row, local, cost, dest, pay, edge, back, _) in enumerate(cols):
        erows.append(row)
        ecols.append(k)
        ur.append(local)
        uc.append(k)
        values.append(cost)
        if dest is not None:
            ur.append(len(local_caps)+dest)
            uc.append(k)
            values.append(pay*((1-split[edge]) if back else split[edge]))
    for d in range(len(diag)):
        ur.append(len(local_caps)+d)
        uc.append(count)
        values.append(-1)
    eq = coo_matrix((np.ones(len(cols)), (erows, ecols)), shape=(row_count, count+1)).tocsr()
    ub = coo_matrix((values, (ur, uc)), shape=(len(local_caps)+len(diag), count+1)).tocsr()
    result = linprog(np.r_[np.zeros(count), 1], A_ub=ub,
                     b_ub=np.r_[column_discount*np.asarray(local_caps), np.zeros(len(diag))],
                     A_eq=eq, b_eq=np.ones(row_count), bounds=[(x[-1], 1) for x in cols]+[(0, None)])
    if not result.success:
        return None
    # Holding these kernels fixed makes optimizing a split for each arc linear.
    fi = np.zeros((len(diag), len(arcs)))
    bi = np.zeros_like(fi)
    index = {edge: k for k, edge in enumerate(arcs)}
    for value, (_, _, _, d, pay, edge, back, _) in zip(result.x[:-1], cols):
        if d is not None:
            (bi if back else fi)[d, index[edge]] += pay*value
    if witness:
        return result.fun, list(zip(labels, result.x[:-1]))
    return result.fun, fi, bi


def choose_split(fi, bi):
    n = fi.shape[1]
    res = linprog(np.r_[np.zeros(n), 1], A_ub=np.c_[fi-bi, -np.ones(len(fi))],
                  b_ub=-bi.sum(axis=1), bounds=[(0, 1)]*n+[(0, None)])
    assert res.success
    return res.fun, res.x[:-1]


def two_law_data(a, p, w, q=3):
    """Use a common integer scale for products of two probability laws."""
    p, w = [v*sum(w) for v in p], [v*sum(p) for v in w]
    if q == 3:
        arcs, forward, backward = square_sides(a)
        allowed = [unordered(f | b) for f, b in zip(forward, backward)]
    else:
        arcs, _, allowed = cycle_chords(a, q)
    supply = [(q-2)*p[i]*w[j] for i, j in arcs]
    capacity = {(i, j): p[i]*p[j]+w[i]*w[j] for i, j in nonedges(a)}
    return arcs, supply, capacity, allowed


def balanced_mark_bound(arcs, masses, capacities, allowed):
    """Minimize the diagonal price with the old arc law's two endpoint marginals."""
    n = 1+max(v for arc in arcs for v in arc)
    total = sum(masses)
    mu = np.asarray([x/total for x in masses])
    ids = {d: k for k, d in enumerate(capacities)}
    edges = len(arcs)
    columns = edges+len(ids)
    rows, cols, data = [], [], []
    marginal = np.zeros(2*n)
    upper_rows, upper_cols, values = [], [], []
    for e, (i, j) in enumerate(arcs):
        for u in (i, n+j):
            rows.append(u)
            cols.append(e)
            data.append(mu[e])
            marginal[u] += mu[e]
        for d in allowed[e]:
            r = len(upper_rows)//2
            upper_rows.extend([r, r])
            upper_cols.extend([e, edges+ids[d]])
            values.extend([1, -1])
    eq = coo_matrix((data, (rows, cols)), shape=(2*n, columns)).tocsr()
    ub = coo_matrix((values, (upper_rows, upper_cols)), shape=(len(values)//2, columns)).tocsr()
    objective = np.r_[np.zeros(edges), [x/total for x in capacities.values()]]
    result = linprog(objective, A_ub=ub, b_ub=np.zeros(ub.shape[0]),
                     A_eq=eq, b_eq=marginal)
    assert result.success and max(abs(eq @ result.x-marginal)) < 1e-7
    return result.fun, result.x[:edges]


def successor_stages(a, pivot, w, reserve_heads=False, eligible=None):
    """Yield the surviving sources, largest minimizing subset, and exact Hall rate."""
    successors = [int(j) for j in np.flatnonzero(a[pivot])]
    holes = {h for h in range(len(a)) if h != pivot and not (a[pivot, h] or a[h, pivot])}
    returns = ([{h for h in holes if a[j, h]} for j in successors] if eligible is None
               else [eligible[pivot, j] for j in successors])
    weights = [0]
    heads = [set()]
    for mask in range(1, 1 << len(successors)):
        bit = mask & -mask
        j = bit.bit_length()-1
        rest = mask ^ bit
        weights.append(weights[rest]+w[successors[j]])
        heads.append(heads[rest] | returns[j])
    remaining = len(weights)-1
    previous = None
    while remaining:
        minimum, bottleneck = None, 0
        sub = remaining
        while sub:
            rate = Fraction(sum(w[h] for h in heads[sub] & holes), weights[sub])
            if minimum is None or rate < minimum:
                minimum, bottleneck = rate, sub
            elif rate == minimum:
                bottleneck |= sub
            sub = (sub-1) & remaining
        assert sum(w[h] for h in heads[bottleneck] & holes) == minimum*weights[bottleneck]
        assert previous is None or minimum > previous
        yield (tuple(j for k, j in enumerate(successors) if remaining & (1 << k)),
               tuple(j for k, j in enumerate(successors) if bottleneck & (1 << k)), minimum)
        if reserve_heads:
            holes -= heads[bottleneck]
        remaining ^= bottleneck
        previous = minimum


def successor_amount(a, pivot, w, reserve_heads=False):
    """Best routable amount among the successive minimum-ratio cuts."""
    return max((sum(w[j] for j in sources)*rate
                for sources, _, rate in successor_stages(a, pivot, w, reserve_heads)),
               default=Fraction(0))


def successor_test(a, p, w, reserve_heads=False):
    arcs, _, _ = square_sides(a)
    target = sum(2*p[i]*w[j]-p[j]*w[i] for i, j in arcs)
    forward = sum(p[i]*successor_amount(a, i, w, reserve_heads) for i in range(len(a)))
    backward = sum(w[i]*successor_amount(a.T, i, p, reserve_heads) for i in range(len(a)))
    return max(forward, backward)-target


ORDERED_NINE = [14, 132, 24, 48, 96, 322, 387, 268, 5]
ENVELOPE_NINE = [258, 100, 112, 385, 33, 72, 136, 273, 6]


def nine_kernel_witness(a, p, w):
    """Check stochastic rows, pooled margins and diagonal loads using only integers after rounding."""
    arcs, _, _ = square_sides(a)
    split = [0, 0, 0, 10, 1, 0, 0, 0, 0, 1, 1, 0, 20, 0, 11, 0, 0, 1, 10, 0, 1, 0, 0]
    splits = dict(zip(arcs, split, strict=True))
    assert sum(p) == sum(w)
    _, entries = kernel_split(a, p, w, 3, np.asarray(split)/20, pool=True,
                              shared_columns=True, capacity_law="same",
                              column_discount=.9999, positive_floor=1e-5, witness=True)
    ticks = 10_000_000
    rows = {}
    for (back, u, i, h), probability in entries:
        rows.setdefault((back, u, i), {})[h] = int(ticks*probability)
    assert len(rows) == 2*len(a)*(len(a)-1)
    local_load, local_cap, global_load = Counter(), Counter(), Counter()
    for back, u, i in rows:
        options = rows[back, u, i]
        graph = a.T if back else a
        expected = {h for h in range(len(a)) if h != u and not graph[u, h] and
                    (i == h or graph[i, h])}
        assert set(options) == expected
        options[max(options, key=options.get)] += ticks-sum(options.values())
        assert sum(options.values()) == ticks and min(options.values()) > 0
        mass = p[i]*w[u] if back else p[u]*w[i]
        for h, amount in options.items():
            d = tuple(sorted((u, h)))
            hole = not a[u, h] and not a[h, u]
            key = (back, "hole", d) if hole else (back, u, h)
            local_load[key] += mass*amount
            local_cap[key] = (p[u]*w[h]+p[h]*w[u] if hole else
                              p[h]*w[u] if back else p[u]*w[h])
            if graph[u, i]:
                assert hole
                share = 20-splits[i, u] if back else splits[u, i]
                global_load[d] += share*mass*amount
    assert all(2*v <= 3*ticks*local_cap[k] for k, v in local_load.items())
    peak = max(Fraction(v, 20*ticks*(p[u]*p[h]+w[u]*w[h]))
               for (u, h), v in global_load.items())
    assert peak < Fraction(999, 1000)
    return peak


def controls():
    a = matrix(ORDERED_NINE)
    w, _ = flat_weights(a, 3)
    p, _ = flat_weights(a.T, 3)
    arcs, _, _, mass, cap, neighbors = cut_data(a, p, w, "ordered")
    surplus, marked, diagonals = tightest_cut(mass, cap, neighbors)
    assert surplus == -457004
    assert {arcs[k] for k in range(len(arcs)) if k not in marked} == {
        (0, 3), (3, 5), (5, 1), (5, 8), (7, 3)}
    assert set(cap)-diagonals == {(0, 5), (7, 5), (3, 1), (3, 8)}
    assert sum(p[j]*w[i]-p[i]*w[j] for i, j in arcs) == 857676
    assert tightest_cut(*cut_data(a, p, w, "pooled")[3:])[0] == 0
    missing = set(cap)-diagonals
    small = sum(cap[h, u] for u, h in missing)
    other = sum(cap.values())-sum(cap[d] for d in missing)-small
    assert sum(mass[e] for e in marked) - (other+3*small) == 436812
    # Scale by 125 to verify the potential and the repaired ordered cut in integers.
    phi = [0, 0, 0, 0, 0, 109, 121, 0, 0]
    adjusted = [v*(125+phi[j]-phi[i]) for (i, j), v in zip(arcs, mass)]
    assert min(adjusted) > 0 and sum(adjusted) == 125*sum(mass)
    scaled = {d: 125*v for d, v in cap.items()}
    assert tightest_cut(adjusted, scaled, neighbors, nonempty=True)[0] == 415600
    print("Nine-vertex shared-column kernel, certified maximum load:", nine_kernel_witness(a, p, w))
    assert successor_test(a, p, w, reserve_heads=True) == Fraction(-1751374102, 43739)
    assert successor_test(a, p, w) == 748998

    a = matrix(ENVELOPE_NINE)
    w, _ = flat_weights(a, 3)
    p, _ = flat_weights(a.T, 3)
    assert sum(p) == sum(w)
    arcs, _, _, mass, cross, neighbors = cut_data(a, p, w, "pooled")
    same = {(i, j): p[i]*p[j]+w[i]*w[j] for i, j in cross}
    envelope = {d: min(cross[d], same[d]) for d in cross}
    assert tightest_cut(mass, envelope, neighbors)[0] == -19170
    assert tightest_cut(mass, same, neighbors, nonempty=True)[0] == 10296

    for q in (3, 4, 5):
        for r in (1, 2, 3):
            n = q*r+1
            a = circulant(n, r)
            arcs, _, incident = cycle_chords(a, q)
            assigned = Counter()
            for (i, j), options in zip(arcs, incident):
                for ell in range(1, q-1):
                    d = tuple(sorted((i, (j+ell*r) % n)))
                    assert d in options
                    assigned[d] += 1
            assert assigned == {d: 2 for d in nonedges(a)}
            # At pivot zero each level consists of the same r residue classes.
            columns = Counter()
            for k in range(1, r+1):
                for ell in range(q):
                    row = k+ell*r
                    if ell:
                        columns[row] += ell
                    if ell < q-1:
                        assert a[row, row+r]
                        columns[row+r] += q-1-ell
            assert columns == {h: q for h in range(r+1, n)}
    print("Exact ordered cut, capacity repair and circulant checks passed.", flush=True)


def kernel_result(a, p, w, s, pooled=False, shared_columns=False, capacity_law="mixed"):
    def kernels(theta=None):
        return kernel_split(a, p, w, s, theta, pool=pooled, shared_columns=shared_columns,
                            capacity_law=capacity_law)

    result = kernels()
    if result is None:
        return "infeasible local marginals"
    value, fi, bi = result
    if value <= 1+1e-7:
        return "half"
    rng = np.random.default_rng(2129)
    for start in range(4):
        if start:
            theta = rng.uniform(0, 1, fi.shape[1])
            _, fi, bi = kernels(theta)
        for _ in range(7):
            value, theta = choose_split(fi, bi)
            if value <= 1+1e-7:
                return "per arc"
            value, fi, bi = kernels(theta)
            if value <= 1+1e-7:
                return "per arc"
    return "no witness from alternating LP"


def replay(q, attempts, seed, cuts=False, kernels=False, critical=False):
    counts = Counter()
    for a, w, t in square_candidates(attempts, counts, q, seed):
        p, _ = flat_weights(a.T, q)
        if q == 3:
            data = cut_data(a, p, w, "ordinary")
            surplus, selected, z = tightest_cut(*data[3:], nonempty=cuts)
            counts["ordinary deficient"] += surplus < 0
            if cuts:
                counts["ordinary nonempty minimum zero"] += surplus == 0
                front = set().union(*(data[1][e] for e in selected))
                counts["ordinary uses backward-only diagonal"] += bool(z-unordered(front))
                counts["ordinary double-hit forward"] += any((h, u) in front for u, h in front)
            if kernels:
                v = kernel_split(a, w, w, 3, pool=True, forward_only=True)
                counts["same-weight forward-only feasible"] += v is not None and v[0] <= 1+1e-7
        else:
            arcs, full, incident = cycle_chords(a, q)
            mass = [(q-2)*w[i]*w[j] for i, j in arcs]
            cap = {(i, j): 2*w[i]*w[j] for i, j in nonedges(a)}
            for name, choices in (("all chords", full), ("incident chords", incident)):
                counts[name+" deficient"] += tightest_cut(mass, cap, choices)[0] < 0
        if critical and q == 3:
            point = interior_crossing(a)
            if point is None:
                counts["no positive interior crossing found"] += 1
            else:
                s, pc, wc = point
                counts["crossing at 3" if abs(s-3) < 1e-8 else "crossing above 3" if s > 3 else "crossing below 3"] += 1
                counts["crossing negative reverse difference"] += pc @ (a.T-a) @ wc < -1e-8
                scaled_p = [round(float(x)*1e10) for x in pc]
                scaled_w = [round(float(x)*1e10) for x in wc]
                counts["crossing successor cut deficient"] += successor_test(a, scaled_p, scaled_w) < -10**13
                for mode in ("ordered", "ordinary", "pooled"):
                    *_, mass, capacity, choices = cut_data(a, pc, wc, mode)
                    mass = [round(x*1e10) for x in mass]
                    cap = {h: round(v*1e10) for h, v in capacity.items()}
                    counts["crossing "+mode+" deficient"] += tightest_cut(mass, cap, choices)[0] < -100
                if kernels:
                    counts["crossing kernel "+kernel_result(a, pc, wc, s)] += 1
        if min(p) <= 0:
            counts["reverse law nonpositive"] += 1
            continue
        counts["both positive"] += 1
        counts["both positive and normalized at cutoff"] += t == sum(w)
        arcs, mass, cap, choices = two_law_data(a, p, w, q)
        counts["same-law sum deficient"] += tightest_cut(mass, cap, choices)[0] < 0
        edge_mass = [v//(q-2) for v in mass]
        price, _ = balanced_mark_bound(arcs, edge_mass, cap, choices)
        counts["same-law marks below constant"] += price < sum(cap.values())/sum(edge_mass)-1e-7
        diff = sum(p[j]*w[i]-p[i]*w[j] for i, j in arcs)
        counts["reverse difference "+("negative" if diff < 0 else "positive" if diff > 0 else "zero")] += 1
        if q == 3:
            successor_margin = successor_test(a, p, w)
            counts["successor cut deficient"] += successor_margin < 0
            counts["successor cut equality"] += successor_margin == 0
            for mode in ("ordered", "pooled", "symmetric"):
                *_, mass, cap, choices = cut_data(a, p, w, mode)
                value, _, _ = tightest_cut(mass, cap, choices, nonempty=cuts and mode=="ordered")
                counts[mode+" deficient"] += value < 0
                if cuts and mode == "ordered":
                    counts["ordered nonempty minimum zero"] += value == 0
                if mode == "ordered":
                    price, _ = balanced_mark_bound(arcs, mass, cap, choices)
                    counts["ordered marks below constant"] += price < sum(cap.values())/sum(mass)-1e-7
            if kernels:
                if t == sum(w):
                    positive = kernel_split(a, p, w, q, positive_floor=1e-4)
                    counts["normalized strict-floor ordered half feasible"] += (
                        positive is not None and positive[0] <= 1+1e-8)
                for name, pooled in (("ordered", False), ("pooled", True)):
                    counts[name+" kernel "+kernel_result(a, p, w, q, pooled)] += 1
                repaired = kernel_result(a, p, w, q, pooled=True, shared_columns=True,
                                         capacity_law="same")
                counts["shared-column same-law kernel "+repaired] += 1
    for key, value in sorted(counts.items()):
        print(f"{key}: {value}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--replay", type=int, choices=(3, 4, 5))
    parser.add_argument("--attempts", type=int, default=7000)
    parser.add_argument("--seed", type=int)
    parser.add_argument("--cuts", action="store_true", help="minimize nonempty q=3 cuts")
    parser.add_argument("--kernels", action="store_true", help="solve q=3 kernel LPs")
    parser.add_argument("--critical", action="store_true", help="also locate q=3 interior crossings numerically")
    args = parser.parse_args()
    controls()
    if args.replay:
        replay(args.replay, args.attempts,
               args.seed if args.seed is not None else 79467+79*(args.replay-3),
               args.cuts, args.kernels, args.critical)
