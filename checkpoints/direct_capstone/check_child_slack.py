"""Exact successor bottlenecks, child prices, and weighted deficit transports."""

import argparse
from collections import Counter
from fractions import Fraction
from functools import cache
from math import lcm

import networkx as nx
import numpy as np
from sympy import Matrix, eye, ones, zeros

from check_completed_pivots import check_support
from check_diagonal_cuts import ORDERED_NINE, cycle_chords, square_sides, successor_stages
from check_neighborhood_weights import circulant, matrix
from check_pivot_routing import flat_weights, hard, square_candidates


def exact_minimum(b, costs, basis):
    """Bland pivots from a feasible basis with right-hand side all ones."""
    basis = list(basis)
    while True:
        inverse = b[:, basis].inv()
        values = inverse*ones(b.rows, 1)
        dual = costs[basis, :].T*inverse
        reduced = costs.T-dual*b
        assert min(values) >= 0
        entering = next((j for j in range(b.cols) if reduced[j] < 0), None)
        if entering is None:
            assert (costs[basis, :].T*values)[0] == sum(dual)
            return basis, values, inverse
        direction = inverse*b[:, entering]
        leaving = min((values[i]/v, basis[i], i) for i, v in enumerate(direction) if v > 0)[2]
        basis[leaving] = entering


@cache
def child_basis(rows):
    n = len(rows)
    m = Matrix(n, n, lambda i, j: int(i == j)+3*((rows[i] >> j) & 1))
    b = m.T.row_join(eye(n)).col_join(ones(1, n).row_join(zeros(1, n)))
    artificial = zeros(n, 1).col_join(ones(1, 1))
    basis, values, inverse = exact_minimum(b.row_join(artificial),
                                           zeros(2*n, 1).col_join(ones(1, 1)),
                                           range(n, 2*n+1))
    if 2*n in basis:
        i = basis.index(2*n)
        if values[i] != 0:
            raise ValueError("The induced graph has no child certificate.")
        row = inverse[i, :]*b
        basis[i] = next(j for j in range(2*n) if j not in basis and row[j])
    return m, b, tuple(basis)


@cache
def child_objective(rows, costs):
    """Price an arbitrary vector on child roots, with exact primal and dual values."""
    n = len(rows)
    for i, row in enumerate(rows):
        if row == 0 and costs[i] == min(costs):
            return tuple(Fraction(j == i) for j in range(n)), Fraction(costs[i])
    m, b, start = child_basis(rows)
    costs = Matrix(costs)
    basis, values, _ = exact_minimum(b, costs.col_join(zeros(n, 1)), start)
    law = zeros(n, 1)
    for j, value in zip(basis, values):
        if j < n:
            law[j] = value
    assert min(law) >= 0 and sum(law) == 1 and max(m.T*law) <= 1
    return tuple(map(Fraction, law)), Fraction((costs.T*law)[0])


def child_minimum(rows, prices):
    costs = tuple(prices[i]+3*sum(prices[h] for h in range(len(rows)) if row & (1 << h))
                  for i, row in enumerate(rows))
    return child_objective(rows, costs)


def exterior_floors(a, w, k):
    """How much mass every admissible child law must miss at each exterior head."""
    rows = tuple(sum(int(a[x, h]) << j for j, h in enumerate(k)) for x in k)
    ext = set().union(*(set(np.flatnonzero(a[x])) for x in k))-set(k)
    floors = {}
    for h in ext:
        missed = tuple(int(not a[x, h]) for x in k)
        _, floor = child_objective(rows, missed)
        floors[h] = w[h]*floor
    return floors


def return_floor(a, w, k, out, s, t, floors):
    """Optimize inside the full successor block and use separate floors at outside heads."""
    rows = tuple(sum(int(a[x, h]) << j for j, h in enumerate(k)) for x in k)
    costs = tuple(w[x]+s*sum(w[h] for h in out if a[x, h]) for x in k)
    _, local_price = child_objective(rows, costs)
    return t-local_price+s*sum(v for h, v in floors.items() if h not in out)


def child_terms(a, w, k, s, t):
    inner = [sum(w[h] for h in k if a[x, h]) for x in k]
    rows = tuple(sum(int(a[x, h]) << j for j, h in enumerate(k)) for x in k)
    law, value = child_minimum(rows, tuple(w[x] for x in k))
    ext = set().union(*(set(np.flatnonzero(a[x])) for x in k))-set(k)
    missed = {h: w[h]*(1-sum(law[j] for j, x in enumerate(k) if a[x, h])) for h in ext}
    weight = sum(w[x] for x in k)
    internal = weight-value
    bonus = (3-s)*sum(m*v for m, v in zip(law, inner))
    union = s*sum(missed.values())
    assert internal+bonus+union == weight+s*sum(w[h] for h in ext)-t
    assert min(internal, union) >= 0
    return internal, bonus, union, s*max(missed.values(), default=0), law


def pivot_data(a, i, w, s, t):
    out = set(map(int, np.flatnonzero(a[i])))
    stages = []
    for sources, k, rate in successor_stages(a, i, w):
        weight = sum(w[x] for x in k)
        source_weight = sum(w[x] for x in sources)
        missed = out-set(k)-set().union(*(set(np.flatnonzero(a[x])) for x in k))
        internal, bonus, union, one, law = child_terms(a, w, k, s, t)
        floors = exterior_floors(a, w, k)
        trace = s*sum(floors.values())
        block = return_floor(a, w, k, out, s, t, floors)
        multiplier = Fraction(source_weight, weight)
        lower = (s-1)*source_weight+multiplier*(w[i]+s*sum(w[h] for h in missed)+internal)
        full = s*rate*source_weight
        assert full == lower+multiplier*(bonus+union)
        floor_price = lower+multiplier*(bonus+trace)
        assert floor_price <= multiplier*block <= full
        stages.append(dict(sources=sources, k=k, rate=rate, law=law, internal=lower,
                           bonus=lower+multiplier*bonus, one=lower+multiplier*one,
                           trace=floor_price, block=multiplier*block,
                           union=lower+multiplier*union, full=full))
    return stages


def scaled_weights(a, s):
    """Primitive integer forward price at a rational coefficient, of either sign."""
    if s.denominator == 1:
        return flat_weights(a, int(s))
    from math import gcd
    m = Matrix(s.denominator*np.eye(len(a), dtype=int)+s.numerator*a)
    x, den = m.to_DM().solve_den(ones(len(a), 1).to_DM())
    nums = [int(v)*(1 if den > 0 else -1) for v in x.to_Matrix()]
    d = gcd(*nums)
    w = [v//d for v in nums]
    t = w[0]+s*sum(w[j] for j in np.flatnonzero(a[0]))
    assert all(w[i]+s*sum(w[j] for j in np.flatnonzero(a[i])) == t for i in range(len(a)))
    return w, t


def single_scores(a, w, s, t):
    pivots = [pivot_data(a, i, w, s, t) for i in range(len(a))]
    degrees = [sum(w[j] for j in np.flatnonzero(row)) for row in a]
    scores = {}
    for term in ("internal", "bonus", "one", "trace", "block", "union", "full"):
        for stage in ("first", "best"):
            prices = [ss[0][term] if stage == "first" else max(v[term] for v in ss) for ss in pivots]
            scores[term, stage] = sum(wi*(p-s*d) for wi, p, d in zip(w, prices, degrees))
    return scores, pivots, degrees


def all_q_scores(a, w, q):
    arcs, _, chords = cycle_chords(a, q)
    eligible = {(i, j): {y if x == i else x for x, y in ds if i == x or i == y}
                for (i, j), ds in zip(arcs, chords)}
    e = sum(w[i]*w[j] for i, j in arcs)
    first = best = -(q-2)*e
    for i in range(len(a)):
        stages = [rate*sum(w[x] for x in sources)
                  for sources, _, rate in successor_stages(a, i, w, eligible=eligible)]
        first += w[i]*stages[0]
        best += w[i]*max(stages)
    return first, best


def paired_bounds(a, p, w, pivots):
    """Compare each forward lower bound with E and with the two-sided routing target."""
    reverse_t = p[0]+3*sum(p[i] for i in np.flatnonzero(a[:, 0]))
    reverse = [pivot_data(a.T, j, p, 3, reverse_t) for j in range(len(p))]
    arcs = list(zip(*np.nonzero(a)))
    e = sum(p[i]*w[j] for i, j in arcs)
    r = sum(w[i]*p[j] for i, j in arcs)
    p_mass, w_mass = sum(p), sum(w)
    difference = [w_mass*pi-p_mass*wi for pi, wi in zip(p, w)]
    holes = [(i, j) for i in range(len(w)) for j in range(i) if not (a[i, j] or a[j, i])]
    assert 6*p_mass*w_mass*(r-e) == (sum(x*x for x in difference)
                                     +6*sum(difference[i]*difference[j] for i, j in holes))
    scores = {}
    for term in ("internal", "trace", "full"):
        for stage in ("first", "best"):
            amounts = []
            for prices, rows in ((p, pivots), (w, reverse)):
                amounts.append(sum(price*(ss[0][term] if stage == "first" else
                                         max(v[term] for v in ss)) for price, ss in zip(prices, rows)))
            scores[term, stage, "forward"] = amounts[0]-3*e
            scores[term, stage, "two-sided"] = max(amounts)+3*(r-2*e)
    return scores


def balanced_probes(arcs, p, w):
    """Unit marks and both endpoint-preserving perturbations of each basis cycle."""
    n = len(w)
    mass = [p[i]*w[j] for i, j in arcs]
    graph = nx.Graph()
    graph.add_edges_from((i, n+j) for i, j in arcs)
    edge_id = {(i, n+j): e for e, (i, j) in enumerate(arcs)}
    yield tuple(Fraction(1) for _ in arcs)
    for cycle in nx.cycle_basis(graph):
        edges = [edge_id[tuple(sorted((u, h)))] for u, h in zip(cycle, cycle[1:]+cycle[:1])]
        for parity in (0, 1):
            flow = mass.copy()
            amount = min(mass[e] for e in edges[parity::2])
            for k, e in enumerate(edges):
                flow[e] += -amount if k % 2 == parity else amount
            yield tuple(Fraction(v, m) for v, m in zip(flow, mass))


def mark_scores(a, p, w, marks):
    """Integrate child slack at the actual positive levels of each row and column."""
    s = 3
    arcs, forward, backward = square_sides(a)
    marked = dict(zip(arcs, marks, strict=True))
    e = sum(p[i]*w[j] for i, j in arcs)
    rev = sum(w[i]*p[j] for i, j in arcs)
    value, endpoints, deviations, overlap = 0, 0, 0, 0
    f, b = {}, {}
    for z, fs, bs in zip(marks, forward, backward):
        for d in fs:
            f[d] = max(f.get(d, 0), z)
        for d in bs:
            b[d] = max(b.get(d, 0), z)
    for i, h in f.keys() | b.keys():
        value += p[i]*w[h]*max(f.get((i, h), 0), b.get((i, h), 0))
        overlap += p[i]*w[h]*min(f.get((i, h), 0), b.get((i, h), 0))
    internal = missed = union = one = trace = block_loss = 0
    for graph, roots, prices, back in ((a, p, w, False), (a.T, w, p, True)):
        t = prices[0]+s*sum(prices[x] for x in np.flatnonzero(graph[0]))
        for i in range(len(a)):
            out = tuple(map(int, np.flatnonzero(graph[i])))
            row = {j: marked[j, i] if back else marked[i, j] for j in out}
            d = sum(prices[j] for j in row)
            assert sum(prices[j]*z for j, z in row.items()) == d
            endpoints += roots[i]*prices[i]*max(row.values())
            deviations += Fraction(roots[i]*prices[i], 2*d)*sum(prices[j]*abs(z-1) for j, z in row.items())
            previous = 0
            for level in sorted(set(row.values())-{0}):
                k = tuple(j for j in out if row[j] >= level)
                credit, _, gap, largest, _ = child_terms(graph, prices, k, s, t)
                floors = exterior_floors(graph, prices, k)
                unseen = set(out)-set(k)-floors.keys()
                floor_price = return_floor(graph, prices, k, out, s, t, floors)
                true_price = s*sum(prices[h] for h in floors if h not in out)
                factor = roots[i]*(level-previous)
                internal += factor*credit
                union += factor*gap
                one += factor*largest
                trace += factor*s*sum(floors.values())
                block_loss += factor*(true_price-floor_price)
                missed += factor*s*sum(prices[h] for h in unseen)
                previous = level
    fixed = (s-2)*e+s*(rev-e)-s*overlap
    sharp = fixed+endpoints+missed+internal
    full = s*(value+rev-2*e)
    assert sharp+union == full
    assert sharp+trace <= full-block_loss <= full
    return dict(internal_only=fixed+2*sum(x*y for x, y in zip(p, w))+deviations+internal,
                sharp_internal=sharp, one=sharp+one, trace=sharp+trace,
                block=full-block_loss, full=full)


def discharge(pivots, w, degrees, s, direction, hops):
    """Exact Hall cut for paying weighted deficits from nearby positive surpluses."""
    balance = [wi*(max(stage["full"] for stage in stages)/s-d)
               for wi, stages, d in zip(w, pivots, degrees)]
    need = -sum(v for v in balance if v < 0)
    if not need:
        return Fraction(0)
    links = nx.DiGraph()
    links.add_nodes_from(range(len(w)))
    links.add_edges_from((i, j) for i, stages in enumerate(pivots) for j in stages[0]["k"])
    if direction == "either":
        links = links.to_undirected()
    denominator = lcm(*(v.denominator for v in balance))
    graph = nx.DiGraph()
    graph.add_nodes_from(("source", "sink"))
    for i, value in enumerate(balance):
        if value > 0:
            graph.add_edge((i,), "sink", capacity=int(value*denominator))
        if value < 0:
            graph.add_edge("source", i, capacity=int(-value*denominator))
            for j in nx.single_source_shortest_path_length(links, i, cutoff=hops):
                if balance[j] > 0:
                    graph.add_edge(i, (j,), capacity=int(need*denominator)+1)
    return Fraction(nx.maximum_flow_value(graph, "source", "sink"), denominator)-need


def shared_component_budget(a, w, s, t, pivots, degrees, incoming):
    """Check the prefix budget for all common parents of a cyclic terminal component."""
    components = set()
    for stages in pivots:
        k = stages[0]["k"]
        graph = nx.from_numpy_array(a[np.ix_(k, k)], create_using=nx.DiGraph)
        for component in nx.attracting_components(graph):
            if len(component) > 1:
                components.add(tuple(sorted(k[j] for j in component)))
    counts = Counter()
    for c in components:
        heads = set(c).union(*(set(np.flatnonzero(a[x])) for x in c))
        parents = [i for i in range(len(w)) if all(a[i, x] for x in c)]
        parents.sort(key=lambda i: (degrees[i]-incoming[i], i))
        counts["cyclic child rectangles"] += 1
        counts["rectangles with multiple parents"] += len(parents) > 1
        limit = s*sum(w)-t-s*sum(w[x] for x in heads)
        mass = squares = debt = payments = 0
        predecessors = set()
        prefix = []
        for i in parents:
            prefix.append(i)
            mass += w[i]
            squares += w[i]**2
            delta = incoming[i]-degrees[i]
            debt += w[i]*delta
            predecessors.add(i)
            predecessors.update(np.flatnonzero(a[:, i]))
            assert heads.isdisjoint(predecessors)
            unused = sum(w[x] for x in range(len(w)) if x not in heads and x not in predecessors)
            reverse = tuple(sum(int(a[h, x]) << j for j, h in enumerate(prefix)) for x in prefix)
            law, _ = child_minimum(reverse, tuple(w[x] for x in prefix))
            average = sum(v*(incoming[x]-degrees[x]) for x, v in zip(prefix, law))
            external = sum(w[x] for x in predecessors-set(prefix))
            credit = mass+s*external-t-s*average
            assert average >= delta and credit >= 0
            assert (s-1)*mass+s*average+s*unused+credit == limit
            payments += w[i]*(s*unused+credit)
        assert 2*(s*debt+payments)+(s-1)*(mass**2+squares) <= 2*mass*limit
    return counts


CYCLIC_TEN = [2, 212, 560, 385, 104, 73, 392, 772, 517, 49]
CAYLEY_29 = frozenset((8, 10, 12, 15, 18, 26, 27))


def controls():
    for r in (1, 2, 3):
        a = circulant(3*r+1, r)
        scores, pivots, _ = single_scores(a, [1]*len(a), 3, len(a))
        assert all(x == 0 for x in scores.values())
        k = pivots[0][0]["k"]
        assert len(k) == r and child_terms(a, [1]*len(a), k, 3, len(a))[0] == r-1
    a = matrix(CYCLIC_TEN)
    w, t = flat_weights(a, 3)
    scores, pivots, degrees = single_scores(a, w, 3, t)
    assert w == [68, 194, 38, 83, 38, 83, 38, 38, 83, 83]
    assert scores["internal", "best"] == -2280 and scores["one", "best"] == 21873
    assert pivots[1][0]["k"] == (2, 4, 6, 7)
    assert discharge(pivots, w, degrees, 3, "either", 2) == 0
    a = matrix(ORDERED_NINE)
    w, t = flat_weights(a, 3)
    p, _ = flat_weights(a.T, 3)
    score, pivots, degrees = single_scores(a, w, 3, t)
    assert score["full", "first"] < 0 < score["full", "best"]
    assert discharge(pivots, w, degrees, 3, "forward", 1) == Fraction(-154919970, 631)
    assert discharge(pivots, w, degrees, 3, "either", 2) == 0
    base = mark_scores(a, p, w, [1]*int(a.sum()))
    assert base["sharp_internal"] == -4458012 and base["one"] == 5048316
    a = np.array([[int((j-i) % 29 in CAYLEY_29) for j in range(29)] for i in range(29)])
    check_support(a, 3)
    assert hard(a)
    k = tuple(sorted(CAYLEY_29))
    assert all(sum(a[x, h] for x in k) == 2 for h in k)
    assert all(sum(a[x, h] for h in k) == 2 for x in k)
    w = [1]*29
    stage, = pivot_data(a, 0, w, 3, 22)
    assert stage["k"] == k and set(stage["law"]) == {Fraction(1, 7)}
    assert [stage[v]-21 for v in ("internal", "one", "trace", "block", "full")] == [
        -6, Fraction(-27, 7), 21, 21, 21]
    # Translation identifies the forward pivots and inversion identifies the reverse.
    per_pivot_holes = [h for h in range(1, 29) if h not in k and -h % 29 not in k]
    assert Counter(sum(a[x, h] for x in k) for h in per_pivot_holes) == {2: 7, 3: 7}
    symmetric_mark = mark_scores(a, w, w, [1]*int(a.sum()))
    assert [symmetric_mark[v] for v in ("sharp_internal", "one", "trace", "block", "full")] == [
        -957, Fraction(-5829, 7), 609, 609, 609]
    print("Exact child prices, marked cuts and deficit transports passed.", flush=True)


def replay(q, attempts, seed, coefficient, marks, refunds):
    counts = Counter()
    for a, w, t in square_candidates(attempts, counts, q, seed):
        if q != 3:
            first, best = all_q_scores(a, w, q)
            counts["stage one deficient"] += first < 0
            counts["best stage deficient"] += best < 0
            continue
        if coefficient != 3:
            w, t = scaled_weights(a, coefficient)
            if min(w) <= 0:
                continue
        counts["positive at tested coefficient"] += 1
        scores, pivots, degrees = single_scores(a, w, coefficient, t)
        for (term, stage), value in scores.items():
            counts[stage+" "+term+" deficient"] += value < 0
        counts["best full equality"] += scores["full", "best"] == 0
        counts["best trace below full"] += scores["trace", "best"] < scores["full", "best"]
        incoming = [sum(w[j] for j in np.flatnonzero(row)) for row in a.T]
        counts.update(shared_component_budget(a, w, coefficient, t, pivots, degrees, incoming))
        high = [i for i in range(len(w)) if incoming[i] >= degrees[i]]
        heaviest = max(w[i] for i in high)
        # A first-stage routing at any of these pivots with P_i+e_i >= 2d_i suffices.
        counts["heaviest high pivot deficient with trace"] += all(
            pivots[i][0]["trace"] < coefficient*(2*degrees[i]-incoming[i])
            for i in high if w[i] == heaviest)
        if refunds:
            for direction, hops in (("forward", 1), ("either", 1), ("either", 2)):
                counts[f"{direction} {hops} discharge deficient"] += (
                    discharge(pivots, w, degrees, coefficient, direction, hops) < 0)
        if marks:
            p, _ = flat_weights(a.T, 3)
            if min(p) <= 0:
                continue
            for key, amount in paired_bounds(a, p, w, pivots).items():
                counts["mixed "+" ".join(key)+" deficient"] += amount < 0
            probes = balanced_probes(square_sides(a)[0], p, w)
            for j, z in enumerate(probes):
                kind = "constant" if j == 0 else "nonconstant"
                counts[kind+" marks"] += 1
                for label, value in mark_scores(a, p, w, z).items():
                    counts[f"{kind} {label} deficient"] += value < 0
    for key, value in sorted(counts.items()):
        print(f"{key}: {value}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cutoff", type=int, choices=(3, 4, 5), default=3)
    parser.add_argument("--attempts", type=int, default=0)
    parser.add_argument("--seed", type=int)
    parser.add_argument("--coefficient", type=Fraction, default=Fraction(3))
    parser.add_argument("--marks", action="store_true")
    parser.add_argument("--discharge", action="store_true")
    args = parser.parse_args()
    if args.marks and (args.coefficient != 3 or args.cutoff != 3):
        parser.error("the balanced-mark audit uses two coefficient-three prices")
    controls()
    if args.attempts:
        replay(args.cutoff, args.attempts,
               args.seed if args.seed is not None else 79467+79*(args.cutoff-3),
               args.coefficient, args.marks, args.discharge)
