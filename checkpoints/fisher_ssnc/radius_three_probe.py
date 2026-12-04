"""Radius-three growth, deletion and internal out-neighborhood tests on the Fisher archive."""

import gzip
import json
from collections import Counter
from fractions import Fraction
from pathlib import Path

import numpy as np
from scipy.optimize import linprog
from sympy import Matrix, ones


def vertices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def successors(graph, mask):
    result = 0
    for vertex in vertices(mask):
        result |= graph[vertex]
    return result


def incidence(mask, n):
    return [int(mask >> j & 1) for j in range(n)]


def fractions(values):
    return [Fraction(float(value)).limit_denominator(10**7) for value in values]


def exact_mix(rows):
    """Find a nonzero nonnegative mixture of integer rows that is nonnegative, or its strict separator."""
    rows = np.asarray(rows, dtype=int)
    weak = np.flatnonzero(np.min(rows, axis=1) >= 0)
    if len(weak):
        return True
    k, n = rows.shape
    opt = linprog(
        np.zeros(k),
        A_ub=-rows.T,
        b_ub=np.zeros(n),
        A_eq=[np.ones(k)],
        b_eq=[1],
        bounds=(0, None),
    )
    if opt.success:
        weights = fractions(opt.x)
        assert min(weights) >= 0 and sum(weights) > 0
        support = [(i, x) for i, x in enumerate(weights) if x]
        assert all(sum(x * int(rows[i, j]) for i, x in support) >= 0 for j in range(n))
        return True
    opposite = linprog(np.ones(n), A_ub=rows, b_ub=-np.ones(k), bounds=(0, None))
    assert opposite.success
    witness = fractions(opposite.x)
    assert min(witness) >= 0
    assert all(sum(int(a) * x for a, x in zip(row, witness)) < 0 for row in rows)
    return False


def sink_components(graph, subset):
    """Find each terminal strongly connected component inside the induced open out-neighborhood."""
    reach = {}
    for u in vertices(subset):
        ball = 1 << u
        while True:
            new = ball | (successors(graph, ball) & subset)
            if new == ball:
                break
            ball = new
        reach[u] = ball
    out = set()
    for u, ball in reach.items():
        if all(reach[v] == ball for v in vertices(ball)):
            out.add(ball)
    return sorted(out)


def out_packing(graph, adj, u):
    """Fractionally pack open successor sets rooted within distance two of u."""
    middle = graph[u]
    allowed = list(vertices((1 << u) | middle | successors(graph, middle)))
    local = adj[allowed]
    primal = linprog(
        -np.ones(len(allowed)), A_ub=local.T, b_ub=np.ones(len(graph)), bounds=(0, None)
    )
    assert primal.success
    weights = fractions(primal.x)
    cover = fractions(-primal.ineqlin.marginals)
    assert min(weights + cover) >= 0
    for j in range(len(graph)):
        assert sum(x for x, i in zip(weights, allowed) if graph[i] >> j & 1) <= 1
    for i in allowed:
        assert sum(cover[j] for j in vertices(graph[i])) >= 1
    assert sum(weights) == sum(cover)
    return {
        "ratio": str(sum(weights)),
        "root": u,
        "graph_masks": graph,
        "packing": [[i, str(x)] for i, x in zip(allowed, weights) if x],
        "cover": [[j, str(x)] for j, x in enumerate(cover) if x],
    }


def analyze(graph, counts, extrema):
    n = len(graph)
    adj = np.array([incidence(row, n) for row in graph])
    assert (
        not np.diag(adj).any()
        and not np.any(adj * adj.T)
        and not np.any((adj @ adj) * adj.T)
    )
    ball3 = [g | successors(graph, g | successors(graph, g)) for g in graph]
    assert all(not (v >> u & 1) for u, v in enumerate(ball3))
    scalar = np.array([incidence(mask, n) for mask in ball3]) - 3 * adj
    basic = exact_mix(scalar)
    counts["weighted_singleton_R3_pass" if basic else "weighted_singleton_R3_fail"] += 1
    if 0 in graph:
        counts["global_sink_hosts"] += 1
        return
    counts["sink_free_hosts"] += 1
    all_terminal = [sink_components(graph, mask) for mask in graph]
    sinks = [
        [s.bit_length() - 1 for s in terminal if s.bit_count() == 1]
        for terminal in all_terminal
    ]
    if all(sinks):
        counts["every_neighborhood_has_a_sink"] += 1
    if not any(sinks):
        counts["no_neighborhood_has_a_sink"] += 1
    # Deletion rows encode subset_deficit with n=2. A proper set with empty
    # external first boundary cannot be used for its strict inequality.
    sets = {1 << u for u in range(n)}
    for u, components in enumerate(all_terminal):
        sets.add(graph[u])
        for component in components:
            sets.update((component, component | (1 << u)))
    cuts = []
    nonsingleton = []
    for subset in sorted(sets):
        image = successors(graph, subset)
        boundary = image & ~subset
        if not boundary:
            continue
        layer = successors(graph, image)
        new = (layer | successors(graph, layer)) & ~image
        cuts.append(np.array(incidence(new, n)) - 2 * np.array(incidence(boundary, n)))
        if subset.bit_count() > 1:
            nonsingleton.append(cuts[-1])
    assert cuts
    restricted = bool(nonsingleton) and exact_mix(nonsingleton)
    counts[
        "nonsingleton_deletion_R3_pass"
        if restricted
        else "nonsingleton_deletion_R3_fail"
    ] += 1
    passes = exact_mix(cuts)
    counts["deletion_R3_pass" if passes else "deletion_R3_fail"] += 1
    # The determinant is 1 mod 3. Exact inverse row and column sums avoid
    # guessing denominators and classify even equalizers with tiny entries.
    mat = Matrix((np.eye(n, dtype=int) + 3 * adj).tolist())
    inv = mat.inv(method="DM")
    unit = ones(n, 1)
    raw_x = [Fraction(a) for a in inv.T * unit]
    raw_y = [Fraction(a) for a in inv * unit]
    if min(raw_x + raw_y) <= 0:
        return
    for i in range(n):
        assert raw_y[i] + 3 * sum(raw_y[j] for j in vertices(graph[i])) == 1
        assert raw_x[i] + 3 * sum(raw_x[j] for j in range(n) if graph[j] >> i & 1) == 1
    counts["positive_inverse_hosts"] += 1
    if all(sinks):
        sink_bound = sum(
            raw_y[u] * (raw_y[u] - min(raw_y[v] for v in sinks[u])) for u in range(n)
        )
        counts[
            "sink_drift_negative" if sink_bound < 0 else "sink_drift_nonnegative"
        ] += 1
        if sink_bound < 0 and (
            "sink_witness" not in extrema
            or n < len(extrema["sink_witness"]["graph_masks"])
        ):
            extrema["sink_witness"] = {
                "graph_masks": graph,
                "y": [str(t) for t in raw_y],
                "three_times_bound": str(sink_bound),
            }
    certificates = [out_packing(graph, adj, u) for u in range(n)]
    packing = [Fraction(data["ratio"]) for data in certificates]
    for key, value in (
        ("weakest_root", min(packing)),
        ("weakest_host_best_root", max(packing)),
    ):
        if key not in extrema or value < Fraction(extrema[key]["ratio"]):
            extrema[key] = certificates[packing.index(value)]
    if max(packing) <= 2:
        counts["all_roots_packing_at_most_two"] += 1


def circle(n, k):
    return [sum(1 << ((i + d) % n) for d in range(1, k + 1)) for i in range(n)]


def c4_substitute(inner):
    k = len(inner)
    return [
        (inner[u] << (b * k)) | (((1 << k) - 1) << (((b + 1) % 4) * k))
        for b in range(4)
        for u in range(k)
    ]


def controls():
    result = {}
    tests = {
        "circle7": circle(7, 2),
        "circle10": circle(10, 3),
        "double_C4": c4_substitute(circle(4, 1)),
        "triple_C4": c4_substitute(c4_substitute(circle(4, 1))),
    }
    for name, g in tests.items():
        adj = np.array([incidence(h, len(g)) for h in g])
        assert not np.any((adj @ adj) * adj.T)
        data = out_packing(g, adj, 0)
        distances = g[0] | successors(g, g[0] | successors(g, g[0]))
        result[name] = {
            "packing": data["ratio"],
            "ball_over_out": str(Fraction(distances.bit_count(), g[0].bit_count())),
            "terminal_component_orders": [
                s.bit_count() for s in sink_components(g, g[0])
            ],
        }
    return result


def main():
    archive = Path(globals().get("__file__", "radius_three_probe.py")).with_name(
        "homotopy_cases.jsonl.gz"
    )
    if not archive.exists():
        archive = Path("homotopy_cases.jsonl.gz")
    counts, extrema = Counter(), {}
    with gzip.open(archive, "rt") as stream:
        for line in stream:
            masks, _, _ = json.loads(line)
            analyze(masks, counts, extrema)
            counts["hosts"] += 1
    report = {
        "counts": dict(sorted(counts.items())),
        "extrema": extrema,
        "controls": controls(),
    }
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
