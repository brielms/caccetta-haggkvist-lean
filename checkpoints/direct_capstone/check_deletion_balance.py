"""Exact integer elimination of one restored-head deficit per candidate."""

from functools import cache, reduce
from math import gcd


def slack(rows, q, p):
    mass = sum(p)
    return tuple(mass - p[j] - q * sum(p[i] for i, row in enumerate(rows) if row & (1 << j))
                 for j in range(len(rows)))


def mix(a, x, b, y):
    values = [a * v + b * w for v, w in zip(x, y)]
    divisor = reduce(gcd, values)
    return tuple(z // divisor for z in values)


def eliminate(rows, q, candidates):
    """Return a root measure or a measure strictly overloading all active heads.

    Keys are restored heads. Each nonnegative integer candidate has positive
    mass and meets all head bounds except possibly the head given by its key.
    """
    active = dict(candidates)
    if not active:
        raise ValueError("At least one candidate is required")
    history = []
    while active:
        scores = {u: slack(rows, q, p) for u, p in active.items()}
        for u, p in active.items():
            assert len(p) == len(rows) and min(p) >= 0 and sum(p) > 0
            assert all(z >= 0 for j, z in enumerate(scores[u]) if j != u)
            if scores[u][u] >= 0:
                return 'root', p
        u = next(iter(active))
        pivot = active.pop(u)
        if not active:
            negative = pivot
            break
        deficit = -scores[u][u]
        history.append((u, pivot, tuple(active)))
        for v, old in active.items():
            active[v] = mix(deficit, old, scores[v][u], pivot)

    # Remaining heads have integral slack at most -1. Amplify that margin
    # before restoring the pivot, whose own deficit is strictly negative.
    for u, pivot, remaining in reversed(history):
        s = slack(rows, q, pivot)
        assert slack(rows, q, negative)[u] == 0
        scale = 1 + max(0, *(s[v] for v in remaining))
        negative = mix(scale, negative, 1, pivot)
    assert all(slack(rows, q, negative)[u] < 0 for u in candidates)
    return 'overload', negative


def from_graph(rows, q):
    """Compute a root measure or a reverse overload on its positive support, from the arcs alone."""
    if not rows or q < 1:
        raise ValueError("The graph and cutoff must be positive")
    if any(row < 0 or row >= 1 << len(rows) for row in rows):
        raise ValueError("An arc endpoint is outside the graph")

    @cache
    def visit(graph):
        if len(graph) == 1:
            return ('overload' if graph[0] else 'root'), (1,)
        candidates = {}
        for u in range(len(graph)):
            low = (1 << u) - 1
            child = tuple((row & low) | ((row >> (u + 1)) << u)
                          for i, row in enumerate(graph) if i != u)
            kind, weights = visit(child)
            parent = weights[:u] + (0,) + weights[u:]
            if kind == 'overload' or slack(graph, q, parent)[u] >= 0:
                return kind, parent
            candidates[u] = parent
        return eliminate(graph, q, candidates)

    kind, p = visit(tuple(rows))
    final = slack(rows, q, p)
    assert min(p) >= 0 and sum(p) > 0
    if kind == 'root':
        assert min(final) >= 0
    else:
        assert all(s < 0 for s, w in zip(final, p) if w > 0)
    return kind, p


if __name__ == '__main__':
    prime = (44, 1, 24, 176, 130, 208, 6, 66)
    a = (1, 1, 0, 0, 0, 1, 0, 1)
    b = (2, 2, 1, 0, 1, 1, 0, 1)
    sa, sb = slack(prime, 3, a), slack(prime, 3, b)
    assert (sa[6], sa[3], sb[6], sb[3]) == (-2, 1, 2, -1)
    assert sum(b) * sa[6] + sum(a) * sb[6] < 0  # Equal probability per child fails.
    kind, p = eliminate(prime, 3, {6: a, 3: b})
    assert kind == 'root' and p == (3, 3, 1, 0, 1, 2, 0, 2)
    print("Prime order 8: repaired weights", p, "with slack", slack(prime, 3, p))

    # Both initial candidates lose two units at their own head and can return
    # only one at the other. Move one unit off a parent of 6 in the second child.
    before = (1, 1, 1, 0, 0, 0, 0, 1)
    assert (slack(prime, 3, before)[6], slack(prime, 3, before)[3]) == (1, -2)
    assert eliminate(prime, 3, {6: a, 3: before})[0] == 'overload'
    after = list(before)
    after[7] -= 1
    after[4] += 1
    assert (slack(prime, 3, after)[6], slack(prime, 3, after)[3]) == (4, -2)
    assert eliminate(prime, 3, {6: a, 3: after}) == ('root', p)

    for q in range(2, 8):
        # The q-cycle exercises the negative branch. It has a forbidden q-cycle.
        cycle = [1 << ((i + 1) % q) for i in range(q)]
        sinks = {u: tuple(int(i == (u - 1) % q) for i in range(q)) for u in range(q)}
        kind, p = eliminate(cycle, q, sinks)
        assert kind == 'overload' and max(slack(cycle, q, p)) < 0
        for d in range(1, 7):
            n = q * d + 1
            rows = [sum(1 << ((i + k) % n) for k in range(1, d + 1)) for i in range(n)]
            holes = {(k * d) % n for k in range(q)}
            children = {u: tuple(int((i - u) % n not in holes) for i in range(n)) for u in range(n)}
            kind, p = eliminate(rows, q, children)
            assert kind == 'root' and p == (1,) * n
    print("All 36 tight circulants returned the uniform root measure. All six forbidden cycles overloaded.")

    ce = [7056, 8, 7088, 1125, 2818, 7057, 4916, 2, 2690, 2178, 4436, 130, 18]
    controls = [(prime, 3), ((242, 244, 248, 113, 288, 320, 384, 272, 512, 15), 3)]
    for n in range(13, 17):
        if n > 13:
            ce[1 if n == 14 else n - 2] = 1 << (n - 1)
            ce.append(8)
        controls.append((tuple(ce), n - 10))
    controls.append((tuple(sum(1 << ((i + k) % 10) for k in (1, 2, 3)) for i in range(10)), 3))
    for graph, q in controls:
        kind, p = from_graph(graph, q)
        assert kind == 'root'
        print(f"Order {len(graph)}, cutoff {q}, root measure from arcs alone: {p}")
    assert from_graph((2, 4, 1), 3)[0] == 'overload'
