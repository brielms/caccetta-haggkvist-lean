"""Exact integer elimination of one restored-head deficit per candidate."""

from functools import reduce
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
