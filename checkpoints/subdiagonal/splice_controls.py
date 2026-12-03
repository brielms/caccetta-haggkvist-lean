"""Endpoint and private-head controls for CycleSpliceDescent.lean."""

from collections import deque


def distance(rows, start, targets, allowed):
    todo = deque([(start, 0)])
    seen = {start}
    while todo:
        x, steps = todo.popleft()
        if x in targets:
            return steps
        for y in (rows[x] & allowed) - seen:
            seen.add(y)
            todo.append((y, steps + 1))
    raise AssertionError("Expected a reachable target")


def check(q, r):
    # Every positive closed walk in this circulant advances at least n.
    n = q * r + 1
    vertices = set(range(n))
    rows = [{(x + jump) % n for jump in range(1, r + 1)} for x in range(n)]
    cycle = list(range(0, n, r))
    anchor = n - 1
    other = [anchor] + [1 + j * r for j in range(q)]
    for ordered in (cycle, other):
        assert len(set(ordered)) == q + 1
        assert all(y in rows[x] for x, y in zip(ordered, ordered[1:] + ordered[:1]))
    assert set(cycle) & set(other) == {anchor}
    exterior = vertices - set(cycle)
    z = other[1]
    two_returns = {y for y in exterior if len(rows[y] & set(cycle)) >= 2}
    h = distance(rows, z, two_returns, exterior)
    assert h == q - 1 and all(y not in two_returns for y in other[1:-1])
    parents = [i for i, x in enumerate(cycle) if z in rows[x]]
    heads = [i for i, x in enumerate(cycle) if x in rows[other[-1]]]
    assert len(parents) == len(heads) == 2
    assert min(h + 2 + (i - j) % len(cycle) for i in parents for j in heads) == q + 1
    bank = set(cycle) | set(other)
    private = bank - {anchor}
    assert all(len(rows[y] & private) == 2 for y in vertices - bank)
    assert len(vertices - private) == q * (r - 2) + 1

    if q >= 4:
        # Drop one label on the unique (q-1)-step return for the added arc.
        cut, y, target = r - 1, 2 * r - 1, 3 * r
        kept = vertices - {cut}
        rows[y].add(target)
        assert len(kept) == q * r and 1 + distance(rows, target, {y}, kept) > q
        degree = [len(rows[x] & kept) for x in kept]
        assert min(degree) == r - 1 and sum(d < r for d in degree) <= r
        assert len(rows[y] & private) >= 3
        assert distance(rows, anchor, {y}, kept - bank) <= 3


if __name__ == "__main__":
    for cutoff in range(2, 25):
        for degree in (cutoff + 1, cutoff + 2):
            check(cutoff, degree)
    print("46 sharp circulants checked, including 42 critical-order degree relaxations.")
