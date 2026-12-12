"""Exact integer checks for the common-successor cut and attempted stronger signs."""

from itertools import combinations


def host(r, widths):
    """Replace selected vertices in C_(3r+1)(1,...,r) by tight circulants."""
    m = 3*r + 1
    blocks = []
    n = 0
    for i in range(m):
        size = 1 + 3*widths.get(i, 0)
        blocks.append(list(range(n, n+size)))
        n += size
    out = [set() for _ in range(n)]
    for i, block in enumerate(blocks):
        cross = set().union(*(blocks[(i+t) % m] for t in range(1, r+1)))
        for p, j in enumerate(block):
            out[j] = cross | {block[(p+k) % len(block)] for k in range(1, widths.get(i, 0)+1)}
    return blocks, out


def double(r):
    blocks, out = host(r, {0: 1, r: 1})

    def price(i):
        return {0: 4, r: 3, r+1: 13, 2*r+1: 16}.get(i, 9)

    a = [price(i) for i, block in enumerate(blocks) for _ in block]
    b = [price((r-i) % (3*r+1)) for i, block in enumerate(blocks) for _ in block]
    return out, a, b, 9*r+7


def triple(r):
    blocks, out = host(r, {0: 1, r: 3, 2*r: 2})
    k, v, b0 = blocks[0], blocks[r], blocks[2*r]
    out[k[0]] -= set(v[:9])
    out[v[9]].remove(b0[0])
    out[b0[0]].add(k[0])
    a = [2, 231, 2, 2] + [119]*(r-1)
    a += [31, 31, 31, 6, 31, 31, 6, 31, 31, 6] + [121] + [119]*(r-2)
    a += [25, 23, 23, 25, 23, 25, 23] + [189] + [119]*(r-1)
    b = [42, 42, 42, 35] + [119]*(r-2) + [180]
    b += [5, 5, 47, 5, 5, 47, 5, 5, 5, 47] + [119]*(r-1)
    b += [7, 54, 7, 54, 7, 54, 54] + [119]*(r-1) + [195]
    return out, a, b, 119*r+118


def is_prime(out, parents):
    """Close each pair under all external distinguishers."""
    n = len(out)
    for i, j in combinations(range(n), 2):
        forced = {i, j}
        todo = [j]
        while todo and len(forced) < n:
            k = todo.pop()
            new = ((out[k] ^ out[i]) | (parents[k] ^ parents[i])) - forced
            forced.update(new)
            todo.extend(new)
        if len(forced) != n:
            return False
    return True


def verify(out, a, b, d, prime):
    n = len(out)
    vertices = set(range(n))
    assert len(a) == len(b) == n and min(a+b) > 0 and sum(a) == sum(b)
    parents = [{j for j in vertices if i in out[j]} for i in range(n)]

    def wt(s):
        return sum(a[i] for i in s)

    for i in vertices:
        assert wt(out[i]) == d
        assert sum(b[j] for j in parents[i]) == d
        first = out[i]
        second = set().union(*(out[j] for j in first))
        assert i not in first and (first | second).isdisjoint(parents[i])
        assert {i} | first | second | parents[i] == vertices
        seen = {i}
        while seen != vertices:
            more = seen | set().union(*(out[j] for j in seen))
            assert seen < more
            seen = more
    for i, j in combinations(vertices, 2):
        for f in out, parents:
            assert f[i] - f[j] and f[j] - f[i]
    assert is_prime(out, parents) == prime

    w = sum(a)
    score = missed = 0
    for i in vertices:
        for j in out[i]:
            common = out[i] & out[j]
            extra = set().union(*(out[k] for k in common)) - out[j]
            score += a[i]*a[j]*(wt(extra)-wt(common))
            left = parents[i] | parents[j]
            right = {j} | out[j] | extra
            assert left.isdisjoint(right)
            missed += a[i]*a[j]*(w-wt(left | right))
    variance = sum(a[i]*(wt(parents[i])-d)**2 for i in vertices)
    diagonal = sum(a[i]**2 * wt(parents[i]) for i in vertices)
    assert w*d*(w-3*d) == score + variance + diagonal + missed
    print(f"n={n} prime={prime} W={w} d={d} S={score} V={variance} U={missed}")
    return score, variance, missed


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    for r in (1, 2, 3, 7):
        _, graph = host(r, {})
        weights = [3] * len(graph)
        assert verify(graph, weights, weights, 3*r, True) == (0, 0, 0)
    for r in (2, 3, 4, 10, 12, 20):
        assert verify(*double(r), False) == (280-108*r, 716, 0)
    for r in (3, 6, 10, 20, 21, 25):
        assert verify(*triple(r), True) == (1156418-193970*r, 2850694, 74350)
