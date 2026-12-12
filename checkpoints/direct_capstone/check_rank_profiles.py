"""Exact finite checks of the cyclic rank inequality. Run in Colab."""

from fractions import Fraction as F


def profile(misses):
    """Twice the two areas, with the slot widths set to one."""
    upper = lower = 0
    for row in misses:
        for x, d in enumerate(sorted(row)):
            upper += max(0, 2 * d - (2 * x + 1))
            lower += max(0, (2 * x + 1) - 2 * d)
    return upper, lower


def sharp(q, steps):
    """The graph is a strict total order. Multiplicity is allowed in each list."""
    m = q * steps
    missed = []
    for i in range(q):
        # The key of a slot is the start of its block in the doubly infinite tiling.
        # Starts in the next list are one greater modulo q. A block at s
        # therefore has exactly clamp(s+1,0,m) keys before it in that list.
        keys = [x - (x - i) % q for x in range(m)]
        nxt = [x - (x - i - 1) % q for x in range(m)]
        row = [max(0, min(m, s + 1)) for s in keys]
        if steps <= 4:
            assert all(d == sum(y <= s for y in nxt) for d, s in zip(row, keys))
        missed.append(row)
    p, n = profile(missed)
    assert n <= (q - 1) ** 2 * p and p
    return p, n


def triangle():
    rows = [130816, 433921, 290689, 233221, 240449, 30477, 355105, 317201, 261632,
               523264, 116817920, 116477952, 116556800, 116721664, 83006464, 116793344,
               116413440, 133439488, 133695488, 511, 34078974, 72876154, 43516028,
               35127518, 67633279, 17301758, 5243134]
    lists = [[19, 6, 4, 2, 24, 1, 3, 5, 7],
             [18, 16, 10, 9, 17, 0, 8, 11, 15],
             [13, 12, 21, 25, 20, 22, 14, 26, 23]]
    assert sorted(sum(lists, [])) == list(range(27))
    assert all(r.bit_count() == 9 for r in rows)
    missed = []
    for i in range(3):
        nxt = lists[(i + 1) % 3]
        missing = [sum(1 - (rows[x] >> y & 1) for y in nxt) for x in lists[i]]
        missed.append(sorted(missing))
    p, n = profile(missed)
    assert n > 4 * p
    hits = [(x, y, z) for x in lists[0] for y in lists[1] for z in lists[2]
            if rows[x] >> y & 1 and rows[y] >> z & 1 and rows[z] >> x & 1]
    assert hits
    print("Triangle control", missed, "areas", p, n, "witness", hits[0])


def scaled(r, scale):
    """Three consecutive r-vertex intervals of the tight (3r+1)-circulant.

    The final crossing skips one leftover vertex. Scaling the incidences
    is a negative control outside the hypotheses of the theorem.
    """
    p = n = F(0)
    for skip in (0, 0, 1):
        for x in range(r):
            y = max(F(0), r - scale * (r - x - skip))
            a = max(0, y - x) ** 2 - max(0, y - x - 1) ** 2
            p += a
            n += a + 2 * x + 1 - 2 * y
    return n - 4 * p


if __name__ == "__main__":
    for q in range(2, 11):
        for t in range(1, 5):
            sharp(q, t)
        p, n = sharp(q, 500)
        print("Order of lists", q, "ratio", F(n, p), "limit", (q - 1) ** 2)
    triangle()
    for r in (2, 100, 1000, 2000, 10000):
        base, larger = scaled(r, F(1)), scaled(r, F(1001, 1000))
        print("Circulant degree", r, "scores", base, larger)
        assert base == -2 * r
        if r >= 2000:
            assert larger > 0
