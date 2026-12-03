"""Test the all-root puncture-floor premise on alternating complete fans."""

from argparse import ArgumentParser


def alternating_fans(q):
    """Return a regular graph and a root in a block of size q."""
    if q < 3 or q % 2 == 0:
        raise ValueError("q must be odd and at least three")
    blocks = []
    start = 0
    for i in range(q + 1):
        size = q + i % 2
        blocks.append(list(range(start, start + size)))
        start += size

    rows = {}
    for i, block in enumerate(blocks):
        following = set(blocks[(i + 1) % len(blocks)])
        for j, v in enumerate(block):
            rows[v] = following.copy()
            if len(block) == q + 1:
                rows[v].add(block[(j + 1) % len(block)])
    return rows, blocks[0][0]


def distances(rows, root):
    reached = {root}
    shell = {root}
    sizes = []
    while shell:
        shell = set().union(*(rows[v] for v in shell)) - reached
        sizes.append(len(shell))
        reached.update(shell)
    return sizes


def check(q):
    rows, root = alternating_fans(q)
    r = q + 1
    assert all(len(row) == r and v not in row for v, row in rows.items())
    # An arc either advances one block cyclically or follows an internal
    # (q+1)-cycle. Returning to the initial block takes zero or at least q+1
    # advances, so no positive closed walk can have length at most q.
    sizes = distances(rows, root)
    for j in range(1, q + 1):
        assert sum(sizes[:j]) == r * j - j // 2
    j = q - q // 2
    print(f"q={q} r={r} n={len(rows)} excess over qr={len(rows)-q*r} "
          f"radius={j} puncture={sum(sizes[:j])} full floor={r*j} loss={j//2}")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("q", type=int, nargs="*", default=[5, 9, 13, 25])
    for cutoff in parser.parse_args().q:
        check(cutoff)

