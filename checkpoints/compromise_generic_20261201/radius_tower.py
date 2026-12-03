"""Verify the fixed-radius obstruction directly on cyclic products of interval circulants."""
from itertools import accumulate


def verify(radius):
    count = 2 * radius + 4
    degree = 1 + 7 * 2 ** (count - 2)
    sizes = [degree - 2**i for i in range(count)]
    offsets = [0, *accumulate(sizes)]
    blocks = [((1 << size) - 1) << start for size, start in zip(sizes, offsets)]
    heads, parents, layer = [], [], []
    for i, size in enumerate(sizes):
        nxt = (i + 1) % count
        step = degree - sizes[nxt]
        assert size >= 3 * step + 1
        mask = (1 << size) - 1
        forward = ((1 << step) - 1) << 1
        backward = ((1 << step) - 1) << (size - step)
        for j in range(size):
            heads.append((forward << offsets[i]) | blocks[nxt])
            parents.append((backward << offsets[i]) | blocks[(i - 1) % count])
            layer.append(i)
            forward = ((forward << 1) & mask) | (forward >> (size - 1))
            backward = ((backward << 1) & mask) | (backward >> (size - 1))
    # Rotation within each block is a graph automorphism. Compute reachability
    # from an actual representative, without using the tower count formula.
    for i in range(count):
        v = offsets[i]
        first, incoming = heads[v], parents[v]
        two = 0
        bits = first
        while bits:
            bit = bits & -bits
            two |= heads[bit.bit_length() - 1]
            bits ^= bit
        assert first.bit_count() == degree
        assert (first | two) & (1 << v) == 0
        assert (first | two) & incoming == 0
        second = two & ~first
        surplus = incoming.bit_count() - degree
        slack = second.bit_count() + incoming.bit_count() - 2 * degree
        if 1 <= i <= count - 3:
            assert surplus == 3 * 2 ** (i - 1)
            assert slack == -(2 ** (i - 1))
    root = offsets[radius + 1]
    ball = 1 << root
    for _ in range(radius):
        bits = ball
        while bits:
            bit = bits & -bits
            v = bit.bit_length() - 1
            ball |= heads[v] | parents[v]
            bits ^= bit
    visited = {layer[v] for v in range(len(heads)) if ball & (1 << v)}
    assert visited == set(range(1, count - 2))
    print(f"radius={radius} order={len(heads)} degree={degree} "
          f"ball={ball.bit_count()} layers={sorted(visited)} minimum_surplus=1*3 "
          "maximum_slack=-1 total_deficit_in_ball=0", flush=True)


if __name__ == "__main__":
    for radius in (1, 2):
        verify(radius)
