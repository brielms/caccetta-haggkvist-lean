"""Exact finite audits for DATG 114. Vertices start at zero."""
from fractions import Fraction
from itertools import combinations, product


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask -= bit


def union(rows, mask):
    result = 0
    for index in bits(mask):
        result |= rows[index]
    return result


def transpose(rows):
    return tuple(sum(1 << index for index, row in enumerate(rows) if row >> col & 1)
                 for col in range(len(rows)))


def independent(rows, mask):
    if not mask:
        yield 0
        return
    bit = mask & -mask
    rest = mask ^ bit
    yield from independent(rows, rest)
    for sub in independent(rows, rest & ~rows[bit.bit_length() - 1]):
        yield sub | bit


def family(rows):
    full = (1 << len(rows)) - 1
    incoming = transpose(rows)
    adj = tuple(left | right for left, right in zip(rows, incoming))
    stable = list(independent(adj, full))
    kernels = {}
    for chosen in stable:
        covered = chosen | union(incoming, chosen)
        if covered | union(incoming, covered) == full:
            kernels[chosen] = covered
    assert kernels
    return stable, kernels


def graphs(order, oriented):
    pairs = list(combinations(range(order), 2))
    for states in product(range(3 if oriented else 4), repeat=len(pairs)):
        rows = [0] * order
        for (left, right), state in zip(pairs, states):
            if state & 1:
                rows[left] |= 1 << right
            if state & 2:
                rows[right] |= 1 << left
        yield tuple(rows)


def split(rows, target):
    incoming = transpose(rows)
    asym = tuple(row & ~back for row, back in zip(rows, incoming))

    def dag(mask):
        while mask:
            rest = mask & union(asym, mask)
            if rest == mask:
                return False
            mask = rest
        return True

    part = target
    while True:
        if dag(part) and dag(target ^ part):
            return part, target ^ part
        if not part:
            return None
        part = (part - 1) & target


def audit(rows):
    order = len(rows)
    full = (1 << order) - 1
    incoming = transpose(rows)
    adj = tuple(left | right for left, right in zip(rows, incoming))
    stable, kernels = family(rows)
    size = min(map(int.bit_count, kernels))
    assert 2 * size <= order
    pair = any(not first & second for first in kernels for second in kernels)
    assert pair, rows
    for support in stable:
        targets = union(rows, support)
        parts = split(rows, targets)
        if parts is None:
            assert any((incoming[num] & ~rows[num] & targets).bit_count() > 2
                       for num in bits(targets))
            continue
        for part in parts:
            hit = support & union(incoming, part)
            assert any(not chosen & hit and not part & ~cover
                       for chosen, cover in kernels.items())

    def deficiency(mask):
        return mask.bit_count() - union(adj, mask).bit_count()

    side = max(stable, key=deficiency)
    boundary = union(adj, side)
    outside = full ^ (side | boundary)
    assert all(2 * (mask & outside).bit_count() <= outside.bit_count() for mask in stable)
    labels = list(bits(boundary))
    choices = [list(bits(adj[num] & side)) for num in labels]
    match = max((mates for mates in product(*choices) if len(set(mates)) == len(mates)),
                key=lambda mates: sum(rows[mate] >> num & 1 for num, mate in zip(labels, mates)))
    free = side ^ sum(1 << mate for mate in match)
    target = union(rows, free)
    assert all((incoming[num] & side).bit_count() >= 2 for num in bits(target))
    if max(map(int.bit_count, incoming)) <= 4:
        assert split(rows, target) is not None
    for chosen, cover in kernels.items():
        saved = sum(bool(rows[num] & cover) for num in bits(free))
        bound = (chosen & outside).bit_count() + side.bit_count() - saved
        assert any(not sub & ~chosen and sub.bit_count() <= bound for sub in kernels)


def substitute(base, fibers):
    blocks = []
    offset = 0
    for fiber in fibers:
        blocks.append(((1 << len(fiber)) - 1) << offset)
        offset += len(fiber)
    rows = []
    for num, fiber in enumerate(fibers):
        start = len(rows)
        rows.extend((row << start) | union(blocks, base[num]) for row in fiber)
    result = set()
    for support in family(base)[1]:
        expected = {0}
        for num in bits(support):
            if union(base, base[num]) & support:
                options = family(fibers[num])[0][1:]
            else:
                options = family(fibers[num])[1]
            start = (blocks[num] & -blocks[num]).bit_length() - 1
            expected = {mask | (option << start) for mask in expected for option in options}
        result.update(expected)
    assert result == family(rows)[1].keys()


def tournament(order, paley=False):
    steps = [1, 2, 4] if paley else range(1, order // 2 + 1)
    return [sum(1 << ((num + step) % order) for step in steps) for num in range(order)]


def strong_prime(rows):
    full = (1 << len(rows)) - 1
    incoming = transpose(rows)
    for direction in rows, incoming:
        reached = 1
        while reached != full:
            more = reached | union(direction, reached)
            assert more != reached
            reached = more
    for left, right in combinations(range(len(rows)), 2):
        hull = (1 << left) | (1 << right)
        while hull != full:
            more = hull
            for num in bits(hull):
                more |= (rows[num] ^ rows[left]) | (incoming[num] ^ incoming[left])
            assert more != hull
            hull = more


def ports(order, count, paley=False):
    core = tournament(order, paley)
    rows = core + [1 << num for num in range(order)]
    mask = (1 << order) - 1
    leaves = mask << order
    for port in range(1, count + 1):
        for num in bits(port):
            rows[num] |= 1 << len(rows)
        rows.append(leaves | (mask ^ port) | (((1 << (port - 1)) - 1) << (2 * order)))
    strong_prime(rows)
    half = order // 2
    columns = [(1 << num) | (row << order) for num, row in enumerate(core)]
    actual = family(rows)[1]
    assert set(columns) <= actual.keys()
    assert all((chosen & leaves).bit_count() >= half for chosen in actual)
    assert min(map(int.bit_count, actual)) == half + 1
    if paley:
        assert all(first & second for first in actual for second in actual)
    loads = [Fraction(sum(chosen >> num & 1 for chosen in columns), order)
             for num in range(len(rows))]
    assert max(loads) == Fraction(half, order)
    print('ports', order, count, 'membership', max(loads), 'uniform', Fraction(half + 1, len(rows)))


def main():
    tournaments = 0
    for states in product((0, 1), repeat=15):
        rows = [0] * 6
        for pair, state in zip(combinations(range(6), 2), states):
            rows[pair[state]] |= 1 << pair[1 - state]
        assert split(rows, 63) is not None
        tournaments += 1
    print('six-vertex tournaments', tournaments)
    for order, oriented in [(2, False), (3, False), (4, False), (5, True)]:
        checked = 0
        for rows in graphs(order, oriented):
            if all(rows):
                audit(rows)
                checked += 1
        print('sink-free', order, 'oriented' if oriented else 'general', checked)
    fibers = [(0,), (0, 0), (2, 0), (2, 1), (2, 4, 1)]
    for base in graphs(3, False):
        for parts in product(fibers, repeat=3):
            substitute(base, parts)
    print('full substitution families', 64 * len(fibers) ** 3)
    state = 114
    for trial in range(3000):
        order = 7 + trial % 9
        rows = [1 << ((num + 1) % order) for num in range(order)]
        for left, right in combinations(range(order), 2):
            state = (1664525 * state + 1013904223) % (1 << 32)
            if right - left in (1, order - 1):
                continue
            if state >> 24 < 20 + trial % 211:
                if state & 1024:
                    rows[left] |= 1 << right
                else:
                    rows[right] |= 1 << left
        columns = family(rows)[1]
        assert min(map(int.bit_count, columns)) * 2 <= order
        assert any(not first & second for first in columns for second in columns), rows
    print('Hamiltonian stress cases', 3000)
    paley = tournament(7, True)
    assert split(paley, 127) is None
    assert all(left & right for left in paley for right in paley)
    for copies in (1, 2):
        rows = paley + [1 << num for num in range(7)] * copies
        columns = family(rows)[1]
        assert min(map(int.bit_count, columns)) == 1 + 3 * copies
        assert all(first & second for first in columns for second in columns)
        if copies == 2:
            incoming = transpose(rows)
            full = (1 << len(rows)) - 1
            for num, back in enumerate(incoming):
                rest = full & ~(back | (1 << num))
                sinks = sum(1 << vertex for vertex in bits(rest) if not rows[vertex] & rest)
                assert (back | union(incoming, sinks)).bit_count() < 1 + sinks.bit_count()
    for order in (3, 5, 7, 9, 11):
        ports(order, min(10, (1 << order) - 2))
    ports(7, 3, True)
    ports(7, 126, True)
    print('all audits passed')


if __name__ == '__main__':
    main()
