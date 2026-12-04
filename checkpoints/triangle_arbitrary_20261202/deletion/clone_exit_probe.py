"""Compare single-clone repair and degree-changing moves on C4[C4]."""
from collections import Counter, deque
from itertools import combinations

from follow_blockers import labels


def repaired(rows, side, target):
    """Replace one vertex by a copy of another, checking each original survivor."""
    for a in labels(side):
        rem = side ^ (1 << a)
        choices = rem
        for x in labels(rem):
            deficit = target - (rows[x] & rem).bit_count()
            if deficit > 1:
                choices = 0
                break
            if deficit == 1:
                choices &= rows[x]
        if choices:
            return True
    return False



def two_receivers(rows, side, target):
    """Partition rows one below target between two replacement vertices."""
    for a, b in combinations(labels(side), 2):
        rem = side ^ (1 << a) ^ (1 << b)
        short = 0
        for x in labels(rem):
            gap = target - (rows[x] & rem).bit_count()
            if gap > 1:
                break
            if gap == 1:
                short |= 1 << x
        else:
            conflicts = [(rows[x] | (1 << x)) & short for x in labels(rem)]
            first = short
            while True:
                second = short ^ first
                if (sum(not (c & first) for c in conflicts) >= target and
                        sum(not (c & second) for c in conflicts) >= target):
                    return True
                if not first:
                    break
                first = (first - 1) & short
    return False


def run():
    n, r = 16, 5
    total = (1 << n) - 1
    rows = [sum(1 << (4*((x//4+1) % 4)+j) for j in range(4)) |
            (1 << (4*(x//4)+(x+1) % 4)) for x in range(n)]
    states = {}
    exits = set()
    clone_exits = set()
    for d in range(1, r):
        for part in combinations(range(n), 3*d):
            left = sum(1 << x for x in part)
            right = total ^ left
            sides = [(left, d), (right, r-d)]
            weak = [sum(1 << x for x in labels(s) if (rows[x] & s).bit_count() < q)
                    for s, q in sides]
            states[left] = (d, *weak)
            if not all(weak):
                exits.add(left)
            elif any(repaired(rows, s, q) for s, q in sides):
                clone_exits.add(left)
    previous = {}
    for left, (d, wa, wb) in states.items():
        if left in exits:
            continue
        right = total ^ left
        score = (wa | wb).bit_count()
        def add(dest):
            _, a, b = states[dest]
            if (a | b).bit_count() <= score:
                previous.setdefault(dest, []).append(left)

        for x in labels(left):
            for y in labels(right):
                if (wa & (1 << x)) or (wb & (1 << y)):
                    add(left ^ (1 << x) ^ (1 << y))
        for s, quota in [(left, d), (right, r-d)]:
            if quota == 1:
                continue
            low = [x for x in labels(s) if (rows[x] & s).bit_count() <= quota]
            for triple in combinations(low, 3):
                group = sum(1 << x for x in triple)
                pending, rem = group, s
                while pending:
                    movers = sum(1 << x for x in labels(pending)
                                 if (rows[x] & rem).bit_count() < quota)
                    if not movers:
                        break
                    pending ^= movers
                    rem ^= movers
                if not pending:
                    add(left ^ group)

    def stranded(end):
        seen = set(end)
        queue = deque(end)
        while queue:
            for src in previous.get(queue.popleft(), ()):
                if src not in seen:
                    seen.add(src)
                    queue.append(src)
        return states.keys() - seen

    old = stranded(exits)
    new = stranded(exits | clone_exits)
    print(f'n={n} r={r} divisions={len(states)} paid={len(exits)} additional_clone_exits={len(clone_exits)}')
    print(f'nondecreasing swaps and low triples: trapped_before={len(old)} trapped_after={len(new)}')
    print('residual by degree:', sorted(Counter(states[s][0] for s in new).items()))
    print('new clone exits within original trapped states:', len(clone_exits & old))
    assert len(old) == 416
    assert new <= old
    relay_exits = {s for s in new if two_receivers(rows, s, states[s][0]) or
                   two_receivers(rows, total ^ s, r-states[s][0])}
    final = stranded(exits | clone_exits | relay_exits)
    print(f'two-receiver exits in residual={len(relay_exits)} trapped_after_relays={len(final)}')


if __name__ == '__main__':
    run()
