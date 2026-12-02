"""Enumerate cyclic covers of the four-label compressed graph up to vertex shifts."""

from collections import Counter, deque
from itertools import product


def girth(rows, modulus):
    best = 4 * modulus + 1
    for source in range(4):
        # Deck translations move every sheet over this source to sheet zero.
        distance = {(source, 0): 0}
        queue = deque([(source, 0)])
        while queue:
            node, sheet = queue.popleft()
            depth = distance[node, sheet] + 1
            if depth >= best:
                continue
            for target, change in rows[node]:
                dest = target, (sheet + change) % modulus
                if dest == (source, 0):
                    best = depth
                    break
                if dest not in distance:
                    distance[dest] = depth
                    queue.append(dest)
    return best


for modulus in (2, 3):
    # Set all three voltages out of vertex 0 to zero by shifts at vertices 1,2,3.
    arcs = [(a, b) for a in range(1, 4) for b in range(4) if a != b]
    histogram = Counter()
    for label in product(range(modulus), repeat=len(arcs)):
        rows = [[(b, 0) for b in (1, 2, 3)], [], [], []]
        for (a, b), change in zip(arcs, label):
            rows[a].append((b, change))
        histogram[2 * girth(rows, modulus)] += 1
    assert sum(histogram.values()) == modulus ** 9
    assert max(histogram) <= 3 * modulus
    print(f"M={modulus} covers={sum(histogram.values())} subdivision_cycle_lengths={dict(sorted(histogram.items()))}", flush=True)
