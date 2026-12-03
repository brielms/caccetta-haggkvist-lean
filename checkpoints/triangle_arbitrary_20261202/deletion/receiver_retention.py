"""Can an upward step retain the quota of every previously paid receiver?

Search permissively: the three arrivals need only meet the new quota.
Allow either no swap or one preceding exchange of two deficient rows.
Sizes are 3d on the receiving side in both sharp 3r+1 hosts.
"""
from functools import lru_cache
from itertools import combinations

from follow_blockers import labels


def inspect(name, rows, d):
    n, r = len(rows), rows[0].bit_count()
    all_labels = (1 << n) - 1

    @lru_cache(maxsize=None)
    def paid(side, quota):
        return sum(1 << x for x in labels(side) if (side & rows[x]).bit_count() >= quota)

    @lru_cache(maxsize=None)
    def outcomes(side):
        dest = []
        for a, b, c in combinations(labels(all_labels ^ side), 3):
            batch = (1 << a) | (1 << b) | (1 << c)
            final = side | batch
            met = paid(final, d + 1)
            if batch & ~met == 0:
                dest.append(met)
        return tuple(dest)

    count = direct = with_swap = 0
    example = None
    for triple in combinations(range(n), 3 * d):
        side = sum(1 << x for x in triple)
        donor = all_labels ^ side
        old = paid(side, d)
        if old == side or paid(donor, r - d) == donor:
            continue
        count += 1
        def retains(candidate):
            return any(old & ~met == 0 for met in outcomes(candidate))

        if retains(side):
            direct += 1
            continue
        weak_donor = donor ^ paid(donor, r - d)
        if any(retains(side ^ (1 << z) ^ (1 << b))
               for z in labels(side ^ old) for b in labels(weak_donor)):
            with_swap += 1
        elif example is None:
            example = list(labels(side)), list(labels(old))
    print(name, "receiver_degree", d, "initial", count, "direct", direct,
          "swap_only", with_swap, "fail", count - direct - with_swap,
          "first_failure_(receiver,paid)", example, flush=True)


if __name__ == "__main__":
    n, r = 16, 5
    cyclic = [sum(1 << ((x + k) % n) for k in range(1, r + 1)) for x in range(n)]
    layers = [sum(1 << (4 * ((x // 4 + 1) % 4) + j) for j in range(4)) |
              (1 << (4 * (x // 4) + (x + 1) % 4)) for x in range(n)]
    for name, graph in [("circulant", cyclic), ("four_layers", layers)]:
        for degree in range(1, r - 1):
            inspect(name, graph, degree)
