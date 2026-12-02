"""Check the finite mass lift on weighted directed cycles and circulants."""

from itertools import product


def check_assignments(n, steps, max_weight):
    checked = 0
    equality = 0
    for weights in product(range(max_weight + 1), repeat=n):
        total = sum(weights)
        if total == 0 or total % 3:
            continue
        floor = total // 3
        low = False
        for i, w in enumerate(weights):
            if not w:
                continue
            heads = sum(weights[(i + k) % n] for k in steps)
            old = w + 3 * heads
            new = (w - 1) // 3 + heads
            assert (old > total) == (new >= floor)
            low |= old <= total
        assert low
        equality += min(weights[i] + 3 * sum(weights[(i + k) % n] for k in steps)
                        for i in range(n) if weights[i]) == total
        checked += 1
    print(n, steps, max_weight, checked, equality, flush=True)


if __name__ == "__main__":
    print("n steps maxWeight assignments equalityCases", flush=True)
    check_assignments(4, (1,), 8)
    check_assignments(7, (1, 2), 4)
    check_assignments(10, (1, 2, 3), 2)
