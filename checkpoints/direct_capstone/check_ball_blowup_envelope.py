"""Exact fixed-support maxima for transitive blowups, using bit-mask relations."""

from itertools import combinations, product

from check_completed_pivots import PRIME, SEVEN
from check_cyclic_overlap import members
from check_cyclic_pivots import bit_rows
from check_neighborhood_weights import circulant, substitute
from check_predecessor_cuts import JOIN_ROWS, subsets, union_rows
from check_separator_transport import NINE


def ball_relation(rows, radius):
    result = []
    for i in range(len(rows)):
        reached, frontier = 0, 1 << i
        for _ in range(radius):
            frontier = union_rows(rows, frontier)
            reached |= frontier
        result.append(reached)
    return result


def transitive_product(rows, m):
    suffix = (1 << m)-1
    big_rows = []
    for i, row in enumerate(rows):
        external = sum(suffix << (m*j) for j in members(row))
        for a in range(m):
            internal = (suffix ^ ((1 << (a+1))-1)) << (m*i)
            big_rows.append(external | internal)
    return big_rows


def envelope(rows, balls, q, m, s):
    neighborhood = union_rows(rows, s)
    reached = union_rows(balls, neighborhood)
    h = s & ~neighborhood
    rare = neighborhood & ~reached
    cost, active = min((j.bit_count()+(rare & ~union_rows(rows, j)).bit_count(), j)
                       for j in subsets(h))
    deficit = (reached & ~neighborhood).bit_count()-(q-1)*(neighborhood & ~s).bit_count()
    best = m*deficit+(q-1)*h.bit_count()-cost
    u = 0
    for i in members(s):
        k = m if neighborhood >> i & 1 else 2 if active >> i & 1 else 1
        u |= ((1 << k)-1) << (m*i+m-k)
    return best, u


def actual(rows, balls, q, u):
    x = union_rows(rows, u)
    y = union_rows(balls, x)
    return (q-1)*u.bit_count()+y.bit_count()-q*x.bit_count()


def test_supports(rows, q, m, supports, enumerate_products=False):
    rows = tuple(int(row) for row in rows)
    supports = list(supports)
    balls = ball_relation(rows, q-1)
    big = transitive_product(rows, m)
    big_balls = ball_relation(big, q-1)
    predicted = {}
    for s in supports:
        best, witness = envelope(rows, balls, q, m, s)
        assert actual(big, big_balls, q, witness) == best
        predicted[s] = best

    if enumerate_products:
        observed = {}
        full_fiber = (1 << m)-1
        for u in range(1, 1 << len(big)):
            s = sum(1 << i for i in range(len(rows)) if (u >> (m*i)) & full_fiber)
            if s not in predicted:
                continue
            score = actual(big, big_balls, q, u)
            observed[s] = max(observed.get(s, score), score)
        assert observed == predicted
    return len(supports)


def tiny_graphs():
    pairs = list(combinations(range(4), 2))
    count = 0
    for orientations in product(range(3), repeat=len(pairs)):
        rows = [0]*4
        for (i, j), direction in zip(pairs, orientations):
            if direction == 1:
                rows[i] |= 1 << j
            elif direction == 2:
                rows[j] |= 1 << i
        for q in (2, 3, 4):
            count += test_supports(rows, q, 2, range(1, 15), True)
    return count


def named_graphs():
    c4 = circulant(4, 1)
    cases = [
        ("C4", bit_rows(c4), 3, 3, True),
        ("C5", bit_rows(circulant(5, 1)), 4, 3, True),
        ("C7(1,2)", bit_rows(circulant(7, 2)), 3, 2, True),
        ("SEVEN", SEVEN, 3, 2, True),
        ("C10(1,2,3)", bit_rows(circulant(10, 3)), 3, 3, False),
        ("C4[C4]", bit_rows(substitute(c4, [c4]*4)), 3, 3, False),
        ("NINE", NINE, 3, 3, False),
        ("PRIME11", PRIME, 3, 3, False),
        ("C9(1,2)", bit_rows(circulant(9, 2)), 4, 3, False),
        ("C11(1,2)", bit_rows(circulant(11, 2)), 5, 3, False),
        ("27-vertex control", JOIN_ROWS, 3, 3, False),
    ]
    for name, rows, q, m, exhaustive in cases:
        full = (1 << len(rows))-1
        if len(rows) <= 16:
            supports = range(1, full)
        else:
            small = {(1 << i) | (1 << j) for i in range(len(rows)) for j in range(i+1)}
            supports = small | {full ^ s for s in small}
        count = test_supports(rows, q, m, supports, exhaustive)
        print(name, count, "base supports", "all lifts" if exhaustive else "maximizing lifts")


if __name__ == "__main__":
    print("four-vertex support maxima, all lifts", tiny_graphs())
    named_graphs()
