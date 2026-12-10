"""Check shortcut price certificates with integer arithmetic after LP discovery."""

import argparse
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import lcm
from random import Random

import numpy as np
from scipy.optimize import linprog

from check_ball_blowup_envelope import ball_relation
from check_completed_pivots import PRIME, SEVEN, complete
from check_cyclic_pivots import bit_rows
from check_neighborhood_weights import circulant, matrix, substitute
from check_separator_transport import NINE


def margins(rows, q):
    return q * matrix(rows) - matrix(ball_relation(rows, q))


def shortcut_rows(rows, arcs):
    result = list(rows)
    two = ball_relation(rows, 2)
    for tail, head in arcs:
        assert two[tail] >> head & 1 and not (result[tail] >> head & 1)
        assert tail != head and not (result[head] >> tail & 1)
        result[tail] |= 1 << head
    return result


def integral(vector):
    fractions = [Fraction(float(x)).limit_denominator(1_000_000) for x in vector]
    denominator = lcm(*(x.denominator for x in fractions))
    return np.array([int(x * denominator) for x in fractions], dtype=object)


def certificate(payoff, mask):
    """Return a strict nonnegative price or a blocking distribution on the roots."""
    n = len(payoff)
    roots = [v for v in range(n) if mask >> v & 1]
    if not roots:
        return True, np.ones(n, dtype=object)
    restricted = payoff[roots]
    price = linprog(np.ones(n), A_ub=-restricted, b_ub=-np.ones(len(roots)),
                    bounds=(0, None), method="highs")
    if price.success:
        w = integral(price.x)
        assert min(w) >= 0 and min(restricted @ w) > 0
        return True, w
    dual = linprog(np.ones(len(roots)), A_ub=restricted.T, b_ub=np.zeros(n),
                   A_eq=np.ones((1, len(roots))), b_eq=[1], bounds=(0, None),
                   method="highs")
    assert dual.success
    p = np.zeros(n, dtype=object)
    p[roots] = integral(dual.x)
    assert min(p) >= 0 and max(p) > 0 and max(payoff.T @ p) <= 0
    return False, p


def uncovered_roots(rows, q, choices):
    """Find an uncovered target-positive set, or certify all prices by branching."""
    target = margins(rows, q)
    matrices = [margins(shortcut_rows(rows, arcs), 2) for arcs in choices]

    @lru_cache(None)
    def visit(mask):
        if any(certificate(payoff, mask)[0] for payoff in matrices):
            return None
        feasible, blocker = certificate(target, mask)
        if feasible:
            return mask
        # Every feasible target-positive subset must omit some root in this support.
        for v in np.flatnonzero(blocker):
            missed = visit(mask ^ (1 << int(v)))
            if missed is not None:
                return missed
        return None

    return visit((1 << len(rows)) - 1)


def check_nine():
    rows = list(NINE)
    n = len(rows)
    roots = ((1 << n) - 1) ^ (1 << 5)
    w = [1, 5, 94, 67, 40, 49, 49, 1, 13]
    assert (margins(rows, 3) @ w).tolist() == [18, 289, 15, 15, 15, -120, 15, 21, 18]
    two = ball_relation(rows, 2)
    singles = [((i, j),) for i in range(n) for j in range(n)
               if (two[i] & ~rows[i]) >> j & 1]
    assert len(singles) == 26
    for arcs in [(), *singles]:
        feasible, _ = certificate(margins(shortcut_rows(rows, arcs), 2), roots)
        assert not feasible

    pair = ((0, 2), (8, 5))
    base = margins(rows, 2)
    modified = margins(shortcut_rows(rows, pair), 2)
    changes = [margins(shortcut_rows(rows, [arc]), 2) - base for arc in pair]
    assert np.array_equal(modified, base + sum(changes))
    u = [2, 1, 41, 22, 1, 33, 12, 1, 16]
    assert (modified @ u).tolist() == [4, 3, 2, 21, 3, -47, 1, 4, 3]
    assert uncovered_roots(rows, 3, [(), ((1, 8),), ((4, 2),), ((2, 4),), pair]) is None
    print("NINE: all 26 single shortcuts blocked on one price; two suffice;"
          " five relations cover every price.")


def check_block_price(sizes, q):
    n = len(sizes)
    assert n > q >= 2
    lifted = [sum((q-1-k) * sizes[(i+k) % n] for k in range(q-1)) for i in range(n)]
    for i in range(n):
        surplus = q * sizes[(i+1) % n] - sum(sizes[(i+j) % n] for j in range(1, q+1))
        assert surplus == lifted[(i+1) % n] - lifted[(i+2) % n]


def check_phase_lift(rows, a, b, m):
    # Shift 1 uses the long ball; every other shift uses the short ball.
    n = len(rows)
    short, long = ball_relation(rows, a), ball_relation(rows, b)
    phases = [sum((long[v] if (j-i) % m == 1 else short[v]) << (j*n)
                  for j in range(m)) for i in range(m) for v in range(n)]
    assert all(not (phases[v] >> v & 1) for v in range(n*m))
    assert all(not (phases[j] >> i & 1) for i, row in enumerate(phases)
               for j in range(n*m) if row >> j & 1)
    observed = ball_relation(phases, 2)
    mixed, twice = ball_relation(rows, a+b), ball_relation(rows, 2*b)
    for i in range(m):
        for v in range(n):
            expected = sum((twice[v] if (j-i) % m == 2 else mixed[v]) << (j*n)
                           for j in range(m))
            assert observed[i*n+v] == expected


def search_cut_shortcuts():
    rng = Random(37002)
    for q in (3, 4):
        counts = [0, 0, 0]
        for n in range(7, 12):
            for _ in range(10):
                rows = bit_rows(complete(circulant(n, 1), q, rng))
                two = ball_relation(rows, 2)
                options = [(i, j) for i in range(n) for j in range(n)
                           if (two[i] & ~rows[i]) >> j & 1]
                choices = [()]
                while (mask := uncovered_roots(rows, q, choices)) is not None:
                    candidates = (arcs for count in (1, 2) for arcs in combinations(options, count)
                                  if {i for i, _ in arcs}.isdisjoint(j for _, j in arcs))
                    repair = next((arcs for arcs in candidates
                                   if certificate(margins(shortcut_rows(rows, arcs), 2), mask)[0]), None)
                    assert repair is not None, (q, rows, mask)
                    choices.append(repair)
                counts[max(map(len, choices))] += 1
        print("q", q, "completions with largest repair of size 0, 1, 2:", counts)


def main(search):
    check_nine()
    c4 = circulant(4, 1)
    controls = [(bit_rows(circulant(n, r)), q) for n, r, q in
                [(4, 1, 3), (7, 2, 3), (10, 3, 3), (5, 1, 4), (9, 2, 4),
                 (13, 3, 4), (11, 2, 5)]]
    controls.extend([(SEVEN, 3), (PRIME, 3), (bit_rows(substitute(c4, [c4]*4)), 3)])
    for rows, q in controls:
        assert uncovered_roots(rows, q, [()]) is None
    for rows, q in [*controls, (NINE, 3)]:
        check_phase_lift(rows, 1, q-1, 3)
    rng = Random(4633710)
    for q in range(3, 9):
        for _ in range(30):
            check_block_price([rng.randint(1, 100) for _ in range(q+2)], q)
    check_block_price([1, 1, 5, 4, 9], 4)
    # These samples exercise exact projection of lifted balls, not a random rank test.
    for q in (3, 4, 5):
        for n in range(q+1, 12):
            for _ in range(5):
                rows = bit_rows(complete(circulant(n, 1), q, rng))
                check_phase_lift(rows, 1, q-1, 3)
    print("Price and phase-lift certificates passed.")
    if search:
        search_cut_shortcuts()


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--search", action="store_true")
    main(parser.parse_args().search)
