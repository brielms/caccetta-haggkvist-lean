"""Exact replacement witnesses. Run on Colab with the companion scripts."""

import sympy as sp

from check_transport_reversal import CASES, NO_MOVE, check_graph

# ORDERED_NINE in check_diagonal_cuts.py.
ORDERED_NINE = [14, 132, 24, 48, 96, 322, 387, 268, 5]


# The mask indexes a right-hand side for the initial linear solve.
# The actual parents are recomputed on the surviving support.
WITNESSES = [519, 704, 10264, 1094, 58944, 12294, 1045, 3664, 87176, 4881, 200]


def check(rows, mask):
    n = len(rows)
    eye, one = sp.eye(n), sp.ones(n, 1)
    a = sp.Matrix(n, n, lambda i, j: (rows[i] >> int(j)) & 1)
    check_graph(a)
    b = eye + 3 * a
    inv = b.inv()
    u, v = inv * one, inv.T * one
    assert min(u) > 0 and min(v) > 0 and sum(u) == sum(v) > 1 and u != v
    lhs = {i for i in range(n) if mask & (1 << i)}
    price = sp.Matrix([3 * int(i in lhs) for i in range(n)])
    release = inv * price
    assert sum(release) == 3 * sum(v[i] for i in lhs) > 1
    t = min(q / h for q, h in zip(u, release) if h > 0)
    y = u - t * release
    assert t > 0 and min(y) == 0 and sum(y) + t < sum(u)
    zero = [i for i in range(n) if not y[i]]
    k = zero[0]
    old = b * y
    parents = {i for i in range(n) if y[i] > 0 and old[i] < 1}
    assert parents == lhs.difference(zero)
    assert all(old[i] + 3 * t >= 1 for i in parents)
    room = {i for i in range(n) if y[i] > 0 and i not in parents
            and all(not a[i, j] for j in parents)}
    status = t + 3 * sum(y[j] for j in room) - 1
    assert status >= 0
    e = a.copy()
    x = y.copy()
    x[k] = t
    for j in range(n):
        e[j, k], e[k, j] = int(j in parents), int(j in room)
    assert all(sp.trace(e**j) == 0 for j in (1, 2, 3))
    loads = (eye + 3 * e) * x
    assert all(loads[j] >= 1 for j in range(n) if x[j])
    assert sum(x) < sum(u)
    print(n, mask, k, 'saved', sum(u) - sum(x), 'new slack', status)
    return status


def balanced_control():
    # C11(1,2,4) is a prime flat pair with identical weights, hence
    # deliberately outside the asymmetric hypothesis of the reduction.
    n = 11
    a = sp.Matrix(n, n, lambda i, j: int((j - i) % n in (1, 2, 4)))
    check_graph(a)
    inv = (sp.eye(n) + 3 * a).inv()
    u = inv * sp.ones(n, 1)
    assert u == inv.T * sp.ones(n, 1) == sp.ones(n, 1) / 10
    upper = 0
    for mask in range(1, 1 << n):
        lhs = {i for i in range(n) if mask & (1 << i)}
        if 3 * len(lhs) <= 10:
            continue
        d = inv * sp.Matrix([3 * int(i in lhs) for i in range(n)])
        t = min(q / h for q, h in zip(u, d) if h > 0)
        y = u - t * d
        parents = {i for i in lhs if y[i]}
        available = sum(y[i] for i in range(n) if i not in parents
                        and all(not a[i, r] for r in parents))
        upper = max(upper, t + 3 * available)
    print('balanced control best load', upper)
    assert upper < 1


def nine():
    # Show that even a search over all initially legal parents misses
    # every improving flat response until the vanished vertex is removed.
    for rev in (False, True):
        a = sp.Matrix(9, 9, lambda i, j: (ORDERED_NINE[i] >> int(j)) & 1)
        if rev:
            a = a.T
        inv = (sp.eye(9) + 3 * a).inv()
        u = inv * sp.ones(9, 1)
        hits = [0, 0]
        for mask in range(1, 512):
            lhs = {i for i in range(9) if mask & (1 << i)}
            d = inv * sp.Matrix([3 * int(i in lhs) for i in range(9)])
            if sum(d) <= 1:
                continue
            t = min(q / h for q, h in zip(u, d) if h > 0)
            y = u - t * d
            for j, parents in enumerate((lhs, {i for i in lhs if y[i]})):
                available = sum(y[i] for i in range(9) if i not in parents
                                and all(not a[i, r] for r in parents))
                if t + 3 * available >= 1:
                    hits[j] += 1
        assert hits == [0, 2]
        print('reversed', rev, 'nine before and after deletion', hits)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    controls = [row for row, *_ in CASES] + NO_MOVE + [ORDERED_NINE]
    for rows, m in zip(controls, WITNESSES, strict=True):
        check(rows, m)
    nine()
    balanced_control()
