"""Exact controls for DegreeThird. Run on Colab with check_transport_reversal.py."""

import sympy as sp

from check_transport_reversal import CASES, check_graph, graph


def interval(n, radius):
    steps = set(range(1, radius)) | {radius + 1}
    return sp.Matrix(n, n, lambda i, j: int((j - i) % n in steps))


def response(a, mask, index, q=sp.Integer(3)):
    n = a.rows
    one, eye = sp.ones(n, 1), sp.eye(n)
    k = (eye + q * a).inv()
    u, v = k * one, k.T * one
    assert min(u) > 0 and min(v) > 0 and sum(u) == sum(v)
    d = k * sp.Matrix([q * ((mask >> i) & 1) for i in range(n)])
    roots = sorted({x / b for x, b in zip(u, d, strict=True) if b > 0})
    t = roots[index]
    y = (u - t * d).applyfunc(lambda x: max(0, x))
    support = [i for i in range(n) if y[i]]
    assert 0 < len(support) < n
    loads = (eye + q * a) * y
    assert min(loads) >= 1 - q * t
    parents = {i for i in support if loads[i] < 1}
    room = [i for i in support if i not in parents and all(not a[i, k] for k in parents)]
    assert room
    slack = t + q * sum(y[i] for i in room) - 1
    extra = max(0, -slack / q)
    order = len(support) + 1
    e = sp.zeros(order)
    for i, src in enumerate(support):
        for j, dst in enumerate(support):
            e[i, j] = a[src, dst]
        e[i, -1] = int(src in parents)
        e[-1, i] = int(src in room)
    x = sp.Matrix([y[i] for i in support] + [t])
    x[support.index(room[0])] += extra
    assert all(sp.trace(e**r) == 0 for r in (1, 2, 3))
    assert min((sp.eye(order) + q * e) * x) >= 1
    assert sum(x) == sum(y) + t + extra
    return sum(u), sum(x), order, slack, extra


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    a = interval(11, 3)
    check_graph(a)
    w, cost, n, slack, extra = response(a, 15, 0)
    assert n == 11 and w > cost > 1 and slack < 0 and extra > 0
    print("C11 first zero", w, cost, slack, extra)

    b = interval(17, 5)
    check_graph(b)
    w, cost, n, slack, extra = response(b, 106788, 2)
    assert n == 15 and w > cost > 1 and slack > 0
    print("C17 third zero", w, cost, n)

    # This diagnostic changes the multiplier, so the proper-subgraph
    # assumption at three cannot be used. The directed square itself
    # has cost 4 / (1 + q) < 1 at every q > 3.
    a = graph(CASES[0][0])
    check_graph(a)
    q = sp.Rational(3223825, 1000000)
    inv = (sp.eye(a.rows) + q * a - sp.ones(a.rows)).inv()
    assert min(inv) > 0 and sp.trace(a**4) > 0
    w, cost, n, slack, extra = response(a, 580, 1, q)
    assert n == a.rows - 1 and 0 < cost < 1 and w < 1
    print("changed multiplier", q, "old", w, "smaller", cost, "order", n)


if __name__ == "__main__":
    main()
