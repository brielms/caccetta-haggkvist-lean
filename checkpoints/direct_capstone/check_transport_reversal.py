"""Exact transport obstructions and one-arc improvements. Run on Colab."""

from math import lcm

import sympy as sp

from check_cycle_transport import affinity


# Bit rows, then the reversed tail and head, auxiliary row, extra slack.
CASES = [
    ([14, 3076, 3592, 896, 7, 1041, 2065, 272, 114, 480, 200, 168], 3, 9, 0, 0),
    ([14, 1796, 264, 640, 41, 133, 1041, 322, 592, 1120, 52], 5, 0, 1, 0),
    ([30, 14352, 40978, 16404, 41984, 8259, 1289, 105, 33285, 163, 54016, 16584, 51592, 7232, 804, 2720], 2, 1, 0, 0),
    ([10, 1540, 264, 640, 41, 133, 1041, 322, 593, 1120, 52], 5, 0, 1, 0),
    ([106510, 70148, 46592, 102406, 69643, 31, 2465, 65593, 178, 19648, 2512, 440, 57920, 20224, 3424, 26368, 61444], 12, 15, 0, 0),
    ([14, 9220, 12672, 11012, 18497, 8195, 553, 18240, 21040, 4130, 16472, 16546, 3088, 4240, 609], 5, 0, 1, 0),
    ([2058, 1540, 264, 2688, 2089, 133, 1041, 322, 593, 1120, 52, 642], 4, 5, 8, 5),
    ([14, 5124, 61576, 60288, 67, 2053, 41, 10000, 9234, 2096, 608, 4370, 58560, 17936, 34320, 1936], 7, 8, 0, 0),
]


def graph(rows):
    n = len(rows)
    return sp.Matrix(n, n, lambda i, j: (rows[i] >> int(j)) & 1)


def check_graph(A):
    n = A.rows
    assert all(x in (0, 1) for x in A)
    assert all(sp.trace(A**i) == 0 for i in (1, 2, 3))
    assert min(sp.eye(n) + A + A.T + A**2) >= 1
    assert min((sp.eye(n) + A)**(n - 1)) > 0
    for i in range(n):
        for j in range(i):
            block = {i, j}
            todo = [j]
            while todo:
                u = todo.pop()
                for v in set(range(n)) - block:
                    if A[i,v] != A[u,v] or A[v,i] != A[v,u]:
                        block.add(v)
                        todo.append(v)
            assert len(block) == n


def miss(A, w, p):
    n = A.rows
    arcs = {(i, j) for i in range(n) for j in range(n) if A[i, j]}
    links = {(i, j): {(k, l) for k, l in arcs if A[j, k] and A[l, i]} for i, j in arcs}
    scale = lcm(*(int(t.q) for t in [*w, *p]))
    x, y = [[int(t * scale) for t in part] for part in (p, w)]
    z, d = [a+b for a,b in zip(x,y)], [a-b for a,b in zip(x,y)]
    dist = sum(s*s for s in d)
    qform = dist + 3 * sum(d[i] * d[j] for i, j in arcs)
    low1, _ = affinity({e: x[e[0]] * y[e[1]] for e in arcs}, links)
    low2, _ = affinity({e: z[e[0]] * z[e[1]] for e in arcs}, links)
    assert 3 * low1 > dist and low2 > -2 * qform


def repair(A, K, w, p, i, j, k, b):
    n = A.rows
    assert len({i, j, k}) == 3 and A[i, j] and not A[j, i] and b >= 0
    B = A.copy()
    B[i, j], B[j, i] = 0, 1
    assert all(sp.trace(B**t) == 0 for t in (1, 2, 3))
    a = (p[i] + b*p[k]) / p[j]
    z = K[:,i] + b*K[:,k] - a*K[:,j]
    assert sum(z) == 0
    r = 1 - 3*z[j]
    assert r > 0
    y = w + (3*w[j]/r)*z
    assert min(y) > 0 and sum(y) == sum(w)
    loads = (sp.eye(n) + 3*B)*y
    assert min(loads) >= 1 and loads[j] > 1
    if b > 0:
        assert loads[k] > 1
    assert all(loads[t] == 1 for t in range(n) if t not in (j,k))


# These controls pass the separate test. No legal reversal meets the
# three-column inequalities, even allowing arbitrary real b >= 0.
NO_MOVE = [
    [992, 805, 82185, 2241, 81926, 115328, 10416, 39440, 83008, 115968, 8264, 45058, 9218, 54, 7176, 70932, 21512],
    [112, 4369, 4115, 3073, 224, 2816, 1792, 3080, 4744, 4236, 38, 70, 153],
]


def no_move(rows):
    A = graph(rows)
    check_graph(A)
    n = A.rows
    K = (sp.eye(n) + 3*A).inv()
    w, p = K*sp.ones(n, 1), K.T*sp.ones(n, 1)
    assert min(w) > 0 and min(p) > 0 and sum(w) == sum(p) > 1
    arcs = {(i, j) for i in range(n) for j in range(n) if A[i, j]}
    links = {(i, j): {(k, l) for k, l in arcs if A[j, k] and A[l, i]} for i, j in arcs}
    scale = lcm(*(int(t.q) for t in [*w, *p]))
    c = {(i, j): int(scale**2*p[i]*w[j]) for i, j in arcs}
    _, high = affinity(c, links)
    assert 3 * high < sum((scale*t)**2 for t in p - w)
    two = A**2
    legal = [(i, j) for i, j in arcs if two[i, j] == 0]
    assert legal
    for i, j in legal:
        def terms(k):
            a = p[k]/p[j]
            z = K[:, k] - a*K[:, j]
            r = int(k == i) - 3*z[j]
            m = r*w + 3*w[j]*z
            return [r, *m, m[i] - a*w[j]]

        intercept = terms(i)
        for k in set(range(n)) - {i, j}:
            # Intersect the open half-lines u + b*v > 0 with b >= 0.
            lo, hi = sp.S.Zero, sp.oo
            for u, v in zip(intercept, terms(k)):
                if v == 0 and u <= 0:
                    break
                if v > 0:
                    lo = max(lo, -u/v)
                if v < 0:
                    hi = min(hi, -u/v)
            else:
                assert hi <= lo, (i, j, k, lo, hi)
    print(f"PASS order {n}, separate test succeeds, no move on {len(legal)} legal arcs")


def main():
    for rows, i, j, k, b in CASES:
        A = graph(rows)
        check_graph(A)
        n = len(rows)
        K = (sp.eye(n) + 3*A).inv()
        w, p = K*sp.ones(n, 1), K.T*sp.ones(n, 1)
        assert min(w) > 0 and min(p) > 0 and sum(w) == sum(p) > 1
        miss(A, w, p)
        repair(A, K, w, p, i, j, k, b)
        print(f"PASS order {n}, reversed {i} -> {j}, extra slack {b}")
    for rows in NO_MOVE:
        no_move(rows)


if __name__ == "__main__":
    main()
