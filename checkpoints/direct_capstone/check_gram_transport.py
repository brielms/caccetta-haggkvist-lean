"""Integer controls for the common one-step law. Run with SymPy on Colab."""

import sympy as sp
import json
from pathlib import Path


def graph(rows):
    n = len(rows)
    a = sp.Matrix(n, n, lambda i, j: (rows[int(i)] >> int(j)) & 1)
    assert all((a**k).trace() == 0 for k in (1, 2, 3))
    return a, sp.ones(n) - sp.eye(n) - a - a.T


def eligible_example(rows, b, c, d):
    a, _ = graph(rows)
    n = a.rows
    ident = sp.eye(n)
    assert d > 0 and min(b) >= 0 and min(c) >= 0 and c == c.T
    assert b * sp.ones(n, 1) == d * sp.ones(n, 1)
    assert b.multiply_elementwise(ident + a) == b
    h = ident + 3*a - sp.ones(n)
    p = (b + d*ident)*h
    diff = b - d*ident
    m = -d*(p + p.T + c) - diff*diff.T
    assert min(m[:i, :i].det() for i in range(1, n+1)) > 0
    two = a*a
    assert all(a[i,j] or a[j,i] or two[i,j] for i in range(n) for j in range(n) if i != j)
    for adj in (a, a.T):
        assert min((ident + 3*adj).inv()*sp.ones(n, 1)) > 0
        # Each pair generates the whole set using only incoming distinguishers.
        for i in range(n):
            for j in range(i+1, n):
                part = {i, j}
                while True:
                    new = {k for k in range(n) if k not in part and
                           any(adj[k,i] != adj[k,r] for r in part)}
                    if not new:
                        break
                    part.update(new)
                assert len(part) == n


def controls():
    cases = json.loads(Path(__file__).with_name("gram_transport_cases.json").read_text())
    for case in cases:
        rows = case["rows"]
        n = len(rows)
        b, c = sp.zeros(n), sp.zeros(n)
        for i, row in enumerate(case["b"]):
            for j, value in row:
                b[i, j] = value
        for i, j, value in case["n"]:
            c[i, j] = c[j, i] = value
        eligible_example(rows, b, c, case["den"])
    print("Additional exact certificates satisfying both flat laws", len(cases))


def nine():
    a, gaps = graph([14, 132, 24, 48, 96, 322, 387, 268, 5])
    n = a.rows
    for adj in (a, a.T):
        assert min((sp.eye(n) + 3*adj).inv()*sp.ones(n, 1)) > 0
    d = 128
    b = sp.Matrix([
        [18, 31,  6, 73,  0,  0,  0,  0,  0],
        [ 0, 18, 81,  0,  0,  0,  0, 29,  0],
        [ 0,  0, 34, 14, 80,  0,  0,  0,  0],
        [ 0,  0,  0, 26, 33, 69,  0,  0,  0],
        [ 0,  0,  0,  0, 46,  0, 82,  0,  0],
        [ 0, 40,  0,  0,  0,  8, 40,  0, 40],
        [19, 24,  0,  0,  0,  0, 42, 19, 24],
        [ 0,  0,  6, 73,  0,  0,  0, 18, 31],
        [29,  0, 81,  0,  0,  0,  0,  0, 18],
    ])
    assert min(b) >= 0 and b * sp.ones(n, 1) == d * sp.ones(n, 1)
    assert b.multiply_elementwise(sp.eye(n) + a) == b
    correction = sp.zeros(n)
    for i, j, h in [(0,3,54), (0,5,84), (0,7,209), (1,8,221),
                    (3,6,107), (3,7,54), (5,7,84)]:
        correction[i, j] = correction[j, i] = h
    assert min(correction) >= 0
    m = d*d*(sp.ones(n) + 3*gaps) - b*b.T - 3*d*(b*a + (b*a).T) - d*correction
    assert m == m.T
    minors = [m[:i, :i].det() for i in range(1, n+1)]
    assert min(minors) > 0
    eligible_example([14, 132, 24, 48, 96, 322, 387, 268, 5], b, correction, d)
    print("Nine vertices, leading minors", minors)


def six():
    a, gaps = graph([14, 4, 8, 16, 34, 7])
    v = sp.Matrix([[-5,71,-3], [-8,-29,-86], [12,12,-133],
                   [-16,16,-127], [14,-4,-124], [-2,-52,-48]])
    x = sp.Matrix([[0,5,0], [7,-10,-126], [-6,-27,-134],
                   [3,39,-132], [-8,11,-125], [0,-3,-3]])
    g = v*v.T
    assert min(g.multiply_elementwise(gaps)) >= 0 and min(g) < 0
    costs = v*(x + 3*a*v).T
    z = [min(costs[i, j] for j in range(a.rows) if i == j or a[i, j])
         for i in range(a.rows)]
    charge = 2*sum(z)
    available = sum(g) + 3*sum(g.multiply_elementwise(gaps)) + (x*x.T).trace()
    assert charge - available == 125
    print("Six vertices, demand and budget", charge, available)


def exact27(data):
    a, gaps = graph(data["rows"])
    n = a.rows
    ident = sp.eye(n)
    assert a.rows == 27
    for adj in (a, a.T):
        assert min((ident + 3*adj).inv()*sp.ones(n, 1)) < 0
    square = a*a
    assert all(a[i,j] or a[j,i] or square[j,i] for i in range(n) for j in range(n) if i != j)
    # A module containing i and j must include every vertex that
    # distinguishes two elements already in the module.
    for i in range(n):
        for j in range(i+1, n):
            part = {i, j}
            while True:
                new = {k for k in range(n) if k not in part and
                       any(a[k,r] != a[k,i] or a[r,k] != a[i,k] for r in part)}
                if not new:
                    break
                part.update(new)
            assert len(part) == n
    for label, adj in (("forward", a), ("reverse", a.T)):
        v, x = map(sp.Matrix, data[label])
        g = v*v.T
        assert min(g) >= 0
        u = v*(x + 3*adj*v).T
        z = [min(u[i,j] for j in range(n) if i == j or adj[i,j]) for i in range(n)]
        loss = 2*sum(z) - sum(g) - 3*sum(g.multiply_elementwise(gaps)) - (x*x.T).trace()
        assert loss > 0
        print(label, "unit-penalty deficit", loss)
    for label, adj, k in (("bhalf", a.T, 2), ("fquarter", a, 4)):
        d, transport, correction = data[label]
        b, c = sp.Matrix(transport), sp.Matrix(correction)
        assert d > 0 and min(b) >= 0 and min(c) >= 0 and c == c.T
        assert b * sp.ones(n, 1) == d * sp.ones(n, 1)
        assert b.multiply_elementwise(ident + adj) == b
        h = ident + 3*adj - sp.ones(n)
        p = (d*ident + b)*h
        r = b-d*ident
        m = -k*d*(p+p.T+c) - r*r.T
        assert m == m.T
        # Bareiss elimination gives the leading minors without rounding.
        minors = []
        for l in range(n):
            pivot = m[l,l]
            assert pivot > 0
            den = minors[-1] if minors else 1
            for i in range(l+1,n):
                for j in range(l+1,n):
                    u = m[i,j]*pivot - m[i,l]*m[l,j]
                    assert u % den == 0
                    m[i,j] = u//den
            minors.append(pivot)
        print(label, "positive leading minors", len(minors))


if __name__ == "__main__":
    nine()
    controls()
    six()
    exact27(json.loads(Path(__file__).with_name("gram_transport_27.json").read_text()))
