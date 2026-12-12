"""Exact cut checks for the two path inequalities. Run in Colab."""

import networkx as nx

# Rows are bit masks with column zero in the least significant bit.
ROWS = [2627594, 6164, 58816, 6162, 1220, 4130827, 58272, 4186913, 4162089, 4128811, 58304, 5140, 1108, 4129577, 4137513, 4145705, 530443, 71691, 727050, 1054730, 2234378, 268298]
WEIGHTS = [12071020, 67755052, 67116988, 65840860, 62686828, 71512876,
           72439228, 66242044, 16410067, 68812444, 69660172, 70612732,
           73352476, 16410067, 16410067, 16410067, 5680480, 3124264,
           15479308, 4828408, 17183452, 9940840]


def analyze(rows, w):
    n = len(w)
    vertices = set(range(n))
    assert len(rows) == n and all(t > 0 for t in w)
    assert all(0 <= row < (1 << n) for row in rows)
    out = [{j for j in vertices if rows[i] >> j & 1} for i in range(n)]
    inc = [{j for j in vertices if i in out[j]} for i in range(n)]
    missing = [vertices - out[i] - inc[i] - {i} for i in range(n)]
    for i in vertices:
        assert i not in out[i] and not out[i] & inc[i]
        assert all(not out[j] & inc[i] for j in out[i])
        assert all(out[i] & inc[j] for j in missing[i])

    def mass(s):
        return sum(w[i] for i in s)

    def directed(s):
        return sum(w[i] * mass(s[i]) for i in vertices)

    def defect(left, right):
        net = nx.DiGraph()
        net.add_nodes_from(['src', 'dst'])
        for i in left:
            net.add_edge('src', i, capacity=w[i])
            for j in out[i] & right:
                net.add_edge(i, j, capacity=sum(w) + 1)
        for j in right:
            net.add_edge(j, 'dst', capacity=w[j])
        flow, (side, _) = nx.minimum_cut(net, 'src', 'dst')
        chosen = left & side
        reached = set().union(*(out[i] for i in chosen)) & right
        value = mass(left) - flow
        assert value == mass(chosen) - mass(reached)
        return value

    def saving(selection):
        return directed(selection) - sum(
            w[i] * mass(inc[i] & set().union(*(out[j] for j in selection[i])))
            for i in vertices)

    d = sum(w[i] * defect(out[i], missing[i]) for i in vertices)
    g = sum(w[i] * defect(missing[i], inc[i]) for i in vertices)
    a, e = directed(out), directed(missing)
    net = nx.DiGraph()
    net.add_nodes_from(['src', 'dst'])
    for i in vertices:
        for j in out[i]:
            net.add_edge('src', ('x', i, j), capacity=w[i] * w[j])
            net.add_edge(('y', i, j), 'dst', capacity=w[i] * w[j])
        for j in missing[i]:
            net.add_edge(('r', i, j), ('s', i, j), capacity=w[i] * w[j])
            for k in out[j] & inc[i]:
                net.add_edge(('x', k, i), ('r', i, j), capacity=sum(w)**2 + 1)
            for h in out[i] & inc[j]:
                net.add_edge(('s', i, j), ('y', h, j), capacity=sum(w)**2 + 1)
    flow, (left, right) = nx.minimum_cut(net, 'src', 'dst')
    x = [{j for j in missing[i] if ('r', i, j) in right} for i in range(n)]
    y = [{j for j in missing[i] if ('s', j, i) in left and i not in x[j]}
         for i in range(n)]
    assert all(i not in y[j] for i in vertices for j in x[i])
    pair = saving(x) + saving(y)
    assert pair == e - flow
    assert g <= pair <= 2*g
    assert pair + 2*(a - e) <= 2*d
    shifts = {w[i] + 3*mass(out[i]) for i in vertices}
    assert len(shifts) == 1
    shift = shifts.pop()
    assert a - e == sum(w)*(shift - sum(w))
    return sum(w), shift, d, g, pair


def main():
    for r in range(1, 8):
        n = 3*r + 1
        rows = [sum(1 << ((i+j) % n) for j in range(1, r+1))
                for i in range(n)]
        assert analyze(rows, [1]*n) == (n, n, 0, 0, 0)
    total, shift, d, g, pair = analyze(ROWS, WEIGHTS)
    assert (total, shift) == (889979740, 889062124)
    assert (d, g, pair) == (1496096894056416, 2591588162561280, 4028309865164544)
    assert g < 2*d < pair
    print("Exact checks passed. One selection falls short by", 2*d - g)
    print("Two compatible selections have surplus", pair - 2*d)


if __name__ == '__main__':
    main()
