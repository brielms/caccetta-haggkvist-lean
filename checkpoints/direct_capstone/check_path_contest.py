"""Exact independent checks for the two improvements in PathContest.md. Run on Colab."""
from itertools import product

import networkx as nx

ROWS = [2, 508, 536, 560, 608, 704, 896, 772, 1548, 1, 573]
w = [13, 4, 12, 3, 13, 10, 16, 2, 3, 13, 13]
V = set(range(len(w)))
O = [{j for j in V if ROWS[i] >> j & 1} for i in V]
I = [{j for j in V if i in O[j]} for i in V]
E = [V - O[i] - I[i] - {i} for i in V]
X = [{2, 3, 4, 5, 6, 7}, {9}, {5, 6}, {6}, set(), set(), set(), set(), {0, 4, 5}, set(), {1, 6, 7}]


def mass(s):
    return sum(w[j] for j in s)


def exits(s):
    return set().union(*(O[j] for j in s))


def subsets(s):
    for mask in product([0, 1], repeat=len(s)):
        yield {j for j, b in zip(s, mask) if b}


def pairs(x):
    return sum(w[i] * mass(x[i]) for i in V)


def saving(x):
    return sum(w[i] * (mass(x[i]) - mass(I[i] & exits(x[i]))) for i in V)


def upper_bound():
    """Any two compatible selections give a cut of cost at most
    pairs(E) minus their combined savings. See check_path_prune.py.
    An integer flow therefore bounds the savings from above.
    """
    f = nx.DiGraph()
    cap = sum(w)**2 + 1
    for i in V:
        for j in O[i]:
            f.add_edge('s', ('a', i, j), capacity=w[i] * w[j])
            f.add_edge(('b', i, j), 't', capacity=w[i] * w[j])
        for j in E[i]:
            f.add_edge(('l', i, j), ('r', i, j), capacity=w[i] * w[j])
            for k in O[j] & I[i]:
                f.add_edge(('a', k, i), ('l', i, j), capacity=cap)
            for k in O[i] & I[j]:
                f.add_edge(('r', i, j), ('b', k, j), capacity=cap)
    value, flow = nx.maximum_flow(f, 's', 't')
    for a, b, data in f.edges(data=True):
        assert 0 <= flow[a][b] <= data['capacity']
    for v in f:
        net = sum(flow[v].values()) - sum(flow[u][v] for u in f.predecessors(v))
        assert net == (value if v == 's' else -value if v == 't' else 0)
    return pairs(E) - value


def check():
    for i in V:
        assert i not in O[i] and not O[i] & I[i] and not exits(O[i]) & I[i]
        assert all(O[i] & I[j] for j in E[i])
        assert X[i] <= E[i] and all(i not in X[j] for j in X[i])
    for s in subsets(V):
        if 1 < len(s) < len(V):
            assert any(len({(i in O[j], i in I[j]) for j in s}) > 1 for i in V - s)
    g = nx.DiGraph([(i, j) for i in V for j in O[i]])
    assert nx.is_strongly_connected(g)

    # Both masks are X. The first check uses the charge restriction only.
    # The second uses only shared capacity, even allowing previously charged arcs.
    common = {(1, 9): 172, (3, 6): 15, (4, 8): 169, (4, 7): 104, (6, 10): 65}
    assert all(j in E[i] and a > 0 for (i, j), a in common.items())
    private = [0, 0, 0, 0, 0, 130, 0, 0, 0, 0, 481]
    old = 0
    restricted = 0
    for i in V:
        old_i = new_i = 0
        for t in subsets(O[i]):
            z = E[i] & exits(t)
            gap = w[i] * (mass(t) - mass(z))
            old_i = max(old_i, gap)
            if all(not X[j] & I[i] for j in t):
                new_i = max(new_i, gap)
            assert gap <= private[i] + sum(common.get(tuple(sorted((i, k))), 0) for k in z)
        old += old_i
        restricted += new_i
    assert upper_bound() == 2 * saving(X) == 2278
    assert old == 1268
    assert restricted == sum(private) + sum(common.values()) == 1136
    assert 2 * restricted < upper_bound() < 2 * old
    assert len({w[i] + 3 * mass(O[i]) for i in V}) > 1
    print('Two-row costs', 2 * old, 2 * restricted, 'maximum saving', upper_bound())


if __name__ == '__main__':
    check()
