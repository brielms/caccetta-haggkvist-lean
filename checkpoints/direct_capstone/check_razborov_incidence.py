'''Check the exact two-path formula on three incidence graphs. Run on Colab.'''
from itertools import combinations


def incidence(n, k, point_weight, set_weight):
    cells = list(combinations(range(n), k))
    m = n + len(cells)
    V = set(range(m))
    O = [set() for _ in range(m)]
    w = [point_weight] * n + [set_weight] * len(cells)
    for a, S in enumerate(cells, n):
        for i in range(n):
            if i in S:
                O[a].add(i)
            else:
                O[i].add(a)
    I = [{i for i in V if v in O[i]} for v in V]
    Z = [V - {v} - I[v] - O[v] for v in V]
    for v in V:
        assert not (O[v] & I[v]) and v not in O[v] and O[v]
        assert all(not I[v] & O[j] for j in O[v])
        assert all(O[v] & I[j] for j in Z[v])

    def mass(S):
        return sum(w[i] for i in S)

    def phi(u, v):
        return mass(O[u] & O[v]) + mass(I[v] - O[u] - {u})

    def raz(u, v, z):
        common = O[u] & O[v]
        return (3 * mass(common) - mass(O[u] & I[z])
                + mass(O[u] & Z[v] & O[z]) - mass(Z[v] - O[u] - O[z])
                - mass((Z[v] - O[u]) & I[z]) - mass((I[v] - O[u] - {u}) & I[z])
                - mass(common & O[z]) - mass(common - O[z] - I[z])
                - (w[u] if z in O[u] else 0))

    costs = set()
    for u in V:
        for v in O[u]:
            costs.add(3 * (mass(O[u]) + mass(O[v])) - 2 * sum(w))
            for z in O[v]:
                rhs = mass(O[u]) + mass(O[v]) + mass(O[z]) - sum(w)
                assert raz(u, v, z) + w[v] - w[u] == rhs + phi(u, v) - phi(v, z)
    return costs


if __name__ == "__main__":
    assert incidence(4, 1, 1, 6) == {1}
    assert incidence(9, 2, 1, 1) == {0}
    assert incidence(10, 2, 1, 1) == {4}
    print("All three incidence checks passed.")
