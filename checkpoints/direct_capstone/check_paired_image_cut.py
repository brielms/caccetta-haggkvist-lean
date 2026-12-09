"""Exact integral cut for the compatible-pair pruning scores. Requires NetworkX."""

from functools import reduce
from itertools import product
from operator import or_

import networkx as nx


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def layers(rows, vertices, q):
    result = []
    for _ in range(q):
        vertices = reduce(or_, (rows[u] for u in bits(vertices)), 0)
        result.append(vertices)
    return result


def head_charges(images, root_heads, q, mode):
    """Each mark costs its price once even if several tails reach it."""
    yield 'first', images[0], q if mode == 'full' else q - 1
    if mode == 'root':
        yield 'reached', reduce(or_, images), 1
        later = 0
        for k, image in enumerate(images[1:], 2):
            later |= image
            yield k, later & root_heads, 1


def optimize(rows, q, mode='full'):
    """Maximize the full score, its root-credit bound, or the two-step reference.

    Return an integer optimum and the actual columns and rows achieving it.
    Vertex sets are bit masks. Both diagonal entries at every root are required.
    """
    n = len(rows)
    if q < 2 or mode not in ('full', 'root', 'reference') or (mode == 'reference' and q != 2):
        raise ValueError("Use cutoff at least two and cutoff two for the reference")
    paths = [layers(rows, 1 << u, q) for u in range(n)]
    if any(mask & (1 << u) for u, path in enumerate(paths) for mask in path):
        raise ValueError("The support has a closed walk at or below the cutoff")

    # A tail is eligible in the line rooted at j precisely when it does not
    # conflict with the opposite mandatory diagonal.
    optional = [[u for u, path in enumerate(paths) if u != j
                 and not any(mask & (1 << j) for mask in path[1:])] for j in range(n)]
    first_distance = [[next((d for d, mask in enumerate(path, 1) if mask & (1 << i)), q + 1)
                       for i in range(n)] for path in paths]
    graph = nx.DiGraph()
    source, sink = 'source', 'sink'
    graph.add_nodes_from([source, sink])
    # Discarding all optional entries is a feasible cover of at most this cost minus one.
    hard = 1 + 2 * (q - 1) * sum(map(len, optional))
    constant = 0
    for side, j in product(range(2), range(n)):
        if mode != 'reference':
            constant += n
        if mode == 'root':
            constant += (q - 1) * rows[j].bit_count()
        constant += (q - 1) * (1 + len(optional[j]))
        fixed = {}
        for tag, mask, price in head_charges(paths[j], rows[j], q, mode):
            fixed[tag] = mask
            constant -= price * mask.bit_count()

        for u in optional[j]:
            entry = (side, j, 'entry', u)
            if side == 0:
                graph.add_edge(source, entry, capacity=q - 1)
            else:
                graph.add_edge(entry, sink, capacity=q - 1)
            for tag, mask, price in head_charges(paths[u], rows[j], q, mode):
                for h in bits(mask & ~fixed[tag]):
                    mark = (side, j, tag, h)
                    if side == 0:
                        graph.add_edge(entry, mark, capacity=hard)
                        graph.add_edge(mark, sink, capacity=price)
                    else:
                        graph.add_edge(mark, entry, capacity=hard)
                        graph.add_edge(source, mark, capacity=price)

    for j, i in product(range(n), repeat=2):
        for u in optional[j]:
            for v in optional[i]:
                if first_distance[u][i] + first_distance[v][j] <= q:
                    graph.add_edge((0, j, 'entry', u), (1, i, 'entry', v), capacity=hard)

    cost, parts = nx.minimum_cut(graph, source, sink)
    assert cost < hard
    pair = tuple([(1 << j) | sum(1 << u for u in optional[j] if (side, j, 'entry', u) in part)
                  for j in range(n)] for side, part in enumerate(parts))

    # Independently evaluate the retained pair and all its forbidden path splits.
    expanded = [[layers(rows, mask, q) for mask in lines] for lines in pair]
    value = 0
    for lines, images in zip(pair, expanded):
        for j, (mask, path) in enumerate(zip(lines, images)):
            base = (q - 1) * (mask.bit_count() - path[0].bit_count())
            if mode == 'reference':
                value += base
            elif mode == 'full':
                value += n + base - path[0].bit_count()
            else:
                value += n + base - reduce(or_, path).bit_count()
                for k in range(2, q + 1):
                    value += (rows[j] & ~reduce(or_, path[1:k])).bit_count()
    for j, i in product(range(n), repeat=2):
        for d, mask in enumerate(expanded[0][j], 1):
            if mask & (1 << i):
                assert all(not (other & (1 << j)) for other in expanded[1][i][:q - d])
    assert value == constant - cost
    return value, pair


def check_diameter_lift():
    """Check every rooted line on the prescribed lift of a prime diameter-three base."""
    from check_deletion_balance import from_graph, slack

    rows = [242, 244, 248, 113, 288, 320, 384, 272, 512, 15]
    m, q = len(rows), 3
    full = (1 << m) - 1
    for i in range(m):
        path = layers(rows, 1 << i, q)
        assert not any(s & (1 << i) for s in path)
        assert reduce(or_, path, 1 << i) == full
    for s in range(1, full):
        if s.bit_count() < 2:
            continue
        incoming = any(rows[i] & s not in (0, s) for i in bits(full ^ s))
        outgoing = len({rows[i] & ~s for i in bits(s)}) > 1
        assert incoming or outgoing
    root_weights = [1] * 8 + [4, 4]
    prices = [root_weights[j] + q * sum(root_weights[i] for i in range(m) if rows[i] & (1 << j))
              for j in range(m)]
    assert prices == [16] * 7 + [13, 16, 16]
    kind, learned = from_graph(rows, q)
    assert kind == 'root'
    for length in (3, 2 * m + 1):
        b = q * length
        block = (1 << b) - 1
        graph = []
        for i in range(m):
            external = sum(block << (j * b) for j in bits(rows[i]))
            for a in range(b):
                internal = sum(1 << ((a + t) % b) for t in range(1, length))
                graph.append(external | (internal << (i * b)))
        # Every allowed line contains its root and avoids each tail with a return of length 2..q.
        paths = [layers(graph, 1 << a, q) for a in range(len(graph))]
        total = 0
        for j, nbr in enumerate(graph):
            root = 1 << j
            assert all(not z & root for z in paths[j])
            eligible = sum(1 << a for a, path in enumerate(paths)
                           if a != j and not any(z & root for z in path[1:]))
            assert not eligible & ~(block << ((j // b) * b))
            diagonal = len(graph) + q - 1 - q * nbr.bit_count()
            extra = eligible
            while extra:
                heads = reduce(or_, (graph[a] for a in bits(extra)), nbr)
                assert len(graph) + (q - 1) * (1 + extra.bit_count()) - q * heads.bit_count() < diagonal
                extra = (extra - 1) & eligible
            total += 2 * diagonal
        assert total == 2 * b * (b * (m * (m - 1) - q * 32) + (2 * q - 1) * m)
        if length == 3:
            assert optimize(graph, q)[0] == total == -72
        else:
            assert total == -41328
        for p in (root_weights, learned):
            base_slack = slack(rows, q, p)
            lifted = tuple(w for w in p for _ in range(b))
            restored = slack(graph, q, lifted)
            assert restored == tuple(b * s + (q - 1) * w for s, w in zip(base_slack, p) for _ in range(b))
            assert min(restored) > 0
        print(f"Prime diameter-three base, block size {b}: optimal pair score {total}, "
              f"minimum lifted slack from recursive weights {min(restored)}")


if __name__ == '__main__':
    from check_tight_two_step import ROWS, WEIGHTS

    types = [i for i, w in enumerate(WEIGHTS) for _ in range(w)]
    witness = [sum(1 << v for v, j in enumerate(types) if ROWS[i] & (1 << j)) for i in types]
    ce = [7056, 8, 7088, 1125, 2818, 7057, 4916, 2, 2690, 2178, 4436, 130, 18]
    cases = [('order 24', witness, 3, 556, 664), ('CE13', ce.copy(), 3, 32, 118)]
    for n, q, rooted, full in [(14, 4, -6, 114), (15, 5, -24, 114)]:
        ce[1 if n == 14 else n - 2] = 1 << (n - 1)
        ce.append(8)
        cases.append((f'CE{n}', ce.copy(), q, rooted, full))
    for name, rows, q, rooted, full in cases:
        reference, _ = optimize(rows, 2, 'reference')
        bound, _ = optimize(rows, q, 'root')
        value, _ = optimize(rows, q)
        assert (bound - (q - 1) * reference, value) == (rooted, full)
        print(f"{name} at q={q}: root margin {rooted}, full margin {value}")
    for q in range(2, 7):
        for degree in range(1, 5):
            n = q * degree + 1
            rows = [sum(1 << ((u + d) % n) for d in range(1, degree + 1)) for u in range(n)]
            assert optimize(rows, q)[0] == 2 * q * n
    print("Sharp cyclic controls passed for q=2..6, degree=1..4.")
    check_diameter_lift()
