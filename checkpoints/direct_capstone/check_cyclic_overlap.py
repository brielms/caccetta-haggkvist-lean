"""Exact rank, representative and directed linkage checks for CyclicOverlap.md."""

from itertools import combinations, permutations

import networkx as nx

from check_cyclic_pivots import bit_rows
from check_neighborhood_weights import circulant, matrix, substitute


def members(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length()-1
        mask ^= bit


def bits(values):
    return sum(1 << int(i) for i in values)


def neighborhood_ranks(a, r):
    n, full = len(a), (1 << len(a))-1
    rows = bit_rows(a)
    assert all(row.bit_count() >= r for row in rows)
    closed = [0]*(full+1)
    rank = [0]*(full+1)
    independent = [False]*(full+1)
    independent[0] = True
    circuits = []
    for s in range(1, full+1):
        x = s & -s
        closed[s] = closed[s^x] | rows[x.bit_length()-1] | x
        h = r-(closed[s] & ~s).bit_count()
        deletions = [s^(1 << i) for i in members(s)]
        proper_independent = all(independent[t] for t in deletions)
        if proper_independent and h > 0:
            circuits.append(s)
            assert h == 1
        independent[s] = proper_independent and h <= 0
        rank[s] = s.bit_count() if independent[s] else max(rank[t] for t in deletions)
    return closed, rank, circuits


def ranks(a, q):
    n, full = len(a), (1 << len(a))-1
    r = int(a[0].sum())
    assert all(int(row.sum()) == r for row in a) and n in (q*r, q*r+1)
    closed, rank, circuits = neighborhood_ranks(a, r)
    for s in range(1, full):
        h = r-(closed[s] & ~s).bit_count()
        assert q*h <= s.bit_count()-1 and q*(s.bit_count()-rank[s]) <= s.bit_count()-1
    independent = [v == s.bit_count() for s, v in enumerate(rank)]
    assert rank[full] == n-r
    bases = [b for b in range(full+1) if b.bit_count() == r and independent[full^b]]
    return closed, rank, circuits, bases


def bases_cover(bases, remaining, marked=0):
    def search(available):
        if not available:
            return []
        first = available & -available
        for b in bases:
            if b & first and b & available == b and (not marked or (b & marked).bit_count() == 1):
                tail = search(available^b)
                if tail is not None:
                    return [b]+tail
        return None
    partition = search(remaining)
    assert partition is not None
    return partition


def verify_linkages(a, partition):
    # Explicit simultaneous paths for every start set in the crossing-circuit control.
    n, r = len(a), partition[0].bit_count()
    for b in partition:
        sinks = set(members(b))
        tails = set(range(n))-sinks
        for start_tuple in combinations(range(n), r):
            starts = set(start_tuple)
            graph = nx.Graph()
            graph.add_nodes_from(tails)
            for x in tails:
                for y in set(range(n))-starts:
                    if x == y or a[x, y]:
                        graph.add_edge(x, n+y)
            matching = nx.algorithms.bipartite.maximum_matching(graph, top_nodes=tails)
            assert len(matching) == 2*len(tails)
            used = set()
            for x in starts:
                assert x not in used
                used.add(x)
                while x not in sinks:
                    y = matching[x]-n
                    assert a[x, y] and y not in used
                    used.add(y)
                    x = y
            assert sinks <= used


def crossing_control():
    # This oriented test graph has triangles. It independently satisfies the
    # weaker proper boundary inequality (1) on all 510 proper nonempty sets.
    rows = ((3, 4, 2), (0, 4, 3), (1, 4, 7), (2, 4, 7), (5, 6, 7),
            (6, 2, 7), (3, 2, 7), (0, 1, 8), (0, 1, 5))
    a = matrix([bits(row) for row in rows])
    assert not (a*a.T).any() and ((a@a)*a.T).any()
    closed, rank, circuits, bases = ranks(a, 3)
    full = (1 << len(a))-1
    c, d = bits((0, 1, 2, 3)), bits((3, 4, 5, 6))
    assert c in circuits and d in circuits and (c|d).bit_count()-rank[c|d] == 2
    # Strong elimination retains any prescribed root in the difference.
    for v in members(c^d):
        assert any(t & (1 << v) and t & ~(c^d) == 0 for t in circuits)
    partition = bases_cover(bases, full, bits((0, 3, 6)))
    for b in partition:
        assert (b & c) and (b & d) and (b & (c|d)).bit_count() >= 2
    # Verify (4) with two crossing circuits and a third covered by their union.
    third = next(t for t in circuits if t not in (c, d) and t & ~(c|d) == 0)
    union = c|d|third
    assert third == 119 and c & d & third == 0
    assert all(sum(1 for s in (c, d, third) if s & (1 << i)) == 2 for i in members(union))
    assert (closed[union] & ~union).bit_count() == 1
    assert sum(s.bit_count()-4 for s in (c, d, third)) == 2
    # Give each parent every predecessor permitted by its child's closed
    # heads. This tests the strongest headwise price from these exclusions.
    for head in members(closed[union]):
        headbit = 1 << head
        parent_hits = sum(not (closed[s] & headbit) for s in (c, d, third))
        for reps in combinations(members(union), 2):
            if rank[union ^ bits(reps)] == union.bit_count()-2:
                root_hits = sum(bool(closed[1 << x] & headbit) for x in reps)
                assert parent_hits+root_hits+1 <= 3
    row_masks = bit_rows(a)
    for i, out in enumerate(row_masks):
        inc = bits(j for j, row in enumerate(row_masks) if row & (1 << i))
        holes = full ^ (out | inc | (1 << i))
        s = out
        while s:
            if not (closed[s] & inc):
                h = 3-(closed[s] & ~s).bit_count()
                internal = (closed[s] & out & ~s).bit_count()
                assert (holes & ~closed[s]).bit_count() == h-(inc.bit_count()-3)-1+internal
            s = (s-1) & out
    for family in permutations((c, d, third)):
        quotas, union = [], 0
        for s in family:
            overlap = s & union
            quotas.append(s.bit_count()-rank[s]-overlap.bit_count()+rank[overlap])
            union |= s
        for chosen in range(1, 1 << len(family)):
            subset = 0
            demand = 0
            for j in members(chosen):
                subset |= family[j]
                demand += quotas[j]
            assert all((b & subset).bit_count() >= demand for b in partition)
    verify_linkages(a, partition)
    return dict(circuits=len(circuits), classes=[list(members(b)) for b in partition],
                path_matchings=3*84)


def tight_controls():
    for q, r in ((3, 4), (4, 2), (5, 2)):
        a = circulant(q*r+1, r)
        _, rank, _, bases = ranks(a, q)
        assert all(v == min(s.bit_count(), len(a)-r) for s, v in enumerate(rank))
        assert len(bases_cover(bases, (1 << len(a))-2)) == q
    c4 = circulant(4, 1)
    a = substitute(c4, [c4]*4)
    _, _, _, bases = ranks(a, 3)
    full = (1 << len(a))-1
    for z in range(len(a)):
        partition = bases_cover(bases, full^(1 << z))
        fiber = 15 << (4*(z//4))
        assert all((b & fiber).bit_count() == 1 for b in partition)


if __name__ == "__main__":
    print(crossing_control())
    tight_controls()
    print("Circle controls at q=3,4,5 and all sixteen Cantor omissions passed")
