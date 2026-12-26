"""Exact replay of DATG 101. Run from the repository root with -B -W error."""
from collections import deque
from fractions import Fraction as F
from itertools import combinations, product
from pathlib import Path
import sys


def transpose(a):
    b = [set() for _ in a]
    for i, row in enumerate(a):
        for j in row:
            b[j].add(i)
    return b


def image(a, s):
    return {j for i in s for j in a[i]}


def bfs(a, v):
    d = [-1] * len(a)
    d[v] = 0
    que = deque([v])
    while que:
        i = que.popleft()
        for j in a[i]:
            if d[j] < 0:
                d[j] = d[i] + 1
                que.append(j)
    return d


def check_graph(a, k, strong=True):
    b = transpose(a)
    for v in range(len(a)):
        d = bfs(a, v)
        if strong:
            assert min(d) >= 0
        assert all(d[u] == -1 or d[u] >= k for u in b[v])
    return b


def margin(a, k, s):
    one = image(a, s)
    now = one
    more = set()
    for _ in range(2, k + 1):
        now = image(a, now)
        more.update(now)
    return (k - 1) * len(s) + len(more) - k * len(one)


def ear_examples():
    count = 0
    for g, t in product(range(3, 15), range(11)):
        # Replace the last vertex of a directed cycle by a transitive block.
        c = g + t
        a = [{i+1} for i in range(g-2)]
        a.append(set(range(g-1, c)))
        a.extend({0} | set(range(i+1, c)) for i in range(g-1, c))
        b = check_graph(a, g-1)
        assert min(bfs(a, 0)[v]+1 for v in b[0]) == g
        assert sum(map(len, a)) == g+t*(t+5)//2
        count += 1
    print("sharp ear examples", count)


def expansion_tests():
    # Every labelled orientation on four points and every nonempty proper seed.
    pairs = list(combinations(range(4), 2))
    cases = seeds = 0
    for digits in product(range(3), repeat=len(pairs)):
        a = [set() for _ in range(4)]
        for (u, v), digit in zip(pairs, digits):
            if digit == 1:
                a[u].add(v)
            if digit == 2:
                a[v].add(u)
        if not all(transpose(a)):
            continue
        for k in range(2, 10):
            cases += 1
            for bits in range(1, 15):
                s = {i for i in range(4) if bits >> i & 1}
                x = len(image(a, s)) - len(s)
                if x > 0 and 4 - len(s) <= (k - 1) * x * (x + 1) // 2:
                    continue
                seeds += 1
                orbit = set()
                while frozenset(s) not in orbit and len(s) < 4:
                    if margin(a, k, s) >= 0:
                        break
                    orbit.add(frozenset(s))
                    s = image(a, s)
                else:
                    raise AssertionError("no orbit witness")
    print("expansion: graph-cutoffs, triggered seeds", cases, seeds)


def peeling_tests():
    count = 0
    for k, h in product(range(3, 13), range(1, 5)):
        # A nonempty source-free remainder, a branching DAG, and a singleton.
        l = k*h + 2
        cells, a = [], []
        for i in range(l):
            size = (k+3, 6, 1)[i % 3]
            cell = list(range(len(a), len(a)+size))
            cells.append(cell)
            a.extend(set() for _ in cell)
            if i % 3 == 0:
                for j, u in enumerate(cell[2:]):
                    a[u].add(cell[2+(j+1) % (k+1)])
                a[cell[0]].add(cell[1])
                a[cell[1]].add(cell[2])
            if i % 3 == 1:
                for j in range(5):
                    a[cell[j]].add(cell[3+j//3] if j < 3 else cell[5])
        selected = []
        sources = 0
        for cell in cells:
            s = set(cell)
            sources += len(s-image(a, s))
            choices = []
            while s:
                after = image(a, s)
                choices.append((len(s-after), s))
                if s == after:
                    break
                s = after
            selected.append(max(choices, key=lambda z: z[0])[1])
        for i, cell in enumerate(cells):
            targets = {u for j in range(1, h+1) for u in cells[(i+j) % l]}
            for v in cell:
                a[v].update(targets)
        check_graph(a, k, strong=False)
        assert sum(margin(a, k, s) for s in selected) >= (k-3)*sources
        count += 1
    print("source deletion quotients", count)


def linkage(a, v, k, d):
    # Original orientation. Each non-root vertex has an entrance and an exit.
    n = len(a)
    src, sink = 2*n, 2*v
    dist = bfs(transpose(a), v)
    residual = [set() for _ in range(src + 1)]
    for u, row in enumerate(a):
        if u == v:
            continue
        residual[2*u].add(2*u+1)
        if dist[u] < 0 or dist[u] >= k:
            residual[src].add(2*u)
        for j in row:
            residual[2*u+1].add(2*j)
    for _ in range(d):
        par = {src: src}
        que = deque([src])
        while que and sink not in par:
            i = que.popleft()
            for j in residual[i]:
                if j not in par:
                    par[j] = i
                    que.append(j)
        assert sink in par
        x = sink
        while x != src:
            y = par[x]
            residual[y].remove(x)
            residual[x].add(y)
            x = y
    # Read back the used incoming arcs and verify hyperedges directly.
    tips = [i//2 for i in residual[sink] if i % 2]
    assert len(tips) == d
    paths = []
    for u in tips:
        walk = [v, u]
        while len(walk) <= k:
            prev, = [i//2 for i in residual[2*walk[-1]] if i % 2]
            walk.append(prev)
        paths.append(walk)
    check_pack(a, v, k, d, paths)


def check_pack(a, v, k, d, paths):
    assert len(paths) == d
    used = {v}
    for w in paths:
        assert w[0] == v and len(w) == k + 1
        for x, y in zip(w, w[1:]):
            assert x in a[y] and y not in used
            used.add(y)
    assert len(used) == k*d + 1


def switch_ring(k, d):
    g, h = max(k, d) + 1, k + 1
    def num(c, i, t):
        return (c*h + i % h)*g + t % g
    a = [set() for _ in range(2*h*g)]
    for c, i, t in product(range(2), range(h), range(g)):
        row = a[num(c, i, t)]
        row.add(num(c, i, t+1))
        for j in range(d-1):
            row.add(num(c ^ int(i == t == j == 0), i+1, t+j))
    b = check_graph(a, k)
    assert all(len(row) == d for row in a+b)
    assert sum(y >= h*g for row in a[:h*g] for y in row) == 1
    assert len({sum(len(a[w] & row) for w in row) for row in a}) > 1
    for graph in (a, b):
        for v in range(len(a)):
            linkage(graph, v, k, d)
            dist = bfs(graph, v)
            for j in range(1, k+1):
                size = sum(1 for z in dist if 1 <= z <= j)
                assert size >= j*d and size >= 7*j//2
    return 2*len(a)


def sparse_lift(k):
    # Cycle power on cells, directed cycles inside. Interfaces include a bijection.
    h, l, m = 3, 3*k + 2, k+3
    def num(i, t):
        return (i % l)*m + t % m
    a = [set() for _ in range(l*m)]
    for i, t in product(range(l), range(m)):
        row = a[num(i, t)]
        row.add(num(i, t+1))
        for step in range(1, h+1):
            row.add(num(i+step, t+i+step))
            if (i, t, step) == (0, 0, 1):
                row.add(num(i+step, t+i+step+1))
    b = check_graph(a, k)
    assert len(set(map(len, a))) > 1 and len(set(map(len, b))) > 1
    for v in range(l*m):
        j, t = divmod(v, m)
        paths = [[num(j, t-s) for s in range(k+1)]]
        for u in b[v] - {num(j, t-1)}:
            w = [v, u]
            for _ in range(k-1):
                i, r = divmod(w[-1], m)
                prev = (i-h) % l
                w.append(num(prev, r-prev-h))
            paths.append(w)
        check_pack(a, v, k, len(b[v]), paths)
    assert any(sum(1 for z in bfs(b, v) if 1 <= z <= k)
               >= k*len(a[v]) for v in range(l*m))
    for i in range(l):
        assert margin(a, k, {num(i, t) for t in range(m)}) == 0
    return l*m


def solve(mat, rhs):
    n = len(mat)
    rows = [[F(x) for x in row] + [F(y)] for row, y in zip(mat, rhs)]
    for j in range(n):
        pivot = next(i for i in range(j, n) if rows[i][j])
        rows[j], rows[pivot] = rows[pivot], rows[j]
        c = rows[j][j]
        rows[j] = [x/c for x in rows[j]]
        for i in range(n):
            if i != j and rows[i][j]:
                rows[i] = [x-rows[i][j]*y for x, y in zip(rows[i], rows[j])]
    return [row[-1] for row in rows]


def periodic(k, h, mixed):
    # s_i = gamma_i + a_i. The two periods are h and h+1.
    t = h + 1
    l = h*t*(k//t+1) if mixed else t*k
    assert l > k*h
    size = [k + int(i % t == 0) + int(mixed and i % h == 0) for i in range(l)]
    cells = []
    where = []
    for i, s in enumerate(size):
        cells.append(list(range(len(where), len(where)+s)))
        where.extend([i]*s)
    n = len(where)
    a = [set() for _ in where]
    for i, cell in enumerate(cells):
        external = {x for j in range(1, h+1) for x in cells[(i+j) % l]}
        for j, x in enumerate(cell):
            a[x].update(external)
            if i % t == 0:
                a[x].add(cell[(j+1) % len(cell)])
    b = check_graph(a, k)
    d = h*k + 1 + int(mixed)
    assert all(len(row) == d for row in a+b)
    v = 0
    D = d-1
    pool = [x for off in range(1, k*h+1) for x in cells[-off][:D]]
    paths = [[v] + [pool[r+j*D] for j in range(k)] for r in range(D)]
    paths.append([cells[0][-j] for j in range(k+1)])
    check_pack(a, v, k, d, paths)
    assert margin(a, k, set(cells[0])) >= 0
    if mixed:
        return 0
    p = size[:t]
    P = sum(p)
    assert P > 2*max(p)
    dist = [bfs(a, cell[0]) for cell in cells[:t]]
    for i, row in enumerate(dist):
        for j in range(1, k+1):
            assert row.count(j) == d + p[i] - p[(i-j+1) % t]
    tests = 0
    for u in (F(1), F(1, 2), F(1, 2*n)):
        power = [u**j for j in range(l+k+1)]
        z = sum(power[1:k+1])
        T = [[sum((power[m] for m in range(1, k+1) if (i-m+1) % t == j),
                  F(0))/z for j in range(t)] for i in range(t)]
        mat = [[(P-p[i])*int(i == j)+T[i][j]*p[j] for j in range(t)] for i in range(t)]
        x = solve(mat, [1]*t)
        assert min(x) > 0 and sum(r*s for r, s in zip(p, x)) > 1
        for i, row in enumerate(dist):
            assert sum(power[j]*x[where[w] % t] for w, j in enumerate(row)) > (1+d*z)*x[i]
        if u == F(1, 2*n):
            assert sum(power[j] for j in dist[1]) < 1+d*z
        tests += 1
    return tests


def check_budget(p, first, m, incoming, forward):
    # The data specify the distribution across the first branches. Continuation
    # capacity is checked separately, using a common time-independent price.
    assert set(m) == first and all(x > 0 for x in m.values())
    h = sum(p[x] for x in first)
    H = sum(F(p[x]**2, m[x]) for x in first)
    variance = sum(F((m[x]-p[x])**2, m[x]) for x in first)
    assert sum(m.values()) - h == h - H + variance
    assert H <= h and sum(m.values()) >= h
    assert forward or incoming == h


def prime_layers(a, b, layer):
    # Strong digraph. A proper module has both an exterior entrance and an exit.
    assert len(set(zip(layer, map(frozenset, a), map(frozenset, b)))) == len(a)
    def mixed_pairs(rows):
        pairs = set()
        for row in rows:
            labels = sorted({layer[v] for v in row})
            pairs.update(combinations(labels, 2))
        return pairs
    assert not (mixed_pairs(a) & mixed_pairs(b))


def separation(k, r):
    width, l, t = 17, 2*k+10, k+5
    labels = list(combinations(range(r), r//2))
    N = len(labels)
    cells = {}
    info = []
    p = []
    for i, j in product(range(l), range(width)):
        size = N if i == t and j in (0, 1) else r if i == t+1 and j in (0, 3) else 1
        cells[i, j] = list(range(len(p), len(p)+size))
        info.extend((i, j, z) for z in range(size))
        p.extend([N*r//size]*size)
    n = len(p)
    a = [set() for _ in p]
    for u, (i, j, z) in enumerate(info):
        jumps = (0, 4, 8) if i == 1 else (0, 3, 6) if i == 3 else (0, 1, 2)
        for jump in jumps:
            target = (j+jump) % width
            if i == t and j in (0, 1) and target in (0, 3):
                continue
            a[u].update(cells[(i+1) % l, target])
        if i == t and j in (0, 1):
            for s in range(r):
                a[u].add(cells[i+1, 0 if s in labels[z] else 3][s])
    xset = {cells[0, j][0] for j in (15, 16, 0)}
    y, v = cells[1, 0][0], cells[2, 0][0]
    for u in xset:
        a[u].add(v)
    b = check_graph(a, k)
    assert y in b[v] and b[y] == xset and b[y] <= b[v]
    assert len(set(map(len, a))) > 1 and len(set(map(len, b))) > 1
    assert any(len(x) != len(z) for x, z in zip(a, b))
    prime_layers(a, b, [i for i, j, z in info])
    assert n == width*l - 4 + 2*r + 2*N
    assert k*min(max(map(len, a)), max(map(len, b))) > n-1
    assert sum(p) == width*l*N*r
    for root in range(n):
        first = a[root]
        inc = sum(p[u] for u in b[root])
        out = sum(p[u] for u in first)
        assert inc == (6 if root == v else 3)*N*r
        assert out == (4 if root in xset else 3)*N*r
        m = {u: p[u]*(3 if root == v else 1) for u in first}
        check_budget(p, first, m, inc, True)
        check_budget(p, first, m, out, False)
        assert out+(k-1)*sum(m.values()) >= k*inc
        load = {u: p[u] for u in first}
        flow = m
        for step in range(2, k+1):
            nxt = {}
            for u, amount in flow.items():
                i, j, _ = info[u]
                if root == v:
                    shifts = (0, 3, 6) if step == 2 else (0,)
                elif root in xset:
                    shifts = (4,) if i == 1 else (0,)
                else:
                    shifts = (0,) if i in (1, 3) else (1,)
                for shift in shifts:
                    cell = cells[(i+1) % l, (j+shift) % width]
                    share, rem = divmod(amount, len(cell)*len(shifts))
                    assert rem == 0
                    for w in cell:
                        assert w in a[u] and w != root and w not in first
                        nxt[w] = nxt.get(w, 0) + share
            assert sum(nxt.values()) == sum(m.values())
            for w, amount in nxt.items():
                load[w] = load.get(w, 0) + amount
                assert load[w] <= p[w]
            flow = nxt
        # Both dual matrix inequalities at every column, computed from scratch.
        reach = bfs(a, root)
        mass = sum(p[i] for i, z in enumerate(reach) if 1 <= z <= k)
        assert mass >= sum(load.values()) >= k*max(inc, out)
        assert p[root]+k*max(inc, out) < sum(p)
    return n, max(map(len, a)), max(map(len, b))


def pooling(k):
    # All walks here are in the forward drawing of the reverse-test example.
    l = 2*k + 3
    a = [set() for _ in range(9*l + 2)]
    u, v = 9*l, 9*l+1
    def num(i, j):
        return 9*(i % l)+j
    for i, j in product(range(l), range(9)):
        a[num(i, j)].add(num(i+1, j))
        if i == k+1:
            a[num(i, j)].update(num(i+1, z) for z in range(9))
    a[0].update({u, v, 10, 11, 12})
    a[u].add(num(2, 8))
    a[v].add(num(2, 8))
    for j in range(4):
        a[num(1, j)].add(num(2, j+4))
    check_graph(a, k)
    assert len(a[u] | a[v]) == 1
    p = [2]*len(a)
    for root, first in enumerate(a):
        m = {z: (1 if z in (u, v) else 4) if root == 0 else 2 for z in first}
        check_budget(p, first, m, 2*len(first), False)
        load = {z: 2 for z in first}
        flow = m
        for step in range(2, k+1):
            nxt = {}
            for z, amount in flow.items():
                dest = [num(2, 8)] if z in (u, v) else [num(z//9+1, z % 9)]
                if root == 0 and step == 2 and z not in (u, v):
                    dest.append(num(2, z % 9+4))
                for w in dest:
                    assert w in a[z] and w not in first and w != root
                    nxt[w] = nxt.get(w, 0) + amount//len(dest)
            assert sum(nxt.values()) == sum(m.values())
            for w, amount in nxt.items():
                load[w] = load.get(w, 0)+amount
                assert load[w] <= 2
            flow = nxt


def equality(k, d):
    n = k*d+1
    a = [{(x+j) % n for j in range(1, d+1)} for x in range(n)]
    b = check_graph(a, k)
    for sign, rows in ((1, a), (-1, b)):
        for x in range(n):
            paths = [[x]+[(x+sign*(j+d*s)) % n for s in range(k)] for j in range(1, d+1)]
            check_pack(transpose(rows), x, k, d, paths)
            dist = bfs(rows, x)
            for path in paths:
                assert list(map(dist.__getitem__, path)) == list(range(k+1))
                assert x in rows[path[-1]]
            assert 1 + k*len(rows[x]) == n


def main():
    assert sys.flags.dont_write_bytecode and __debug__
    cache = Path(__file__).parent / "__pycache__"
    assert not cache.exists()
    ear_examples()
    expansion_tests()
    peeling_tests()
    print("switch rings: directed root packings",
          sum(switch_ring(k, d) for k in range(2, 9) for d in (5, 6, 9)))
    print("sparse lifts: vertices", sum(sparse_lift(k) for k in range(2, 13)))
    print("periodic blocks: Gibbs certificates",
          sum(periodic(k, h, mixed) for k in range(2, 9)
              for h in (2, 3, 5) for mixed in (False, True)))
    print("prime families: q r n maximum-out maximum-in")
    for k, r in [(k, 10) for k in (2, 5, 8, 12, 20)] + [(2, 12)]:
        print(k, r, *separation(k, r))
    for k in range(2, 16):
        pooling(k)
        for d in (1, 2, 5):
            equality(k, d)
    print("pooled examples 14, tight interval powers 42")
    assert not cache.exists()
    print("PASS")


if __name__ == "__main__":
    main()

