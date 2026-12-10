"""Exact integer checks for the cyclic cube and completed transitive blowups."""

from itertools import product


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def subsets(mask):
    sub = mask
    while sub:
        yield sub
        sub = (sub - 1) & mask


def image(rows, mask):
    result = 0
    for i in bits(mask):
        result |= rows[i]
    return result


def transpose(rows):
    return [sum(1 << i for i, row in enumerate(rows) if row & (1 << j))
            for j in range(len(rows))]


def tail_rows(rows, q):
    tails = []
    for first in rows:
        tail, step = 0, first
        for _ in range(1, q):
            step = image(rows, step)
            tail |= step
        tails.append(tail)
    return tails


def score(rows, tails, q, roots):
    return ((q - 1) * roots.bit_count() + image(tails, roots).bit_count()
            - q * image(rows, roots).bit_count())


def circulant(n, degree):
    return [sum(1 << ((i + k) % n) for k in range(1, degree + 1))
            for i in range(n)]


def substitution(base, child):
    m = len(child)
    fiber = (1 << m) - 1
    return [(child[a] << (i * m)) | sum(fiber << (j * m) for j in bits(row))
            for i, row in enumerate(base) for a in range(m)]


def transitive(m):
    return [((1 << m) - 1) ^ ((1 << (a + 1)) - 1) for a in range(m)]


SEVEN = [22, 36, 40, 112, 34, 64, 1]
NINE = [26, 28, 264, 48, 96, 192, 132, 263, 25]
PRIME11 = [2, 508, 536, 560, 608, 704, 896, 772, 1548, 1, 573]
CONTROL27 = [130816, 433921, 290689, 233221, 240449, 30477, 355105, 317201,
             261632, 523264, 116817920, 116477952, 116556800, 116721664,
             83006464, 116793344, 116413440, 133439488, 133695488, 511,
             34078974, 72876154, 43516028, 35127518, 67633279, 17301758, 5243134]
C4 = circulant(4, 1)
CASES = [('C4', C4), ('C7', circulant(7, 2)), ('C10', circulant(10, 3)),
         ('C4[C4]', substitution(C4, C4)), ('SEVEN', SEVEN), ('NINE', NINE),
         ('PRIME11', PRIME11)]


def path_counts(rows, start, length):
    counts = {start: 1}
    for _ in range(length):
        extended = {}
        for i, count in counts.items():
            for j in bits(rows[i]):
                extended[j] = extended.get(j, 0) + count
        counts = extended
    return counts


def ray_scores(rows, q=3):
    tails = tail_rows(rows, q)
    allowed = transpose([image(rows, row) for row in rows])
    values = {}
    for y in range(len(rows)):
        ray = sum(1 << j for j in path_counts(rows, y, q - 2))
        domain = ((1 << len(rows)) - 1) ^ allowed[y]
        assert ray & ~domain == 0
        for s in subsets(domain):
            value = score(rows, tails, q, s)
            for z in bits(s & ray):
                values[y, z] = max(value, values.get((y, z), value))
    return values


def completed(rows, q):
    for i, first in enumerate(rows):
        reached, step = 0, first
        for d in range(1, q + 1):
            if step & (1 << i):
                return False
            if d < q:
                reached |= step
            step = image(rows, step)
        forbidden = (1 << i) | transpose(rows)[i]
        if reached != ((1 << len(rows)) - 1) ^ forbidden:
            return False
    return True


def lift_max_formula(rows, q, m, support):
    n = len(rows)
    x = image(rows, support)
    predecessors = sum((x & ~row) == 0 for row in rows)
    universal = any((x & ~((1 << v) | rows[v])) == 0 for v in bits(x))
    hit = (support & x).bit_count()
    exterior = (x & ~support).bit_count()
    sources = (support & ~x).bit_count()
    return m * (n - hit - q * exterior - predecessors) + (q - 1) * sources - universal


def check_lift_formula(rows, q, m):
    assert completed(rows, q)
    lifted = substitution(rows, transitive(m))
    tails = tail_rows(lifted, q)
    maxima = {}
    fibers = [((1 << m) - 1) << (m * i) for i in range(len(rows))]
    full = (1 << len(rows)) - 1
    for selected in range(1, 1 << len(lifted)):
        support = sum(1 << i for i, block in enumerate(fibers) if block & selected)
        if support == full:
            continue
        value = score(lifted, tails, q, selected)
        maxima[support] = max(value, maxima.get(support, value))
    assert all(maxima[s] == lift_max_formula(rows, q, m, s)
               for s in range(1, full))


def projected_lift_rays(base, m, representatives=None, q=3):
    """Exact ray optimization using the terminal suffix property."""
    n = len(base)
    assert completed(base, q)
    rows = substitution(base, transitive(m))
    tails = tail_rows(rows, q)
    two_back = transpose([image(rows, row) for row in rows])
    full = (1 << len(rows)) - 1
    fiber = (1 << m) - 1
    blocks = [fiber << (m * j) for j in range(n)]
    suffix = [((fiber ^ ((1 << a) - 1)) << (m * j))
              for j in range(n) for a in range(m)]
    slices = {s: (image(rows, s), image(tails, s)) for s in suffix}
    values = {}
    for i in range(n) if representatives is None else representatives:
        for a in range(m):
            y = m * i + a
            domain = full ^ two_back[y]
            available = [b & domain for b in blocks]
            assert all(s == 0 or s in slices for s in available)
            support = sum(1 << j for j, s in enumerate(available) if s)
            ray = sum(1 << j for j in path_counts(rows, y, q - 2))
            assert not ray & ~domain
            ray_blocks = [j for j in bits(support) if blocks[j] & ray]
            for s in subsets(support):
                x = image(base, s)
                roots = first = last = 0
                for j in bits(s):
                    piece = available[j] if x & (1 << j) else 1 << (m * (j + 1) - 1)
                    roots |= piece
                    first |= slices[piece][0]
                    last |= slices[piece][1]
                for j in ray_blocks:
                    if not s & (1 << j):
                        continue
                    targets = blocks[j] & ray
                    canonical = (q-1) * roots.bit_count() + last.bit_count() - q * first.bit_count()
                    for z in bits(targets):
                        if roots & (1 << z):
                            v = canonical
                        else:
                            extra = suffix[z]
                            assert extra & ~domain == 0
                            v = ((q-1) * (roots | extra).bit_count()
                                 + (last | slices[extra][1]).bit_count()
                                 - q * (first | slices[extra][0]).bit_count())
                        values[y, z] = max(v, values.get((y, z), v))
    return values


def cyclic_pruning(rows, q=3):
    """Enumerate all fixed path cylinders and every shifted image."""
    n = len(rows)
    forbidden = transpose([image(rows, row) for row in rows])
    fans = [set() for _ in range(q)]
    mandatory = [set() for _ in range(q)]
    deleted = [set() for _ in range(q)]
    paths = [(y,) for y in range(n)]
    for _ in range(q - 2):
        paths = [path + (h,) for path in paths for h in bits(rows[path[-1]])]
    for path in paths:
        y, z = path[0], path[-1]
        for p in range(n):
            for h in bits(rows[p]):
                for a in range(q):
                    cell = (h,) + path
                    cell = cell[-a:] + cell[:-a] if a else cell
                    if p == z:
                        mandatory[a].add(cell)
                    if forbidden[y] & (1 << p):
                        if rows[h] & (1 << y):
                            deleted[a].add((p, cell))
                    else:
                        fans[a].add(cell)
    assert all(mandatory[a] <= fans[a] for a in range(q))
    assert not any(fans[a] & fans[b] for a in range(q) for b in range(a))
    assert all(cell in mandatory[(a-1) % q] for a in range(q) for _, cell in deleted[a])


def mod_rank(matrix, prime):
    a = [r.copy() for r in matrix]
    rank = 0
    for col in range(len(a[0])):
        pivot = next((i for i in range(rank, len(a)) if a[i][col] % prime), None)
        if pivot is None:
            continue
        a[rank], a[pivot] = a[pivot], a[rank]
        inv = pow(a[rank][col], -1, prime)
        for i in range(rank + 1, len(a)):
            fac = a[i][col] * inv % prime
            for j in range(col, len(a[i])):
                a[i][j] = (a[i][j] - fac * a[rank][j]) % prime
        rank += 1
        if rank == len(a):
            break
    return rank


def corner_ranks(heads, prime=101):
    """Check the three opposite-corner flattenings with nonzero arc values."""
    for a in range(3):
        entries = {}
        rows, cols = {}, {}
        for z in heads:
            row_key = z[:a] + z[a+1:]
            col_key = tuple(z[:j] + z[j+1:] for j in range(3) if j != a)
            i = rows.setdefault(row_key, len(rows))
            j = cols.setdefault(col_key, len(cols))
            entries[i, j] = pow(2, sum((k+1) * h for k, h in enumerate(z)), prime)
        matrix = [[entries.get((i, j), 0) for j in range(len(cols))] for i in range(len(rows))]
        assert mod_rank(matrix, prime) == len(rows)


def main():
    for name, r in CASES:
        assert completed(r, 3)
        cyclic_pruning(r)
        marks = ray_scores(r)
        vals = list(marks.values())
        t = max(row.bit_count() for row in r)
        corner_ranks([(j, j, j) for j in range(t)])
        # A corner with all combinations of three outgoing alternatives.
        side = min(t, 3)
        corner_ranks(list(product(range(side), repeat=3)))
        # Circulant and lexicographic C4 controls are vertex-transitive.
        orbit = name in {'C4', 'C7', 'C10', 'C4[C4]'}
        m = 2 * len(r) + 1
        lift = projected_lift_rays(r, m, [0] if orbit else None)
        lv = list(lift.values())
        print(name, 'base', (len(vals), sum(vals), min(vals), max(vals)),
              'transitive lift', (len(lv) * (len(r) if orbit else 1),
                                  sum(lv) * (len(r) if orbit else 1), min(lv), max(lv)), flush=True)
    for r, q, m in [(C4, 3, 2), (C4, 3, 3), (C4, 3, 4), (SEVEN, 3, 2),
                    (NINE, 3, 2), (circulant(5, 1), 4, 3)]:
        check_lift_formula(r, q, m)
    for r, m in [(C4, 2), (C4, 3), (SEVEN, 2), (NINE, 2)]:
        assert ray_scores(substitution(r, transitive(m))) == projected_lift_rays(r, m)
    for q, r in [(4, circulant(5, 1)), (4, circulant(9, 2)), (5, circulant(6, 1)),
                 (5, circulant(11, 2))]:
        cyclic_pruning(r, q)
        m = (q-1) * len(r) + 1
        lift = projected_lift_rays(r, m, [0], q)
        rows = substitution(r, transitive(m))
        count = total = 0
        for y in range(m):
            paths = path_counts(rows, y, q-2)
            count += sum(paths.values())
            total += sum(paths[z] * lift[y, z] for z in paths)
        print('q', q, 'C' + str(len(r)), 'transitive lift',
              (len(r)*count, len(r)*total, min(lift.values()), max(lift.values())), flush=True)
    incoming = transpose(CONTROL27)
    triangles = sum((CONTROL27[j] & incoming[i]).bit_count()
                    for i, row in enumerate(CONTROL27) for j in bits(row))
    assert triangles == 573
    tournament = circulant(9, 4)
    assert all(score(tournament, tail_rows(tournament, 3), 3, s) < 0
               for s in range(1, (1 << 9) - 1))
    print('All exact checks passed. The 27-vertex control has 191 directed triangles.')


if __name__ == '__main__':
    main()
