#!/usr/bin/env python3
"""Exact finite certificates for DATG 20. Run with Python 3 and assertions enabled.

No third-party packages, random choices, approximate arithmetic or input files.
The universal arguments and the meaning of the finite tests are in report.md.
"""
from itertools import combinations, permutations, product

if not __debug__:
    raise RuntimeError("Run without -O: proof checks use assertions.")


def walks(rows, limit, starts=None):
    todo = [(v,) for v in (range(len(rows)) if starts is None else starts)]
    for _ in range(limit + 1):
        yield from todo
        todo = [p + (v,) for p in todo for v in rows[p[-1]]] if _ < limit else []


def components(vertices, pairs):
    parent = {v: v for v in vertices}

    def find(v):
        while v != parent[v]:
            parent[v] = parent[parent[v]]
            v = parent[v]
        return v

    for u, v in pairs:
        a, b = find(u), find(v)
        if a != b:
            parent[b] = a
    return {v: find(v) for v in parent}


def same_partition(pairs):
    # Both directions are needed: a mere invariant can miss unrelated classes.
    left, right = {}, {}
    for a, b in pairs:
        assert left.setdefault(a, b) == b
        assert right.setdefault(b, a) == a
    return len(left)


def rewrites(rows, paths, q):
    """All elementary rewrites. Shortening alone suffices in an undirected graph."""
    for p in paths:
        for i, a in enumerate(p[:-2]):
            for j in range(i + 2, min(len(p), i + q + 1)):
                b = p[j]
                if b in rows[a]:
                    yield p, p[:i+1] + p[j:]
            for z in rows[a]:
                if z < p[i+1] and p[i+2] in rows[z]:
                    yield p, p[:i+1] + (z,) + p[i+2:]


def word_classes(rows, q, length, starts=None):
    paths = list(walks(rows, length, starts))
    return components(paths, rewrites(rows, paths, q))


def marked_intervals(word, q, arc):
    for i in range(len(word) - 3):
        for j in range(i + 3, min(len(word), i + q + 1)):
            if not arc(word[i], word[j]):
                continue
            if not all(arc(word[r], word[r+1]) for r in range(i, j)):
                continue
            if any(arc(word[a], word[b]) for a in range(i, j)
                   for b in range(a + 2, j + 1) if (a, b) != (i, j)):
                continue
            yield i, j, word[:i+1] + (word[j],) * (j - i) + word[j+1:]


def suppress(p):
    return (p[0],) + tuple(v for u, v in zip(p, p[1:]) if u != v)


def padded_test(rows, q, length, start):
    raw = word_classes(rows, q, length, [start])
    weak = tuple(row | {i} for i, row in enumerate(rows))
    words = [p for p in walks(weak, length, [start]) if len(p) == length + 1]
    marks = set()

    def links():
        for p in words:
            for i in range(1, length):
                for v in weak[p[i-1]]:
                    if v < p[i] and p[i+1] in weak[v]:
                        yield p, p[:i] + (v,) + p[i+1:]
            for a, b, r in marked_intervals(p, q, lambda u, v: v in rows[u]):
                marks.add((p, a, b, r))
                yield p, r

    padded = components(words, links())
    assert {suppress(p) for p in words} == set(raw)
    same_partition((raw[suppress(p)], label) for p, label in padded.items())
    return len(words), marks


def interval(q, d, n=None):
    n = n or q * d + 1
    return tuple(frozenset((i + a) % n for a in range(1, d + 1)) for i in range(n))


def verify_presentations():
    cases = paths = classes = routes = blind = 0
    for q in range(2, 8):
        for d in (1, 2, 3, 4):
            rows = interval(q, d)
            n = len(rows)
            assert cl_girth_strong(rows) == q + 1
            raw = word_classes(rows, q, min(q + 2, 6), [0])
            measure = {p: sum((v-u) % n for u, v in zip(p, p[1:])) for p in raw}
            assert all(total % n == p[-1] for p, total in measure.items())
            classes += same_partition((label, measure[p]) for p, label in raw.items())
            paths += len(raw)
            cases += 1
            if d > 1:
                cycle = interval(q, 1, n)
                assert cl_girth_strong(cycle) == n
                assert min(map(len, rows)) == d > min(map(len, cycle))
                for p, total in measure.items():
                    expansion = tuple(i % n for i in range(total + 1))
                    assert all(b in cycle[a] for a, b in zip(expansion, expansion[1:]))
                    assert expansion[-1] == p[-1]
                blind += 1
    for k in range(2, 7):
        rows = tuple(frozenset(v | (1 << i) for i in range(k) if not v & (1 << i))
                     for v in range(1 << k))
        words = word_classes(rows, k, k, [0])
        permutations_seen = set()
        terminal = set()
        for perm in permutations(range(k)):
            p = [0]
            for i in perm:
                p.append(p[-1] | (1 << i))
            terminal.add(words[tuple(p)])
            permutations_seen.add(tuple(p))
            routes += 1
        assert len(terminal) == 1
        assert permutations_seen == {p for p in words if len(p) == k + 1}
        # Both orders of two face restrictions give the same labelled cube.
        for i, j in combinations(range(k), 2):
            for a, b in product(range(2), repeat=2):
                def insert(v, index, bit):
                    low = (1 << index) - 1
                    return (v & low) | (bit << index) | ((v & ~low) << 1)
                for v in range(1 << (k-2)):
                    assert insert(insert(v, j-1, b), i, a) == insert(insert(v, i, a), j, b)
    print(f"presentations: {cases} intervals, {paths} words, {classes} classes, "
          f"{blind} blind pairs, {routes} cube routes")


def substitute(base, fibers):
    names = [(i, x) for i, f in enumerate(fibers) for x in range(len(f))]
    at = {u: i for i, u in enumerate(names)}
    rows = tuple(frozenset(at[j, y] for j, y in names
                           if (y in fibers[i][x] if i == j else j in base[i]))
                 for i, x in names)
    return rows, names, at


def decorated_cells(base, fibers, names, at, x, y, length):
    """Independently enumerate the base patterns and their Grothendieck fibers."""
    for pattern in tr_boxes(base, names[x][0], names[y][0], length, True):
        choices = []
        for time, indices in enumerate(pattern):
            pin = x if time == 0 else y if time == length else None
            options = []
            for i in indices:
                if pin is None:
                    options.append(list(tr_nonempty(range(len(fibers[i])))))
                else:
                    options.append([(names[pin][1],)])
            choices.append([dict(zip(indices, values)) for values in product(*options)])
        def extend(a, prefix):
            if len(prefix) == len(choices):
                yield prefix
                return
            for b in choices[len(prefix)]:
                if all(v == u or v in fibers[i][u] for i in a.keys() & b.keys()
                       for u in a[i] for v in b[i]):
                    support = tuple(sorted(at[i, u] for i in b for u in b[i]))
                    yield from extend(b, prefix + (support,))

        yield from extend({}, ())


def verify_substitution():
    words = groups = cases = padded = intervals = boxes = 0
    singleton = (frozenset(),)
    pair = (frozenset({1}), frozenset())
    for q in range(2, 6):
        g = q + 1
        chain = tuple(frozenset({i+1} | ({q} if not i else set())) if i < q
                      else frozenset() for i in range(q + 1))
        for tag, base, fibers, bound in (
            ("module", interval(q, 1), [interval(q, 1)] * g, min(g + 1, 5)),
            ("step2", interval(q, 2), [interval(q, 1)] * (2*q+1), min(g + 1, 4)),
            ("mixed", interval(q, 2), [pair, interval(q, 1), pair] + [singleton]*(2*q-2), 4),
            ("chord", chain, [pair] + [singleton]*(q-1) + [pair], q + 1),
            ("inside", (frozenset({1}), frozenset()), [chain, pair], q + 1),
        ):
            rows, names, at = substitute(base, fibers)
            # Uniform modules are vertex transitive. Fix a single starting vertex.
            uniform = tag in ("module", "step2")
            full = word_classes(rows, q, bound, [0] if uniform else None)
            bc = word_classes(base, q, bound)
            fc = [word_classes(f, q, bound) for f in fibers]

            def predicted(p):
                bp = suppress(tuple(names[v][0] for v in p))
                if len(bp) == 1:
                    inside = tuple(names[v][1] for v in p)
                    return ("internal", bp[0], fc[bp[0]][inside])
                return ("external", p[0], p[-1], bc[bp])

            groups += same_partition((label, predicted(p)) for p, label in full.items())
            words += len(full)
            cases += 1
            if uniform:
                assert cl_girth_strong(rows) == g
                assert len(rows) == 1 + q * min(map(len, rows))
                # Check the weighted score identity on all basis vectors.
                # Regular column sums give an all-laws upper certificate.
                for v, (i, a) in enumerate(names):
                    assert 1 + q*sum(v in row for row in rows) == len(rows)
                    for u, (j, b) in enumerate(names):
                        actual = int(u == v) + q*(v in rows[u])
                        inner = (j == i)*(int(a == b) + q*(a in fibers[j][b]))
                        assert actual == inner + q*(i in base[j])
                # Compare the integer external and internal normal forms separately.
                def module_key(p):
                    ext = sum((names[b][0] - names[a][0]) % len(base) for a, b in zip(p, p[1:]))
                    return (p[0], p[-1], ext, 0 if ext else len(p)-1)
                same_partition((label, module_key(p)) for p, label in full.items())
                if bound >= g + 1:
                    lap = tuple(at[0, i % g] for i in range(g+1))
                    cross = at[1, 0]
                    assert full[lap] != full[(lap[0],)]
                    assert full[lap + (cross,)] == full[(lap[0], cross)]

            def arc(u, v):
                i, a = names[u]
                j, b = names[v]
                return (i == j and b in fibers[i][a]) or (i != j and j in base[i])

            size = bound if tag in ("chord", "inside") else (2 if tag == "step2" else 3)
            count, marks = padded_test(rows, q, size, 0)
            padded += count
            predicted_marks = set()
            for target in range(len(rows)):
                direct = set(tr_boxes(rows, 0, target, size, True))
                lifted = list(decorated_cells(base, fibers, names, at, 0, target, size))
                assert len(set(lifted)) == len(lifted) and set(lifted) == direct
                boxes += len(direct)
                for cell in lifted:
                    if all(len(s) == 1 for s in cell):
                        p = tuple(s[0] for s in cell)
                        for i, j, r in marked_intervals(p, q, arc):
                            predicted_marks.add((p, i, j, r))
            assert marks == predicted_marks
            intervals += len(marks)
            if q > 2 and tag in ("chord", "inside"):
                assert marks
    print(f"substitution: {cases} graphs, {words} words, {groups} classes, "
          f"{padded} paddings, {boxes} boxes, {intervals} marked intervals")

def relation_pairs(rows, q):
    """Boundary data without contexts, from walks grouped by endpoints."""
    two = {}
    for p in walks(rows, q):
        if len(p) == 1:
            continue
        a, b = p[0], p[-1]
        assert a != b
        if len(p) >= 3 and b in rows[a]:
            yield p, (a, b)
        if len(p) == 3:
            for other in two.setdefault((a, b), []):
                yield p, other
            two[a, b].append(p)


def cyclic_presentation(rows, q, tree, generator, expected, short_only=False):
    """Eliminate group generators using a relation with just one
    occurrence of an unknown. After elimination all words are powers of a
    single generator. The gcd is exact, with gcd zero denoting infinite order.
    When checking just triangles/squares, larger relations are separately
    checked by a voltage lower bound in cl_torsion.
    """
    from math import gcd
    edges = {(i, j) for i, row in enumerate(rows) for j in row}
    assert len(tree) == len(rows)-1 and tree <= edges
    assert len(set(components(range(len(rows)), tree).values())) == 1
    assert generator in edges - tree
    exponent = dict.fromkeys(tree, 0)
    exponent[generator] = 1
    pending = [tuple((e, sign) for w, sign in ((p, 1), (r, -1))
                     for e in zip(w, w[1:]))
               for p, r in relation_pairs(rows, 2 if short_only else q)]
    order = 0
    while pending:
        later = []
        for rel in pending:
            missing = [(e, sign) for e, sign in rel if e not in exponent]
            if len(missing) >= 2:
                later.append(rel)
                continue
            known = sum(sign*exponent.get(e, 0) for e, sign in rel)
            if missing:
                e, sign = missing[0]
                exponent[e] = -known*sign
            else:
                order = gcd(order, known)
        assert len(later) < len(pending)
        pending = later
    assert set(exponent) == edges and order == expected


def verify_completions():
    count = 0
    for q in range(2, 6):
        for d in (1, 2, 3):
            rows = interval(q, d)
            tree = {(i, i+1) for i in range(len(rows)-1)}
            cyclic_presentation(rows, q, tree, (len(rows)-1, 0), 0)
            count += 1
    for q, t in ((2, 1), (2, 2), (3, 1), (3, 2), (4, 1)):
        rows = tr_module(q, t)
        g, n = q+1, len(rows)
        tree = {(i, i+1) for i in range(n) if (i+1) % g}
        tree.update((i, i+g) for i in range(0, n-g, g))
        cyclic_presentation(rows, q, tree, (n-g, 0), 0)
        count += 1
    print(f"group presentations: {count} infinite cyclic interval or module groups")


def verify_covers():
    lifts = flat = ratio = 0
    for q in range(2, 9):
        for d in (1, 2, 3):
            base = interval(q, d)
            n = len(base)
            sheets = q + 2
            # The voltage is the seam-crossing count, gauge equivalent to
            # the integer advance after converting coordinates i + n * sheet.
            rows = tuple(frozenset(v + n * ((u//n + int(v < u % n)) % sheets)
                                   for v in base[u % n]) for u in range(n * sheets))
            assert rows == interval(q, d, n*sheets)
            assert cl_girth_strong(rows) == (n*sheets + d-1)//d
            incoming = [set() for _ in rows]
            for x, row in enumerate(rows):
                for y in row:
                    incoming[y].add(x)
            for x, row in enumerate(rows):
                assert len(row) == len(incoming[x]) == d
                assert {v % n for v in row} == base[x % n]
                assert {v % n for v in incoming[x]} == {(x-a) % n for a in range(1, d+1)}
            for p, r in relation_pairs(base, q):
                def endpoint(w, s):
                    z = w[0] + n*s
                    for u, v in zip(w, w[1:]):
                        z += (v-u) % n
                    return z
                assert endpoint(p, 0) == endpoint(r, 0)
                for s in (0, sheets - 1):
                    assert endpoint(p, s) % len(rows) == endpoint(r, s) % len(rows)
                flat += 1
            if d >= 2:
                # Unit edge voltage cannot lift this shortcut across two sheets.
                assert 1 in base[0] and 2 in base[1] and 2 in base[0]
                assert (1 - 2) % sheets
            lifts += 1
        # Doubling triangles at all origins and the unbounded-ratio obstruction.
        n = 16*q - 7
        steps = (1, 2, 4, 8, 16)
        sums = {0}
        for length in range(1, q+1):
            sums = {a+b for a in sums for b in steps}
            assert all(a % n for a in sums)
            assert all(a == a % n for a in sums if a % n in steps)
            if length == 2:
                assert len({a % n for a in sums}) == len(sums)
        rows = {i: {(i + s) % n for s in steps} for i in range(n)}
        coefficients = {(i, (i+1) % n): [i] for i in rows}
        for s in steps[1:]:
            for i in rows:
                a, b = (i + s//2) % n, (i+s) % n
                assert a in rows[i] and b in rows[a] and b in rows[i]
                coefficients[i, b] = coefficients[i, a] + coefficients[a, b]
        multiplicity = [0]*n
        for i in rows:
            for e in coefficients[i, (i + 16) % n]:
                multiplicity[e] += 1
        assert set(multiplicity) == {16} and q * 16 > n
        lf_windows(rows, {u: (u+16) % n for u in rows}, q)
        ratio += 1
    print(f"covers: {lifts} connected cyclic lifts, {flat} flat boundaries, "
          f"{ratio} positive gradings excluding the ratio")


def precedence(rows, q, pieces):
    """Compare global precedence with the transitive closure of the local union."""
    edges = {(a, b) for a, row in enumerate(rows) for b in row}
    local = {e: set() for e in edges}
    mixed = set()
    for p, r in relation_pairs(rows, q):
        if len(r) == 2:
            for e in zip(p, p[1:]):
                if any(set(p) <= part for part in pieces):
                    local[e].add(r)
                else:
                    mixed.add((e, r))
    for e in edges:
        for a in edges:
            if e in local[a]:
                local[a].update(local[e])
    assert all(e not in succ for e, succ in local.items())
    assert all(f in local[e] for e, f in mixed)
    chosen = {}
    for x, row in enumerate(rows):
        if row:
            chosen[x] = min(row, key=lambda v: len(local[x, v]))
    if len(chosen) == len(rows):
        lf_windows(dict(enumerate(rows)), chosen, q)
    return len(mixed)


def verify_yoneda():
    """On complete finite DAG presentations compare pruning with exhaustion
    of all systems satisfying the two cone conditions and both transports.
    """
    checked = systems = 0
    chain = (frozenset({1}), frozenset({2}), frozenset({3}), frozenset())
    fork = (frozenset({1, 2}), frozenset(), frozenset())
    parallel = (frozenset({1, 2}), frozenset({3}), frozenset({4}),
                frozenset({5}), frozenset({5}), frozenset())
    for q, rows in product(range(2, 6), (chain, fork, parallel)):
        labels = word_classes(rows, q, len(rows)-1)
        ob = range(len(rows))
        arrows = set(labels.values())
        ids = {(i,) for i in ob}

        def test_category(reverse):
            def src(a):
                return a[-1] if reverse else a[0]

            def tgt(a):
                return a[0] if reverse else a[-1]

            def compose(a, b):
                return labels[b + a[1:] if reverse else a + b[1:]]

            hom = {(x, y): {a for a in arrows if (src(a), tgt(a)) == (x, y)}
                   for x in ob for y in ob}

            def passes(f):
                for z in ob:
                    domain = hom[tgt(f), z]
                    if domain:
                        image = {compose(f, r) for r in domain}
                        if len(image) != len(domain) or image != hom[src(f), z]:
                            return False
                return True

            def transports(f, a):
                def solutions(z):
                    return [(b, h) for b in hom[tgt(f), z] for h in hom[tgt(a), z]
                            if compose(f, b) == compose(a, h)]

                cones = {z: solutions(z) for z in ob}
                return {h for v in ob for b, h in cones[v]
                        if all(len(hom[v, z]) == len(cones[z]) and
                               {(compose(b, d), compose(h, d)) for d in hom[v, z]}
                               == set(cones[z]) for z in ob)}

            return {f: [transports(f, a) for a in arrows if src(f) == src(a)]
                    for f in arrows if passes(f)}

        plus, minus = test_category(False), test_category(True)
        initial = plus.keys() & minus.keys()
        assert len(initial) == len({(f[0], f[-1]) for f in initial})

        def prune(current):
            return {f for f in current if all(c & current for c in plus[f]+minus[f])}

        fixed = initial
        while fixed != prune(fixed):
            fixed = prune(fixed)
        union = set()
        for extras in [()] + list(tr_nonempty(initial - ids)):
            trial = set(extras) | ids
            if prune(trial) == trial and all(labels[f + h[1:]] in trial
                                             for f in trial for h in trial if f[-1] == h[0]):
                union.update(trial)
                systems += 1
        assert union == fixed and ids <= fixed
        if rows == chain:
            assert fixed == arrows
        if rows == fork:
            assert fixed == ids
        checked += 1
    print(f"Yoneda: {checked} finite categories, {systems} systems")


def verify_gluing():
    mixed = laws = gates = ports = 0
    for q in range(2, 8):
        # A nonlocal diamond across two acyclic pieces.
        square = (frozenset({1, 2}), frozenset({3}), frozenset({3}), frozenset())
        parts = [{0, 1, 3}, {0, 2, 3}]
        rel = list(relation_pairs(square, q))
        assert len(rel) == 1
        assert all(not (set(rel[0][0]) | set(rel[0][1])) <= part for part in parts)
        p, r = rel[0]
        label = word_classes(square, q, 2)
        assert p != r and label[p] == label[r]
        # Two ordered squares each refine to both routes. Compare nerves
        # with the pinned prodsimplicial interval on the two middles.
        routes = {path for path in walks(square, 2, [0]) if path[-1] == 3}
        assert routes == {p, r}
        squares = list(permutations(routes))
        nerve = {(i,) for i in range(4)}
        nerve.update((i, 2+j) for i, order in enumerate(squares)
                     for j, path in enumerate(sorted(routes)) if path in order)
        assert tr_betti(nerve, True) == (1, 1)
        assert tr_betti(set(tr_boxes(square, 0, 3, 2, True))) == (1,)
        # A mixed shortcut through one port arc. The private return is long.
        paths = [(0, 1), (0, 2, 1), (3, 0), (3, 1),
                 (1,) + tuple(range(4, q+4)) + (3,)]
        graph, at = cl_graph(paths)
        a = {at[i] for i in (0, 1, 2)}
        b = set(range(len(graph))) - {at[2]}
        assert cl_girth_strong(graph) > q
        checks = precedence(graph, q, [a, b])
        assert bool(checks) == (q > 2)
        mixed += checks
        ports += 2

        # Two directed g-cycles sharing their gate 0. Add a source port in
        # the separator in the second run, with private incoming contacts
        # duplicated at the gate. Test all binary laws on the glued graphs.
        for extra in (False, True):
            n = 2*q + 1 + int(extra)
            rows = [set() for _ in range(n)]
            private = [list(range(1, q+1)), list(range(q+1, 2*q+1))]
            sep = {0, n-1} if extra else {0}
            for branch in private:
                lap = [0] + branch + [0]
                for x, y in zip(lap, lap[1:]):
                    rows[x].add(y)
                if extra:
                    rows[branch[-1]].add(n-1)
            if extra:
                rows[n-1].add(0)
            assert cl_girth_strong(rows) == q+1
            parts = [sep | set(branch) for branch in private]
            assert all(any(set(p).union(r) <= part for part in parts)
                       for p, r in relation_pairs(rows, q))
            assert all(not row & sep or 0 in row for x, row in enumerate(rows) if x not in sep)
            assert not rows[0] & sep
            for w in product((0, 1), repeat=n):
                total = sum(w)
                score = [w[x] + q*sum(w[v] for v in row) for x, row in enumerate(rows)]
                assert min(score) <= total
                if min(score[x] for x in range(1, 2*q+1)) > total:
                    for branch in private:
                        assert q*w[branch[0]] <= sum(w[i] for i in branch)
                    assert score[0] <= total
                    gates += 1
                laws += 1
        # Acyclic two-port separators with both private sets hitting the gate.
        # Also force the witness at z with a positive weight at every vertex.
        for part_count in (2, 3):
            # z = 0, second separator vertex = 1. Half the private rows
            # hit only z, half hit both ports. Each full private piece is a DAG.
            branches = [[2+2*j, 3+2*j] for j in range(part_count)]
            rows = [set(), {0}] + [{0}, {0, 1}] * part_count
            for entries in product((0, 1, 2), repeat=len(rows)-1):
                w = (2*len(rows)+1,) + entries
                total = sum(w)
                scores = [w[i]+q*sum(w[t] for t in row) for i, row in enumerate(rows)]
                assert scores[0] <= total < min(scores[1:])
                for branch in branches:
                    small_total = w[0] + w[1] + sum(w[x] for x in branch)
                    assert w[0]+w[1] <= small_total
                    for x in branch:
                        folded = w[x] + q*(w[0]+w[1])
                        assert folded >= scores[x] > small_total
                gates += 1
                laws += 1
    assert gates and mixed
    print(f"gluing: {ports} port tests, {mixed} implied mixed comparisons, "
          f"{laws} integer laws, {gates} forced gate witnesses")



from itertools import combinations as tr_combinations
from math import comb as tr_comb


def tr_nonempty(values):
    values = tuple(sorted(values))
    for k in range(1, len(values) + 1):
        yield from tr_combinations(values, k)


def tr_boxes(graph, x, y, length, waits):
    """Product cells, including the pinned singleton coordinates."""
    rows = tuple(row.union({v}) if waits else row for v, row in enumerate(graph))
    backward = [{y}]
    for _ in range(length):
        backward.append({v for v, row in enumerate(rows) if row & backward[-1]})

    def extend(prefix, left):
        if left == 0:
            yield prefix
            return
        possible = backward[left - 1].copy()
        for v in prefix[-1]:
            possible.intersection_update(rows[v])
        for support in tr_nonempty(possible):
            yield from extend(prefix + (support,), left - 1)

    if x in backward[length]:
        yield from extend(((x,),), length)


def tr_faces(cell, simplex):
    if simplex:
        for i in range(len(cell)):
            yield cell[:i] + cell[i + 1:]
    else:
        for i, support in enumerate(cell):
            if len(support) > 1:
                for j in range(len(support)):
                    smaller = support[:j] + support[j + 1:]
                    yield cell[:i] + (smaller,) + cell[i + 1:]


def tr_betti(cells, simplex=False):
    """Ordinary F_2 cellular homology. Trailing zeros are omitted."""
    levels = {}
    for cell in cells:
        dim = len(cell) - 1 if simplex else sum(len(s) - 1 for s in cell)
        levels.setdefault(dim, []).append(cell)
    betti, previous = [], {}
    for dim in range(len(levels)):
        pivots = {}
        if dim:
            for cell in levels[dim]:
                column = 0
                for face in tr_faces(cell, simplex):
                    column ^= 1 << previous[face]
                while column:
                    high = column.bit_length() - 1
                    if high not in pivots:
                        pivots[high] = column
                        break
                    column ^= pivots[high]
            betti[-1] -= len(pivots)
        betti.append(len(levels[dim]) - len(pivots))
        previous = {cell: i for i, cell in enumerate(levels[dim])}
        assert len(previous) == len(levels[dim])
    while betti and not betti[-1]:
        betti.pop()
    return tuple(betti)


def tr_interval(q, d):
    n = q * d + 1
    return tuple(frozenset((v + s) % n for s in range(1, d + 1)) for v in range(n))


def tr_lift(box, n, d):
    lifted = [(0,)]
    for support in box[1:]:
        start = lifted[-1][0]
        values = tuple(sorted(start + (v - start) % n for v in support))
        assert min(values) >= max(lifted[-1])
        assert max(values) <= min(lifted[-1]) + d
        lifted.append(values)
    return tuple(lifted)


def tr_contraction(cells, length, d, total):
    """Test every image cell against the original complex at each raise."""
    maximum = tuple(min(i * d, total) for i in range(length + 1))
    current, changes = cells, 0
    for t in range(total):
        for i in range(length - 1, 0, -1):
            if maximum[i] <= t:
                continue
            image = set()
            for box in current:
                if t in box[i]:
                    union = tuple(sorted(set(box[i]) | {t + 1}))
                    assert box[:i] + (union,) + box[i + 1:] in cells
                    box = box[:i] + (tuple(a for a in union if a != t),) + box[i + 1:]
                    changes += 1
                assert box in cells
                image.add(box)
            current = image
    assert current == {tuple((a,) for a in maximum)}
    return changes


def tr_facet_data(graph, q):
    """Build the ranked return facets directly from shortest distances."""
    reverse = tuple(frozenset(u for u, row in enumerate(graph) if v in row)
                    for v in range(len(graph)))

    def distances(rows):
        dist = {0: 0}
        queue = [0]
        for v in queue:
            for u in rows[v]:
                if u not in dist:
                    queue.append(u)
                    dist[u] = dist[v] + 1
        return dist

    forward, back = distances(graph), distances(reverse)
    assert all(forward[v] + 1 >= q + 1 for v in reverse[0] if v in forward)
    paths = {()}
    for i in range(1, q + 1):
        layer = {v for v in forward if forward[v] == i and back.get(v) == q + 1 - i}
        paths = {p + (v,) for p in paths for v in graph[p[-1] if p else 0] & layer}
    return paths


def tr_first(graph, q, expected, return_betti=None):
    """Compare strict Hom, padded loops, the metric order and its Dowker nerve."""
    positive = set(tr_boxes(graph, 0, 0, q + 1, False))
    constant = ((0,),) * (q + 2)
    assert set(tr_boxes(graph, 0, 0, q + 1, True)) == positive | {constant}
    assert tr_betti(positive) == expected
    facets = tr_facet_data(graph, q)
    assert facets == {tuple(s[0] for s in box[1:-1]) for box in positive
                      if all(len(s) == 1 for s in box)}
    if return_betti is not None:
        faces = {f for facet in facets for f in tr_nonempty(facet)}
        assert tr_betti(faces, True) == return_betti
    # Either side of the incidence relation gives the same homotopy type.
    sides = [{}, {}]
    for facet in facets:
        for k in (0, 1):
            sides[k].setdefault(facet[k::2], set()).add(facet[1 - k::2])
    side = min(sides, key=lambda s: max(map(len, s.values()), default=0))
    nerve = {f for neighbors in set(map(frozenset, side.values())) for f in tr_nonempty(neighbors)}
    assert tr_betti(nerve, True) == expected
    return len(positive), len(nerve)


def tr_module(q, t):
    m = q + 1
    base = tr_interval(q, t)
    return tuple(frozenset({m * i + (a + 1) % m} |
                           {m * j + b for j in row for b in range(m)})
                 for i, row in enumerate(base) for a in range(m))


def tr_incidence(q, facets):
    n = 1 + max(v for face in facets for v in face)
    last = n + len(facets)
    rows = [set(range(1, n + 1))]
    rows.extend({1 + n + i for i, face in enumerate(facets) if v in face}
                for v in range(n))
    rows.extend([{last + 1 if q > 2 else 0}] * len(facets))
    rows.extend({j + 1 if j < last + q - 2 else 0} for j in range(last + 1, last + q - 1))
    return tuple(map(frozenset, rows))


def verify_traces():
    endpoints = box_count = orbits = raises = 0
    for q, d, bound in ((2, 1, 7), (2, 2, 7), (2, 3, 5), (3, 2, 6),
                        (4, 3, 5), (5, 2, 6), (6, 1, 8)):
        graph = tr_interval(q, d)
        n = len(graph)
        for length in range(bound + 1):
            for h in range(n):
                groups = {}
                boxes = list(tr_boxes(graph, 0, h, length, True))
                for box in boxes:
                    lifted = tr_lift(box, n, d)
                    groups.setdefault(lifted[-1][0], set()).add(lifted)
                assert set(groups) == set(range(h, length * d + 1, n))
                assert len(boxes) == sum(map(len, groups.values()))
                assert tr_betti(boxes) == ((len(groups),) if groups else ())
                for total, cells in groups.items():
                    raises += tr_contraction(cells, length, d, total)
                endpoints += 1
                box_count += len(boxes)
                orbits += len(groups)
    print(f"trace intervals: {endpoints} endpoint/cutoffs, {box_count} cells, "
          f"{orbits} contractions, {raises} cell raises")
    first = positive = nerve = 0
    for q, d in ([(q, d) for q in range(2, 7) for d in (1, 2, 3)]
                 + [(2, 4), (3, 4), (4, 5)]):
        top = tr_comb(d - 1, q)
        b = (1,) + (0,) * (q - 2) + (top,) if top else (1,)
        p, s = tr_first(tr_interval(q, d), q, (1,), b)
        first, positive, nerve = first + 1, positive + p, nerve + s
    for q, t in ((2, 1), (2, 2), (3, 1)):
        m = q + 1
        top = sum(tr_comb(q, j) * tr_comb(t - 1, j) * m**j * (m - 1)**(q - j)
                  for j in range(q + 1))
        p, s = tr_first(tr_module(q, t), q, (2,), (2,) + (0,) * (q - 2) + (top,))
        first, positive, nerve = first + 1, positive + p, nerve + s
    examples = [
        ([(0,), (1,), (2,)], (3,)),
        ([(0, 1), (1, 2), (2, 3), (0, 3)], (1, 1)),
        (list(tr_combinations(range(4), 3)), (1, 0, 1)),
        ([(0, 1, 2), (0, 1, 3), (0, 2, 4), (0, 3, 5), (0, 4, 5),
          (1, 2, 5), (1, 3, 4), (1, 4, 5), (2, 3, 4), (2, 3, 5)], (1, 1, 1)),
    ]
    for facets, b in examples:
        assert tr_betti({f for a in facets for f in tr_nonempty(a)}, True) == b
        for q in range(2, 7):
            p, s = tr_first(tr_incidence(q, facets), q, b, (1,) if q > 2 else None)
            first, positive, nerve = first + 1, positive + p, nerve + s
    p, s = tr_first(tr_interval(7, 1), 5, (), ())
    assert p == s == 0
    print(f"first returns: {first + 1} cases, {positive} positive cells, "
          f"{nerve} Dowker faces, {len(examples) * 5} universality cases")



# Positive lifts, order certificates and cover obstructions.
def lf_windows(rows, successor, q):
    """Check all windows and the simultaneous integral dual certificate."""
    for root in rows:
        occupied = {root}
        x = root
        for _ in range(q):
            assert occupied.isdisjoint(rows[x])
            occupied.update(rows[x])
            x = successor[x]
    order = {}
    x = next(iter(rows))
    while x not in order:
        order[x] = len(order)
        x = successor[x]
    cycle = {y for y in order if order[y] >= order[x]}
    col = dict.fromkeys(rows, 0)
    for y in cycle:
        col[y] += 1
        for z in rows[y]:
            col[z] += q
    assert max(col.values()) <= len(cycle)
    if min(col.values()) == len(cycle):
        assert len(cycle) == len(rows)
        assert (len(cycle) - 1) % q == 0
        for y in cycle:
            z = y
            for _ in range(q):
                z = successor[z]
            assert set(rows[z]) == (set(rows[y]) | {y}) - {successor[y]}
    return len(rows)


def lf_cayley(q, heisenberg):
    """Lift every short word at the identity, then check every translated row."""
    from itertools import product
    g = q + 1
    m = g * g if heisenberg else g
    zero = (0, 0, 0)
    x, y, z = (1, 0, 0), (0, 1, 0), (0, 0, 1)
    s, t, h = (1, 1, 0), (1, 1, 1), (1, 1, g - 2)
    steps = (x, y, z, s, t) if heisenberg else (x, y, z, h)

    def mul(a, b):
        return (a[0] + b[0], a[1] + b[1],
                a[2] + b[2] + (a[0] * b[1] if heisenberg else 0))

    def red(a):
        return (a[0] % m, a[1] % m, a[2] % m)

    def key(a):
        return (a[0] + a[1], a[0], a[2]) if heisenberg else (1,)

    assert all(key(b) > ((0, 0, 0) if heisenberg else (0,)) for b in steps)
    assert red(mul(x, y)) == (t if heisenberg else s)
    assert red(mul(y, x)) == s
    assert red(mul(s, z)) == t
    layers = [(zero, ())]
    products, words = {}, 0
    for k in range(1, q + 1):
        layers = [(mul(a, b), word + (b,)) for a, word in layers for b in steps]
        for lift, word in layers:
            end = red(lift)
            assert end != zero
            words += 1
            if heisenberg:
                assert lift == end
                assert products.setdefault(end, lift) == lift
                assert key(lift) >= key(word[0])
                if k > 1:
                    assert key(lift) > key(word[0])
            else:
                assert k == 1 or end not in steps
                if k == 2:
                    assert products.setdefault(end, k) == k
    vertices = set(product(range(m), repeat=3))
    chosen = max(steps, key=key)
    rows = {u: tuple(red(mul(u, b)) for b in steps) for u in vertices}
    successor = {u: red(mul(u, chosen)) for u in vertices}
    assert all(len(set(row)) == len(steps) for row in rows.values())
    for i in range(len(steps)):
        assert {row[i] for row in rows.values()} == vertices
    if heisenberg:
        # Sum the three signed triangle boundaries as actual edge vectors.
        # (xy-t) - (yx-s) - (sz-t) = -z after translation.
        coeff = {}
        for a, b, c, sign in ((0, 1, 4, 1), (1, 0, 3, -1), (3, 2, 4, -1)):
            for u, row in rows.items():
                assert rows[row[a]][b] == row[c]
                for e, val in (((u, a), sign), ((row[a], b), sign), ((u, c), -sign)):
                    coeff[e] = coeff.get(e, 0) + val
        assert all(v == -(i == 2) for (u, i), v in coeff.items())
        assert len(coeff) == len(rows) * len(steps)
        # Flat diamonds carry each central lap to every translated origin.
        assert all(rows[row[2]][i] == rows[row[i]][2]
                   for row in rows.values() for i in range(len(steps)))
        unseen = set(rows)
        lap_count = 0
        while unseen:
            u = v = next(iter(unseen))
            for _ in range(m):
                unseen.remove(v)
                v = rows[v][2]
            assert v == u
            lap_count += 1
        assert lap_count == m*m
        assert key((0, 0, m)) < key((q, 0, 0))
    else:
        # Check the winding obstruction by translating the discrepancy chain.
        from collections import Counter
        total = Counter()
        for u, row in rows.items():
            for i in range(4):
                v = u
                for j in range(g):
                    v = rows[v][i]
                    assert (v == u) == (j + 1 == g)
                for j in range(4):
                    assert rows[row[i]][j] == rows[row[j]][i]
            v = u
            for i in (0, 1) + (2,) * (g - 2):
                total[v, i] += 1
                v = rows[v][i]
            total[u, 3] -= 1
            assert v == row[3]
        assert all(tuple(total[u, i] for i in range(4)) == (1, 1, g - 2, -1)
                   for u in vertices)
        assert q < g < 2 * q and (g - 1) % g != 0
    return words, lf_windows(rows, successor, q)


def lf_interval(rows, support, d):
    """Recognize the induced tight interval by common out-neighbor counts."""
    if not d:
        return len(support) == 1
    out = {u: set(rows[u]) & support for u in support}
    nxt = {}
    for u in support:
        if len(out[u]) != d:
            return False
        candidates = [v for v in out[u] if len(out[v] & out[u]) == d - 1]
        if len(candidates) != 1:
            return False
        nxt[u] = candidates[0]
    start = next(iter(out))
    cycle = [start]
    while nxt[cycle[-1]] not in cycle:
        cycle.append(nxt[cycle[-1]])
    if len(cycle) != len(out) or nxt[cycle[-1]] != start:
        return False
    return all(out[u] == {(cycle + cycle)[j] for j in range(i + 1, i + d + 1)}
               for i, u in enumerate(cycle))


def lf_laws(q, d, exterior):
    from itertools import product
    n = q * d + 1
    rows = {u: {(u + i) % n: (q + 1) * i for i in range(1, d + 1)}
            for u in range(n)}
    if exterior:
        rows[n] = {i: 1 + (q + 1) * i for i in range(d + 1)}
    assert q * max(max(row.values()) for row in rows.values()) <= (q + 1) * n
    for root in rows:
        current = {(root, 0)}
        distance = {}
        for _ in range(q):
            current = {(v, cost + a) for u, cost in current for v, a in rows[u].items()}
            for v, cost in current:
                assert v != root and distance.setdefault(v, cost) == cost
    successor = {u: max(rows[u], key=rows[u].get) for u in rows}
    windows = lf_windows(rows, successor, q)
    count = equal = 0
    for w in product(range(3), repeat=len(rows)):
        W = sum(w)
        score = min(w[u] + q * sum(w[v] for v in rows[u]) for u in rows)
        assert score <= W
        support = {u for u in rows if w[u]}
        k, rem = divmod(len(support) - 1, q)
        predicted = (W == 0 or
                     (rem == 0 and len({w[u] for u in support}) == 1
                      and lf_interval(rows, support, k)
                      and all(len(set(rows[u]) & support) > k
                              for u in rows if u not in support)))
        assert predicted == (score == W)
        count += 1
        equal += int(score == W and W > 0)
    return count, equal, windows


def tagged_labels(rows, q):
    # A free product of Z^2 with the free group on vertices.
    # Letters are signed vertex indices (shifted by 1), or voltage pairs.
    def reduce_word(labels):
        stack = []
        for x in labels:
            if isinstance(x, int):
                if stack and stack[-1] == -x:
                    stack.pop()
                else:
                    stack.append(x)
            else:
                if stack and isinstance(stack[-1], tuple):
                    z = stack.pop()
                    x = (x[0]+z[0], x[1]+z[1])
                if x != (0, 0):
                    stack.append(x)
        return tuple(stack)

    words = {(u, v): (-(u+1), a, v+1) for u in rows for v, a in rows[u].items()}
    alphabet = tuple(words.values())
    for a, b, c in product(alphabet, repeat=3):
        assert reduce_word(a+b+c)
    def translate(p):
        return reduce_word(z for e in zip(p, p[1:]) for z in words[e])
    graph = tuple(frozenset(rows[i]) for i in range(len(rows)))
    for p, r in relation_pairs(graph, q):
        assert translate(p) == translate(r)
    # First-arc comparisons have no cycle even on the opposing rims.
    first = {u: {v: set() for v in rows[u]} for u in rows}
    for p, r in relation_pairs(graph, q):
        if len(r) == 2:
            first[p[0]][p[1]].add(p[-1])
    successor = {}
    for u, order in first.items():
        remain = set(order)
        while remain:
            sinks = {v for v in remain if not order[v] & remain}
            assert sinks
            successor.setdefault(u, min(sinks))
            remain -= sinks
    lf_windows(rows, successor, q)


def lf_annulus(q):
    """Two opposite rims and a private return ear. Test both characters."""
    from collections import Counter
    m = 2 * q + 1
    rows = {u: {} for u in range(2 * m + q)}
    ear = [m] + list(range(2 * m, 2 * m + q)) + [0]
    for i in range(m):
        j = (i + 1) % m
        rows[i][j] = (1, 0)
        rows[m + j][m + i] = (-1, 0)
        rows[i][m + i] = (0, 0)
        rows[i][m + j] = (1, 0)
    for u, v in zip(ear, ear[1:]):
        rows[u][v] = (0, int(u == m))
    boundary, rims = Counter(), Counter()
    for i in range(m):
        j = (i + 1) % m
        rims[i, j] += 1
        rims[m + j, m + i] += 1
        for a, b, c in ((i, j, m + j), (i, m + j, m + i)):
            assert b in rows[a] and c in rows[b] and c in rows[a]
            boundary[a, b] += 1
            boundary[b, c] += 1
            boundary[a, c] -= 1
    assert {e: v for e, v in boundary.items() if v} == dict(rims)
    cycles = 0
    for root in rows:
        current, volt = {(root, 0, 0)}, {}
        for _ in range(q):
            current = {(v, a + c, b + d) for u, a, b in current
                       for v, (c, d) in rows[u].items()}
            for v, a, b in current:
                assert v != root and volt.setdefault(v, (a, b)) == (a, b)
        stack = [(root, {root}, 0, 0)]
        while stack:
            u, seen, a, b = stack.pop()
            for v, (c, d) in rows[u].items():
                if v == root:
                    assert len(seen) > q
                    assert b + d == 1 or (b + d == 0 and abs(a + c) == m)
                    cycles += 1
                elif v > root and v not in seen:
                    stack.append((v, seen | {v}, a + c, b + d))
    assert cycles == 2 + 2 * m
    # Test the old-block normal forms against the presentation. With no
    # ear an A-to-B word reduces at no extra length (use f_i v_{i+1} = e_i).
    tagged_labels(rows, q)
    old = tuple(frozenset(y for y in rows[x] if y < 2*m) for x in range(2*m))
    classes = word_classes(old, q, m+2, [0, m])
    def key(p):
        h = sum(rows[u][v][0] for u, v in zip(p, p[1:]))
        return p[0], p[-1], h
    same_partition((c, key(p)) for p, c in classes.items())
    return cycles


def verify_lifting():
    words = windows = laws = equal = cycles = 0
    for q in range(2, 7):
        for heisenberg in ((False, True) if q <= 5 else (False,)):
            a, b = lf_cayley(q, heisenberg)
            words += a
            windows += b
        cycles += lf_annulus(q)
        for d in range(1, 4):
            if q * d > 7:
                continue
            for exterior in (False, True):
                a, b, c = lf_laws(q, d, exterior)
                laws += a
                equal += b
                windows += c
    print(f"lifts: {words} short words, {windows} windows, {laws} laws, "
          f"{equal} nonzero equality laws, {cycles} annulus cycles")


def cl_graph(paths):
    """Give vertices integer names in first-occurrence order."""
    names = dict.fromkeys(v for path in paths for v in path)
    at = {v: i for i, v in enumerate(names)}
    rows = [set() for _ in at]
    for path in paths:
        for a, b in zip(path, path[1:]):
            rows[at[a]].add(at[b])
    return tuple(map(frozenset, rows)), at


def cl_girth_strong(graph):
    girth = len(graph) + 1
    for s in range(len(graph)):
        distances = {s: 0}
        todo = [s]
        for v in todo:
            for w in graph[v]:
                if w == s:
                    girth = min(girth, distances[v] + 1)
                if w not in distances:
                    distances[w] = distances[v] + 1
                    todo.append(w)
        assert len(todo) == len(graph)
    return girth


def cl_is_prime(graph):
    # Every module containing a pair must include each vertex separating it.
    n = len(graph)
    outgoing = [sum(1 << v for v in row) for row in graph]
    incoming = [0] * n
    for u, row in enumerate(graph):
        for v in row:
            incoming[v] |= 1 << u
    all_bits = (1 << n) - 1
    for a in range(n):
        # Once (a,b) forces everything, any set containing the pair does.
        proven = 0
        for b in range(a + 1, n):
            todo = 1 << b
            hull = todo | (1 << a)
            while todo and not hull & proven and hull != all_bits:
                bit = todo & -todo
                v = bit.bit_length() - 1
                sep = (outgoing[a] ^ outgoing[v]) | (incoming[a] ^ incoming[v])
                todo = (todo ^ bit) | (sep & ~hull)
                hull |= sep
            if hull != all_bits and not hull & proven:
                return False
            proven |= 1 << b
    return True


def cl_flip_classes(graph, rank):
    """All paths, grouped by endpoints. Rank forces single-site flips."""
    from itertools import combinations
    assert all(rank[y] == rank[x] + 1
               for x, row in enumerate(graph) for y in row)
    buckets = {}
    todo = [(v,) for v in range(len(graph))]
    for p in todo:
        buckets.setdefault((p[0], p[-1]), []).append(p)
        todo.extend(p + (x,) for x in graph[p[-1]])
    census = [[0] * 7 for _ in range(max(rank) + 1)]
    label = {}
    for paths in buckets.values():
        row = census[len(paths[0]) - 1]
        row[0] += 1
        row[1] += len(paths)
        neighbors = {p: [] for p in paths}
        for p, r in combinations(paths, 2):
            if sum(x != y for x, y in zip(p, r)) == 1:
                row[6] += 1
                neighbors[p].append(r)
                neighbors[r].append(p)
        for p in paths:
            if p in label:
                continue
            row[2] += 1
            label[p] = p
            queue = [p]
            for r in queue:
                for s in neighbors[r]:
                    if s not in label:
                        queue.append(s)
                        label[s] = p
    failures = [0, 0]
    for paths in buckets.values():
        row = census[len(paths[0]) - 1]
        for p, r in combinations(paths, 2):
            if label[p] != label[r]:
                continue
            row[3] += 1
            if p[1] == r[1]:
                row[4] += 1
                failures[0] += label[p[1:]] != label[r[1:]]
            if p[-2] == r[-2]:
                row[5] += 1
                failures[1] += label[p[:-1]] != label[r[:-1]]
    return label, tuple(map(tuple, census)), failures


def cl_malcev():
    left = {a: ('U', a+'1', a+'2', 'V') for a in 'abcd'}
    right = {x: ('V', x+'1', x+'2', 'W') for x in 'xyuv'}
    relations = ('abxy', 'abuv', 'cdxy')
    paths = list(left.values()) + list(right.values())
    for j, (a, b, x, y) in enumerate(relations):
        p, h, k, r = (letter + str(j) for letter in 'phkr')
        paths.extend([(a+'1', p, h, r, x+'2'), (b+'1', p, k, r, y+'2'),
                      (a+'2', h, x+'1'), (b+'2', k, y+'1')])
    graph, at = cl_graph(paths)
    rank = [None] * len(graph)
    for path in paths:
        start = path[0]
        level = {'U': 0, 'V': 3}[start] if len(start) == 1 else int(start[1])
        for i, v in enumerate(path, level):
            assert rank[at[v]] in (None, i)
            rank[at[v]] = i
    label, census, failures = cl_flip_classes(graph, rank)
    expected = ((31, 31, 31, 0, 0, 0, 0), (60, 60, 60, 0, 0, 0, 0),
                (77, 104, 77, 27, 0, 0, 27), (58, 148, 76, 108, 36, 36, 72),
                (30, 174, 60, 288, 126, 126, 126),
                (8, 140, 32, 540, 252, 252, 144),
                (1, 70, 13, 570, 270, 270, 90))
    assert census == expected and failures == [0, 0]
    rep = {a+x: label[tuple(at[t] for t in left[a] + right[x][1:])]
           for a in left for x in right}
    matched = {frozenset((a+x, b+y)) for a, b, x, y in relations}
    assert all((rep[u] == rep[v]) == (u == v or frozenset((u, v)) in matched)
               for u in rep for v in rep)
    assert rep['cu'] != rep['dv']
    return paths, tuple(map(sum, zip(*census)))


def cl_positive_fork():
    paths = [('U', 'V', 'x1', 'x2', 'W'), ('U', 'V', 'y1', 'y2', 'W'),
             ('U', 'Y', 'x1'), ('Y', 'y1'), ('Y', 'z1', 'x2'), ('z1', 'y2')]
    graph, at = cl_graph(paths)
    rank = [{'U': 0, 'V': 1, 'Y': 1, 'W': 4}.get(v, 2 if v.endswith('1') else 3)
            for v in at]
    label, _, failures = cl_flip_classes(graph, rank)
    p, r = (tuple(at[v] for v in path) for path in paths[:2])
    assert failures[0] > 0 and label[p] == label[r] and label[p[1:]] != label[r[1:]]
    return paths


def cl_prime_example(q, m):
    t, y, p = m - 1, m, m + 1
    path = tuple(range(m)) + (0,)
    paths = [path, (y, p, 0), (t, p)] + [(i, y) for i in range(q - 2, m)]
    graph, at = cl_graph(paths)
    assert all(v == i for v, i in at.items())
    assert cl_girth_strong(graph) == q + 1 and cl_is_prime(graph)
    tree = {(i, i+1) for i in range(t)} | {(t, y), (y, p)}
    cyclic_presentation(graph, q, tree, (p, 0), 1)
    # A contextual rewrite certificate for R^2 = R. First expand the
    # second lap at t, contract the first lap into its following spoke,
    # then undo the two expansions of the final lap.
    lap = (t,) + tuple(range(m))
    word = lap + lap[1:]
    steps = 0

    def replace(pos, old, new):
        nonlocal word, steps
        assert word[pos:pos+len(old)] == old
        assert (old[0], old[-1]) == (new[0], new[-1])
        assert min(len(old), len(new)) == 2 and 3 <= max(len(old), len(new)) <= q + 1
        assert all(v in graph[u] for w in (old, new) for u, v in zip(w, w[1:]))
        word = word[:pos] + new + word[pos+len(old):]
        steps += 1

    replace(m, (t, 0), (t, p, 0))
    replace(m, (t, p), (t, y, p))
    for i in range(t - 1, q - 3, -1):
        replace(i + 1, (i, i + 1, y), (i, y))
    replace(0, (t,) + tuple(range(q - 1)) + (y,), (t, y))
    replace(0, (t, y, p), (t, p))
    replace(0, (t, p, 0), (t, 0))
    assert word == lap
    return steps


def verify_collapse():
    malcev, totals = cl_malcev()
    fork = cl_positive_fork()
    prime_count = rewrites = returns = 0
    for q in range(2, 10):
        for m in range(q + 1, 2*q + 4):
            rewrites += cl_prime_example(q, m)
            prime_count += 1
        for paths, span in ((malcev, 6), (fork, 4)):
            back = ('W',) + tuple(range(q)) + ('U',)
            graph, _ = cl_graph(paths + [back])
            assert cl_girth_strong(graph) == q + 1 + span
            returns += 1
    periods = [cl_torsion(q, k) for q in range(2, 6) for k in range(2, 5)]
    print('prime torsion cylinders and cyclic groups:', len(periods), 'local rewrites', sum(periods))
    print('Malcev totals', totals, 'positive fork OK, strong extensions', returns,
          'prime idempotents and trivial groups', prime_count, 'contextual rewrites', rewrites)


def cl_torsion(q, k):
    m, height = 2*q + 1, q + 1
    t, mod = m - 1, k*m
    y = m + height*mod

    def cell(r, j):
        return j % m if r == 0 else m + (r-1)*mod + j % mod

    voltage = [{} for _ in range(y + 1)]

    def edge(a, b, value):
        assert voltage[a].setdefault(b, value % mod) == value % mod

    for i in range(m):
        edge(i, (i+1) % m, 1)
    for r in range(1, height + 1):
        for j in range(mod):
            edge(cell(r-1, j), cell(r, j), 0)
            edge(cell(r, j), cell(r, j+1), 1)
        edge(t, cell(r, t), 0)
    for j in range(mod):
        edge(cell(height, j), y, t-j)
    edge(t, y, 0)
    edge(y, 0, 1)
    graph = tuple(map(frozenset, voltage))
    assert cl_girth_strong(graph) == min(m, height + 2)
    assert cl_is_prime(graph)
    tree = {(i, i+1) for i in range(t)} | {(t, y)}
    tree.update((cell(r-1, j), cell(r, j)) for r in range(1, height+1) for j in range(mod))
    cyclic_presentation(graph, q, tree, (t, 0), k, short_only=True)
    # Exhaustive induction over all source vertices and walk lengths at most q.
    # Reject any pair of parallel walks with incongruent voltage.
    for source in range(y + 1):
        value = {source: 0}
        current = {source}
        for _ in range(q):
            nxt = set()
            for u in current:
                for v, d in voltage[u].items():
                    nxt.add(v)
                    a = (value[u] + d) % mod
                    assert value.setdefault(v, a) == a
            current = nxt

    lap = [t] + list(range(m))
    residue = sum(voltage[a][b] for a, b in zip(lap, lap[1:])) % mod
    assert [i for i in range(1, k+1) if i*residue % mod == 0] == [k]
    word = [t] + lap[1:] * k + [y]
    steps = 0

    def change(pos, old, new):
        nonlocal steps
        assert word[pos:pos+len(old)] == old
        assert old[0] == new[0] and old[-1] == new[-1]
        assert len(old) in (2, 3) and len(new) in (2, 3)
        assert all(b in graph[a] for p in (old, new) for a, b in zip(p, p[1:]))
        word[pos:pos+len(old)] = new
        steps += 1

    for r in range(height, 0, -1):
        end = word[mod+1]
        change(mod, [t, end], [t, cell(r, t), end])
    for r in range(height):
        for i in reversed(range(mod)):
            j = t+i
            a, b = cell(r, j), cell(r+1, j+1)
            change(r+i, [a, cell(r, j+1), b], [a, cell(r+1, j), b])
    for i in reversed(range(mod)):
        a, b = cell(height, t+i), cell(height, t+i+1)
        change(height+i, [a, b, y], [a, y])
    for _ in range(height):
        change(0, word[:3], [t, word[2]])
    assert word == [t, y] and 0 in graph[t] and 0 in graph[y]
    return steps

if __name__ == "__main__":
    verify_presentations()
    verify_substitution()
    verify_traces()
    verify_covers()
    verify_lifting()
    verify_gluing()
    verify_yoneda()
    verify_collapse()
    verify_completions()
    print("PASS: all exact finite assertions")

