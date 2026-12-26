#!/usr/bin/env python3
"""Exact finite audits for Pure DATG 92. Run from the root with -B -W error.

The arguments of logarithms and rational Taylor coefficients are checked
algebraically. Roots used in comparisons are cleared by positive powers.
"""
import sys
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import comb, factorial as ki_fact, gcd, prod

if not __debug__:
    raise RuntimeError("Run with assertions enabled")
sys.dont_write_bytecode = True

# Sections 2-4. Logarithms are checked by their rational arguments,
# additive compensators separately, and roots of unity by exact filtering.


def ph_graph(q, size, tower):
    g = q + 1
    if not tower:
        n = q * size + 1
        return [{(x + s) % n: s for s in range(1, size + 1)} for x in range(n)]
    words = list(product(range(g), repeat=size))
    graph = [{} for _ in words]
    for x, a in enumerate(words):
        for y, b in enumerate(words):
            for i, (r, s) in enumerate(zip(a, b)):
                if r != s:
                    if (s - r) % g == 1:
                        graph[x][y] = size - i - 1
                    break
    return graph


def ph_holonomy(q, size, tower, graph):
    n, g = len(graph), q + 1
    poly = Counter()
    if tower:
        for h in range(size):
            b = g**h
            for delta in range(1 - b, b):
                factor = (b - abs(delta)) * g**(size - h - 1)
                poly[1 - b + delta] += (g - 1) * factor
                poly[1 + (g - 1) * b + delta] += factor
    else:
        for s in range(1, size + 1):
            poly[1 - s] += n - s
            poly[1 + n - s] += s
    poly[0] -= n - 1
    direct = Counter()
    tree_weights = [0] * (n - 1)
    for x, row in enumerate(graph):
        for y in row:
            if y == x + 1:
                continue
            step = 1 if x > y else -1
            direct[1 + step * abs(x - y)] += 1
            for i in range(min(x, y), max(x, y)):
                tree_weights[i] += step
    assert direct == poly and all(a == 1 for a in tree_weights)
    assert sum(j * count for j, count in direct.items()) == n * len(graph[0])
    assert sum(direct.values()) == n * len(graph[0]) - n + 1


def ph_spectral(q, size, tower, graph, native):
    # Use integer arc factors. The backward effective factor includes epsilon.
    n, g = len(graph), q + 1
    degree = len(graph[0])
    length = max(g + 2, 9)
    arcs = [[] for _ in graph]
    for x, row in enumerate(graph):
        for y, a in row.items():
            arcs[x].append((y, 1 if native else a + 2))
            if not native:
                arcs[y].append((x, a + 1))
    mass = sum(w for _, w in arcs[0])
    assert all(sum(w for _, w in row) == mass for row in arcs)
    # Trace of each power predicted by (4.2)-(4.3).
    traces = [0] * (length + 1)
    for h in range(size if tower else 1):
        mod = g if tower else n
        poly = Counter()
        if tower:
            poly[0] = sum(g**j * (1 if native else 2*j + 3) for j in range(h))
            poly[1] = g**h * (1 if native else h + 2)
            poly[-1] = 0 if native else g**h * (h + 1)
        else:
            for s in range(1, size + 1):
                poly[s] = 1 if native else s + 2
                if not native:
                    poly[-s] = s + 1
        vals = [1] + [0] * (mod - 1)
        for l in range(length + 1):
            if tower:
                traces[l] += g**(size - h - 1) * (g * vals[0] - sum(vals))
            else:
                traces[l] = n * vals[0]
            vals = [sum(a * vals[(i - j) % mod] for j, a in poly.items())
                    for i in range(mod)]
    if tower:
        traces = [t + mass**l for l, t in enumerate(traces)]
    closed, first = [1], [0]
    paths = [1] + [0] * (n - 1)
    paths_killed = paths[:]
    assert traces[0] == n
    for l in range(1, length + 1):
        cont, killed = [0] * n, [0] * n
        for x, row in enumerate(arcs):
            for y, w in row:
                cont[y] += paths[x] * w
                killed[y] += paths_killed[x] * w
        closed.append(cont[0])
        first.append(killed[0])
        killed[0] = 0
        paths, paths_killed = cont, killed
        assert sum(cont) == mass**l
        assert traces[l] == n * closed[l]
        assert closed[l] == sum(first[i] * closed[l - i] for i in range(1, l + 1))
    if native:
        assert not any(closed[1:g]) and closed[g] > 0
        if tower:
            short = 0
            for m in range(1, size + 1):
                short = g * short + (g**(m - 1))**g
        else:
            short, rem = divmod(n * comb(size + g - 2, g - 1), g)
            assert rem == 0
        assert n * closed[g] == g * short and mass == degree
    return closed


def ph_cycles(q, size, tower, graph):
    # Complete enumeration in the small cases, independent of inclusion-exclusion.
    n, g = len(graph), q + 1
    directed = Counter()
    signed = Counter()
    pairs = [{y: 1 for y in row} for row in graph]
    for x, row in enumerate(graph):
        for y in row:
            pairs[y][x] = -1

    def visit(root, x, seen, charge):
        for y, mark in pairs[x].items():
            net = charge + mark
            if y == root:
                l = len(seen)
                signed[l, net] += 1
                if net == l:
                    directed[l] += 1
            elif y > root and y not in seen:
                visit(root, y, seen | {y}, net)

    for root in range(n):
        visit(root, root, {root}, 0)
    assert sorted(directed) == list(range(g, n + 1))
    assert signed[2, 0] == n * len(graph[0])
    assert all(signed[l, -s] == a for (l, s), a in signed.items())
    # By vertex transitivity, sum rooted walks based at zero, then multiply by n.
    # Evaluate the signed polynomial at a base large enough to isolate coefficients.
    # A forward step contributes base and a reverse step 1, so exponent=(l+net)/2.
    base = n**(n + 1) + 1
    sums = [0] * (n + 1)
    for mask in range(1, 1 << n, 2):
        k = mask.bit_count()
        vec = [1] + [0] * (n - 1)
        for l in range(1, n + 1):
            nxt = [0] * n
            for x, v in enumerate(vec):
                if v:
                    for y, sign in pairs[x].items():
                        if (mask >> y) & 1:
                            nxt[y] += v * (base if sign == 1 else 1)
            vec = nxt
            if l >= k:
                sums[l] += (-1)**(l - k) * comb(n - k, l - k) * vec[0]
    for l in range(2, n + 1):
        assert n * sums[l] == l * sum(signed[l, 2 * a - l] * base**a
                                      for a in range(l + 1))
        assert directed[l] == signed[l, l]
        if not tower:
            words = 0
            for steps in product(range(1, size + 1), repeat=l):
                if sum(steps) % n:
                    continue
                partial = {sum(steps[:i]) % n for i in range(l)}
                words += len(partial) == l
            assert words * n == directed[l] * l
    # Enumerate all erasure stacks from one root and test the tilted eigenvector.
    z = F(3, 2)
    stacks = [(0,)]
    for stack in stacks:
        total = 0
        for y in graph[stack[-1]]:
            if y in stack:
                keep = stack.index(y) + 1
                l = len(stack) + 1 - keep
                assert g <= l <= n
                total += z**l * z**(keep - 1)
            else:
                stacks.append(stack + (y,))
                total += z**len(stack)
        assert total == len(graph[0]) * z * z**(len(stack) - 1)


def ph_regulator(q):
    graph = ph_graph(q, 2, False)
    n = len(graph)
    rates = {(x, y): (x + 1) * s for x, row in enumerate(graph) for y, s in row.items()}
    alt = {(x, y): (x + 2) * (3 - s) for x, row in enumerate(graph) for y, s in row.items()}

    def law(offset):
        raw = [F(1, x + offset) for x in range(n)]
        return [v / sum(raw) for v in raw]

    pi, mu = law(1), law(2)
    eps = F(1, 8)
    flows = {(x, y): pi[x] * w for (x, y), w in rates.items()}
    active = sum(flows.values())
    reg = dict(rates)
    reg.update({(y, x): eps * f / pi[y] for (x, y), f in flows.items()})
    h = [F(x + 3, x + 1) for x in range(n)]
    beta = F(7, 3)
    gradient = F(1)
    for x in range(n):
        r = sum(rates[x, y] for y in graph[x])
        b = sum(alt[x, y] for y in graph[x])
        pot = beta + r - b
        row = (pot - r) * h[x]
        for y in graph[x]:
            z = F(alt[x, y], rates[x, y]) * h[x] / h[y]
            row += rates[x, y] * z * h[y]
            gradient *= (h[x] / h[y])**graph[x][y]
        assert row == beta * h[x]
        assert mu[x] * b == sum(mu[y] * alt[y, x] for y in range(n) if x in graph[y])
        assert pi[x] * r == sum(flows[y, x] for y in range(n) if x in graph[y])
        assert sum(w for (a, _), w in reg.items() if a == x) == (1 + eps) * r
        assert sum(pi[y] * w for (y, a), w in reg.items() if a == x) == pi[x] * (1 + eps) * r
        assert pi[x] * (mu[x] / pi[x]) == mu[x]   # Hatano-Sasa switch
    assert gradient == 1
    assert sum(pi[x] * w for (x, _), w in reg.items()) == (1 + eps) * active
    net = F(0)
    for (x, y), f in flows.items():
        rev = pi[y] * reg[y, x]
        assert f / rev == 1 / eps
        net += f - rev
        # GC similarity at theta=1/3 in both directions.
        assert f * F(1, 4) == rev * 2 and rev * 4 == f * F(1, 2)
        # The contracted saddle has rational positive flows also away from stationarity.
        p, m = 3 * f, rev / 3
        j = p - m
        assert (p + m)**2 == j*j + 4*f*rev and (p + m + j) / 2 == p
    assert net == (1 - eps) * active
    # Unbalanced raw mirror: solve stationarity exactly by elimination.
    raw = dict(rates)
    raw.update({(y, x): eps * w for (x, y), w in rates.items()})
    mat = [[F(raw.get((x, y), 0)) if x != y else
            -sum(F(raw.get((x, i), 0)) for i in range(n))
            for x in range(n)] + [F(0)] for y in range(n - 1)]
    mat.append([F(1)] * (n + 1))
    for j in range(n):
        p = next(i for i in range(j, n) if mat[i][j])
        mat[p], mat[j] = mat[j], mat[p]
        mat[j] = [a / mat[j][j] for a in mat[j]]
        for i in range(n):
            if i != j and mat[i][j]:
                mat[i] = [v - mat[i][j] * w for v, w in zip(mat[i], mat[j])]
    nu = [row[-1] for row in mat]
    assert min(nu) > 0 and sum(nu) == 1 and nu != pi
    for x in range(n):
        assert sum(nu[x] * raw.get((x, y), 0) - nu[y] * raw.get((y, x), 0)
                   for y in range(n)) == 0
        for y in graph[x]:
            assert nu[x] * raw[x, y] / (nu[y] * raw[y, x]) == nu[x] / (eps * nu[y])


def check_physics():
    samples = full = 0
    for q in range(2, 9):
        g = q + 1
        ph_regulator(q)
        for tower in (False, True):
            sizes = [m for m in range(1, 4) if g**m <= 81 and (m <= 2 or g**m <= 27)] if tower else range(1, 5)
            for size in sizes:
                graph = ph_graph(q, size, tower)
                n = len(graph)
                degree = len(graph[0])
                assert 1 + q * degree == n
                for x, row in enumerate(graph):
                    assert (x + 1) % n in row and len(row) == degree
                    assert all(x not in graph[y] for y in row)
                    assert sum(x in r for r in graph) == degree
                ph_holonomy(q, size, tower, graph)
                for native in (True, False):
                    ph_spectral(q, size, tower, graph, native)
                if n <= 9:
                    ph_cycles(q, size, tower, graph)
                    full += 1
                samples += 1
        for z in (F(2, 3), F(4, 3)):
            assert max(z - 1, 2*(z - 1)) == (z - 1 if z < 1 else 2*(z - 1))
    print("2-4  spectra, affinities and entropy |", samples, "models,", full,
          "complete signed-cycle and stack audits")


# Sections 5 and 6. All coefficients are rational Taylor coefficients.


def ki_solve(a, b):
    n = len(a)
    m = [[F(x) for x in row] + [F(v)] for row, v in zip(a, b)]
    for i in range(n):
        p = next(p for p in range(i, n) if m[p][i])
        m[i], m[p] = m[p], m[i]
        u = m[i][i]
        m[i] = [x/u for x in m[i]]
        for h in range(n):
            if h != i and m[h][i]:
                s = m[h][i]
                m[h] = [y-s*x for x, y in zip(m[i], m[h])]
    return [row[-1] for row in m]


def ki_cycles(f):
    left = dict(f)
    while left:
        path = [next(iter(left))[0]]
        while True:
            x = path[-1]
            y = next(v for u, v in left if u == x)
            if y in path:
                seg = path[path.index(y):] + [y]
                break
            path.append(y)
        cyc = list(zip(seg, seg[1:]))
        w = min(left[e] for e in cyc)
        for e in cyc:
            left[e] -= w
            if not left[e]:
                del left[e]
        yield cyc, w


def ki_bouquet(g):
    # Two disjoint strings after the root. Count arrivals at the root.
    for length in (g+1, 2*g+1):
        for p in (F(1, 2), F(1, g+1)):
            mix = [(g, p), (length, 1-p)]
            et = sum(l*w for l, w in mix)
            var = et + sum((l-et)**2*w for l, w in mix)
            j = 1/et
            # On each string the mean-time drops are one after the choice.
            grad, disc, erased, weighted = F(), F(), F(), F()
            for l, w in mix:
                drops = [et-l+1] + [F(1)]*(l-1)
                grad += w*sum(a*a for a in drops)
                disc += w*(et-l)**2
                erased += w/l
                weighted += w*sum((a-et/l)**2 for a in drops)
            assert grad == var == et + disc
            assert var == et**2*erased + weighted and erased >= F(1, length)
            assert var/et**2 >= 1/et
            assert j**3 * grad >= j**2 + sum(j*w*(1-j*l)**2/l for l, w in mix)
            if length == g+1 and p == F(1, 2):
                assert et == g+F(1, 2) and var == g+F(3, 4)
                assert et**2-g*var == F(g+1, 4) > 0
    # Private root in the long loop, unit rate per arc, geometric detours.
    length = g*g
    et = length-1 + g-1 + 2*F(1, 2)
    var = length-1 + g-1 + 2*F(1, 4) + 2*(g-F(1, 2))**2
    assert var == length + 2*g*g-g-1
    assert et**2-g*var == (g-1)*(g**3-1) > 0
    assert var/et**2 >= F(1, length)
    # Constant-rate tour of length g+1 violates 1/g and attains 1/(g+1).
    assert F(g+1, (g+1)**2) == F(1, g+1) < F(1, g)


def ki_moments(k, r, cell, c, b, target):
    # Compare a direct killed-generator calculation with a block exit law.
    u = [x for x in r if x != target]
    edges = [(x, y) for x, y in k if x in u]
    m = [[r[x]*(x == y)-k.get((x, y), 0) for y in u] for x in u]
    h = [{x: F(1) for x in r}]
    order = 4
    for d in range(1, order+1):
        rhs = [b[x]*h[d-1][x] + sum(k[x, y]*c[x, y]**s*h[d-s][y]/ki_fact(s)
               for z, y in edges if z == x for s in range(1, d+1)) for x in u]
        h.append(dict(zip(u, ki_solve(m, rhs))))
        h[-1][target] = F()
    # Each cell here has internal paths of at most one step. Form
    # R = (I + W_internal) W_external, including absorbing destinations.
    w = {(x, y): [sum(k[x, y]*c[x, y]**s*b[x]**(d-s) /
                     (ki_fact(s)*r[x]**(1+d-s)) for s in range(d+1))
                   for d in range(order+1)] for x, y in edges}
    R = {}
    for x, y in edges:
        if cell[x] != cell[y] or y == target:
            R[x, y] = w[x, y][:]
    for x, y in edges:
        if cell[x] == cell[y] and y != target:
            for z, v in edges:
                if z == y:
                    assert cell[v] != cell[y] or v == target
                    coeff = R.setdefault((x, v), [F()]*(order+1))
                    for d in range(order+1):
                        coeff[d] += sum(w[x, y][s]*w[y, v][d-s] for s in range(d+1))
    for x in u:
        for d in range(order+1):
            assert h[d][x] == sum(R[z, y][s]*h[d-s][y]
                       for z, y in R if z == x for s in range(d+1))
    # Cumulants by log series, checked against the derivative of exp.
    a = [v[u[0]] for v in h]
    power = [F(1)] + [F()]*order
    log = [F()]*(order+1)
    for p in range(1, order+1):
        power = [sum((power[d-s]*a[s] for s in range(1, d+1)), F())
                 for d in range(order+1)]
        for d in range(1, order+1):
            log[d] += (-1)**(p-1)*power[d]/p
    for d in range(1, order+1):
        assert d*a[d] == sum(s*log[s]*a[d-s] for s in range(1, d+1))
    return log[1], 2*log[2]


def ki_substitution(g):
    # Two nontrivial fibers, one with disconnected underlying graph.
    cell = [0, 0, 1, 1] + list(range(2, g))
    V = range(len(cell))
    k = {(x, y): F(1+(3*x+2*y+x*y) % 7) for x in V for y in V
         if (cell[y]-cell[x]) % g == 1 or (x, y) == (0, 1)}
    r = {x: sum(k[x, y] for a, y in k if x == a) for x in V}
    lap = [[(x == y)*r[x]-k.get((x, y), 0) for y in V] for x in V]
    pi = ki_solve([list(row) for row in zip(*lap)][1:]+[[1]*len(cell)],
                  [0]*(len(cell)-1)+[1])
    assert min(pi) > 0 and sum(pi) == 1
    f = {(x, y): pi[x]*k[x, y] for x, y in k}
    A = sum(f.values())
    B = sum(pi[x]/r[x] for x in V)
    assert A*B > 1
    for t in (F(1, 3), F(4)):
        s = sum(pi[x]/(1+t*r[x]) for x in V)
        opt = [1/((1+t*r[x])*s) for x in V]
        info = sum(pi[x]*((1-opt[x])**2 + t*r[x]*opt[x]**2) for x in V)
        assert info == 1/s-1 and 1/A < t/info < B
    # Internal imbalance is exactly the incoming external defect.
    for x in V:
        net = lambda subset: sum(f[e]*((e[0] == x)-(e[1] == x)) for e in subset)
        internal = [(a, b) for a, b in k if cell[a] == cell[b]]
        assert net(internal) == -net(set(k)-set(internal))
        assert pi[x]*r[x] - sum(f[e] for e in internal if e[1] == x) == sum(
            f[a, b] for a, b in k if b == x and cell[a] != cell[b])
    assert net(k) == 0 and internal == [(0, 1)]
    blocks = [[e for e in k if cell[e[0]] == i and cell[e[1]] == (i+1) % g]
              for i in range(g)]
    assert len(set(sum(f[e] for e in block) for block in blocks)) == 1
    assert A == f[0, 1] + sum(sum(pi[a]*k[a, b] for a, b in block) for block in blocks)
    # Formal log equality in (6.2) at uniform occupation and flow f.
    # Check each log argument by multiplication and its exact coefficient.
    mu = F(1, len(cell))
    for block in blocks:
        Fij = sum(f[e] for e in block)
        ref = sum(mu*k[e] for e in block)
        assert Fij > 0 and ref > 0
        assert sum(mu*k[e]-f[e] for e in block) == ref-Fij
        for e in block:
            qp, pp = f[e]/Fij, mu*k[e]/ref
            assert Fij*qp == f[e] and Fij/ref*qp/pp == f[e]/(mu*k[e])
    mass = 2*mu
    assert f[0, 1]/(mu*k[0, 1]) == (f[0, 1]/mass)/(mu/mass*k[0, 1])
    # The forest 0->1 contracts the only internal edge. Every other
    # component is a singleton. Lift a basis on the contracted graph.
    anchors = [cell.index(i) for i in range(g)]
    base = [(anchors[i], anchors[(i+1) % g]) for i in range(g)]
    tree = base[:-1]+[(0, 1), (0, 3)]
    chords = [e for e in k if e not in tree]
    assert len(chords) == len(k)-len(cell)+1
    inc = [[(a == x)-(b == x) for a, b in tree] for x in list(V)[1:]]
    for a, b in chords:
        z = dict(zip(tree, ki_solve(inc, [(b == x)-(a == x) for x in list(V)[1:]])))
        z[a, b] = F(1)
        assert all(sum(v*((i == x)-(h == x)) for (i, h), v in z.items()) == 0 for x in V)
        lifts = [sum(z.get(e, 0) for e in block) for block in blocks]
        assert len(set(lifts)) == 1
        for e in base:
            z[e] = z.get(e, 0)-lifts[0]
        assert all(sum(z.get(e, 0) for e in block) == 0 for block in blocks)
        assert all(v == 0 for v in z.values()) == ((a, b) == base[-1])
    decomposition = list(ki_cycles(f))
    assert all(len(cy) >= g for cy, w in decomposition)
    assert all(sum(w for cy, w in decomposition if e in cy) == f[e] for e in k)
    marks = {(x, y): F((2*x+y) % 5-1) for x, y in k}
    for c in (marks, {(x, y): 1/r[x] for x, y in k}):
        j = sum(f[e]*c[e] for e in k)
        rhs = [sum(k[e]*c[e] for e in k if e[0] == x)-j for x in V]
        h = ki_solve(lap[:-1]+[pi], rhs[:-1]+[0])
        d = {(x, y): c[x, y]+h[y]-h[x] for x, y in k}
        err = {(x, y): d[x, y]-j/r[x] for x, y in k}
        assert all(sum(k[e]*err[e] for e in k if e[0] == x) == 0 for x in V)
        D = sum(f[e]*d[e]**2 for e in k)
        defect, lower = F(), F()
        for cy, w in decomposition:
            mean = sum(c[x, y]-j/r[x] for x, y in cy)/len(cy)
            defect += w*(len(cy)*mean**2 + sum((err[e]-mean)**2 for e in cy))
            lower += w*sum(c[e] for e in cy)**2/len(cy)
        assert D == B*j*j + defect and D >= lower >= j*j/A
        if c != marks:
            assert j == 1 and D == B
    target = len(cell)-1
    b = {x: -sum(k[e]*marks[e] for e in k if e[0] == x) for x in V}
    comp = ki_moments(k, r, cell, marks, b, target)
    assert comp[0] == 0 and comp[1] > 0
    zeros = {e: F() for e in k}
    time = ki_moments(k, r, cell, zeros, {x: F(1) for x in V}, target)
    mixed = ki_moments(k, r, cell, marks, {x: 1+b[x] for x in V}, target)
    assert mixed[0] == time[0] > 0 and time[1] >= time[0]**2 / (len(cell)-1)


def check_kinetics():
    for q in range(2, 17):
        ki_bouquet(q+1)
    for q in range(2, 9):
        ki_substitution(q+1)
    print("5-6  uncertainty and passage | q=2..16, substitution cumulants to order 4 | q=2..8")


# Sections 1, 7 and 8. All averages here are over core blocks.


def sc_clock(q):
    # (7.3) in the score-time coordinate. Compare Taylor coefficients of
    # the expected elapsed time and the integrated drift correction.
    graph = ph_graph(q, 2, False)
    n = len(graph)
    w = [F(2*(x+1), n*(n+1)) for x in range(n)]
    a = [w[x] + q * sum(w[y] for y in graph[x]) for x in range(n)]
    rates = [{y: F(x+y+2, x+1) for y in row} for x, row in enumerate(graph)]

    def Q(h):
        return [sum(k*(h[y]-h[x]) for y, k in row.items())/a[x]
                for x, row in enumerate(rates)]

    h = [1/u for u in a]
    assert max(h) == 1/min(a) and sum(a) == n
    # d/db E T_b = exp(bQ) h. The correction is the double integral
    # of exp(bQ)Qh. Use independent recurrences for the two integrands.
    term = h[:]
    drift = [sum(rates[x][y]*(h[y]-h[x])/a[x] for y in graph[x])
             for x in range(n)]
    assert any(drift)
    for j in range(1, 7):
        term = [v/j for v in Q(term)]
        assert [v/(j+1) for v in term] == [v/(j*(j+1)) for v in drift]
        drift = [v/j for v in Q(drift)]
    # Direct inverses for the two positive score laws.
    M = [[int(i == j)+q*int(j in row) for j in range(n)]
         for i, row in enumerate(graph)]
    for mat in (M, list(zip(*M))):
        assert ki_solve(mat, [1]*n) == [F(1, n)]*n
    # Fixed density on a directed tour, with unequal exposures.
    # Set b_i to rational successive ratios divided by n. Geometric
    # balancing gives exactly 1/n per edge. Quadratic balancing is harmonic.
    b = [F(i+1, n*((i+1) % n + 1)) for i in range(n)]
    G = F(1, n)
    H = F(n, 1)/sum(1/x for x in b)
    assert prod(G/x for x in b) == 1
    assert sum(H/x-1 for x in b) == 0
    assert sum(x*(H/x)**2 for x in b) == n*H
    assert sum((H-x)**2/x for x in b) == sum(b)-n*H
    assert sum(x*(1/(n*x))**2 for x in b) == 1/(n*H)
    assert 0 < n*H < n*G < sum(b)


def sc_prices(q, s, L, family):
    g = q+1
    assert s >= g and L >= g*g and s % q == L % q == 1
    B = L*L*s
    n = [s, L*s] + [B]*(g-2)
    nxt = n[1:] + n[:1]
    d = [(x-1)//q for x in n]
    a = [u+v for u, v in zip(d, nxt)]
    N = sum(n)
    avg = lambda vals: F(sum(vals), g)
    D = avg(d)
    H = 1/avg(1/F(x) for x in n)
    # No irrational root is evaluated. Compare G^g and exact powers.
    Gg = prod(n)
    assert Gg == s**g * L**(2*g-3)
    assert H < g*s and (g*s)**g < Gg < B**g
    assert avg(a) == g*D+1
    common = 2*g*(D+g*s)
    assert common.denominator == 1
    if family == "E":
        h = [int(common)-x for x in a]
        assert max(a) <= B+d[1]+(g-3)*d[-1]
        assert min(h) >= 2*d[0]+d[1]+2*g*g*s-1
    else:
        h = [4*g*g*B] + a[1:]
    R = [u+v for u, v in zip(a, h)]
    Rbar = avg(R)
    assert min(h) >= 3
    count = N + sum(x*(y+q) for x, y in zip(n, h))
    p = [F(1, g*x) for x in n]
    assert sum(x*y for x, y in zip(n, p)) == 1 and min(p) == F(1, g*B)
    # Complete table of interval, join and private-ring incidences.
    # Each old node occupies one ring. Index runs have lengths h-1, 1, q.
    edges = old_in = neg = 0
    for i in range(g):
        assert q*d[i]+1 == n[i] and 2*d[i] < n[i]
        assert p[i]*(1+q*d[i]) + q*nxt[i]*p[(i+1)%g] == 1
        assert p[i]*(1+q*d[i]) + q*n[i-1]*p[i-1] == 1
        assert n[i] >= 3 and q*2*p[i] < 1
        assert h[i]+q >= g
        edges += n[i]*R[i]
        old_in += n[i]*a[i]
        neg += n[i]*(h[i]-1)
        # First site has two old parents, interior entrance sites one.
        types = [(1, 1, 2), (2, h[i]-2, 1), (h[i], 1, 0)]
        types += [(h[i]+j, 1, 0) for j in range(1, q+1)]
        assert sum(length for _, length, _ in types) == h[i]+q
        assert sum(length*parents for _, length, parents in types) == h[i]
        assert {parents+1 for _, _, parents in types} == {1, 2, 3}
        for j, mult, parents in types:
            advance = min(g, 2+max(0, j-h[i]))
            blocks = [(i+step) % g for step in range(1, advance+1)]
            to_old = sum(n[t] for t in blocks)
            assert to_old+1 > parents+1
            assert q*sum(n[t]*p[t] for t in blocks) >= F(2*q, g) > 1
            assert q*parents*p[i] < 1 and mult > 0
            edges += n[i]*mult*(1+to_old)
            old_in += n[i]*mult*to_old
        assert to_old == N
        # Maximal forward progress from an entry, including a wrap.
        for k in range(q+1):
            for start in (1, h[i]-1):
                j = (start+k-1) % (h[i]+q) + 1
                assert min(g, 2+max(0, j-h[i])) <= k+2
    assert edges == old_in + sum(n[i]*(2*h[i]+q) for i in range(g))
    assert neg > N and count > N
    # Exponential balance factors (G/n_{i+1})^g multiply to one.
    powers = [F(Gg, x**g) for x in nxt]
    assert prod(powers) == 1
    assert all(x**g*v == Gg for x, v in zip(nxt, powers))
    # K: balance using the exact potential; check Fisher norm and mean.
    exposure = [F(x, r) for x, r in zip(nxt, R)]
    internal = avg(F(x, r) for x, r in zip(d, R))
    cross = 1/avg(1/x for x in exposure)
    corr = [cross/x for x in exposure]
    assert sum(corr) == g and min(corr) > 0
    assert all(x*z == cross for x, z in zip(exposure, corr))
    K = internal+cross
    assert internal+avg(x*z*z for x, z in zip(exposure, corr)) == K
    assert avg(F(h[i], R[i])+exposure[i]*(corr[i]-1)**2 for i in range(g)) == 1-K
    assert (internal+avg(x*z*z for x, z in zip(exposure, corr)))/K**2 == 1/K
    threshold = F(1, 2*g)
    rhs = threshold*Rbar-D
    assert rhs > 0 and Gg != rhs**g and K != threshold
    assert (Gg > rhs**g) == (family == "E")
    assert (K > threshold) == (family == "K")
    if family == "E":
        assert rhs == g*s and K == (D+H)/common and common > 2*avg(a)
    else:
        assert Rbar > 4*g*B and d[-2]*d[-1] > B*s
        assert (L*s-1)*(B-1) > q*q*B*s
        assert F(d[-2], a[-2])+F(d[-1], a[-1]) > 1
    # HJB entropy obstruction via products, with no logarithm rounding.
    assert prod(R) > 2**g*prod(a) and F(q, q-1) <= 2
    # Controls for capacities, clopen denominators and the Martin norm.
    t = F(1, 100*g*B)
    assert t/(1-t)**2 < 2*t and (1-t)/(1+2*t) >= 1-4*t
    assert 5*t < min(p)
    assert p[0] == L*p[1] and p[1] == L*p[2]
    assert 3 < L and 2*L < 2**(L-1)
    # The completed-passage experiment at K, with a possible zero
    # payment on rejected exits. The two compensated terms cancel by row.
    losses = []
    for i in range(g):
        v = (d[i]+nxt[i]*corr[i])/(R[i]*K)
        zz = (d[i]+nxt[i]*corr[i]**2)/(R[i]*K*K)
        losses.append((v, zz-2*v+2, zz-2*v*v+2*v*v))
    assert [avg(col) for col in zip(*losses)] == [1, 1/K, 1/K]
    # Construct actual rejecting potentials for the opposite criterion.
    if family == "E":
        u = [F()]
        for delta in corr[:-1]:
            u.append(u[-1]+delta-1)
        wall = min(u)-1
        potential = lambda i: F(1, R[i])*(d[i]+nxt[i]*(1+u[(i+1)%g]-u[i])**2)
        values = [potential(i)-threshold for i in range(g)]
        assert avg(values) == K-threshold
        upper = (2+max(u)-min(u))**2
    else:
        values = [a[i]+F(h[i], 8*g)-threshold*R[i] for i in range(g)]
        upper = 1+8*g*N
    assert avg(values) < 0
    cycle = [[int(i == j)+q*int((i+1) % g == j) for j in range(g)]
             for i in range(g)]
    z = ki_solve(cycle, values)
    assert sum(z) == avg(values)
    C = 1+g*max(map(abs, z))+(upper+(q+1)*sum(map(abs, z)))/(F(2*q, g)-1)
    mass = [x+C/g for x in z]
    assert min(mass) > 0
    for i in range(g):
        assert values[i]+sum(mass)-mass[i]-q*mass[(i+1)%g] == avg(values) < 0
        load, raw, variance = F(), 1, F(1)
        for j in range(1, g+1):
            v = (i+j) % g
            load += q*mass[v]
            raw += n[v]
            if family == "E":
                variance += n[v]*(1+u[v]-wall)**2
                Gx = variance/raw
            else:
                Gx = 1+8*g*(raw-1)
            if j >= 2:
                assert Gx <= upper and Gx+sum(mass)-load < 0
    return n, d, h, count


def sc_expand(q, cells, steps, entrances, order):
    """Independent expansion with bit sets of core neighbors, one record per ring site."""
    g = q+1
    N = sum(cells)
    offsets = [sum(cells[:i]) for i in range(g)]
    mask = [((1 << n)-1) << j for n, j in zip(cells, offsets)]
    full = (1 << N)-1
    assert sum(mask) == full
    old, parent, target, follow, private, groups = [], [], [], [], [], []
    for i, (size, d, h, begin) in enumerate(zip(cells, steps, entrances, offsets)):
        # Every single core position and every ring position is represented.
        for j in range(size):
            x = begin+j
            edges = mask[(i+1) % g]
            for l in range(1, d+1):
                edges |= 1 << (begin+(j+l) % size)
            old.append(edges)
            groups.append(i)
            start = len(parent)
            private.append(start)
            for a in range(1, h+q+1):
                incoming = 1 << x if a < h else 0
                if a == 1:
                    incoming |= 1 << (begin+(j-1) % size)
                parent.append(incoming)
                heads = mask[(i+1) % g] | mask[(i+2) % g]
                for k in range(h+1, a+1):
                    heads |= mask[(i+2+k-h) % g]
                target.append(heads)
                follow.append(start+a % (h+q))
            assert parent[start+1] == 1 << x and parent[start].bit_count() == 2
            assert target[start] != target[-1] == full
            assert follow[-1] == start
    assert len(old) == N and N+len(parent) == order
    assert min(x.bit_count() for x in target) >= 2*min(cells)
    assert max(x.bit_count() for x in parent) < min(cells)
    assert all(not (p & a) for p, a in zip(parent, target))
    assert all(parent[j] and not parent[j-1] for j in private)
    # Incoming masks, short closed paths in the core and primeness witnesses.
    incoming = [0]*N
    for x, row in enumerate(old):
        assert not (row >> x) & 1
        for y in range(N):
            if row >> y & 1:
                incoming[y] |= 1 << x
    assert all((incoming[x] & old[x]) == 0 for x in range(N))
    for x in range(N):
        i = groups[x]
        assert old[x] & mask[(i+1) % g] == mask[(i+1) % g]
        assert old[x] & mask[i-1] == 0
        assert (incoming[x] & mask[i-1]) == mask[i-1]
        # A cycle involving a ring needs at least one more step after entry
        # and return, unless the starting parent itself is hit (excluded above).
        seen = 1 << x
        layer = seen
        for _ in range(q):
            out = 0
            while layer:
                bit = layer & -layer
                out |= old[bit.bit_length()-1]
                layer -= bit
            assert not (out >> x) & 1
            layer = out
            seen |= layer
        assert seen == full
    # Cache only the repeated core masks, rather than a vertex-square table.
    def units(bits):
        return sum(F((a & bits).bit_count(), n) for a, n in zip(mask, cells))
    assert all(q*units(a) > g for a in set(target))
    assert all(q*units(a) < g for a in set(parent))
    assert all(F(1, cells[groups[x]])+q*units(row) == g
               for rows in (old, incoming) for x, row in enumerate(rows))
    assert len(set(follow)) == len(parent)
    assert min(a.bit_count() for a in parent) == 0
    return order


def sc_electrodes():
    # Check every assignment of four differently weighted leaves to the
    # three types in (8.6), allowing any of these four leaves to be empty.
    t = F(1, 900)
    cases = 0
    for types in product(range(4), repeat=4):
        shares = [t**(i+1) for i in range(len(types))]
        mass = [sum((w for w, k in zip(shares, types) if k == j), F())
                for j in range(4)]
        _, a, b, c = mass
        if not (c or a*b):
            continue
        total = a+b+c
        # Count successes of each first mark by conditioning on the next word.
        scores = []
        for i, kind in enumerate(types):
            wins = sum((w for j, w in enumerate(shares) if types[j] and
                        (kind == 3 or (kind == 1 and types[j] == 2))), F())
            scores.append(shares[i]*wins/total)
        assert sum(scores) == c+a*b/total
        assert max(scores) >= (1-4*t)*sum(scores)
        cases += 1
    # Check the normalization margin after symbolic cancellation of n!,
    # n and D_0 in the cofactor perturbation estimate.
    assert 2*2*t/10 < t
    return cases


def check_game():
    total = expanded = 0
    for q in range(2, 17):
        g = q+1
        sc_clock(q)
        for j in (1, 2):
            cap = g+j
            factorial = ki_fact(cap)
            s_list = (1+q*j, 1+q*factorial*j)
            for s in s_list:
                L = g*g + (j-1)*q
                if s == s_list[-1]:
                    assert gcd(s, factorial) == 1
                    assert all(gcd(s, i) == 1 for i in range(2, cap+1))
                for family in ("E", "K"):
                    args = sc_prices(q, s, L, family)
                    total += 1
                    if args[-1] <= 100000:
                        expanded += sc_expand(q, *args)
    assert expanded > 0
    words = sc_electrodes()
    print("7-8  stopped score, optimal flows, both separations |", total,
          "block audits,", expanded, "individually expanded vertices,", words,
          "eligible electrode patterns")

# Section 9. Enumerate first-return paths, then reconstruct both full laws.
def bl_case(q, d, nchoice, m, overlap):
    N, L, r = nchoice, q + 1, q - 2
    B = list(range(N))
    v, w, t, u = range(N, N + 4)
    Y = list(range(N + 4, N + q + 3))
    x = Y[-1]
    n = len(B) + q + 3 + (N - 1) * (d - 1)
    R = list(range(x + 1, n))
    assert 1 <= m <= N // 3 and 0 <= overlap <= d - 1
    # Row 0 is the distinguished row. With m = 1 and 2 the other
    # normalized rows agree even when row 0 switches all its private heads.
    H = {1} if m == 1 else set(range(m))
    E = {x: B, t: [Y[0], u], u: [Y[0]], v: [t], w: [t]}
    E.update({a: [b] for a, b in zip(Y, Y[1:])})
    E.update({a: [Y[0]] for a in R})
    for i in B:
        start = (i - 1) * (d - 1) if i else d - 1 - overlap
        E[i] = [v if i in H else w] + R[start:start + d - 1]
    assert set(E) == set(range(n))
    incoming = [[] for _ in E]
    deg = [len(E[i]) for i in range(n)]
    for i, heads in E.items():
        assert len(set(heads)) == deg[i] and i not in heads
        for j in heads:
            incoming[j].append(i)
            assert i not in E[j]
    assert sorted(map(len, incoming)) != sorted(deg)
    f = lambda a: (1 - a) / F(q)
    W, P = [F(0)] * n, [F(0)] * n
    a = F(0)
    for i in Y:
        a = W[i] = f(a)
    b = f(a)
    special = F(q - 1, q * q * m)
    a = special
    for i in reversed(Y):
        a = P[i] = f(a)
    P[u] = f(a)
    for i in B:
        if i in H:
            W[i], P[i] = b / m, special
        else:
            P[i] = F(1, q * (N - m))
    W[v], W[w], P[v] = f(b / m), F(1, q), F(1, q)
    W[t] = f(W[v])
    Z = sum(W[i] for i in Y) + b + F(2, q) + F(q - 1, q) * (1 - b / m) / q
    assert sum(P) == Z == sum(W) and min(W + P) >= 0
    for i in E:
        score = W[i] + q * sum(W[j] for j in E[i])
        load = P[i] + q * sum(P[j] for j in incoming[i])
        assert score >= 1 >= load and (not P[i] or score == 1) and (not W[i] or load == 1)
    # Exact joint polynomial by lap length and multiset of holding rates.
    signatures, counts, occupation = {}, [0, 0, 0], [F(0)] * n
    stack = [([x], F(1))]
    while stack:
        path, prob = stack.pop()
        i = path[-1]
        prob /= deg[i]
        for j in E[i]:
            if j == x:
                k = len(path) - L
                assert 0 <= k <= 2
                counts[k] += 1
                assert (path[2] in R, t in path and u not in path, u in path)[k]
                key = (k, tuple(sorted(deg[a] for a in path)))
                signatures[key] = signatures.get(key, 0) + prob
                for a in path:
                    occupation[a] += prob / deg[a]
            else:
                assert j not in path
                stack.append((path + [j], prob))
    assert counts == [N * (d - 1), N, N]
    expected = {}
    for k, pr in enumerate((F(d - 1, d), F(1, 2 * d), F(1, 2 * d))):
        if pr:
            rates = [N, d] + [1] * (r + 1) + ([], [2], [2, 1])[k]
            expected[k, tuple(sorted(rates))] = pr
    assert signatures == expected
    tau = F(1, N) + r + 1 + F(2, d)
    assert sum(occupation) == tau and min(occupation) > 0
    pi = [a / tau for a in occupation]
    activity = (L + F(3, 2 * d)) / tau
    assert sum(pi[i] * deg[i] for i in E) == activity
    assert sum(pi[i] / deg[i] for i in E) == (
        F(1, N*N) + r + 1 - F(1, d) + F(1, d*d) + F(7, 4*d)) / tau
    assert N * d * tau * pi[v] == m
    # Check lumpability before and after reverse regularization, coefficientwise.
    cell = {i: i for i in E}
    cell.update({i: -1 for i in B})
    cell.update({i: -2 for i in (v, w)})
    cell.update({i: -3 for i in R})
    quotient, hist = {}, {}
    for i in E:
        assert sum(pi[j] for j in incoming[i]) == deg[i] * pi[i]
        hist[deg[i]] = hist.get(deg[i], 0) + pi[i]
        out, rev = {}, {}
        for j in E[i]:
            out[cell[j]] = out.get(cell[j], 0) + 1
        for j in incoming[i]:
            rev[cell[j]] = rev.get(cell[j], 0) + pi[j] / pi[i]
        assert not set(out).intersection(rev)
        assert quotient.setdefault(cell[i], (out, rev)) == (out, rev)
    # Project a nonconstant antisymmetric mark on the regularized chain.
    flow, marked, post, mass = {}, {}, {}, {}
    for i in E:
        mass[cell[i]] = mass.get(cell[i], 0) + pi[i]
        for j in E[i]:
            for a, b, flux in ((i, j, pi[i]), (j, i, pi[i]/3)):
                key = (cell[a], cell[b])
                flow[key] = flow.get(key, 0) + flux
                marked[key] = marked.get(key, 0) + flux * (a*a - b*b + (1 if a > b else -1))
                post[key, b] = post.get((key, b), 0) + flux
    for (a, b), flux in flow.items():
        assert marked[a, b]/flux == -marked[b, a]/flow[b, a]
        for j in E:
            if cell[j] == b:
                assert post.get(((a, b), j), 0) / flux == pi[j]/mass[b]
    # Rational tilt with an exact root. Normalize all cycle marks together.
    s, z, weights = F(2, 3), F(5, 4), (F(2), F(3), F(7))
    norm = (F(N)/(N+s) * d/(d+s) / (1+s)**r * (
        (d-1)*z**L*weights[0]/(d*(1+s))
        + z**(L+1)*weights[1]/(d*(1+s)*(2+s))
        + z**(L+2)*weights[2]/(d*(1+s)**2*(2+s))))
    def weight(i, j):
        if i == t:
            return z * weights[2 if j == u else 1] / norm
        if cell[j] == -3:
            return z * weights[0] / norm
        return z
    vector = {x: F(1)}
    for i in list(reversed(Y[:-1])) + [u, t, v, w] + R + B + [x]:
        candidate = sum(weight(i, j)*vector[j] for j in E[i]) / (deg[i] + s)
        assert candidate > 0 and vector.setdefault(i, candidate) == candidate
    return Z, (signatures, quotient, hist), E


def check_blind():
    graphs = 0
    for q in range(2, 13):
        for d in range(1, 6):
            N = max(6, q+1, d+3)
            first, old = None, 0
            for m in range(1, N//3 + 1):
                Z, record, E = bl_case(q, d, N, m, d-1)
                graphs += 1
                assert Z > old
                old = Z
                if m == 1:
                    first, rows, base = record, E, Z
                assert record == first
                if m == 2:
                    for j in range(d):
                        if j == d-1:
                            alt, obs, edges = Z, record, E
                        else:
                            alt, obs, edges = bl_case(q, d, N, 2, j)
                            graphs += 1
                        assert alt == Z > base and obs == first
                        assert [k for k in E if edges[k] != rows[k]] == [0]
                        assert len(set(rows[0]).intersection(edges[0])) == j
    print("9    reset graphs, joint lap transforms, exact games, recovery |", graphs)



if __name__ == "__main__":
    check_physics()
    check_kinetics()
    check_game()
    check_blind()
    print("Pure DATG 92 | exact audits passed")
