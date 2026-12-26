#!/usr/bin/env python3
"""Exact finite regressions for Directed girth at a continuum maximum.

Only integers and fractions are used in mathematical tests. In particular, log
identities use products of rational arguments after clearing denominators.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import permutations, product
from math import lcm


counts = Counter()


def check(condition, label):
    if not condition:
        raise AssertionError(label)
    counts[label] += 1


def transpose(matrix):
    return list(zip(*matrix))


def matvec(matrix, vector):
    return [sum(x * y for x, y in zip(row, vector)) for row in matrix]


def multiply(left, right):
    columns = transpose(right)
    return [[sum(x * y for x, y in zip(row, col) if x and y) for col in columns]
            for row in left]


def log_product(terms):
    """Exponential of a formal linear combination of logs, scaled to integers."""
    terms = [(F(a), F(x)) for a, x in terms if a]
    scale = lcm(*(a.denominator for a, _ in terms))
    value = F(1)
    for a, x in terms:
        if x <= 0:
            raise AssertionError("log domain")
        value *= x ** int(a * scale)
    return value



def verify_moser():
    """Finite measure-algebra model. A set need not contain its distinguished root."""
    def model(rows, weights, q, homogeneous=False):
        n = len(rows)
        universe = (1 << n) - 1
        out = [sum(1 << j for j in row) for row in rows]
        incoming = [sum(1 << i for i, row in enumerate(rows) if j in row)
                    for j in range(n)]
        check(all((out[i] & (incoming[i] | (1 << i))) == 0 for i in range(n)),
              "Moser orientation")
        # All essential images and masses, with the empty set included.
        image = [0] * (1 << n)
        mass = [0] * (1 << n)
        for mask in range(1, 1 << n):
            bit = mask & -mask
            i = bit.bit_length() - 1
            image[mask] = image[mask ^ bit] | out[i]
            mass[mask] = mass[mask ^ bit] + weights[i]
        least, costs, boundaries = [], [], []
        for i in range(n):
            free = universe ^ incoming[i]
            mask, best, core = free, mass[-1] + 1, universe
            while True:
                value = mass[(out[i] | image[mask]) & ~mask]
                if value < best:
                    best, core = value, mask
                elif value == best:
                    core &= mask
                if mask == 0:
                    break
                mask = (mask - 1) & free
            boundary = (out[i] | image[core]) & ~core
            check(mass[boundary] == best and not (core & (incoming[i] | (1 << i))),
                  "least rooted minimizer")
            costs.append(best)
            least.append(core)
            boundaries.append(boundary)
            ball = 0
            for _ in range(q):
                enlarged = ball | out[i] | image[ball]
                gain = mass[enlarged] - mass[ball]
                check(not (enlarged & (1 << i)) and gain >= best,
                      "rooted ball increments")
                ball = enlarged
            check(mass[out[i]] + (q - 1) * best <= mass[-1] - weights[i],
                  "rooted mass budget")
            if homogeneous:
                check(best == mass[out[i]] and core == 0, "homogeneous Moser equality")
            if n <= 8:
                # Every three-level test f=(1_S+1_T)/2 with T subset S.
                for s in range(1 << n):
                    if s & incoming[i]:
                        continue
                    t = s
                    while True:
                        values = [int(bool(s & (1 << j))) + int(bool(t & (1 << j)))
                                  for j in range(n)]
                        guard = [max([values[j], 2 * int(j in rows[i])] +
                                     [values[k] for k in range(n) if j in rows[k]])
                                 for j in range(n)]
                        charge = sum(w * (g - f) for w, g, f in zip(weights, guard, values))
                        split = sum(mass[(out[i] | image[r]) & ~r] for r in (s, t))
                        check(charge == split and charge >= 2 * best, "Moser coarea")
                        if not t:
                            break
                        t = (t - 1) & s
        drops, charged = 0, [0]*n
        for i, row in enumerate(rows):
            for j in row:
                if not (least[i] & (1 << j)):
                    continue
                if image[least[j]] & (1 << i):
                    charged[j] |= 1 << i
                    check(boundaries[j] & (1 << i) and not out[j] & (1 << i),
                          "disjoint reverse charge")
                else:
                    check(not least[j] & ~least[i] and mass[least[j]] < mass[least[i]],
                          "strict Moser nesting")
                    drops += weights[i] * weights[j]
        debt = sum(w * (mass[o] - c) for w, o, c in zip(weights, out, costs))
        check(0 <= debt <= drops, "integrated Moser charge")
        unused = [mass[boundaries[i] & ~(out[i] | charged[i])] for i in range(n)]
        budget = [mass[-1] - mass[out[i]] - (q-1)*costs[i] for i in range(n)]
        excess = sum(w*(q*mass[o]-mass[-1]) for w, o in zip(weights, out))
        check(excess == (q-1)*(drops-sum(w*l for w, l in zip(weights, unused)))
              - sum(w*c for w, c in zip(weights, budget)), "exact boundary identity")
        return debt, drops

    # The order-twelve semidirect product C_3 ⋊ C_4, with inversion action.
    # Enumerate every nonempty oriented Cayley step set. Its own girth sets q.
    def mul(x, y, period):
        a, b = x
        c, d = y
        return ((a + (-c if b % 2 else c)) % 3, (b + d) % period)

    group = [(a, b) for b in range(4) for a in range(3)]
    table = [[group.index(mul(x, y, 4)) for y in group] for x in group]
    count = noncommuting = 0
    for mask in range(2, 1 << len(group), 2):
        steps = [i for i in range(len(group)) if mask & (1 << i)]
        if any(table[i][j] == 0 for i in steps for j in steps):
            continue
        rows = [{line[j] for j in steps} for line in table]
        frontier = {0}
        for length in range(1, len(group) + 1):
            frontier = {j for i in frontier for j in rows[i]}
            if 0 in frontier:
                break
        check(0 in frontier and (length - 1) * len(steps) + 1 <= len(group),
              "Cayley girth bound")
        model(rows, [1] * len(group), length - 1, homogeneous=True)
        noncommuting += int(any(table[i][j] != table[j][i] for i in steps for j in steps))
        count += 1
    check(count == 3**5 - 1 and noncommuting > 0, "nonabelian enumeration")

    # Noncentral supports in C_3 ⋊ C_{2(qd+1)} approach the threshold.
    for q in range(2, 15):
        for d in range(1, 5):
            period = 2 * (q * d + 1)
            steps = {(a, b) for b in range(1, 2 * d + 1) for a in range(3)} - {(2, 1)}
            x, y = (0, 1), (1, 1)
            check(mul(x, y, period) != mul(y, x, period)
                  and mul(mul(y, x, period), (1, period - 1), period) not in steps,
                  "noncentral steps")
            frontier, ball = {(0, 0)}, {(0, 0)}
            for _ in range(q):
                frontier = {mul(u, v, period) for u in frontier for v in steps}
                check((0, 0) not in frontier and len(frontier - ball) >= len(steps),
                      "nonabelian short products")
                ball.update(frontier)
            check(F(1, q) - F(len(steps), 3 * period) == F(q + 6, 3 * period * q),
                  "nonabelian threshold deficit")

    for q in range(2, 8):
        # Nonuniform costs can change the least minimizer.
        model([{(i + 1) % (q + 1)} for i in range(q + 1)], [1, 3] + [2] * (q - 1), q)
        check(model([{1}, set()], [q, q + 1], q) == (q * (q + 1),) * 2,
              "sharp Moser charge")
        # All vertices have outgoing mass 2. The corridor cells have weight 2.
        size = 2 * q + 2
        rows = [{(j + 1) % (q + 1), q + 1} for j in range(q + 1)]
        rows.extend([{j + 1} for j in range(q + 1, size - 1)])
        rows.append({0, 1})
        weights = [1] * (q + 2) + [2] * q
        debt, drops = model(rows, weights, q)
        check(0 < debt <= drops and all(sum(weights[j] for j in row) == 2 for row in rows),
              "strong regular nesting witness")
        # A fractional shift, averaging the two twins of each cyclic cell.
        n = 2 * (q + 1)
        cycle = [{(2 * (i // 2 + 1) + s) % n for s in (0, 1)} for i in range(n)]
        model(cycle, [1] * n, q, homogeneous=True)
        matrix = [[int(j in row) for j in range(n)] for row in cycle]
        reverse = [list(col) for col in zip(*matrix)]
        for shift in range(q + 1):
            # L is twice the bistochastic operator, so all entries are integral.
            L = [[int((j // 2 + shift) % (q + 1) == i // 2) for j in range(n)]
                 for i in range(n)]
            check(all(sum(row) == 2 for row in L) and all(sum(col) == 2 for col in zip(*L)),
                  "bistochastic root transport")
            for mat in (matrix, reverse):
                check(all(sum(L[i][k] * mat[k][j] for k in range(n)) ==
                          sum(mat[i][k] * L[k][j] for k in range(n))
                          for i in range(n) for j in range(n)), "both commutations")
                check(all(sum(L[i][k] * mat[0][k] for k in range(n)) == 2 * mat[y][i]
                          for y in (2 * shift, 2 * shift + 1) for i in range(n)),
                      "transport of rooted profiles")


def verify_period():
    """Cyclic compressions, sharpness, and mixing of primitive intervals."""
    for q in range(2, 19):
        for h in range(2, min(q + 2, 8) + 1):
            t = q // h
            for sharp in (True, False):
                # Only the wrap advances the second coordinate. In t turns
                # the total advance is positive and smaller than the modulus.
                m = t + 1 if sharp else 2 * t + 3
                n = h * m
                layers = [range(i * m, (i + 1) * m) for i in range(h)]
                wt = [1 if sharp else 1 + (x*x + 3*x + x//m) % 11
                      for x in range(n)]
                masses = [sum(wt[x] for x in cell) for cell in layers]
                adj = [{x + m} if x + m < n else
                       {(x + j) % m for j in ((1,) if sharp else (1, 2))}
                       for x in range(n)]
                floor = min(sum(wt[y] for y in row) for row in adj)
                reach = [[{x} for x in range(n)]]
                for _ in range(h):
                    reach.append([set().union(*(adj[y] for y in row))
                                  for row in reach[-1]])
                for i, cell in enumerate(layers):
                    for j in range(i + 1, h):
                        other = layers[j]
                        projected = {x: reach[j - i][x] for x in cell}
                        projected.update({x: reach[h + i - j][x] for x in other})
                        a = min(sum(wt[y] for y in projected[x]) for x in cell)
                        b = min(sum(wt[y] for y in projected[x]) for x in other)
                        check(min(a, b) >= floor, "projection last step")
                        check(all(y in other for x in cell for y in projected[x])
                              and all(y in cell for x in other for y in projected[x]),
                              "bipartite projection")
                        # Every positive even return visits the first side.
                        turn = {x: set().union(*(projected[y] for y in projected[x]))
                                for x in cell}
                        check(all(turn[x] == reach[h][x] for x in cell),
                              "projection composition")
                        front = {x: {x} for x in cell}
                        for _ in range(t):
                            front = {x: set().union(*(turn[y] for y in front[x]))
                                     for x in cell}
                            check(all(x not in front[x] for x in cell),
                                  "projection girth")
                        ratio = F(masses[i], b) + F(masses[j], a)
                        check(ratio >= 2 * (t + 1) and
                              (not sharp or ratio == 2 * (t + 1)),
                              "asymmetric bipartite bound")
                lhs = F(floor, sum(wt))
                rhs = F(1, h * (t + 1))
                check(lhs <= rhs < F(1, q) and (not sharp or lhs == rhs),
                      "cyclic sharpness")

        # A primitive interval with advances 1 and 2. At time n-1 the row
        # has a positive lower bound everywhere. At time n-2 it still has a hole.
        n = 2 * q + 1
        counts = [1] + [0] * (n - 1)
        for k in range(1, n):
            counts = [counts[x - 1] + counts[x - 2] for x in range(n)]
            check(sum(counts) == 2**k and (k > q or not counts[0]),
                  "interval return counts")
            check(sum(v > 0 for v in counts) == k + 1,
                  "interval mixing support")
        check(min(counts) == 1 and all(
            sum(abs(counts[x] - counts[x - j]) for x in range(n))
            <= 2 * (2**(n - 1) - n) for j in range(n)),
            "interval mixing minorization")

    # Harnack test on rational rays. Taking r=u^h makes r^(2/h)=u^2 exact.
    for h in range(4, 10):
        for u in (F(0), F(1, 3), F(2, 3), F(1)):
            r = u**h
            check(2 * r <= u*u * (1 + r), "radial Fejer bound")
            for c, s in ((F(1), F(0)), (F(-1), F(0)),
                         (F(3, 5), F(4, 5)), (F(-5, 13), F(12, 13))):
                x, y, total, moment = F(1), F(0), F(0), F(0)
                for t in range(1, 18):
                    x, y = r * (c*x - s*y), r * (s*x + c*y)
                    total += x
                    moment += t * x
                    test = 1 + 2 * (total - moment / (t + 1))
                    check(test >= (1 - r) / (1 + r) >= 1 - u*u,
                          "Fejer polynomial")


def verify_bilateral():
    # Each cyclic layer uses the same 4-by-4 join. A singleton edge and
    # three edges of size two have positive, distinct left and right laws.
    block = [{1}, {0, 2}, {0, 3}, {2, 3}]
    inverse2 = [[0, 1, 1, -1], [2, 0, 0, 0], [0, 1, -1, 1], [0, -1, 1, 1]]
    for q in range(2, 12):
        h = q + 1
        n = 4 * h
        rows = [{4 * ((i // 4 + 1) % h) + j for j in block[i % 4]}
                for i in range(n)]
        A = [[int(j in row) for j in range(n)] for row in rows]
        x = [F(k, 5*h) for k in [1, 2, 1, 1] * h]
        y = [F(k, 5*h) for k in [2, 1, 1, 1] * h]
        c = F(2, 5*h)
        check(matvec(A, x) == matvec(transpose(A), y) == [c] * n and x != y,
              "bilateral equalizers")
        check(len(set(matvec(transpose(A), x))) > 1, "nonconstant incoming law")
        lam = [(u+v)/2 for u, v in zip(x, y)]
        f = [u/w for u, w in zip(x, lam)]
        g = [v/w for v, w in zip(y, lam)]
        check(all(0 < l < 2 and l+r == 2 for l, r in zip(f, g)), "joint densities")
        check(sum(y[i]*x[j]*(A[i][j]/c - 1)**2 for i in range(n)
                  for j in range(n)) == 1/c - 1, "centered energy")
        b = c * (1 - F(1, n*n))
        # G=(c-b)A^{-1}+(b/c)xy^T, with the cyclic shift reversed.
        G = [[(c-b) * F(inverse2[i % 4][j % 4], 2)
              * int((j//4 + 1) % h == i//4) + b/c * x[i]*y[j]
              for j in range(n)] for i in range(n)]
        check(min(map(min, G)) > 0 and list(map(sum, G)) == x and
              list(map(sum, transpose(G))) == y, "inverse coupling margins")
        # Sparse exact multiplication, using the known margins to test JG,GJ.
        AG, GA = multiply(A, G), multiply(G, A)
        check(all(AG[i][j] == b*y[j] + (c-b)*(i == j) and
                  GA[i][j] == b*x[i] + (c-b)*(i == j)
                  for i in range(n) for j in range(n)), "inverse floor both sides")
        for p in (x, y, lam):
            output = [v/c for v in matvec(transpose(A), p)]
            terms = [(p[i]*x[j]/c, 1/(c*output[j]))
                     for i, row in enumerate(rows) for j in row]
            divergence = [(u*v, v) for u, v in zip(x, output)]
            check(log_product(terms + divergence + [(-1, 1/c)]) == 1,
                  "information and output divergence")
            check((log_product(divergence) == 1) == (p == y) and
                  log_product(divergence) >= 1, "free input attainment")
            drift = sum(u*abs(v - 1) for u, v in zip(x, output))
            check(drift <= sum(abs(u-v) for u, v in zip(p, y)), "dual drift")
        # Exact blockwise phases preserve each directed conditional marginal.
        for size in (5, 9):
            lifted = [{(u+j) % size for j in range(k)}
                      for k in range(1, size+1) for u in range(size)]
            check(all(len(lifted[(k-1)*size+u]) == k and
                      sum(u in lifted[(k-1)*size+v] for v in range(size)) == k
                      for k in range(1, size+1) for u in range(size)), "phase averages")


def verify_geometry():
    def cycle_labels(perm, x):
        seen = set()
        while x not in seen:
            seen.add(x)
            x = perm[x]
        return seen

    # Test the mixed-walk obstruction by direct iteration with a color state.
    def has_mixed(red, blue):
        n = len(red)
        for root in range(n):
            frontier = {(root, 0)}
            for _ in range(n):
                frontier = {(perm[x], used | bit) for x, used in frontier
                            for perm, bit in ((red, 1), (blue, 2))}
                if (root, 3) in frontier:
                    return True
        return False

    for q in range(2, 9):
        labels = tuple(range(q))
        accepted = []
        for red in permutations(labels):
            blue = tuple((i+1) % q for i in red)
            feasible = True
            for i in labels:
                r, s = cycle_labels(red, i), cycle_labels(blue, i)
                if len(r & s) > 1 or len(r) + len(s) <= q:
                    feasible = False
                    break
            if q <= 7:
                check(feasible != has_mixed(red, blue), "mixed walk projection")
            check(feasible == (red == labels or blue == labels), "endpoint rigidity")
            if feasible:
                accepted.append(red)
        check(len(accepted) == 2, "exact circle orientations")
        for gap in labels:
            offsets = [(gap-i) % q for i in labels]
            check(all((offsets[j] < offsets[(j+1) % q]) == (j == gap)
                      for j in labels), "unique increasing gap")
            check(all(offsets[j] > offsets[i] or offsets[(j+1) % q] < offsets[i]
                      for j in labels if j != gap for i in labels), "aligned hits")

    # Rational arc geometry used in the connected stability argument.
    for q in range(2, 23):
        n = 8*q
        r = range(n)
        a = F(1, q)
        for s in r:
            arc = {(s+j) % n for j in range(8)}
            # Half-open unit bins cover an open interval up to endpoints.
            double = {(2*s+j) % n for j in range(16)}
            inv = {(-j-1) % n for j in arc}
            delta = min((s-t) % n for t in range(-8, 1))
            delta = min(delta, min((t-s) % n for t in range(-8, 1)))
            if 3*a <= 1:
                check(len(arc - double) == min(8, delta), "arc sumset displacement")
            if s == 0 or s >= n-8:
                t = (n-s) % n
                check(len(arc & inv) == 2*min(t, 8-t), "reciprocal arc overlap")
            check(2*len(arc ^ set(range(8))) == 4*min(s, n-s, 8), "circle metric")

        # w and u are constant on the 2q half-arc cells. Sliding integrals
        # are affine between endpoints, so their minima are endpoint minima.
        size = 2*q
        w = [F(3 if i % 2 == 0 else 1, 2) for i in range(size)]
        u = [size*int(i == 1) - 1 for i in range(size)]
        check(sum(w) == size and sum(u) == 0, "protected price normalization")
        for e in (F(1), F(1, size), F(1, size**3)):
            tau = e / (16*size*size)
            price = [s+tau*v for s, v in zip(w, u)]
            averages = [price[0]] + [sum(price[1:])/(size-1)] * (size-1)
            check(min(price) > 0 and min(
                q*(price[j % size]+price[(j+1) % size])/size +
                e*(price[0]-averages[i])
                for i in range(size) for j in (i, i+1)) > 1,
                "circle protected failure")


def verify_towers():
    for q in range(2, 13):
        for d in (1, 2, 3):
            m = q*d+1
            for extra in (0, 1, 2):
                n = m+extra
                weights = [1+(i*i+3*i+q) % 7 for i in range(n)]
                scores = [weights[i]+q*sum(weights[(i+j) % n]
                                            for j in range(1, d+1)) for i in range(n)]
                check(sum(scores) == m*sum(weights) and min(scores) <= sum(weights),
                      "digit quotient bound")
                check((min(scores) == sum(weights)) ==
                      (extra == 0 and len(set(weights)) == 1), "digit equality")
            for depth in range(1, 5):
                n = m**depth
                degree = sum(d*m**i for i in range(depth))
                check(q*degree+1 == n and F(1, q)-F(degree, n) == F(1, q*n),
                      "tower tail")
                if n > 145:
                    continue
                words = list(product(range(m), repeat=depth))
                rows = [set() for _ in words]
                for i, x in enumerate(words):
                    for j, y in enumerate(words):
                        if i != j:
                            l = next(k for k in range(depth) if x[k] != y[k])
                            if 1 <= (y[l]-x[l]) % m <= d:
                                rows[i].add(j)
                cols = [{i for i in range(n) if j in rows[i]} for j in range(n)]
                check(all(len(r) == degree for r in rows+cols), "first difference degree")
                roots = range(n) if n <= 35 else (0, n//2, n-1)
                for x in roots:
                    ball, front = set(), {x}
                    for k in range(1, q+1):
                        front = set().union(*(rows[y] for y in front))
                        ball.update(front)
                        check(x not in ball and len(ball) == k*degree, "power ball layers")
                        if k == q-1:
                            check(not (ball & cols[x]) and len(ball | cols[x]) == n-1,
                                  "saturation off diagonal")
                    # Add a degree-a tail to each depth cell. Rows meeting a
                    # leaf in all or none differ from its tail by 1-a or a.
                    for y in range(n):
                        if x == y:
                            continue
                        ell = next(i for i in range(depth) if words[x][i] != words[y][i])
                        cost = 0
                        for sets in (rows, cols):
                            diff = sets[x] ^ sets[y]
                            cost += q*len(diff)
                            for z in (x, y):
                                cost += 1-2*int(z in diff)
                        check(2*m**(depth-ell-1) <= cost <= 2*q*m**(depth-ell),
                              "profile metric cylinders")
                # Projection onto the first digit is a module quotient.
                width = n//m
                check(all(len(row & set(range(i//width*width, (i//width+1)*width)))
                          == (width-1)//q for i, row in enumerate(rows)),
                      "internal quotient degree")
                check(all((y in rows[x]) == (1 <= (y//width-x//width) % m <= d)
                          for x in roots for y in range(n) if x//width != y//width),
                      "complete joins")


def verify_returns():
    # Long directed cycles and intervals have an explicit unsaturated defect.
    for q in range(2, 17):
        for d in range(1, 5):
            for extra in (1, 2, q+1):
                n = q*d + extra
                row = set(range(1, d+1))
                union, front = set(), {0}
                for j in range(1, q):
                    front = {(x+y) % n for x in front for y in row}
                    union |= front
                    check(front == set(range(j, j*d+1)) and
                          union == set(range(1, j*d+1)), "exact and cumulative powers")
                reverse = {(-x) % n for x in union}
                defect = set(range(n)) - reverse - row
                m, z, alpha = F(len(union), n), F(len(defect), n), F(d, n)
                check(not row & reverse and z == F(extra, n) and m+z+alpha == 1,
                      "blocking defect")
                Q = [F(int(j in reverse), 1)/m for j in range(n)]
                centered = [int(j in row) - alpha for j in range(n)]
                energy = sum((x-1)**2 for x in Q)/n
                check(sum(v*(x-1) for v, x in zip(centered, Q))/n == -alpha and
                      energy-alpha/(1-alpha) == z/(m*(1-alpha)),
                      "return energy and signed pairing")
                p = [1+(i*i+2*i+1) % 5 for i in range(n)]
                for j in range(n):
                    incoming = sum(p[(j-i) % n] for i in row)
                    reachable = sum(p[(j+i) % n] for i in union)
                    absent = sum(p[(j-i) % n] for i in defect)
                    check((q-1)*incoming-reachable-absent == q*incoming-sum(p),
                          "corrected PB load")
    # Compare the linear coefficient of a cyclic perturbation with marked
    # words, using a matrix polynomial over Z[t].
    for n in range(3, 13):
        base = [[int((j-i) % n == 1) for j in range(n)] for i in range(n)]
        alt = [[int(i != j and not base[i][j]) for j in range(n)] for i in range(n)]
        powers = [base, alt]
        for k in range(2, n):
            expected = k*sum(alt[i][j]*powers[0][j][i]
                             for i in range(n) for j in range(n))
            new = [[[0]*n for _ in range(n)] for _ in range(k+1)]
            for l, coeff in enumerate(powers):
                for shift, factor in enumerate((base, alt)):
                    prod = multiply(coeff, factor)
                    for i in range(n):
                        for j in range(n):
                            new[l+shift][i][j] += prod[i][j]
            powers = new
            traces = [sum(M[i][i] for i in range(n)) for M in powers]
            check(traces[0] == 0 and traces[1] == expected and min(traces) >= 0,
                  "variation coefficients")
            check(sum(traces) == (n-1)**k+(n-1)*(-1)**k,
                  "completed cycle polynomial")
        # The old bipartite relation is a matching. The proposed reverse
        # complement gives zero linear coefficient and a positive fourth one.
        old = [[int(i >= n and j == i-n) for j in range(2*n)] for i in range(2*n)]
        proposal = [[int(i < n <= j and i != j-n) for j in range(2*n)]
                    for i in range(2*n)]
        bridge = multiply(proposal, old)
        check(not any(map(any, multiply(old, old))) and
              sum(bridge[i][i] for i in range(2*n)) == 0 and
              sum(v[i] for i, v in enumerate(multiply(bridge, bridge))) == n*(n-1),
              "two insertions close")
        no_shared = F(1)
        for i in range(1, n+1):
            no_shared *= 1-F(1, (i+1)**2)
        check(no_shared == F(n+2, 2*(n+1)), "bit product")
        # Phase thinning on the cycle: all old allowed pairs with missing
        # phase have no short return. Each surviving increment is an arc.
        for phases in (3, 5):
            widths = [1+i % phases for i in range(n)]
            pairs = [(i, u) for i in range(n) for u in range(phases)]
            edges = {(x, y) for x in pairs for y in pairs
                     if (y[0]-x[0]) % n == 1 and (y[1]-x[1]) % phases < widths[x[0]]}
            old = {(x, y) for x in pairs for y in pairs if (y[0]-x[0]) % n == 1}
            succ = {x: {y for y in pairs if (x, y) in edges} for x in pairs}
            paths = set(edges)
            for _ in range(n-3):
                paths |= {(x, z) for x, y in paths for z in succ[y]}
            old_paths = {(x, y) for x in pairs for y in pairs
                         if 1 <= (y[0]-x[0]) % n <= n-2}
            square = set(product(pairs, repeat=2))
            znew = square - edges - {(y, x) for x, y in paths}
            zold = square - old - {(y, x) for x, y in old_paths}
            lost = {(y, x) for x, y in old_paths-paths}
            check(old > edges and znew == (old-edges) | zold | lost and
                  len(znew) == len(old-edges)+len(zold)+len(lost),
                  "phase defect decomposition")


def cut_integer(matrix):
    """Unnormalized exact step cut. Optimize columns after choosing rows."""
    n = len(matrix)
    top = 0
    acc = [0]*len(matrix[0])
    prev = 0
    for k in range(1, 1 << n):
        mask = k ^ (k >> 1)
        bit = mask ^ prev
        row = matrix[bit.bit_length()-1]
        sign = 1 if mask & bit else -1
        acc = [x+sign*y for x, y in zip(acc, row)]
        top = max(top, sum(x for x in acc if x > 0), -sum(x for x in acc if x < 0))
        prev = mask
    return top


def verify_cuts():
    # Integrated circle on cells of width 1/n, n=q*d. Entries are twice
    # conditional probabilities. Do not use diagonal expectations as supports.
    for q in range(2, 8):
        for d in range(1, 1+12//q):
            n = q*d
            alpha = F(1, q)
            C = [[int((j-i) % n <= d)+int(0 < (j-i) % n < d)
                  for j in range(n)] for i in range(n)]
            check(all(sum(row) == 2*d for row in C+transpose(C)),
                  "integrated circle marginals")
            residual = [[q*v-2 for v in row] for row in C]
            cut = cut_integer(residual)
            if n <= 6:
                sets = [[i for i in range(n) if mask & (1 << i)]
                        for mask in range(1 << n)]
                check(cut == max(abs(sum(residual[i][j] for i in A for j in B))
                                 for A in sets for B in sets), "cut double enumeration")
            check(F(cut, 2*q*n*n) <= alpha*(1-alpha)/4, "circle cut bound")
            if d % 2 == 0:
                check(F(cut, 2*q*n*n) == alpha*(1-alpha)/4, "circle cut sharpness")
            for mask in range(1 << n):
                S = [i for i in range(n) if mask & (1 << i)]
                s = F(len(S), n)
                boundary = F(sum(C[i][j] for i in S for j in range(n)
                                 if not mask & (1 << j)), 2*n*n)
                u = min(s, alpha*(1-s)/(1-alpha))
                check(boundary >= alpha*(1-s)*u - (1-alpha)*u*u/2,
                      "peeling cut floor")
                h = 2
                c = F(1, h*(q//h+1))
                check(alpha-2*boundary >= (alpha-c)**2/(2*(1-c)),
                      "wrong-label floor")
            # Exact finite-rank pairing against two vector features scaled
            # by 5. Their squared lengths are 25 and all products integral.
            vec = [(3, 4), (-4, 3), (-3, -4), (4, -3)]
            score = sum(residual[i][j]*sum(x*y for x, y in
                                           zip(vec[i % 4], vec[(j+1) % 4]))
                        for i in range(n) for j in range(n))
            check(abs(score) <= 8*25*cut, "vector cut control")
            # Exact within-cell mean joint distance for two independent
            # uniform points in the same cell, integrating the triangular law.
            check(F(4, 3*n) >= alpha/n**2, "balanced profile cost")
        # A divisible disjoint-block quotient with unequal children.
        for h in range(2, 6):
            budget = [i % 2 for i in range(h)]
            t = q//(h+sum(budget))
            # Representatives take one jump then a forced chain of b_i
            # extra jumps. Test all compressed origins by explicit returns.
            turns = t+1
            N = turns*(h+sum(budget))
            reps = [r*(h+sum(budget))+i+sum(budget[:i]) for r in range(turns)
                    for i in range(h)]
            check(len(set(reps)) == h*turns and N > q and
                  all((reps[(i+1) % len(reps)]-reps[i]) % N == 1+budget[i % h]
                      for i in range(len(reps))), "representative delays")
            check(F(1, N) <= F(1, h*(t+1)), "representative bound")


def verify_protected_blocks():
    for q in range(2, 15):
        n = q+1
        weights = [1+(i*i+3*i) % 7 for i in range(n)]
        w = [F(v, sum(weights)) for v in weights]
        for e in (F(1), F(1, n), F(1, 3*n)):
            for r in range(n):
                target = [(1-e)*w[i]+q*w[(i+1) % n]+e*w[r] for i in range(n)]
                # Child half-arcs have constant input density n*w_i.
                lifted = [q*(w[(i+1) % n]+F(1, q*n)*n*w[i])
                          + e/n*(n*w[r]-n*w[i]) for i in range(n)]
                check(target == lifted and min(target) <= 1, "protected block quotient")
                # Uniform input is a lower certificate. The cyclic inverse
                # gives the matching positive dual at each tested parameter.
                a = -(1-e)/q
                p = [F(0)]*n
                # q*p[j-1]+(1-e)*p[j]=1-e*[j=r], cyclically.
                for j in range(n):
                    p[j] = sum(a**k*(1-e*int((j+k+1) % n == r))
                               for k in range(n))/(q*(1-a**n))
                check(min(p) >= 0 and sum(p) == 1 and all(
                    q*p[j-1]+(1-e)*p[j]+e*(j == r) == 1 for j in range(n)),
                    "protected dual")


def main():
    for test in (verify_moser, verify_period, verify_geometry, verify_towers,
                 verify_bilateral, verify_returns, verify_cuts, verify_protected_blocks):
        before = sum(counts.values())
        test()
        print(test.__name__, sum(counts.values())-before, "checks")
    print("PASS", sum(counts.values()), "checks in", len(counts), "families")


if __name__ == "__main__":
    main()
