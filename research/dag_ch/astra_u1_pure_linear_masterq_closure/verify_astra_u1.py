#!/usr/bin/env python3
"""Exact audits for report.md. Standard library only, no external files or solver."""
from fractions import Fraction as F


def check(ok, detail):
    if not ok:
        raise AssertionError(detail)


def build(g, dag):
    r = 7*g+1
    roots = range(r)
    a, b, s, y = ((24*g+3, 14, 10*g+3, 324*g-33) if dag
                  else (39*g-3, 19, 20*g-3, 459*g-66))
    names = [("r", i) for i in roots]
    names += [("c", i, p) for i in roots for p in range(7)]
    names += [("t", i, j) for i in roots for j in roots if i != j]
    names += [("e", i) for i in roots]
    names += [(("s" if dag else "z"), i) for i in roots]
    names += [("u", k) for k in range(4)]
    ix = {v: k for k, v in enumerate(names)}
    check(len(ix) == len(names) == r*(r+9)+4, "order")
    out = [set() for _ in names]
    x = [{} for _ in names]

    def put(v, w, val):
        check(w not in x[v] and v not in x[w], (names[v], names[w]))
        x[v][w] = x[w][v] = val

    u = [ix["u", k] for k in range(4)]
    for k in range(4):
        out[u[k]].add(u[(k + 1) % 4])
    out[u[2]].add(ix["c", 0, 0])
    for i in roots:
        put(i, i, a)
        c = [ix["c", i, p] for p in range(7)]
        for p in range(7):
            out[i].add(c[p])
            put(i, c[p], s)
            if dag:
                out[c[p]].add(ix["s", i])
            else:
                out[c[p]].update([c[(p+1) % 7], c[(p+2) % 7]])
        for j in roots:
            if j == i:
                continue
            if j > i:
                put(i, j, b)
            p = ((j-i) % r - 1)//g
            t = ix["t", i, j]
            out[i].add(t)
            out[t].add(c[p])
            out[t].update(set(roots) - {i, j})
            for h, v in enumerate(c):
                out[v].add(ix["e", j] if p == h else j)
            put(j, t, y)
        e = ix["e", i]
        out[e].add(u[0])
        put(i, e, y)
        for k in (0, 1, 3):
            put(i, u[k], y)
        if dag:
            z = ix["s", i]
            out[i].add(z)
            put(i, z, 30*g-33)
            out[z].update(set(roots) - {i})
        else:
            z = ix["z", i]
            out[c[0]].add(z)
            out[z].update(set(roots) - {i})
            out[z].update([c[1], c[2], ix["c", (i+1) % r, 0]])
    return roots, names, ix, out, x, y


def reaches_all(out):
    todo, seen = [0], {0}
    while todo:
        for v in out[todo.pop()]:
            if v not in seen:
                seen.add(v)
                todo.append(v)
    return len(seen) == len(out)


def verify_graph(g, dag=False):
    roots, names, ix, out, x, y = build(g, dag)
    n = len(out)
    vertices = range(n)
    pred = [set() for _ in vertices]
    for v, row in enumerate(out):
        check(row and v not in row, ("sink or loop", names[v]))
        for w in row:
            pred[w].add(v)
    bit = [1 << j for j in vertices]
    outs = [sum(bit[j] for j in row) for row in out]
    ins = [sum(bit[j] for j in row) for row in pred]

    def union(rows, indices):
        mask = 0
        for j in indices:
            mask |= rows[j]
        return mask

    for v in vertices:
        check(not outs[v] & ins[v], ("digon", names[v]))
        check(not union(outs, out[v]) & ins[v], ("triangle", names[v]))
        if dag:
            for hood, mask in ((out[v], outs[v]), (pred[v], ins[v])):
                # A three-arc walk would have a middle arc between these two sets.
                starts = (w for w in hood if ins[w] & mask)
                ends = sum(bit[w] for w in hood if outs[w] & mask)
                check(not union(outs, starts) & ends, ("long local walk", names[v]))
    check(reaches_all(out) and reaches_all(pred), "strong connectivity")
    check(any(len(out[v]) != len(pred[v]) for v in vertices), "Eulerian")
    total_min = 0
    total_cost = [0, 0, 0, 0]
    for i, row in enumerate(x):
        check(all(w >= 0 and x[j][i] == w for j, w in row.items()), "invalid X")
        # Sparse additions evaluate (X M^T)[i,j] for every j, without kernel pruning.
        loads = [0] * n
        for k, w in row.items():
            loads[k] += w
            for j in pred[k]:
                loads[j] += 3*w
        val = min(loads)
        check(val == (y if i in roots else 0), (names[i], val, names[loads.index(val)]))
        total_min += val
        # Construct masks independently of the dual's designated zero-cost pairs.
        fwd = union(outs, out[i]) & ~(outs[i] | bit[i])
        bwd = union(ins, pred[i]) & ~(ins[i] | bit[i])
        bare = bit[i] | outs[i] | ins[i] | fwd | bwd
        plus = bare | union(ins, out[i])
        minus = bare | union(outs, pred[i])
        twin = plus | minus
        for k, mask in enumerate((bare, plus, minus, twin)):
            total_cost[k] += sum(w for j, w in row.items() if bit[j] & mask)
        if i in roots:
            antipodes = fwd & bwd
            if not dag:
                z = ix["z", i]
                check(bit[z] & antipodes and not outs[z] & ~bare, ("retained antipode", i))
            check(all(bit[j] & antipodes and outs[j] & ~twin
                      for j in roots if j != i), ("dropped antipode", i))
            check(all(not bit[j] & twin for j, w in row.items() if w == y), ("far", i))
            t = ix["t", i, (i + 1) % len(roots)]
            check({t, ix["c", i, 0]} <= out[i] and ix["c", i, 0] in out[t], "motif A")
    cost = 322*g-21 if dag else 452*g-45
    check(total_cost == [cost*len(roots)] * 4, total_cost)
    ratio = F(total_cost[-1], total_min)
    check(ratio == F(cost, y) < 1, ratio)
    # A separate weighted-CH certificate, uniform on the return cycle.
    cycle = {ix["u", k] for k in range(4)}
    check(all(int(j in cycle) + 3*len(pred[j] & cycle) <= 4 for j in vertices),
          "weighted CH certificate")
    print(f"g={g}, local_DAG={dag}, n={n}, arcs={sum(map(len, out))}, "
          f"{n*n} full dual entries, all masks {total_cost[-1]}/{total_min} = {ratio}")
    return ratio


def check_affine():
    # All margins below are affine in g. Compare their exact slopes and endpoints.
    def margins(g, dag):
        if dag:
            a, b, s, d, y = 24*g+3, 14, 10*g+3, 30*g-33, 324*g-33
        else:
            a, b, s, d, y = 39*g-3, 19, 20*g-3, 0, 459*g-66
        return (a+3*(7*s+d)-y, 3*(s+(7*g-1)*b)-y, 3*(a+(6*g-1)*b)-y,
                s+3*((d if dag else 2*s)+6*g*b)-y, 3*(a+(7*g-2)*b)-y,
                (d+3*7*g*b if dag else 3*(7*g*b+2*s))-y,
                3*(a+(7*g-1)*b)-y, y-(a+7*g*b+2*(7*s+d)))
    for dag, start, slope in [(False, 4, 7), (True, 7, 2)]:
        base = margins(start, dag)
        steps = tuple(t-v for t, v in zip(margins(start+1, dag), base))
        check(min(base) >= 0 and min(steps) >= 0, (base, steps))
        check(base[-1] == steps[-1] == slope, "gap")
    print("Both families: nonnegative affine constraint margins and positive gaps.")


def incidence(q, v0, gap0, ratio0):
    """Lower bound from first entries into the inner ball, retaining early-layer terms."""
    rho = F(q-1, q)
    radii = ((q+1)//2, (q+2)//2)
    last = q if q == 5 else q-1

    def h(j):
        return ratio0/q * sum(rho**(j-1-t)*min(v0, (rho**(-t)-1)*gap0)
                              for t in range(1, j))

    return sum(rho**(k-ell)*h(q+1-ell)
               for k in radii for ell in range(1, k+1) if q+1-ell <= last)


def check_shells():
    for q, expected in ((2, F(5, 4)), (3, F(10, 9)), (4, F(65, 64))):
        high = (q+2)//2
        c = 1 + q % 2
        check(2 - (2-F(c, q))*F(q-1, q)**(high-1) == expected > 1, q)

    rho = F(4, 5)
    c = 2 - 2*rho**3
    check(c == F(122, 125) < 1 and 5*c > 1, c)
    gain = incidence(5, F(5, 32), F(7, 50), F(5, 8))
    check(gain == F(617331, 5000000), gain)
    residual5 = gain - (F(1, 5) - c*F(1, 8))
    check(residual5 == F(227331, 5000000) > 0, residual5)

    rho = F(5, 6)
    c, k, j = 2-rho**3-rho**4, rho**2+rho**3, rho+rho**2
    w, p = F(1, 6), F(11, 36)
    lo, hi = F(433, 1000), F(441, 1000)
    b = (k*p+j*w)/6
    check((c, k, j, b) == (F(1217, 1296), F(275, 216), F(55, 36), F(5005, 46656)),
          "complementary growth coefficients")
    check(c < 1 and 12*c-1-6*b/hi**2 > 0 and c-b/hi > 0, "monotonicity")
    check(c*(12*hi-5)+(6-12*hi)*b/hi-hi == F(332123, 61236000) > 0, "upper cut")
    check((1-F(19, 55))/6 > F(1, 10), "lower V")

    def base(u, width):
        return c*(1-6*(u-width)) + k*(u-width)*w/width - width

    check(6*c-1-k*w*hi/p**2 == F(10787, 2970) > 0, "width monotonicity")
    check(6*c-k*w/p > 0 and base(lo, p) == F(7651, 1944000) > 0, "lower cut")
    d = 12*lo-5-(hi-p)
    ratio = (1-6*(hi-p))/p
    check(d == F(109, 1800) and ratio == F(843, 1375), "incidence inputs")
    residual6 = base(hi, p) + incidence(6, F(1, 10), d, ratio)
    check(residual6 == F(9774305413, 4811400000000) > 0, residual6)
    print(f"Bare shells: q=2..4 exact floors, q=5 margin {residual5}, q=6 margin {residual6}.")


def check_euler_example():
    out = [{1, 3}, {2}, {3}, {4, 7}, {5}, {6}, {0}, {8}, {9}, {0}]
    v = range(10)
    q10 = [
        [0,4,0,0,0,0,0,1,3,2],
        [1,4,0,0,0,0,3,2,0,0],
        [0,2,1,3,2,1,0,0,1,0],
        [2,3,0,0,2,0,3,0,0,0],
        [2,0,2,0,3,0,3,0,0,0],
        [2,0,0,0,1,3,4,0,0,0],
        [3,1,0,1,0,1,4,0,0,0],
        [2,0,3,0,0,0,3,2,0,0],
        [0,1,4,0,0,0,0,2,0,3],
        [4,1,0,2,0,0,0,3,0,0],
    ]
    balls = [out]
    for _ in range(3):
        balls.append([s.union(*(out[j] for j in s)) for s in balls[-1]])
    check(all(i not in balls[3][i] for i in v), "QFree(4)")
    check(all(sum(r) == 10 and min(r) >= 0 for r in q10), "row sums")

    def budget(i, j):
        return int(i == j or j in balls[2][i] or i in balls[1][j])

    def load(i, j):
        return q10[i][j] + 4*sum(q10[i][k] for k in v if j in out[k])

    for i in v:
        for j in v:
            check(load(i, j)+load(j, i) <= 10*(budget(i, j)+budget(j, i)), (i, j))
    print("EulVar1: denominator 10, all 100 bare inequalities checked.")


def check_graded():
    # Branch and coefficient checks. The proof for arbitrary q is in the report.
    check(2*(1-F(10, 16)-F(2, 16**2))*(2-F(3, 16))*(1-F(3, 16)) > 1, "large q")
    for q in (16, 17, 32, 33):
        r, b = (q+2)//2, (q+1)//2-1
        c = [F(0)]*r
        c[-1] = F(1, q)
        if not q % 2:
            c[b] = F(q-1, q*q)
        for d in range(b-1, 0, -1):
            c[d] = (2-c[d+1])/q
        c[0] = (q*(2-c[1])-1)/(q*q-1)
        gam = (1-c[0])/q
        e = q*gam/(q-1)
        low, high = 1-q*e, 1+q*e
        floor = F(2*(q-1), q*q)
        t0 = r-b+2
        gain = (b-t0-F(1, q))*(floor-e/q)/(1+F(1, q))
        check(min(c) > 0 and sum(c)+gam == 1, q)
        check(min(c[1:b]) >= floor >= gam+e and c[b-1] >= 2*e, q)
        check(low >= F(q-3, q*(q-1)) and 4*q*low*gain >= 1, q)
        for bad in (False, True):
            u = c[:]
            if bad:
                u[b] += e
                u[b-1] -= e/q
            extra = 0 if bad else gam
            check(sum(u)+extra == 1, "initial mass")
            for split in ({1}, {b-1}, set(range(1, b)), set(range(1, b, 2))):
                mass = [u[d]+gam*(int(d in split)-int(d+1 in split)) for d in range(r)]
                mass[max(split)] += e
                mass[-1] -= e
                check(min(mass) >= 0 and sum(mass)+extra == 1, "split mass")
                for d in range(r):
                    check(mass[d]/(1+int(d in split)) <= u[d]-gam*int(d+1 in split),
                          "split load")
                check(q*mass[-1] <= (1 if bad and q % 2 else low), "split terminal")
            for p in (F(0), low, 2*low, F(1, 2), F(1)):
                delta = max(F(0), (1-low/p)/q) if p else F(0)
                inc = p*(floor-e/q)/(1+F(1, q))
                mass = u[:]
                mass[-1] -= delta
                mass[t0-1] -= inc/q
                for d in range(t0, b):
                    mass[d] += inc
                check(min(mass) >= 0 and sum(mass)+extra == 1+p*gain-delta >= 1, "mass")
                for d in range(1, b+1):
                    hit = 1-p if t0 <= d-1 < b else 1
                    check(q*hit*mass[d-1]+mass[d] <= 2-gam*int(d == 1), "inner")
                check(q*mass[-1] <= (high if bad and q % 2 else 1), "good endpoint")
                check(p*q*mass[-1] <= (1 if bad and q % 2 else low), "bad endpoint")
                if not q % 2:
                    check(q*mass[b]+mass[-1] <= (high if bad else 1), "short terminal")
    print("Graded construction: parity, split, minimax and transfer coefficients checked.")


if __name__ == "__main__":
    check_affine()
    check(verify_graph(4) == F(1763, 1770), "main witness")
    check(verify_graph(7, dag=True) == F(2233, 2235), "acyclic neighborhoods")
    check_shells()
    check_euler_example()
    check_graded()
    print("PASS")

