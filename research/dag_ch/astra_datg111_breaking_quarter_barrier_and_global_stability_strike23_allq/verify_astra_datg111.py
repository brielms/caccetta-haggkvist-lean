"""DATG 111. Rational envelopes and finite controls. No input files."""
from fractions import Fraction as F
from math import gcd

checks = 0


def check(condition, name):
    global checks
    if not condition:
        raise AssertionError(name)
    checks += 1


def table():
    # Q, lower sqrt, H, rho, beta, L, D, cutoff, sample fraction,
    # S sample count, internal threshold, miss allowance, Y cost,
    # intercepts B,g (against Ld), majorant C, strict loss
    return [
        (10**7, 3162, '.045', '.043', '.005', '.819', '1.29', '.85',
         '.05', 4000, '.005', '.0001', '.145', '.551', '.396', '.97', '.98'),
        (10**9, 31622, '.017', '.0113', '.0005', '.931', '1.09', '.45',
         '.006', 4000, '.005', '.0001', '.058', '.098', '.150', '.46', '.47'),
        (10**28, 10**14, '.00000015', '.00000041', '.00000001',
         '.99999939', '1.000002', '.13', '.0000000001', 4*10**8,
         '.0000001', '.0000000001', '.0000064', '.000003', '.000014',
         '.250015', '.2499')]


def envelope(row):
    (Q, S, H, rho, beta, L, D, d0, f, N, tau, miss, Y, b1, b2, C, loss) = map(F, row)
    u, a = 1/Q, 1-2/Q
    ell, r, h, lam = (1-u)/2, (1+u)/2, H+u, 14/S
    check(S*S <= Q and u <= F(1, 10**7), "square root and range")
    check((F(1, 2)+8*u)*F(17, 2)+u/8+F(3, 20) < 5, "missing pairs")
    check(3*h < ell and 2*a*(ell-2*h) >= L > 0, "radii")
    check((6/S+10*u)/(a*H) <= rho and lam <= beta, "local hit")
    check((6+10/S)/(a*ell) <= 14 and 6+10/S <= 7, "rough loss")
    check(2*(1-rho) > 1+2*beta+rho and (1+2*beta+rho)/L <= D < 2,
          "small cut")
    check(2*r+lam < 2 and 4+2+2*r+F(3, 10) < 8, "prefix")
    t = (f-u)*S/(7*128)
    check(t > F(1, 127) and 7*S/(1+t)**128 <= miss, "P sampling")
    check((1+beta)/(1+N*tau/(128*(1+beta)))**128 <= miss, "shell sampling")
    check(L*D <= 2*(1-rho), "return branch")
    margin = L*d0/2-beta-rho
    check(margin > 0 and (1+beta)*rho <= Y*margin, "protected exits")
    E = 3*(beta+rho)+2*miss+2*D*(f+N*u)
    check(2*E <= b1, "compression cost")
    check(tau+Y < F(3, 10) and 2*(beta+rho+tau+Y) <= b2, "first step")
    check(L*d0-b1 > 0 and L*d0-b2 >= F(1, 20), "gain activated")
    bound = (b1+b2)/(2*L)+1/(4*L**2)+(b1-b2)**2/4
    check(max(d0, bound) <= C, "quadratic")
    saved = 0
    if Q == 10**28:
        check(b1+(1-L)*D <= F('.000004') and b2+(1-L)*D <= F('.000015'),
              "fine gain")
        saved = crossing(u, lam, beta, rho, L, D, Y, C, h)
    check(C+2*lam+4*u-saved < loss, "strict final margin")
    print("Q =", int(Q), "loss", loss, "root saving", saved)


def crossing(u, lam, beta, rho, L, D, Y, C, h):
    o, v, tight = F('.00012'), F('.0038'), F('.0016')
    w, p, tau = F('.000015'), F('.2049'), F('.0000001')
    check(C == F('.25')+w, "square")
    check(F('.13') < C-tight and (F('.46')-w)**2-F('.46')+C > tight,
          "tight lower threshold")
    check((F('.541')-w)**2-F('.541')+C > tight, "upper threshold")
    check(L*F('.46')-2*(beta+rho+Y+p) > F('.05') and Y+p < F('.3'),
          "large internal rows")
    check((F('.541')-C+tight)/(F('.541')-w) < F('.55') and
          1-rho-F('.55')-F('.032002') > F('.172'), "nonempty complement")
    check(2*lam <= beta and 2+F('.3')+D*(1+u)/2+lam < 3, "large shell count")
    check(tight/F('.05')+3*(beta+rho) <= F('.032002'), "exceptional mass")
    check(p-F('.032002')-F('.172') > (1+beta)*u/(1-2*u), "direct edge")
    check(F('.172')-2*(1+beta-F('.96')) > F('.0919'), "orientation")
    check(F('.45')-3*u-o/tight-6*u/beta > F('.374'), "many first cuts")
    lo, hi = F('.001'), F('.038')
    check(F('.45')+hi+3*u < F('.5') and hi+2*h < (1-u)/2, "chart overlap")
    check(1-rho > F('.96') and 1-F('.96')-D*hi-o-2*lam > F('.0018'),
          "front below")
    check(1-p+v+D*hi+tau+Y+lam+beta+rho < F('.84'), "front above")
    gap = F('.039004')
    check(D*hi+tau+Y+o+2*lam+beta+rho < F('.039'), "past gaps")
    check(1-tau > F('.84') and F('.0018')-beta-tau > tau,
          "old low rows become high")
    check(C-F('.13') > F('.11'), "small d")
    check(C+w*w+gap*w-(1+3*w+gap)**2/8 > F('.11'), "joint square")
    check(hi-lo-3*u-12*u/beta > F('.0369'), "many overlaps")
    check(F('.0369')*F('.11') > o+v, "crossed budgets")
    check(F('.374')*F('.0919')*v > o, "mean saving")
    return o


for parameters in table():
    envelope(parameters)


def interval(n, d):
    return [{(i+j) % n for j in range(1, d+1)} for i in range(n)]


def incoming(G):
    I = [set() for _ in G]
    for x, row in enumerate(G):
        for y in row:
            I[y].add(x)
    return I


def distances(G, x):
    # Positive distances, including a shortest return on the diagonal.
    ds = [len(G)+1]*len(G)
    queue = list(G[x])
    for y in queue:
        ds[y] = 1
    for y in queue:
        for z in G[y]:
            if ds[z] == len(G)+1:
                ds[z] = ds[y]+1
                queue.append(z)
    return ds


def free(G, q):
    for x in range(len(G)):
        seen, frontier = set(), {x}
        for _ in range(q):
            frontier = set().union(*(G[v] for v in frontier))-seen
            if not frontier:
                break
            if x in frontier:
                return False
            seen |= frontier
    return True


def masks(G):
    return [sum(1 << y for y in row) for row in G]


def prime(G):
    n = len(G)
    rows, cols = masks(G), masks(incoming(G))
    all_bits = (1 << n)-1
    # In a module containing i, each current member must agree with
    # i on every outsider, in both directions.
    for i in range(n):
        for j in range(i+1, n):
            used = (1 << i) | (1 << j)
            pending = 1 << j
            while pending and used != all_bits:
                b = pending & -pending
                pending ^= b
                y = b.bit_length()-1
                extra = ((rows[i] ^ rows[y]) | (cols[i] ^ cols[y])) & ~used
                used |= extra
                pending |= extra
                # A smaller anchor has already certified this pair.
                if used & ((1 << i)-1):
                    used = all_bits
            if used != all_bits:
                return False
    return True


def check_graph(G, q):
    ds = [distances(G, x) for x in range(len(G))]
    check(all(max(row) <= len(G) and row[i] > q for i, row in enumerate(ds)),
          "strong and free")
    I = incoming(G)
    check(len(set(map(len, G))) > 1 and len(set(map(len, I))) > 1, "irregular")
    check(any(len(g) != len(i) for g, i in zip(G, I)), "nonnormal")
    check(prime(G), "prime")
    return ds


def feedback(G, q, root):
    n = len(G)
    unseen = set(range(n))-{root}
    order = []
    I = incoming(G)
    while unseen:
        x = next((z for z in unseen if not (I[z] & unseen)), None)
        if x is None:
            return []
        unseen.remove(x)
        order.append(x)
    d = distances(G, root)
    h = d[root]
    check(q < h <= n, "first return")
    selected = [root]
    for j in range(1, h):
        x = next(z for z in reversed(order) if d[z] <= j)
        check(d[x] == j and all(d[y] == j+1 for y in G[x]), "last slot")
        selected.append(x)
    law = [int(y in selected) for y in range(n)]
    check(dual(G, q, law), "feedback law")
    return law


def dual(G, q, law):
    s = sum(law)
    return s > 0 and all(law[y]+q*sum(law[x] for x in row) <= s
                         for y, row in enumerate(incoming(G)))


def returns(G, q):
    cycles = []

    def extend(path, rev):
        v = path[-1]
        if len(path) == q+1:
            if path[0] in G[v]:
                cycles.append(path)
            return
        for u in G[v]:
            if u > path[0] and u not in path and rev[u] == q+1-len(path):
                extend(path+[u], rev)
    I = incoming(G)
    for x in range(len(G)):
        rev = distances(I, x)
        if rev[x] == q+1:
            extend([x], rev)
    if not cycles:
        return [], []
    cost = [sum(len(G[x]) for x in path) for path in cycles]
    kept = [p for p, c in zip(cycles, cost) if c == min(cost)]
    law = [sum(y in p for p in kept) for y in range(len(G))]
    sign = all(sum(q*(sum(y in G[x] for x in p)-1) for p in kept if y not in p)
               <= len(kept)-law[y] for y in range(len(G)))
    check(sign == dual(G, q, law), "return identity")
    return kept, law if sign else []


def scores(G, q, w):
    return [w[x]+q*sum(w[y] for y in row) for x, row in enumerate(G)]


def slot_excess(G, q, weights):
    s = scores(G, q, weights)
    m = sum(weights)
    return 2*sum(x*y for x, y in zip(weights, s))+(q-2)*min(s)*m-q*m*m


def long_paths(q, length):
    G = interval(q+1, 1)
    for size in (length, length+1):
        G[0].add(len(G))
        for _ in range(size-1):
            G.append({1, 2, len(G)+1})
        G.append(set(range(q+1)))
    return G


def separations():
    total = 0
    for q in range(2, 23):
        for offset in range(3):
            G = long_paths(q, q+2+offset)
            ds = check_graph(G, q)
            I, n = incoming(G), len(G)
            law = [int(x <= q) for x in range(n)]
            check(feedback(G, q, 0) == law, "P on paths")
            kept, law2 = returns(G, q)
            check(len(kept) == 1 and law2 == law, "R on paths")
            check(not dual(G, q, [1]*n), "uniform fails")
            check(sum(row == {0} for row in I) >= 2, "permutation obstruction")
            check(all(t == q+1 if i <= q else t > q+1
                      for i, t in enumerate(scores(G, q, law))), "strict outsider")
            weights = [7*t for t in law]
            weights[-1] += q+1
            check(slot_excess(G, q, weights) == (q-2)*6*(q+1)**2, "price identity")
            mix = [(200*q-1)*n*w+sum(weights) for w in weights]
            check((slot_excess(G, q, mix) > 0) == (q > 2), "positive prices")
            D = 3+offset
            n = (q+1)*D+1
            G = interval(n, D)
            G[0].remove(1)
            ds = check_graph(G, q)
            check(gcd(n, D) == 1 and (q-1)*D < n and
                  all((i+D) % n in G[i] for i in range(n)), "A rotation")
            check(dual(G, q, [1]*n), "uniform passes")
            check(not any(feedback(G, q, i) for i in range(n)), "P fails")
            check(returns(G, q) == ([], []), "R fails")
            for y in range(n):
                middle = [x for x in range(n) if 2 <= ds[x][y] <= q
                          and 2 <= ds[y][x] and ds[x][y]+ds[y][x] <= q+2]
                check(len(middle) >= (q-1)*D, "positive B law")
            for s in range(3):
                check(slot_excess(G, q, [1+(x*x+s*x) % 11 for x in range(n)]) <= 0,
                      "slot prices")
            total += 2
        G = interval(q+1, 1)+[{q+1+y for y in row} for row in interval(q+1, 1)]
        for side in range(2):
            start = side*(q+1)
            G[start].add(len(G))
            G[start+1].add(len(G))
            for _ in range(q+1):
                G.append({len(G)+1})
            G.append({(1-side)*(q+1)})
        kept, law = returns(G, q)
        check(free(G, q) and len(kept) == 2 and dual(G, q, law), "compensation")
        for cycle in kept:
            check(not dual(G, q, [int(x in cycle) for x in range(len(G))]),
                  "individual law fails")
    print("Strong prime comparisons", total, "compensated pairs", 21)


def check_body(G, virtual, k, d):
    check(free(G, k+1), "ordinary freeness")
    for i in range(len(G)):
        check(len(G[i])+len(virtual[i]) >= d, "body floor")
        front, seen = {i}, {i}
        for _ in range(k):
            check(all(not virtual[x] or max(virtual[x]) < i for x in front),
                  "virtual path condition")
            front = set().union(*(G[x] for x in front))-seen
            seen |= front
            if not front:
                break


def fold(G, virtual, k, d):
    check_body(G, virtual, k, d)
    D, loss_set, t0 = 0, set(), 0
    folded, need = [], []
    for row, far in zip(G, virtual):
        t = max(far, default=-1)+1
        low = set(range(t))
        S = low & row
        union = low | row | set().union(*(G[x] for x in S))
        loss = max(0, d-len(union))
        check(loss <= len(S), "fold loss")
        if loss > D:
            D, loss_set, t0 = loss, S, t
        folded.append(union)
        need.append(loss)
    n = len(G)
    for row, m in zip(folded, need):
        row.update(range(n, n+m))
    folded.extend([G[0]]*D)
    check(min(map(len, folded)) >= d and free(folded, k), "folded floor and girth")
    if not D:
        return 0
    indices = {v: i for i, v in enumerate(sorted(loss_set))}
    sub = [{indices[u] for u in G[v] & loss_set} for v in indices]
    holes = [{indices[u] for u in virtual[v] & loss_set} for v in indices]
    e = 2*len(loss_set)+D-t0
    check(min(loss_set) >= D and e >= 2*len(loss_set)+2*D-d, "subbody estimates")
    check_body(sub, holes, k, e)
    if e > 0:
        # Trim while preserving the declared degree and virtual condition.
        for i, row in enumerate(sub):
            sub[i] = set(sorted(row)[:e])
            holes[i] = set(sorted(holes[i])[:e-len(sub[i])])
        return 1+fold(sub, holes, k, e)
    return 1


def embed_body(G, virtual, d, q):
    # A nested loss set. All positions in this routine are zero-based.
    r = len(G)
    b = 2*r-d
    degree = 4*r-d
    t = r+b
    n = t+degree*q+1
    low = set(range(b))
    rows = [set(range(t, t+degree)) for _ in low]
    far = [set() for _ in low]
    for x, row in enumerate(G):
        rows.append(low | {b+y for y in row})
        far.append(low | {b+y for y in virtual[x]})
    rows.extend({t+y for y in row} for row in interval(n-t, degree))
    far.extend(set() for _ in range(n-t))
    rows.append(set(range(b, t)))
    far.append(set(range(t)))
    return rows, far, degree


def ordered_controls():
    count = 0
    for n in range(2, 6):
        pairs = [(i, j) for i in range(n) for j in range(i)]
        for word in range(3**len(pairs)):
            G = [set() for _ in range(n)]
            for i, j in pairs:
                word, c = divmod(word, 3)
                if c == 1:
                    G[i].add(j)
                elif c:
                    G[j].add(i)
            d = min(map(len, G))
            if not d:
                continue
            ds = [distances(G, x) for x in range(n)]
            girth = min(row[i] for i, row in enumerate(ds))
            for q in range(2, girth):
                k = q-1
                R = max(y-x for x in range(n) for y in range(n) if ds[x][y] <= k)
                check(R+1 >= k*d, "small line control")
                if k > 1:
                    m = R+1
                    rows = [set(sorted(row)[:d]) for row in G[:m]]
                    body = [{y for y in row if y < m} for row in rows]
                    far = [{y-m for y in row if y >= m} for row in rows]
                    fold(body, far, k, d)
                count += 1
    for q in range(3, 7):
        G, v, d = [set()], [set()], 0
        for depth in (1, 2):
            G, v, d = embed_body(G, v, d, q)
            check(fold(G, v, q-1, d) >= depth, "nested folds")
    print("Ordered graphs with cutoff", count, "nested bodies", 8)


separations()
ordered_controls()


def contraction(G, team, target):
    # Full-depth model of the simultaneous common-successor rule.
    n = len(G)
    labels = {}
    for v in range(n):
        key = (team[v], target[v]) if target[v] >= 0 else (-1, v)
        if key not in labels:
            labels[key] = len(labels)
    image = [labels[(team[v], target[v]) if target[v] >= 0 else (-1, v)]
             for v in range(n)]
    H = [set() for _ in labels]
    for v in range(n):
        if target[v] < 0:
            H[image[v]] |= {image[y] for y in G[v]}
        else:
            check(target[v] in G[v], "designated exit")
            H[image[v]].add(image[target[v]])
    return H


def geometry_controls():
    compressed = 0
    models = 0
    for q in range(2, 21):
        for D in (1, 2, 4):
            m = q+2
            layers = q*D+1
            G = []
            for i in range(layers):
                for v in range(m):
                    row = {i*m+(v+1) % m}
                    for step in range(1, D+1):
                        a = ((i+step) % layers)*m
                        row.update(range(a, a+m))
                    row.remove(a+(v+i) % m)
                    G.append(row)
            d = D*m
            check(min(map(len, G)) == d and q*m < layers*m+1, "branch degree")
            # Check all shells for a root in each of several different layers.
            for root in (0, m+1, len(G)-1):
                ds = distances(G, root)
                check(ds[root] > q, "branch projection")
                for j in range(1, q-1):
                    X = {x for x, value in enumerate(ds) if value <= j}
                    a = ((root//m+j*D) % layers)*m
                    frontier = sorted(X & set(range(a, a+m)))
                    check(len(frontier) >= m-1, "many last-layer tails")
                    x, y = frontier[:2]
                    cost = len(G[x] & X)+len(G[y] & X)+len((G[x] & G[y])-X)
                    check(cost <= d, "branch codegree")
                check(sum(value < q for value in ds) >= (q-1)*d, "branch ball")
            models += 1
            X = interval(q*D+1, D)
            for ratio in (2, 3, 5):
                team = [v % 2 for v in range(len(X))]
                targets = [min(row, key=lambda y: (y % ratio, y))
                           if v % ratio else -1 for v, row in enumerate(X)]
                folded = contraction(X, team, targets)
                check(free(folded, q) and all(folded), "simultaneous groups")
                compressed += 1
    print("Branching models", models, "common-target contractions", compressed)


def scalars():
    for m in range(1, 129):
        d = F(1, 2*m)
        check(m*d == F(1, 2) and d-m*d*d == F(1, 4*m), "scalar optimum")
        for row in table():
            b1, b2, L = F(row[-4]), F(row[-3]), F(row[5])
            v = (1+m*L*(b1+b2))/(2*m*L*L)
            check(v-m*(L*v-b1)*(L*v-b2) ==
                  (b1+b2)/(2*L)+1/(4*m*L*L)+m*(b1-b2)**2/4, "many sets")
    for k in range(2, 130):
        c = 4-F(1, k)
        for A in (F(1), F(k, 2), F(k-1)):
            b0 = 4-1/A
            check(c/b0-1 >= F(1, 4*k*k), "tie removed")
            for B in (F(k), A+1/b0, A+1/b0+F(1, 100*k*k)):
                if B > k or B < 2:
                    continue
                old = B-1/b0
                # One more iteration, using the larger previous lower bound.
                new = max(A, B-1/(4-1/max(A, old)), (c*B+A-1)/(c+1))
                check(new-old >= F(1, 1600*k**4), "line improvement")
        for p in range(1, 20):
            for b in range(p+1):
                check(2*p*b-b*b-p*p == -(p-b)**2, "incidence square")
    for q in range(2, 401):
        h = 1
        while h*h < q:
            h += 1
        r, m = q+h, 2*(q+h)+1
        u = F(q*(q+1)*m, 1+q*(m+2))
        check(u-q == F(2*q*h, 1+q*(m+2)) and 0 < u-q <= F(h, q),
              "unequal additive scales")
        check(F(q*m, 1+2*q)-q == F(2*q*h, 1+2*q), "whole child gap")
        check(F(q*(2*q+2), 1+2*q)-q == F(q, 1+2*q), "induced gap")
        if q >= 128:
            check(F(1, 32)-2*(2+F(1, q))/m >= F(1, 64), "signed bin")
        for D in (1, 3, 11):
            n = q*D+1
            check(gcd(n, D) == 1 and (D+F(1, q))/n == F(1, q), "tight join")
            for j in range(5):
                child = F(j, 4)
                check((D+child)/n-F(1, q) == (child-F(1, q))/n, "child excess")
        if q >= 3:
            a, b = F(1, q), F(1, q*q)
            check((q-1)*(a+b)+b == 1 and (q-1)*b == a-b, "strip endpoints")
            check((1-F(1, 200*q))**2*(q+F(3, 32)*(q-2)) > q, "positive mix")
    print("Scalar profiles 128, line envelopes 128, tower and slot cutoffs 399")


geometry_controls()
scalars()


def crossing_controls():
    # Two full forward slots and a unit step inside each slot.
    # The old second slot is low. Shift by one slot and use full exits.
    total = 0
    for q in range(10, 43):
        m, n, l = q+1, 2*q+1, q//2
        units = 2*m+1
        blocks = [set(range(i*m, (i+1)*m)) for i in range(n)]
        G = [(blocks[(i+1) % n] | blocks[(i+2) % n] | {i*m+(j+1) % m})
             for i in range(n) for j in range(m)]
        old = G.copy()
        old[0] = blocks[1] | blocks[2]
        od = distances(old, 0)
        i = max(2, l//3)
        u, b = (2*i-1)*m, 2*i*m
        ud, bd = distances(G, u), distances(G, b)
        protected = G.copy()
        protected[b] = G[b]-blocks[2*i]
        restricted = distances(protected, b)
        gain = F(2*(sum(x <= l and y > q-l for x, y in zip(bd, restricted))-1), units)
        check(gain == F(2*(l-1), units), "first-step price")
        for t in range(2, l-i):
            old_low = blocks[2*(i+t-1)]
            front = {v for v in range(len(G)) if od[v] == i+t and ud[v] <= t}
            check(front == blocks[2*(i+t)-1], "intermediate front")
            check(all(ud[v] == t and front <= G[v] for v in old_low), "changed shell")
            check(all(sum(od[y] <= i+t-1 for y in G[v]) == 1
                      for v in old_low), "old internal exits")
            check(all(ud[v] <= t for v in range(len(G)) if i < od[v] < i+t),
                  "earlier shells filled")
            check(all(i < od[v] < i+t for v in range(len(G)) if restricted[v] < t),
                  "protected walk")
            total += 1
    print("Shifted shell comparisons", total)


crossing_controls()
print("All exact checks passed", checks)
