"""Exact finite adversarial checks for report.md. Python 3, standard library."""
from fractions import Fraction as Q
from itertools import combinations, product
from collections import Counter
from math import comb, prod
from random import Random

stats = Counter()


def check(value, *context):
    if not value:
        raise AssertionError(context)


def reverse(a):
    b = [set() for _ in a]
    for i, row in enumerate(a):
        for j in row:
            b[j].add(i)
    return b


def square(a):
    return [row.union(*(a[j] for j in row)) for row in a]


def free4(a):
    ball = square(a)
    return all(i not in row and all(i not in ball[j] for j in row)
               for i, row in enumerate(ball))


def gaps(a, x):
    return comb(len(x), 2) - sum(len(a[v] & x) for v in x)


def fas(a, at, x):
    """Construct the order by cuts and verify its cost directly."""
    if len(x) < 2:
        return list(x)
    for v in sorted(x):
        for g in (a, at):
            close = g[v] & x
            close = close.union(*(g[j] & x for j in close))
            if not close:
                continue
            left = x - close if g is a else close
            right = x - left
            cost = sum(len(a[u] & left) for u in right)
            cross = len(left)*len(right) - cost - sum(len(a[u] & right) for u in left)
            if 2*cost <= cross:
                order = fas(a, at, left) + fas(a, at, right)
                check(2*sum(len(a[u] & set(order[:i])) for i, u in enumerate(order))
                      <= gaps(a, x))
                return order
    check(gaps(a, x) == comb(len(x), 2), x, a)
    return sorted(x)


def profile(a, at, t, d, h, M):
    w = [Q(0)]*len(a)
    p = [max(Q(0), v-h) for v in d]
    S = G = L = floor = Q(0)
    for v, row in enumerate(a):
        order = fas(a, at, row)
        for i, x in enumerate(reversed(order)):
            alpha = max(Q(0), min(Q(1), p[v]-i))
            s, l = len(row & a[x]), len(row & at[x])
            g = d[v]-1-s-l
            check(s >= d[v]+d[x]-len(t[v]) and g >= 0, v, x)
            if not alpha:
                continue
            stats['selected rank incidences'] += 1
            w[x] += alpha
            S += alpha*s
            G += alpha*g
            L += alpha*l
            floor += alpha*(d[v]+d[x]-len(t[v]))
    P = sum(p)
    check(P == sum(w) and all(0 <= z <= D for z, D in zip(w, d)))
    sq = sum(z*z for z in p)
    check(floor <= S <= (sq+M)/2 and S+G <= (sq+3*M)/2)
    check(L <= sum(z*(D-Q(1, 2))-z*z/2 for z, D in zip(w, d)))
    check(S+G+L == sum((D-1)*z for D, z in zip(d, p)))
    E = sum(D*(z-y) for D, z, y in zip(d, p, w))
    check(sum((u-v)**2 + 2*max(0, h-D)*u for D, u, v in zip(d, w, p)) <= 3*M+P)
    b, avg = Q(15, 4), Q(sum(d), len(d))
    V = sum((z-avg)**2 for z in d)
    R = sum((u-v-b*(avg-D))**2/(2*b) + max(0, h-D)*u/b
            for D, u, v in zip(d, w, p))
    check(E <= b*V/2+(3*M+P)/(2*b)-R)
    return E, R


def audit_marks(a, rng):
    n = len(a)
    at = reverse(a)
    d = list(map(len, a))
    check(free4(a) and d == list(map(len, at)))
    t = square(a)
    for i, j in combinations(range(n), 2):
        if j not in t[i] and i not in t[j]:
            if rng.getrandbits(1):
                i, j = j, i
            t[i].add(j)
    tt = reverse(t)
    D, nd = sum(x*x for x in d), sum(d)
    M = sum(gaps(a, row) for row in a)
    check(M == sum(gaps(a, row) for row in at))
    H = sum(len(t[v] & tt[x]) for v, row in enumerate(a) for x in row)
    marked = sum(len(tt[v] & t[x]) for v, row in enumerate(a) for x in row)
    cyc = comb(n, 3) - sum(comb(len(row), 2) for row in t)
    check(H >= (D-nd)//2 + M and H+nd == marked <= cyc)
    check(12*(D+nd+2*M) <= n*(n*n-1))
    h = Q(11*n, 50)
    E1, R1 = profile(a, at, t, d, h, M)
    E2, R2 = profile(at, a, tt, d, h, M)
    phi = sum(z*(2*x-Q(n, 2))-z*z/2 for x in d for z in [max(0, x-h)])
    check(2*phi <= M+E1+E2)
    check(2*phi+R1+R2 <= Q(9, 5)*M+Q(15, 4)*(D-Q(nd*nd, n))+Q(4, 15)*nd)
    check(32*nd < 9*n*n)
    if min(d) == max(d):
        check(18*nd < 5*n*n)
    stats['Eulerian marked graphs'] += 1


def circulant(n, d):
    return [{(i+k) % n for k in range(1, d+1)} for i in range(n)]


def marked_tests():
    rng = Random(148711)
    for n in range(1, 6):
        pairs = list(combinations(range(n), 2))
        for code in product(range(3), repeat=len(pairs)):
            a = [set() for _ in range(n)]
            for key, (u, v) in zip(code, pairs):
                if key == 1:
                    a[u].add(v)
                if key == 2:
                    a[v].add(u)
            stats['oriented graphs'] += 1
            if not free4(a):
                continue
            at = reverse(a)
            fas(a, at, set(range(n)))
            stats['4-free orders'] += 1
            if list(map(len, a)) == list(map(len, at)):
                audit_marks(a, rng)
    for n in range(5, 42):
        a = circulant(n, (n-1)//4)
        audit_marks(a, rng)
        for _ in range(2):
            # Deleting cycles preserves balance and introduces degree variance.
            path = [next(i for i in range(n) if a[i])]
            while True:
                v = rng.choice(sorted(a[path[-1]]))
                if v in path:
                    cycle = path[path.index(v):]+[v]
                    for i, j in zip(cycle, cycle[1:]):
                        a[i].remove(j)
                    break
                path.append(v)
            audit_marks(a, rng)
            if not any(a):
                break
    for blocks, width in [(5, 5), (5, 9), (9, 5)]:
        a = []
        for v, row in enumerate(circulant(blocks, (blocks-1)//4)):
            for inner in circulant(width, v % ((width-1)//4+1)):
                a.append({y*width+j for y in row for j in range(width)}
                         | {v*width+j for j in inner})
        audit_marks(a, rng)


def polynomial_tests():
    b, h, m, rho = Q(15, 4), Q(11, 50), Q(1, 2), Q(7, 25)
    check(b*(rho-h) > h and rho-h == m-2*h)
    for d in (rho, Q(9, 32), Q(3, 10), Q(1, 2)):
        for D in (Q(i, 400) for i in range(201)):
            z, t = max(0, D-h), max(0, h-D)
            for j in range(17):
                w = D*Q(j, 16)
                R = (w-z-b*(d-D))**2/(2*b) + t*w/b
                phi = z*(2*D-m)-z*z/2
                affine = Q(3, 2)*D*D-(m+h)*D+m*h-h*h/2
                check(phi+R >= affine)
                if t:
                    g = d-h
                    check(R == t*g+(1-1/(2*b))*t*t+(w-b*(g+t)+t)**2/(2*b))
                stats['clipping tests'] += 1
    check(m*h-h*h/2 > 0)  # False clipping inequality at D=0 without R
    K = Q(1, 2)+3/(2*b)
    check(K == Q(9, 10))
    check(1+3/K == Q(13, 3) and 2*(m+h)/K == Q(8, 5))
    check(2*(m*h-h*h/2)/K-Q(1, 12) == Q(161, 1500))
    check(1-1/(K*b) == Q(19, 27) and 1+(3-b)/K == Q(1, 6))
    poly = lambda x: Q(13, 3)*x*x-Q(8, 5)*x+Q(161, 1500)
    check(poly(rho) < 0 < poly(Q(9, 32)) == Q(41, 384000))
    check(poly(Q(120, 650)) + Q(13, 3)*Q(3935, 650**2) == 0)
    check(2*Q(13, 3)*Q(120, 650) == Q(8, 5))
    check(Q(5, 18)**2+2*(2*Q(5, 18)-m)**2 == Q(1, 12))


def bits(m):
    while m:
        low = m & -m
        yield low.bit_length()-1
        m -= low


def union(sets):
    s = 0
    for x in sets:
        s |= x
    return s


def host_test():
    # Active maximal pairs only. Never store the large final adjacency matrix.
    rows = [sum(1 << j for j in row) for row in circulant(7, 2)]
    for level in range(1, 7):
        rights = {(1 << len(rows))-1}
        for row in rows:
            rights.update({r & row for r in rights})
        pairs = []
        for u in sorted(rights-{0}):
            t = sum(1 << i for i, r in enumerate(rows) if r & u == u)
            if t:
                pairs.append((t, u))
        members = [0]*len(rows)
        for j, (t, u) in enumerate(pairs):
            for i in bits(t):
                members[i] |= 1 << j

        def successors():
            for i, (t, u) in enumerate(pairs):
                row = union(members[j] for j in bits(u))
                check(row and not (row >> i) & 1)
                yield row
        if level < 6:
            rows = list(successors())
            count = sum(x.bit_count() for x in rows)
        else:
            count = sum(x.bit_count() for x in successors())
        print('q=3 active level', level, 'vertices', len(pairs), 'arcs', count)
    check((len(pairs), count) == (22299, 9612344))


def branch_test(q):
    """All windows on the two return paths after the common segment."""
    p, k, period = 2*q+1, 2*q, 4*q+2

    def steps(i, j):
        if i == j:
            return [2]*(q+1)
        return ([1]*q+[2]) if i else [1]*(q+1)

    def color(t, i, j):
        if t < q-1:
            return color(t+period, 0, i)
        if t <= k:
            return (i*q+sum(steps(i, j)[:t-q+1])) % p
        g = period+q-1-k
        x = (j*q-(1+j*q)-g) % p
        check(0 <= x <= g)
        return (1+j*q+(t-k)+min(x, t-k)) % p

    def vertex(t, i, j):
        u = t % period
        return u, (-1 if u < q else (i if t < 0 else j))
    table = {}
    for i, j in product(range(2), repeat=2):
        for t in range(period):
            h = tuple(vertex(s, i, j) for s in range(t-k, t+1))
            col = color(t, i, j)
            check(table.setdefault(h, col) == col)
            nxt = color(t+1, i, j) if t+1 < period else color(0, j, 0)
            check((nxt-col) % p in (1, 2))
            stats['branch window shifts'] += 1
    sums = [sum(steps(i, j)) for i, j in product(range(2), repeat=2)]
    check(sums[0]-sums[1]-sums[2]+sums[3] == p)
    for r in range(q-1, k+1):
        if r == q-1:
            # Only nonnegative four-slack vectors with sum at most one can work.
            options = [z for z in product(range(3), repeat=4)
                       if 2*(k-r)-sum(z) > 0 and (2*(k-r)-sum(z)) % p == 0]
            check(len(options) == 4 and all(sum(z) == 1 for z in options))
        else:
            check(2*(k-r) < p)


def projective_tests():
    for q in range(3, 55):
        p = 2*q+1
        for ell in range(1, q):
            r = q-1-ell
            for m in (1, 2, 3, 7, 97):
                check(m*p-2-2*r == (m-1)*p+2*ell+1)
                check(-2-2*r == -p+2*ell+1)
                check(2*(q+1)+(m-2)*p >= 1)
                stats['opposite lift tests'] += 1
        branch_test(q)
    for q in range(3, 8):
        p = 2*q+1
        for mask in range(1, 1 << p):
            S = set(bits(mask))
            f = {i: max([s for s in (1, 2) if (i+s) % p in S], default=0) for i in S}
            if 0 in f.values():
                continue
            path = []
            x = min(S)
            while x not in path:
                path.append(x)
                x = (x+f[x]) % p
            cyc = path[path.index(x):]
            h, rem = divmod(sum(f[i] for i in cyc), p)
            mult = Counter((i+j) % p for i in cyc for j in range(1, f[i]+1))
            check(not rem and all(mult[i] == h for i in range(p)) and p*h <= 2*len(cyc))
            stats['circle choice cycles'] += 1


def rounds(n):
    t = 0
    while n > 6:
        n = 2*(n-1).bit_length()
        t += 1
    return t


def thin(word, q, n):
    """Run local thinning on a periodic input with a valid seam."""
    N = len(word)
    keep = set(range(N))
    r = 1
    while r < q+1:
        R = min(2*r, q+1)
        order = sorted(keep)
        nxt = {i: j for i, j in zip(order, order[1:]+order[:1]) if (j-i) % N < R}
        prev = {j: i for i, j in nxt.items()}
        labels = {i: word[i] for i in keep}
        for _ in range(rounds(n)):
            new = {}
            for i in keep:
                diff = labels[i] ^ labels[nxt[i]] if i in nxt else 1
                check(diff)
                bit = (diff & -diff).bit_length()-1
                new[i] = 2*bit+((labels[i] >> bit) & 1)
            check(all(new[i] != new[j] for i, j in nxt.items()))
            labels = new
        check(max(labels.values()) < 6)
        retained = set()
        for color in range(6):
            retained.update(i for i in keep if labels[i] == color
                            and nxt.get(i) not in retained and prev.get(i) not in retained)
        order = sorted(retained)
        for i, j in zip(order, order[1:]+order[:1]):
            g = (j-i) % N or N
            check(R <= g < 4*R)
            if g >= 2*R:
                retained.add((i+g//2) % N)
        order = sorted(retained)
        for i, j in zip(order, order[1:]+order[:1]):
            check(R <= ((j-i) % N or N) < 2*R)
        stats['thinning phases'] += 1
        keep, r = retained, R
    total = []
    for i, j in zip(order, order[1:]+order[:1]):
        g = (j-i) % N or N
        total.extend([2]*(2*q+1-g)+[1]*(2*g-2*q-1))
        check(sum(total) % (2*q+1) == 0)
    check(len(total) == N)


def thinning_tests():
    rng = Random(20261224)
    for q in range(3, 32):
        for n in [q+1, 2*q+1, 3*q+1, 8*q+7]:
            labels = list(range(n))
            for _ in range(3):
                rng.shuffle(labels)
                thin(labels*5, q, n)
            word = []
            for _ in range(10):
                for j in range(2):
                    block = list(range(j*n, (j+1)*n))
                    rng.shuffle(block)
                    word.extend(block)
            thin(word, q, 2*n)
        r = (q+1)//2
        check(3*r <= 2*q+1 <= 5*r)
    for n in range(7, 10001):
        check(2*(n-1).bit_length() < n)


def interval_tests():
    # Include intervals wrapping several times, and test the compression
    # step on every labeled edge with one source left endpoint normalized.
    for m in range(1, 31):
        for u in range(m+1):
            for v in range(m+1):
                for c in range(u-v+1, 3):
                    # [0,u] fits in W([c,c+v]).
                    lo, hi = c, c+v
                    if v == m:
                        if 0 == c-2:
                            hi -= 1
                        else:
                            lo += 1
                    check(c <= lo <= hi <= c+v and hi-lo < m)
                    check(lo-2 <= 0 and u <= hi-1)
                    stats['trimming tests'] += 1
    # Delayed base-circle colorings have vanishing mixed differences.
    for q in range(3, 10):
        p = 2*q+1
        for history_len in (2*q-1, 2*q, 3*q, 4*q+3):
            for memory in (0, q-1, q, history_len):
                # Delayed copy of a base coloring of L^k(C). A starting
                # history is specified by the k steps ending at residue zero.
                delay = min(memory, history_len)
                words = [[1]*history_len, [2]*history_len,
                         [1+i%2 for i in range(history_len)]]
                for a, b, x, y in product(words, repeat=4):
                    def T(h, f):
                        z = -sum(h)
                        residues = [z % p]
                        for step in h+f:
                            z += step
                            residues.append(z % p)
                        colors = residues[history_len-delay:2*history_len-delay+1]
                        return sum((v-u) % p for u, v in zip(colors, colors[1:]))
                    check(T(a, x)+T(b, y) == T(a, y)+T(b, x))
                    check(T(a, x) % p == (sum(x[:history_len-delay]) +
                                         sum(a[history_len-delay:])) % p)
                    stats['delayed rectangles'] += 1


def det(a):
    a = [[Q(x) for x in row] for row in a]
    ans = Q(1)
    for i in range(len(a)):
        j = next((r for r in range(i, len(a)) if a[r][i]), None)
        if j is None:
            return Q(0)
        if i != j:
            a[i], a[j] = a[j], a[i]
            ans *= -1
        ans *= a[i][i]
        for r in range(i+1, len(a)):
            factor = a[r][i]/a[i][i]
            a[r] = [x-factor*y for x, y in zip(a[r], a[i])]
    return ans


def word_tests():
    # Direct enumeration of row counts and a cyclic transfer-matrix check.
    # In the first sum, a_i counts how many letters are the second successor
    # of i. Fixed column totals force the other counts.
    for q in (3, 4, 5):
        p = 2*q+1
        for step in (1, 2, 3):
            h = q*step+1
            a = circulant(h, step)
            mat = [[int(j in row) for j in range(h)] for row in a]
            check((-1)**(h+1)*det(mat) == step)
            stats['determinants'] += 1
        for m in (0, 1, 2):
            # Each row i uses a_i copies of i+2 and m-a_(i-1) of i+1.
            count = sum(prod(comb(m+x[j]-x[j-1], x[j]) for j in range(p))
                        for x in product(range(m+1), repeat=p))
            # Transfer matrix for the cyclic product of interleaving counts.
            mat = [[comb(m+b-a, b) for b in range(m+1)] for a in range(m+1)]
            acc = [[int(i == j) for j in range(m+1)] for i in range(m+1)]
            for _ in range(p):
                acc = [[sum(x*y for x, y in zip(row, col)) for col in zip(*mat)]
                       for row in acc]
            check(count == sum(row[i] for i, row in enumerate(acc)))
            for t in (Q(1, 2*p+1), Q(1, 3), Q(2)):
                z = count/(2+t)**(p*(m+1))
                check(2*z*((1+t)**q*(1+t/2))**(m+1) <= 1)
                stats['base word bounds'] += 1


if __name__ == '__main__':
    polynomial_tests()
    marked_tests()
    projective_tests()
    thinning_tests()
    interval_tests()
    word_tests()
    host_test()
    for name, count in sorted(stats.items()):
        print(name, count)
    print('PASS (exact finite checks only)')
