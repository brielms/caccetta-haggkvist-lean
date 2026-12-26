"""Exact deterministic regression checks. No external inputs."""
from fractions import Fraction as F
from itertools import combinations, product
from math import comb
from resource import RUSAGE_SELF, getrusage


def circ(n, steps):
    return [{(x + i) % n for i in steps} for x in range(n)]


def union(O, X):
    return {z for x in X for z in O[x]}


def free(O, q):
    for x in range(len(O)):
        row = {x}
        for _ in range(q):
            row = union(O, row)
            if x in row:
                return False
    return True


def stationary(O, w):
    n = len(O)
    V = range(n)
    P = [[F(w[y], sum(w[z] for z in O[x])) if y in O[x] else F(0)
          for y in V] for x in V]
    A = [[P[j][i] - (i == j) for j in V] + [F(0)] for i in V]
    A[-1] = [F(1)] * (n + 1)
    for j in V:
        r = next(i for i in range(j, n) if A[i][j])
        A[j], A[r] = A[r], A[j]
        A[j] = [a / A[j][j] for a in A[j]]
        for i in V:
            if i != j and A[i][j]:
                A[i] = [a - A[i][j] * b for a, b in zip(A[i], A[j])]
    mu = [row[-1] for row in A]
    assert sum(mu) == 1 and min(mu) >= 0
    assert all(sum(mu[x] * P[x][z] for x in V) == mu[z] for z in V)
    return mu, P


def missing(r):
    return sum(max(2, (i+2)//2) for i in range(1, r+1))


def audits(O):
    n = len(O)
    V = set(range(n))
    d = len(O[0])
    assert all(len(row) == d for row in O) and free(O, 3)
    I = [{x for x in V if y in O[x]} for y in range(n)]
    N = [union(O, row) - row for row in O]
    Q = [row & {z for z in V if x in N[z]} for x, row in enumerate(N)]
    var = sum((len(row) - d)**2 for row in I)
    S = B = L = excess = uncovered = seconds = twins = 0
    mu, _ = stationary(O, [1]*n)
    sig = sum(a*a for a in mu)
    arc = opp = mixed = rest = correction = F(0)
    for x in V:
        R = O[x]
        m = comb(d, 2) - sum(len(R & O[w]) for w in R)
        r = min(len(R & O[w]) for w in R)
        S += 2*m
        assert m >= missing(r)
        assert r < 2 or m > 2*r
        # Count complete triples independently of their source.
        complete = sum(all(a in O[b] or b in O[a] for a,b in combinations(S, 2))
                       for S in combinations(R, 3))
        forks = sum(a not in O[b] and b not in O[a] for w in R
                    for a,b in combinations(R & O[w], 2))
        assert sum(comb(len(R & O[w]), 2) for w in R) == complete + forks
        assert sum(len(R & O[w])**2 for w in R) >= (
            sum(j*j for j in range(d)) - (2*d-3)*m)
        assert r >= d - len(N[x]) >= 2*d + 1 + len(I[x]) - n
        seconds += 2*len(N[x]) - len(Q[x]) - d
        for w in R:
            a, c = len(R & O[w]), len(R & I[w])
            s = len(R - {w} - O[w] - I[w])
            assert s == d - 1 - a - c
            e = len(N[x] - O[w] - I[w])
            l = len(N[x] - Q[x] - I[w])
            p = min(len(R & O[u]) for u in (R & O[w]) | {w})
            assert a - e <= p
            B += s - a + e
            L += l
            arc += mu[x]*mu[w]*s
            mixed += mu[x]*mu[w]*(s - a + e + l)
            correction += mu[x]*mu[w]*(c - a)
            for z in N[x] - I[w]:
                correction += mu[x]*(mu[z]-mu[w])*(2-(z in Q[x]))
        for z in V - {x} - R - I[x]:
            a = len(R & O[z])
            M = a + len(R & I[z]) + len(O[z] & I[x])
            excess += M - d - 1
            opp += mu[x]*mu[z]*(d+1-M)
            if z not in N[x] and x not in N[z]:
                twins += a
                uncovered += d-a
                rest += mu[x]*mu[z]*(d-a)
        if r == 1 and len(N[x]) == d-1:
            low = {v for v in R if len(R & O[v]) == 1}
            for y in low:
                for u in O[y] & low:
                    if O[u] & low:
                        assert len(N[y]) + min(len(O[y] & O[w]) for w in O[y]) > d
    gap = n*(n-3*d-1)
    assert (d+1)*gap == 2*S - excess + var
    assert d*gap == var + B + L + uncovered
    assert d*seconds + twins == var + B + L
    assert (d+1)*(1-(3*d+1)*sig) == 2*arc + opp
    assert d*(1-(3*d+1)*sig) == mixed + rest + correction
    return var, B, L, excess, correction


def profile():
    n, d = 233, 80
    types = [(40, 53, 26, 0), (40, 26, 53, 0),
             (40, 53, 0, 26), (40, 26, 0, 53), (72, 0, 45, 45), (1, d, 0, 0)]
    assert sum(m for m, *_ in types) == n
    for j in (1, 2, 3):
        assert sum(t[0]*t[j] for t in types) == d*d
        assert sum(t[0]*t[j]**2 for t in types) == 285200
    assert sum(m*(d-1-a-c) for m,a,c,_ in types[:2]) == 0
    assert all(a >= 26 for _, a, *_ in types[:2])
    assert missing(26) > 0 and 72*(90-81) == (d+1)*(3*d+1-n)
    assert 40*(26-18) + 40*(53-45) == d*8
    assert 72*45 == d*d - 40*(26+53)
    assert sum(i*i for i in range(d)) == 167480
    assert sum(m*a*a for m,a,*_ in types[:2]) == 139400
    assert missing(26) == 196
    print("Pair relaxation: m=0, r=26, missing-pair floor", missing(26))


def matmul(A, B):
    return [[sum(a*b for a,b in zip(row, col)) for col in zip(*B)] for row in A]


def ge_scalar(base, coeff, q):
    # Exact sign of base + coeff*C_* after rationalizing C_*.
    a = base + F(2*q*(2*q+1), q-1)*coeff
    b = -F(4*q*q, q-1)*coeff
    if a >= 0 and b >= 0:
        return True
    if a < 0 and b <= 0:
        return False
    if a >= 0:
        return a*a >= b*b*F(q+1, q)
    return b*b*F(q+1, q) >= a*a


def pair_mean(O, w, q):
    # Audit the holding-kernel mean and diagonal formula. Its row caps
    # are only assumed under a violation, never on this sample.
    n = len(w)
    W = sum(w)
    v = [F(a,W) for a in w]
    mu, P = stationary(O, w)
    law = [mu[i]/(1-v[i]) for i in range(n)]
    law = [a/sum(law) for a in law]
    Q = [[(1-v[i])*x+(i==j)*v[i] for j,x in enumerate(row)]
         for i,row in enumerate(P)]
    assert all(sum(law[i]*Q[i][j] for i in range(n)) == law[j] for j in range(n))
    mass = sum(a*a/b for a,b in zip(law,v))
    R = matmul([[x/v[j] for j,x in enumerate(row)] for row in Q], list(zip(*Q)))

    def mean(M):
        return sum(law[i]*law[j]*x for i,row in enumerate(M) for j,x in enumerate(row))

    assert mean(R) == mass
    power = Q
    total = mean(R)
    for r in range(2, q//2+2):
        power = matmul(power,Q)
        S = [[x/v[j] for j,x in enumerate(row)] for row in power]
        assert all(S[i][i] == v[i]**(r-1) for i in range(n))
        assert mean(S) == mass
        total += (1 if r == 2 and q % 2 == 0 else 2)*mean(S)
    assert total == q*mass


def probability(O, w, q):
    n = len(O)
    V = range(n)
    assert free(O, q)
    mu, P = stationary(O, w)
    s = [sum(w[z] for z in row) for row in O]
    t = min(w[x]+q*s[x] for x in V)
    W = sum(w)
    A = [[int(z in row) for z in V] for row in O]
    h = [A]
    for _ in range(1, q):
        h.append(matmul(P, h[-1]))
    sig = sum(x*x for x in mu)
    p = sum(mu[x]*mu[z] for x in V for z in O[x])
    G = p-sig
    g = matmul(P, list(zip(*A)))
    assert sum(mu[x]*mu[z]*g[x][z] for x in V for z in V if x != z) == G
    GA = sum(mu[x]*mu[z]*(g[x][z]+g[z][x]) for x in V for z in O[x])
    beta = F(2*min(s), min(s)+max(s))
    for M in h:
        assert sum(mu[x]*mu[z]*M[x][z] for x in V for z in V) == p
        assert not any(M[x][x] for x in V)
    T = H = slack = E = F(0)
    for x in V:
        for z in V:
            if x == z:
                continue
            m = mu[x]*mu[z]
            f = [M[x][z] if i % 2 == 0 else M[z][x] for i,M in enumerate(h, 1)]
            T += m*(sum(f)-max(f))
            H += m*int(any(f[::2]) and any(f[1::2]))
            slack += m*(1-max(f))
            for b in (q//2, (q+1)//2):
                v = [M[x][z] for M in h[:b]]
                E += m*(sum(v)-max(v))
    assert 1-sig-q*p == slack - T
    assert slack >= beta*(G-GA/2) + (q % 2 == 0)*sig
    assert 1-sig-q*p >= beta*(G-GA)-E
    assert ge_scalar(sig + q*p - F(t,W), G, q)
    gain = max(beta*(G-GA/2) + (q % 2 == 0)*sig - T, beta*(G-GA)-E)
    assert ge_scalar(1 - F(t,W) - gain, G, q)
    assert ge_scalar(F(1, 2*(q-1)), -1, q)
    assert ge_scalar(-F(72, 169*(q-1)), 1, q)
    pair_mean(O, w, q)
    return tuple(n*v for v in (G, GA, T, H, E))


def direct4(m):
    n = 47*m
    steps = range(4*m, 10*m+1)
    O = circ(n, steps)
    assert free(O, 4)
    paths = [[int(j in steps) for j in range(n)]]
    for _ in range(2):
        paths.append([sum(paths[-1][(j-i) % n] for i in steps) for j in range(n)])
    assert all(2*(2+4*paths[1][z]) < n for z in steps)
    tests = 0
    for z in range(1, n):
        if any(row[z] for row in paths) and any(row[-z] for row in paths):
            tests += 1
            a = len(O[0] & O[z])
            c = paths[1][z]+paths[1][-z]
            e = paths[2][z]+paths[2][-z]
            assert not a and 17*m <= z <= 30*m
            assert (4*a+2*c)*n + 12*c + 16*e < n*n
    assert tests == 13*m+1
    assert all(paths[1][z] and paths[2][-z] for z in range(17*m, 20*m+1))


def dense_core():
    C = circ(4, [1])
    total = 0
    for contacts in product((-1, 0, 1), repeat=4):
        if contacts.count(0) != 1 or not (-1 in contacts and 1 in contacts):
            continue
        O = [row.copy() for row in C]+[set()]
        for i,a in enumerate(contacts):
            if a == 1:
                O[4].add(i)
            elif a == -1:
                O[i].add(4)
        if not free(O, 3):
            continue
        low = {i for i,row in enumerate(O) if len(row)==1}
        assert any(O[u] & low for v in low for u in O[v] & low)
        total += 1
    assert total == 8
    print("Dense terminal cores: C4 and", total, "marked mixed attachments")


def cut_checks():
    # Enumerate every nonempty subset of small examples and test the
    # exterior correspondence. Include unequal outdegrees and a true cut.
    graphs = [circ(11, (1,2)), circ(13, (1,2,3)), circ(10, (1,2))]
    graphs[2][0].remove(2)
    # A regular example with minimum boundary d-1 and a nontrivial fragment.
    graphs.append([{((i+1)%4)*4+j for j in range(4)} | {i*4+(z+1)%4}
                   for i in range(4) for z in range(4)])
    cuts = 0
    for O in graphs:
        n = len(O)
        d = min(map(len,O))
        V = (1 << n)-1
        fw = [(1 << i) | sum(1 << j for j in row) for i,row in enumerate(O)]
        rv = [sum(1 << j for j,R in enumerate(fw) if (R >> i)&1) for i in range(n)]

        def image(X, rows):
            Y = 0
            while X:
                bit = X & -X
                Y |= rows[bit.bit_length()-1]
                X -= bit
            return Y

        k = min((Y ^ X).bit_count() for X in range(1,V)
                if (Y := image(X,fw)) != V)
        assert k >= d-1
        for X in range(1,V):
            Y = image(X,fw)
            if Y != V and (Y ^ X).bit_count() == k:
                assert image(V ^ Y,rv) == V ^ X
                cuts += 1
        for q in range(3,6):
            if free(O, q):
                assert n >= q*d+1
    assert k == 4
    # Integer implications only. No claim of graph enumeration at these d.
    cases = 0
    for d in range(2, 101):
        k = d-1
        for p in range(1, d+1):
            f = d+p
            assert 5*d - f - 3*k == d-p+3
            assert (d-p+3)+k-1 < 2*d+1
            assert f+3*d+1-(5*d-(k-1)) == p-1
            assert f+3*d+2-(5*d-(k-1)) == p
            assert f > d-p+2 or p == 1
            for tau in range(max(0, p-3)):
                rmax = p-3-tau
                assert d-tau-(d-p+2) > rmax
            cases += 1
    print("Cuts:", cuts, "minimum cuts as vertex sets,", cases, "q=5 size pairs")


def main():
    cut_checks()
    profile()
    dense_core()
    count = 0
    for d in range(1, 13):
        for n in (3*d+1, 3*d+3):
            audits(circ(n, range(1, d+1)))
            count += 1
        if d >= 2:
            O = circ(3*d+5, range(1, d+1))
            O[0].remove(d)
            O[0].add(d+1)
            v, _, _, _, corr = audits(O)
            assert v == 2
            count += 1
    O = [{(i+1)%4*4 + j for j in range(4)} | {i*4+(k+1)%4}
         for i in range(4) for k in range(4)]
    assert audits(O)[3] == 8*16
    for d in (4, 7, 12):
        n = 3*d+4
        O = circ(n, range(1,d+2))
        for i,row in enumerate(O):
            row.remove((i+d+(-1 if (i+d+1)%n in (0,1) else 1)) % n)
            assert all((i+j)%n in row for j in range(1,d-1))
        assert {z for z in range(n) if sum(z in row for row in O) > d} == {0,1}
        assert 1 in O[0] and audits(O)[0] == 4
        count += 1
    print("Coupled identities:", count+1, "graphs including irregular and tight substitution")
    witness = probability(circ(17, [1,2,3]), [1]*17, 4)
    assert witness == (2,2,F(44,27),5,2)
    assert not ge_scalar(witness[2]-2, 2, 4) and F(10,17) > F(1,2)
    print("Z17 q=4, n times (G, GA, T, H, E):", witness)
    for q in range(3, 10):
        O = circ(2*q+3, [1,2])
        probability(O, [1]*len(O), q)
        probability(O, [1+(i*13+q)%7 for i in range(len(O))], q)
    for m in (2,3,5):
        direct4(m)
    print("Weighted tests: 14 further instances and three q=4 family members")
    peak = getrusage(RUSAGE_SELF).ru_maxrss
    assert peak*1024 < 600_000_000
    print("PASS, peak Python RSS (KiB)", peak)


if __name__ == "__main__":
    main()
