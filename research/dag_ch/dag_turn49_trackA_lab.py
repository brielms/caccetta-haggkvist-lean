"""Exact checks for Turn 49, Track A. Run with Python -B and assertions enabled.
The moment certificate is stored as integer factors. Its verifier only needs
the standard library and enumerates all admissible labeled colorings.
"""
if not __debug__:
    raise RuntimeError("Run without -O so that all certificates are checked.")


# Section 1. Keys are (kind, ij, ik, jk). Subtract these multipliers.
# Gram columns are indexed by 5*ik + jk.
S1_SCALE = 10000000000
S1_MULT = {
    (0, 0, 0, 0): -235966030,
    (0, 0, 0, 1): -808049401,
    (0, 0, 0, 3): -4509849829,
    (0, 0, 1, 0): -5821407404,
    (0, 0, 1, 1): -8801713214,
    (0, 0, 1, 2): 16189757914,
    (0, 0, 1, 3): -15848255701,
    (0, 0, 1, 4): 7796090690,
    (0, 0, 2, 0): 7665338442,
    (0, 0, 2, 1): 6954685646,
    (0, 0, 2, 2): -15746136126,
    (0, 0, 2, 4): -24968260547,
    (0, 0, 3, 0): -7244717852,
    (0, 0, 3, 1): -8005557287,
    (0, 0, 3, 2): 16380252374,
    (0, 0, 3, 3): -12911486874,
    (0, 0, 3, 4): 9015988017,
    (0, 0, 4, 0): 11076287314,
    (0, 0, 4, 1): 7457876977,
    (0, 0, 4, 2): -15425271175,
    (0, 0, 4, 3): 4846389108,
    (0, 0, 4, 4): -23386954552,
    (0, 1, 1, 0): -5911027776,
    (0, 1, 1, 1): 7603520817,
    (0, 1, 1, 3): 357791416,
    (0, 1, 2, 0): -114395232,
    (0, 1, 2, 2): -24931965735,
    (0, 1, 3, 0): -17742534385,
    (0, 1, 3, 2): 7269931573,
    (0, 1, 4, 2): -26160213520,
    (0, 2, 2, 0): 5889108183,
    (0, 2, 2, 1): -11807773751,
    (0, 2, 2, 3): -16017156341,
    (0, 2, 3, 0): -7364193549,
    (0, 2, 3, 1): -28001365004,
    (0, 2, 4, 0): 7770299184,
    (0, 2, 4, 1): -15113926142,
    (0, 3, 3, 0): -10820002057,
    (0, 3, 4, 0): -6779490380,
    (0, 4, 4, 0): 4380272297,
    (1, 0, 2, 3): -535545036,
    (1, 0, 2, 4): -1128202120,
    (1, 2, 2, 0): -817189560,
    (1, 2, 2, 3): -89312481,
    (2, 1, 1, 1): -3262498371,
    (2, 1, 1, 3): -1407494516,
    (2, 1, 1, 4): -1545734856,
    (2, 3, 1, 1): -5788276579,
}
S1_GRAM = [
    ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24], [
        [0,4,6,-1,0,-4,0,4,0,-4,-6,-4,0,-5,-1,1,0,5,0,-1,0,4,1,1,0],
        [-1,-7,0,0,-1,-7,2,-1,0,-2,0,-1,10,3,0,0,0,3,2,-1,-1,-2,0,-1,-7],
        [-18,-6,-1,1,10,-6,36,8,0,-14,-1,8,4,-23,-1,1,0,-23,-18,5,10,-14,-1,5,5],
        [5,26,-38,-2,19,26,-39,2,0,2,-38,2,50,-36,-5,-2,0,-36,33,10,19,2,-5,10,-16],
        [0,42,33,-11,-31,-42,0,-50,0,42,-33,50,0,-2,-4,11,0,2,0,37,31,-42,4,-37,0],
        [0,-22,23,34,-48,22,0,7,-2,82,-23,-7,0,-32,8,-34,2,32,0,-110,48,-82,-8,110,0],
        [-47,42,-21,7,7,42,66,0,3,95,-21,0,109,33,13,7,3,33,-66,-66,7,95,13,-66,65],
        [0,63,-45,38,-114,-63,0,122,0,13,45,-122,0,69,-14,-38,0,-69,0,36,114,-13,14,-36,0],
        [-7,97,111,75,-135,97,14,-49,-4,-40,111,-49,55,-94,15,75,-4,-94,15,-69,-135,-40,15,-69,-70],
        [33,132,43,-156,219,132,132,-81,-8,-62,43,-81,-115,50,-84,-156,-8,50,30,-210,219,-62,-84,-210,-307],
        [47,40,-63,-45,-128,40,-131,18,-12,-231,-63,18,158,95,-534,-45,-12,95,-249,-69,-128,-231,-534,-69,246],
        [0,-120,33,-69,-282,120,0,-71,29,-185,-33,71,0,-22,680,69,-29,22,0,45,282,185,-680,-45,0],
        [70,1205,-240,1588,1315,1205,-756,-709,2630,-2738,-240,-709,999,1667,1825,1588,2630,1667,-950,40,1315,-2738,1825,40,1292],
        [0,3301,-2656,-2683,1661,-3301,0,415,-5788,1257,2656,-415,0,-412,1845,2683,5788,412,0,-1466,-1661,-1257,-1845,1466,0],
        [-4617,2305,6473,-5551,1237,2305,983,-1476,920,23,6473,-1476,4534,1053,-827,-5551,920,1053,5911,4810,1237,23,-827,4810,4951],
        [0,10199,-10131,-10815,2933,-10199,0,186,19546,2979,10131,-186,0,-2282,2720,10815,-19546,2282,0,-6062,-2933,-2979,-2720,6062,0],
        [13649,-9860,1021,-34567,-12780,-9860,-15898,5510,36839,4413,1021,5510,-35,-17728,8681,-34567,36839,-17728,-21471,-12228,-12780,4413,8681,-12228,701],
        [-9697,21142,-29968,-34428,-32104,21142,18131,13991,-27722,-27669,-29968,13991,-3267,16440,28644,-34428,-27722,16440,6689,-2271,-32104,-27669,28644,-2271,5778],
        [0,-22862,-24536,-53345,-64210,22862,0,-28474,-15387,-40430,24536,28474,0,-12823,-47356,53345,15387,12823,0,-20126,64210,40430,47356,20126,0],
    ]),
    ([0,1,2,3,4,5,6,7,8,9,10,12,15,17,20,22], [
        [-1,-2,0,0,0,0,-2,-2,0,0,-3,-2,0,0,0,0],
        [-6,8,6,0,0,0,-4,6,0,0,1,-8,0,2,5,0],
        [-10,-3,-12,-1,0,0,-12,-1,1,1,15,-6,-1,-3,-13,-1],
        [-20,-1,44,13,0,34,12,-47,4,4,16,-1,-1,22,-21,26],
        [-92,35,-9,-70,0,-11,-8,-48,-1,2,-10,96,-4,26,33,-72],
        [35,76,10,-201,1,-11,36,-37,5,4,-35,-60,-5,-76,-69,74],
        [-13,23,-33,20,0,179,-26,-14,37,44,-5,10,2,-167,104,0],
        [-424,-233,18,11,-2,-170,259,223,-55,-51,10,123,-8,-215,73,388],
        [-149,692,382,584,8,-94,-653,184,-349,-355,-721,722,2187,-646,-1054,85],
        [429,-1201,865,-1147,1479,726,-1255,890,4682,-4589,323,795,209,417,238,376],
        [-2827,8976,-17973,3392,30845,4776,6483,-4334,-5475,-3301,-4380,-4252,4918,10309,4293,8680],
        [1498,-16537,11890,-6756,11330,-12253,27813,-17190,-6520,-10906,30308,-23192,33892,-16836,17844,-30387],
        [-11822,-9529,24980,-3619,28494,44076,21394,39193,-50842,-38120,-14789,-683,-41592,-16706,-48446,-49779],
        [-2947,-12206,56799,12892,99322,-47810,-15333,11766,64151,99823,-7929,12906,-23642,-39450,-31151,-28678],
    ]),
    ([0,1,2,3,4,5,6,10,12,15,20], [
        [-16,1,0,-2,-1,-1,-16,2,-15,0,-2],
        [0,52,0,24,74,8,21,38,-23,68,28],
        [-74,67,1,-214,83,-60,87,-129,-20,-87,166],
        [276,6,-17,33,116,232,-40,-110,-296,-192,-10],
        [777,311,1154,510,-737,-772,-786,-2133,-322,1593,510],
        [256,-2432,-3568,971,1711,-1934,-531,-1181,-153,473,412],
        [14549,12290,-11173,-18236,-6684,-12049,-4052,7182,-5284,6102,-12641],
        [9079,-44729,42890,-2151,1395,-45832,38781,26210,-44589,-1047,-4302],
        [-19148,1121,39758,-15366,81982,-9601,-3854,-45275,26770,-4645,-106040],
    ]),
]


def s1_moment_certificate():
    from fractions import Fraction as Q
    from itertools import permutations, combinations, product
    pairs = list(combinations(range(4), 2))
    perms = list(permutations(range(4)))
    rev = (0, 2, 1, 4, 3)
    pos = (0, 1, 0, 1, 1)
    out = (0, 1, 0, 1, 0)
    T = (1, 1, 0, 0, 0)
    A = (0, 1, 0, 0, 0)
    assert all(k[0] in (0, 1, 2) and (not k[0] or b <= 0)
               for k, b in S1_MULT.items())
    gram = {}
    for label, (idx, rows) in zip([0, 1, 3], S1_GRAM, strict=True):
        assert len(set(idx)) == len(idx) and all(len(r) == len(idx) for r in rows)
        for u, a in enumerate(idx):
            for v, b in enumerate(idx):
                gram[label, a, b] = sum(r[u]*r[v] for r in rows)
    def score(m):
        moment = extra = 0
        for i, j, k, l in perms:
            r,b,c = m[i][j],m[i][k],m[j][k]
            a,z = m[i][l],m[j][l]
            moment += (r >= 3)*(7+25*(b >= 3))
            extra += gram.get((r, 5*b+c, 5*a+z), 0)
            extra -= S1_MULT.get((0,r,b,c), 0)*(3*out[a]-1)
            extra -= S1_MULT.get((1,r,b,c), 0)*(3*T[a]-2*A[a]-1)
            if pos[b] and pos[c]:
                extra -= S1_MULT.get((2,r,b,c), 0)*(3*T[a]*T[z]-2*A[a]*A[z]-1)
        return Q(moment, 24*7) + Q(extra, S1_SCALE)
    m = [[0]*4 for _ in range(4)]
    seen, worst, admissible = set(), Q(-1000), 0
    for word in product(range(5), repeat=6):
        for (i,j),a in zip(pairs, word):
            m[i][j], m[j][i] = a, rev[a]
        if any(pos[m[i][j]] and pos[m[j][k]] and pos[m[k][i]]
               for i,j,k,_ in perms):
            continue
        admissible += 1
        bound = score(m)
        assert bound < Q(1577,10000), (word, bound)
        worst = max(worst, bound)
        seen.add(min(tuple(m[p[i]][p[j]] for i,j in pairs) for p in perms))
    assert len(seen) == 182 and admissible == 3749
    assert worst == Q(16556690341,105000000000)
    assert Q(17,64)*(worst+Q(7,100)) == Q(406413735797,6720000000000)
    assert Q(17,64)*Q(7,100) == Q(119,6400)
    assert Q(17,64)*(Q(1577,10000)+Q(7,100)) < Q(121,2000) < Q(1,16)
    print("1  marked patterns", admissible, "orbits", len(seen),
          "maximum", worst, "E bound", Q(17,64)*(worst+Q(7,100)))


def s1_algebra():
    from fractions import Fraction as Q
    import sympy as sp
    x,u,v,t,w,b,z,m,g,s,a,d = sp.symbols("x u v t w b z m g s a d")
    def zero(p):
        assert sp.cancel(p) == 0, p
    zero(3*(m*m-2*m*b/3)-b*b-(m-b)*(3*m+b))
    zero(3*(sp.Rational(1,3)+2*t*g+t*t*z)-(1+3*t*b)**2
         -(6*t*(g-b)+t*t*(3*z-9*b*b)))
    zero(3*(w+(a-w))-2*w-1-(3*(a-w)+w-1))
    # Symmetrized clipping majorant from (48.6).
    p = sp.Rational(1,2)+x
    tau = sp.Rational(1,2)+3*x/8
    def major(p,u,v,t):
        return 9*p*(1-p)*v-(1-p)*(2*t*(3*p*v-u)-v*t**2)
    total = major(p,u,v,tau)+major(1-p,v,u,1-tau)
    def coeff(x):
        return sp.Rational(17,8)-3*x*x*(301+90*x)/128
    zero(total-u*coeff(x)-v*coeff(-x))
    assert 301-45 > 0 and Q(1,2)-Q(3,16)>0
    zero(x*x-(2*t*x-t*t)-(x-t)**2)
    zero(9*p*(1-p)-(1-p)*(3*p)**2-9*p*(1-p)**2)
    # Restricted-support Cauchy and the tangent at 7/50.
    zero((a+z)*((a+z)*(1+u*u)-2*(a+b*u))
         -((a+z)*u-b)**2-(z*z-a*a-b*b))
    zero((z/(2*t)+m*t/2)**2-m*z-(z-m*t*t)**2/(4*t*t))
    zero(1/(2*sp.Rational(7,50))-sp.Rational(25,7))
    zero((s-m)**2+2*m*(s-m)+m*m-s*s)
    zero((1-sp.Rational(1,16))*d-d/4-11*d/16)
    assert Q(11,16)/2 > Q(1,16)+Q(1,16)
    zero(9*d/s**2+3*(1-1/s-2*(sp.Rational(1,3)-d/s**2))-1-(-3/s+15*d/s**2))
    # Centered sums with repeated control points.
    H = sp.Matrix([[0,1,0],[0,0,1],[1,0,0]])
    law = sp.Matrix([sp.Rational(1,3)]*3)
    count = sp.Matrix([2,3,7])
    one = sp.ones(3,1)
    for mask in range(8):
        h0 = sp.diag(*[(mask >> i) & 1 for i in range(3)])*H
        row, col = h0*law, h0.T*law
        mean = law.dot(row)
        K = h0-row*one.T-one*col.T+mean*one*one.T
        assert K*law == K.T*law == sp.zeros(3,1)
        n = sum(count)
        assert count.dot(h0*count)-n*count.dot(row) == (
            n*count.dot(col-mean*one)+count.dot(K*count))
        err = count-n*law
        assert count.dot(K*count) == err.dot(h0*err)


    # (49.12) and the adaptive deletion estimates.
    zero((z-x)**2/z - (z-2*x+x*x/z))
    zero(2*x*x-x-2*x*(x-sp.Rational(1,2)))
    assert Q(9,4)/8 == Q(9,32)
    assert Q(1,32)+2*Q(1,256) < Q(1,16)
    assert Q(4,128) == Q(1,32) and Q(1,4)*2 == Q(1,2)
    assert Q(15,16)-Q(1,8) > Q(11,16) > Q(1,8)
    # The two marginals of the discrepancy kernel and changes on pruning.
    N, L, j, p = sp.symbols("N L j p", positive=True)
    zero((N*L)**(-4)*N**2 - (sp.sqrt(N)*L)**(-4))
    zero(2**(1-j*(p-1))/(2**(j+1)/sp.sqrt(N))-sp.sqrt(N)*2**(-j*p))
    for power in (2,4):
        assert 0 < Q(1,2)**(power-1) < 1
    for mask in range(8):
        bad = sp.Matrix([(mask >> i) & 1 for i in range(3)])
        K = sp.Matrix(3,3,sp.symbols("d:9"))
        kept = one-bad
        zero(kept.dot(K*kept)-(one.dot(K*one)-one.dot(K*bad)
             -bad.dot(K*one)+bad.dot(K*bad)))
    # On a common rectangle, change of law costs L^2 on each of
    # the missing numerator and the reciprocal mass denominator.
    zero(L**2*(x/L**4)/(1/L**2)-x)
    assert Q(1,32)+Q(1,128) < Q(1,16) < Q(1,8)
    zero((4*x+2*x)*(s+u)-(6*s*x+6*u*x))
    # Independent simultaneous control on two reference laws for a symmetric
    # triangle-free double graph, testing the measure and Cauchy arithmetic.
    from itertools import product
    for q0 in (2,3,5):
        nu = [Q(1,3)]*3
        xi = [Q(1,q0+2),Q(1,q0+2),Q(q0,q0+2)]
        mu = [Q(2,7),Q(4,7),Q(1,7)]
        kappa = [min(x,y) for x,y in zip(nu,xi)]
        F = [max(z/x,z/y) for x,y,z in zip(nu,xi,mu)]
        assert [x*y for x,y in zip(F,kappa)] == mu
        assert sum(x*x*z for x,z in zip(F,mu))*sum(kappa)**2 >= 1
        for w0 in product((0,1),repeat=2):
            def deg(law):
                return [sum(b*x for b,x in zip(w0,law[1:])),
                        w0[0]*law[0],w0[1]*law[0]]
            assert sum(x*y for x,y in zip(mu,deg(mu))) <= Q(1,2)
            for power in (1,2):
                def moment(law):
                    return sum(a*b**power for a,b in zip(law,deg(law)))
                assert moment(kappa) <= min(moment(nu),moment(xi))

def s1_run():
    s1_algebra()
    s1_moment_certificate()


# Section 2. Bit i denotes label i. No external graph or optimization routines.
def s2_bits(mask):
    while mask:
        u = mask & -mask
        yield u.bit_length() - 1
        mask -= u


def s2_union(A, mask):
    value = 0
    for i in s2_bits(mask):
        value |= A[i]
    return value


def s2_inverse(A):
    return tuple(sum(1 << i for i, row in enumerate(A) if row >> j & 1)
                 for j in range(len(A)))


def s2_reach(A, steps):
    U = tuple(1 << i for i in range(len(A)))
    for _ in range(steps):
        U = tuple(row | s2_union(A, row) for row in U)
    return U


def s2_graph(A, q):
    # Check girth, strong connectivity, outgoing DAGs and prime module closure.
    from itertools import combinations
    n, I = len(A), s2_inverse(A)
    V = (1 << n) - 1
    U = s2_reach(A, q-1)
    assert all(0 < row <= V and not row & u for row, u in zip(I, U))
    assert all(u == V for u in s2_reach(A, n-1))
    for row in A:
        while row:
            reduced = sum(1 << j for j in s2_bits(row) if A[j] & row)
            assert reduced != row
            row = reduced
    for i, j in combinations(range(n), 2):
        todo, done = 1 << j, 1 << i
        while todo and done != V:
            bit = todo & -todo
            k = bit.bit_length() - 1
            done |= bit
            todo = (todo | (A[i] ^ A[k]) | (I[i] ^ I[k])) & ~done
        assert done == V
    B = tuple((1 << i) | a | b for i, (a, b) in enumerate(zip(A, I)))
    R = s2_reach(A, q-2)
    safe = tuple(sum(1 << j for j in s2_bits(Ui) if not A[j] & B[i])
                 for i, Ui in enumerate(R))
    return R, safe


def s2_host(q, A, R, f, discard=()):
    # Host cycle with a_i = i as sole landing at i.
    # f lists only retained roots. The remaining roots need not belong
    # to this block. Dismissed roots in this block must reach the whole cycle.
    N, h = q+1, q-2
    weights = {1: 2, 2: 1} if q == 5 else dict.fromkeys(range(1, h+1), 1)
    assert sum(weights.values()) == h
    load = [weights.get((j-1) % N, 0) for j in range(N)]
    assert all(load[j]+load[-j] <= 2*int(2 <= j <= N-2) for j in range(N))
    for i in range(N):
        assert all(f[j] == (i+1) % N for j in s2_bits(A[i]))
    for i, a in f.items():
        assert all((f[j]-a) % N in (0, 1, N-1)
                   for j in s2_bits(A[i]) if j in f)
        assert all(R[i] >> ((a+r) % N) & 1 for r in [0, *weights])
    assert all(R[i] & ((1 << N)-1) == (1 << N)-1 for i in discard)
    return weights


def s2_q5_arms(t, rng):
    from fractions import Fraction as Q
    n = 9 + 3*t
    arms = list(range(9, n, 3))
    A = [2, 4, 8, 16, 32, 257, 31, 95, 1 + sum(1 << k for k in arms)]
    A.extend(1 << (7 if j % 3 == 2 else j+1) for j in range(9, n))
    U, safe = s2_graph(A, 5)
    assert safe[6] == safe[7] == 1 << 4 and A[4] == 1 << 5
    # Both 6 and 7 must be discarded, so 7 and all r+2 are forbidden.
    barred = sum(1 << j for j, a in enumerate(A) if a & (3 << 6))
    assert barred == (1 << 7) + sum(1 << (i+2) for i in arms)
    assert all(U[i] & ~barred == 3 << i for i in arms)
    assert 3*1 > 2
    assert 15*(4-1)**2 > 4*4**2
    f = {i: i for i in range(6)}
    f[8] = 0
    for i in arms:
        f[i+1] = f[i+2] = 0
        assert U[i] & (6 << i) == 6 << i
        assert A[i+1] == 1 << (i+2) and A[i+2] == 1 << 7
    weights = s2_host(5, A, U, f, (6, 7))
    B = set(f) | {6, 7}
    assert set(arms) == set(range(n))-B
    assert all(not (A[j] >> i & 1 or A[i] >> j & 1)
               for i in arms for j in (7, i+2))

    def shipment(x):
        a, d = sum(x[i] for i in B), sum(x[i] for i in f)
        b = [sum(x[i] for i in f if f[i] == j) for j in range(6)]
        l = d*d - sum(z*z for z in b)
        g = l - 2*sum(b[i]*b[i-1] for i in range(6))
        K = {0: 3} if 5*g >= 3*l else weights
        m = [Q(0)]*n
        if d:
            for j, z in enumerate(b):
                for step, alpha in K.items():
                    m[(j+step) % 6] += Q(a*z*alpha, 3*d)
        else:
            m[0] = Q(a)
        assert sum(m) == a
        cost = [sum(x[j] for j in s2_bits(row)) for row in A]
        assert all(cost[i] <= b[(i+1) % 6] for i in range(6))
        cb = sum(m[j]*cost[j] for j in range(6))
        assert 15*cb**2 <= g*(a*a-sum(z*z for z in m))
        pairs = 0
        for i in arms:
            G = x[i+2]+x[7]
            assert 15*G**2 <= 16*a*G
            pairs += 2*x[i]*G
            m[i+1] = m[i+2] = Q(x[i], 2)
        total = sum(x)
        assert sum(m) == total
        gap = total**2 - sum(z*z for z in x) - 2*sum(z*c for z, c in zip(x, cost))
        assert gap >= g+pairs
        assert 15*sum(z*c for z, c in zip(m, cost))**2 <= (
            gap*(total**2-sum(z*z for z in m)))
    for mask in range(1 << n) if t == 1 else range(0):
        shipment([(mask >> i) & 1 for i in range(n)])
    for _ in range(25):
        shipment([rng.randrange(10)**4 for _ in range(n)])


def s2_cyclic_cells(q, rng):
    N = q+1
    A = [1 << ((i+1) % N) for i in range(N)]
    f, cells = {i: i for i in range(N)}, []
    for i in range(N):
        size = N + rng.randrange(3)
        cell = list(range(len(A), len(A)+size))
        A.extend([0]*size)
        f.update(dict.fromkeys(cell, i))
        A[i-1 if i else N-1] |= 1 << cell[0]
        cells.append(cell)
    for i, cell in enumerate(cells):
        for j, v in enumerate(cell):
            A[v] = (1 << i) | (1 << ((i+1) % N)) | (1 << cell[(j+1) % len(cell)])
            if j >= q-1:
                A[v] |= sum(1 << w for w in cells[i-1][:-q+1] if rng.randrange(2))
    U, safe = s2_graph(A, q)
    s2_host(q, A, U, f)
    assert all(not s2_union(safe, (1 << len(A))-1) >> C[-1] & 1 for C in cells)


def s2_four():
    # A relaxation of the complete projection problem at four. Every surviving
    # board would be sent to the full kernel LP, but none has a transversal.
    A = (14, 60, 8, 16, 160, 192, 388, 256, 5)
    U, safe = s2_graph(A, 4)
    n = len(A)
    I = s2_inverse(A)
    Adj = [a | b for a, b in zip(A, I)]
    counts = [0]*5

    def partitions(prefix, k):
        if len(prefix) == n:
            yield prefix, k
            return
        # -1 is no landing. A new landing color gets the next unused number.
        start = k if k + n - len(prefix) == 5 else -1
        for j in range(start, k+1):
            yield from partitions(prefix+[j], max(k, j+1))

    def perfect(rows):
        L = sorted(rows, key=int.bit_count)
        def extend(k, seen):
            return k == len(L) or any(extend(k+1, seen | (1 << j))
                                       for j in s2_bits(L[k] & ~seen))
        return extend(0, 0)

    assert not perfect(safe)
    for labels, m in partitions([], 0):
        counts[0] += 1
        H = (1 << m)-1
        G = tuple(1 << j if j >= 0 else 0 for j in labels)
        L = [s2_union(G, s) for s in U]
        if any(x.bit_count() < 2 for x in L):
            continue
        P = [s2_union(G, s) for s in I]
        D = [l & ~p for l, p in zip(L, P)]
        if not all(D):
            continue
        counts[1] += 1
        order = [i for i in range(n) if P[i] or L[i] != H]
        order.sort(key=lambda i: (D[i].bit_count(), -P[i].bit_count(),
                                  -Adj[i].bit_count()))
        arc, und, F, reach = [0]*m, [0]*m, [0]*n, [H]*m

        def assign(k, e):
            if k == len(order):
                counts[3] += 1
                board = [sum(1 << j for j in s2_bits(reach[i] & ~(1 << i))
                             if not arc[j] & ((1 << i) | und[i])) for i in range(m)]
                if perfect(board):
                    counts[4] += 1
                return
            i = order[k]
            neighbors = s2_union(F, Adj[i])
            for a in s2_bits(D[i]):
                b = 1 << a
                if P[i]:
                    S = arc[a]
                    for _ in range(2):
                        S |= s2_union(arc, S)
                    if S & P[i]:
                        continue
                extra = (neighbors | P[i]) & ~(und[a] | b)
                if 4*(e+extra.bit_count()) > m*(m-1):
                    continue
                accessible = reach[a] & L[i]
                if accessible == b:
                    continue
                counts[2] += 1
                newarc = 0
                for v in s2_bits(P[i]):
                    if not arc[v] & b:
                        arc[v] |= b
                        newarc |= 1 << v
                for v in s2_bits(extra):
                    und[v] |= b
                und[a] |= extra
                F[i], old = b, reach[a]
                reach[a] = accessible
                assign(k+1, e+extra.bit_count())
                reach[a], F[i] = old, 0
                for v in s2_bits(newarc):
                    arc[v] ^= b
                for v in s2_bits(extra):
                    und[v] ^= b
                und[a] ^= extra
        assign(0, 0)
    assert counts == [29503, 25020, 156255, 102, 0]
    return counts


def s2_selector(mode, epsilon):
    from fractions import Fraction as Q
    from itertools import combinations
    # mode 0 is a dirty edge, 1 a clean path, 2 a clean five-cycle
    n = (2, 3, 5)[mode]
    p = [1, 1] if not mode else [Q(7, 6), 1, 1]
    if mode == 2:
        p.extend([epsilon]*2)
    S = set(range(n))
    j, r, z, t, g, u, v = range(n, n+7)
    p += [10, 1, 1, 1, 1]
    p += ([Q(2, 3)] if not mode else [Q(1, 3)] if mode == 1
          else [Q(1, 6)-epsilon, Q(1, 6)+epsilon])
    B = len(p)
    p += [epsilon/10]*n
    V = set(range(len(p)))
    A, sel = [set() for _ in p], [None]*len(p)
    def row(i, k, *others):
        A[i], sel[i] = {k, *others}, k
    row(j, z, r)
    row(r, g, *range(B, B+n))
    row(z, t)
    row(g, z, *S)
    for i in S:
        row(B+i, z, i)
    for h in range(u, B):
        row(h, r)
    row(0, j, 1)
    if mode:
        row(1, j, 2, *range(u, B))
        row(2, j, t, *range(u, B))
        row(t, 0)
        if mode == 2:
            row(3, j, 0, 4, u)
            row(4, j, 2, u, v)
    else:
        row(1, j, u)
        row(t, 1, 0)
    s2_graph([sum(1 << b for b in T) for T in A], 3)
    I = [{a for a in V if b in A[a]} for b in V]
    assert not any(all(b in A[a] | I[a] for a, b in combinations(W, 2))
                   for W in combinations(V, 4))
    assert all(sel[i] in A[i] and not A[i] & A[sel[i]] for i in V)
    assert {i for i in V if sel[i] == j} == S
    assert all(g in I[i] and B+i in I[i] and
               all(B+i not in I[h] for h in S-{i}) for i in S)
    def mass(X):
        return sum((p[i] for i in X), Q(0))
    w = [mass(i for i in V if sel[i] == h) for h in V]
    e = [mass(V-{i}-I[i]-A[i]-S-A[j]) for i in range(n)]
    m = [mass(A[i] & S) for i in range(n)]
    scores = [3*mass(A[i])+w[i] for i in range(len(A))]
    assert min(p) > 0
    assert len(set(scores[:n])) == 1 and scores[0] > sum(p)
    assert len(set(scores)) > 1  # The obstruction is strictly local.
    dirty = []
    for i in S:
        assert e[i] >= sum(w[h] for h in S & I[i])
        for h in S & A[i]:
            b = mass(k for k in I[i] if sel[k] == h)
            if b:
                dirty.append((i, h))
            assert 3*e[i] >= 3*(m[i]-m[h])+w[i]+2*w[h]-3*b
    assert dirty == ([(0, 1)] if mode == 0 else [])
    return mass(S)**2+sum(-6*p[i]*m[i]+3*p[i]*e[i]+w[i]**2-2*w[i]*p[i]
                          for i in S)


def s2_menu_four():
    """Search jointly for two deterministic moves. Verify coefficientwise."""
    A = (14, 60, 8, 16, 160, 192, 388, 256, 5)
    U, safe = s2_graph(A, 4)
    n = len(A)
    V = range(n)
    H, T = [-1]*n, [-1]*n
    order = sorted(V, key=lambda i: safe[i].bit_count()*U[i].bit_count())
    def cost(i,j):
        return ((A[T[i]] >> j) & 1) + ((A[H[i]] >> j) & 1)
    def find(k):
        if k == n:
            return True
        i = order[k]
        for t in s2_bits(safe[i]):
            for a in s2_bits(U[i]):
                if (A[a] >> i) & 1:
                    continue
                T[i], H[i] = t, a
                if all(cost(i,j)+cost(j,i) <= int(t != T[j] and a != H[j])
                       for j in order[:k]) and find(k+1):
                    return True
        return False
    assert find(0)
    assert H == [2,1,2,3,4,7,8,7,8] and T == [3,5,3,4,7,8,2,8,2]
    for i in V:
        assert (U[i] >> H[i]) & (U[i] >> T[i]) & 1
        assert not cost(i,i)
        for j in range(i):
            d = ((A[T[i]] >> j) & 1) + ((A[T[j]] >> i) & 1)
            assert d <= 1-((A[i] >> j) & 1)-((A[j] >> i) & 1)
            assert cost(i,j)+cost(j,i) <= min(int(M[i]!=M[j]) for M in (T,H))
    import sympy as sp
    q,l,d = sp.symbols("q l d")
    h = q-2
    assert sp.cancel((l-h*l/q)/2-l/q) == 0
    assert sp.expand(l*h*d-q*h*d*d-h*d*(l-q*d)) == 0
    assert sp.cancel(q*h*(l/q)**2-h*l*l/q) == 0


def s2_extension():
    """Adjoin any triangle-free DAG, with selected source unchanged."""
    from fractions import Fraction as Q
    from itertools import combinations
    eta, s = Q(1,1000), Q(19,6)
    assert 5*s*eta+eta**2+3*eta*(1+2*eta+Q(3,10000)) < Q(12329,90000)
    # Check disjoint incidence types on j,r,z,t,g after losing any one site.
    types = [(1,0,0,u,-1) for u in (0,1)]+[(0,-1,1,0,0),(0,1,0,0,0)]
    assert all(sum(a!=b for a,b in zip(x,y)) >= 2
               for i,x in enumerate(types) for y in types[max(2,i+1):])
    def control(n, edges, roots):
        assert all(0 <= i < j < n for i,j in edges)
        assert all(j not in roots for i,j in edges)
        K = set(range(3,3+n))
        S = set(range(n+3))
        P = {i+3 for i in roots}
        p = [Q(7,6),Q(1),Q(1)] + [eta*Q(2*(i+1),n*(n+1)) for i in range(n)]
        j,r,z,t,g = range(n+3,n+8)
        p += [Q(10)]+[Q(1)]*4
        D = list(range(len(p),len(p)+len(S)))
        p += [eta/10]*3 + [eta/n]*n
        b = {i:sum((p[y+3] for x,y in edges if x+3==i),Q(0)) for i in K}
        ends = sorted({Q(0),Q(1,3)}|{Q(1,3)-v for v in b.values()})
        U = list(range(len(p),len(p)+len(ends)-1))
        p += [y-x for x,y in zip(ends,ends[1:])]
        V = set(range(len(p)))
        A, sel = [set() for _ in V], [None]*len(V)
        def row(i,head,*rest):
            A[i]={head,*rest}
            sel[i]=head
        row(j,z,r)
        row(r,g,*D)
        row(z,t)
        row(g,z,*S)
        row(t,0)
        row(0,j,1)
        row(1,j,2,*U)
        row(2,j,t,*U)
        for k in S:
            row(D[k],z,k)
        for u in U:
            row(u,r)
        for k in K:
            row(k,j,2 if k in P else t,
                *(u for u,y in zip(U,ends[1:]) if y<=Q(1,3)-b[k]),
                *(y+3 for x,y in edges if x+3==k))
        s2_graph([sum(1<<h for h in X) for X in A],3)
        I = [{i for i in V if h in A[i]} for h in V]
        assert all(sel[i] in A[i] and not A[sel[i]] & A[i] for i in V)
        for row0 in A:
            for h,k,l in combinations(row0,3):
                assert not (h in A[k]|I[k] and h in A[l]|I[l] and k in A[l]|I[l])
        assert {i for i in V if sel[i]==j} == S
        def mass(U0):
            return sum((p[i] for i in U0),Q(0))
        assert min(p)>0 and sum(p)<34 and mass(S)==s+eta
        w=[mass(k for k in V if sel[k]==i) for i in S]
        e=[mass(V-{i}-S-A[j]-A[i]-I[i]) for i in S]
        m=[mass(S&A[i]) for i in S]
        for i in S:
            assert 3*mass(A[i])+w[i] == 34
            assert e[i] >= sum(w[h] for h in S&I[i])
            if i in K:
                assert e[i] == (i in P)+b[i]+mass(D)-p[D[i]]
            for h in A[i]&S:
                assert not any(sel[k]==h for k in I[i])
                assert 3*e[i] >= 3*(m[i]-m[h])+w[i]+2*w[h]
        assert mass(S)**2+sum(-6*p[i]*m[i]+3*p[i]*e[i]+w[i]**2-2*p[i]*w[i]
                              for i in S) < 0
    control(4, set(), set(range(4)))
    control(19, {(i,i+1) for i in range(18)}, {0})
    n = 5
    edges = {(0,4)}|{(i,i+1) for i in range(4)}
    for _ in range(3):
        control(n,edges,{0})
        edges = (edges | {(i,n+j) for i,j in edges} | {(j,n+i) for i,j in edges}
                 | {(n+i,2*n) for i in range(n)})
        n = 2*n+1
    print("2  connected clean negative fibers, including two Mycielski steps")


def s2_run():
    s2_extension()
    s2_menu_four()
    from fractions import Fraction as Q
    import random
    import sympy as sp
    rng = random.Random(4902)
    a, b, c, d, u = sp.symbols('a b c d u')
    assert sp.expand((a*a+b*b)*(c*c+d*d)-(a*c+b*d)**2-(a*d-b*c)**2) == 0
    assert sp.expand((a+b+c)**2-(a*a+b*b+c*c)-2*a*(b+c)-2*b*c) == 0
    assert sp.expand(16*a*b-15*b**2 - 16*b*(a-b)-b**2) == 0
    assert sp.expand(15*(u*(1-u))**2-4*u**2*(1-u)-u**2*(1-u)*(11-15*u)) == 0
    for q in (4, 5, 6, 9):
        s2_cyclic_cells(q, rng)
    for t in (1, 2, 5, 11):
        s2_q5_arms(t, rng)
    counts = s2_four()
    for r in (1000, 10000):
        values = [s2_selector(mode, Q(1, r)) for mode in range(3)]
        assert max(values) < 0
        if r == 1000:
            assert values == [Q(-4997, 5000), Q(-12329, 90000),
                              Q(-5801347, 45000000)]
    print('2. Projections and adaptive arms OK. Four board counts', counts,
          'and three negative local selector examples verified.', flush=True)


# Section 3. Original face tests and batch exclusions.
def s3_window():
    """A valid general q=4 charge, and an exact Farkas row for a zero face."""
    import numpy as np
    import sympy as sp
    # Weighted two-ball sum, where mu=mean degree, H=mean(IO), K=mean(O^2).
    d, mu, H, K, y, r, w = sp.symbols("d mu H K y r w")
    assert sp.expand(d*mu + H/2 + K/2 + H - 3*d*mu -
                     (3*(H-d*mu)/2 + (K-mu**2)/2 + mu*(mu-d)/2)) == 0
    assert sp.cancel(4*y/3 - 4*y*r/(4*r+1) - y/3 - y/(4*r+1)) == 0
    assert sp.expand(4*y-4*y/3-8*y/3) == 0
    # Merging two nonadjacent labels leaves the sum of squared singleton
    # contributions plus the ordered gap term on that pair unchanged.
    assert sp.expand((r+w)**2-r**2-w**2-2*r*w) == 0
    # Core equations tested by the balanced law at four. Here the total
    # input is 1+F and prices have mass Y. Both translated window identities
    # follow by omitting the initial or the final position in a partition.
    F,G,Y,a0,b0,e0,v0,t0,W0 = sp.symbols("F G Y a0 b0 e0 v0 t0 W0")
    assert sp.expand(4*(1+F)-1-((1+F)+2*Y)-3*F-2*(1-Y)) == 0
    assert sp.expand(4*t0-(4-4*(1+F-t0))-4*F) == 0
    X = 1+F
    W = X+2*Y
    G0 = 4*X-1-W
    assert sp.expand(4*W0-(4*(4*X-1)-4*(W-W0))+4*G0) == 0
    assert sp.expand(e0+3*b0+6*v0-3*(e0+b0)-2*(3*v0-e0)) == 0
    assert sp.expand((3*a0-8*v0)-3*(a0-sp.Rational(8,3)*v0)) == 0
    assert sp.Rational(3001,1000)/2-sp.Rational(3,2)==sp.Rational(1,2000)
    n = 25
    I = np.eye(5*n+2, dtype=np.int64)
    F, G = I[:2]
    a, b, u, v, e = I[2:].reshape(5, n, -1)
    W = a+b+2*(u+v)
    g = e+3*b+6*v
    J = np.arange(22)[:, None]+np.arange(4)
    A = 4*(a+b)[:22]-(a-e)[J].sum(1)-4*F
    C = 4*W[3:]-(W+g)[J].sum(1)+4*G
    l = np.array([16780064,35047072,-56805471,-1659445,-7805948,-287173744,
                  26152269,-89609141,-1519399336,-527618736,-5702239512,-3801493008],
                 dtype=object)
    m = np.array([50340192,38020960,-88361152,201360768,1063264,-467507488,
                  1445622472,-974925192,-1873219744,7185012352,-8236568184,-1267164336],
                 dtype=object)
    c = np.zeros(n, dtype=object)
    c[[5,8,10,11,13]] = [265083456,1402522464,2924775576,2318720168,1267164336]
    Z = np.array([-41090120832,-38014930080,-62117539152,-76029860160,7712631088],
                 dtype=object)
    left = (l@A[:12]+m@C[:12]+c@(3*a-8*v)+15945304352*(G-3*F)
            +5068657344*(2*a[13]-b[13])+172613312*F
            +Z@np.vstack([a[12],b[12],u[12],v[12],e[12]]))
    assert min(c) >= 0 and max(left) <= 0


def s3_attachment():
    """Recover the strict point by a square rational system and test the actual graph."""
    import sympy as sp
    import dag_turn39_trackA_lab as t
    import numpy as np
    n = 61
    P = [0,1,2,3,4,54,57,59,60]
    order = np.arange(n)*15 % n
    A = t.interval(n,15)[np.ix_(order,order)]
    B = sp.eye(n)+4*sp.Matrix(A)
    L = (4*sp.ones(n)-B-B.T)/2
    U = B.inv(method="DM")
    I = sp.eye(18)
    def sparse(s, offset):
        H = sp.zeros(n,18)
        for j,i in enumerate(s):
            H[i,:] = I[j+offset,:]
        return H
    e = sparse([1,2,3,53,54,55,56,57],1)
    b = sparse([1,2],9)
    v = sparse([2,3,4,54,57,59,60],11)
    D = U*(sp.ones(n,1)*I[0,:]+e+b)
    u = U.T*(L*D-b-3*v)-v
    a = D-b
    M = sp.Matrix.vstack(I[0,:],(a-u-b-3*v)[P[2:],:],(120*(a-u)-b)[1,:],
                         u[[0,1,2,56,57,58,60],:],a[0,:],
                         sp.ones(1,n)*(1000*(e+3*b+6*v)-3001*(e+b)))
    z = M.inv(method="DM")[:,0]
    assert M*z == I[:,0] and min(z)>0
    a,b,u,v,e = (T*z for T in (a,b,u,v,e))
    assert min(a)>=0 and min(u)>=0 and a[0]==b[0]==u[0]==v[0]==e[0]==0
    assert 1000*sum(e+3*b+6*v)==3001*sum(e+b)>0
    assert sum(e+b)==2000*n*(1-sum(u+v))
    # Keep labels 0..60 for the core. Each group is a chain before its own label.
    sizes = [120 if i==1 else 1 for i in P]
    pos = np.r_[np.arange(n), np.repeat(P,sizes)]
    T = A[np.ix_(pos,pos)]
    x, y = list(a),list(u)
    for i,r in zip(P,sizes):
        j = len(x)
        T[j:j+r,i] = 1
        T[j:j+r,j:j+r] = np.triu(np.ones((r,r),dtype=np.int64),1)
        x.extend([b[i]/r]*r)
        y.extend([v[i]/r]*r)
    assert len(T)==189 and t.free(T,4) and t.reach(T,len(T)-1).all()
    scale = sp.ilcm(*(w.q for w in x+y))
    x,y = (np.array([int(w*scale) for w in vec],dtype=object) for vec in (x,y))
    assert 0<=min(x)<=max(x)<=scale and min(y)>=0 and sum(y)<scale
    s = x+4*(T@x)-scale
    assert min(s)>=0 and s[n]==0 and s[:n].tolist()==list(scale*e)
    assert not any(x+2*(t.gap(T)@x)-y-4*(T.T@y))
    # The enlarged simultaneous test permits all exterior price to sit at 0.
    B = np.eye(n,dtype=np.int64)+4*A
    L = (4-B-B.T)//2
    I = np.eye(2+3*n+len(P),dtype=np.int64)
    c,price = I[:2]
    a,u,e = I[2:2+3*n].reshape(3,n,-1)
    b,v = np.zeros_like(a),np.zeros_like(a)
    b[P] = I[2+3*n:]
    v[0] = price
    D,Y = a+b,u+v
    E = np.vstack([B@D-c-e-b,L@D-B.T@Y-b-3*v])
    LHS = np.vstack([c-Y.sum(0),(a-u)[P]])
    LHS[1] -= 3*price
    z,K = t.dual(LHS,E,price)
    assert K>0 and min(z[:len(LHS)])>=0 and max(z@np.vstack([LHS,E])+K*price.astype(object))<=0


def s3_noncore():
    """Coefficientwise dual verification after allowing unbalanced substitutions."""
    import numpy as np
    import sympy as sp
    import dag_turn45_trackA_lab as t
    from dag_turn45_trackA_lab import t39,t41
    G = t.pr_seed()
    lower = t39.masks((34824,2052,637944,32784,524416,526465,769929,524288,
                       526344,526344,526473,4104,136,524417,788617,128,
                       526464,2185,563341,2049))
    arbitrary = {1,4,5,8,9,10,12,13,14,15,16,17}
    changes = np.argwhere(G-lower)
    assert min((G-lower).flat)>=0 and len(changes)==58
    assert not any(i in (2,6) for i,j in changes)
    assert t41.pr_admissible(G) and G[0,1] and not lower[0,1]
    _,E,d,c,x,y,s = t41.pr_model(G)
    tests = [[s[2]],[s[6]],[y[2],y[6]]]
    certs = [
      (32695,12960,{3:45918,5:7463,8:45662},
       [3474,0,-4104,0,0,0,0,-1060,0,0,-1904,5253,-197,-428,0,0,-3260,-2938,-2529,-3260],
       [-53388]),
      (1466333,0,{7:98181,11:655721,15:836584,19:704802},
       [-157178,0,178551,300771,-147732,-315585,0,98181,0,-276764,-117930,60088,
        -3724,-166602,0,101703,-1123,-128692,0,291270],[-828955]),
      (570,3300,{19:3870},
       [462624,-75312,1418307,527769,-100997,-1123312,-98292,404328,-704378,-1848292,
        0,723123,-769910,-548242,-200310,0,-405428,-967234,409383,948489],
       [-7563819,-6626445])]
    for (margin,lam,aa,bb,gg),test in zip(certs,tests):
        alpha = np.array([aa.get(i,0) for i in range(20)],dtype=object)
        beta = np.array(bb,dtype=object)
        assert min(alpha)>=0 and lam>=0 and margin>0
        X = 2*(alpha@s + lam*d + beta@E + np.array(gg,dtype=object)@np.array(test))
        for i,j in changes:
            X += 6*(max(0,beta[j])*(x[i]+y[i])+max(0,beta[i]-alpha[i])*x[j])
        for i in range(20):
            if i in (2,6):
                continue
            p,m = max(0,beta[i]),max(0,-beta[i])
            X += 2*m*x[i]
            if i in arbitrary:
                X += (alpha[i]+4*p)*x[i]+(2*p+m)*y[i]
        assert X[0]==-2*margin and max(X)<=0
    # Skew minimax and the two replacement margins, expanded without rounding.
    c0,p,m,t0 = sp.symbols('c0 p m t0')
    assert sp.expand(t0+3*(1-t0)/2-(3-t0)/2)==0
    assert sp.expand((c0+p-m)+m+(c0+4*p)/2-(3*c0/2+3*p))==0
    assert sp.expand(-(p-m)+(2*p+m)/2-3*m/2)==0
    # A family with all original price faces strict and no single killing equation.
    # Recheck the quotient facts so the proof works for arbitrary orders of the blocks.
    LL,E,d,c,x,y,s = t41.pr_model(G)
    for row in y:
        H = np.vstack([E,x[0],x[1],y[0],y[1],row])
        w = t39.solve(LL,H,d)
        assert w is not None and w[0]>0 and min(w)>=0 and d@w>0
        assert min(LL@w)>=0 and not any(H@w)
    G0 = G.copy()
    G0[0,1] = 0
    assert t39.reach(G0,19).all()
    # Any module meeting two blocks must pick up all the positions.
    for i in range(20):
        for j in range(i):
            M = {i,j}
            while True:
                new = set()
                for k in set(range(20))-M:
                    shapes = {(int(G[k,l]),int(G[l,k])) for l in M if {k,l}!={0,1}}
                    if len(shapes)>=2:
                        new.add(k)
                if not new:
                    break
                M |= new
            assert len(M)==20
    for k in (0,1):
        assert len({(G[k,l],G[l,k]) for l in range(2,20)})>=2


def s3_run():
    s3_window()
    s3_attachment()
    s3_noncore()
    print("Strike 3 verified the q=4 window, realized strict zero face, full batch and 58 optional joins",
          flush=True)


# Section 4. Covering and exterior certificates.
def s4_escape():
    """Two directions, arbitrary deleted targets, and a partial reverse repair."""
    import sympy as sp
    from random import Random
    from fractions import Fraction as F
    q, X, Y, g, m, r, f, C, L, Z, W, S, T, a, b, u = sp.symbols(
        "q X Y g m r f C L Z W S T a b u")
    k, h = q-1, q-2
    t = g-X-q*Y
    m0 = (g**2-1-2*q*X*t)/(q*h)
    def zero(expr):
        assert not sp.cancel(expr)
    def ident(expr):
        zero(expr.subs(m, m0))
    # v = z + h mu, with <mu,Bz> = m.
    V = (g+1)/q+h*m
    ident(h*m*(1+q*h*m)-(q*V**2-2*g*V+2*t*X))
    zero((g+1)/q-X-(1+t-X)/q-(Y-h*X/q))
    zero((g+1)/q-X-(1+t-X)/q-Z-(Y-Z-h*X/q))
    zero((g-Y)/q+(1+t-X)/q-(g/q-X)-(1+t-Y+k*X)/q)
    zero(g-q*X-(V-X-Y-(g-Y)/q)-(g-k+h*(1-m)+k*(1/q-X)+k*Y/q))
    # Expanded repair and corresponding deleted cost.
    repair = m*(1+q*h*m)-m*g*g+2*t*L/(q*r)+t**2*C/(q*r)**2
    ident(repair*q*r/t-(2*L+t*C/(q*r)-2*q*q*m*X*r))
    G0 = g-q*X
    base = h*(m*(1+q*h*m)-G0**2-X*X-2*q*q*m*X*Y)-2*X*(g-Y)
    D = 2*g*X+h*k*k*X*X-2*X*Y+h*(1-m)*(G0**2-q*h*X*X)
    ident(base+D)
    zero(h*(1+t/(q*Y))*(q*Y**2-2*S-2*q*T)/h-
         (g-X)*(Y-2*(S+q*T)/(q*Y)))
    zero(h*(m*(1+q*h*m)-(g-q*a)**2-X**2-2*q*q*m*X*r)
         -2*q*X*f+h*(1+t/(q*r))*C -
         (base+h*(G0**2-(g-q*a)**2)+2*h*q*q*m*X*(Y-r)
          -2*q*X*(f-(g-Y)/q)+h*(1+t/(q*r))*C))
    zero((D-(g-X)*a*Y).subs(Y,2*X/a)-
         (X*X*(h*k*k-2*(2-a)/a)+h*(1-m)*(G0**2-q*h*X*X)))
    assert all(x>=0 for x in sp.Poly(((h*k*k-4).subs(q,u+3)),u).all_coeffs())
    zero(G0**2-(g-q*(X+a))**2-(2*q*G0*a-q*q*a*a))
    zero(sp.integrate((a-q*b)/k,(b,0,a/q))-a**2/(2*q*k))
    zero(sp.integrate(a-b,(b,0,a))-a**2/2)
    zero(q*Z**2-2*Z+2*q*(X*C+W)-(q*Z**2-2*(Z-q*(X*C+W))))
    # Recheck the inherited A47 (E2) polynomial and both endpoint reductions.
    rho = (2*q*q-2*q+1)/q**3
    D0 = (g-Y)/q
    L0 = h*(X**2+Y**2)+2*q*(X*D0+Y*(V-X-Y-D0))
    rem = h*(m*(1+q*h*m)-(g-q*X)**2)-L0
    alt = (h*(m-1)*(1+q*h*m)-2*g*X-h*k*k*X**2
           +2*((q*k*k+1)*X-1-q*h*m)*Y+q*Y**2)
    ym = (g-X)/q-(g*g-1-q*h*m)/(2*q*q*X)
    zero((rem-alt).subs(Y,ym))
    zero(sp.diff(rem.subs(Y,ym),m,2)/2-h*h*(2*q*X-1)**2/(4*q*X*X))
    zero((k-X)/q-ym.subs(m,1)-(g-k)*(g+k-2*q*X)/(2*q*q*X))
    end = sp.cancel(alt.subs({m:1,g:k,Y:(k-X)/q}))
    zero(end.subs(X,1/q)+rho)
    zero(sp.diff(end,X,2)+2*(q*q*k*k+1)/q)
    assert min(sp.Poly(sp.cancel(
        (q*q*sp.diff(end,X).subs(X,1/q)/2).subs(q,u+3)),u).all_coeffs())>0
    assert F(3,2)*F(13,27)/6 < 1-F(3,36)
    # Adversarial target weights. Threshold, charged mass and residual maximum.
    rng = Random(490401)
    for _ in range(240):
        p = rng.randrange(3,16)
        y = [F(rng.randrange(1,150),1000) for _ in range(p)]
        loss = [F(rng.randrange(0,150),1000) for _ in range(p)]
        A = sum(c*d for c,d in zip(y,loss))
        for price in (F(1), F(p,p-1)):
            # min over lambda of price * lambda + tail(lambda)
            z = min(price*l+sum(c for c,d in zip(y,loss) if d>l)
                    for l in {F(0),*loss})
            assert z*z <= 2*price*A
    print("§4 deletion, price and tail identities, 240 weighted controls",flush=True)


def s4_boxes():
    """Binary upper envelope for all rates, arbitrary two-sided packed blocks."""
    import numpy as np
    import dag_turn39_trackA_lab as t39
    import dag_turn45_trackA_lab as t45
    def check(A):
        n = len(A)
        I = np.eye(2*n+1,dtype=np.int64)
        b, x, y = I[0], I[1:1+n], I[1+n:]
        B = np.eye(n,dtype=np.int64)+3*A
        S = B@x-b
        G = B.T@y-(3-B-B.T)@x
        T = B.T@(x+y)-3*x.sum(0)+b
        assert np.array_equal(G,S+T)
        T = 2*T+4*x+y  # twice the price-averaged reverse row
        assert np.array_equal(T,2*(G-S)+4*x+y)
        d = b-y.sum(0)
        def branch(rows,eq):
            w = t39.solve(rows,eq,d)
            if w is None:
                return 1
            assert w[0]>0 and min(w)>=0 and min(rows@w)>=0 and not any(eq@w) and d@w>0
            scores = -(y@w)*(T@w)
            j = max(range(n), key=scores.__getitem__)
            assert scores[j]>0
            return (1+branch(rows,np.vstack([eq,y[j]]))+
                    branch(np.vstack([rows,T[j]]),eq))
        return branch(np.vstack([S,G]),np.empty((0,2*n+1),dtype=np.int64))
    # In a given order a transitive tournament attains the unoriented
    # pair sum, dominating every oriented choice for nonnegative inputs.
    import sympy as sp
    for r in (2,5,9):
        mu = sp.Matrix(sp.symbols("y:"+str(r)))
        duel = sp.eye(r)+3*sp.Matrix(r,r,lambda j,k: 1 if j<k else 0)
        assert sp.expand(2*mu.dot(duel.T*mu)-3*sum(mu)**2+mu.dot(mu))==0
    f = dict(t39.fixtures())
    roots = [t45.pr_seed(),f['Mirror14'],f['Relax14']]
    counts = []
    for g in roots:
        assert t39.free(g,3) and t39.reach(g,len(g)).all()
        for A in (g,g.T):
            counts.append(check(A))
    assert counts==[11,11,1,1,11,17]
    # Distinguish the two ambiguous cells on a prime family of unbounded order.
    A = roots[0]
    assert A[0,1] and t39.reach(A-np.outer(np.eye(20,dtype=int)[0],
                                         np.eye(20,dtype=int)[1]),20).all()
    from itertools import combinations
    for i,j in combinations(range(len(A)),2):
        W = {i,j}
        while len(W)<len(A):
            old=len(W)
            for z in set(range(len(A)))-W:
                signs={int(A[z,l]-A[l,z]) for l in W if {z,l}!={0,1}}
                if len(signs)>1:
                    W.add(z)
            assert len(W)>old
    for z in range(20):
        assert len({int(A[z,l]-A[l,z]) for l in range(20)
                    if l!=z and {z,l}!={0,1}})>1
    # Four enlarged prime controls. No enumeration of graph orders.
    for r in (1,3,5,8):
        n = 3*r+1
        K = t39.interval(n,r)
        H = t39.lex(A,[K,K]+[t39.one]*18)
        H[np.arange(n),n+np.arange(n)]=0
        assert t39.prime(H) and t39.free(H,3) and t39.reach(H,len(H)).all()
    print("§4 full independent [0,1] rates, exact branch nodes",counts,flush=True)


def s4_apex():
    """Predecessor mass transfer and a mixed strongly connected exterior."""
    from fractions import Fraction as F
    import sympy as sp
    import numpy as np
    import dag_turn39_trackA_lab as t39
    from math import lcm
    u,p,a,v,r = sp.symbols("u p a v r")
    for n in (4,5):
        b = sp.Rational(n*(n-2),4)
        d = sp.Rational(6-n,4)+b*u/2
        e = 4+b*u-b
        X = n+d
        c = (X/2-e)/b
        assert sp.expand(4*c+3*u-(4+sp.Rational(3*n-26,2)/b))==0
        assert sp.expand(X-2*(e-p+b*a+p*v)-2*(b*(c-a)+p*(1-v)))==0
        assert 2+4*b/n==n and sp.expand(2+2*d+2*b/n-e-b)==0
        assert n+d.subs(u,0)>=2+2*b/3
        # Every r>=1, with a=|contact interval|/N and u=(20r+1)/N.
        N=60*r+1
        u0=(20*r+1)/N
        ell=(5 if n==4 else 25)*r
        for expr in [e-1,(X-1)/2-b/3-1,c+1/(2*b)-ell/N,ell/N-c]:
            poly=sp.Poly(sp.cancel((N*expr.subs(u,u0)).subs(r,r+1)),r)
            assert min(poly.all_coeffs())>=0 and poly.TC()>0
        assert sp.expand(3*(40*r)-N)==60*r-1
        for R in (1,2):
            B=F(n*(n-2),4)
            D=20*R
            m=3*D+1
            ext=9
            order=1+n+7+m+ext
            A=np.zeros((order,order),dtype=np.int64)
            C=slice(1,n+1)
            I=slice(n+1,n+8)
            j=n+8
            E=slice(j,j+m)
            U=slice(j+m,order)
            A[C,C]=t39.interval(n)
            A[I,I]=t39.interval(7,2)
            A[E,E]=t39.interval(m,D)
            A[U,U]=t39.interval(ext,2)
            A[I,0]=1
            A[0,C]=1
            A[I,C]=1
            w=(5 if n==4 else 25)*R
            A[I,j:j+w]=1
            A[j+m-1,I]=1
            for l in range(m-1):
                A[1+(l%n),j+l]=A[1+((l+1)%n),j+l]=1
            A[j+D:j+m-1,U]=1
            A[U,j+m-1]=1
            A[1,U]=1
            assert t39.free(A,3) and t39.reach(A,order).all()
            assert t39.reach(A[j:,j:],m+ext).all()
            assert max(A[C,j:].sum(0))<=2
            x,z=[F(0)]*order,[F(0)]*order
            u1=F(D+1,m)
            x[0]=F(6-n,4)+B*u1/2
            x[C]=[F(1)]*n
            z[0]=3+B*u1-B
            z[I]=[F(1,7)]*7
            z[E]=[B/m]*m
            scale=lcm(*(t.denominator for t in x+z))
            x,z=[np.array([int(t*scale) for t in vec],dtype=object) for vec in (x,z)]
            assert min(x)>=0 and min(z)>=0
            assert max(x+A.T@x+2*A@z)<=sum(x)
            assert max(z+2*A.T@x+A@z)<=sum(z)
            assert max(z[j:]+3*A[j:,j:]@z[j:])<=sum(z[j:])
            assert 3*u1+4*F(w,m)>4+F(3*n-26,2)/B
    # Pentagon without an exterior packing assumption, p=2.
    assert max(2*(2+2*F(1,2)),1+4,2+1,2)<=6
    assert max(2+2,2*2,2+2)==4
    print("§4 predecessor transfers, unique exterior laws, four strong examples",flush=True)


def s4_run():
    s4_escape()
    s4_boxes()
    s4_apex()


if __name__ == "__main__":
    s1_run()
    s2_run()
    s3_run()
    s4_run()
    print("Turn 49 Track A passed all exact certificate and search checks.")
