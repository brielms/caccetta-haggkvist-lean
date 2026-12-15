"""Exact signed cut losses and a counterexample to a common degree scale.

Run on Colab. Optional --sample and --substitute reproduce both sweeps.
"""
import argparse
from collections import Counter
from fractions import Fraction as F

import numpy as np

from check_gap_prices import BASE, C9, SINGLE
from check_graph_discounts import data, levels
from check_neighborhood_weights import matrix, substitute
from check_pivot_routing import flat_weights, square_candidates


def row(heads, targets, s, w, a):
    """Each sign has a peak and a monotone list of (threshold, deficiency)."""
    total = sum(a[j] for j in heads)
    sets = [(frozenset(), 0)]
    for j in heads:
        sets += [(B | targets[j], value+a[j]) for B, value in sets]

    def weight(B):
        return sum(w[k] for k in B)

    def lower(P):
        return weight(P)-total + max(value-weight(B & P) for B, value in sets)

    def upper(N):
        return max(value-weight(B) for B, value in sets if B <= N)

    def layers(cost, z):
        return [(t, cost({k for k in z if z[k] >= t}))
                for t in sorted(set(v for v in z.values() if v > 0))]

    return layers(lower, {k:-x for k,x in s.items()}), layers(upper, s)


def table(g, w, a):
    _, s = levels(g, w, w)
    e, _ = data(g)
    ans = []
    for i in range(len(g)):
        heads = list(map(int,np.flatnonzero(g[i])))
        Y = set(map(int,np.flatnonzero(e[i])))
        targets = {j: frozenset(np.flatnonzero(e[i]*g[j]).tolist()) for j in heads}
        ans.append(row(heads,targets,{k:s[k,i] for k in Y},w,a))
    return ans


def cost(external, internal=([], [])):
    """Cuts split into independent parts. Take the peak over the entire row."""
    fine, peak = F(0), F(0)
    for outside, inside in zip(external,internal):
        height, maximum = 0, 0
        for prop in (outside,inside):
            prev = 0
            for t,b in prop:
                fine += (t-prev)*b
                prev = t
            if prop:
                height += prop[0][1]
                maximum = max(maximum,prop[-1][0])
        peak += height*maximum
    assert 0 <= fine <= peak
    return fine,peak


def drift(A,w):
    return [sum(w[k] for k in np.flatnonzero(A[:,i]))-
            sum(w[k] for k in np.flatnonzero(A[i])) for i in range(len(A))]


def compare(A, blocks=None):
    if blocks is None:
        blocks = [SINGLE]*len(A)
    g = substitute(A,blocks)
    w,c = flat_weights(g,3)
    if min(w) <= 0:
        return None
    d = drift(g,w)
    u = -min(d)
    assert u > 0 and c < sum(w) and sum(x*y for x,y in zip(w,d)) == 0
    a = [F(x*(u+y),u) for x,y in zip(w,d)]
    credit = F(2*sum(x*y*y for x,y in zip(w,d)),u)
    assert min(a) == 0 and sum(w) == sum(a)
    assert credit == 2*sum(x*y for x,y in zip(a,d))
    idx = 0
    parents, W, B, internal = [], [], [], []
    for j,G in enumerate(blocks):
        X = w[idx:idx+len(G)]
        Y = a[idx:idx+len(G)]
        idx += len(G)
        parents.extend([j]*len(G))
        W.append(sum(X))
        B.append(sum(Y))
        internal.extend(table(G,X,Y) if len(G)>1 else [([],[])])
    external = table(A,W,B)
    costs = [cost(external[j],inner) for j,inner in zip(parents,internal)]
    return tuple(sum(x*y[l] for x,y in zip(w,costs))/credit for l in range(2))


def tower():
    """The first block is special, the three others have identical shape."""
    g = matrix(C9)
    e,diag = data(g)
    assert np.array_equal(e,diag) and np.trace(g@g@g) == 0
    rev = [7,2,1,6,5,4,3,0,8]
    assert np.array_equal(g[np.ix_(rev,rev)],g.T)
    w,c = flat_weights(g,3)
    d = drift(g,w)
    W,u = sum(w),-min(d)
    V = sum(x*y*y for x,y in zip(w,d))
    assert (W,c,u,V)==(9246,9064,658,1235237072)
    _,s = levels(g,w,w)
    for i in (1,3):
        assert list(np.flatnonzero(g[i]*g[:,5]))==[4]
        assert set(np.flatnonzero(g[0]*e[5]))=={1,3}
        assert -w[i]*s[5,i]==133 and w[5]*s[i,5]==726

    X,H = F(W),F(c)
    leaves = [(1,F(1),F(0))]
    for n in (16,64,256,1024):
        r = F(n*W-W+c,n*W)

        def gap(Y):
            const = H+3*Y
            Z = (const-r*Y)/3
            T = (const-r*Z)/3
            return const-r*T-3*X

        Y = gap(F(0))/(gap(F(0))-gap(F(1)))
        Z = (H+(3-r)*Y)/3
        T = (H+3*Y-r*Z)/3
        assert H+3*Y == r*Y+3*Z == r*Z+3*T == r*T+3*X
        assert 0 < Z < X < T < Y
        leaves = [(m,y,z+T-Y) for m,y,z in leaves]
        sizes = [X,Y,Z,T]
        for j in range(1,4):
            leaves.append((n,sizes[j]/(n*W),sizes[j-1]-sizes[(j+1)%4]))
        H += 3*Y
        X += Y+Z+T

    U = max(y*u-z for _,y,z in leaves)
    assert sum(n*y*W for n,y,z in leaves)==X
    assert sum(n*y*W*z for n,y,z in leaves)==0
    assert 0 < H < X and H/X > F(999994,1000000)
    credit = 2*sum(n*y*(y*y*V+W*z*z) for n,y,z in leaves)/U

    def forced(y,z):
        a4 = w[4]*y*(1+(y*d[4]+z)/U)
        a0 = w[0]*y*(1+(y*d[0]+z)/U)
        return 266*y*max(0,y*w[5]-a4)+726*y*max(0,a0-y*(w[1]+w[3]))

    bound = sum(n*forced(y,z) for n,y,z in leaves)
    N = 9*sum(n for n,_,_ in leaves)
    assert N==36729 and bound>F(1144,1000)*credit
    # A local tilt preserves every block total. All external costs vanish.
    local,peak = compare(g)
    assert 0 < local <= peak < 1
    print('Tower',N,'forced / credit',float(bound/credit),
          'local loss / local credit',float(local),flush=True)


def report(label, vals):
    peak = max(x[1] for x in vals)
    exact = max(x[0] for x in vals)
    print(label,len(vals),'worst exact',float(exact),'worst peak',float(peak),
          'peak misses',sum(x[1]>1 for x in vals),flush=True)
    assert exact <= 1


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--substitute',action='store_true')
    parser.add_argument('--sample',action='store_true')
    args = parser.parse_args()
    tower()
    report('Base',[compare(matrix(R)) for R in BASE])
    if args.substitute:
        examples = []
        for R in BASE:
            A = matrix(R)
            if max(A.sum(1))>9:
                continue
            for j in range(len(A)):
                for l in [0,1,2,7,8,12]:
                    B = matrix(BASE[l])
                    if max(B.sum(1))>9:
                        continue
                    blocks = [B if u==j else SINGLE for u in range(len(A))]
                    z = compare(A,blocks)
                    if z is not None:
                        examples.append(z)
        report('Substitutions',examples)
    if args.sample:
        examples = []
        for seed in [79467,335,142,117,1861,1197,2440,78888,17377,651117,8337,5943]:
            first = seed in (79467,335,142,117)
            for A,w,co in square_candidates(1050 if first else 1950,Counter(),3,seed):
                if max(A.sum(1))<=(10 if first else 12) and co!=sum(w):
                    examples.append(compare(A))
        report('Sample',examples)


if __name__ == '__main__':
    main()
