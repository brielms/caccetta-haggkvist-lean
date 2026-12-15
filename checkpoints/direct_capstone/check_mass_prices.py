"""Mass-preserving comparisons and square extensions. Run on Colab."""
import argparse
from collections import Counter
from fractions import Fraction as F

import numpy as np

from check_gap_prices import BASE, SINGLE, bounds, linear_program, terms
from check_graph_discounts import data, levels
from check_neighborhood_weights import matrix, substitute, circulant
from check_pivot_routing import flat_weights, square_candidates


def loss(A, w, v):
    _, s = levels(A, w, w)
    _, z = levels(A, w, v)
    return sum(w[i]*w[j]*max(0,-s[i,j]*z[j,i]) for i,j in s)


def split_loss(outer, blocks, w, v):
    start, total, U, V = 0, F(0), [], []
    for B in blocks:
        Y = w[start:start+len(B)]
        Z = v[start:start+len(B)]
        U.append(sum(Y))
        V.append(sum(Z))
        if len(B)>1:
            total += loss(B,Y,Z)
        start += len(B)
    return total+loss(outer,U,V)


def compare(A, blocks=None, show=False):
    if blocks is None:
        blocks = [SINGLE]*len(A)
    D = substitute(A, blocks)
    w, c0 = flat_weights(D,3)
    if min(w)<=0:
        return 'nonpositive'
    W = sum(w)
    if W==c0:
        return 'tight'
    assert np.trace(D@D@D)==0 and W>c0
    C = terms(w,A,blocks,True)
    G = [sum(int(u)*v for u,v in zip(row,w)) for row in D.T-data(D)[0]]
    gain = lambda u:sum(a*b for a,b in zip(G,u))
    cap,K = bounds(C,w)
    delta = gain(w)
    assert delta == W*(c0-W)
    sol = linear_program(C,G,W,cap,K,unit=True)
    # A strict positive rational point with exactly the same total.
    v = [max(1,round(x*10**12)) for x in sol.x[:len(w)]]
    q = sum(v)
    v = [x*W for x in v]
    d, Y = bounds([(a,z*q,[(S,f*q) for S,f in cuts],g) for a,z,cuts,g in C],v)
    improvement = gain(v)-q*delta
    penalty = sum(d[g]*K[g]*q+cap[g]*Y[g] for g in range(2))
    if improvement >= penalty and not show:
        return 'coarse'
    v = [F(x,q) for x in v]
    assert sum(v)==W
    actual = split_loss(A,blocks,w,v)
    assert actual*q <= penalty
    margin = gain(v)-delta-actual
    if show:
        assert actual==loss(D,w,v)
        print('n',len(w),'normalized margin',float(margin/-delta),
              'loss',float(actual/-delta),flush=True)
        nested(D,w,c0,v,margin)
    if margin < 0:
        return 'needs improvement'
    return 'actual'


def nested(D,w,c0,v,margin):
    W = sum(w)
    e = W-c0
    g = substitute(circulant(4,1),[D,SINGLE,SINGLE,SINGLE])
    h = [W+F(7,20)*e,W-F(1,10)*e,W+F(1,20)*e]
    u = w+h
    a = v+h
    assert sum(u)==sum(a)
    assert all(sum(u[k] for k in np.flatnonzero(g[i]))*3+u[i]==4*W+F(1,20)*e
               for i in range(len(u)))
    G = g.T-data(g)[0]
    inc = sum((a[j]-u[j])*sum(u[i]*int(G[j,i]) for i in range(len(u))) for j in range(len(u)))
    assert inc-loss(g,u,a)==margin
    _,s=levels(D,w,w)
    deficit=sum(w[i]*w[j]*max(0,-s[i,j]) for i,j in s)
    for step in range(32):
        deficit += F(1,2)*W*e-F(1,200)*e**2
        W,e=4*W+F(3,10)*e,e/4
    assert deficit>15*W*e


def reroute():
    """A fixed set of positive masses and an exact flow. Rows are zero-based."""
    A = matrix(BASE[0])
    w, c = flat_weights(A,3)
    assert w==[2621,923,2771,716,1241,764,302,2165] and c==10934
    v = [2623,921,2771,716,1241,764,302,2165]
    assert sum(v)==sum(w)
    flow = [
        (0,2,5,2771), (1,0,2,2623), (1,3,4,716), (2,3,7,716),
        (2,4,7,1241), (2,5,1,764), (3,4,5,764), (3,4,6,477),
        (3,7,0,2165), (4,5,1,764), (4,6,0,302), (4,7,0,2165),
        (5,1,0,154), (5,1,3,767), (5,6,0,302), (5,7,0,2165),
        (6,0,2,2623), (6,1,3,921), (7,0,2,2623), (7,6,1,302),
    ]
    _, s = levels(A,w,w)
    E = data(A)[0]
    due = {(i,j):v[j] for i,j in zip(*np.nonzero(A))}
    receipt = {ik:0 for ik in s}
    for i,j,k,z in flow:
        assert z>0 and A[i,j] and A[j,k] and E[i,k]
        due[i,j]-=z
        receipt[i,k]+=z
    assert not any(due.values())
    G = A.T-E
    gain = sum((v[j]-w[j])*sum(w[i]*int(G[j,i]) for i in range(len(A))) for j in range(len(A)))
    routed = sum(w[i]*max(0,(receipt[i,k]-w[k])*s[k,i]) for i,k in s)
    original = loss(A,w,v)
    assert gain==11560 and original==F(54379617925,2410806)
    assert routed==F(25880500,2721)
    assert routed<gain<original
    print('canonical margin',gain-original,'rerouted margin',gain-routed,flush=True)


def test():
    reroute()
    parser=argparse.ArgumentParser()
    parser.add_argument('--substitute',action='store_true')
    parser.add_argument('--sample',action='store_true')
    args=parser.parse_args()
    for i,R in enumerate(BASE):
        print('base',i,flush=True)
        assert compare(matrix(R),show=True)=='actual'
    if args.substitute:
        count=Counter()
        for i,R in enumerate(BASE):
            A=matrix(R)
            if max(A.sum(1))>9:
                continue
            for j in range(len(A)):
                for l in [0,1,2,7,8,12]:
                    B=matrix(BASE[l])
                    if max(B.sum(1))>9:
                        continue
                    blocks=[B if u==j else SINGLE for u in range(len(A))]
                    state=compare(A,blocks)
                    count[state]+=1
                    if state=='needs improvement':
                        print('miss',i,j,l,flush=True)
        print('Substitutions',count,flush=True)
    if args.sample:
        count=Counter()
        for seed in [79467,335,142,117,1861,1197,2440,78888,17377,651117,8337,5943]:
            first=seed in (79467,335,142,117)
            for A,w,co in square_candidates(1050 if first else 1950,Counter(),3,seed):
                if max(A.sum(1))<=(10 if first else 12) and co!=sum(w):
                    count[compare(A)]+=1
        print('Sample',count,flush=True)


if __name__=='__main__':
    test()
