"""Adaptive head pricing tests. Run on Colab."""
from collections import Counter
from fractions import Fraction as F

import numpy as np

from check_gap_prices import BASE
from check_graph_discounts import data, levels
from check_neighborhood_weights import matrix
from check_pivot_routing import flat_weights, square_candidates


def family(r):
    # Unit demands can always use j -> j+r+1 on every row.
    n=3*r+2
    G=np.zeros((n,n),dtype=int)
    for i in range(n):
        for d in list(range(1,r))+[r+1]:
            G[i,(i+d)%n]=1
    E,F2=data(G)
    assert np.trace(G@G@G)==0 and np.array_equal(E,F2)
    gap={r,2*r+2}|set(range(r+2,2*r+1))
    assert set(np.flatnonzero(E[0]))==gap
    assert all({r,r+j+1}<=set(np.flatnonzero(E[0]*G[j])) for j in range(1,r))
    assert set(np.flatnonzero(E[0]*G[r+1]))==gap-{r}
    assert set(np.flatnonzero(E[0]*G[1]))=={r,r+2}
    for i in range(n):
        targets=set()
        for j in np.flatnonzero(G[i]):
            k=(j+r+1)%n
            assert G[j,k] and E[i,k] and k not in targets
            targets.add(k)
    h,s=levels(G,[1]*n,[1]*n)
    assert set(s.values())=={F(1,r+1)}
    assert set(h.values())=={F(r+1,r)}
    for j in range(1,n//2+1):
        M={0,j}
        while len(M)<n:
            old=len(M)
            inside=list(M)
            expanded=np.any(G[inside]!=G[0],axis=0)|np.any(G[:,inside].T!=G[:,0],axis=0)
            M.update(np.flatnonzero(expanded).tolist())
            assert old<len(M)
    print('prime',n,'r',r,'reserve',min(s.values()),flush=True)


def best_fixed(g, w):
    """All the demand on one predetermined head, with optimal routing."""
    _,s = levels(g,w,w)
    e,_ = data(g)
    W = sum(w)
    baseline = sum(w[k]*w[i]*(-v) for (i,k),v in s.items() if v<0)
    M = []
    for j in range(len(g)):
        loss = baseline
        parents = np.flatnonzero(g[:,j])
        d = sum(w[i] for i in parents)-sum(w[k] for k in np.flatnonzero(g[j]))
        for i in parents:
            X = np.flatnonzero(g[j]*e[i])
            loss -= w[i]*sum(w[k]*(-s[k,i]) for k in X if s[k,i]<0)
            loss += w[i]*max(0,min(s[k,i] for k in X))*(W-sum(w[k] for k in X))
        M.append(2*W*d-loss)
    return max(M)/W**2


def switch():
    """Two allowed price systems with disjoint sets of successful heads."""
    g = matrix(BASE[11])
    w,c = flat_weights(g,3)
    n = len(w)
    W = sum(w)
    E,diag = data(g)
    assert n==16 and W==183731747 and c==153103385
    assert np.array_equal(E,diag) and np.trace(g@g@g)==0
    _,s = levels(g,w,w)
    # Each entry lists a row, a price numerator, and all columns at that price.
    marks = [(0,9,[7,12,13,14,15]), (1,16,[3,7,13,14,15]), (1,8,[5,6,9]),
             (4,9,[2,3]), (5,9,[1,3,7,12,13,14,15]), (6,2,[1,2]),
             (7,4,[0,1]), (7,12,[5,6]), (9,7,[0,1,6]), (11,8,[0,6]),
             (12,11,[5,9]), (13,9,[0,1]), (13,12,[5,6]), (14,9,[0,1]),
             (14,12,[5,6]), (15,8,[0,1]), (15,12,[5,6])]
    t = {(i,k):a for i,a,keys in marks for k in keys}
    assert len(t)==47 and all(0<F(a,30)<=s[k,i] for (i,k),a in t.items())
    B = sum(w[i]*w[k]*a for (i,k),a in t.items())
    d,margin = [],[]
    for j in range(n):
        parents = np.flatnonzero(g[:,j])
        d.append(sum(w[i] for i in parents)-sum(w[k] for k in np.flatnonzero(g[j])))
        z = sum(w[i]*min(t.get((i,k),0) for k in np.flatnonzero(E[i]*g[j]))
                for i in parents)
        margin.append(B+W*(60*d[j]-z))
    high = [j for j in range(n) if d[j]>=0]
    winners = [j for j in range(n) if margin[j]>=0]
    assert high==[0,2,4,10] and min(d[j] for j in high)>0
    assert set(winners)==set(range(n))-set(high)-{8}
    assert max(d[j] for j in winners)<0
    print('30 * base',B,'30 * margins at old winners',[margin[j] for j in high],flush=True)


def concentrated():
    """Stress the coefficient away from the equalizer locus."""
    g = matrix([1282,268,1696,496,1313,1089,1409,1041,1028,249,2048,522])
    e,diag = data(g)
    assert np.array_equal(e,diag) and np.trace(g@g@g)==0
    M = 1000
    w = [M if i in [0,4,7,10] else 1 for i in range(12)]
    _,s = levels(g,w,w)
    t = {(1,4):1-M, (11,0):1-M, (11,4):1-M, (11,7):1-M}
    t.update({(i,7):1-F(2*M,3) for i in [1,5,8]})
    t.update({(i,11):1-F(1,M) for i in [0,4,7]})
    assert all(min(0,s[k,i])<=v<=max(0,s[k,i]) for (i,k),v in t.items())
    B = sum(w[i]*w[k]*v for (i,k),v in t.items())
    assert B == -6*M*M+10*M-3
    margin = []
    for j in range(12):
        parents = np.flatnonzero(g[:,j])
        d = sum(w[i] for i in parents)-sum(w[k] for k in np.flatnonzero(g[j]))
        z = sum(w[i]*min(t.get((i,k),0) for k in np.flatnonzero(e[i]*g[j]))
                for i in parents)
        margin.append(B+sum(w)*(F(149,100)*d-z))
    assert max(margin)==F(-153479,25)
    print('concentrated',max(margin),flush=True)


def main(sample):
    concentrated()
    switch()
    for r in [2,3,4,5,6,7,8,9,10,11,12,17,23,35,51]:
        family(r)
    missed = []
    for i,R in enumerate(BASE):
        g = matrix(R)
        w,_ = flat_weights(g,3)
        z = best_fixed(g,w)
        if z<0:
            missed.append(i)
            print('no fixed head',i,'margin',float(z),flush=True)
    assert missed==[8,11]
    if sample:
        count = 0
        for seed in (79467,335,142,117,1861,1197,2440,78888,17377,651117,8337,5943):
            first = seed in (79467,335,142,117)
            for g,w,c in square_candidates(1050 if first else 1950,Counter(),3,seed):
                if sum(w)==c or max(g.sum(1))>(10 if first else 12):
                    continue
                assert best_fixed(g,w)>=0
                count += 1
        print('sample',count,flush=True)


if __name__ == '__main__':
    import sys
    main('--sample' in sys.argv)
