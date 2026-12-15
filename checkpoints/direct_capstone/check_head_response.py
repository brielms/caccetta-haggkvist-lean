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


def main(sample):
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
