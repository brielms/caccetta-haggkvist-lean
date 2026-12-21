"""Independent exact checks for the two arithmetic constructions in dag_foundation."""
from fractions import Fraction as F
from math import lcm

import numpy as np

from dag_controls import interval, lex, masks


def extra_fixtures():
    """Return examples with an active tie, and counterexamples to stronger tests."""
    one=interval(1)
    for q in (3,4,5):
        yield f'tie-{q}',q,lex(interval(q+1),[interval(q+1,0),interval(q+2)]+[one]*(q-1))
    yield 'mixed-tie-58',3,lex(interval(7,2),[interval(27),interval(26,2)]+[one]*5)
    a=masks([48,5,128,70,544,524,19,337,75,270])
    yield 'split-11',3,lex(a,[one,interval(2,0)]+[one]*8)
    a=masks([32,64,640,384,768,30,29,19,7,11])
    yield 'flat-13',3,lex(interval(4),[a]+[one]*3)
    a=masks([46,88,186,368,736,1472,2944,5888,11264,7425,14338,12293,8203,23])
    yield 'opposite-14',3,a


def uniform_check(G,q,p,r,drift):
    """All rows of the integral lift by block sums, with no dense lifted matrix."""
    t=lcm(*(v.denominator for v in p))
    t*=pow(t,-1,q)
    w=[int(v*t) for v in p]
    assert sum(w)==t and all(k>0 and k%q==1 for k in w)
    k=[(x-1)//q for x in w]
    left=[v/u for u,v in zip(w,r)]
    deg=(t-1)//q
    assert min(left)>0
    assert all(k[i]+sum(w[j] for j in np.flatnonzero(row))==deg for i,row in enumerate(G))
    incoming=[]
    for i,row in enumerate(G.T):
        idx=np.flatnonzero(row)
        incoming.append(k[i]+sum(w[j] for j in idx))
        assert (1+q*k[i])*left[i]+q*sum(w[j]*left[j] for j in idx)==1
    assert incoming[-1]==deg
    surplus=k[-1]*incoming[-1]+sum(w[j]*incoming[j] for j in np.flatnonzero(G[-1]))-deg**2
    assert surplus>0 and drift==-F(q*q*surplus,t*t)
    return dict(order=t,degree=deg,excess=surplus)


def sum_of_squares(q,k,blocks,equalizers):
    """Check all terms of the interval identity, including intermediate windows."""
    sub=[equalizers(A,q)[0] for A in blocks]
    n,h=len(blocks),q-2
    assert n>=q*k+1
    G=lex(interval(n,k),blocks)
    p,_=equalizers(G,q)
    def edata(A,p):
        d=[q*sum(p)-(q-1)-v-q*sum(p[j] for j in np.flatnonzero(A[:,i]))
           for i,v in enumerate(p)]
        return [p[i]*d[i]+q*sum(p[j]*d[j] for j in np.flatnonzero(A[i]))
                for i in range(len(A))]
    E=edata(G,p)
    y=[]
    start=0
    for v in sub:
        c=p[start]/v[0]
        assert p[start:start+len(v)]==[c*a for a in v]
        y.append(c)
        start+=len(v)
    x=[a*sum(v) for a,v in zip(y,sub)]
    assert all(a>=b for a,b in zip(x,y))
    gap=[sum(x[(j+s)%n] for s in range((q-1)*k+1,n-k)) for j in range(n)]
    pi=[1]+[q]*k
    def K(v):
        return [v[-1]]+[((q-1)*v[j]+v[j-1])/q for j in range(1,k+1)]
    def power(v,l):
        for _ in range(l):
            v=K(v)
        return v
    def dot(v,u):
        return sum(a*b*c for a,b,c in zip(pi,v,u))
    start=0
    for i in range(n):
        v=[y[i]]+[x[(i+j)%n] for j in range(1,k+1)]
        D=[[F(0)]+[x[(i+l*k+j)%n]-y[(i+l*k+j)%n] for j in range(1,k+1)]
           for l in range(h+1)]
        e=[gap[(i+j)%n] for j in range(k+1)]
        sq=sum(dot(v,v)-dot(v,power(v,l)) for l in range(1,h+1))
        correction=dot(v,D[0])+dot(v,power(D[0],h))+q*dot(v,e)
        correction+=sum(dot(v,power(D[l],h-l)) for l in range(1,h+1))
        assert min(sq,correction)>=0
        for a in edata(blocks[i],sub[i]):
            assert E[start]==y[i]**2*a+sq+correction
            start+=1
    return len(G)
