"""Exact DAG experiments. Use python -B dag_lab.py --help. No network or repo imports."""
import os
for key in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[key] = "1"

import argparse
from fractions import Fraction as F
import json
from math import gcd, lcm
from pathlib import Path

import numpy as np
import sympy as sp
from sympy.polys.matrices import DomainMatrix as DM

from dag_controls import controls, interval, lex, masks
from dag_identities import uniform_check, sum_of_squares, extra_fixtures
from dag_search import search, prime, saturated


def encode(A):
    return tuple(sum(1 << int(j) for j in np.flatnonzero(a)) for a in A)


def solve(M, rhs):
    """Exact rational solution of an integral matrix against a rational RHS."""
    if not rhs:
        return []
    den = lcm(*(x.denominator for x in rhs))
    a = DM.from_list(M, sp.ZZ)
    b = DM.from_list([[int(v * den)] for v in rhs], sp.ZZ)
    y, t = a.solve_den(b)
    return [F(int(x[0]), den * int(t)) for x in y.to_list()]


def equalizers(A, q):
    B = np.eye(len(A), dtype=np.int64) + q * A
    one = [1] * len(A)
    p = solve(B.tolist(), one)
    r = solve(B.T.tolist(), one)
    assert min(p) > 0 and min(r) > 0 and sum(p) == sum(r)
    return p, r


def free(A, q):
    assert np.array_equal(A, A.astype(bool)) and not A.trace() and not (A * A.T).any()
    W = A.astype(np.int64)
    for _ in range(2, q + 1):
        W = W @ A
        if W.trace():
            return False
    return True


def sweep(B, w, Z, h, low, reciprocal=False):
    """Solve the interior H and return all boundary residuals of Nv, exactly.

    B = I + qA, w = t p, Z = t z, N = diag(z) - h B diag(p).
    low is the list of fixed boundary vertices. Returns t*Nv and v.
    """
    n = len(w)
    T = set(low)
    H = [i for i in range(n) if i not in T]
    t = sum(b * x for b, x in zip(B[0], w))
    v = [F(h*t, Z[i]) if reciprocal else F(1) for i in range(n)]
    M = [[(Z[i] if i == j else 0) - h*B[i][j]*w[j] for j in H] for i in H]
    rhs = [h*sum(B[i][j]*w[j]*v[j] for j in low if B[i][j]) for i in H]
    for i, x in zip(H, solve(M, rhs)):
        v[i] = x
    def row(i):
        return Z[i]*v[i] - h*sum(b*a*x for b,a,x in zip(B[i],w,v) if b)
    assert all(row(i) == 0 for i in H)
    return [row(i) for i in low], v


def check(A, q, *, search_hit=False):
    """Replay each label over Q. No floating sign decisions are used here."""
    A = A.astype(np.int64)
    p, r = equalizers(A, q)
    if search_hit:
        assert p != r and prime(A) and saturated(A, q)
    t = lcm(*(x.denominator for x in p))
    w = [int(x*t) for x in p]
    n, h, P = len(A), q-2, sum(p)
    assert gcd(t, q) == 1 and all((x-t) % q == 0 for x in w)
    B = (np.eye(n, dtype=np.int64)+q*A).tolist()
    assert all(sum(b*x for b,x in zip(row,w)) == t for row in B)
    assert all(sum(b*x for b,x in zip(row,r) if b) == 1 for row in zip(*B))
    Z = [q*sum(w)-t-sum(b*x for b,x in zip(row,w)) for row in zip(*B)]
    assert min(Z) > 0
    d = [F(x-h*t, t) for x in Z]
    L = [i for i in range(n) if d[i] <= 0]
    H = [i for i in range(n) if d[i] > 0]
    delta = q*(P-1)
    assert sum(x*y for x,y in zip(p,d)) == P*delta
    # Positive margins are good. None means the antecedent is empty.
    arithmetic = {i: sum(b*x*y for b,x,y in zip(B[i],p,d) if b) for i in range(n)}
    reciprocal = {i: 1-h*sum(F(b*x,z) for b,x,z in zip(B[i],w,Z) if b) for i in L}
    assert all(arithmetic[i] >= h*reciprocal[i] for i in L)
    out = dict(n=n,q=q,P=str(P),low=sum(x<0 for x in d),tie=d.count(0),
               asym=p != r,unequal_multisets=sorted(p) != sorted(r),
               different_degrees=sorted(A.sum(0)) != sorted(A.sum(1)),
               min_height=str(F(min(Z),t)))
    def put(key, val):
        out[key] = None if val is None else str(val)
    put("all_rows", min(arithmetic.values()))
    put("arithmetic", min((arithmetic[i] for i in L),default=None))
    assert sum(p[i]*arithmetic[i] for i in range(n)) == P*delta-sum(
        u*(v-delta)**2 for u,v in zip(p,d))
    assert sum(r[i]*arithmetic[i] for i in range(n)) == P*delta
    put("reciprocal", min(reciprocal.values(),default=None))
    put("tie_arithmetic", min((arithmetic[i] for i in L if not d[i]),default=None))
    if not L:
        # All rows are already strictly positive at v=1.
        out.update(flat=None, green=None, mean=None)
    else:
        s,v = sweep(B,w,Z,h,L)
        assert min(v)>=0 and max(v)<=1
        mean = sum(p[i]*x for i,x in zip(L,s))/t
        a = sum(p[i]*(1-v[i]) for i in H)
        energy = sum(p[i]*d[i]*(1-v[i]) for i in H)
        assert mean == delta*(P+h*a) - (h+1)*energy
        assert energy >= 0 and (not H or energy > 0)
        put('mean',mean)
        put('flat',min(s)/t)
        u,v = sweep(B,w,Z,h,L,True)
        put('green',min(u)/t)
        if min(u)>=0:
            assert P>=1
    # Rejected variant. Only try a nonempty strict interior and an actual boundary.
    I = [i for i in range(n) if d[i]<0]
    J = [i for i in range(n) if d[i]>=0]
    out['opposite'] = None
    if I and J:
        try:
            s,v=sweep(B,w,Z,h,J)
            put('opposite',min(s)/t)
            if min(v)<=0:
                out['opposite']='nonpositive'
        except sp.polys.matrices.exceptions.DMNonInvertibleMatrixError:
            out['opposite']='singular'
    return out


def boundary(A, q, expanded=False):
    """Balance an actual strict control using only ordinary cyclic blocks.

    Full quotient labels for block 0 have their real internal heights. The
    outer check is exact even when the combinatorial lift is not materialized.
    """
    p,r=equalizers(A,q)
    P=sum(p)
    assert P<1
    a=1/P-1
    M=1
    while (q-1)*a>=M:
        M+=q
    a/=M
    x=1/(q+1+a)
    s=1-(q-1)*a
    assert 0<s<1 and gcd(s.numerator,q)==1
    k=pow(s.numerator,-1,q)
    while k*(s.denominator-s.numerator)<q or k*s.numerator<=1:
        k+=q
    m=k*s.denominator
    b=(k*s.numerator-1)//q
    assert m>=q*(b+1)+1
    D=[1+a]*(q-1)+[s,F(1)]
    C=sp.diag(*D)+q*sp.Matrix(interval(q+1))
    e=sp.ones(q+1,1)
    right=[F(v) for v in C.inv()*e]
    left=[F(v) for v in C.inv().T*e]
    assert right==[x]*q+[(1+a)*x] and min(left)>0 and sum(left)==1
    z0=[q*P-1-y for y in (sp.eye(len(A))+q*sp.Matrix(A)).T*sp.Matrix(p)]
    # Tight interval with M copies of A, then block 0 in the outer cycle.
    zinner=[(F(y)+(q-2)*(M-1)*P)/(1+(M-1)*P) for y in z0]
    exterior=q*(1-right[0]-right[1]-right[-1])
    zblock=[(1+a)*x*y+exterior for y in zinner]
    h=q-2
    assert sum(u*y for u,y in zip(p,zblock))/P == h-q*a*x
    tie=(q-2)*right[-1]+q*(1-right[0]-right[-1]-right[-2])
    assert tie==h
    drift=-q*q*a*x*x
    recip=h*(right[-1]/h+q*x*sum(u/y for u,y in zip(p,zblock))/P)-1
    assert recip >= -drift/h > 0
    out=dict(M=M,m=m,b=b,alpha=str(a),root_height=str(tie),
             drift=str(drift),b_root=str(recip),P='1',n=(q-1)*M*len(A)+m+1)
    if expanded:
        inner=lex(interval(M,(M-1)//q),[A]*M)
        G=lex(interval(q+1),[inner]*(q-1)+[interval(m,b),interval(1)])
        # Verify the lifted solutions by multiplication, avoiding large inversions.
        p1=[right[0]*v/(P*M) for v in p]*M*(q-1)+[right[-2]/m]*m+[right[-1]]
        r1=[left[i]*v/(P*M) for i in range(q-1) for _ in range(M) for v in r]
        r1+=[left[-2]/m]*m+[left[-1]]
        assert len(G)==out['n'] and sum(p1)==sum(r1)==1 and min(p1+r1)>0
        def action(G,y):
            return [y[i]+q*sum(y[j] for j in np.flatnonzero(row)) for i,row in enumerate(G)]
        assert action(G,p1)==action(G.T,r1)==[1]*len(G)
        z=[q-1-y for y in action(G.T,p1)]
        assert z[-1]==h and z[:len(A)]==zblock
        assert action(G,[u*(v-h) for u,v in zip(p1,z)])[-1]==drift
        assert action(G,[h*u/v for u,v in zip(p1,z)])[-1]-1==recip
        assert not free(G,q)
        out['expanded']=True
        out['uniform']=uniform_check(G,q,p1,r1,drift)
    return out


def score(A,p,q,mode):
    B=np.eye(len(A))+q*A
    z=q*p.sum()-1-B.T@p
    h=q-2
    d=z-h
    L=d<=1.e-10
    H=~L
    R=B*p
    if mode=='all_rows':
        return -min(R@d)
    # Reward low labels. On vacuous graphs approach the first crossing.
    if not L.any():
        return -0.5-min(d)
    if mode=='arithmetic':
        return -min((R@d)[L])
    if mode=='reciprocal':
        return max((R@(h/z)-1)[L])
    N=np.diag(z)-h*R
    v=h/z if mode=='green' else np.ones(len(A))
    v[H]=np.linalg.solve(N[np.ix_(H,H)],(-N[:,L]@v[L])[H])
    return -min((N@v)[L])


def extras():
    # Block j is independent. At j=0 it replaces the initial cycle.
    for q in (3,4,5):
        for k in range(1,9):
            n=q*k+1
            for j in (0,1,n-1):
                B=[interval(1)]*n
                B[0]=interval(q+2)
                B[j]=np.zeros((2,2),dtype=np.int64)
                yield f'block-{q}-{k}-{j}',q,lex(interval(n,k),B)


def runs():
    Ns={3:(10,11,12,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,31),
        4:(18,19,23,25,26,27,30,31),5:(24,26,27,28,31)}
    for q,ns in Ns.items():
        for i,n in enumerate(ns):
            yield q,n,('arithmetic','green','reciprocal','flat')[i%4],None
    for name,q,A in controls():
        if name in ('Inverse10','Shift10','Mirror14','Arc12','SplitCrown18','Mirror10'):
            yield q,len(A),'green',A
            yield q,len(A),'arithmetic',A

    for q,ns in Ns.items():
        for n in ns:
            yield q,n,'all_rows',None


def sweep_search(steps, seed):
    pool={}
    stats=[]
    for i,(q,n,mode,A) in enumerate(runs()):
        def visit(M,p,r):
            pool[q,encode(M)]=None
        s=search(q,n,seed+7919*i,steps,lambda M,p,r: score(M,p,q,mode),visit,initial=A)
        s['objective']=mode
        stats.append(s)
        print(f'run {i+1} q={q} n={n} {mode} eligible={s["eligible"]} union={len(pool)}',flush=True)
    return stats, sorted(pool)


METRICS=('all_rows','arithmetic','reciprocal','tie_arithmetic','green','mean','flat','opposite')


def summary(rows):
    def metrics(k):
        a=[r[k] for r in rows if r[k] is not None]
        active=len(a)
        a=[F(x) for x in a if x not in ('singular','nonpositive')]
        return dict(active=active,invalid=active-len(a),negative=sum(t<0 for t in a),zero=a.count(0),
                    smallest=str(min(a)) if a else None)
    return dict(total=len(rows),strict_low=sum(r['low']>0 for r in rows),
                different_degrees=sum(r['different_degrees'] for r in rows),
                unequal_multisets=sum(r['unequal_multisets'] for r in rows),
                low_different_degrees=sum(r['low']>0 and r['different_degrees'] for r in rows),
                metrics={k:metrics(k) for k in METRICS})


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--steps',type=int,default=5000,help='mutations per run')
    parser.add_argument('--seed',type=int,default=814889)
    parser.add_argument('--replay',action='store_true',help='recheck existing exact masks without annealing')
    parser.add_argument('--controls-only',action='store_true')
    args=parser.parse_args()
    pos,neg,extra,graphs,balanced={},{},{},{},{}
    for i,(name,q,A) in enumerate(controls()):
        assert free(A,q)==(i>=5)
        row=check(A,q)
        if i<5:
            assert all(F(row[k])<0 for k in ('arithmetic','reciprocal','flat','green','mean'))
            neg[name]=row
            balanced[name]=boundary(A,q,True)
        else:
            pos[name]=row
    for name,q,A in extras():
        assert free(A,q)
        extra[name]=check(A,q)
    print('controls',len(pos),'positive,',len(neg),'negative',flush=True)
    print('composites',len(extra),flush=True)
    assert extra['block-3-2-1']['opposite']=='-364167/127795288'
    additional={}
    for name,q,A in extra_fixtures():
        assert free(A,q)
        additional[name]=check(A,q)
    assert additional['split-11']['all_rows']=='-32637895419/851618900224'
    assert additional['flat-13']['flat']=='-41670031761/649705185454'
    assert additional['opposite-14']['opposite']=='-546879/142811282'
    assert additional['mixed-tie-58']['tie_arithmetic']=='1683/16928'
    sos=0
    for q in (3,4,5):
        for k in (1,2,3):
            for extra_length in (0,1):
                blocks=[interval(q+2),interval(2,0)]+[interval(1)]*(q*k-1+extra_length)
                sos+=sum_of_squares(q,k,blocks,equalizers)
    for name,q,A in controls()[5:]:
        sos+=sum_of_squares(q,1,[A]+[interval(1)]*q,equalizers)
    path=Path('dag_search.json')
    if args.replay:
        data=json.loads(path.read_text())
        stats=data['runs']
        keys=data['keys']
    elif args.controls_only:
        stats,keys=[],[]
    else:
        stats,keys=sweep_search(args.steps,args.seed)
        path.write_text(json.dumps(dict(runs=stats,keys=keys),separators=(',',':'))+'\n')
    report=dict(controls=pos,negative=neg,boundary=balanced,composites=extra,additional=additional,sos_rows=sos)
    report['dilution']={q:boundary(interval(3),q,True) for q in (4,5,6)}
    report['search']={}
    grafts={}
    for i,(q,key) in enumerate(keys):
        A=masks(key)
        row=check(A,q,search_hit=True)
        graphs[i]=row
        # All these are substitutions, never counted as primes.
        G=lex(interval(q+1),[A]+[interval(1)]*q)
        assert free(G,q)
        grafts[i]=check(G,q)
        if i%250==0:
            print('exact replay',i,'/',len(keys),flush=True)
    report['graft']={}
    for q in (3,4,5):
        report['graft'][q]=summary([r for r in grafts.values() if r['q']==q])
        active=[row for row in graphs.values() if row['q']==q]
        s=summary(active)
        s.update(proposals=sum(r['steps'] for r in stats if r['q']==q))
        report['search'][q]=s
        print(q,s['total'],s['strict_low'],{k:v['negative'] for k,v in s['metrics'].items()},flush=True)
    report['graft_witnesses']={k:[i for i,r in grafts.items() if r[k] is not None and
                           (r[k] in ('singular','nonpositive') or F(r[k])<0)] for k in METRICS}
    report['witnesses']={k:[i for i,r in graphs.items() if r[k] is not None and
                           (r[k] in ('singular','nonpositive') or F(r[k])<0)] for k in METRICS}
    report['summary']={k:summary(list(a.values())) for k,a in
                       [('controls',pos),('negative',neg),('composites',extra)]}
    target='dag_results.json' if not args.controls_only else 'dag_controls_results.json'
    Path(target).write_text(json.dumps(report,indent=2)+'\n')


if __name__=='__main__':
    main()
