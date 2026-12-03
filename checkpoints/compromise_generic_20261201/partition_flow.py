"""Check class-to-class edge totals for any finite partition with known arc exclusions."""
import argparse
from itertools import permutations
import numpy as np
from scipy.optimize import linprog
from paired_zero_roots import CLASSES,ROW,NEUTRAL,PARENT

def run(n,d,h,t):
    z=n-1-d-h
    sizes=[t,d-1-t,d-t,z+t-d,h+t-d,d-t,1,1]
    if min(sizes)<0:return
    # The last two cells are {y} and {a}.
    cells=[*CLASSES,(None, PARENT),(ROW,None)]
    def allowed(i,j):
        if i==j and sizes[i]<2:return False
        if i>=6 and j>=6:return i==6 and j==7
        if i>=6:return cells[j][i-6]==ROW
        if j>=6:return cells[i][j-6]==PARENT
        return all((a,b) not in ((ROW,PARENT),(NEUTRAL,ROW)) for a,b in zip(cells[i],cells[j]))
    m=8
    var=m*m
    unit=np.eye(var,dtype=np.int64).reshape((m,m,var))
    vec=lambda x:sum(x,np.zeros(var,dtype=np.int64))
    eq=[];ub=[];eqrhs=[];ubrhs=[];tag=[]
    def E(a,b):eq.append(a);eqrhs.append(b)
    def U(a,b,k):ub.append(a);ubrhs.append(b);tag.append(k)
    for i in range(m):
        E(unit[i].sum(axis=0),d*sizes[i])
        U(unit[:,i].sum(axis=0),h*sizes[i],("indeg",i))
        for j in range(i,m):
            possible=sizes[i]*sizes[j] if i!=j else sizes[i]*(sizes[i]-1)
            U(unit[i,j]+unit[j,i],possible,("pair",i,j))
    bounds=[(0,sizes[i]*(sizes[j]-(i==j)) if allowed(i,j) else 0) for i in range(m) for j in range(m)]
    def T(mask):return [i for i in range(m) if mask>>i&1 and sizes[i]>0]
    for mask in range(1,1<<m):
        C=T(mask);cs=sum(sizes[j] for j in C)
        if not C or cs>d:continue
        # C must lie inside W, whose remaining classes can be chosen freely.
        base=set(C)
        for wm in range(1,1<<m):
            W=T(wm)
            if not base.issubset(W):continue
            wsize=sum(sizes[j] for j in W)
            reg=min(max(0,d-sum(sizes[j]-(i==j) for j in range(m) if j not in W and allowed(i,j))) for i in C)
            if reg==0:continue
            for i,ci in enumerate(sizes):
                if not ci:continue
                outside=sum(sizes[j]-(i==j) for j in range(m) if j not in C and allowed(i,j))
                hit=max(0,d-outside)
                if hit==0:continue
                heads=vec(unit[i,j] for j in C)
                parents=vec(unit[j,i] for j in W)
                offset=1+3*(i in W)
                cap=3*(wsize-reg)-offset
                U(3*parents+2*heads,ci*cap,("budget",i,mask,wm,reg))
                U(parents,ci*((cap-2*hit)//3),("floor",i,mask,wm,reg))
    fit=linprog(np.zeros(var),A_eq=eq,b_eq=eqrhs,A_ub=ub,b_ub=ubrhs,bounds=bounds,method="highs")
    print(f"n={n} d={d} h={h} t={t} inequalities={len(ub)} status={fit.status}",flush=True)
    if fit.status!=2:return
    # Find a sparse positive integer contradiction; all row coefficients are integers.
    from scipy.sparse import csr_matrix, hstack, vstack,eye
    import json
    E0=csr_matrix(eq);U0=csr_matrix(ub);lo=-eye(var);hi=eye(var)
    rows=vstack([E0,-E0,U0,lo,hi],format="csr")
    rhs=np.array([*eqrhs,*(-np.array(eqrhs)),*ubrhs,*([0]*var),*[b for _,b in bounds]])
    rr=linprog(np.ones(len(rhs)),A_eq=rows.T,b_eq=np.zeros(var),A_ub=rhs[None,:],b_ub=[-1],bounds=(0,None),method="highs")
    if rr.success:
        from fractions import Fraction
        from math import lcm
        fr=[Fraction(float(x)).limit_denominator(1000000) for x in rr.x]
        denom=lcm(*(x.denominator for x in fr))
        mult=np.array([int(x*denom) for x in fr],dtype=np.int64)
        if (mult@rows).any() or mult@rhs>=0:return
        tags=[*[("out",i) for i in range(m)],*[("negative_out",i) for i in range(m)],*tag,
              *[("lower",i,j) for i in range(m) for j in range(m)],*[("upper",i,j) for i in range(m) for j in range(m)]]
        proof=[(tags[i],int(b)) for i,b in enumerate(mult) if b]
        print(f"exact contradiction {int(mult@rhs)}, {len(proof)} terms",flush=True)
        open(f"/content/tri17-flow-{d}-{t}.json","w").write(json.dumps(dict(n=n,d=d,h=h,t=t,rhs=int(mult@rhs),proof=proof)))

if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("degree",type=int);a=p.parse_args()
    d=a.degree;h=d+1;z=d-2
    for t in range(3*(d-z)+1,d-3*(d-z)):run(3*d,d,h,t)
