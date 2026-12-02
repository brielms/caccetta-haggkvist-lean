"""Two adjacent maximum roots with zero or one exceptional neutral at each root."""
import argparse
from collections import Counter
from itertools import permutations
from pathlib import Path
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
from root_budget_flags import certificate,rooted_flag,sample_types

R,Z,P=0,2,3
BASE=((R,R),(R,P),(Z,R),(Z,Z),(P,P),(P,Z))
def populations(d,h,z,t,ytype,atype,same):
    # ytype describes y's returning neutral as seen by a, atype conversely.
    pa=int(atype==R);pb=int(ytype==P)
    cells=list(BASE);sizes=[t,d-1-t-pa,d-t,z-d+t-pb,h-d+t+pa-pb,d-t-pa+pb]
    flags=[(False,False) for _ in BASE]
    exc=[]
    if ytype!=-1:exc.append(((Z,ytype),(True,same)))
    if atype!=-1 and not same:exc.append(((atype,Z),(False,True)))
    for c,mark in exc:
        if c in BASE:sizes[BASE.index(c)]-=1
        cells.append(c);sizes.append(1);flags.append(mark)
    return cells,sizes,flags

def run(n,d,h,t,ys,as_,same,k,seconds,path):
    z=n-1-d-h
    cells,sizes,flags=populations(d,h,z,t,ys,as_,same)
    if min(sizes)<0 or sum(sizes)!=n-2:return
    labels=[{},{}];data=[([],[],[]),([],[],[])];count=0
    proj=[[1 if f[j] else c[j] for c,f in zip(cells,flags)] for j in range(2)]
    for colors,bits in sample_types(k,sizes,proj[0]):
        def arc(i,j):return (bits>>(k*i+j))&1
        if any(arc(i,j) and (proj[1][colors[i]],proj[1][colors[j]]) in ((R,P),(Z,R)) for i,j in permutations(range(k),2)):continue
        eq,ub=Counter(mass=1),Counter()
        for u,v in permutations(range(k),2):
            K=(u,*(a for a in range(k) if a not in (u,v)));m=len(K)
            key=rooted_flag(tuple(colors[a] for a in K),sum(arc(i,j)<<(m*a+b) for a,i in enumerate(K) for b,j in enumerate(K)))
            def ext(f):return sum(f(i) for i in K)+(n-2-m)*f(v)
            cu=cells[colors[u]];fu=flags[colors[u]]
            for j,num in enumerate(sizes[:-1]):
                eq[key,"size",j]+=ext(lambda i:colors[i]==j)-num
            eq[key,"out"]+=ext(lambda i:arc(u,i))+cu.count(P)-d
            inc=ext(lambda i:arc(i,u))+cu.count(R)
            ub[key,"in"]+=inc-h
            for j in (0,1):
                other=1-j; oc=R if j==0 else P
                masked=ys!=-1 if j==0 else as_!=-1
                # Each neutral at a maximum lies downstream of a row. The
                # reverse two-step condition uses saturation at exactly one return.
                if cu[j]==Z:
                    ub[key,"reach",j]+=1-ext(lambda i:cells[colors[i]][j]==R and arc(i,u))-int(oc==R and cu[other]==R)
                    if masked and not fu[j]:
                        ub[key,"back",j]+=1-ext(lambda i:cells[colors[i]][j]==P and arc(u,i))-int(oc==P and cu[other]==P)
                for group in (R,Z):
                    def member(i):return cells[colors[i]][j]==group and not (group==Z and flags[colors[i]][j])
                    def inside(c):return c!=P if group==R else c!=R
                    # A row which misses another row has at least two neutral heads.
                    lost=(oc==R and cu[other]!=P) or any(i!=u and cells[colors[i]][j]==R and not arc(u,i) for i in K)
                    force=cu[j]==R and (z<d if group==R else (not masked or lost))
                    triggered=force or (fu[j] and group==R) or (oc==group and cu[other]==P) or any(member(i) and arc(u,i) for i in K)
                    if not triggered:continue
                    cost=ext(lambda i:2*member(i)*arc(u,i)+3*inside(cells[colors[i]][j])*arc(i,u))
                    cost+=2*(oc==group)*(cu[other]==P)+3*inside(oc)*(cu[other]==R)
                    cap=z if group==R else z+h-d
                    ub[key,"budget",j,group]+=cost+(4 if inside(cu[j]) else 1)-3*cap
                    ub[key,"hit",j,group]+=1-ext(lambda i:member(i)*arc(u,i))-int(oc==group and cu[other]==P)
            # Count visible returning neighbours. In the same row any two
            # sources share a head; parents share the distinguished root.
            fixed=(*K,k,k+1)
            def edge(i,j):
                if i>=k and j>=k:return i==k and j==k+1
                if i>=k:return cells[colors[j]][i-k]==R
                if j>=k:return cells[colors[i]][j-k]==P
                return arc(i,j)
            def seen(i):
                if i==u or edge(u,i) or edge(i,u):return 0
                dense=i<k and any(cu[j]==cells[colors[i]][j] and (cu[j] in (R,P) or
                     (cu[j]==Z and not fu[j] and not flags[colors[i]][j] and z+h<2*d)) for j in (0,1))
                return int(dense or any(edge(u,o) and edge(i,o) for o in fixed))
            ub[key,"marks"]+=ext(seen)+seen(k)+seen(k+1)-1+z*(inc-h)
            if sum(seen(i) for i in fixed)>1:ub[key,"low"]+=inc-h+1
        for b,row in enumerate((eq,ub)):
            rr,cc,vv=data[b]
            for a,w in row.items():
                if w:rr.append(labels[b].setdefault(a,len(labels[b])));cc.append(count);vv.append(w)
        count+=1
    mats=[coo_matrix((v,(r,c)),shape=(len(ls),count),dtype=np.int64).tocsr() for (r,c,v),ls in zip(data,labels)]
    eq,ub=mats;rhs=np.zeros(eq.shape[0]);rhs[labels[0]["mass"]]=1
    opts=dict(model="sparse-paired-arc",n=n,d=d,h=h,t=t,ys=ys,as_=as_,same=same,k=k)
    print(opts,"samples",count,flush=True)
    fit=linprog(np.zeros(count),A_eq=eq,b_eq=rhs,A_ub=ub,b_ub=np.zeros(ub.shape[0]),method="highs-ipm",options={"time_limit":seconds})
    print(f"LP status={fit.status} {fit.message}",flush=True)
    if fit.status==2:certificate(eq,ub,labels,seconds,path,opts)

if __name__=="__main__":
    p=argparse.ArgumentParser()
    for x in ("n","d","h","t","ys","as_","k"):p.add_argument(x,type=int)
    p.add_argument("--same",action="store_true");p.add_argument("--seconds",type=int,default=100);p.add_argument("--out",type=Path,required=True)
    a=p.parse_args();run(a.n,a.d,a.h,a.t,a.ys,a.as_,a.same,a.k,a.seconds,a.out)
