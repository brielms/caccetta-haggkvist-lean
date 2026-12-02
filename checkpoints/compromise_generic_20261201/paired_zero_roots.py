"""Condition on an arc between two zero-return vertices of maximum indegree."""
import argparse
from collections import Counter, defaultdict
from itertools import permutations
from pathlib import Path

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix, vstack

from root_budget_flags import certificate, rooted_flag, sample_types


# Each vertex outside the ordered roots is a head, neutral, or parent at both.
ROW, NEUTRAL, PARENT=0,2,3
CLASSES=((ROW,ROW),(ROW,PARENT),(NEUTRAL,ROW),(NEUTRAL,NEUTRAL),(PARENT,PARENT),(PARENT,NEUTRAL))


def build(n,d,h,t,k,with_squares):
    z=n-1-d-h
    sizes=(t,d-1-t,d-t,z-d+t,h-d+t,d-t)
    if min(sizes)<0 or sum(sizes)!=n-2 or not z<d:
        raise ValueError("Incompatible frame populations")
    labels=[{},{}]
    sparse=[([],[],[]),([],[],[])]
    blocks=defaultdict(lambda:([],[],[]))
    count=0
    sides=list(zip(*CLASSES))
    for colors,bits in sample_types(k,sizes,sides[0]):
        def arc(i,j):
            return (bits>>(k*i+j))&1
        if any(arc(i,j) and (sides[1][colors[i]],sides[1][colors[j]]) in ((ROW,PARENT),(NEUTRAL,ROW))
               for i,j in permutations(range(k),2)):
            continue
        eq=Counter(mass=1);ub=Counter()
        for u,v in permutations(range(k),2):
            kept=(u,*(i for i in range(k) if i not in (u,v)))
            fixed=len(kept)
            flag=rooted_flag(tuple(colors[i] for i in kept),
                sum(arc(i,j)<<(fixed*a+b) for a,i in enumerate(kept) for b,j in enumerate(kept)))
            def extension(f):
                return sum(f(i) for i in kept)+(n-2-fixed)*f(v)
            source=CLASSES[colors[u]]
            eq[flag,"out"]+=source.count(PARENT)+extension(lambda i:arc(u,i))-d
            ub[flag,"in"]+=source.count(ROW)+extension(lambda i:arc(i,u))-h
            for j,num in enumerate(sizes[:-1]):
                eq[flag,"size",j]+=extension(lambda i:colors[i]==j)-num
            for anchor in (0,1):
                groups=sides[anchor]
                axis=1-anchor
                other=ROW if anchor==0 else PARENT
                for target in (ROW,NEUTRAL):
                    force=source[anchor]==ROW
                    witnessed=(other==target and source[axis]==PARENT) or any(
                        groups[colors[i]]==target and arc(u,i) for i in kept)
                    if not force and not witnessed:continue
                    inside=(ROW,NEUTRAL) if target==ROW else (NEUTRAL,PARENT)
                    def cost(i):
                        color=groups[colors[i]]
                        return 2*(color==target)*arc(u,i)+3*(color in inside)*arc(i,u)
                    other_cost=2*(other==target)*(source[axis]==PARENT)+3*(other in inside)*(source[axis]==ROW)
                    capacity=z if target==ROW else z+h-d
                    ub[flag,"budget",anchor,target]+=extension(cost)+other_cost+(4 if source[anchor] in inside else 1)-3*capacity
            if with_squares:
                def mode(i,j):return arc(i,j)+2*arc(j,i)
                pair=(colors[u],colors[v],mode(u,v))
                if pair>(colors[v],colors[u],mode(v,u)):continue
                a,b=(9*colors[i]+3*mode(u,i)+mode(v,i) for i in range(k) if i not in (u,v))
                rr,cc,vv=blocks[pair]
                rr.extend((54*a+a,54*b+b,54*a+b,54*b+a))
                cc.extend([count]*4);vv.extend((1,1,n-5,n-5))
        for side,rows in enumerate((eq,ub)):
            rr,cc,vv=sparse[side]
            for key,val in rows.items():
                if val:
                    rr.append(labels[side].setdefault(key,len(labels[side])))
                    cc.append(count);vv.append(val)
        count+=1
    def mat(trip,m):
        r,c,v=trip
        return coo_matrix((v,(r,c)),shape=(m,count),dtype=np.int64).tocsr()
    return [mat(rows,len(labels[j])) for j,rows in enumerate(sparse)],labels,{p:mat(rows,54**2) for p,rows in blocks.items()}


def run(n,d,h,t,k,seconds,out,squares):
    (eq,ub),labels,gram=build(n,d,h,t,k,squares)
    print(f"n={n} d={d} h={h} common={t} labels={k} columns={eq.shape[1]} eq={eq.shape[0]} upper={ub.shape[0]}",flush=True)
    rhs=np.zeros(eq.shape[0]);rhs[labels[0]["mass"]]=1
    params=dict(model="paired-zero-roots",n=n,d=d,h=h,t=t,k=k,squares=[])
    if not squares:
        fit=linprog(np.zeros(eq.shape[1]),A_eq=eq,b_eq=rhs,A_ub=ub,b_ub=np.zeros(ub.shape[0]),
                    method="highs-ipm",options={"time_limit":seconds})
        print(f"LP status={fit.status} {fit.message}",flush=True)
        if fit.status==2:certificate(eq,ub,labels,seconds,out,params)
        return
    from sdp_factors import separate
    from direct_moments import export
    from pair_moments import export_dual
    emit=lambda y,z,p,m:export(eq,ub,labels,gram,y,z,p,m,out,params)
    rec,raw,norm,slack=separate(eq,ub,rhs,gram,n-5,seconds,"CLARABEL",direct=emit)
    if rec and slack is not None and slack>1e-9:
        export_dual(eq,vstack([ub,*norm],format="csr"),labels,ub.shape[0],rec,raw,seconds,out,params)


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    for name in ("n","d","h","t"):p.add_argument(name,type=int)
    p.add_argument("--labels",type=int,choices=(3,4),default=3)
    p.add_argument("--seconds",type=int,default=100)
    p.add_argument("--squares",action="store_true");p.add_argument("--out",type=Path,required=True)
    a=p.parse_args()
    if a.squares and a.labels!=4:p.error("Pair squares require four labels")
    run(a.n,a.d,a.h,a.t,a.labels,a.seconds,a.out,a.squares)
