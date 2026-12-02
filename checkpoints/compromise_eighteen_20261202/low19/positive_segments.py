"""Color consecutive blocks of the small-set peeling order on the nonreturning neutrals."""
import argparse
from collections import Counter,defaultdict
from itertools import combinations,permutations
from pathlib import Path

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix,vstack

from root_budget_flags import certificate, rooted_flag, sample_types
from confined_cuts import candidates


def build(r,blocks,k,cone,score_cap):
    n=54; d=18; h=19; z=16; tail=16-r
    assert sum(blocks)==tail
    groups=[0,1,3]+[2]*len(blocks)
    sizes=[d,r,h]+list(blocks)
    mask={(a,b) for a in range(len(groups)) for b in range(len(groups))
          if (groups[a],groups[b]) not in ((0,3),(2,0))}
    root=len(groups)
    mask|={(root,0),(2,root)}
    cuts=candidates(sizes+[1],mask)
    rows=[{},{}];data=[([],[],[]),([],[],[])];grams=defaultdict(lambda:([],[],[]));count=0
    for cols,bits in sample_types(k,sizes,groups):
        cl=cols+(root,)
        def arc(i,j):
            return int((cl[i],cl[j]) in mask) if (i==k or j==k) else (bits>>(k*i+j))&1
        def mode(i,j):return arc(i,j)+2*arc(j,i)
        eq=Counter(mass=1);ub=Counter()
        for u,v in permutations(range(k),2):
            kept=(u,*(i for i in range(k) if i not in (u,v)))
            flag=rooted_flag(tuple(cols[i] for i in kept),
                sum(arc(i,j)<<((k-1)*a+b) for a,i in enumerate(kept) for b,j in enumerate(kept)))
            fixed=kept+(k,); mult=54-len(fixed)
            def total(f):return sum(f(i) for i in fixed)+mult*f(v)
            eq[flag,"out"]+=total(lambda i:arc(u,i))-d
            ub[flag,"in"]+=total(lambda i:arc(i,u))-h
            for j,s in enumerate(sizes):
                eq[flag,"size",j]+=total(lambda i:cl[i]==j)-s
            for j,(A,B,size) in enumerate(cuts):
                possible=sum(sizes[b]-(b==cl[u]) for b in range(root) if b not in A and (cl[u],b) in mask)
                possible+=int((cl[u],root) in mask and root not in A)
                if possible>=d and not any(cl[i] in A and arc(u,i) for i in fixed): continue
                ub[flag,"cut",j]+=total(lambda i:2*arc(u,i)*(cl[i] in A)+3*arc(i,u)*(cl[i] in B))+3*(18+int(cl[u] in B)-size)+1
            for center in (u,k):
                deg=total(lambda i:arc(i,center))
                ns=[a for a in fixed if a!=center and not mode(a,center)]
                for length in range(1,len(ns)+1):
                    for targets in combinations(ns,length):
                        paths=total(lambda i:arc(center,i)*sum(arc(i,a) for a in targets))
                        ub[flag,"reach",center==k,tuple(sorted(cl[a] for a in targets))]+=deg+length-paths-20
            for a in (u,k):
                for x,y in permutations(fixed,2):
                    if not arc(x,a) or not arc(a,y):continue
                    inc=total(lambda i:arc(i,a))
                    reverse=total(lambda i:arc(y,i)*arc(i,x))
                    inside=total(lambda i:arc(a,i)*arc(x,i)*arc(i,y))
                    strict=any(i!=a and i!=x and i!=y and not mode(a,i) and not (arc(y,i) and arc(i,x)) for i in fixed)
                    ub[flag,"rectangle",a==k,cl[x],cl[y]]+=2*inside+3*inc+3*reverse+int(strict)-105
            if cl[u]>=3:
                if score_cap is not None:
                    pq=total(lambda i:(cl[i]==0)*arc(i,u)+(cl[i]==2)*arc(u,i))
                    ub[flag,"path_sum_cap"]+=pq-score_cap
                j=cl[u]-3; s=blocks[j]; num=sum(blocks[j:])
                base=(num-1)//3
                later=total(lambda i:arc(u,i)*(cl[u]<cl[i]<root))
                now=later+total(lambda i:arc(u,i)*(cl[i]==cl[u]))
                ub[flag,"later"]+=later-base
                ub[flag,"now"]+=now-((num-s)//3+s-1)
                fsum=sum((num-1-t)//3 for t in range(s))
                # Clear denominators and relative sample frequency: this part
                # is unconditional within the block, and uniform over the order.
                ub["segment_later",j]+=s*later-fsum
                ub["segment_now",j]+=s*now-fsum-s*(s-1)//2
            if cone:
                pair=(cl[u],cl[v],mode(u,v))
                if pair>(cl[v],cl[u],mode(v,u)):continue
                a,b=[9*cl[i]+3*mode(u,i)+mode(v,i) for i in range(k) if i not in (u,v)]
                side=9*root;rr,cc,vv=grams[pair]
                rr.extend((side*a+a,side*b+b,side*a+b,side*b+a));cc.extend((count,)*4);vv.extend((1,1,n-4,n-4))
        for j,x in enumerate((eq,ub)):
            rr,cc,vv=data[j]
            for name,num in x.items():
                if num:
                    rr.append(rows[j].setdefault(name,len(rows[j])));cc.append(count);vv.append(num)
        count+=1
    def matrix(raw,m):
        r,c,v=raw
        return coo_matrix((v,(r,c)),shape=(m,count),dtype=np.int64).tocsr()
    return matrix(data[0],len(rows[0])),matrix(data[1],len(rows[1])),rows,{p:matrix(v,(9*root)**2) for p,v in grams.items()}


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("r",type=int);p.add_argument("k",type=int);p.add_argument("blocks",nargs="+",type=int)
    p.add_argument("--cone",action="store_true");p.add_argument("--out",required=True,type=Path)
    p.add_argument("--score-cap",type=int)
    a=p.parse_args();eq,ub,rows,grams=build(a.r,a.blocks,a.k,a.cone,a.score_cap)
    print(a,eq.shape,ub.shape,flush=True)
    rhs=np.zeros(eq.shape[0]);rhs[rows[0]["mass"]]=1
    sol=linprog(np.zeros(eq.shape[1]),A_eq=eq,b_eq=rhs,A_ub=ub,b_ub=np.zeros(ub.shape[0]),method="highs-ipm",options={"time_limit":130})
    print(sol.status,sol.message,flush=True)
    params=dict(model="positive-segment",r=a.r,k=a.k,blocks=a.blocks,score_cap=a.score_cap)
    if sol.status==2:certificate(eq,ub,rows,150,a.out,params)
    if a.cone and not a.out.is_file():
        from sdp_factors import separate
        from direct_moments import export
        from pair_moments import export_dual
        emit=lambda y,z,p,m:export(eq,ub,rows,grams,y,z,p,m,a.out,params)
        rec,raw,norm,slack=separate(eq,ub,rhs,grams,50,200,"CLARABEL",direct=emit)
        if rec and slack is not None and slack>1e-9:
            export_dual(eq,vstack([ub,*norm],format="csr"),rows,ub.shape[0],rec,raw,200,a.out,params)
