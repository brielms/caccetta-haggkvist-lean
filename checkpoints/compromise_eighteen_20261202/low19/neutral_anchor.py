"""Fix a sparse nonreturning neutral as a second anchor without fixing the sizes of its cells."""
from argparse import ArgumentParser
from collections import Counter
from itertools import permutations
from pathlib import Path

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

from root_budget_flags import rooted_flag,sample_types,certificate


def run(r,lo,hi,pmin,pmax,k,path,score,maximum):
    # The second coordinate codes the fixed neutral's heads, parents and nonneighbors.
    colors=[(a,b) for a in range(4) for b in (0,2,3) if not (a==0 and b==0)]
    base=len(colors); y=base; b=base+1
    sizes=[18,r,15-r,19]
    groups=[a for a,z in colors]
    allowed={(i,j) for i,(p,q) in enumerate(colors) for j,(s,t) in enumerate(colors)
             if (p,s) not in ((0,3),(2,0)) and (q,t)!=(0,3)}
    for i,(p,q) in enumerate(colors):
        if p==0:allowed.add((y,i))
        if p==3:allowed.add((i,y))
        if q==0:allowed.add((b,i))
        if q==3:allowed.add((i,b))
    cap=len(colors)+2
    # One of the 52 nonroot vertices is selected uniformly even though its fine
    # palette is unknown. A joint cut's population is evaluated by the same extension.
    supports=[frozenset({i}|{j for j in range(cap) if (i,j) in allowed}) for i in range(cap)]
    allsets={frozenset()}
    for sup in supports:allsets|={v|sup for v in allsets}
    cuts=[({j for j,sup in enumerate(supports) if sup<=B},B) for B in sorted(allsets,key=lambda s:(len(s),sorted(s)))
          if B and len(B)<cap]
    keys=[{},{}];data=[([],[],[]),([],[],[])];num=0
    bound=[sizes[p] for p,q in colors]
    for cols,bits in sample_types(k,bound,groups):
        if any(sum(groups[i]==c for i in cols)>sizes[c] for c in range(4)):continue
        if any(bits>>(k*i+j)&1 and (cols[i],cols[j]) not in allowed for i,j in permutations(range(k),2)):continue
        cl=cols+(y,b)
        def arc(i,j):
            return bits>>(k*i+j)&1 if i<k and j<k else int((cl[i],cl[j]) in allowed)
        def mode(i,j):return arc(i,j)+2*arc(j,i)
        eq=Counter(mass=1);ub=Counter()
        for u,v in permutations(range(k),2):
            kept=(u,*(i for i in range(k) if i not in (u,v)))
            flag=rooted_flag(tuple(cols[i] for i in kept),sum(arc(i,j)<<((k-1)*m+n)
                for m,i in enumerate(kept) for n,j in enumerate(kept)))
            fixed=kept+(k,k+1);mult=54-len(fixed)
            def total(f):return sum(f(i) for i in fixed)+mult*f(v)
            for j,t in enumerate(sizes):
                eq[flag,"size",j]+=total(lambda i:cl[i]<base and groups[cl[i]]==j)-t
            def category(i,group,relation):
                return cl[i]<base and colors[cl[i]]==(group,relation)
            q=total(lambda i:category(i,3,0));p=total(lambda i:category(i,0,3))
            ub[flag,"q_lower"]+=lo-q;ub[flag,"q_upper"]+=q-hi
            ub[flag,"p_lower"]+=pmin-p;ub[flag,"p_upper"]+=p-pmax
            if score is None:
                ub[flag,"b_low"]+=total(lambda i:category(i,2,0))-(15-r)//3
            else:
                ub[flag,"sum_floor"]+=score-p-q
                if maximum:
                    eq[flag,"max_score"]+=p+q-score
                    if groups[cl[u]]==2:
                        value=total(lambda a: (cl[a]<base and groups[cl[a]]==0)*arc(a,u)+
                                              (cl[a]<base and groups[cl[a]]==3)*arc(u,a))
                        ub[flag,"others"]+=value-score
            for center in (u,k+1):
                typ=cl[center] if center==k+1 else -1
                eq[flag,"out",typ]+=total(lambda i:arc(center,i))-18
                degree=total(lambda i:arc(i,center))
                ub[flag,"in",typ]+=degree-19
                for cid,(A,B) in enumerate(cuts):
                    if not any(arc(center,i) and cl[i] in A for i in fixed):continue
                    ub[flag,"cut",typ,cid]+=total(lambda i: 2*arc(center,i)*(cl[i] in A)+
                        3*(arc(i,center)-1)*(cl[i] in B))+3*(18+int(cl[center] in B))+1
                ns=[i for i in fixed if center!=i and not mode(center,i)]
                if ns:
                    paths=total(lambda i:arc(center,i)*sum(arc(i,z) for z in ns))
                    ub[flag,"reach",typ]+=degree+len(ns)-paths-20
            for center in (u,k,k+1):
                for x,z in permutations(fixed,2):
                    if not arc(x,center) or not arc(center,z):continue
                    def cost(i):
                        return 2*arc(center,i)*arc(x,i)*arc(i,z)+3*(arc(i,center)+arc(z,i)*arc(i,x))
                    strict=any(i!=center and not mode(center,i) and not(arc(z,i) and arc(i,x)) for i in fixed)
                    ub[flag,"rectangle",center==k,center==k+1,cl[x],cl[z]]+=total(cost)+int(strict)-105
        for j,src in enumerate((eq,ub)):
            rr,cc,vv=data[j]
            for key,v in src.items():
                if v:
                    rr.append(keys[j].setdefault(key,len(keys[j])));cc.append(num);vv.append(v)
        num+=1
    def mat(j):
        rr,cc,vv=data[j]
        return coo_matrix((vv,(rr,cc)),shape=(len(keys[j]),num),dtype=np.int64).tocsr()
    eq,ub=mat(0),mat(1)
    print(r,lo,hi,pmin,pmax,num,len(cuts),eq.shape,ub.shape,flush=True)
    rhs=np.zeros(eq.shape[0]);rhs[keys[0]["mass"]]=1
    opt=linprog(np.zeros(num),A_eq=eq,b_eq=rhs,A_ub=ub,b_ub=np.zeros(ub.shape[0]),method="highs-ipm",options={"time_limit":300})
    print(opt.status,opt.message,flush=True)
    if opt.status==2:certificate(eq,ub,keys,300,path,dict(model="sparse-neutral-anchor",r=r,q=[lo,hi],p=[pmin,pmax],k=k,score=score,maximum=maximum))


if __name__=="__main__":
    ap=ArgumentParser()
    for v in ("r","lo","hi","pmin","pmax","k"):ap.add_argument(v,type=int)
    ap.add_argument("out",type=Path);ap.add_argument("--score",type=int);ap.add_argument("--maximum",action="store_true")
    a=ap.parse_args();run(a.r,a.lo,a.hi,a.pmin,a.pmax,a.k,a.out,a.score,a.maximum)
