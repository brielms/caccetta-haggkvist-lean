"""Fix a third anchor of low internal outdegree on a maximizing path rectangle."""
import argparse
from collections import Counter
from itertools import combinations,permutations,product
from pathlib import Path

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

from root_budget_flags import certificate,rooted_flag,sample_types


def run(r,score,side,p_lo,p_hi,k,dest,saturated=False):
    # y is the maximum, b is a nonreturning neutral maximizing paths to/from y.
    # Choose a in y→a→b or b→a→y minimizing its internal degree on that side.
    returning=side in ('Tarc','Tneutral')
    if returning and r!=2:raise ValueError('This frame holds both returning neutrals fixed')
    edges={'P':{(0,2),(2,1)},'Q':{(1,2),(2,0)},'Tarc':{(1,2)},'Tneutral':set()}[side]
    def tri(a,pts):
        return any(a(i,j) and a(j,l) and a(l,i) for i,j,l in permutations(pts,3))
    palette=[]
    for role in product(range(4),(0,2,3),(0,2,3)):
        def edge(i,j):
            if i==3:return int(j!=3 and role[j]==3)
            if j==3:return int(role[i]==0)
            return int((i,j) in edges)
        if tri(edge,range(4)):continue
        if returning and role[0]==1:continue
        if not returning and role[0]==0 and role[1]==0:continue
        if role[0]==2 and side=="P" and role[2]==3:continue
        palette.append(role)
    base=len(palette); n=base+3
    # Cells for the anchors have a separate self code, distinct from the
    # four possibilities for a vertex outside the roots.
    allroles=palette+[tuple(9 if j==i else (0 if (j,i) in edges else 3 if (i,j) in edges else 2)
                            for j in range(3)) for i in range(3)]
    if returning:
        for a in (1,2):allroles[base+a]=(1,*allroles[base+a][1:])
    mask=set()
    for i in range(n):
        for j in range(n):
            if i>=base and j>=base:ok=(i-base,j-base) in edges
            elif i>=base:ok=palette[j][i-base]==0
            elif j>=base:ok=palette[i][j-base]==3
            else: ok=all((a,b)!=(0,3) for a,b in zip(palette[i],palette[j])) and (palette[i][0],palette[j][0])!=(2,0)
            if ok:mask.add((i,j))
    support=[frozenset({i}|{j for j in range(n) if (i,j) in mask}) for i in range(n)]
    seeds={frozenset({j}) for j in range(n)}
    seeds.update(frozenset(j for j in range(n) if allroles[j][q]==g) for q in range(3) for g in (0,1,2,3))
    seeds.update(frozenset(j for j in range(n) if allroles[j][q]==x and allroles[j][z]==v)
                 for q,z in combinations(range(3),2) for x in (0,1,2,3) for v in (0,2,3))
    bounds={frozenset.union(*[support[j] for j in seed]) for seed in seeds if seed}
    bounds.update(support[i]|support[j] for i,j in combinations(range(n),2)
                  if i>=base or j>=base or allroles[i][0]==allroles[j][0])
    cuts=[(frozenset(i for i,v in enumerate(support) if v<=B),B)
          for B in sorted(bounds,key=lambda s:(len(s),sorted(s))) if len(B)<n]
    # y's row, returning neutrals, nonreturning neutrals, and parents include b and a.
    y_sizes=[18,r,16-r,19]
    avail=[s-sum(role[0]==j for role in allroles[base:]) for j,s in enumerate(y_sizes)]
    groups=[g[0] for g in palette]
    keys=[{},{}];data=[([],[],[]),([],[],[])];count=0
    for cols,bits in sample_types(k,[avail[g] for g in groups],groups):
        if any(sum(groups[i]==j for i in cols)>avail[j] for j in range(4)):continue
        if any(bits>>(k*i+j)&1 and (cols[i],cols[j]) not in mask for i,j in permutations(range(k),2)):continue
        cl=cols+tuple(range(base,n))
        def arc(i,j):return bits>>(k*i+j)&1 if i<k and j<k else int((cl[i],cl[j]) in mask)
        def mode(i,j):return arc(i,j)+2*arc(j,i)
        def isP(i):return allroles[cl[i]][0]==0 and allroles[cl[i]][1]==3
        def isQ(i):return allroles[cl[i]][0]==3 and allroles[cl[i]][1]==0
        selected=isP if side=="P" else isQ
        eq=Counter(mass=1);ub=Counter()
        for u,v in permutations(range(k),2):
            kept=(u,*(i for i in range(k) if i not in (u,v)))
            flag=rooted_flag(tuple(cols[i] for i in kept),
                sum(arc(i,j)<<((k-1)*o+h) for o,i in enumerate(kept) for h,j in enumerate(kept)))
            fixed=kept+tuple(range(k,k+3));mult=54-len(fixed)
            def total(f):return sum(f(i) for i in fixed)+mult*f(v)
            for c,s in enumerate(y_sizes):eq[flag,"size",c]+=total(lambda i:allroles[cl[i]][0]==c)-s
            if returning:
                h1=total(lambda i:(allroles[cl[i]][0]==0)*arc(k+1,i))
                h2=total(lambda i:(allroles[cl[i]][0]==0)*arc(k+2,i))
                ub[flag,"low1"]+=max(1,p_lo)-h1;ub[flag,"high1"]+=h1-p_hi
                ub[flag,"low2"]+=1-h2
                if side=='Tneutral':ub[flag,"sorted"]+=h2-h1
            else:
                p=total(isP);q=total(isQ)
                eq[flag,"score"]+=p+q-score
                ub[flag,"p_low"]+=p_lo-p;ub[flag,"p_high"]+=p-p_hi
                ub[flag,"small_head"]+=3*total(lambda i:arc(k+2,i)*selected(i))+1-(p if side=="P" else q)
            if groups[cl[u]]==2 and (not returning or score>0):
                val=total(lambda i: (allroles[cl[i]][0]==0)*arc(i,u)+(allroles[cl[i]][0]==3)*arc(u,i))
                ub[flag,"max"]+=val-score
            if groups[cl[u]]==1:
                ub[flag,"return"]+=1-total(lambda i:arc(u,i)*(allroles[cl[i]][0]==0))
            if saturated:
                for x,z in permutations(fixed,2):
                    if allroles[cl[x]][0]==0 and allroles[cl[z]][0]==2 and not arc(x,z):
                        ub[flag,"saturated",cl[x],cl[z]]+=1-total(lambda i:arc(x,i)*arc(i,z))
            for center in (u,k,k+1,k+2):
                typ=0 if center==u else center-k+1
                eq[flag,"out",typ]+=total(lambda i:arc(center,i))-18
                inc=total(lambda i:arc(i,center))
                if center==k:eq[flag,"income",typ]+=inc-19
                else:ub[flag,"icap",typ]+=inc-19
                for idx,(T,S) in enumerate(cuts):
                    if not any(cl[i] in T and arc(center,i) for i in fixed):continue
                    ub[flag,"cut",typ,idx]+=total(lambda i:2*arc(center,i)*(cl[i] in T)+3*(arc(i,center)-1)*(cl[i] in S))+55+3*int(cl[center] in S)
                neutral=lambda i: int(i!=center and not mode(i,center))
                ns=[a for a in fixed if neutral(a)]
                if ns:
                    paths=total(lambda i:arc(center,i)*sum(arc(i,a) for a in ns))
                    ub[flag,"reach",typ]+=inc+len(ns)-paths-20
                if center!=k:
                    heads=[a for a in fixed if arc(center,a)]
                    if heads:
                        seen=total(lambda i:neutral(i)*int(any(arc(i,a) for a in heads)))
                        ub[flag,"returns_cap",typ]+=seen+15*(inc-19)-2
        for side_,src in enumerate((eq,ub)):
            rr,cc,vv=data[side_]
            for name,v in src.items():
                if v:rr.append(keys[side_].setdefault(name,len(keys[side_])));cc.append(count);vv.append(v)
        count+=1
    def mat(s):
        rr,cc,vv=data[s]
        return coo_matrix((vv,(rr,cc)),shape=(len(keys[s]),count),dtype=np.int64).tocsr()
    eq,ub=mat(0),mat(1)
    print(r,score,side,p_lo,p_hi,k,base,len(cuts),eq.shape,ub.shape,flush=True)
    rhs=np.zeros(eq.shape[0]);rhs[keys[0]["mass"]]=1
    opt=linprog(np.zeros(count),A_eq=eq,b_eq=rhs,A_ub=ub,b_ub=np.zeros(ub.shape[0]),method="highs-ipm",options={"time_limit":240})
    print(opt.status,opt.message,flush=True)
    if opt.status==2:
        certificate(eq,ub,keys,240,dest,dict(model="three-root-low-path",r=r,score=score,side=side,pmin=p_lo,pmax=p_hi,k=k,saturated=saturated))


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("r",type=int);ap.add_argument("score",type=int);ap.add_argument("side",choices=("P","Q","Tarc","Tneutral"))
    ap.add_argument("lo",type=int);ap.add_argument("hi",type=int);ap.add_argument("k",type=int);ap.add_argument("dest",type=Path)
    ap.add_argument('--saturated',action='store_true')
    a=ap.parse_args();run(a.r,a.score,a.side,a.lo,a.hi,a.k,a.dest,a.saturated)
