"""Condition single-return flags on which vertices attain the indegree ceiling."""
import argparse
from collections import Counter,defaultdict
from itertools import permutations
from pathlib import Path
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix,vstack
from root_budget_flags import rooted_flag,sample_types,certificate
from direct_moments import export
from pair_moments import export_dual
from sdp_factors import separate

def run(n,d,h,k,rich_x,limit,low,high,seconds,cone,out,sparse=False):
    z=n-1-d-h;N=n-1
    groups=(0,0,2,2,3,3,1);caps=(d,d,z-1,z-1,h,h,1)
    tags=(False,True,False,True,False,True,rich_x)
    labels=[{},{}];data=[([],[],[]),([],[],[])];grams=defaultdict(lambda:([],[],[]));ns=0
    for cs,bits in sample_types(k,caps,groups):
        if any(sum(groups[c]==group for c in cs)>size for group,size in ((0,d),(2,z-1),(3,h))):continue
        typ=[groups[c] for c in cs]; rich=[tags[c] for c in cs]+[True]
        def arc(i,j):
            if i==k:return j<k and typ[j]==0
            if j==k:return typ[i]==3
            return (bits>>(k*i+j))&1
        def mode(i,j):return int(arc(i,j))+2*int(arc(j,i))
        def shares(i,j,anchors):
            if i<k and j<k and typ[i]==typ[j] and (typ[i]==3 or (typ[i]==0 and z<d) or (typ[i]==2 and z+h<2*d)):return True
            if (i==k and j<k and typ[j]==1) or (j==k and i<k and typ[i]==1):return True
            return any(arc(i,l) and arc(j,l) for l in anchors)
        vertices=range(k+1)
        if any(rich[i] and sum(i!=j and not mode(i,j) and shares(i,j,vertices) for j in vertices)>1 for i in vertices):continue
        if sum(rich)>high or sum(not a for a in rich)>n-low:continue
        eq,ub=Counter(mass=1),Counter()
        for u,v in permutations(range(k),2):
            K=(u,*(i for i in range(k) if i!=u and i!=v));m=len(K)
            flag=rooted_flag(tuple(cs[i] for i in K),sum(arc(i,j)<<(m*a+b) for a,i in enumerate(K) for b,j in enumerate(K)))
            def ext(f):return sum(f(i) for i in K)+(N-m)*f(v)
            a=typ[u]
            for color,pop in ((0,d),(2,z-1),(1,1)):
                eq[flag,"size",color]+=ext(lambda i:typ[i]==color)-pop
            eq[flag,"out"]+=ext(lambda i:arc(u,i))+(a==3)-d
            indeg=ext(lambda i:arc(i,u))+(a==0)
            if rich[u]:eq[flag,"rich"]+=indeg-h
            else:ub[flag,"low"]+=indeg-h+1
            cnt=1+ext(lambda i:rich[i])
            ub[flag,"few"]+=low-cnt;ub[flag,"many"]+=cnt-high
            # The sum of truncated indegree deficits equals the total number of maxima when h=d+1.
            if sparse:
                row_high=ext(lambda i:typ[i]==0 and rich[i])
                ub[flag,"sparse_root"]+=3*row_high-cnt-1
                # A positive maximum with a visible return is a competitor for minimum row size.
                positive=any(i!=u and not mode(u,i) and shares(u,i,(*K,k)) for i in (*K,k))
                if rich[u] and positive:
                    other_high=ext(lambda i:arc(u,i)*rich[i])+arc(u,k)
                    ub[flag,"least_positive"]+=row_high-other_high
                if a==3 and any(typ[i]==2 and arc(u,i) for i in K):
                    ub[flag,"parent_to_unmarked"]+=indeg-(n-2*d-3)
            if limit:
                for mask in range(1,16):
                    belongs=(mask>>a)&1
                    ub["def",mask]+=N*belongs*(d-indeg+int(rich[u]))-cnt
            frame=(*K,k)
            def mark(i):
                return int(i!=u and not mode(u,i) and shares(u,i,frame))
            if rich[u]:
                ub[flag,"marks"]+=mark(k)+ext(mark)-1
                for i in frame:
                    if i==u or mode(u,i):continue
                    ub[flag,"rich_reach",k if i==k else cs[i]]+=1-int(arc(u,k) and arc(k,i))-ext(lambda l:arc(u,l)*arc(l,i))
            if a in (1,2):ub[flag,"root_reach"]+=1-ext(lambda l:typ[l]==0 and arc(l,u))
            if a==0:
                for b in K[1:]:
                    if typ[b]==2 and not arc(u,b):ub[flag,"reach_z"]+=1-ext(lambda l:arc(u,l)*arc(l,b))
            for j in (0,2):
                lost=any(i!=u and typ[i]==0 and not arc(u,i) for i in K)
                if j==2:
                    force=a==0 and (lost or any(typ[i]==1 and not arc(u,i) for i in K))
                else:force=a==1 or (a==0 and z<d)
                seen=any(typ[i]==j and arc(u,i) for i in K)
                if not (seen or force):continue
                heads=ext(lambda i:typ[i]==j and arc(u,i))
                parents=ext(lambda i:(typ[i]!=3 if j==0 else typ[i]!=0)*arc(i,u))
                cap=z if j==0 else z+h-d
                ub[flag,"budget",j]+=3*parents+2*heads+(1 if a==(3 if j==0 else 0) else 4)-3*cap
                ub[flag,"hit",j]+=1-heads
            if cone and k==3:
                if v!=min(i for i in range(k) if i!=u):continue
                x,y=(3*cs[i]+mode(u,i) for i in range(k) if i!=u)
                rr,cc,vv=grams[(cs[u],)]
                rr.extend((21*x+x,21*y+y,21*x+y,21*y+x));cc.extend([ns]*4);vv.extend((1,1,N-2,N-2))
            elif cone:
                pair=(cs[u],cs[v],mode(u,v))
                if pair>(cs[v],cs[u],mode(v,u)):continue
                x,y=(9*typ[i]+3*mode(u,i)+mode(v,i) for i in range(k) if i not in (u,v))
                rr,cc,vv=grams[pair]
                rr.extend((36*x+x,36*y+y,36*x+y,36*y+x));cc.extend([ns]*4);vv.extend((1,1,N-3,N-3))
        for b,row in enumerate((eq,ub)):
            rr,cc,vv=data[b]
            for name,num in row.items():
                if num:rr.append(labels[b].setdefault(name,len(labels[b])));cc.append(ns);vv.append(num)
        ns+=1
    def mat(rows,size):
        rr,cc,vv=rows;return coo_matrix((vv,(rr,cc)),shape=(size,ns),dtype=np.int64).tocsr()
    eq,ub=(mat(v,len(l)) for v,l in zip(data,labels));rhs=np.zeros(eq.shape[0]);rhs[labels[0]["mass"]]=1
    args=dict(model="one-return-grade",n=n,d=d,h=h,k=k,rich_x=rich_x,low=low,high=high,limit=limit,sparse=sparse)
    print(args,f"samples={ns} rows={eq.shape[0]+ub.shape[0]}",flush=True)
    if not cone:
        fit=linprog(np.zeros(ns),A_eq=eq,b_eq=rhs,A_ub=ub,b_ub=np.zeros(ub.shape[0]),method="highs-ipm",options={"time_limit":seconds})
        print(f"LP status={fit.status} {fit.message}",flush=True)
        if fit.status==2:certificate(eq,ub,labels,seconds,out,args)
        return
    blocks={q:mat(v,(21 if k==3 else 36)**2) for q,v in grams.items()}
    direct=lambda y,z,p,c:export(eq,ub,labels,blocks,y,z,p,c,out,args)
    rec,raw,norm,slack=separate(eq,ub,rhs,blocks,N-k+1,seconds,"CLARABEL",direct=direct)
    if rec and slack is not None and slack>1e-9:export_dual(eq,vstack([ub,*norm],format="csr"),labels,ub.shape[0],rec,raw,seconds,out,args)
if __name__=="__main__":
    p=argparse.ArgumentParser()
    for x in ("n","d","h","k","low","high"):p.add_argument(x,type=int)
    p.add_argument("--sparse",action="store_true");p.add_argument("--rich-x",action="store_true");p.add_argument("--cone",action="store_true");p.add_argument("--deficit",action="store_true")
    p.add_argument("--seconds",type=int,default=150);p.add_argument("--out",type=Path,required=True)
    a=p.parse_args();run(a.n,a.d,a.h,a.k,a.rich_x,a.deficit,a.low,a.high,a.seconds,a.cone,a.out,a.sparse)
