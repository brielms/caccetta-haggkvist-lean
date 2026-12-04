"""Exact integer star profiles for a single returning neutral, coupled to four-label samples."""
import argparse
from itertools import combinations_with_replacement,product
from math import prod
from pathlib import Path
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import bmat,csr_matrix,hstack, vstack
from star_profiles import falling,threshold_rows
from root_budget_flags import sample_types,system
from pair_moments import moments,export_dual

def valid(d,h,z,a,t,ceiling):
    sizes=(d,1,z-1,h);cap=[n-(a==j) for j,n in enumerate(sizes)]
    allow=lambda i,j:(i,j) not in ((0,3),(2,0))
    for oa in range(cap[0]+1 if allow(a,0) else 1):
        if a==1 and (oa==0 or (t is not None and oa!=t)):continue
        for ox in range(cap[1]+1):
            for oz in range(cap[2]+1):
                op=d-(a==3)-oa-ox-oz
                if not 0<=op<=(cap[3] if allow(a,3) else 0):continue
                out=(oa,ox,oz,op)
                intervals=[range(c-o+1 if allow(j,a) else 1) for j,(o,c) in enumerate(zip(out,cap))]
                for inc in product(*intervals):
                    ia,ix,iz,ip=inc;indeg=sum(inc)+(a==0)
                    if indeg>h or (a in (1,2) and ia==0):continue
                    if oa and 3*(ia+ix+iz)+2*oa+(1 if a==3 else 4)>3*z:continue
                    if oz and 3*(ix+iz+ip)+2*oz+(1 if a==0 else 4)>3*(z+h-d):continue
                    if indeg==h and a in (0,2,3):
                        # Within each class distinct nonadjacent vertices share a successor.
                        if cap[a]-out[a]-inc[a]>ceiling:continue
                    yield out,inc

def matrix(n,d,h,t,focus,rich_count,threshold):
    z=n-1-d-h; sizes=(d,1,z-1,h); acts=[int(c) for c in focus]
    keys={0:(1,4,5,2,11),1:(1,7,2,8,11),2:(4,5,7,2,8,11),3:(1,4,5,7,8,11)}
    pats={a:[p for j in range(4) for p in combinations_with_replacement(keys[a],j)
             if sum(x in (4,5) for x in p)<=1] for a in acts}
    rows=[(a,p) for a in acts for p in pats[a]]
    begin={a:rows.index((a,())) for a in acts}
    counts=[];points=[];outs=[];incs=[];kinds=[]
    for col,bits in sample_types(4,sizes):
        C=np.zeros((4,12),dtype=np.int64)
        for u in range(4):
            for i in range(4):
                if i!=u:C[u,3*col[i]+((bits>>(u*4+i))&1)+2*((bits>>(i*4+u))&1)]+=1
        counts.append((col,C))
    cols=len(counts);sample=np.zeros((len(rows),cols),dtype=np.int64)
    for j,(col,counts0) in enumerate(counts):
        for u,a in enumerate(col):
            if a not in acts:continue
            x=counts0[u]
            for off,p in enumerate(pats[a]):
                sample[begin[a]+off,j]+=(n-1)*falling(n-2,len(p))*prod(falling(x[i],p.count(i)) for i in set(p))
    for a in acts:
        for out,inc in valid(d,h,z,a,t,1):
            counts0=np.zeros(12,dtype=np.int64)
            counts0[1::3]=out;counts0[2::3]=inc
            points.append(counts0);outs.append(out);incs.append(inc);kinds.append(a)
    C=np.asarray(points);kinds=np.asarray(kinds);outs=np.asarray(outs);incs=np.asarray(incs)
    blocks=[]
    for a,p in rows:
        v=np.full(len(kinds),4*falling(3,len(p)),dtype=np.int64)
        for i in set(p):
            for step in range(p.count(i)):v*=C[:,i]-step
        v*=kinds==a
        blocks.append(csr_matrix(v))
    state=vstack(blocks,format="csr");extra=[];targets=[];tags=[]
    if rich_count is not None:
        deficits=np.maximum(d-incs.sum(axis=1)-(kinds==0),0)
        extra.append(csr_matrix(deficits));targets.append(rich_count);tags.append(("total_deficit",))
    if threshold:
        for row,label in threshold_rows(dict(enumerate(sizes)),set(acts),kinds,outs,incs):
            extra.append(row);targets.append(0);tags.append(label)
    # Peeling uses only sets of size at most d. Include arbitrary unions of cells with this property.
    for mask in range(1,16):
        group=[i for i in range(4) if mask>>i&1]
        if not set(group)<=set(acts):continue
        total=sum(sizes[i] for i in group)
        if total>d:continue
        internal=outs[:,group].sum(axis=1);member=np.isin(kinds,group)
        for j in range(1,total+1):
            bound=(total-j)//3+j-1
            low=member*(internal<=bound)
            extra.append(csr_matrix(-low.astype(int)));targets.append(-j);tags.append(("peel",mask,j))
    return csr_matrix(sample),state,vstack(extra,format="csr"),np.asarray(targets),rows,tags

def solve(d,t,focus,m,threshold,cone,seconds,out):
    n=3*d;h=d+1;z=n-1-d-h
    eq,ub,keys=system(n,d,h,1,4,False,False,second_group=True,max_returns=1,max_reach=True,reverse_spare=True)
    sample,state,extra,targets,feats,labs=matrix(n,d,h,t,focus,m,threshold)
    N=sample.shape[1]; ns=state.shape[1]
    eqn=eq.shape[0];ubn=ub.shape[0]
    keys[0].update({("star",a,p):eqn+i for i,(a,p) in enumerate(feats)})
    keys[1].update({c:ubn+i for i,c in enumerate(labs)})
    eq=bmat([[eq,None],[sample,-state]],format="csr")
    mass=csr_matrix(np.repeat(-targets[:,None],N,axis=1))
    ub=bmat([[ub,csr_matrix((ubn,ns))],[mass,extra]],format="csr")
    rhs=np.zeros(eq.shape[0]);rhs[keys[0]["mass"]]=1
    print(f"d={d} t={t} focus={focus} stars={ns} samples={N} total rows={eq.shape[0]+ub.shape[0]}",flush=True)
    params=dict(model="one-return-stars",n=n,d=d,h=h,rho=1,t=t,focus=focus,max_count=m,threshold=threshold,sample_columns=N,states=ns)
    if not cone:
        fit=linprog(np.zeros(N+ns),A_eq=eq,b_eq=rhs,A_ub=ub,b_ub=np.zeros(ub.shape[0]),method="highs-ipm",options={"time_limit":seconds})
        print(f"LP status={fit.status} {fit.message}",flush=True)
        if fit.status==2:export_dual(eq,ub,keys,ub.shape[0],[],[],seconds,out,params)
        return
    from sdp_factors import separate
    mats={p:hstack([v,csr_matrix((v.shape[0],ns),dtype=np.int64)],format="csr") for p,v in moments(n,d,h,1).items()}
    rec,raw,norm,gap=separate(eq,ub,rhs,mats,n-4,seconds,"CLARABEL",grids=(8,32,128,512))
    if rec and gap is not None and gap>1e-9:export_dual(eq,vstack([ub,*norm],format="csr"),keys,ub.shape[0],rec,raw,seconds,out,params)
if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("d",type=int);p.add_argument("--t",type=int);p.add_argument("--focus",default="01");p.add_argument("--count",type=int)
    p.add_argument("--threshold",action="store_true");p.add_argument("--cone",action="store_true");p.add_argument("--seconds",type=int,default=260);p.add_argument("--out",type=Path,required=True)
    a=p.parse_args();solve(a.d,a.t,a.focus,a.count,a.threshold,a.cone,a.seconds,a.out)
