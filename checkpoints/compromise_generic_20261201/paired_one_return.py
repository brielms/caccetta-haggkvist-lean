"""Condition on a maximum y and its unique neutral x with a shared successor."""
import argparse
from collections import Counter
from itertools import permutations,product
from pathlib import Path
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
from root_budget_flags import certificate,rooted_flag,sample_types

R,Z,P=0,2,3
CELLS=tuple(product((R,Z,P),repeat=2))

def run(n,d,h,t,k,rich,seconds,path,exchange=False,exact_in=None,parent_count=None,left_par=None,right_par=None):
    z=n-1-d-h
    # x is neutral to y and has t heads in y's outgoing neighbourhood.
    sizes=[min(d if a==R else z-1 if a==Z else h,t if a==b==R else d-t if b==R else n) for a,b in CELLS]
    if rich and parent_count is not None:
        sizes[CELLS.index((P,P))]=parent_count
        for c in ((P,Z),(Z,P),(P,R),(R,P)):
            sizes[CELLS.index(c)]=min(sizes[CELLS.index(c)],h-parent_count)
        if left_par is not None:
            for c,num in (((R,P),left_par),((R,Z),d-t-left_par),((Z,P),h-parent_count-left_par)):
                sizes[CELLS.index(c)]=num
        if right_par is not None:
            for c,num in (((P,R),right_par),((Z,R),d-t-right_par),((P,Z),h-parent_count-right_par)):
                sizes[CELLS.index(c)]=num
        if left_par is not None and right_par is not None:
            sizes[CELLS.index((Z,Z))]=z-1-(d-t-right_par)-(h-parent_count-left_par)
        if min(sizes)<0:raise ValueError("Invalid joint populations")
    labels=[{},{}]
    data=[([],[],[]),([],[],[])]
    count=0
    for colors,bits in sample_types(k,sizes,[a for a,b in CELLS]):
        cls=[CELLS[c] for c in colors]
        def arc(i,j):return (bits>>(k*i+j))&1
        if any(arc(i,j) and (cls[i][1],cls[j][1]) in (((R,P),(Z,R)) if rich else ((R,P),))
               for i,j in permutations(range(k),2)):continue
        eq,ub=Counter(mass=1),Counter()
        for u,v in permutations(range(k),2):
            kept=(u,*(i for i in range(k) if i not in (u,v)));m=len(kept)
            key=rooted_flag(tuple(colors[i] for i in kept),sum(arc(i,j)<<(m*a+b) for a,i in enumerate(kept) for b,j in enumerate(kept)))
            def ext(f):return sum(f(i) for i in kept)+(n-2-m)*f(v)
            cu=cls[u]
            for j,(f,num) in enumerate(((lambda i:cls[i][0]==R,d),(lambda i:cls[i][0]==P,h),
                    (lambda i:cls[i][1]==R,d),(lambda i:cls[i]==(R,R),t))):
                eq[key,"size",j]+=ext(f)-num
            xi=ext(lambda i:cls[i][1]==P)
            if rich:eq[key,"xi"]+=xi-h
            else:ub[key,"xi"]+=xi-h+1
            if exact_in is not None:eq[key,"exact_indegree"]+=xi-exact_in
            for keyname,c,num in (("common_p",(P,P),parent_count),("left_p",(R,P),left_par),("right_p",(P,R),right_par)):
                if num is not None:eq[key,keyname]+=ext(lambda i:cls[i]==c)-num
            if exchange:
                common_parents=ext(lambda i:cls[i]==(P,P))
                ub[key,"endpoint_row"]+=3*(xi-common_parents)+2*t+4-3*z
                for j in range(2):
                    if j==1 and not rich:continue
                    other=1-j
                    if any(cls[i][j]==Z and cls[i][other]==R for i in kept):
                        # At the other root a nonreturning neutral is a visible head.
                        parent_zone=ext(lambda i:cls[i][other]==P and cls[i][j]!=R)
                        heads=ext(lambda i:cls[i][other]==R and cls[i][j]==Z)
                        ub[key,"endpoint_neutral",j]+=3*parent_zone+2*heads+4-3*(n-1-2*d)
                    if cu[j]==Z:
                        ub[key,"to_parent",j]+=1-ext(lambda i:cls[i][j]==P and arc(u,i))
                        ub[key,"from_row",j]+=1-ext(lambda i:cls[i][j]==R and arc(i,u))
                    for b in kept[1:]:
                        if cu[j]!=R or cls[b][j]!=Z or arc(u,b):continue
                        fixed=int(cu[other]==P and cls[b][other]==R)
                        ub[key,"head_reaches",j,colors[b]]+=1-fixed-ext(lambda i:arc(u,i)*arc(i,b))
            # The root y reaches its only returning neutral x by a two-step path.
            ub[key,"return_reached"]+=1-ext(lambda i:cls[i]==(R,P))
            eq[key,"out"]+=cu.count(P)+ext(lambda i:arc(u,i))-d
            indeg=cu.count(R)+ext(lambda i:arc(i,u))
            ub[key,"in"]+=indeg-h
            for j in range(2):
                other=1-j
                for target in (R,Z):
                    if target==Z and j==1 and not rich:continue
                    def head(i):return cls[i][j]==target and arc(u,i)
                    # A row with no head in the exceptional singleton must hit a nonreturning neutral.
                    forced=cu[j]==R and ((target==R and (j==0 or rich) and z<d) or (target==Z and cu[other]!=P))
                    if not forced and not any(head(i) for i in kept):continue
                    def inside(c):return c!=P if target==R else c!=R
                    # The other distinguished root is neutral but is not a nonreturner.
                    def cost(i):return 2*head(i)+3*inside(cls[i][j])*arc(i,u)
                    extra=3*(cu[other]==R)
                    cap=3*z if target==R and (j==0 or rich) else (3*(n-1-d)-3*xi if target==R else 3*(n-1-2*d))
                    ub[key,"budget",j,target]+=ext(cost)+extra+(4 if inside(cu[j]) else 1)-cap
                    ub[key,"hit",j,target]+=1-ext(head)
            # A maximum may have at most one nonadjacent vertex with a shared head.
            anchors=(*kept,k,k+1)
            def edge(i,j):
                if i>=k and j>=k:return 0
                if i>=k:return cls[j][i-k]==R
                if j>=k:return cls[i][j-k]==P
                return arc(i,j)
            def conflict(i):
                return int(i!=u and not edge(i,u) and not edge(u,i) and
                       any(edge(u,j) and edge(i,j) for j in anchors))
            seen=sum(conflict(i) for i in anchors)
            if seen>1:ub[key,"low"]+=indeg-h+1
            ub[key,"marks"]+=ext(conflict)+conflict(k)+conflict(k+1)-1+z*(indeg-h)
        for side,row in enumerate((eq,ub)):
            rr,cc,vv=data[side]
            for a,b in row.items():
                if b:rr.append(labels[side].setdefault(a,len(labels[side])));cc.append(count);vv.append(b)
        count+=1
    matrix=[]
    for (rr,cc,vv),keys in zip(data,labels):
        matrix.append(coo_matrix((vv,(rr,cc)),shape=(len(keys),count),dtype=np.int64).tocsr())
    eq,ub=matrix
    rhs=np.zeros(eq.shape[0]);rhs[labels[0]["mass"]]=1
    print(f"n={n} d={d} h={h} t={t} rich={rich} k={k} columns={count}",flush=True)
    fit=linprog(np.zeros(count),A_eq=eq,b_eq=rhs,A_ub=ub,b_ub=np.zeros(ub.shape[0]),method="highs-ipm",options={"time_limit":seconds})
    print(f"LP status={fit.status} {fit.message}",flush=True)
    if fit.status==2:certificate(eq,ub,labels,seconds,path,dict(model="one-return-pair",n=n,d=d,h=h,t=t,rich=rich,k=k,exchange=exchange,exact_in=exact_in,parent_count=parent_count,left_par=left_par,right_par=right_par))

if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    for a in ("n","d","h","t","k"):p.add_argument(a,type=int)
    p.add_argument("--rich",action="store_true");p.add_argument("--seconds",type=int,default=100);p.add_argument("--out",type=Path,required=True)
    p.add_argument("--exchange",action="store_true");p.add_argument("--exact-in",type=int)
    p.add_argument("--parent-count",type=int);p.add_argument("--left-par",type=int);p.add_argument("--right-par",type=int)
    a=p.parse_args();run(a.n,a.d,a.h,a.t,a.k,a.rich,a.seconds,a.out,a.exchange,a.exact_in,a.parent_count,a.left_par,a.right_par)
