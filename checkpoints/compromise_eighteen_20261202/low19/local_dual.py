"""Produce exact integer multipliers for single-vertex port inequalities."""
import numpy as np
from scipy.optimize import linprog


def local_proof(pop,allowed,t,c,P,gates,cuts,objective,bound):
    n=len(pop); m=2*n
    rows=[];rhs=[];names=[];tags=[]
    def add(name,indices,limit,tag=None):
        a=np.zeros(m,dtype=np.int64)
        for j,k in indices:a[j]+=k
        rows.append(a);rhs.append(limit);names.append(name);tags.append(tag)
        return len(rows)-1
    add("d.le",[(j,1) for j in range(n)],18)
    add("d.ge",[(j,-1) for j in range(n)],-18)
    add("h",[(n+j,1) for j in range(n)],19)
    lows={}; highs={}
    for j in range(n):
        cap=pop[j]-int(j==c)
        add(f"cap{j}",[(j,1),(n+j,1)],cap)
        for v,name,edge in ((j,f"o{j}",(c,j)),(n+j,f"i{j}",(j,c))):
            x=("o" if v<n else "i")+f" {j}"
            lows[v]=add(f"(Nat.zero_le ({x}))",[(v,-1)],0)
            highs[v]=add(f"ub{v}",[(v,1)],cap,("upper",v))
            if edge not in allowed:
                add(f"{name}.le",[(v,1)],0)
            elif c>=6 or j>=6:
                add(f"{name}.le",[(v,1)],pop[j])
                add(f"{name}.ge",[(v,-1)],-pop[j])
            elif v<n and j not in P:
                add(f"z{j}.le",[(v,1)],0)
            elif v<n:
                add(f"pos{j}",[(v,-1)],-1,("present",j))
    for index in sorted(gates):
        A,B,d=cuts[index];assert d==18
        add(f"g{index}",[(j,2) for j in A]+[(n+j,3) for j in B],
            3*sum(pop[j] for j in B)-55-3*int(c in B),("gate",index))
    a=np.array(rows);b=np.array(rhs)
    obj=np.array(objective,dtype=np.int64)
    fit=linprog(-obj,A_ub=a,b_ub=b,bounds=(None,None),method="highs")
    contradiction=fit.status==2
    if contradiction:
        phase=linprog(np.r_[np.zeros(m),1],A_ub=np.column_stack((a,-np.ones(len(b)))),
                      b_ub=b,bounds=[(None,None)]*m+[(0,None)],method="highs")
        assert phase.success and phase.fun>0
        obj=np.zeros(m,dtype=np.int64)
        multipliers=-phase.ineqlin.marginals
    else:
        assert fit.success and -fit.fun<=bound+1e-6,(t,c,P,fit.message,-fit.fun,bound)
        multipliers=-fit.ineqlin.marginals
    for scale in (1,10,100,1000,10000,100000,10000000):
        numer=[max(0,round(scale*x)) for x in multipliers]
        res=scale*obj-np.array(numer)@a
        for j,x in enumerate(res):
            numer[highs[j] if x>0 else lows[j]]+=abs(int(x))
        assert np.array_equal(np.array(numer)@a,scale*obj)
        total=int(np.array(numer)@b)
        if total<0 if contradiction else total<=scale*bound:break
    else:raise ValueError((t,c,P,total,bound))
    use=[(tag,name,h) for tag,name,h in zip(tags,names,numer) if h]
    return contradiction,use
