"""Project rows and columns to type counts. Each solve fixes a least-omission zero payer."""
from fractions import Fraction
import sys

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix


def search(d, m, rho, z):
    b = d-m
    cap = d-2
    floor = lambda n: (n-1)//3
    growth = lambda e: 1+b+e-floor(b+e)
    variables = []
    for e in range(m):
        for charge in range(cap+1):
            if charge or e>=z:
                variables.append(("row",e,charge))
    # p is counted in aggregate. Keep its exact admissible range as a column type.
    for delta in range(d):
        for u in range(min(d,delta)+1):
            for p in range(m):
                if p>delta+floor(d)-1 or (u and delta<b+1+p+u-floor(u)):
                    continue
                for q in range(m-p):
                    if q+u<=d:
                        variables.append(("col",delta,u,p,q))
    eq, ub, rhs_eq, rhs_ub, names = [],[],[],[],[]
    def constraint(name, row, col, rhs, equality=False):
        vals=[row(*v[1:]) if v[0]=="row" else col(*v[1:]) for v in variables]
        if equality:
            eq.append(vals)
            rhs_eq.append(rhs)
        else:
            names.append(name)
            ub.append(vals)
            rhs_ub.append(rhs)
    rr=lambda e,h: 0
    cc=lambda delta,u,p,q: 0
    constraint("rows",lambda e,h:1,cc,d,True)
    constraint("columns",rr,lambda t,u,p,q:1,m,True)
    constraint("returns",rr,lambda t,u,p,q:int(u>0),rho,True)
    constraint("omissions",lambda e,h:e,lambda t,u,p,q:-t,0,True)
    constraint("column_arc_balance",rr,lambda t,u,p,q:q-p,0,True)
    constraint("row_arc_budget",lambda e,h:2*e-floor(b+e),cc,d*(d-3*b-1))
    constraint("charge",lambda e,h:h,cc,cap)
    constraint("nonreturn_arcs",rr,lambda t,u,p,q:q if u==0 else -p,(m-rho)*(m-rho-1)//2)
    constraint("return_arcs",rr,lambda t,u,p,q:q if u else -p,rho*(rho-1)//2)
    constraint("selected_zero",lambda e,h:-int(e==z and h==0),cc,-1)
    constraint("selected_heads",rr,lambda t,u,p,q:-int(u+q>=growth(z)),z-m)
    constraint("selected_return",rr,lambda t,u,p,q:-int(u>0 and u+q>=growth(z)),-1)
    constraint("all_zero_rows_see_a_return",lambda e,h:int(h==0),
               lambda t,u,p,q:-(d-t) if u else 0,0)
    for j in range(1,d+1):
        constraint(f"head_matching_{j}",lambda e,h:(m-e)*int(growth(e)-h>=j),
                   lambda t,u,p,q:-(d-t)*int(u+q>=j),0)
    # All type counts and their total omission mass can be fractional.
    result=linprog(np.zeros(len(variables)),A_ub=csr_matrix(ub),b_ub=rhs_ub,
                   A_eq=csr_matrix(eq),b_eq=rhs_eq,bounds=(0,None),method="highs")
    print(f"d={d} m={m} returns={rho} least_zero_e={z} lp_status={result.status}",flush=True)
    if result.status==0:
        rows={v[1:]:str(Fraction(float(x)).limit_denominator(1000)) for v,x in zip(variables,result.x)
              if x>1e-7 and v[0]=="row"}
        print("  fractional rows",rows,flush=True)


if __name__=="__main__":
    d,m,*returns=map(int,sys.argv[1:])
    for rho in returns:
        for z in range(m):
            search(d,m,rho,z)
