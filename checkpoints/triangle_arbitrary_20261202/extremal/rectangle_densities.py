"""Arc-density feasibility for the two endpoints of a neutral pair."""
from fractions import Fraction
from itertools import product, combinations_with_replacement
import numpy as np
from scipy.optimize import linprog

types = [(0,0),'u','v',(1,1),(1,-1),(1,0),(-1,1),(-1,-1),(-1,0),(0,1),(0,-1)]
def witness(n,d,h):
    for p,q,j,t in product(range(d//2,d+1), range(3,d+1), range(1,5), range(0,d//3+1)):
        if p<q or p+q<d+(4 if n<3*d else 3)+j:continue
        for hu,hv in [(h,h),(d,d),(h,d),(d-1,h)]:
            pop=[0,1,1,t,p,d-t-p,q,j,hu-q-j,d-t-q,hv-p-j]
            pop[0]=n-sum(pop)
            if min(pop)<0:continue
            inds=[i for i,w in enumerate(pop) if w]; m=len(inds); flat=lambda i,k:i*m+k
            eq=[];rhs=[];ub=[];ur=[]; bounds=[]
            for ai,i in enumerate(inds):
                row=np.zeros(m*m);incoming=np.zeros(m*m)
                for bi,k in enumerate(inds):
                    row[flat(ai,bi)]=pop[k]-(i==k)
                    incoming[flat(bi,ai)]=pop[k]-(i==k)
                    if i in (1,2) and k in (1,2):bounds.append((0,0))
                    elif i in (1,2):
                        v=int(types[k][i-1]==1);bounds.append((v,v))
                    elif k in (1,2):
                        v=int(types[i][k-1]==-1);bounds.append((v,v))
                    else:bounds.append((0, 0 if i==k and pop[i]==1 else 1))
                eq.append(row);rhs.append(d)
                ub.append(incoming);ur.append(h)
            for ai,bi in combinations_with_replacement(range(m),2):
                row=np.zeros(m*m);row[flat(ai,bi)]+=1;row[flat(bi,ai)]+=1
                ub.append(row);ur.append(1)
            for tri in combinations_with_replacement(range(m),3):
                if any(tri.count(k)>pop[inds[k]] for k in tri):continue
                for ai,bi,ci in {(tri[0],tri[1],tri[2]),(tri[2],tri[1],tri[0])}:
                    row=np.zeros(m*m)
                    for a,b in [(ai,bi),(bi,ci),(ci,ai)]:row[flat(a,b)]+=1
                    ub.append(row);ur.append(2)
            res=linprog(np.zeros(m*m),A_ub=ub,b_ub=ur,A_eq=eq,b_eq=rhs,bounds=bounds,method='highs')
            if res.success:
                point=[Fraction(float(x)).limit_denominator(1000000) for x in res.x]
                def evaluate(row):
                    return sum(int(row[k])*point[k] for k in row.nonzero()[0])
                exact=(all(lo<=x<=hi for x,(lo,hi) in zip(point,bounds))
                       and all(evaluate(a)==b for a,b in zip(eq,rhs))
                       and all(evaluate(a)<=b for a,b in zip(ub,ur)))
                if not exact:
                    continue
                print('exact feasible',n,d,h,'anchor indegrees',hu,hv,'via',p,q,'common parents and heads',j,t,'populations',pop,flush=True)
                return
    print('no feasible profile in the prescribed search window',n,d,h,flush=True)
if __name__=='__main__':
    for d in (18,25,37,61):
        for shortfall,h in [(0,d+1),(0,d+2),(1,d+1)]:
            witness(3*d-shortfall,d,h)
