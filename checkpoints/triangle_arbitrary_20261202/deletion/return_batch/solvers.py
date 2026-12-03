from itertools import combinations
import sys
from ortools.sat.python import cp_model as cp
from common import CASES, bits, host, put, triangle_free


def solve(n, r, k=None, original=None, radius=None):
    m = cp.CpModel()
    a = {(i,j):m.new_bool_var(f'a{i}_{j}') for i in range(n) for j in range(n) if i != j}
    for i,j in combinations(range(n),2):
        m.add(a[i,j]+a[j,i]<=1)
    for i,j,l in combinations(range(n),3):
        m.add(a[i,j]+a[j,l]+a[l,i]<=2)
        m.add(a[j,i]+a[l,j]+a[i,l]<=2)
    shorts = [m.new_bool_var(f'd{i}') for i in range(n)]
    for i in range(n):
        m.add(sum(a[i,j] for j in range(n) if i!=j)==r-shorts[i])
        if k is not None:
            m.add(shorts[i]==int(i<k))
    if original is None:
        # Atom permutations within each degree class fixing vertex zero.
        for cls in (range(1,max(1,k)),range(max(1,k),n)):
            for i,j in zip(cls,cls[1:]):
                m.add(a[0,i]>=a[0,j])
        # Canonical row-major maximum under swaps of adjacent equal-degree labels.
        for i in range(1,n-1):
            j=i+1
            if (i<k)!=(j<k):
                continue
            cmp=[a[h,i]-a[h,j] for h in range(i)]
            cmp.extend(a[i,h]-a[j,h] for h in range(i))
            m.add(sum(x*(1<<(len(cmp)-p-1)) for p,x in enumerate(cmp))>=0)
    else:
        m.add(sum(1-a[i,j] for i in range(n) for j in bits(original[i]))<=radius)
        m.minimize(sum(shorts))
        for (i,j), v in a.items():
            m.add_hint(v, original[i]>>j & 1)
        for i in range(n):
            m.add_hint(shorts[i], r-original[i].bit_count())
    s = cp.CpSolver()
    s.parameters.max_time_in_seconds=150 if original is None else 25
    s.parameters.num_search_workers=4
    s.parameters.random_seed=31
    status=s.solve(m)
    ans=dict(n=n,r=r,k=k,radius=radius,status=s.status_name(status),seconds=round(s.wall_time,2))
    if original is not None:
        ans['lower_bound']=s.best_objective_bound
    if status in (cp.OPTIMAL,cp.FEASIBLE):
        g=[sum(1<<j for j in range(n) if i!=j and s.value(a[i,j])) for i in range(n)]
        assert triangle_free(g)
        ans.update(rows=g, short=sum(row.bit_count()<r for row in g))
    return ans


if __name__=='__main__':
    task=sys.argv[1]
    out=[]
    if task=='puncture':
        for kind,r in CASES:
            g=[row>>1 for row in host(kind,r)[1:]]
            for radius in range(3):
                out.append(dict(kind=kind,**solve(len(g),r,original=g,radius=radius)))
                put(task,out)
                print(task,kind,r,radius,out[-1]['status'],flush=True)
    else:
        for r in (2,3,4):
            for k in range(r+1):
                out.append(solve(3*r,r,k=k))
                put(task,out)
                print(task,r,k,out[-1]['status'],flush=True)
