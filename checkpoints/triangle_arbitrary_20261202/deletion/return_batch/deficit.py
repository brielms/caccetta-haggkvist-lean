"""Extension of probe 6 to the degree profiles arising after deletion of three labels."""
from fractions import Fraction
from itertools import combinations
from ortools.sat.python import cp_model as cp
from common import get, mask, put, triangle_free


def solve(k,two,one):
    n=3*k
    deg=[k-2]*two+[k-1]*one+[k]*(n-two-one)
    m=cp.CpModel()
    a={(i,j):m.new_bool_var(f'a{i}_{j}') for i in range(n) for j in range(n) if i!=j}
    for i in range(n):
        m.add(sum(a[i,j] for j in range(n) if i!=j)==deg[i])
    for i,j in combinations(range(n),2):
        m.add(a[i,j]+a[j,i]<=1)
    for i,j,l in combinations(range(n),3):
        m.add(a[i,j]+a[j,l]+a[l,i]<=2)
        m.add(a[j,i]+a[l,j]+a[i,l]<=2)
    for i in range(n-1):
        if deg[i]!=deg[i+1]:
            continue
        j=i+1
        cmp=[a[h,i]-a[h,j] for h in range(i)]
        cmp.extend(a[i,h]-a[j,h] for h in range(i))
        m.add(sum(x*(1<<(len(cmp)-h-1)) for h,x in enumerate(cmp))>=0)
    s=cp.CpSolver()
    s.parameters.num_search_workers=4
    s.parameters.max_time_in_seconds=90
    status=s.solve(m)
    result=dict(k=k,two=two,one=one,deficit=two*2+one,status=s.status_name(status),seconds=round(s.wall_time,3))
    if status in (cp.OPTIMAL,cp.FEASIBLE):
        rows=[sum(1<<j for j in range(n) if i!=j and s.value(a[i,j])) for i in range(n)]
        assert [v.bit_count() for v in rows]==deg and triangle_free(rows)
        result['rows']=rows
    return result


def avg(r):
    n=3*r
    g=[mask((i+j)%n for j in range(1,r+1)) for i in range(n)]
    total=0
    pair_total=0
    cases=0
    minimum=3*r
    for tri in combinations(range(n),3):
        K=mask(tri)
        deficit=sum(max(0,(row&K).bit_count()-1) for i,row in enumerate(g) if i not in tri)
        hits=[(row&K).bit_count() for i,row in enumerate(g) if i not in tri]
        pair_total+=sum(h*(h-1)//2 for h in hits)
        total+=deficit
        minimum=min(minimum,deficit)
        cases+=1
    expected=Fraction(r*(r-1)*(8*r-7),(3*r-1)*(3*r-2))
    assert Fraction(total,cases)==expected and expected<r-1 and minimum<=r-2
    pair_expected=Fraction(9*r*(r-1)**2,(3*r-1)*(3*r-2))
    assert Fraction(pair_total,cases)==pair_expected and expected<=pair_expected<r-1
    return dict(r=r,count=cases,total=total,minimum=minimum,average=str(expected),
                pair_total=pair_total,pair_average=str(pair_expected))


if __name__=='__main__':
    prior=get('frontier')
    extra=[]
    for k in (2,3,4):
        for two in range(1,(k-1)//2+1):
            for one in range(k-2*two):
                z=solve(k,two,one)
                print(k,two,one,z['status'],flush=True)
                extra.append(z)
    put('two_unit',dict(width_one=[z for z in prior if z['k']<z['r']],additional=extra,
                        averages=[avg(r) for r in range(2,18)]))
