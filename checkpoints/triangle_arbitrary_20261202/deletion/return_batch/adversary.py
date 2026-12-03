"""Adversarial follow-up to probe 2 on vertex-transitive sharp hosts."""
from itertools import combinations
from ortools.sat.python import cp_model as cp
from common import bits, get, host, mask, put, triangle_free
import sys


def product_rows(a,b):
    # Lexicographic product of cyclic interval graphs of degrees a,b.
    left=host('circle',a)
    right=host('circle',b)
    t=len(right)
    return [mask([j*t+y for j in bits(left[i]) for y in range(t)]+
                 [i*t+y for y in bits(right[x])]) for i in range(len(left)) for x in range(t)]


def solve(g,d,seconds=12,layer=0):
    n=len(g)
    r=g[0].bit_count()
    e=r-d
    m=cp.CpModel()
    def vec(name):
        return [m.new_bool_var(f'{name}{i}') for i in range(n)]
    T,second,last,P,B,miss=[vec(k) for k in ('t','u','v','p','b','m')]
    m.add(sum(T)==3*d)
    m.add(sum(second)==1)
    m.add(sum(last)==1)
    for i in range(n):
        m.add(T[i]+second[i]+last[i]+int(i==0)<=1)
    for i,row in enumerate(g):
        h=list(bits(row))
        it=sum(T[j] for j in h)
        ic=int(0 in h)+sum(second[j]+last[j] for j in h)
        if i==0:
            m.add(r-it<e)
        for chosen in (second[i],last[i]):
            m.add(r-it<=e).only_enforce_if(chosen)
        m.add(r-it-int(0 in h)<e).only_enforce_if(second[i])
        m.add(r-it-int(0 in h)-sum(second[j] for j in h)<e).only_enforce_if(last[i])
        m.add_implication(P[i],T[i])
        m.add(it<d).only_enforce_if(P[i])
        m.add(it>=d).only_enforce_if([T[i],P[i].Not()])
        m.add(it+ic>=d+1).only_enforce_if(P[i])
        tight=m.new_bool_var('tight'+str(i))
        blank=m.new_bool_var('blank'+str(i))
        m.add(it==d).only_enforce_if(tight)
        m.add(it!=d).only_enforce_if(tight.Not())
        m.add(ic==0).only_enforce_if(blank)
        m.add(ic>=1).only_enforce_if(blank.Not())
        for flag in (T[i],tight,blank):
            m.add_implication(B[i],flag)
        m.add_bool_or([T[i].Not(),tight.Not(),blank.Not(),B[i]])
        head=sum(P[j] for j in range(n) if g[j]>>i&1)
        m.add_implication(miss[i],B[i])
        m.add(head==0).only_enforce_if(miss[i])
        m.add(head>=1).only_enforce_if([B[i],miss[i].Not()])
    # Every nonroot layer can be rotated independently, preserving all host arcs.
    if layer:
        for start in range(layer,n,layer):
            code=sum((1<<j)*T[start+j] for j in range(layer))
            for shift in range(1,layer):
                m.add(code<=sum((1<<j)*T[start+(j+shift)%layer] for j in range(layer)))
    m.add(sum(P)>=1)
    m.add(sum(B)>=2)
    m.add(sum(miss)<=1)
    s=cp.CpSolver()
    s.parameters.max_time_in_seconds=seconds
    s.parameters.num_search_workers=3
    status=s.solve(m)
    out=dict(n=n,r=r,d=d,status=s.status_name(status),seconds=round(s.wall_time,3))
    if status in (cp.OPTIMAL,cp.FEASIBLE):
        val=lambda a:mask(i for i,v in enumerate(a) if s.value(v))
        t,p,b=val(T),val(P),val(B)
        c=1|val(second)|val(last)
        S=t|c
        assert all((g[x]&S).bit_count()>d for x in bits(p))
        assert sum(not any(g[x]>>y&1 for x in bits(p)) for y in bits(b))<=1
        outcomes=[]
        for i,j in combinations(bits(b),2):
            rest=S^(1<<i)^(1<<j)
            for x in bits(rest):
                if (g[x]&S).bit_count()>d+1 or (g[x]&rest).bit_count()>d:
                    continue
                dest=rest^(1<<x)
                lost=[u for u in bits(p) if not dest>>u&1 or (g[u]&dest).bit_count()<d]
                outcomes.append(dict(pair=[i,j],third=x,lost=lost))
        out.update(T=t,P=p,B=b,C=c,rows=g,outcomes=outcomes)
    return out


if __name__=='__main__':
    jobs=[('circle16',host('circle',5)),('layers16',product_rows(1,1)),
          ('circle22',host('circle',7)),('product4x7',product_rows(1,2)),('product7x4',product_rows(2,1))]
    if 'retry' in sys.argv:
        results=get('adversary')
        for idx,z in enumerate(results):
            if z['status']!='UNKNOWN':
                continue
            g=dict(jobs)[z['kind']]
            layer={'product4x7':7,'product7x4':4,'layers16':4}.get(z['kind'],0)
            retry=solve(g,z['d'],seconds=90,layer=layer)
            results[idx]=dict(kind=z['kind'],first=z,**retry)
            put('adversary',results)
            print(z['kind'],z['d'],retry['status'],flush=True)
        sys.exit(0)
    results=[]
    for name,g in jobs:
        assert triangle_free(g)
        r=g[0].bit_count()
        for d in range(1,r-1):
            obj=dict(kind=name,**solve(g,d))
            results.append(obj)
            put('adversary',results)
            print(name,d,obj['status'],flush=True)
