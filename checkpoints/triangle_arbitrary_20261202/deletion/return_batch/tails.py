from functools import lru_cache
from itertools import combinations, product
import random
from ortools.sat.python import cp_model as cp
from common import bits, get, host, labels, mask, put, triangle_free
from moves import transforms


def density(w):
    g=host(w['kind'],w['r'])
    n=len(g)
    whole=(1<<n)-1
    hood=0
    for b in bits(w['B']):
        hood |= g[b]
    regions={'global':whole, 'receiver':w['T']|w['C'], 'blocker_heads':hood}
    result={}
    for name,region in regions.items():
        best=None
        ties=0
        s=region
        while s:
            deg=[(g[i]&s).bit_count() for i in bits(s)]
            k=min(deg)
            if s!=whole and 0<k<w['r']:
                slack=s.bit_count()-3*k
                if best is None or slack<best['slack']:
                    best=dict(mask=s,degree=k,slack=slack,internal=deg)
                    ties=0
                if slack==best['slack']:
                    ties+=1
            s=(s-1)&region
        result[name]=dict(region=region,best=best,ties=ties)
    return dict(trace=w,regions=result)


def roots(w):
    bs=list(bits(w['B']))
    return bs[:2]+[next(bits(w['P']))]


def signature(g,roots,x):
    return tuple(1 if g[x]>>v&1 else -1 if g[v]>>x&1 else 0 for v in roots)


def type_model(rootrows,types,r,n):
    m=cp.CpModel()
    nout=n-len(rootrows)
    count=[m.new_int_var(0,nout,'c'+str(i)) for i in range(len(types))]
    m.add(sum(count)==nout)
    for i,row in enumerate(rootrows):
        m.add(row.bit_count()+sum(c for c,t in zip(count,types) if t[i]==-1)==r)
    for i,t in enumerate(types):
        present=m.new_bool_var('used'+str(i))
        m.add(count[i]>0).only_enforce_if(present)
        m.add(count[i]==0).only_enforce_if(present.Not())
        # x->y is impossible if y->a->x for a root a.
        allowed=[j for j,u in enumerate(types) if not any(a==-1 and b==1 for a,b in zip(t,u))]
        m.add(t.count(1)+sum(count[j] for j in allowed)-1>=r).only_enforce_if(present)
    s=cp.CpSolver()
    s.parameters.num_search_workers=2
    s.parameters.max_time_in_seconds=10
    status=s.solve(m)
    ans=dict(n=n,r=r,status=s.status_name(status))
    if status in (cp.OPTIMAL,cp.FEASIBLE):
        ans['profile']=[[t,s.value(c)] for t,c in zip(types,count) if s.value(c)]
    return ans


def run_types(w):
    g=host(w['kind'],w['r'])
    R=roots(w)
    rootrows=[mask(j for j,v in enumerate(R) if g[u]>>v&1) for u in R]
    alltypes=[]
    for t in product((-1,0,1),repeat=len(R)):
        rows=[row|((1<<len(R)) if t[i]==-1 else 0) for i,row in enumerate(rootrows)]
        rows.append(mask(i for i,a in enumerate(t) if a==1))
        if triangle_free(rows):
            alltypes.append(t)
    obs=sorted({signature(g,R,x) for x in range(len(g)) if x not in R})
    out=[]
    for mode,support in [('observed',obs),('all',alltypes)]:
        for r in (4,5,8,12,20):
            for extra in (0,1):
                out.append(dict(mode=mode,**type_model(rootrows,support,r,3*r+extra)))
    return dict(trace=w,roots=R,rootrows=rootrows,observed=obs,alltypes=alltypes,tests=out)


def partition(rows):
    blocks=list(labels(16,4))
    full=65535
    external={b:0 for b in blocks}
    for b in blocks:
        for i in bits(b):
            external[b]|=rows[i]&~b
    @lru_cache(None)
    def candidates(need,free):
        if need&~free or need.bit_count()>4:
            return []
        return [need|mask(ext) for ext in combinations(bits(free^need),4-need.bit_count())]
    for a in blocks:
        if not a&1:
            continue
        for b in candidates(external[a],full^a):
            for c in candidates(external[b],full^(a|b)):
                d=full^(a|b|c)
                if external[c]&~d==0 and external[d]&~a==0:
                    return [a,b,c,d]
    return None


def decoding(w,observed):
    g=host(w['kind'],5)
    n=len(g)
    perms=transforms(w['kind'],n)
    T,C,d=w['T'],w['C'],w['d']
    tests=[(T,d),(T|C,d+1)]
    pool=set()
    for a,s,k in observed:
        for perm in perms:
            for side,quota in ((a,k),(s,k+1)):
                pool.add((mask(perm[i] for i in bits(side)),quota))
    extra=sorted(pool-set(tests))
    random.Random(20261202).shuffle(extra)
    tests.extend(extra[:2046])
    possible=[[mask(z) for z in combinations([j for j in range(n) if i!=j],5)] for i in range(n)]
    checkpoints=[]
    for idx,(side,quota) in enumerate(tests,1):
        for i in bits(side):
            paid=(g[i]&side).bit_count()>=quota
            possible[i]=[z for z in possible[i] if ((z&side).bit_count()>=quota)==paid]
        if idx in (2,8,32,128,512,len(tests)):
            env=[0]*n
            for i,opts in enumerate(possible):
                assert g[i] in opts
                for z in opts:
                    env[i]|=z
            checkpoints.append(dict(tests=idx,remaining=[len(z) for z in possible],envelope=env,
                                    partition=partition(env)))
    return dict(trace=w,source='one trace then shuffled translated transfer observations',
                pool=len(pool),seed=20261202,checkpoints=checkpoints,true_partition=partition(g))


def select(items):
    return max((x['witness'] for x in items if x['witness']),
               key=lambda w:(w['result']=='forced_loss',w['state']=='partial',w['P'].bit_count(),w['d']))


if __name__=='__main__':
    data=get('moves')
    densities=[density(z['witness']) for z in data if z['witness']]
    put('density',densities)
    samples=[select([z for z in data if z['kind']==k and z['r']==5]) for k in ('circle','layers')]
    put('types',[run_types(w) for w in samples])
    obs=get('observations')
    put('decoding',[decoding(w,obs[w['kind']]) for w in samples])
