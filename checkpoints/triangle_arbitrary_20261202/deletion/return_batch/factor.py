"""Test exact-degree completions with a vertex partition into directed triangles."""
from itertools import combinations
from ortools.sat.python import cp_model as cp
from common import bits, get, put
from validate import simple


def paths(g,r):
    short=[i for i in range(len(g)) if g[i].bit_count()==r-1]
    full=[i for i in range(len(g)) if g[i].bit_count()==r]
    assert len(short)==r and len(full)==2*r
    return {x:[(a,b,x) for b in full if g[b]>>x&1 for a in full if g[a]>>b&1] for x in short}


def cover(g,r):
    choices=paths(g,r)
    xs=sorted(choices,key=lambda x:len(choices[x]))
    def rec(index,used):
        if index==len(xs):
            return []
        for a,b,x in choices[xs[index]]:
            pair=1<<a|1<<b
            if pair&used:
                continue
            tail=rec(index+1,used|pair)
            if tail is not None:
                return [[a,b,x]]+tail
        return None
    return rec(0,0)


def independent(g,r,certificate):
    rows=simple(g)
    if certificate is not None:
        assert len({i for triple in certificate for i in triple})==3*r
        for a,b,x in certificate:
            assert b in rows[a] and x in rows[b] and a not in rows[x] and len(rows[x])==r-1
        return
    # An independent exact-cover formulation with vertex constraints.
    m=cp.CpModel()
    triples=[(a,b,c) for a in range(len(rows)) for b in rows[a] for c in rows[b]
             if len(rows[a])==len(rows[b])==r and len(rows[c])==r-1]
    v=[m.new_bool_var('p'+str(i)) for i in range(len(triples))]
    for i in range(len(g)):
        m.add(sum(x for x,t in zip(v,triples) if i in t)==1)
    assert cp.CpSolver().solve(m)==cp.INFEASIBLE


def catalogue(r,limit):
    n=3*r
    m=cp.CpModel()
    arc={(i,j):m.new_bool_var(f'a{i}_{j}') for i in range(n) for j in range(n) if i!=j}
    for i in range(n):
        m.add(sum(arc[i,j] for j in range(n) if i!=j)==r-int(i<r))
    for i,j in combinations(range(n),2):
        m.add(arc[i,j]+arc[j,i]<=1)
    for i,j,k in combinations(range(n),3):
        m.add(arc[i,j]+arc[j,k]+arc[k,i]<=2)
        m.add(arc[j,i]+arc[k,j]+arc[i,k]<=2)
    if r>2:
        for cls in (range(1,r),range(r,n)):
            for i,j in zip(cls,cls[1:]):
                m.add(arc[0,i]>=arc[0,j])
    class Collect(cp.CpSolverSolutionCallback):
        def __init__(self):
            super().__init__()
            self.count=0
            self.ok=0
            self.examples={}
        def on_solution_callback(self):
            g=[sum(1<<j for j in range(n) if j!=i and self.value(arc[i,j])) for i in range(n)]
            cert=cover(g,r)
            self.count+=1
            self.ok+=int(cert is not None)
            key='has' if cert is not None else 'lacks'
            if key not in self.examples:
                independent(g,r,cert)
                self.examples[key]=dict(rows=g,certificate=cert)
            if limit and self.count>=limit:
                self.stop_search()
    cb=Collect()
    s=cp.CpSolver()
    s.parameters.max_time_in_seconds=60
    s.parameters.num_search_workers=1
    s.parameters.enumerate_all_solutions=True
    status=s.solve(m,cb)
    return dict(r=r,limit=limit,status=s.status_name(status),count=cb.count,has=cb.ok,
                exhaustive=status==cp.OPTIMAL,examples=cb.examples,seconds=round(s.wall_time,2))


if __name__=='__main__':
    out={'input':[],'catalogue':[]}
    # Width-two equality can concentrate both missing arcs in one row.
    sink=[(1<<((i+1)%5)) | (1<<5) for i in range(5)]+[0]
    simple(sink)
    assert sum(2-row.bit_count() for row in sink)==2
    out['width_two_example']=dict(k=2,rows=sink,short_labels=[5],deficit=2)
    for task in ('puncture','frontier'):
        for z in get(task):
            if 'rows' in z and z['short']==z['r']:
                r=z['r']
                cert=cover(z['rows'],r)
                independent(z['rows'],r,cert)
                out['input'].append(dict(source=task,kind=z.get('kind'),radius=z['radius'],r=r,
                                         rows=z['rows'],certificate=cert))
    for r,limit in ((2,0),(3,400),(4,100)):
        z=catalogue(r,limit)
        out['catalogue'].append(z)
        put('factor',out)
        print(r,z['count'],z['has'],z['status'],flush=True)
