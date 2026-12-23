"""Exact verification of astra_geom_report.md, Python standard library only.
OPENBLAS_NUM_THREADS=1 /home/brielms/.venvs/dag_ch/bin/python -B -W error research/dag_ch/astra_geom_skew_oai/astra_geom_lab.py
"""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import gcd, lcm, prod
from pathlib import Path
from random import Random
import json

if not __debug__:
    raise RuntimeError("Enable assertions, omit -O")
DOSSIER = Path(__file__).resolve().parent.parent / "colab_proof_dossier"


def integers(w):
    a = [F(u) for u in w]
    m = lcm(*(q.denominator for q in a))
    v = [int(m*q) for q in a]
    g = gcd(*v)
    assert min(v) > 0
    return [u//g for u in v]


def reach(O, start=0):
    seen, stack = {start}, [start]
    while stack:
        e = O[stack.pop()] - seen
        seen.update(e)
        stack.extend(e)
    return seen


class Graph:
    def __init__(self, out, weights=None, strong=True):
        self.O = O = [set(row) for row in out]
        self.n = n = len(O)
        self.V = V = range(n)
        self.x = x = [1]*n if weights is None else list(weights)
        assert len(x) == n and min(x) > 0 and all(type(u) is int for u in x)
        self.I = I = [set() for _ in V]
        for i in V:
            for j in O[i]:
                assert j in V and i not in O[j]
                I[j].add(i)
        self.sc = len(reach(O)) == n and len(reach(I)) == n
        if strong:
            assert self.sc and n > 1
        self.S = S = [set().union(*(O[j] for j in O[i])) - O[i] - {i} for i in V]
        self.H = [O[i] | S[i] for i in V]
        self.tf = all(S[i].isdisjoint(I[i]) for i in V)
        self.G = [set(V) - {i} - O[i] - I[i] for i in V]
        self.sat = self.tf and self.G == S
        self.d, self.l, self.s, self.g = [
            [sum(x[j] for j in row) for row in relation] for relation in (O, I, S, self.G)
        ]
        self.rows = list(zip(self.d, self.l, self.s))
        if strong:
            assert all(min(row) > 0 for row in self.rows)
        self.geom = [d*d-l*s for d,l,s in self.rows]
        self.add = [2*d-l-s for d,l,s in self.rows]
        self.K = [3*self.d[i]+x[i]-sum(x) for i in V]

    def all_bad(self, t):
        p, q = F(t).as_integer_ratio()
        return all(d**(p+q) > l**p*s**q for d,l,s in self.rows)

    def cycle(self, vertices):
        C = tuple(vertices)
        assert len(C) >= 2 and len(set(C)) == len(C)
        assert all(j in self.H[i] for i,j in zip(C, C[1:]+C[:1]))
        denom = prod(self.d[i] for i in C)
        return F(prod(self.s[i] for i in C), denom), F(prod(self.l[i] for i in C), denom)


def circulant(n, k=1):
    assert 0 < 2*k < n
    return [{(i+j) % n for j in range(1,k+1)} for i in range(n)]


def layered(k, masses, removed, layers=None):
    """Start with transitive layers. Delete triples (tail, head, offset)."""
    h = 3*k+1 if layers is None else layers
    n = len(masses)
    assert h > 2*k and all(0 <= i < j < n and 0 <= e <= k for i,j,e in removed)
    O = []
    for a in range(h):
        for i in range(n):
            row = {a*n+j for j in range(i+1,n) if (i,j,0) not in removed}
            row.update(((a+e)%h)*n+j for e in range(1,k+1) for j in range(n)
                       if (i,j,e) not in removed)
            O.append(row)
    D = Graph(O, masses*h)
    assert D.tf == (h > 3*k)
    assert D.rows == D.rows[:n]*h
    W = sum(masses)
    for i,(d,l,s) in enumerate(D.rows[:n]):
        r = sum(masses[j] for u,j,e in removed if i == u)
        c = sum(masses[j] for j,u,e in removed if i == u)
        assert (d,l) == (k*W + sum(masses[i+1:])-r, k*W + sum(masses[:i])-c)
        assert s <= k*W + r
        if D.tf:
            assert D.g[i] == k*W+r+c
    return D


def three(k, masses, layers=None, internal=True):
    return layered(k,masses,{(0,2,e) for e in range(int(not internal),k+1)},layers)


def unweighted(k,n,deletes):
    # Use first offsets 1,0 for k=1 and 1,2 for k=2.
    removed = {(i,n-1-j,e) for j,row in enumerate(deletes)
               for i,v in enumerate(row) for e in (1,2*k-2)[:int(v)]}
    return layered(k,[1]*n,removed)


def twin_blowup(D):
    blocks = []
    m = 0
    for w in D.x:
        blocks.append(set(range(m,m+w)))
        m += w
    G = Graph([set().union(*(blocks[j] for j in row)) for i,row in enumerate(D.O)
               for _ in range(D.x[i])])
    assert G.tf == D.tf
    assert G.rows == [D.rows[i] for i in D.V for _ in range(D.x[i])]
    return G


def examples():
    D = three(1,[13,12,6])
    assert D.rows[:3] == [(37,31,43),(37,44,31),(31,30,31)]
    assert D.geom[:3] == [36,5,31] and D.g[:3] == [43,31,57]
    assert not D.sat and D.tf and D.all_bad(1)
    assert D.K[:3] == [0,-1,-25]
    assert twin_blowup(D).all_bad(1)
    assert max(F(l*s,d*d) for d,l,s in D.rows) == F(1364,1369)
    assert D.cycle(range(1,D.n,3)) == (F(31,37)**4,F(44,37)**4)
    print("12 weighted",D.rows[:3],"d^2-ls",D.geom[:3],"K",D.K[:3])
    D9=three(1,[13,12,6],layers=3)
    assert D9.rows[:3]==D.rows[:3] and not D9.tf and D9.all_bad(1)
    # Split each E into three independent weighted twins to realize exact skew.
    blocks=[]
    masses=[]
    for i in D.V:
        new=[10**6,39999,1] if i%3==0 else [80000*D.x[i]]
        assert sum(new)==80000*D.x[i]
        blocks.append(range(len(masses),len(masses)+len(new)))
        masses.extend(new)
    skew=Graph([{v for j in D.O[i] for v in blocks[j]} for i in D.V
                for _ in blocks[i]],masses)
    assert skew.tf and skew.all_bad(1) and max(masses)==10**6*min(masses)
    assert skew.rows==[tuple(80000*z for z in D.rows[i]) for i in D.V for _ in blocks[i]]
    print("9 with triangles and 20 with million-to-one skew OK")
    additive_table=["222222111","222211110","221111100","211110000","111000000"]
    for k in (1,2):
        A = unweighted(k,10,["222211","221010","111000"])
        B = unweighted(k,15,additive_table)
        assert A.all_bad(1) and B.all_bad(1)
        if k==1:
            assert A.geom[:10]==[46,4,1,40,1,4,9,4,1,10]
        assert min(A.d)==10*k and min(B.d)==15*k
        assert set(B.add) == {1}
        for G in (A,B):
            assert G.tf and not G.sat and min(G.K)<0
            print("unit",G.n,"min d",min(G.d),"min product deficit",min(G.geom),
                  "min additive deficit",min(G.add),"first layer",G.rows[:G.n//(3*k+1)])
    small=unweighted(1,15,additive_table)
    saturated=layered(1,[1]*15,set())
    assert saturated.sat
    for k in (1,2,3):
        base=circulant(3*k+1,k)
        def compose(T):
            O=[]
            for i,row in enumerate(base):
                outer={j*60+v for j in row for v in T.V}
                O.extend(outer | {60*i+v for v in local} for local in T.O)
            return Graph(O)
        G,H=compose(small),compose(saturated)
        assert G.tf and not G.sat and H.sat and G.n==60*(3*k+1)
        assert (min(G.d),max(G.d))==(G.n//3-5,G.n//3)
        assert set(G.add)=={1} and G.all_bad(1)
        assert all(G.O[i]<=H.O[i] for i in G.V)
        assert max(b-a for a,b in zip(G.d,H.d))==9
        assert max(b-a for a,b in zip(G.l,H.l))==15
        assert max(g-s for g,s in zip(G.g,G.s))==15
        assert all(G.rows[i]==tuple(60*k+z for z in small.rows[i%60]) for i in G.V)
        print("near threshold",G.n,"min/max d",min(G.d),max(G.d),"margin",set(G.add))
    V = three(2,[23,22,11],internal=False)
    assert V.rows[:3] == [(123,112,134),(123,135,112),(112,111,112)]
    assert V.geom[:3] == [121,9,112] and V.all_bad(1)
    print("21 weighted",V.rows[:3],"d^2-ls",V.geom[:3])
    for k in (2,3):
        T = three(k,[13,25,7],internal=(k==2))
        assert set(T.add)=={1}
        assert all(a>0 for a in twin_blowup(T).add)
        print(T.n,"weighted",T.rows[:3],"additive",T.add[:3])
    for t in map(F, ["1/100","1/2","1","2","5/2","5","10","37"]):
        k = int(t)+1
        eta = (k-t)/(2*(k+1)*(2+t))
        weights = integers([1+t,k*(1+t)-eta,t+eta])
        for H in (3*k+1,2*k+1):
            G = three(k,weights,H)
            assert G.all_bad(t) and all((1+t)*d>t*l+s for d,l,s in G.rows)
            assert G.tf == (H==3*k+1)
            if G.tf:
                assert min(G.K)<0
        print("family t",t,"k",k,"masses",weights,"both layer counts OK")
    # Larger two-list example, verified from the integer upper bounds.
    m=300
    E=[((94*m-27-i)**2-(80*m+27*i)*(106*m-26*i),i) for i in range(m)]
    L=[((93*m-13*(i+1))**2-(107*m-41*i-54)*80*m,i) for i in range(m)]
    assert min(E)==(414954,207) and min(L)==(8580769,0)
    print("two lists m=300",min(E),min(L))
    assert 13**7*11**8*7**34 < 7**14*8**16*9**9*10**10
    for k,n in [(1,7),(2,15)]:
        h=n//2
        R={(i,j,e) for i in range(n) for j in range(i+h+1,n) for e in (1,2*k-2)}
        U=layered(k,[1]*n,R)
        assert U.rows[:n] == [(k*n+min(i,n-1-i),)*2+(k*n+max(n-1-2*i,0),) for i in range(n)]
        d,l,s=U.d[:n],U.l[:n],U.s[:n]
        assert sum(s)>sum(d) and prod(v**u for u,v in zip(d,s)) < prod(u**u for u in d)
        for i,j in product(range(n),repeat=2):
            charged=sum(v%n==j for v in U.O[i])-sum(v%n==j for v in U.I[i])
            assert charged == int(1<=(j-i)%n<=h)-int(1<=(i-j)%n<=h)
        print("balanced",U.n,"layer sums",sum(s),sum(d),"negative weighted log verified")
    # A unique nontrivial terminal SCC, followed by an example with a sink.
    O = [{j+1 for j in row} for row in D.O]
    M = Graph([{1}]+O,[1]+[50*w for w in D.x],strong=False)
    assert not M.sc and M.tf and M.all_bad(1) and min(M.d)>0
    assert not any(0 in row for row in M.H)
    sink=Graph([{1},set()],strong=False)
    assert sink.rows[1]==(0,1,0) and not any(i in reach(sink.H,j) for i in sink.V for j in sink.H[i])
    print("non-SC checks OK")


def short_cycles(G, length):
    def extend(path):
        if len(path) == length:
            if path[0] in G.H[path[-1]]:
                yield path
            return
        for j in sorted(G.H[path[-1]]):
            if j > path[0] and j not in path:
                yield from extend(path+(j,))
    for i in G.V:
        yield from extend((i,))


def certify(G):
    """Find one or two simple cycles with both aggregate products >= 1.
    Every success is certified. A search miss would raise, never imply failure.
    """
    plus, minus = [], []
    for h in range(2,min(6,G.n)+1):
        for C in short_cycles(G,h):
            a,b=G.cycle(C)
            if a>=1 and b>=1:
                return 1
            if a>1 or b>1:
                first,other = (plus,minus) if a>1 else (minus,plus)
                if len(first)<16:
                    for c,d in other:
                        for r,s in [(1,1),(1,2),(2,1),(1,3),(3,1),(2,3),(3,2),(1,4),(4,1)]:
                            if a**r*c**s>=1 and b**r*d**s>=1:
                                return 2
                    first.append((a,b))
    raise AssertionError(("short-cycle search exhausted",G.O,G.x))


def dossier():
    def read(tag):
        p=DOSSIER/("dossier"+tag+"_data.json")
        return json.loads(p.read_text(encoding="utf-8"),parse_float=F)
    a,b,c,d,e = [read(tag) for tag in ("","_v2","_v3","_v4","_v5")]
    assert a["packet1"]["rand_geom_viols"]==0
    assert len(a["packet3"])==14 and len(c["section3"])==24
    assert b["part1"]["total_gen_workers"]==b["part1"]["total_tf_workers"]==30
    assert all(v["viols"]==0 for v in c["section2"]["prime_gpu"].values())
    summary=c["section2"]["sa_summary"]
    assert sum(v["total"] for v in summary.values())==86
    assert all(v["viols"]==0 for v in summary.values())
    assert len(d["results"])==28 and d["total_probes"]==12162
    assert len(e["sa_res"])==72
    assert sum(r["target"]=="mcm_aun2" for r in e["sa_res"])==24
    print("dossier rows v3",len(c["section3"]),"SA v2+v3",60+86,
          "cycle workers v4+v5",28+24)
    def matrix(r,pref):
        return [[j for j,z in enumerate(row) if z] for row in r[pref+"A"]]
    saved=[]
    for r in a["packet2"]["top_tf_M1"]:
        saved.append((matrix(r,""),r["x"]))
    for mode in ("gen","tf"):
        r=b["part1"]["worst_"+mode+"_geom"]
        saved.append((matrix(r,"geom_"),r["geom_x"]))
    for r in c["section1"].values():
        saved.append((r["outlists"],r["x"]))
    for w in summary.values():
        r=w["worst"]
        saved.append((r["outlists"],r["x"]))
    saved.extend((r["mcm_out"],r["mcm_x"]) for r in d["results"])
    saved.extend((r["out"],r["x"]) for r in e["sa_res"])
    counts=Counter()
    for out,x in saved:
        G=Graph(out,integers(x))
        assert not G.all_bad(1)
        counts[(G.tf,certify(G))]+=1
    assert counts==Counter({(True,1):50,(False,1):43,(False,2):4,(True,2):14})
    print("saved pairs",len(saved),"by (TF, certificate size)",dict(counts))


def multipartite():
    counts=Counter()
    rng=Random(198611)
    labels=[0,0,1,1,2,2]
    def build(colors,bits):
        O=[set() for _ in colors]
        edges=[(i,j) for i in range(len(colors)) for j in range(i)
               if colors[i]!=colors[j]]
        for (i,j),b in zip(edges,bits,strict=True):
            if b:
                i,j=j,i
            O[i].add(j)
        return O
    laws=[[1]*6,[1,10**6,2,10**4,5,997],[10**6,1,1,1,1,1]]
    for bits in product((0,1),repeat=12):
        O=build(labels,bits)
        if not Graph(O,strong=False).sc:
            continue
        for w in laws:
            G=Graph(O,w)
            counts[("222",G.tf,certify(G))]+=1
    for sizes in ((3,5),(3,4,6),(1,3,4,5),(2,2,3,5,7)):
        colors=[i for i,s in enumerate(sizes) for _ in range(s)]
        n=len(colors)
        ne=sum(colors[i]!=colors[j] for i in range(n) for j in range(i))
        accepted=0
        while accepted<32:
            O=build(colors,[rng.randrange(2) for _ in range(ne)])
            if not Graph(O,strong=False).sc:
                continue
            accepted+=1
            w=[1,10**6]+[10**rng.randrange(7) for _ in range(n-2)]
            rng.shuffle(w)
            for z in ([1]*n,w):
                G=Graph(O,z)
                counts[("sample",G.tf,certify(G))]+=1
    assert counts==Counter({("222",False,1):5584,("222",False,2):2,
                            ("sample",True,1):61,("sample",True,2):3,
                            ("sample",False,1):192})
    print("multipartite (series, TF, certificate size)",dict(counts))


def substitutions():
    """Rebuild square sets on every vertex and check actual cycle products."""
    rng=Random(281739)
    counts=Counter()
    exponents=[(0,1),(1,100),(1,2),(1,1),(2,1),(10,1),(100,1)]
    for n,k in [(3,1),(4,1),(5,1),(7,2)]:
        base=circulant(n,k)
        sizes=[3,9,51,5,11,7,31][:n]
        for mode in ("transitive","regular","mixed","independent"):
            blocks=[]
            O=[]
            reg=[]
            for i,r in enumerate(sizes):
                offset=len(O)
                blocks.append(list(range(offset,offset+r)))
                reg.append(mode=="regular" or (mode=="mixed" and i%2==0))
                if reg[i]:
                    T=circulant(r,r//2)
                    # Reverse directed triangles to leave the cyclic template.
                    for _ in range(10*r):
                        a,b,c=rng.sample(range(r),3)
                        if b in T[a] and c in T[b] and a in T[c]:
                            for u,v in ((a,b),(b,c),(c,a)):
                                T[u].remove(v)
                                T[v].add(u)
                    assert all(len(row)==r//2 for row in T)
                elif mode=="independent":
                    T=[set() for _ in range(r)]
                else:
                    T=[set(range(i+1,r)) for i in range(r)]
                O.extend({offset+j for j in row} for row in T)
            for i,U in enumerate(blocks):
                for u in U:
                    for j in base[i]:
                        O[u].update(blocks[j])
            N=len(O)
            weights=[[1]*N,[10**6]+[1]*(N-1),[1]*(N-1)+[10**6],
                     [10**(j%7) for j in range(N)],
                     [10**6 if (j%3==0) else 1 for j in range(N)]]
            for law,w in enumerate(weights):
                assert law==0 or max(w)==10**6*min(w)
                G=Graph(O,w)
                Q=Graph(base,[sum(w[u] for u in U) for U in blocks])
                assert Q.cycle(Q.V)==(1,1)
                counts[(mode,G.tf)]+=1
                for p,q in exponents:
                    reps=[]
                    witness=None
                    for i,U in enumerate(blocks):
                        d,l,s=Q.rows[i]
                        if reg[i] and l**p*s**q>=d**(p+q):
                            witness=next((u,v) for u in U for v in U if u<v and
                                         (G.l[u]-l+d)*(G.l[v]-l+d)>=G.d[u]*G.d[v])
                            break
                        if reg[i]:
                            reps.append(next(u for u in U if G.l[u]-l>=G.d[u]-d))
                        else:
                            reps.append(U[-1])
                    a,b=G.cycle(witness or reps)
                    assert a**q*b**p>=1
    assert sum(counts.values())==80
    print("block substitutions (mode, TF)",dict(counts),"exponents",len(exponents))


if __name__=="__main__":
    examples()
    dossier()
    multipartite()
    substitutions()
    print("All exact checks passed.")
