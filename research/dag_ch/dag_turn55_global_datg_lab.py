"""Turn 55. Standalone integer, rational and symbolic verification."""
from itertools import combinations, permutations, product
from fractions import Fraction as Q
from collections import Counter, defaultdict
from math import gcd, comb, lcm
from random import Random
import sympy as sy

WEIGHTS = (235435,65117,13213,7382,42186,13764,289880,8336,308888,
           96416,85680,22608,5952,5952,5952,5952,95232,41664,
           83328,142848,59520,654720,89280)
DEN = 47625000

def orbits(n, reverse=True, legal=True):
    """Orbits modulo relabeling with optional reversal and triangle filter."""
    edges = list(combinations(range(n), 2))
    tris = [(edges.index((i,j)),edges.index((j,k)),edges.index((i,k)))
            for i,j,k in combinations(range(n),3)]
    maps = []
    for perm in permutations(range(n)):
        maps.append([(edges.index(tuple(sorted((perm[i],perm[j])))),
                      1 if perm[i]<perm[j] else -1) for i,j in edges])
    ids, reps = {}, []
    for w in product((-1,0,1), repeat=len(edges)):
        if w in ids or legal and any(w[i] and w[i]==w[j]==-w[k] for i,j,k in tris):
            continue
        for m in maps:
            for sign in ((1,-1) if reverse else (1,)):
                ids[tuple(w[k]*s*sign for k,s in m)] = len(reps)
        reps.append(w)
    return reps,ids

def extensions(reverse=True):
    four, fi = orbits(4, reverse)
    five, vi = orbits(5, reverse)
    oldfi = orbits(4)[1]
    assert len(fi)==549 and sum(WEIGHTS[i] for i in oldfi.values())==DEN
    rows = []
    for w in four:
        a = [[0]*len(five) for _ in range(9)]
        for v in product((-1,0,1),repeat=4):
            u = w[:3]+v[:1]+w[3:5]+v[1:2]+w[5:]+v[2:]
            if u in vi:
                j = vi[u]
                a[0][j] += 1
                for i,t in enumerate(v):
                    if t:
                        a[2*i+(1 if t==1 else 2)][j] += 1
        rows.extend(a)
    return four, five, sy.Matrix(rows), sy.Matrix([w*t for w in [WEIGHTS[oldfi[u]] for u in four] for t in [50]+[17]*8])

# CERTS. Zero-based orbits, exactly the order constructed above.
EXT = {0:101388650,1:66274650,2:48729600,4:4776450,24:1004400,36:160296000,
       42:337970625,44:193559200,46:66092100,62:3156300,78:3013200,99:24105600,
       105:12052800,109:5548500,111:56637900,118:67521600,129:190682850,130:34119900,
       131:21594600,132:46830150,133:22761000,134:99713450,140:12052800,166:537354000,
       170:125550000,173:30132000}
ADJ = {2:(360,0,-256,-104,0),3:(104,0,-104,0,0),5:(0,-9,9,0,0),7:(368,-136,0,-128,-104),
       8:(-88,56,0,0,32),9:(144,-144,0,0,48),11:(0,-32,-72,0,0),12:(0,-36,72,0,0),
       13:(0,0,0,0,156),14:(0,-40,0,0,0),16:(0,-48,0,0,48),17:(0,0,56,0,0),
       18:(156,0,-108,-120,0),19:(-184,0,0,0,240),20:(0,-48,0,0,92),
       21:(-36,0,48,0,0),22:(0,0,8,0,0)}
OUT = {0:(0,0,155,-103,0),1:(0,-127,89,0,-16),2:(147,65,-119,0,0),3:(0,0,0,9,0),
       4:(-4,0,0,0,14),6:(39,38,-2,0,-55),7:(0,0,-28,42,0),8:(194,-82,-59,-90,-170),
       9:(-14,-102,185,-81,0),10:(0,-24,0,9,22),11:(10,0,0,0,0),12:(176,21,0,-142,-95),
       13:(-33,122,0,24,0),14:(0,0,8,0,0),15:(0,-7,0,0,0),16:(0,43,0,0,104),
       17:(0,0,0,128,19),18:(0,0,8,29,0),19:(0,0,0,39,0),20:(0,0,-193,105,25),
       22:(0,105,-32,96,0),23:(22,0,-21,-17,0),24:(13,0,0,0,0),25:(0,85,-3,0,0),
       26:(-14,0,32,0,0),27:(0,0,0,15,0),28:(13,0,0,20,0),29:(5,0,0,0,0),30:(-21,0,0,0,0)}

def robustness():
    # Permit directed triangles and price their contribution orbit by orbit.
    f,_=orbits(4,False)
    edges=list(combinations(range(5),2))
    tris=[(edges.index((i,j)),edges.index((j,k)),edges.index((i,k)))
          for i,j,k in combinations(range(5),3)]
    g,idx=orbits(5,False,False)
    assert len(g)==582 and len(idx)==3**10
    vals=Counter()
    mult=Counter(idx.values())
    for i,w in enumerate(f):
        y=OUT.get(i,(0,)*5)
        for v in product((-1,0,1),repeat=4):
            u=w[:3]+v[:1]+w[3:5]+v[1:2]+w[5:]+v[2:]
            vals[idx[u]]+=y[0]+sum(y[j+1] for j,k in enumerate(v) if k==1)
    worst=Q(0)
    for j,w in enumerate(g):
        t=sum(1 for a,b,c in tris if w[a]!=0 and w[a]==w[b]==-w[c])
        assert 20*vals[j]+143*t*mult[j]>=0
        if t:worst=max(worst,Q(-vals[j],t*mult[j]))
    assert worst==Q(143,20)
    print('all 582 orbits, triangle coefficient',20*worst)

def five_checks():
    for rev,cert,val in [(True,ADJ,-29030784),(False,OUT,-10520937)]:
        f,g,A,b = extensions(rev)
        assert (len(f),len(g))==((23,184) if rev else (32,317))
        if rev:
            z = sy.Matrix([EXT.get(i,0) for i in range(len(g))])
            assert min(z)>=0 and (A*z)[::9]==(162*b)[::9]
            # Check every labeled marginal directly, without symmetry reduction.
            _,idx = orbits(5)
            m,pairs = Counter(),Counter()
            for u,i in idx.items():
                pairs[u[0],u[1],u[4],u[9]] += EXT.get(i,0)
                m[u[:3]+u[4:6]+u[7:8]] += EXT.get(i,0)
            assert sum(m.values())==8100*DEN and len(m)==549
            fi=orbits(4)[1]
            assert all(m[w]==8100*WEIGHTS[i] for w,i in fi.items())
            # Verify the fourth-site degree hypotheses and cubic data.
            marg=Counter()
            for w,i in fi.items():
                marg[w[0],w[1],w[3],w[2]]+=WEIGHTS[i]
            for (i,j,k,s),c in marg.items():
                assert 50*c==(17 if s else 16)*sum(marg[i,j,k,t] for t in (-1,0,1))
            for i,j,k,s in product((-1,0,1),repeat=4):
                triple=sum(marg[i,j,k,t] for t in (-1,0,1))
                assert pairs[i,j,k,s]==162*(17 if s else 16)*triple
            y,z0=[Q(sum(marg[0,s,s,t] for t in (-1,0,1)),DEN) for s in (1,0)]
            assert (y,z0,3*y-z0)==(Q(3471,317500),Q(527,15875),-Q(1,2500))
        mult=[]
        for i in range(len(f)):
            row=cert.get(i,(0,)*5)
            mult.extend([row[0]]+[c for x in row[1:] for c in (x,x if rev else 0)])
        y=sy.Matrix(mult)
        residual=y.T*A
        assert min(residual)==0 and y.dot(b)==val
        assert list(residual).count(0)==(65 if rev else 13)
        print('five-site', A.shape,'dual product',val,'tight columns',list(residual).count(0))

TRAPS = {16:(1,2,3,5,7,10),17:(1,2,3,4,8,10),19:(1,2,5,6,7,9,15),
         20:(1,2,3,5,8,11,13),22:(1,3,4,7,8,9,16,17),24:(1,2,3,6,8,9,11,17,19)}

def cayley(n,steps):
    return [frozenset((j+k)%n for k in steps) for j in range(n)]

def graph_data(G):
    n=len(G)
    d=len(G[0])
    assert all(len(U)==d and i not in U and all(i not in G[j] for j in U) for i,U in enumerate(G))
    I=[frozenset(j for j,U in enumerate(G) if i in U) for i in range(n)]
    r=[sum(len(G[u]&I[j]) for u in G[j]) for j in range(n)]
    return n,d,I,r

def parameters(n,d,r,weak):
    a=Q(d,n)
    assert 3*d>n
    f=(a-Q(1,3))**6/51200 if weak else (3*a-1)**2
    H=f/(a-Q(1,3)) if weak else 3*a-1
    T=Q(sum(r),n**3)
    return n*H,d*n*H-n*n*T,2*T-f

def cut(G,R,S):
    return sum(len(G[i]&S) for i in R)

def best_s(I,R,p,paid=False):
    fees={i:len(row&R) for i,row in enumerate(I) if i not in R}
    S=frozenset(i for i,t in fees.items() if t<p)
    cost=sum(fees[i] for i in S)
    if paid and not cost:
        cand=[i for i,t in fees.items() if t]
        if not cand: return None
        j=min(cand,key=fees.get)
        S=S|{j}
        cost=fees[j]
    return len(S)*p-cost,S,cost

def masks(T):
    return sum(1<<i for i in T)

def labels(x,n):
    return frozenset(i for i in range(n) if x>>i&1)

def transitive(G):
    """All exits up to translation. Scores in n^2 units, weak score encoded (free count, -fee)."""
    n,d,I,r=graph_data(G)
    assert G==cayley(n,G[0])
    p,b,_=parameters(n,d,r,False)
    w,bw,_=parameters(n,d,r,True)
    assert p.denominator==1 and 0<w<1/Q(n)
    p=int(p)
    rows=[masks(U) for U in G]
    copies=set(rows)
    full=(1<<n)-1
    best={}
    # Bit k of level[h] means k has at least h predecessors in the exit.
    for tail in combinations(range(1,n),d-1):
        R=1
        level=[full]+[0]*d
        for j,v in enumerate((0,)+tail):
            R|=1<<v
            t=rows[v]
            for i in range(j+1,0,-1):
                level[i]|=level[i-1]&t
        avail=full^R
        z=(avail&~level[1]).bit_count()
        sh=sum((avail&~level[i]).bit_count() for i in range(1,p+1))
        m=next(i for i in range(1,d+1) if avail&level[i]&~(level[i+1] if i<d else 0))
        # If no positive fee < p, buying the cheapest one is necessary for a paid type.
        scores=(sh,sh+min(0,p-m),z,(1-m,z+1))
        for k,v in enumerate(scores):
            for cls in (('all',) if R in copies else ('all','new')):
                key=(cls,k)
                if key not in best or best[key][0]<v:
                    best[key]=[v,R,1]
                elif best[key][0]==v:
                    best[key][2]+=1
    ans={}
    for (cls,k),(score,R,num) in best.items():
        U=labels(R,n)
        price=p if k<2 else w
        if k==2:score=score*w
        if k==3:score=score[0]-1+score[1]*w
        val,S,cost=best_s(I,U,price,k%2)
        assert val==score and cut(G,U,S)==cost
        assert cls!='new' or U not in G
        cnt=Counter(i for j in range(n) for i in {(s+j)%n for s in S})
        assert all(cnt[i]==len(S) for i in range(n))
        ans[cls,k]=(val-(b if k<2 else bw),tuple(sorted(U)),tuple(sorted(S)),cost,num)
    return ans

def leading(n,steps):
    """Maximize the imaginary part of the circulant eigenvalue, with certified ties."""
    x=sy.Symbol('x')
    f=sy.Poly(sy.minimal_polynomial(2*sy.cos(2*sy.pi/n),x),x,domain=sy.QQ)
    # sin(t theta)/sin(theta) for theta=2 pi/n.
    u=[sy.Poly(0,x,domain=sy.QQ),sy.Poly(1,x,domain=sy.QQ)]
    for j in range(2,n):
        u.append((u[-1]*x-u[-2]).rem(f))
    polys=[sum((u[k*j%n] for j in steps),u[0]).rem(f) for k in range(n)]
    (lo,hi),_=f.intervals(eps=sy.Rational(1,10**20))[-1]
    def interval(g):
        a=b=0
        for c in g.all_coeffs():
            t=[a*lo,a*hi,b*lo,b*hi]
            a,b=min(t)+c,max(t)+c
        return a,b
    pairs=[interval(g) for g in polys]
    p=max(range(n),key=lambda k:pairs[k][0])
    assert all(g==polys[p] or b<pairs[p][0] for g,(a,b) in zip(polys,pairs))
    return [k for k,g in enumerate(polys) if g==polys[p]]

def phases(G,k):
    n=len(G)
    d=len(G[0])
    order=sorted(range(n),key=lambda x:k*x%n)
    for t in range(1 if gcd(k,n)==1 else n):
        seq=order[t:]+order[:t]
        R=frozenset(seq[:d])
        if R in G: continue
        fees=[sum(v in G[x] for x in R) for v in seq]
        for i in range(d,n):
            c=0
            for j in range(i+1,n+1):
                c+=fees[j-1]
                if c: yield R,frozenset(seq[i:j]),c

def phase_test(G,ks):
    n,d,I,r=graph_data(G)
    tests=[parameters(n,d,r,t) for t in (False,True)]
    result=[None,None]
    for k in ks:
        for R,S,c in phases(G,k):
            for j,(p,b,_) in enumerate(tests):
                v=p*len(S)-c-b
                if not result[j] or v>result[j][0]:
                    assert R not in G and cut(G,R,S)==c and not R&S
                    result[j]=(v,k,sorted(R),sorted(S),c)
    return result

def block_graph(sizes,deg,links):
    off=[sum(sizes[:i]) for i in range(len(sizes))]
    blocks=[frozenset(range(o,o+m)) for o,m in zip(off,sizes)]
    rows=[]
    for k,(o,m,r) in enumerate(zip(off,sizes,deg)):
        assert 0<=2*r<m
        ext=frozenset().union(*(blocks[h] for h in links[k]))
        rows.extend(ext|{o+(i+j)%m for j in range(1,r+1)} for i in range(m))
    return rows

def alternating(L,S,d):
    return block_graph([L,S,L,S],[d-S,d-L]*2,[[1],[2],[3],[0]])

def balance(G):
    n,d,I,r=graph_data(G)
    F=[frozenset(range(n))-I[i]-G[i]-{i} for i in range(n)]
    def twice(U):
        return sum(len(F[i]&U) for i in U)
    b=[3*twice(I[i])-twice(F[i]) for i in range(n)]
    assert sum(b)==2*sum(r)-n*(1+3*d-n)*(2+3*d-n)
    return b

def block_menu(L,S,d):
    G=alternating(L,S,d)
    sizes=[L,S,L,S]
    start=[0,L,L+S,2*L+S]
    opts={}
    for i,m in enumerate(sizes):
        for u in range(m+1):
            P=frozenset(range(start[i],start[i]+u))
            sets=[frozenset(range(start[i]+m-v,start[i]+m)) for v in range(m-u+1)]
            opts[i,u]=[(v,cut(G,P,V),V) for v,V in enumerate(sets)]
    for z in product(*(range(m+1) for m in sizes[:3])):
        if not 0<=d-sum(z)<=S:continue
        u=z+(d-sum(z),)
        R=frozenset(j for i,k in enumerate(u) for j in range(start[i],start[i]+k))
        yield R,[[(v,fee+u[i-1]*v,V) for v,fee,V in opts[i,U]] for i,U in enumerate(u)]

def two_prices(L,S,d,weak):
    G=alternating(L,S,d)
    n,d,I,r=graph_data(G)
    p,b,defect=parameters(n,d,r,weak)
    P=n*p
    menus=list(block_menu(L,S,d))
    def best(x):
        l,s=x/(2*L),(P-x)/(2*S)
        den=lcm(l.denominator,s.denominator)
        co=list(map(int,[den*l,den*s]*2))
        ans=None
        for R,options in menus:
            sel=[max(t,key=lambda pair:cost*pair[0]-den*pair[1]) for cost,t in zip(co,options)]
            val=sum(c*v-den*e for c,(v,e,_) in zip(co,sel))
            if ans is None or val>ans[0]:ans=val,R,sel
        val,R,sel=ans
        E=frozenset().union(*(V for v,c,V in sel))
        sl=Q(sel[0][0]+sel[2][0],2*L)
        ss=Q(sel[1][0]+sel[3][0],2*S)
        c=cut(G,R,E)
        assert c==sum(t[1] for t in sel) and sl*x+ss*(P-x)-c==Q(val,den)
        return sl-ss,ss*P-c,(R,E,c,sl,ss)
    # Convex upper envelope. Intersect opposing active lines until certified.
    a,z=best(Q(0)),best(P)
    if a[0]>=0:x,mix=Q(0),[(Q(1),a)]
    elif z[0]<=0:x,mix=P,[(Q(1),z)]
    else:
        while True:
            x=(z[1]-a[1])/(a[0]-z[0])
            v=best(x)
            assert 0<=x<=P
            if v[0]*x+v[1]==a[0]*x+a[1]:
                t=z[0]/(z[0]-a[0])
                mix=[(t,a),(1-t,z)]
                break
            assert v[0]*x+v[1]>a[0]*x+a[1]
            if v[0]==0:
                mix=[(Q(1),v)]
                break
            if v[0]<0:a=v
            else:z=v
    dual=best(x)
    y=dual[0]*x+dual[1]
    cov=[sum(t*w[2][i] for t,w in mix) for i in (3,4)]
    fee=sum(t*w[2][2] for t,w in mix)
    assert P*min(cov)-fee==y and sum(t for t,w in mix)==1
    return x/(2*L),(P-x)/(2*S),y-b,[(t,len(R),len(E),c,l,s,R in G,sorted(R),sorted(E))
                                  for t,(_,_,(R,E,c,l,s)) in mix]

def swap(G,weak):
    n,d,I,r=graph_data(G)
    p,b,_=parameters(n,d,r,weak)
    ans=[]
    for i in G[0]:
        for j in set(range(n))-G[0]:
            R=G[0]-{i}|{j}
            if R in G:continue
            v,E,c=best_s(I,R,p,True)
            assert c==cut(G,R,E)>0
            ans.append((v-b,i,j,sorted(E),c))
    return max(ans)

def game_checks():
    results=[(5,5,4,2,2),(5,5,5,2,3),(6,6,5,2,2),
             (7,6,7,2,3),(5,5,5,2,3),(4,4,3,3,3)]
    for (n,s), (full,phase,one,free,paid) in zip(TRAPS.items(),results):
        G=cayley(n,s)
        ks=leading(n,s)
        v=transitive(G)
        u,w=phase_test(G,ks)
        _,d,I,r=graph_data(G)
        p,b,defect=parameters(n,d,r,True)
        assert defect>0 and parameters(n,d,r,False)[2]>0
        for k in ks:
            if gcd(k,n)==1:
                for R,S,c in phases(G,k):
                    rotated={(k*j)%n for j in S}
                    assert c==sum(len({(i+k*h)%n for i in range(d)} & rotated) for h in s)
        assert all(v[key][0]==full for key in (('all',0),('new',1),('all',1)))
        assert v['all',2][0]==p*free-b
        assert v['new',3][0]==v['all',3][0]==p*paid-1-b
        assert u[0]==phase and w[0]>0 and swap(G,False)[0]==one and swap(G,True)[0]>0
        print(n,'leading',ks,'phase',u,'full paid',v['new',1],'one swap',one)
    # A phase failure with a specified within-fiber order and an explicit repair.
    G=cayley(44,list(range(1,44,4))+[8,16,24,32])
    assert leading(44,G[0])==[11]
    assert phase_test(G,range(1,44))[0][0]==-1
    _,d,I,r=graph_data(G)
    R=frozenset(range(1,44,4))|{0,8,16,32}
    E=frozenset(range(3,44,4))|{8*j%44 for j in (7,9,10)}
    assert R not in G and len(R)==d and not R&E and cut(G,R,E)==1
    assert len(E)-1-parameters(44,d,r,False)[1]==1
    for p in (7,11,19):
        G=cayley(p,{i*i%p for i in range(1,p)})
        v=transitive(G)
        assert v['all',0][0]==v['new',1][0]==(p-1)//2
        print('quadratic residues',p,'sharp',v['all',0][0])
    for args,expected in [((12,11,16),Q(1734,437)),((16,13,20),Q(78687,7685))]:
        l,s,v,mix=two_prices(*args,False)
        assert v==expected and all(t[3]>0 for t in mix)
        L,S,d=args
        G=alternating(*args)
        assert len(set(graph_data(G)[3]))==2
        # Move the last exit of the partial cell forward one step.
        charge=0
        for t,_,_,fee,_,_,_,R,E in mix:
            U=frozenset(R)
            j=next(i for i in range(len(G)) if G[i]==U)
            m=(L,S)[(j%(L+S))>=L]
            o=j-(m-1)
            assert o in (0,L,L+S,2*L+S)
            i=o+d-(L+S-m)-1
            U=U-{i}|{i+1}
            assert U not in G and not U.intersection(E) and len(U)==d
            c=cut(G,U,frozenset(E))
            assert 0<c<=fee+1
            charge+=t*(c-fee)
        assert charge==1 and v>charge
        print('alternating',args,'prices',l,s,'sharp',v,'paid new lower',v-charge)
        print('weak full',two_prices(*args,True)[:3])

def sparse():
    G=cayley(11,range(1,6))+[frozenset(range(5))]*3
    n,d,I,r=graph_data(G)
    assert len(set(map(len,I)))>1
    # Price vectors sum to n^2 H. The first two are full, last is paid/new.
    data=[([4,3,4,3,4,3,2,0,0,2,3,0,0,0],
           [(3,[3,4]),(1,[9,10]),(1,[5,6,8]),(2,[5,6,7,12]),
            (1,[7,8,9,10]),(1,[8,9,10,12]),(3,[0,1,2,11,13])]),
          ([1]*6+[0,0,0,1,0,0,0,0],
           [(1,[0]),(1,[1]),(1,[2,11,12]),(1,[3,11,12]),
            (1,[5,6,8]),(1,[7,9,10]),(1,[4,11,12,13])]),
          ([2,2,2,2,2,1,0,0,2,0,1,0,0,0],
           [(1,[5,6,7,8,9]),(1,[2,4,11]),(1,[1,3,12,13]),(1,[0,10])])]
    for k,(q,mix) in enumerate(data):
        p,b,_=parameters(n,d,r,k==1)
        w=[p*n*t/sum(q) for t in q]
        den=sum(t for t,E in mix)
        upper=None
        fees={}
        for U in combinations(range(n),d):
            R=frozenset(U)
            if k==2 and R in G:continue
            rates={i:w[i]-len(I[i]&R) for i in range(n) if i not in R}
            E=frozenset(i for i,t in rates.items() if t>0)
            val=sum(rates[i] for i in E)
            if k==2 and not cut(G,R,E):
                val+=max(t for i,t in rates.items() if I[i]&R)
            if upper is None or val>upper:upper=val
            for j,(t,V) in enumerate(mix):
                if R.intersection(V):continue
                c=cut(G,R,frozenset(V))
                if k!=2 or c:fees[j]=min(c,fees.get(j,c))
        lower=(p*n*min(sum(t for t,V in mix if i in V) for i in range(n))
               -sum(t*fees[j] for j,(t,V) in enumerate(mix)))/den
        assert lower==upper
        print('sparse',k,'earnings, gain',upper,upper-b)
    # Independent source vertices have no entering path.
    assert all(balance(G)[i]<0 and not I[i] for i in (11,12,13))

def flows(G,radius):
    # Integer network with source -1 and sink -2. The BFS residual cut
    # independently checks maximality, with original balances re-summed.
    b=balance(G)
    n=len(G)
    cap={}
    for i,t in enumerate(b):
        if t>0:
            cap[-1,i]=t
            dest=set(G[i])
            if radius==2:dest.update(j for k in G[i] for j in G[k])
            for j in dest:
                if b[j]<0:cap[i,j]=sum(map(abs,b))+1
        if t<0:cap[i,-2]=-t
    res=defaultdict(int,cap)
    nbr=defaultdict(set)
    for i,j in cap:nbr[i].add(j);nbr[j].add(i)
    total=0
    while True:
        q=[-1]
        parent={-1:None}
        for i in q:
            for j in nbr[i]:
                if res[i,j]>0 and j not in parent:q.append(j);parent[j]=i
        if -2 not in parent:break
        path=[]
        j=-2
        while j!=-1:
            i=parent[j];path.append((i,j));j=i
        c=min(res[e] for e in path)
        total+=c
        for i,j in path:res[i,j]-=c;res[j,i]+=c
    assert total==sum(c for (i,j),c in cap.items() if i in parent and j not in parent)
    net=Counter()
    for (i,j),c in cap.items():
        f=c-res[i,j]
        assert 0<=f<=c
        net[i]-=f;net[j]+=f
    assert net[-1]==-total and net[-2]==total and not any(net[j] for j in range(n))
    return sum(max(0,-x) for x in b)-total

def transport_checks():
    L,S,d=sy.symbols('L S d')
    f=L-1-2*(d-S)
    j=S-1-2*(d-L)
    assert sy.expand(S*j-L*f-(L-S)*(2*d+1-L-S))==0
    assert sy.expand(j-(d-L)-1-(L-S-2)+(3*d-2*(L+S)))==0
    count=0
    for L in range(2,22):
        for S in range(1,L):
            n=2*(L+S)
            for d in range(max(L,(n+2)//3),S+(L-1)//2+1):
                G=alternating(L,S,d)
                f=L-1-2*(d-S);j=S-1-2*(d-L)
                B=3*(S*j-L*f)
                z=max(0,j-(d-L)-1)
                D=B+z*(z+1)
                assert balance(G)==([B]*L+[-D]*S)*2
                assert 0<S*D<=L*B and 2*d*D<=3*L*B
                assert flows(G,1)==0
                count+=1
    print('alternating flows',count)
    for d in (18,20,25,40,67):
        n=3*d-1
        G=cayley(n,range(1,d+1))
        i=d+2
        G[0]=G[0]-{1}|{i+1}
        G[i]=G[i]-{i+1}|{1}
        b=balance(G)
        I=graph_data(G)[2]
        assert all(len(E)==d for E in I)
        assert b[0]==-2*(d-5) and sum(max(0,b[u]) for u in I[0])==24
        assert sum(b)==6*d+30 and sum(max(0,t) for t in b)==14*d-16
        one,two=flows(G,1),flows(G,2)
        assert one>=2*(d-5)-24 and not two
        print('switch',n,'shortages',one,two)

def soft_test():
    # Nonuniform, genuinely soft example. Six sources with no incoming
    # external arc. Split source weights without changing anyone's exits.
    m=17
    G=cayley(m,range(1,9))+[frozenset(range(8))]*6
    n=len(G)
    x=[sy.Rational(i,230) for i in [10]*m+[8,9,10,10,11,12]]
    X=sy.diag(*x)
    C=sy.Matrix(n,n,lambda i,j:sy.Rational(49,50) if j in G[i] else 0)
    J=sy.ones(n,n)
    F=J-C-C.T
    v=sy.Matrix(x)
    a=(C*v)[0]
    assert C*v==a*sy.ones(n,1) and sy.Rational(1,3)<a<sy.Rational(3,8) and min(F)>=0
    B=3*C.T*X*F*X*C-F*X*F*X*F
    T=((C*X)**3).trace()
    D=2*T-(3*a-1)**2
    assert (X*B).trace()==D>0 and B[m,m]<0 and not any(C[:,m])
    g=F*v
    var=sum(x[i]*(g[i]-1+2*a)**2 for i in range(n))
    M=C*X*C.T+C.T*X*C
    assert 3*(X*F*X*M).trace()-2*((F*X)**3).trace()+3*var==2*D
    print('soft',a,'D',D,'source balance',B[m,m])

def quantiles():
    rng=Random(55031)
    for G in [cayley(11,(1,2,3,5)),cayley(9,(1,2,3,4))+[frozenset(range(4))]*2]:
        n,d,I,r=graph_data(G)
        a=Q(d,n)
        rows=[frozenset(R) for R in combinations(range(n),d)]
        for weak in (False,True):
            p,b,_=parameters(n,d,r,weak)
            H=p/n
            q0=[rng.randrange(1,50) for _ in G]
            q=[Q(t,sum(q0)) for t in q0]
            def mass(E):return sum(q[i] for i in E)
            def earning(U):return sum(max(0,n*p*q[i]-len(t&U)) for i,t in enumerate(I) if i not in U)
            top=max(map(earning,rows))
            delta=(top-b)/(n*p)
            assert delta>=Q(1,n)
            def fee(E):
                return sum(sorted(len(t&E) for i,t in enumerate(G) if i not in E)[:d])
            byS=max(n*p*mass(E)-fee(E) for k in range(n-d+1)
                    for E in map(frozenset,combinations(range(n),k)))
            assert byS==top
            cap=(1/H+4)/(1-a)
            assert sum(max(0,t-cap/n) for t in q)<=delta/(1-a)
            res=[mass(I[j])-Q(r[j],n*n)/H-b/(n*p) for j in range(n)]
            assert sum(res)==0 and max(res)<=delta
            assert sum(q[i]*res[i] for i in range(n))>=-(cap+1/(1-a))*delta
            for j in range(n):
                F=set(range(n))-G[j]-I[j]-{j}
                for B in [set(),set(sorted(F,key=lambda i:-q[i])[:2])]:
                    E=I[j]|{j}|B
                    old=cut(G,G[j],E)
                    hi=sorted((len(G[i]&E) for i in G[j]),reverse=True)
                    lo=sorted(len(G[i]&E) for i in F-B)
                    gain=sum(max(0,h-l) for h,l in zip(hi,lo))
                    assert old-fee(E)==gain
                    assert mass(E)*n*p-old+gain<=top
    # A finite instance of the exchange ball estimate.
    for n,k in [(10240,10),(20480,18),(50000,40)]:
        d=n//3+1
        assert 2*n*sum(comb(n,i)**2 for i in range(k//2+1))<comb(d-1,k)*comb(n-d-1,k)
    print('dual quantiles and swaps OK')

def spectral_checks():
    # Directly verify the Fourier compression on a nonregular block.
    G=cayley(7,(1,2,3))+[frozenset((1,3,4))]
    t=len(G)
    m=4
    B=block_graph([t]*m,[0]*m,[[(i+1)%m] for i in range(m)])
    B=[row|{i//t*t+j for j in G[i%t]} for i,row in enumerate(B)]
    C=[frozenset({i//(m*t)*m*t+j for j in B[i%(m*t)]}|
                 {((i//(m*t)+1)%4)*m*t+j for j in range(m*t)}) for i in range(4*m*t)]
    n,d,I,r=graph_data(C)
    assert Q(sum(r),n**3)==Q(sum(graph_data(G)[3]),t**3)/(4*m)**2
    z=[sy.Integer(i+1)+sy.I*(2*i-1) for i in range(t)]
    J=graph_data(G)[2]
    v=[sy.I**(i//(m*t))*z[i%t] for i in range(n)]
    for i in range(n):
        j=i%t
        rhs=sum(z)/t-sy.I*(sum(z[k] for k in G[j])-sum(z[k] for k in J[j]))/(2*t*m)
        lhs=-sy.I*(sum(v[k] for k in C[i])-sum(v[k] for k in I[i]))/(2*t*m)
        assert sy.expand(lhs-sy.I**(i//(m*t))*rhs)==0
    # In the asymptotic proof m is much larger than t.
    for t in (24,48,184,2048):
        m=102*t+1
        e=Q(1,2*m)
        assert 2*e**2/(1-e)+(e/(1-e))**2 < Q(1,2*m*t)/(1+e)
    # Each of 24 target groups suffers a different column loss.
    for g in (24,101):
        deg=Counter()
        for i in range(24*g):
            for j in range(24):
                for k in range(j):
                    deg[j,(i+k)%g]+=1
        assert all(deg[j,h]==24*j for j in range(24) for h in range(g))
    print('Fourier compression and phase separation OK')

def all_cutoffs():
    # Exact coefficient of insertion, including walks with repeated labels.
    G=cayley(8,(1,2,3))
    n,d,I,r=graph_data(G)
    A=sy.Matrix(n,n,lambda i,j:int(j in G[i]))
    a=sy.Rational(d,n)
    R,E=frozenset((0,1,3)),frozenset((5,7))
    assert R not in G and cut(G,R,E)==1
    u=sy.Matrix([int(i in R) for i in range(n)])
    v=sy.Matrix([int(i in E) for i in range(n)])
    Z=A.row_join(v).col_join(u.T.row_join(sy.zeros(1,1)))
    M0=Z*sy.diag(*([sy.Rational(1,n)]*n+[0]))
    M1=Z*sy.diag(*([-sy.Rational(1,n)]*n+[1]))
    for q in range(3,8):
        c=(5*q-2)//2
        y=sy.Symbol('y')
        f=sy.Rational(6,q*5**(q-1))*((y-sy.Rational(1,q))/4)**c
        H=f.diff(y).subs(y,a)/6
        if q==3:assert sy.expand(f-(y-sy.Rational(1,3))**6/51200)==0
        W=sum(((A**l)/n**(l-1) for l in range(1,q-1)),sy.zeros(n,n))
        trace=sum(((A/n)**l).trace() for l in range(3,q+1))
        cost=(u.T*W*v)[0]/n**2
        assert sum((M0**(l-1)*M1).trace() for l in range(3,q+1))==cost-trace
        assert (A*W*A).trace()/n**3==trace and max(W)<2
        # An actual enlargement with a translation orbit of inserted rows.
        eps=sy.Rational(1,1000)
        U=sy.Matrix(n,n,lambda i,j:int((j-i)%n in R))
        V=sy.Matrix(n,n,lambda i,j:int((j-i)%n in E))
        B=A.row_join((1-2*eps)*V.T).col_join(
            ((1-2*eps)*U+2*eps*sy.ones(n,n)).row_join(sy.zeros(n,n)))
        X=sy.diag(*([(1-eps)/n]*n+[eps/n]*n))
        sc=min(B*X*sy.ones(2*n,1))
        def obj(M,x):
            return sum(sy.Rational(6,l)*(M**l).trace() for l in range(3,q+1))-f.subs(y,x)
        gain=H*(sy.Rational(len(E),n)-a)+trace-cost
        assert obj(B*X,sc)<=obj(A/n,a)-6*eps*gain+20*q*q*eps**2
    print('cutoffs 3 through 7 OK')

if __name__=='__main__':
    five_checks()
    robustness()
    quantiles()
    spectral_checks()
    game_checks()
    sparse()
    transport_checks()
    soft_test()
    all_cutoffs()
    print('PASS')
