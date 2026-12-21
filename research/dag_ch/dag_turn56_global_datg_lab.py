"""Turn 56. Independent exact certificates and adverse tests. No prior files required."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from random import Random
import sympy as sy

def orbits(n):
    pairs=list(combinations(range(n),2))
    tris=[tuple(pairs.index(p) for p in ((i,j),(j,k),(i,k))) for i,j,k in combinations(range(n),3)]
    maps=[[(pairs.index(tuple(sorted((p[i],p[j])))),1 if p[i]<p[j] else -1) for i,j in pairs]
          for p in permutations(range(n))]
    reps,ids=[],{}
    for w in product((-1,0,1),repeat=len(pairs)):
        if w in ids or any(w[i] and w[i]==w[j]==-w[k] for i,j,k in tris):
            continue
        for f in maps:ids[tuple(w[i]*s for i,s in f)]=len(reps)
        reps.append(w)
    return reps,ids

# C(a)=Y-aX. Each column variable is probability per labeled pattern.
def system():
    four,_=orbits(4)
    five,ids=orbits(5)
    assert (len(four),len(five))==(32,317)
    X,Y=sy.zeros(128,317),sy.zeros(128,317)
    for i,w in enumerate(four):
        for v in product((-1,0,1),repeat=4):
            u=w[:3]+v[:1]+w[3:5]+v[1:2]+w[5:]+v[2:]
            if u not in ids:continue
            for j,t in enumerate(v):
                X[4*i+j,ids[u]]+=1
                Y[4*i+j,ids[u]]+=int(t==1)
    return X,Y,five,Counter(ids.values())

ROWS=[3,4,5,6,8,9,10,11,12,14,15,16,18,19,20,22,26,27,28,29,31,32,33,34,35,36,37,38,
      39,40,41,42,43,44,45,46,48,49,50,51,53,54,55,56,58,59,61,62,64,65,66,68,69,71,
      72,73,74,75,76,77,80,81,82,83,84,85,87,88,89,90,91,92,93,94,95,96,97,98,99,100,
      101,102,104,105,108,109,110,112,113,114,116,117,120,124]
COLS=[0,1,2,3,4,9,25,32,33,34,37,38,39,40,41,43,45,46,49,50,54,56,57,59,67,69,73,74,81,
      89,92,109,114,117,137,138,139,142,143,144,146,149,150,154,155,157,158,159,161,162,
      175,178,179,182,190,191,192,193,194,196,198,204,213,221,225,230,232,234,237,250,
      251,253,256,269,270,273,275,276,277,283,284,285,288,289,292,294,303,304,306,308,
      313,314,315,316]
POLY=[21484513111176,-143121713643724,426861805861404,-729813744820424,728129600675544,
      -278953431303557,-352171950927198,754105068516225,-766820154351984,535807818626324,
      -280708447316640,113944594538833,-36277092349361,9063388354444,-1761074793846,
      261033820368,-28531928760,2168061720,-102267520,2254336]

def boundary():
    X,Y,five,count=system()
    x=sy.Symbol('x')
    F=sy.Poly.from_list(POLY,gens=x)
    assert F.is_irreducible
    l,h=sy.Rational(361079345,10**9),sy.Rational(361079346,10**9)
    assert F.count_roots(l,h)==1
    (l,h),_=F.intervals(eps=sy.Rational(1,10**60),inf=l,sup=h)[0]
    B=Y.extract(ROWS,COLS)
    E=X.extract(ROWS,COLS)
    V=(B+E).inv(method='DM')
    # Polynomial resolvent numerator at the pole, expanded at -1.
    D=sy.Poly(F.as_expr()*(x**3*(x-1)**2*(3*x-2)*(3*x-1)*(5*x-4)*
                        (4*x**4-9*x**3+14*x**2-2*x-4)),x)
    co=D.shift(-1).all_coeffs()[::-1]
    def numerator(M,N,r):
        v=M*r
        vals=[co[0]*v]
        for c in co[1:]:
            vals.append(M*(N*vals[-1])+c*v)
        assert N*vals[-1]==sy.zeros(94,1)
        return sy.Matrix.hstack(*vals)
    def residue(W):
        powers=[sy.Poly(1,x)]
        for i in range(1,W.cols):
            powers.append((powers[-1]*sy.Poly(x+1,x)).rem(F))
        return W*sy.Matrix([[p.nth(i) for i in range(19)] for p in powers])
    def signs(W):
        res=[]
        for row in W.tolist():
            a=b=0
            for c in reversed(row):
                a,b=min(a*l,a*h)+c,max(b*l,b*h)+c
            assert a>0 or b<0 or a==b==0
            res.append(1 if a>0 else -1 if b<0 else 0)
        return Counter(res)
    def pencil(U,V,Z):
        return (U+V)*Z.row_join(sy.zeros(Z.rows,1))-V*sy.zeros(Z.rows,1).row_join(Z)
    right=numerator(V,E,sy.ones(94,1))
    left=numerator(V.T,E.T,sy.Matrix([count[j] for j in COLS]))
    z=residue(right)
    dual=residue(pencil(Y[ROWS,:].T,X[ROWS,:].T,left))
    assert not any(residue(pencil(Y[:,COLS],X[:,COLS],right)))
    assert signs(z)==Counter({-1:83,0:11})
    assert signs(dual)==Counter({1:222,0:95})
    print('root',l,h)
    print('primal (before negation)',signs(z),'dual slack',signs(dual))
    e=next(i for i,w in enumerate(five) if sum(map(abs,w))==1)
    assert e==310 and signs(dual[e,:])==Counter({1:1})


TRAPS={16:(1,2,3,5,7,10),17:(1,2,3,4,8,10),19:(1,2,5,6,7,9,15),
       20:(1,2,3,5,8,11,13),22:(1,3,4,7,8,9,16,17),24:(1,2,3,6,8,9,11,17,19)}
def cayley(n,P):
    return [frozenset((j+t)%n for t in P) for j in range(n)]
def incoming(G):
    return [frozenset(j for j,row in enumerate(G) if i in row) for i in range(len(G))]
def cut(G,R,S):
    return sum(len(G[i]&S) for i in R)
def rooted(G):
    I=incoming(G)
    return [cut(G,R,I[i]) for i,R in enumerate(G)]
def inter(n,d,R,S):
    def cost(j):return sum((i+j)%n in S for i in R)
    v=sorted(min((cost(j),j),(cost(n-j),n-j)) for j in range(1,(n+1)//2))[:d]
    return sum(x for x,_ in v),tuple(h for _,h in v)
def find_blocks(n,P):
    G=cayley(n,P); I=incoming(G);t=rooted(G)[0];d=len(P)
    best=[None]*3
    for i in P:
        for j in set(range(n))-set(P):
            R=G[0]-{i}|{j}
            if R in G:continue
            for l in I[0]:
                for k in set(range(n))-R-I[0]:
                    S=I[0]-{l}|{k}
                    if R&S:continue
                    c=cut(G,R,S)
                    J,B=inter(n,d,R,S)
                    b=sum((-x-y)%n in B for x in B for y in B)
                    z=(J,b,c,i,j,l,k,B)
                    conditions=[c==t,c>t and b>=t and J<t and 3*(J-t)**2>4*(c-t)*(b-t),c<t]
                    for m,ok in enumerate(conditions):
                        if ok and (not best[m] or z<best[m]):best[m]=z
    return t,best

def link_relax(G):
    n,d=len(G),len(G[0])
    I=incoming(G)
    assert all(i not in G[i] and not G[i]&I[i] and len(G[i])==d for i in range(n))
    N=[G[i]|I[i] for i in range(n)]
    F=[set(range(n))-{i}-N[i] for i in range(n)]
    fm=[sum(1<<i for i in u) for u in F]
    def eg(U):return sum(len(F[i]&U) for i in U)//2
    z=sum(eg(U) for U in F)//3
    v=sum((len(U)-d)**2 for U in I)//2
    truth=v+sum(eg(U) for U in I+G)-2*z
    assert 3*truth==2*sum(rooted(G))-n*(1+3*d-n)*(2+3*d-n)
    total=0
    for j,V in enumerate(N):
        L=sorted(V,key=lambda i:-len(F[i]&V))
        m=eg(I[j])+eg(G[j])
        def dfs(k,s,t,c):
            nonlocal m
            if c>=m:return
            if k==len(L):
                m=c
                return
            i=L[k]
            dfs(k+1,s|1<<i,t,c+(s&fm[i]).bit_count())
            dfs(k+1,s,t|1<<i,c+(t&fm[i]).bit_count())
        dfs(1,1<<L[0],0,0)
        total+=m
    return total+v-2*z,truth,z


def mutations(rounds):
    rng=Random(56)
    for n,d in [(13,4),(16,5),(19,6),(22,7),(25,8),(28,9),(31,10),(17,6)]:
        G=cayley(n,range(1,d+1));s=link_relax(G)[0];best=1000
        for it in range(rounds):
            i=rng.randrange(n)
            W=[j for j in range(n) if j!=i and i not in G[j] and j not in G[i]]
            if not W:continue
            j=rng.choice(W);u=rng.choice(sorted(G[i]))
            H=G[:];H[i]=G[i]-{u}|{j}
            t=link_relax(H)[0]
            assert t>=0
            best=min(t,best)
            if t<=s or rng.randrange(40)==0:G,s=H,t
            if it%200==199:G=cayley(n,range(1,d+1));s=link_relax(G)[0]
        print('link search',n,'minimum',best)

def matrix(G):
    return sy.Matrix(len(G),len(G),lambda i,j:int(j in G[i]))

def tensor(C,x):
    n=C.rows
    X=sy.diag(*x)
    G=sy.ones(n,n)-C-C.T
    assert min(C)>=0 and min(G)>=0 and sum(x)==1
    a=(C*sy.Matrix(x))[0]
    assert C*sy.Matrix(x)==a*sy.ones(n,1)
    D=2*((C*X)**3).trace()-(3*a-1)**2
    Z=((G*X)**3).trace()
    y=(G*X*C*X*C.T*X).trace()
    u=(G*X*C.T*X*C*X).trace()
    K=(C-C.T)/2
    L=(G*X*K.T*X*K*X).trace()
    g=1-2*a
    var=sum(x[i]*(v-g)**2 for i,v in enumerate(G*sy.Matrix(x)))
    assert y-u==var and 2*D==3*(y+u)-2*Z+3*var and D==3*y-Z
    assert 4*D==12*L-Z+3*g*(1-2*g)
    return a,D,Z,var

def alternating(L,S,d):
    G=[]
    n=2*(L+S)
    for m in [L,S,L,S]:
        o=len(G)
        l=L+S-m
        ext=set((o+m+j)%n for j in range(l))
        assert 0<=2*(d-l)<m
        G.extend(frozenset(ext|{o+(i+j)%m for j in range(1,d-l+1)}) for i in range(m))
    return G

def link_checks():
    for n,P in TRAPS.items():
        score,truth,z=link_relax(cayley(n,P))
        assert score>=0
        print('link',n,score,truth,z)
    for L,S,d in [(12,11,16),(16,13,20),(19,11,20),(10,8,12)]:
        G=alternating(L,S,d)
        n=len(G)
        f,j=L-1-2*(d-S),S-1-2*(d-L)
        u,z=L-S,max(0,j-(d-L)-1)
        total=2*u*(3*u*(2*d+1-L-S))-2*S*z*(z+1)
        I=incoming(G)
        F=[set(range(n))-G[i]-I[i]-{i} for i in range(n)]
        Z=sum(sum(len(F[j]&U) for j in U) for U in F)//6
        assert 3*(2*L*S*(f+j)-2*Z)==total>0
        assert 2*sum(rooted(G))-n*(3*d-n+1)*(3*d-n+2)==total
        if n<=46:
            D=tensor(matrix(G)+sy.eye(n)/2,[sy.Rational(1,n)]*n)[1]
            assert D*n**3==total
        print('alternating',L,S,d,total)
    for d in (18,20,29,40,60):
        n=3*d-1
        i=d+2
        G=cayley(n,range(1,d+1))
        G[0]=G[0]-{1}|{i+1}
        G[i]=G[i]-{i+1}|{1}
        I=incoming(G)
        N=[G[v]|I[v] for v in range(n)]
        F=[set(range(n))-N[v]-{v} for v in range(n)]
        z=sum(sum(len(F[j]&U) for j in U) for U in F)//6
        assert z==2*(d-5)
        credits=0
        for v in range(n):
            used=set()
            for j in (0,i):
                if {j,j+1}<=N[v]:
                    W=F[j]&F[j+1]&N[v]
                    if W:
                        tr={j,j+1,min(W)}
                        assert not used&tr
                        used.update(tr)
                        credits+=1
        assert credits==4*d-8 and credits-2*z==12
        assert 2*sum(rooted(G))-6*n==6*d+30
    # Soft source fixture and a weighted cut certificate.
    G=cayley(17,range(1,9))+[frozenset(range(8))]*6
    x=[sy.Rational(j,230) for j in [10]*17+[8,9,10,10,11,12]]
    a,D,Z,var=tensor(matrix(G)*sy.Rational(49,50),x)
    low=sy.Rational(8,23)*sy.Rational(49,50)**2*(sy.Rational(6,23)**2+sy.Rational(16,23)**2/100)
    assert 0<3*low+3*var-2*Z<=2*D
    print('source certificate for twice D',3*low+3*var-2*Z)
    # Evaluate the linear part of the link test on the pseudo-marginal.
    weights=(235435,65117,13213,7382,42186,13764,289880,8336,308888,96416,
             85680,22608,5952,5952,5952,5952,95232,41664,83328,142848,59520,654720,89280)
    four,ids=orbits(4)
    rev={w:ids[tuple(-x for x in w)] for w in ids}
    reps=sorted(set(min(i,rev[w]) for w,i in ids.items()))
    prob={w:Q(weights[reps.index(min(i,rev[w]))],47625000) for w,i in ids.items()}
    assert sum(prob.values())==1
    Z=sum(t for w,t in prob.items() if not(w[0] or w[1] or w[3]))
    mono=sum(t for w,t in prob.items() if w[0]==0 and w[1]==w[3]!=0)
    assert (Z,mono,3*mono-2*Z)==(Q(527,15875),Q(6942,317500),-Q(1,1250))
    print('pseudo link moment',mono,'required',2*Z/3)

def block_graph(G,H,R,S):
    n=len(G)
    return [V|{n+j for j in range(n) if (i-j)%n in S} for i,V in enumerate(G)]+[
        frozenset((i+j)%n for j in R)|{n+j for j in W} for i,W in enumerate(H)]

def block_checks():
    u,t,c,j,b=sy.symbols('u t c j b')
    T=(1-u)**3*t+3*u*(1-u)**2*c+3*u*u*(1-u)*j+u**3*b
    assert sy.expand(T-t-u*(3*(1-u)**2*(c-t)+3*u*(1-u)*(j-t)+u*u*(b-t)))==0
    for n,P in TRAPS.items():
        g=cayley(n,P)
        d=len(P)
        t0,sol=find_blocks(n,P)
        print('blocks',n,t0,sol[:2])
        for z,choice in enumerate(sol[:2]):
            J,B,C,i,h,l,k,steps=choice
            R=g[0]-{i}|{h}
            S=incoming(g)[0]-{l}|{k}
            assert R not in g and len(S)==d and not R&S and len(steps)==d
            H=cayley(n,steps)
            assert len(H[0])==d and all(v not in H[v] and not H[v]&W for v,W in enumerate(incoming(H)))
            if z:
                assert C>t0 and B>=t0 and J<t0 and 3*(J-t0)**2>4*(C-t0)*(B-t0)
                odds=Q(2*(C-t0),t0-J)
            else:
                assert C==t0 and J<t0
                odds=Q(t0-J,1+abs(B-t0))
            mass=odds/(1+odds)
            M=matrix(block_graph(g,H,R,S))
            assert max(M+M.T)<=1
            x=[sy.Rational(1-mass)/n]*n+[sy.Rational(mass)/n]*n
            assert M*sy.Matrix(x)==sy.ones(2*n,1)*sy.Rational(d,n)
            val=((M*sy.diag(*x))**3).trace()*n**2
            assert val==T.subs({u:mass,t:t0,c:C,j:J,b:B})<t0
    # C4 and a tight middle interval multiply every mixed trace by the same factor.
    A=cayley(16,TRAPS[16])
    u0=find_blocks(16,TRAPS[16])[1][1]
    J,B,C,i,h,l,k,W=u0
    R=A[0]-{i}|{h}
    S=incoming(A)[0]-{l}|{k}
    def substitute(outer,inner):
        n=len(inner)
        return [frozenset([v*n+j for v in row for j in range(n)]+[x*n+j for j in U])
                for x,row in enumerate(outer) for U in inner]
    D=block_graph(A,cayley(16,W),R,S)
    for r in (1,2):
        O=substitute(cayley(4,[1]),cayley(3*r+1,range(1,r+1)))
        E=substitute(O,D)
        for i in (0,16):
            assert E[i]==D[i]|{v*32+j for v in O[0] for j in range(32)}
            assert not any(O[v]&incoming(O)[0] for v in O[0])
    # Scalar symbolic identity at a^2=3a-1.
    a=sy.Symbol('a')
    assert sy.rem(a**3-(3*a-1)**2/2-a**3*(1-a/2),a*a-3*a+1,a)==0


def alternating_blocks():
    for L,S,d in [(12,11,16),(16,13,20)]:
        G=alternating(L,S,d)
        n=len(G)
        R=[set(r) for r in G]
        I=incoming(G)
        o=0
        for m in (L,S,L,S):
            r=d-(L+S-m)
            for j in range(m):
                v=o+j
                R[v].remove(o+(j+r)%m)
                R[v].add(o+(j+r+1)%m)
                I[v]=I[v]-{o+(j-r)%m}|{v}
            o+=m
        assert all(not(R[i]&I[i]) and R[i] not in G and len(R[i])==d for i in range(n))
        assert all(sum(i in row for row in I)==d for i in range(n))
        t=sum(rooted(G))
        c=sum(cut(G,U,V) for U,V in zip(R,I))
        j=sum(len(R[k]&I[i]) for i in range(n) for k in G[i])
        assert j==c<t
        A=matrix(G)
        M=A.row_join(matrix(I).T).col_join(matrix(R).row_join(A))
        assert max(M+M.T)==1 and (M**3).trace()==2*t+6*c
        print('balanced alternating',L,S,t,c,j)

def prof(G,q):
    n,d=len(G),len(G[0])
    A=matrix(G)
    terms=[((A/sy.Integer(n))**j).trace() for j in range(3,q+1)]
    W=sum((A**j/sy.Integer(n)**(j-1) for j in range(1,q-1)),sy.zeros(n,n))
    a=sy.Rational(d,n)
    E=a-sy.Rational(1,q)
    r=(5*q-2)//2
    f=sy.Rational(6,q*5**(q-1))*(E/4)**r
    return W,sum(terms),r*f/(6*E),sum(6*z/sy.Integer(j) for j,z in enumerate(terms,3))-f

def dual_tests():
    # General q, nonconstant in-degrees. Upper-set pressure and trimming.
    G=cayley(9,range(1,5))+[frozenset(range(4))]*2
    n,d=len(G),len(G[0])
    A=matrix(G)
    I=incoming(G)
    a=sy.Rational(d,n)
    pi=sy.Matrix([sy.Rational(j,66) for j in range(1,n+1)])
    def mass(V):return sum(pi[i] for i in V)
    for q in range(3,7):
        W,T,H,D=prof(G,q)
        t=(A*W*A/sy.Integer(n)**2).diagonal()
        assert sum(t)==n*T and max(W)<2
        cost=lambda R,S:sum(W[i,j] for i in R for j in S)/(n*n*H)
        b=a-T/H
        r=[mass(I[i])-t[i]/H-b for i in range(n)]
        assert sum(r)==0
        top=-1
        for V in combinations(range(n),d):
            E={j for j in range(n) if j not in V and pi[j]>cost(V,[j])}
            top=max(top,mass(E)-cost(V,E))
        delta=top-b
        assert max(r)<=delta
        for k in range(1,n//4+1):
            for B in map(set,combinations(range(n),k)):
                for j in range(n):
                    u=len(B&G[j])
                    add=set(sorted(set(range(n))-G[j]-B,key=lambda i:pi[i])[:u])
                    R=G[j]-B|add
                    S=(I[j]|B)-add
                    assert len(R)==d and not R&S and mass(add)<=sy.Rational(4*k,n)
                    assert cost(R,S)-t[j]/H<=2*k/(n*H)
                assert (1-a)*mass(B)<=delta+(2/H+4)*k/n
        bad={i for i in range(n) if r[i]<0}
        good=set(range(n))-bad
        if bad:
            eta=min(-r[i] for i in bad)
            assert len(bad)*eta<=n*delta
            assert mass(bad)<1
            for i in good:
                assert abs(mass(I[i]&good)/mass(good)-mass(I[i]))<=mass(bad)
            V=sorted(good)
            B=A.extract(V,V).T
            law=sy.Matrix([pi[i]/mass(good) for i in V])
            s=B*law
            if min(s)>0:
                M=B*sy.diag(*law)
                P=sy.diag(*(min(s)/z for z in s))
                assert P*B*law==sy.ones(len(V),1)*min(s)
                for j in range(3,q+1):
                    assert ((P*M)**j).trace()==((M*P)**j).trace()
    print('all-q pressure and restriction OK')

def fractional_tests():
    # Exhaust all half-integral exit profiles and all extreme two-variable
    # roundings along the deterministic first-pair pivot tree.
    G=cayley(8,(1,2,3))
    n,d=8,3
    price=[Q(i+1,36) for i in range(n)]
    for q in (3,4):
        W,_,_,_=prof(G,q)
        W=[[Q(x) for x in row] for row in W.tolist()]
        def val(R,mask):
            return sum((2-R[i])*(2*price[i]-sum(R[j]*W[j][i] for j in range(n))/n**2)
                       for i in mask)/4
        def descend(R,J):
            L=[i for i in range(n) if R[i]==1]
            if not L:return val(R,J)
            i,j=L[:2]
            a,b=list(R),list(R)
            a[i],a[j],b[i],b[j]=0,2,2,0
            return (descend(a,J)+descend(b,J))/2
        for R in product(range(3),repeat=n):
            if sum(R)!=2*d:continue
            J=[i for i in range(n) if 2*price[i]>sum(R[j]*W[j][i] for j in range(n))/n**2]
            assert 0<=val(R,J)-descend(R,J)<=Q(1,4*n) # here W_ij+W_ji <= 2
    print('fractional rounding OK')

def prices():
    for m in (3,5,8,13,20,40,90):
        n,d=3*m**4+2*m,m**4+m
        z,h=n-2*d,3*d-n
        e=Q(h,3*n)
        H=e**5/51200
        T=Q((h+1)*(h+2),2*n*n)
        assert z%m==0 and n%m==0 and n*m*H<1 and m*m*6<d
        assert T-H*h/n>0 and Q(6*m*m+2*m,n)+T*n/h>0
    for k in (2,3,7,11,23,55,1000):
        m=k**2
        n,d=m*(3*k+2),m*(k+1)
        H=Q(1,3*(3*k+2))**5/51200
        assert (n-2*d)==k*m and 3*d-n==m and n*m*H<1
        assert Q((m+1)*(m+2),2*n*n)>H*m/n
    # Small independent exact period checks for all exits.
    for n,d,g in ((16,6,2),(15,6,3),(14,5,2),(12,5,2)):
        G=cayley(n,range(1,d+1))
        assert (n-2*d)%g==0
        I=incoming(G)
        opt=0
        for R in map(frozenset,combinations(range(n),d)):
            free={i for i in range(n) if i not in R and not I[i]&R}
            assert len(free)<=(n-2*d) and len([i for i in free if i%g==0])<=(n-2*d)//g
            opt=max(opt,len(free))
        assert opt==n-2*d
    print('periodic prices OK')


def prime_checks():
    rng=Random(561)
    for q in range(3,9):
        for r in [(5*q-2)//2,q-1]:
            c=Q(q-2,2*(q-1))
            assert 2*r*(1-c)>=q and r*c>=Q(q-2,2)
            for k in range(1,6):
                m=q*k+1
                for _ in range(40):
                    x=[rng.randrange(1,19) for i in range(m)]
                    W=sum(x)
                    o=[sum(x[(i+j)%m] for j in range(1,k+1)) for i in range(m)]
                    s=[x[i]+q*o[i]-W for i in range(m)]
                    v=[Q(W,q)-a for a in o]
                    F=[W-x[i]-o[i]-sum(x[(i-j)%m] for j in range(1,k+1)) for i in range(m)]
                    for i in range(m):
                        assert sum(v[(i+j*k)%m] for j in range(q))==x[i]
                        assert sum(v[(i+j*k)%m] for j in range(1,q-1))==(q-2)*Q(W,q)-F[i]
                    f=[max(0,w-z)**2-w*w-Q(2*w*z,q-2) for w,z in zip(x,s)]
                    assert sum(f)==q*q*sum(max(u,0)**2 for u in v)+Q(q,q-2)*sum(w*y for w,y in zip(x,F))-W**2>=0
                    # The scalar inequality can also be checked when only one cap holds.
                    for w,z,f0 in zip(x,s,f):
                        cap=z+Q(q-2,2)*w
                        if cap<=0:continue
                        for h in (cap,cap/2):
                            assert w*(max(0,h-z)**r-h**r)>=r*c*h**(r-1)*f0
    print('unequal substitution and scalar transfer OK')

def joint_check():
    # Common-margin cross-cuts, with arbitrary replacement in both signs.
    for n,P in TRAPS.items():
        G=cayley(n,P)
        I=incoming(G)
        d=len(P)
        p=3*d-n
        j=0
        best=None
        for x in G[j]:
            for y in set(range(n))-G[j]:
                R=G[j]-{x}|{y}
                if R in G:continue
                for v in I[j]:
                    for w in set(range(n))-I[j]-R:
                        S=I[j]-{v}|{w}
                        if R&S:continue
                        fee=cut(G,R,S)
                        if not fee:continue
                        U=G[j]-R
                        W=R-G[j]
                        B=S-I[j]
                        C=I[j]-S
                        diff=cut(G,U,I[j])-cut(G,W,I[j])+cut(G,G[j],C)-cut(G,G[j],B)
                        mixed=cut(G,U,B)+cut(G,W,C)-cut(G,U,C)-cut(G,W,B)
                        assert diff+mixed==rooted0(G,I,j)-fee
                        if best is None or diff+mixed>best[0]:best=(diff+mixed,diff,mixed,x,y,v,w)
        print('drop and add',n,best)
        assert best[0]>0

def rooted0(G,I,j):return cut(G,G[j],I[j])

def extra_certificates():
    # Primal and dual of (14) using a constant row multiplier on a cyclic group.
    for n,P in TRAPS.items():
        G=cayley(n,P)
        d=len(P)
        for entry in find_blocks(n,P)[1][:2]:
            J,B,C,i,h,l,k,steps=entry
            R=G[0]-{i}|{h}
            S=incoming(G)[0]-{l}|{k}
            f=[sum((x+j)%n in S for x in R) for j in range(n)]
            offers=[]
            for j in range(1,(n+1)//2):
                offers.extend([min(f[j],f[-j])]*2)
            if n%2==0:offers.append(f[n//2])
            offers.sort()
            threshold=offers[2*d-1]
            lp=Q(sum(offers[:2*d]),2*n*n)
            dual=Q(d*threshold,n*n)-Q(sum(max(0,threshold-f0) for f0 in offers),2*n*n)
            assert lp==dual<=Q(J,n*n)
            assert n%2==0 or lp==Q(J,n*n)
            if n==19 and C==15:
                # The cheap interaction graph admits these seven cyclic steps.
                assert max(f[j] for j in steps)==2 and d*2<15
                assert all(n-j not in steps and j>0 for j in steps)
                # The Hall inequalities follow by counting distinct pair resources
                # used by the seven outsteps at every selected tail.
                assert len({tuple(sorted((j,(j+k)%n))) for j in range(n) for k in steps})==n*d
    # Exact minimizer tests on a sparse asymmetric example.
    G=cayley(11,range(1,6))+[frozenset(range(5))]*3
    n,d=14,5
    I=incoming(G)
    w=[Q(y,2) for y in (4,3,4,3,4,3,2,0,0,2,3,0,0,0)]
    primal=[(3,[3,4]),(1,[9,10]),(1,[5,6,8]),(2,[5,6,7,12]),(1,[7,8,9,10]),
            (1,[8,9,10,12]),(3,[0,1,2,11,13])]
    val=max(sum(max(0,w[i]-len(I[i]&R)) for i in range(n) if i not in R)
            for R in map(frozenset,combinations(range(n),d)))
    fees=sum(t*sum(sorted(len(G[i]&set(E)) for i in range(n) if i not in E)[:d])
             for t,E in primal)
    cover=[sum(t for t,E in primal if i in E) for i in range(n)]
    assert val==(min(cover)*sum(w)-fees)/12==Q(5,2)
    assert all(cover[i]==min(cover) for i,z in enumerate(w) if z>0)
    for i in range(n):
        if not w[i]:continue
        S=next(set(E) for _,E in primal if i not in E)
        R=set(sorted(set(range(n))-S,key=lambda j:len(G[j]&S))[:d])
        assert sum(w[j] for j in S)-cut(G,R,S)==val
        if i in R:
            k=min(set(range(n))-R,key=w.__getitem__)
            R=R-{i}|{k}
            S.discard(k)
        S.add(i)
        assert len(R)==d and not R&S and sum(w[j] for j in S)-cut(G,R,S)<=val
    assert max(w)<=n+Q(sum(w),n-d)
    # Boundary feedback formulas and scalar copositivity identities.
    x,y,z,t=sy.symbols('x y z t')
    assert sy.cancel((3*x+3*t*y+t*t*z).subs(t,-2*x/y)-x*(4*x*z-3*y*y)/y**2)==0
    assert 2*Q(1,4)-1+Q(3,4)**6<0
    e=sy.Symbol('e')
    lower=-x/t-t*z/3-e*(1+t)**3/(6*t**2)
    assert sy.cancel((-2*t*(3*x+3*t*lower+t*t*z)/(1+t)**3)-e)==0
    assert sy.expand(2*x-1+(1-3*x)**2)==9*x*x-4*x
    alpha=(3-sy.sqrt(5))/2
    assert sy.simplify(alpha**2-3*alpha+1)==0
    assert sy.Rational(1,3)<(1+alpha)/4<sy.Rational(3,8)
    for m in (1,4,8,20,50):
        n=3*m+1
        G=cayley(n,range(1,m+1))
        assert sum(rooted(G))==0
    print('interaction LP, prices and feedback OK')

def two_types():
    # Exact compression of the two atomless old halves and the two new sites.
    a,u,v=sy.symbols('a u v')
    e=a/(1-v)
    r=(a-v/2)/(1-v)
    P=sy.Matrix([[a,a,a+u,a-u],[a,a,a-u,a+u],
                 [r,r,0,1],[e-u,e+u,0,0]])
    J=sy.Matrix([[a,a,a],[a,a,a],[e,e,0]])
    T=[]
    for M,m in [(P,[(1-v)/2]*2+[v/2]*2),(J,[(1-v)/2]*2+[v])]:
        assert all(sy.cancel(c-a)==0 for c in M*sy.Matrix(m))
        T.append(sy.cancel(((M*sy.diag(*m))**3).trace()))
        for score in ((3-sy.sqrt(5))/2,sy.Rational(7,20)):
            values={a:score,u:sy.Rational(1,12),v:sy.Rational(1,32)}
            C=M.subs(values)
            assert min(C)>=0 and max(C+C.T)<=1
    assert sy.cancel(T[1]-(1-v**3)*a**3)==0
    assert sy.cancel(T[0]-T[1]-3*v**2*(a**2*v-(1-v)*u**2)/4)==0
    for score in ((3-sy.sqrt(5))/2,sy.Rational(7,20)):
        values={a:score,u:sy.Rational(1,12),v:sy.Rational(1,32)}
        assert sy.simplify((T[0]-T[1]).subs(values))<0
    print('two-site interaction versus independent optimum OK')

def six_cycle_barrier():
    # Work in units of k. All joins are complete, every block is independent.
    w=(3,1,4,3,1,3,1,4,3,1)
    cell=(0,0,1,2,2,3,3,4,5,5)
    F=[{j for j in range(10) if (cell[i]-cell[j])%6 in (1,5)} for i in range(10)]
    for i,j,l in [(1,9,4),(4,6,1),(6,4,9),(9,1,6)]:
        F[i].remove(j)
        F[i].add(l)
    assert all(sum(w[j] for j in f)==8 and all(i in F[j] for j in f) for i,f in enumerate(F))
    tris=[(i,j,l) for i,j,l in combinations(range(10),3) if {j,l}<=F[i] and j in F[l]]
    assert tris==[(1,2,4),(6,7,9)]
    z=sum(w[i]*w[j]*w[l] for i,j,l in tris)
    color=[(0,1,5,6),(0,1,3,7),(2,5,6,8,9),(0,1,3,7),(0,3,4,7),
           (0,1,5,6),(0,1,4),(0,1,3,4),(2,5,6),(1,3,4)]
    free=balanced=0
    for i,f in enumerate(F):
        V=sorted(set(range(10))-f)
        E=[(j,l) for j,l in combinations(V,2) if j in F[l]]
        def loss(s):
            return sum(s[j]*s[l]+(w[j]-s[j])*(w[l]-s[l]) for j,l in E)
        assert set(color[i])<=set(V)
        c=loss({j:w[j]*int(j in color[i]) for j in V})
        assert c==int(i in (1,2,4,6,7,9))
        assert c==min(loss(dict(zip(V,s))) for s in product(*[(0,w[j]) for j in V]))
        b=min(loss(dict(zip(V,s))) for s in product(*[range(w[j]+1) for j in V]) if sum(s)==8)
        free+=w[i]*c
        balanced+=w[i]*b
    print('six-cycle links: free, balanced, required',free,balanced,2*z)
    assert (free,balanced,2*z)==(12,20,16)
    # Check the stated matching construction at a concrete admissible r.
    r=1200
    k=r//4
    def block(c,i):
        return (int(i<k),2,3+int(i<k),5+int(i<k),7,8+int(i<k))[c]
    seen=set()
    for s in range(3):
        vertices=set()
        for c in (0,2,4):
            for i in range(r):
                j=(i+s+k*int(c==2))%r
                assert block(c+1,j) in F[block(c,i)]
                assert (c,i,j) not in seen
                seen.add((c,i,j))
                vertices.update(((c,i),(c+1,j)))
        assert len(vertices)==6*r
    assert len(seen)==9*r and (6*r-1-(2*r-3))==2*(2*r+1)
    assert Q(1,3)<Q(2*r+1,6*r)<Q(3,8)
    assert (free-2*z)*k**3+72*r**2==-r**3//16+72*r**2<0

def walk_compositions():
    # Verify whole polynomials by interpolation, then their first two coefficients.
    A=matrix(cayley(5,[1,2]))
    B=matrix(cayley(5,[2,4]))
    R=matrix(cayley(5,[0,1]))
    S=matrix(cayley(5,[2,3]))
    F=A.row_join(S.T).col_join(R.row_join(B))
    assert max(F+F.T)==1 and F*sy.ones(10,1)==4*sy.ones(10,1)
    v=sy.Symbol('v')
    for X,Y in [(sy.eye(5)/5,sy.eye(5)/5),
                (sy.diag(1,3,4,2,1)/11,sy.diag(4,3,2,5,3)/17)]:
        P=[B]+[R*X*(A*X)**(l-1)*S.T for l in range(1,7)]
        Z=[p*Y for p in P]
        for j in range(3,8):
            T=((A*X)**j).trace()
            f=(1-v)**j*T
            for k in range(1,j+1):
                total=0
                for internal in combinations(range(1,j),k-1):
                    cuts=(0,)+internal+(j,)
                    C=sy.eye(5)
                    for a,b in zip(cuts,cuts[1:]):
                        C=C*Z[b-a-1]
                    total+=C.trace()
                f+=sy.Rational(j,k)*v**k*(1-v)**(j-k)*total
            for i in range(j+1):
                u=sy.Rational(i,j)
                M=F*sy.diag((1-u)*X,u*Y)
                assert (M**j).trace()==f.subs(v,u)
            g=sy.Poly((f-T)*sy.Rational(6,j),v)
            U=Z[j-1].trace()
            assert g.nth(1)==6*(U-T)
            two=sum((Z[l]*Z[j-2-l]).trace() for l in range(j-1))
            assert g.nth(2)==3*((j-1)*(T-2*U)+two)
            assert (Z[0]*Z[j-2]).trace()==sum(
                Y[i,i]*Y[w,w]*B[i,w]*P[j-2][w,i] for i,w in product(range(5),repeat=2))
    print('interacting return polynomials through length 7 OK')

if __name__=='__main__':
    boundary()
    walk_compositions()
    two_types()
    extra_certificates()
    dual_tests()
    fractional_tests()
    prices()
    joint_check()
    block_checks()
    alternating_blocks()
    prime_checks()
    link_checks()
    six_cycle_barrier()
    mutations(200)
    print('PASS')

