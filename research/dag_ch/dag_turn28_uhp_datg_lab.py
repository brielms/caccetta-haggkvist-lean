"""Turn 28. Read-only offline computations with exact arithmetic.
OPENBLAS_NUM_THREADS=1 python3 -B dag_turn28_uhp_datg_lab.py
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
import inspect
import numpy as np
import dag_turn26_uhp_datg_lab as p
from dag_turn26_uhp_datg_lab import eye, inv, interval, lex, gap, is_pd


def dense(q,k,t):
    b=q*k+1
    D=lex(interval(b,k),[interval(q+1)]*b)
    A=np.kron(D,np.ones((t,t),int))-np.kron(interval(b),np.eye((q+1)*t,dtype=int))
    n=len(A)
    r=((q+1)*k+1)*t-1
    assert n==q*r+q+t and np.all(A.sum(1)==r) and np.all(A.sum(0)==r)
    assert p.free(A,q) and p.reach(A,q+3).all() and p.prime(A) and p.badrows(A)==n
    assert not p.saturated(A,q)
    assert p.centered(A,q)=='passes' and p.spectrum(A,q)==('plus','row',0)
    print('dense',q,k,t,n,r,'passes floor, row excludes',flush=True)

def dense_checks():
    c=Q(7,8)
    assert 13*(1+2*c)<36 and 4*c**3-3*c>0 and 73<81 and (9+2)*3<36
    for q,k,t in [(3,2,3),(3,4,3),(4,1,3),(5,1,3)]:
        dense(q,k,t)

def polar():
    # Replay the existing verifier in memory, with diagnostics only.
    rec=[]
    src=inspect.getsource(p.order_six)
    src=src.replace('u = cand[0]', 'u = cand[0]; rec.append((A,X,Y,tuple(u),len(g)))')
    src=src.replace('stats["leaves"] += 1','stats["leaves"] += 1; rec.append((A,X,Y,XX,None))')
    env=dict(vars(p),rec=rec)
    exec(src,env)
    env['order_six']()
    splits=[(x,y,u,s) for a,x,y,u,s in rec if s is not None]
    print("polarization",len(splits),"splits on",set((x,y) for x,y,u,s in splits),flush=True)
    assert len(splits)==18 and all((x,y)==(32,16) for x,y,_,_ in splits)
    assert [t[2] for t in splits[:2]]==[(0,0,0,0,-3,-1,3),(0,0,0,0,3,3,-3)]
    assert all(a==(34,52,24,1,8,20) for a,x,y,u,s in rec if s is not None)
    assert sum(y==u for a,x,y,u,s in rec if s is None)==188
    A=p.masks((34,52,24,1,8,20))
    outgoing=p.sets(A)
    assert p.free(A,3) and outgoing[5]=={2,4} and outgoing[4]=={3}
    assert outgoing[3]=={0} and 2 not in outgoing[0]

def cliff():
    st=Counter()
    for q,A in p.samples():
        n=len(A)
        if not p.badrows(A): continue
        tag=q,n>=14
        spe=p.spectrum(A,q)
        good=p.centered(A,q)=='passes'
        st[tag,'all']+=1
        if good:
            st[tag,'passes']+=1
            st[tag,spe[:2]]+=1
            if n>=14:
                assert min(A.sum(1))==1
                if q==3: assert p.badrows(A)==2
                st[q,"orders",n]+=1
    for q,row in zip((3,4,5),[(214,2,0,2,0,0),(197,10,0,3,3,4),(166,29,3,7,2,17)]):
        tag=(q,True)
        assert tuple(st[tag,key] for key in ["all","passes",("full","-"),("minor","-"),("plus","row"),("plus","faces")])==row
    assert st[3,"orders",14]==st[3,"orders",15]==1 and st[(3,False),"all"]==25
    print('cliff, order >=14',[(q,st[(q,True),'all'],st[(q,True),'passes']) for q in (3,4,5)],flush=True)


def bsets(A):
    return [int.from_bytes(row,'little') for row in np.packbits(A,axis=1,bitorder='little')]

def bits(x):
    while x:
        y=x&-x
        yield y.bit_length()-1
        x-=y

def hall():
    # A zero-based cell index identifies the obstructions in each block.
    from sympy import symbols, Poly
    t=symbols('t')
    X=p.circulant(36,range(1,18,2))
    Y=interval(40,13)
    assert p.free(X,3) and p.free(Y,3)
    for A in [X,Y]:
        assert np.all(gap(A)<=(A@A>0))
    for B,mark,missing,weight in [
        (p.t22.block_graph([4,5,5,5,4],[0,0,0,1,1]),set(range(9,14)),1,23),
        (lex(interval(4),[X,Y,X,Y]),set(range(36))|set(range(76,112)),4,161)]:
        b=len(B)
        A=lex(interval(4),[B]*4)
        n=len(A)
        dp=A.sum(1)
        r=int(min(dp))
        assert p.free(A,3) and max(dp)==r and p.badrows(A)==n
        N=n*r
        V=sum((int(d)-r)**2 for d in A.sum(0))
        O,I,F=map(bsets,[A,A.T,gap(A)])
        pi=[(i+b)%n if i<3*b else (i+1)%b for i in range(n)]
        assert len(set(pi))==n and all(A[i,pi[i]] for i in range(n))
        Z=ga=loss=0
        coeff=[0,0,0]
        for j in range(n):
            # Independent exact optimum, using augmenting paths on bitsets.
            owner={}
            def augment(k):
                nonlocal seen
                while True:
                    avail=O[k]&F[j]&~seen
                    if not avail: return False
                    v=avail&-avail
                    seen|=v
                    if v not in owner or augment(owner[v]):
                        owner[v]=k
                        return True
            cost=0
            for k in sorted(bits(O[j]),key=lambda k:-(I[k]&I[j]).bit_count()):
                seen=0
                if not augment(k): cost+=(I[k]&I[j]).bit_count()
            assert len(set(owner.values()))==len(owner)
            assert all(v&O[k]&F[j] for v,k in owner.items())
            assert cost==missing*weight*(j%b in mark)
            loss+=cost
            for i in bits(I[j]):
                U=O[i]&O[j]
                assert U
                W=0
                for k in bits(U): W|=O[k]
                exits=W&~O[j]
                allowed=F[j]&~I[i]
                assert exits&~allowed==0
                g=(allowed&~exits).bit_count()
                ga+=g
                bc=U.bit_count()-exits.bit_count()
                Z+=bc
                corr=((U>>pi[i])&1)+((U>>pi[j])&1)+((W>>pi[j])&1)
                hit=int(pi[i]==j)
                coeff[0]+=bc
                coeff[1]-=corr+hit*bc
                coeff[2]+=corr*hit
                if b==152 and i//b!=j//b:
                    assert g==0 and bc==-4
                    if j%b in mark:
                        start=j//b*b+(36 if j%b<36 else 112)
                        W0=((1<<40)-1)<<start
                        assert W0&U==W0
                        union=0
                        for k in bits(W0): union|=O[k]&~O[j]
                        assert union.bit_count()==36
        assert Z-ga==N*(3*r+1-n)+V
        Zp=sum(a*t**(3-i) for i,a in enumerate(coeff))
        Np=n*t*(r*t-1)
        Gp=(Zp-Np*(3*(r*t-1)+1-n*t)-V*t**3).expand()
        Lp=(4*len(mark)*t*(missing*t-1)*(weight*t-2)).expand()
        print('Hall',n,r,N,V,loss,ga,Z,coeff,'lift',Lp,Gp,flush=True)
        if b==152:
            assert (r,N,V,loss,ga)==(201,122208,0,185472,20736)
            assert Gp==142944*t**3+32224*t**2-608*t
            for L,co,T in [(Lp,[42528,-203104,1792,0],5),
                          (288*t*(152*t-1)*(4*t-2),[32160,-243136,1792,0],8)]:
                pol=Poly(L-Gp-Np,t)
                assert pol.all_coeffs()==co and all(c>0 for c in pol.shift(T).all_coeffs())
        else:
            assert (r,N,V,loss,ga)==(28,2576,72,460,18036)
            assert Gp==20612*t**3+456*t**2-92*t
            assert (Lp-Gp).expand()==-20152*t**3-956*t**2+132*t
            assert all(c<0 for c in Poly(Lp-Gp,t).shift(1).all_coeffs())
        # Certify the uniform Hall construction on every middle type at t=4.
        verify_lift(A,pi,mark,missing,weight,int(Lp.subs(t,4)),int(Gp.subs(t,4)))

def verify_lift(A,pi,mark,missing,weight,L,G):
    n=len(A)
    b=n//4
    t=4
    M=np.kron(A,np.ones((t,t),int))
    M[np.arange(t*n),np.repeat(pi,t)*t+np.arange(t*n)%t]=0
    O,I=map(bsets,[M,M.T])
    allbits=(1<<(n*t))-1
    # It suffices by color symmetry to use middle color 0.
    loss=gam=0
    full={}
    reps=int.from_bytes(bytes([17])*(n*t//8),"little")
    for j in range(0,n*t,t):
        F=allbits&~(O[j]|I[j]|(1<<j))
        for i in bits(I[j]):
            U=O[i]&O[j]
            assert U
            groups=(U|(U>>1)|(U>>2)|(U>>3))&reps
            twice=U&((U>>1)& (7*reps) | (U>>2)&(3*reps) | (U>>3)&reps)
            assert ((twice|(twice>>1)|(twice>>2))&reps)==groups
            if groups not in full:
                W=0
                for k in bits(groups): W|=O[k]|O[k+1]
                full[groups]=W
            R=full[groups]
            assert R&~O[j]&~(F&~I[i])==0
            gam+=(F&~I[i]&~R).bit_count()
        base=j//t
        a=base%b
        if b==23: widths=[4,5,5,5,4]
        else: widths=[36,40,36,40]
        m=len(widths)
        lim=[sum(widths[:i]) for i in range(m+1)]
        z=next(i for i in range(m) if a<lim[i+1])
        nxt=(z+1)%m
        end=(z+2)%m
        origin=(base//b)*b
        used=set()
        bad=[]
        for u in bits(O[j]):
            k,c=divmod(u,t)
            if k//b!=base//b:
                v=pi[k]*t+(c+1)%t
            elif lim[nxt]<=k%b<lim[nxt+1]:
                ix=k%b-lim[nxt]
                if ix>=widths[end]:
                    if ix==widths[end] and c==0: v=pi[base]*t
                    else:
                        bad.append(u)
                        continue
                else: v=(origin+lim[end]+ix)*t+c
            else:
                step=13 if widths[z]==40 else 1
                v=(origin+lim[z]+(k%b-lim[z]+step)%widths[z])*t+c
            assert v not in used and ((O[u]&F)>>v)&1
            used.add(v)
        if a in mark:
            Ux=[u for u in bits(O[j]) if u//t//b==base//b and lim[nxt]<=u//t%b<lim[nxt+1]]
            exits=0
            for u in Ux:
                exits|=O[u]&F
                assert (I[u]&I[j]).bit_count()==weight*t-2
            assert len(Ux)-exits.bit_count()==len(bad)==missing*t-1
        else: assert not bad
        loss+=sum((I[u]&I[j]).bit_count() for u in bad)
    assert (t*loss,t*gam)==(L,G)


def joint():
    # Variable-width outer interval and spectral/Hall compatibility.
    from sympy import symbols, Poly
    k,t,a,b=symbols('k t a b')
    n=152*(3*k+1)
    r=152*k+49
    N=n*r
    G=(3*k+1)*5184
    assert (n-3*r).expand()==5
    assert (49*3+49+152*(k-1)+152*k-4).expand()==304*k+40
    Np=n*t*(r*t-1)
    Zp=(G-4*N)*t**3-n*(304*k+40)*t**2+2*n*t
    Gp=(G+N)*t**3+53*n*t**2
    assert (Zp+Np*(5*t+2)-Gp).expand()==0
    for C in (72*t*(4*t-1)*((152*k+9)*t-2),
              72*t*(152*k*t-1)*(4*t-2)):
        excess=C-((5184+152*r)*t**3+53*152*t**2+152*t*(r*t-1))
        pol=Poly(excess.subs({t:6+a,k:2+b}),a,b)
        print('joint excess per block',pol.as_expr(),flush=True)
        assert min(pol.coeffs())>0
    X=p.circulant(36,range(1,18,2))
    Y=interval(40,13)
    H=lex(interval(4),[X,Y,X,Y])
    assert (H.sum(1)==49).all() and (H.sum(0)==49).all()
    assert 36*40>(13+24)**2 and Q(152,3)-49==Q(5,3) and 5*6+3==33
    # Independent real singular lower bound, including the kernel.
    for A in [X,Y]:
        from sympy import Matrix
        C=Matrix(A.tolist())
        V=Matrix.hstack(*C.T.columnspace())
        assert C.nullspace()==C.T.nullspace() or all(C.T*z==Matrix.zeros(len(A),1) for z in C.nullspace())
        assert is_pd(np.array((V.T*(9*C.T*C-Matrix.eye(len(A)))*V).tolist(),dtype=object))[0]
    # Test k=2 with one representative per cell orbit and middle color.
    k=2
    A=lex(interval(7,2),[H]*7)
    O,I,F=map(bsets,[A,A.T,gap(A)])
    total=0
    for j in (0,36,76,112):
        corr=gamma=signed=0
        for i in bits(I[j]):
            U=O[i]&O[j]
            W=0
            for z in bits(U): W|=O[z]
            gamma+=(F[j]&~I[i]&~W).bit_count()
            val=U.bit_count()-(W&~O[j]).bit_count()
            signed+=val
            s=(i+152)%len(A)
            v=j+152
            ell=((U>>s)&1)+((U>>v)&1)+((W>>v)&1)
            if s==j: assert ell==2
            corr+=ell+(s==j)*val
            if i>=152: assert val==-4
        assert corr==304*k+40 and gamma==(72 if j%76==0 else 0)
        total+=(36 if j%76==0 else 40)*(signed-gamma+4*(152*k+49))
    assert total==0
    print('variable-width lift verified',flush=True)


def marked():
    rows=((1,2,4,5),(2,3,4,5),(3,6),(4,6),(5,6),(2,6),(7,8),
          (8,0,1),(9,0,1),(10,0,1),(7,0,1))
    A=p.masks([sum(1<<i for i in row) for row in rows])
    assert p.free(A,3) and p.reach(A,10).all()
    B=eye(11)+3*A
    M,den=inv(B)
    v=np.array([38,29]+[32]*4+[95]+[53]*4,object)
    assert np.all(B@v==413)
    O,I,F=map(p.sets,(A,A.T,gap(A)))
    mass=lambda S:sum(v[i] for i in S)
    X={0,1,2,4,5}
    T=[Oi&X for Oi in O]
    sinks=[{j for j in Ti if not O[j]&Ti} for Ti in T]
    assert all(sinks[i] or not T[i] for i in X)
    w=[mass(F[i])-mass(T[i]) for i in sorted(X)]
    print('marked',w,'left min',Q(min(M.sum(0)),den),flush=True)
    assert w==[2,-1,244,212,212]
    assert {i for i,z in zip(sorted(X),w) if 6*z<v[i]}=={0,1}
    assert sinks[0]==sinks[1]=={2}
    assert not F[0]&{0,1} and T[0]&T[1]&F[2]=={4} and 6*v[4]>v[0]
    Z=O[1]&O[2]
    assert Z=={3} and T[1]&F[2]&O[3]=={4} and 6*v[4]>v[1]+3*v[3]
    assert Q(sum(v[i]*z for i,z in zip(sorted(X),w)),413**2)==Q(21423,170569)
    # Exact exhaustive local-cut search on this host.
    counts=Counter()
    for mask in range(1,1<<len(A)):
        Y=set(bits(mask))
        T=[row&Y for row in O]
        sinks=[{j for j in Ti if not O[j]&Ti} for Ti in T]
        if any(T[i] and not sinks[i] for i in Y): continue
        counts['local']+=1
        U=sorted(i for i in Y if 6*(mass(F[i])-mass(T[i]))<v[i])
        assert sum(v[i]*(mass(F[i])-mass(T[i])) for i in Y)>=0
        if not U or all(mass(F[i])>=mass(T[i]) for i in U): continue
        counts['negative row']+=1
        def succeeds(s):
            for j in set(s):
                S={i for i,z in zip(U,s) if j==z}
                for i in S:
                    K=O[i]&S
                    if K and all(3*mass(K&O[k])+6*mass(T[i]&T[k]&F[j])>
                                 v[i]+3*mass(F[i]&S) for k in K): return False
            return True
        if not any(succeeds(s) for s in product(*(sinks[i] for i in U))): counts['obstruction']+=1
    print('local search',counts,flush=True)
    assert counts==Counter({"local":1983,"negative row":256,"obstruction":32}) and Q(min(M.sum(0)),den)==Q(-88,413)

def payments():
    from sympy import symbols, expand
    a,y,f,t,z,u=symbols('a y f t z u')
    s=a+y
    delta=s-1
    d=1-a/3-y
    low=2*s/3-1
    assert expand(low+2*d-(1-4*y/3))==0
    base=s*(s+f-2)-a-y**2/3+y*t
    m=1-a-t/3
    cert=(3-y)*(a+3*y-3)/9+(4*y-3)/9
    for mm,expected in [(m,cert+delta*(20*y-15)/27),(3-s-f-t,cert)]:
        E=base+delta*mm
        val=E.subs(t,1-f/3).subs(f,1-y/3)
        assert expand(val-expected)==0
    assert expand(delta+1-y+2*a-3*a)==0
    P=symbols('P')
    from sympy import cancel
    D=(1-P)/(4*(81*P-1))
    x=[Q(1,4)+c*D for c in (1,-27,9,-3)]
    assert cancel(x[0]-P*(1-3*x[1]))==0
    assert all(cancel(x[i]+3*x[(i+1)%4]-1)==0 for i in (1,2,3))
    assert cancel(sum(x)-1+20*D)==0
    assert cancel(sum(x)-1+x[2]-x[0]+12*D)==0
    assert cancel(sum(x)-1+x[3]-x[1]-4*D)==0
    assert D.subs(P,Q(1,3))==Q(1,156) and 1-20*Q(1,156)>Q(4,5)
    assert 99*D.subs(P,Q(4,5))<Q(1,4)
    # A legal chain with a single negative debtor at cell two. It is paid
    # by cell three for both a singleton and any two of four debtors.
    for width in (1,4):
        A=lex(interval(4),[interval(5),interval(1),interval(width),interval(1)])
        assert p.free(A,3)
        U,den=inv(eye(len(A))+3*A)
        w=U.sum(1)
        b=(sum(w)-den)+(A-A.T)@w
        T=range(6,6+width)
        assert min(w)>0 and sum(w)>=den and all(b[i]<0 for i in T)
        assert all(-b[i]<w[-1] and A[i,-1] for i in T)
        assert -sum(w[i]*b[i] for i in T)<w[-1]*b[-1]
    # Exercise the negative branches of the reduction on a forbidden base.
    A=interval(3)
    for second in (1,4):
        prep=lex(interval(4),[A,interval(1),interval(1),interval(1)])
        C=lex(interval(4),[prep,interval(second),interval(1),interval(1)])
        assert not p.free(C,3)
        U,den=inv(eye(len(C))+3*C)
        w=U.sum(1)
        assert min(w)>0
        b=(sum(w)-den)+(C-C.T)@w
        T=range(len(prep),len(prep)+(1 if second==1 else 2))
        assert all(b[i]<0 for i in range(len(prep),len(prep)+second))
        assert all(b[i]<0 for i in T)
        assert -sum(w[i]*b[i] for i in T)>sum(w[j]*max(b[j],0)
             for j in range(len(C)) if any(C[i,j] for i in T))
    print('payments and formal reduction verified',flush=True)


def algebra():
    from sympy import symbols, cancel, expand
    n,q,d,Y,s=symbols("n q d Y s")
    h=q-2
    g=n-1-2*d
    m=q*h
    T=g+m*d*d
    D=(n-1-q*d)*(n-1+h*d)
    assert expand(D-((n-1)*g-m*d*d))==0
    X=(n+(m*d-1)*Y+s)/(q*(g+d))
    assert cancel(g*X-h*d*Y-(D+T*(1-Y)+g*s)/(q*(g+d)))==0
    Z=X.subs(s,0)
    assert cancel((m*d-1)*(g*Z-h*d*Y)-h*d*n+T*Z)==0
    assert expand(((n-1)**2-d*n-m*d).subs(n,q*d+1)-(q-1)*d*(q*(d-1)+1))==0
    assert expand(T-(m*d-1)*d-g-d)==0
    seen=Counter()
    irr=interval(13,2)
    irr[0,2],irr[0,3]=0,1
    for name,q,A in [("defect",q,irr) for q in (3,4,5,6)]+list(p.controls()[:5])+list(p.fixtures()):
        n=len(A)
        if n>32: continue
        h=q-2
        m=q*h
        I=eye(n)
        one=np.ones(n,object)
        F=gap(A).astype(object)
        B=I+q*A
        v=A.T@one
        if min(A.sum(1))==max(A.sum(1)):
            d=int(A.sum(1)[0])
            g=n-1-2*d
            T=g+m*d*d
            D=(n-1-q*d)*(n-1+h*d)
            c=v-d
            Pn=n*I-1
            assert ((Pn@A@Pn)**2).sum()==n**4*d*(n-d)-n**3*(c@c)
            if p.free(A,q):
                power=I
                for k in range(1,q+1):
                    power=power@(Pn@A@Pn)
                    assert power.trace()==-(n*n*d)**k
            M=F+m*(A.T@A)
            if T>0 and (is_pd(M)[0] or name=="defect"):
                Z,l=inv(M)
                Z=Z*Q(1,l)
                a=h*Z@v
                r0=one-q*A@a
                S=sum(r0)-1
                E=c@Z@c
                assert (T*a==h*d+h*(g+d)*(Z@c)).all()
                assert (T*r0==g-m*(g+d)*(A@Z@c)).all()
                assert T*T*S==D*T-m*(g+d)**2*E
                R=I-m*A@Z@A.T
                for i in range(n):
                    if r0[i]<0 and R[i,i]>0 and g>=0 and is_pd(M)[0]: assert m*(g+d)**2*E>g*g
                seen['schur']+=1
                seen['nonconstant']+=int(max(c)>0)
        U,l=inv(B)
        U=U*Q(1,l)
        x=U@one
        y=U.T@one
        P=sum(x)
        e=1-P
        if e==0 or not P or min(x)<=0: continue
        H=U+np.outer(x,y)*Q(1,e)
        K=B-1
        assert (K@H==I).all()
        alpha=Q(q-1,h)
        M=I-Q(1,n-1)-alpha*(H+H.T)
        Pi=I-Q(1,n)
        Z=U-np.outer(x,y)*Q(1,P)
        assert (Z@one==0).all() and (Z.T@one==0).all()
        assert (Z@B@Pi==Pi).all()
        C=Q(n,n-1)+2*alpha*P/e
        bar=y/P-Q(1,n)
        g=alpha*(x-y)/e-Q(n,n-1)*bar
        W=Pi-Q(n,n-1)*np.outer(bar,bar)-alpha*(Z+Z.T)
        assert -M.sum()==C
        assert W.trace()==n-1-Q(n,n-1)*(bar@bar)-2*alpha*(H.trace()-x@y/(e*P))
        total=np.zeros_like(W)
        for i in range(n):
            u=e*H[i]/x[i]
            r=e*Z[i]/x[i]
            assert (u==y/P+r).all()
            # Direct rank-two expansion of the pullback to each hyperplane.
            D=M-np.outer(M@one,u)-np.outer(u,M@one)-C*np.outer(u,u)
            assert (D==W+np.outer(g,r)+np.outer(r,g)-C*np.outer(r,r)).all()
            total+=D*x[i]/P
            for a in range(n):
                b=(a+1)%n
                l,r=H[i,a],H[i,b]
                assert (l*l*M[b,b]+r*r*M[a,a]-2*l*r*M[a,b]==
                        l*l+r*r-(l-r)**2/Q(n-1)-2*alpha*(l*l*H[b,b]+r*r*H[a,a]-l*r*(H[a,b]+H[b,a])))
        assert (total==W-C*e**2/P*(Z.T@np.diag([Q(1,t) for t in x])@Z)).all()
        assert P/e==H.trace()+q*sum(H[j,i] for i,j in zip(*A.nonzero()))-n
        seen['inverse']+=1
        if e>0: seen['forbidden branch']+=1
    print("exact Schur and inverse checks",seen,flush=True)
    assert min(seen['schur'],seen['nonconstant'],seen['inverse'],seen['forbidden branch'])>0

def balanced():
    count=0
    for q in (3,4,5):
        h=q-2
        for A in [interval(q+1),interval(2*q+1,2),
                  lex(interval(q+1),[interval(q+1)]+[interval(1)]*q)]:
            assert p.free(A,q)
            n=len(A)
            B=eye(n)+q*A
            Z,l=inv(B)
            x=Z.sum(1)
            assert (Z.sum(0)==x).all() and sum(x)==l and min(x)>0
            assert np.all((x-l)%q==0)
            R=bsets(p.reach(A,h))
            for mask in range(1,1<<n):
                U=0
                for i in bits(mask): U|=R[i]
                mass=sum(x[i] for i in bits(mask))
                tail=sum(x[i] for i in bits(((1<<n)-1)^U))
                assert min(mass,tail)*q<=l
                if tail: assert (mass+tail)*(q+1)<=3*l
                count+=1
            # Unrestricted sign in the identities. Maximal separated pairs
            # can fail the heavy premise and are still useful regressions.
            for o in range(n):
                O=np.array([int(i==o) for i in range(n)],object)
                J=np.array([1-((R[o]>>i)&1) for i in range(n)],object)
                D=np.block([[A,J[:,None]],[O[None,:],np.zeros((1,1),object)]])
                assert p.free(D.astype(int),q)
                F=gap(D)
                nu=x*Q(1,l)
                a=q*(J@nu)-1
                b=q*(O@nu)-1
                u=q*Z@J*Q(1,l)
                assert sum(u)==1+a
                for i in range(n):
                    z=nu.copy()
                    z[i]=0
                    r=1-q*A@z
                    L=q*sum(J[k]*r[k] for k in range(n) if k!=i)-Q(q,h)*F[-1,:-1]@z
                    assert L==(b+(q-1)*a)/h+q*nu[i]*(q*(J@A[:,i])-J[i]+Q(F[-1,i],h))
                    E=r@r-r[i]**2+Q(q,h)*(z@F[:-1,:-1]@z)-1+max(0,q*nu[i]*O[i]-b)**2
                    assert E==(q*q*int(A[:,i].sum())-1)*nu[i]**2+max(0,q*nu[i]*O[i]-b)**2
                    s=Q(2,7)
                    w=np.append(z,s)
                    rr=1-q*D@w
                    cost=sum(rr[k]**2 for k in range(n) if k!=i)+max(0,rr[-1])**2+Q(q,h)*(w@F@w)-1
                    assert cost==E-2*s*L+q*q*(sum(J)-J[i])*s*s
    print("balanced tests",count,flush=True)

if __name__=="__main__":
    assert __debug__
    balanced()
    algebra()
    dense_checks()
    cliff()
    joint()
    hall()
    polar()
    marked()
    payments()
    print("Turn 28 exact checks passed.")
