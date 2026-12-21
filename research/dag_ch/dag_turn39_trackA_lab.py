"""Standalone Turn 39. Exact certificates, no file or network access.
Only scipy, numpy, sympy and the Python standard library are used.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations,product
from math import lcm,gcd
import warnings
import numpy as np
import sympy as sp
from scipy.optimize import linprog, OptimizeWarning
from scipy.linalg import qr
warnings.simplefilter("ignore",OptimizeWarning)

# Fixed controls and elementary graph operations, inlined from dag_controls
# and the earlier Track A labs for an independent replay.
def masks(rows):
    return np.array([[(row >> j) & 1 for j in range(len(rows))]
                     for row in rows], dtype=np.int64)


def circulant(n, steps):
    a = np.arange(n)
    return np.isin((a[None, :] - a[:, None]) % n, list(steps)).astype(np.int64)


def interval(n, k=1):
    return circulant(n, range(1, k + 1))


def lex(base, blocks):
    """Substitute a list of graphs, preserving both index orders."""
    assert len(base) == len(blocks)
    labels = np.repeat(np.arange(len(base)), [len(b) for b in blocks])
    result = base[np.ix_(labels, labels)]
    offset = 0
    for b in blocks:
        s = slice(offset, offset + len(b))
        result[s, s] = b
        offset += len(b)
    return result


def split_crown():
    """Split crown fixture."""
    a = np.zeros((18, 18), dtype=np.int64)
    for j in (2, 3):
        a[j, j + 2] = 1
        a[j + 2, :4] = 1
        a[j + 2, j] = 0
    for t in range(6):
        s, u, v = t // 3, 6 + t, 12 + t
        a[s, [u, v]] = 1
        a[u, [2, 3, v]] = 1
        a[v, [1 - s, 2, 3]] = 1
        a[v, 6:12] = 1
        a[v, u] = 0
    return a


def controls():
    """The first five have a directed cycle of length <= q. The rest are q-free."""
    z = circulant(31, (1, 2, 3, 4, 8, 9, 16, 17))
    edited = z.copy()
    edited[0, 5] = 1
    edited[5, 14] = edited[22, 0] = 0
    one = np.zeros((1, 1), dtype=np.int64)
    c4, c5, c7 = interval(4), interval(5), interval(7, 2)
    b = circulant(8, (1, 3))
    nested = lex(c4, [lex(c4, [b, b, one, one]), one, c4, one])
    defect = lex(c5, [c5, c5, one, one, one])
    defect[0, 5] = 0
    return [
        ("C3", 3, interval(3)),
        ("C8(1..3)", 3, interval(8, 3)),
        ("C29(1..10)", 3, interval(29, 10)),
        ("C59(1..20)", 3, interval(59, 20)),
        ("C8(1..2)", 4, interval(8, 2)),
        ("Z31", 3, z),
        ("Z31edit", 3, edited),
        ("Mirror14", 3, masks((1638, 7612, 4440, 12320, 8320, 6480, 4752,
                              10504, 13312, 6554, 6232, 12292, 8208, 1))),
        ("Mirror10", 3, masks((288, 773, 33, 7, 650, 16, 44, 333, 96, 453))),
        ("Arc12", 3, masks((192, 900, 904, 1808, 3104, 2113, 142, 280,
                           560, 49, 2083, 71))),
        ("C7[C4^7]", 3, lex(c7, [c4] * 7)),
        ("nested", 3, nested),
        ("C5[C5,C5,1,1,1]-e", 3, defect),
        ("Inverse10", 3, masks((32, 64, 640, 384, 768, 30, 29, 19, 7, 11))),
        ("Shift10", 3, masks((450, 840, 554, 800, 193, 17, 392, 4, 640, 48))),
        ("SplitCrown18", 3, split_crown()),
        ("C4", 3, c4),
        ("C7(1..2)", 3, c7),
        ("C4^3", 3, lex(c4, [lex(c4, [c4] * 4)] * 4)),
        ("C4[C7,C4,C4,1]", 3, lex(c4, [c7, c4, c4, one])),
        ("C13(1..3)", 4, interval(13, 3)),
        ("Z31binary", 4, circulant(31, (1, 2, 4, 8, 16))),
        ("Z63extra", 4, circulant(63, (1, 2, 4, 8, 16, 32, 3, 17, 33))),
        ("C16(1..3)", 5, interval(16, 3)),
        ("C6[C7,1,1,1,1,1]", 5, lex(interval(6), [interval(7)] + [one] * 5)),
    ]

def gap(A):
    return 1 - np.eye(len(A), dtype=np.int64) - A - A.T


def reach(A, t):
    M = np.eye(len(A), dtype=bool)
    Z = A.astype(bool)
    for _ in range(t):
        M |= M @ Z
    return M


def free(A, q):
    return (np.array_equal(A, A.astype(bool)) and
            not np.any(A & reach(A, q-1).T))


def saturated(A, q):
    return np.array_equal(A, ~reach(A, q-1).T)


def prime(A):
    rows = [int.from_bytes(np.packbits(row, bitorder='little'), 'little')
            for M in (A, A.T) for row in M]
    n = len(A)
    allbits = (1 << n)-1
    for i, j in combinations(range(n), 2):
        included = 1 << i
        todo = 1 << j
        while todo and included != allbits:
            b = todo & -todo
            k = b.bit_length()-1
            included |= b
            todo = (todo | (rows[i] ^ rows[k]) | (rows[n+i] ^ rows[n+k])) & ~included
        if included != allbits:
            return False
    return True


one = interval(1)
base = masks((48, 5, 128, 70, 544, 524, 19, 337, 75, 270))


def crown(m):
    I = np.eye(m, dtype=np.int64)
    return np.block([[0*I, I], [1-I, 0*I]])


def insert(A, i, B):
    return lex(A, [B if u == i else one for u in range(len(A))])


def two_price(q, t=2, M=2, k=1):
    s = 2*q*t
    l = M*s
    pkt = np.r_[np.arange(s), np.arange(l)//M]
    block = np.block([[interval(s, t), ((pkt[s:][None, :] -
                      pkt[:s, None]) % s < t).astype(np.int64)],
                      [np.zeros((l, s), dtype=np.int64), interval(l, (M+1)*t)]])
    outer = interval(q*k+1, k)
    A = np.kron(np.eye(len(outer), dtype=np.int64), block) + np.kron(
        outer, (pkt[:, None] != pkt[None, :]).astype(np.int64))
    assert (A.sum(1) == k*(M+1)*(s-1)+(M+1)*t).all()
    return A


def named():
    yield from controls()[5:]
    yield from dense_squares()
    for m in range(5, 11):
        yield 'crown'+str(m), 3, crown(m)
    C = insert(base, 1, crown(5))
    yield 'base[crown5]', 3, C
    yield 'double', 3, insert(interval(4), 0, insert(interval(7, 2), 0, C))
    for q in range(3, 7):
        yield 'two_price', q, two_price(q)
        yield "Paley43", q, paley(q)
        I = np.eye(5, dtype=np.int64)
        yield 'product', q, np.kron(interval(q+1), I+interval(5)+interval(5)@interval(5))
        yield 'binary', q, circulant(2**(q+1)-1, (2**j for j in range(q+1)))



def saturate(A, q, rng):
    # A new shortest simple path uses a just inserted arc at most once.
    n = len(A)
    D = np.where(A, 1, q).astype(np.int16)
    np.fill_diagonal(D, 0)
    for i in range(n):
        np.minimum(D, D[:, i, None]+D[i, :], out=D)
    for b in rng.permutation(np.flatnonzero(((D.T >= q) & (A == 0)).ravel())):
        i, j = divmod(int(b), n)
        if D[j, i] >= q:
            A[i, j] = 1
            np.minimum(D, D[:, i, None]+1+D[j, :], out=D)
    assert saturated(A, q)
    return A



def paley(q):
    n = 43
    residues = sorted({i*i % n for i in range(1, n)})
    steps = []
    for a in residues:
        if free(circulant(n, steps+[a]), q):
            steps.append(a)
    return circulant(n, steps)



def dense_squares():
    for m, expected in zip((6, 8, 10, 12, 14), (43, 118, 325, 655, 1128)):
        rng = np.random.default_rng(420+m)
        for _ in range(4000):
            X = rng.integers(0, 2, (m, m))
            Z = np.zeros_like(X)
            A = np.block([[Z, X], [1-X.T, Z]])
            if saturated(A, 3) and prime(A) and reach(A, 2*m-1).all():
                assert int(np.trace(np.linalg.matrix_power(A, 4))) == 4*expected
                yield 'overlap'+str(m), 3, A
                break
        else:
            raise AssertionError("missing square fixture")



def fixtures():
    yield "Five", masks((4, 17, 8, 2, 5))
    yield "D6", masks((2, 8, 11, 16, 33, 7))
    yield "Prime10", masks((800, 837, 33, 327, 650, 16, 36, 332, 96, 448))
    yield "base10", base
    yield "Arc12", controls()[9][2]
    yield "Mirror14", controls()[7][2]
    yield "Best14", masks((14848, 13317, 10241, 4119, 8198, 29, 186, 52,
                           744, 208, 928, 1856, 3712, 7424))
    yield "Relax14", masks((7686, 15884, 15896, 16176, 16224, 16321, 16259, 16135,
                            2561, 1024, 10240, 4096, 8704, 256))



def planted(r, extend=True):
    k=3*r+1
    n=4*k
    H=interval(k,r)
    B=lex(interval(4),[H]*4)
    A=np.zeros((n+2,n+2),dtype=np.int64)
    A[:n,:n]=B
    idx=np.arange(n)
    d=abs(idx[:,None]%k-idx[None,:]%k)
    local=np.maximum(0,r+1-np.minimum(d,k-d))*(idx[:,None]//k==idx[None,:]//k)
    K=2*k*local+(r+1)**2*((idx[:,None]//k-idx[None,:]//k)%2)
    D=2*k*(r+1)
    if not extend:
        return B,K,D
    K=4*K+D*np.eye(n,dtype=np.int64)
    for h in range(2):
        i,j,z=2*h*k,(2*h+1)*k,n+h
        A[i,j]=0
        K[i,j]=K[j,i]=0
        A[j,z]=A[z,i]=1
        A[z,j+1:j+k-r]=1
        l=(j+k)%n
        A[z,l:l+k]=1
    assert free(A,3)
    return A,np.pad(K,((0,2),(0,2))),5*D


one=interval(1,0)

def codes(A):
    return tuple(sum(int(x)<<i for i,x in enumerate(r)) for r in A)

def prime17(r):
    A=planted(r)[0]
    k=3*r+1
    for j in (0,1):
        A[2*j*k+r+1:(2*j+1)*k,4*k+j]=1
    return A

def easy(A):
    for r in A:
        J=np.flatnonzero(r)
        G=A[np.ix_(J,J)]
        if (G & reach(G,len(G)).T).any():return False
    return True

def bad(A):
    return bool(((A.sum(1)>0)&((A*(A@A.T==0)).sum(1)==0)).any())

def lp(*args,**kw):
    return linprog(*args,**kw,method="highs-ds",options={"threads":1,"parallel":False})

def primitive(w):
    d=gcd(*map(int,w))
    return np.array([int(i)//max(1,d) for i in w],dtype=object)

def approx(v,den):
    f=[Q(float(x)).limit_denominator(den) for x in v]
    l=lcm(*(x.denominator for x in f))
    return np.array([int(x*l) for x in f],dtype=object)

def unique(M,rhs):
    x,d=sp.Matrix(M).to_DM().solve_den(sp.Matrix(rhs).to_DM())
    s=1 if d>0 else -1
    return np.array([s*int(v) for v in x.to_Matrix()],dtype=object),abs(int(d))

def vertex(L,E,v):
    # v[0] = 1. Every sign is checked again with Python integers.
    def valid(w):
        return w[0]>0 and min(w)>=0 and min(L@w,default=0)>=0 and not any(E@w)
    for den in (1000,1000000):
        w=approx(v,den)
        if valid(w):return primitive(w)
    for tol in (1e-8,1e-10,1e-6):
        J=np.flatnonzero(v>tol)
        rows=np.vstack((E,L[abs(L@v)<tol]))[:,J]
        M=rows[qr(rows.T,pivoting=True,mode="economic")[2][:len(J)-1]]
        M=np.vstack([np.eye(1,len(J),dtype=np.int64),M])
        try:
            x,d=unique(M,sp.eye(len(J))[:,0])
        except (sp.polys.matrices.exceptions.DMError,ValueError):
            continue
        w=np.zeros(len(v),dtype=object)
        w[J]=x
        if valid(w):return primitive(w)
    raise AssertionError("primal reconstruction failed")

def dual(L,E,d):
    # Prove d.w <= 0 on w>=0, Lw>=0, Ew=0.
    n=len(L)
    H=np.vstack((L,E))
    rhs=-d.astype(object)
    def good(z,D):
        return D>0 and min(z[:n],default=0)>=0 and max(z@H-D*rhs)<=0
    for j in range(3):
        cost=np.r_[np.ones(n) if j==0 else np.random.default_rng(j).uniform(1,2,n),np.zeros(len(E))]
        sol=lp(cost,H.T,-d,bounds=[(0,None)]*n+[(None,None)]*len(E))
        if not sol.success:continue
        for den in (10000,10000000):
            z=approx(np.r_[1,sol.x],den)
            if good(z[1:],z[0]):return z[1:],z[0]
        for tol in (1e-8,1e-10,1e-6):
            J=np.flatnonzero(abs(sol.x)>tol)
            T=H[J].T
            U=T[abs(H.T@sol.x+d)<tol]
            if not len(J):
                if max(d)<=0:return np.zeros(len(H),dtype=object),1
                continue
            ix=qr(U.T,pivoting=True,mode="economic")[2][:len(J)]
            try:
                x,D=unique(U[ix],-d[abs(H.T@sol.x+d)<tol][ix])
            except (sp.polys.matrices.exceptions.DMError,ValueError):
                continue
            z=np.zeros(len(H),dtype=object)
            z[J]=x
            if good(z,D):return z,D
    raise AssertionError("no exact dual recovered")


def forms(A,q):
    n=len(A)
    I=np.eye(1+2*n,dtype=np.int64)
    b,x,y=I[0],I[1:1+n],I[n+1:]
    h=q-2
    return b,x,y,b-y.sum(0),q*A@x+y-b,h*A.T@y-gap(A)@x

def solve(L,E,d,weak=False):
    # d = threshold minus total prices. Weak tests include d>=0 in L.
    r=lp(-d[1:],-L[:,1:],L[:,0],E[:,1:],-E[:,0])
    if r.success and (weak or d[0]-r.fun>1e-8):
        w=vertex(L,E,np.r_[1,r.x])
        if weak or d@w>0:return w
    target=np.eye(1,len(d),dtype=np.int64)[0] if weak else d
    dual(L,E,target)
    return None

def raw(A,q):
    n=len(A)
    h=q-2
    b,x,y,d,s,f=forms(A,q)
    # Uniform (11), then general Farkas verification.
    if max((q*A+np.eye(n,dtype=np.int64)).sum(1))<=n and min(gap(A).sum(1)-h*A.sum(0))>=0:
        return None
    L=np.vstack([s,f])
    E=np.empty((0,len(b)),dtype=np.int64)
    return solve(L,E,d)

def check_witness(A,q,w):
    b,x,y,d,s,f=forms(A,q)
    n=len(A)
    t=w[0]
    p=x@w
    v=y@w
    assert t>0 and min(w)>=0 and d@w>0 and min(f@w)>=0 and min(s@w)>=0
    return (int(t),list(p),list(v),max(f@w)>0,max(q*p)>t,
            any((v>0)&(s@w>0)),Q(int(d@w),int(t)))

def hard():
    yield from named()
    for k,A in fixtures():yield k,3,A
    yield 'Prime102',3,prime17(8)
    yield 'short',3,masks((514,1028,520,1025,293,330,389,282,15,160,80))
    for b in (275,283):yield 'seed'+str(b),3,masks((64,65,779,275,35,7,128,828,19,b))
    yield 'restored',3,masks((64,64,1803,1299,1059,1031,128,828,1043,1299,67))
    for q in range(3,7):
        yield 'tight',q,interval(q*4+1,4)
        yield 'path',q,paths(q)
        yield 'product',q,lex(interval(q+1),[interval(q+1)]*(q+1))

def paths(q):
    A=np.zeros((2*q+1,2*q+1),dtype=np.int64)
    for i in range(2*q):A[i,i+1]=1
    A[q:2*q,0]=1
    A[2*q,:q]=1
    return A

def hard_lab():
    C=Counter()
    seen=set()
    for name,q,A in hard():
        if (q,A.tobytes()) in seen:continue
        seen.add((q,A.tobytes()))
        assert free(A,q),name
        w=raw(A,q)
        C['tested']+=1
        if bad(A) and len(A)<=110 and prime(A):C['prime with sinkless row']+=1
        if w is not None:
            print("FAILED RAW",name,q,check_witness(A,q,w),flush=True)
            C['failed']+=1
            assert name=="Relax14"
            ray=np.array([6]+[0]*8+[2,1,2,1,2,1]+[2*int(i in (4,7)) for i in range(14)],dtype=object)
            assert check_witness(A,q,ray)[3:6]==(True,False,True)
    assert C==Counter({'tested':71,'prime with sinkless row':14,'failed':1})
    print("Frontier, controls",C,flush=True)


def ramp(q):
    m=q+1
    A=np.kron(np.eye(2,dtype=np.int64),interval(m))
    A[0,m]=1
    for j in range(q-1):A[m+j,1:j+3]=1
    for j in (q-1,q):
        A[m+j,:m]=1
        A[m+j,2]=0
    return A


def ramp_check(q):
    A=ramp(q)
    h=q-2
    m=q+1
    assert free(A,q) and easy(A) and reach(A,len(A)).all()
    w=np.array([q*h]+[h]*m+[0]*(2*m)+list(range(q-2,0,-1))+[1,1,h],dtype=object)
    assert check_witness(A,q,w)[3:6]==(True,False,True)
    for b in (1,3):
        G=lex(A,[np.triu(np.ones((b,b),dtype=np.int64),1)]*(2*m))
        X=np.zeros(2*m*b,dtype=np.int64)
        Z=X.copy()
        X[b-1:m*b:b]=1
        Z[m*b::b]=1
        assert free(G,q) and easy(G) and min(G.sum(1))>=b
        assert max(X+G.T@X+(q-1)*G@Z)<=sum(X)
        assert max(Z+G@Z+(q-1)*G.T@X)<=sum(Z)
        lift=np.zeros(1+4*m*b,dtype=object)
        lift[0]=w[0]
        lift[1::b]=w[1:]
        check_witness(G,q,lift)
    for r in range(1,q+2):
        for j in range(q+1):
            V=[0]+list(range(r,q+1))+list(range(m,m+j+1))
            G=A[np.ix_(V,V)]
            if not reach(G,len(G)).all():continue
            O=[set(np.flatnonzero(v)) for v in G]
            Y={i for i,o in enumerate(O) if any(not (u & v) and u|v<=o for u,v in combinations(O,2))}
            size=j+2-r
            assert size>=0
            if size>=3:
                assert V.index(m+j-1) in Y and set(np.flatnonzero(G[:,V.index(m+j)]))=={V.index(m+j-1)}
            elif size==0:
                assert len(G)==m and min(G.sum(1))==max(G.sum(1))==1
            elif size==1:
                a,b=V.index(m+j),V.index(r%m)
                assert all(G[u,a]==G[u,b] for u in range(len(G)) if u not in (a,b))
            else:
                u,v,w=V.index(m+j-1),V.index(m+j),V.index(j)
                assert v in Y and not gap(G)[np.ix_([u,v,w],[u,v,w])].any()
                assert all(G[l,w]==G[l,u]+G[l,v] for l in range(len(G)) if l!=v)


def Qtest(A):
    b,x,y,d,_,_=forms(A,3)
    s=x+3*A@x-b
    E=x+3*gap(A)@x-y-3*A.T@y
    L=np.vstack((b-x,s,d))
    w=solve(L,E,d)
    if w is None:return 0,0,0,0
    batch=[]
    dead=0
    singles=0
    for u,v in zip(s,y):
        uok=u@w==0 or solve(L,np.vstack((E,u)),d,True) is not None
        vok=v@w==0 or solve(L,np.vstack((E,v)),d,True) is not None
        if not uok:batch.append(v)
        if not vok:batch.append(u)
        if not uok and not vok:dead+=1
    assert batch,('all flexible',codes(A),list(w))
    assert solve(L,np.vstack([E]+batch),d) is None,('survivor',codes(A))
    for l in batch:
        if solve(L,np.vstack([E,l]),d) is None:
            singles=1
            break
    return 1,len(batch),int(dead>0),singles

def orbits(n,p,q,rng):
    A=interval(n)
    for k in rng.permutation(n*n):
        i,j=divmod(int(k),n)
        if i==j or A[i,j]:continue
        B=A.copy()
        for l in range(0,n,p):B[(i+l)%n,(j+l)%n]=1
        if free(B,q):A=B
    assert np.array_equal(A,np.roll(A,(p,p),axis=(0,1)))
    return A

def edit(A,q,rng):
    G=A.copy()
    for _ in range(int(rng.integers(1,4))):
        if rng.integers(2):G=G.T.copy()
        i,j=map(int,rng.choice(len(A),2,replace=False))
        G[j,reach(G,q-2)[:,i]]=0
        G[i,j]=1
    if rng.integers(4)==0:G[rng.integers(100,size=G.shape)<9]=0
    return saturate(G,q,rng)

def acyclic_sweep():
    A=masks((1022,100,488,1008,2016,448,384,768,512,1024,2050,4198,495))
    w=np.array([64,0,12,0,0,0,16,0,0,16,16,14,0,0,
                6,0,0,0,8,0,0,0,0,8,16,15,7],dtype=object)
    assert free(A,4) and easy(A) and check_witness(A,4,w)[3:]==(True,False,True,Q(1,16))
    rng=np.random.default_rng(391041)
    stats=Counter()
    tested=set()
    for q in (3,4,5,6):
        for n in (2*q+3,3*q+1,4*q+2,5*q+1,6*q+4):
            for j in range(15):
                H=interval(n,1 if j%2 else (n-1)//q)
                if j%2==0:H[rng.integers(100,size=H.shape)<22]=0
                A=saturate(H,q,rng)
                # Remove a cycle edge inside a cyclic row, at random among
                # all offending rows, until every outgoing set is acyclic.
                while not easy(A):
                    for u in rng.permutation(n):
                        J=np.flatnonzero(A[u])
                        V=A[np.ix_(J,J)]
                        edges=np.argwhere(V & reach(V,len(J)).T)
                        if len(edges):
                            i,k=edges[rng.integers(len(edges))]
                            A[J[i],J[k]]=0
                            break
                for G in (A,A*(rng.integers(100,size=A.shape)>12)):
                    key=(q,codes(G))
                    if key in tested:continue
                    tested.add(key)
                    assert free(G,q) and easy(G)
                    stats['samples']+=1
                    stats['strong']+=int(reach(G,n).all())
                    W=raw(G,q)
                    if W is not None:
                        stats['fail']+=1
                        stats['q3 failure']+=int(q==3)
                        if stats['fail']==1:print('acyclic sample failure',q,codes(G),check_witness(G,q,W))
    assert stats['samples']==599 and stats['strong']==335 and stats['fail']==11
    assert not stats['q3 failure']
    print('Acyclic sweep outside the constructed obstruction',stats,flush=True)

def conditioned_sweep():
    example=masks((6,4,0,23,103,455,391,271,15,511))
    assert free(example,3)
    strict,count,dead,single=Qtest(example)
    assert strict and count>1 and not dead and not single
    rng=np.random.default_rng(391042)
    data=Counter()
    seen=set()
    def evaluate(A,label):
        assert free(A,3)
        if codes(A) in seen:return 0
        seen.add(codes(A))
        data['tested']+=1
        data[label]+=1
        s,batch,dead,single=Qtest(A)
        data['strict']+=s
        data['both empty']+=dead
        data['single implication']+=single
        if prime(A):
            data['prime']+=1
            data['strict prime']+=s
        if not s:return 0
        if not dead and not data['no dead example']:
            data['no dead example']=1
            print('One-round exclusion without a double-empty pair',codes(A),flush=True)
        if not single and not data['multi example']:
            data['multi example']=1
            print('Requires multiple implications',codes(A),flush=True)
        return 1000-10*batch-100*dead-25*single

    for n in range(10,21):
        for p in (1,2,3):
            if n%p==0:
                for _ in range(5):evaluate(orbits(n,p,3,rng),'orbits')
        for _ in range(7):
            A=saturate(interval(n),3,rng)
            evaluate(A,'random')
            evaluate(edit(A,3,rng),'edited')
            m=int(rng.integers(4,8))
            J=1+rng.multinomial(n-m,np.ones(m)/m)
            G=lex(saturate(interval(m),3,rng),
                  [interval(v,(v-1)//3) if v>=4 else np.triu(np.ones((v,v),dtype=np.int64),1) for v in J])
            evaluate(G,'blowups')
            evaluate(edit(G,3,rng),'edited')
        for v in (2,3,4):
            if n%v or n//v<4:continue
            U=saturate(interval(n//v),3,rng)
            for _ in range(4):
                G=np.kron(U,np.ones((v,v),dtype=np.int64))
                G[rng.integers(100,size=G.shape)<30]=0
                evaluate(G,'lifts')
        # Anneal toward fewer forced implications, favoring strict columns
        # with no pair empty on both faces.
        for b in (275,283):
            seed=masks((64,65,779,275,35,7,128,828,19,b))
            sizes=rng.multinomial(n-10,np.ones(10)/10)+1
            A=lex(seed,[np.triu(np.ones((m,m),dtype=np.int64),1) for m in sizes])
            score=evaluate(A,'annealed')
            for it in range(14):
                G=edit(A,3,rng)
                trial=evaluate(G,'annealed')
                if trial>=score or rng.integers(100)<24-it:
                    A,score=G,trial
    assert data['tested']==727 and data['strict']==273 and data['both empty']==37
    assert data['prime']==192 and data['strict prime']==2 and data['single implication']==118
    print("Original round, exact stress",data,flush=True)


def pd(M):
    return all(M[:j,:j].det(method="domain-ge")>0 for j in range(1,M.rows+1))

def fractional():
    n=6
    e=sp.ones(n,1);J=e*e.T;I=sp.eye(n)
    N=sp.zeros(n)
    for i in range(4):N[i,(i+1)%4]=2999
    for i,j in [(4,0),(3,4),(5,2),(1,5)]:N[i,j]=3000
    N[4,1]=N[0,5]=1067
    N[2,4]=N[5,3]=1056
    N[4,5]=600
    N=N/1000
    assert min(N)>=0 and max(N)==3 and N.multiply_elementwise(N.T)==sp.zeros(n)
    perm=[1,0,3,2,5,4]
    assert N.extract(perm,perm)==N.T and (N**3).trace()>0
    K=I+N-J
    H=K.inv()
    G=3*(J-I)-N-N.T
    M=I-J/5-2*(H+H.T)
    assert min(H)>0 and min(G)>=0
    x=H.T*(I[:,4]-2*I[:,5])
    z=H*(I[:,5]-2*I[:,4])
    assert min(x)>0 and min(z)>0 and sum(x)==sum(z)
    assert K.T*x+2*K*z==-3*I[:,4] and 2*K.T*x+K*z==-3*I[:,5]
    game=(I+N/3-J).row_join(2*N/3).col_join((2*N.T/3).row_join(I+N.T/3-J))
    assert min(game.inv()*sp.ones(12,1))>0
    P=H*e/(1+sum(H))
    assert sum(P)<1 and (I+N)*P==e and P.dot((I+G)*P)<1
    lam=H.T*e/(1+sum(H))
    assert (I+N.T)*lam==e and sum(lam)==sum(P)
    for c,d in [(1,1),(2,1),(1,3),(4,5)]:
        f=(c*P-2*d*lam).applyfunc(lambda a:max(a,0))
        g=(d*lam-2*c*P).applyfunc(lambda a:max(a,0))
        assert (2*(c+d)*(1-sum(P))*sum(x)+f.dot((I+N)*z)
                +g.dot((I+N.T)*x)<=sum(f+g)*sum(x))
    best=None
    for B in (N,N.T):
        C=I+B-J
        G0=B.T*B+G-(B.T*e)*(B.T*e).T/5
        assert G0==C.T*M*C
        assert pd(G0[:5,:5]) and G0.det()<0 and min(-G0.inv())>0
        for i in range(n):
            J0=[j for j in range(n) if j!=i]
            assert pd(G0.extract(J0,J0))
        for k in range(2,n):
            for Y in combinations(range(n),k):
                D=B.extract(Y,Y)
                E=G.extract(Y,Y)
                for choices in product([0,1],repeat=k):
                    T=[j for j in range(k) if choices[j]]
                    V=D[T,:]
                    R=E+V.T*V
                    if not pd(R):continue
                    w=R.inv()*V.T*sp.ones(len(T),1)
                    if min(w)<=0:continue
                    y=sp.ones(k,1)-D*w
                    if not all((r>=0)==bool(a) for r,a in zip(y,choices)):continue
                    u=y.applyfunc(lambda v:max(0,v))
                    value=u.dot(u)+w.dot(E*w)
                    assert value==sum(u)>1
                    if best is None or value<best:best=value
    assert best==sp.Rational(51841668443785809118082125918,51840463397318029836574221511)
    print("Fractional oriented model, minimum tested interior cost",best,flush=True)

def qp(A,q,w):
    # Exact minimum over feasible destination marginals by affine corrections
    # on the convex hull of deterministic assignments.
    x=sp.Matrix(list(map(int,w)))
    x=x/sum(x)
    C=x.dot(sp.Matrix(gap(A))*x)/(q*(q-2))
    c=sp.Matrix(A)*x
    n=len(A)
    R=reach(A,q-2)
    J=[list(map(int,np.flatnonzero(r))) for r in R]
    def expose(g):
        z=sp.zeros(n,1)
        for i,U in enumerate(J):
            z[min(U,key=lambda j:g[j])]+=x[i]
        return z
    if not C:
        z=expose(c)
        assert z.dot(c)==0
        return 0
    H=C*sp.eye(n)+c*c.T
    D=[expose(c)]
    p=sp.ones(1,1)
    while True:
        X=sp.Matrix.hstack(*D)
        u=X*p
        val=u.dot(H*u)
        a=expose(H*u)
        if a.dot(H*u)>=val:
            assert min(p)>=0 and sum(p)==1 and sum(u)==1
            assert a.dot(H*u)==val<=C
            return C-val
        D.append(a)
        p=p.col_join(sp.zeros(1,1))
        while True:
            X=sp.Matrix.hstack(*D)
            G=X.T*H*X
            r=G.inv()*sp.ones(len(D),1)
            r=r/sum(r)
            if min(r)>0:
                p=r
                break
            step=min(p[i]/(p[i]-r[i]) for i in range(len(p)) if r[i]<=0 and p[i]>r[i])
            p=p+step*(r-p)
            D=[d for d,u in zip(D,p) if u>0]
            p=sp.Matrix([u for u in p if u>0])

def radius_lab():
    rng=np.random.default_rng(393)
    checks=0
    for q in (5,6):
        A=paths(q)
        n=len(A)
        for w in [np.ones(n,dtype=int),np.eye(n,dtype=int)[-1]+np.eye(n,dtype=int)[q],
                  np.eye(n,dtype=int)[-1]+np.eye(n,dtype=int)[0]]+[
                     rng.integers(1,31,n)**j for j in (1,2,4) for _ in range(5)]:
            qp(A,q,w)
            checks+=1
    for q in (5,6,7,11,19):
        A=paths(q)
        h=q-2
        w=np.zeros(len(A),dtype=np.int64)
        w[q:q+h]=2
        w[q+h:2*q]=3
        p=np.zeros(len(A),dtype=np.int64)
        p[:h]=1
        R=reach(A,h)
        assert free(A,q) and easy(A) and R[np.ix_(w>0,p>0)].all()
        D=2*(q+1)*h
        W=w*h
        P=p*(2*(q+1))
        assert sum(W)==sum(P)==D
        u=(A.T@P)[:,None]+(A@W)[None,:]
        assert min((4*(gap(A)@W)[:,None]*(D-P)[None,:]-q*h*u*u)[R])>=0
    h,L,m,p,r=sp.symbols('h L m p r')
    q=h+2
    Q0=q*h-3
    D=h*h+3*h-2
    rho=m*m+r*r/(h+1)+(h+1)/h*(p-r/(h+1))**2
    f=h*(h+1)*L**2-2*(h-1)*L*(r+m)-2*L*(p+m)+(r+m)**2-q*h+Q0*rho+m*m
    A=h*(h+1)-h/((h+1)*Q0)-h**4/((h+1)*D)
    V=h-h*h/D
    C=q*h-1-(h+1)/D
    p0=(r+h*L/Q0)/(h+1)
    r0=(h*h*L-(h+1)*m)/D
    assert sp.cancel(f.subs(p,p0).subs(r,r0)-(A*L**2-2*V*m*L+C*m*m-q*h))==0
    assert sp.cancel(A-h*h-h/(h+1)*((4*h*h+h-2)/D-1/Q0))==0
    d=1-m
    z=(h*h+sp.Rational(3,2))*(1+2*d/h+3*d*d/h**2)-(2*h-1)*m*(1+(1/h+1/h**2)*d)+(q*h-sp.Rational(5,4))*m*m-q*h
    M=sp.Rational(9,2)+3/h+9/(2*h*h)
    N=4*h+7+4/h+8/h**2
    P=h*h+2*h+sp.Rational(15,4)+1/h+7/(2*h**2)
    assert sp.cancel(z-M+N*m-P*m*m)==0
    assert sp.cancel(4*M*P-N*N-(2*h*h-8*h+sp.Rational(57,2)-21/h+29/(2*h*h)-4/h**3-1/h**4))==0
    def positive(poly):
        return min(sp.Poly(sp.expand(sp.cancel(poly).subs(h,h+3)),h).all_coeffs())>=0
    for a in (4*h*(q+1)**2-q*(2*q-1)**2,16*(q-3)*(q+1)-9*q*h,
              6*(4*h*h+h-2)-13*D,D-4*(h+1),2*h*h-D,
              (4*M*P-N*N)*2*h**4,4*(h-1)-q):
        assert positive(a)
    print('Radius constants and exact marginal minima',checks,flush=True)

def branch_checks():
    # Random missing joins with a protected spine on the second side.
    rng=np.random.default_rng(3907)
    for q in (5,6,9,13):
        h=q-2
        for cut in (0,1,h-2,h-1,q):
            n=3
            arms=[]
            for a,b in ((0,1),(1,2)):
                for d in (q,q+2):
                    layers=[[a]]
                    for _ in range(d-1):
                        w=int(rng.integers(1,5))
                        layers.append(list(range(n,n+w)))
                        n+=w
                    arms.append(layers+[[b]])
            A=np.zeros((n,n),dtype=np.int64)
            A[1:3,0]=1
            for j,layers in enumerate(arms):
                for t,(U,V) in enumerate(zip(layers,layers[1:])):
                    if j<2 and t==cut:continue
                    A[np.ix_(U,V)]=rng.integers(0,2,(len(U),len(V)))
                    A[U[0],V[0]]=1
                for U in layers[1:-1]:
                    if j<2:A[2,U]=1
                    else:A[U,0]=1
            assert easy(A) and free(A,q)
            R=reach(A,h)
            W=np.zeros(n,dtype=np.int64)
            P=W.copy()
            D=2*(q+1)*h
            for j,U in enumerate(arms[2][:h+2]):W[U[0]]=h*(2 if j<h else 3)
            if cut<h-1:
                P[arms[0][cut][0]]=D
            else:
                for U in arms[0][:h]:P[U[0]]=2*(q+1)
            assert sum(W)==sum(P)==D and R[np.ix_(W>0,P>0)].all()
            U=(A.T@P)[:,None]+(A@W)[None,:]
            assert min((4*(gap(A)@W)[:,None]*(D-P)[None,:]-q*h*U*U)[R])>=0
    print('Branching and merging move checks passed',flush=True)



def short_checks():
    for l,B0,last in [(4,2,Q(4,9)),(5,2,Q(16,27)),(5,3,Q(32,81))]:
        a=Q(9*B0,4*l)
        e=Q(2*(l-1),3*l)-a/9
        d=(1-Q(4,l))/3+4*a/9
        assert 2*e+2*a/3==1+d and Q(2,l)+2*d==e+a
        for b in range(B0+1):
            m=min((1+d-Q(b,l))/(2*a),1+(e-Q(2*b,l))/a)
            assert m==Q(8*(l-1)+6*(B0-b),27*B0)
        assert m==last
        assert Q(4*B0,l)-1>1-Q(2,l)-Q(B0,2*l)
        groups=list(combinations(range(l),B0))
        n=2*l+1+len(groups)
        A=np.zeros((n,n),dtype=np.int64)
        A[:l,:l]=A[l:2*l,l:2*l]=interval(l)
        A[l:2*l,2*l]=1
        A[2*l,:l]=1
        for j,G in enumerate(groups,2*l+1):
            A[list(G),j]=1
            A[j,l:2*l]=1
        assert free(A,3)
        if B0==2:
            x=np.zeros(n,dtype=np.int64)
            z=x.copy()
            x[:l]=2
            z[:l]=1
            z[2*l]=l
            assert max(x+A.T@x+2*A@z)<=sum(x)
            assert max(z+A@z+2*A.T@x)<=sum(z)
    print("Predecessor and half-contact checks passed",flush=True)

def layer_checks():
    e,T,D,R,U,X,W,P,Q0,V=sp.eye(10).columnspace()
    E=R+3*X-P-3*W
    F=U+3*(T+D)-Q0-3*P
    for theta,kappa,coeff,constant,extra in [
      (1,1,[99,63,123,39,84,80],324,179*D),
      (sp.Rational(1,2),sp.Rational(3,4),[96,68,108,56,84,80],328,4*R+7*X+128*D)]:
        col=[theta*T+3*R-e,R+3*U-e,U+3*X-e,X+3*(T+D)-e,
             V+3*Q0-kappa*X-3*R,3*V-D-3*U]
        assert 324*(W+P+Q0+V)-constant*e==sum((a*b for a,b in zip(coeff,col)),sp.zeros(10,1))-108*E-72*F+extra
    q,n,r=sp.symbols('q n r')
    b=1+q*r
    assert sp.expand(n*((q-2)+q*(n-1-2*r))-(q-2)*b*b-(n-b)*(q*n+(q-2)*b))==0
    for n in (7,15):
        A=np.triu(np.ones((n,n),dtype=np.int64),1)
        assert Qtest(A)==(1,n-1,0,0)
    print("Layer identities and simultaneous price checks passed",flush=True)

def joint_checks():
    # Independent checks of (2)-(4) on complementary data, both signs of delta.
    for q,i,rows in [(3,2,(14,60,120,112,448,448,896,513,513,3)),
         (4,7,(28,28,56,112,480,960,1920,3840,3584,7168,30720,61440,57347,32775,32775,15)),
         (3,1,None)]:
        h=q-2;k=q-1
        if rows is None:
            B=sp.Matrix([[1,sp.Rational(75,76)],[sp.Rational(27,19),sp.Rational(13203,11552)]])
        else:B=sp.eye(len(rows))+q*sp.Matrix(masks(rows))
        n=B.rows
        E=sp.eye(n);o=sp.ones(n,1)
        U=B.inv()
        L=(q*o*o.T-B-B.T)/h
        T=U.T*L*U
        s=-sum(T[i,:])/T[i,i]*E[:,i]
        z=U*(o+s);mu=U.T*L*z
        assert min(z)>0 and min(mu)==mu[i]==0 and s[i]>0
        v=z+h*mu
        assert B.T*v==(q*sum(z)-1)*o-s and L*v==q*sum(mu)*o-B*mu
        assert v.dot(L*v)==sum(mu)*(q*sum(z)-1)**2-2*q*sum(mu)*z[i]*s[i]
        if rows is not None:
            rho=(B[:,i]-E[:,i])/sum(B[:,i]-E[:,i])
            assert min(B.T*(v+s[i]*rho/q)-(q*sum(z)-1)*o)>=0
            rev=v+s[i]*rho/q
            assert rev.dot(L*rev)-sum(mu)*(q*sum(z)-1)**2==(
                2*s[i]*(sum(mu)*(1-q*z[i])-rho.dot(B*mu)/q)+s[i]**2*rho.dot(L*rho)/q**2)
        for j in range(n):
            a,b,c=E[:,j]+o,2*E[:,n-j-1],(j+1)*E[:,i]
            D=sum(a-b)
            bx=b[i]*E[:,i]
            cx=B.T*(a-b)-h*L*(b+c)+k*bx
            cy=-D*o+h*B*(b+c)-k*bx-sp.Rational(k,q)*c
            N=-cx-q*cy.applyfunc(lambda u:max(0,u))
            val=(1-sum(mu))*D+s.dot(a)+(k*z-s).dot(bx)
            assert val==z.dot(cx)+mu.dot(cy)
            assert val+z.dot(N)+(q*z-mu).dot(cy.applyfunc(lambda u:max(0,u)))+mu.dot(cy.applyfunc(lambda u:max(-u,0)))==0
            for d in [h*mu,s[i]*U[:,i]/2,-s[i]*U[:,i]/2]:
                xi=E[:,j]/(2*q)
                P=B.T*(h*xi+d)-q*sum(d)*o
                assert h*(B.T*(mu+xi)-L*(z+d))==P+B*d
    # Test a simultaneous cycle increment in the filling lemma.
    A=masks((8,16,32,22,37,11))
    n=len(A);B=sp.eye(n)+3*sp.Matrix(A);L=3*sp.ones(n)-B-B.T
    x=sp.Matrix([1]*3+[20]*3)/60
    y=sp.Matrix([1]*3+[19]*3)/60
    def valid(y):
        sig=B*x-sp.ones(n,1)
        w=B.T*y-L*x
        return (min(sig)>0 and min(3*x-y)>=0 and min(y)>=0 and sum(y)<=1 and
                min(w-sig+2*(x-y))>0 and min(3*w-2*y)>0)
    y=y*sp.Rational(99,100)
    assert valid(y)
    y+=sp.Matrix([0]*3+[1]*3)/300
    assert valid(y) and sum(y)==1
    print('Joint pairing checked',flush=True)

def saturated_checks():
    rng=np.random.default_rng(39918)
    for q in (3,4,5,6):
        for _ in range(7):
            A=saturate(interval(3*q+1),q,rng)
            n=len(A)
            assert free(A,q) and saturated(A,q)
            M=reach(A,q)
            z=sp.Matrix(list(map(int,rng.integers(1,12,n))))/17
            h=q-2
            B=sp.eye(n)+q*sp.Matrix(A)
            L=sp.eye(n)+sp.Rational(q,h)*sp.Matrix(gap(A))
            s=B*z-sp.ones(n,1)
            mu=B.inv().T*L*z
            for i,j in product(range(n),repeat=2):
                if i==j:continue
                inc=bool((A[:,i]<=A[:,j]).all())
                assert inc==bool((A[j]<=A[i]).all())==bool(A[i,j] and not M[j,i])
                if not inc:continue
                D=set(np.flatnonzero(A[:,j]))-set(np.flatnonzero(A[:,i]))-{i}
                E=set(np.flatnonzero(A[i]))-set(np.flatnonzero(A[j]))-{j}
                d=sum(z[l] for l in D);u=sum(z[l] for l in E)
                assert s[i]-s[j]==z[i]+(q-1)*z[j]+q*u
                assert mu[j]+(q-1)*mu[i]+q*sum(mu[l] for l in D)==z[j]-z[i]+sp.Rational(q,h)*(u-d)
                G=A.copy()
                G[i]=A[j];G[:,i]=A[:,j];G[i,i]=0
                G[i,j]=1;G[j,i]=0
                assert free(G,q)
                assert z.dot(sp.Matrix(gap(G)-gap(A))*z)==2*z[i]*(u-d)
    print("Saturated inclusion checks passed",flush=True)

if __name__=="__main__":
    joint_checks()
    saturated_checks()
    for q in (4,5,6,9,13):ramp_check(q)
    fractional()
    radius_lab()
    branch_checks()
    short_checks()
    layer_checks()
    hard_lab()
    acyclic_sweep()
    conditioned_sweep()
    print("All Turn 39 checks passed.",flush=True)

