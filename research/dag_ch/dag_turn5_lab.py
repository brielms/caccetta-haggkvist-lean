"""Turn 5. Offline exact knot tests and rational primal/dual LP checks."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from math import lcm
from dag_lab import solve
import numpy as np
from dag_turn4_lab import (anneal, hard, price, FREE, BEST14, PRIME10, rooted,
                           equalizers, masks, prime, saturated, search, encode,
                           controls, interval, lex, free, ordered_test)


def free_search(steps=1500):
    old=anneal()
    assert len(old)==43
    oldkeys={(key,k) for _,key,k,*_ in old}
    oldvals=[price(*rooted(masks(key),k),FREE)[0] for key,k in sorted(oldkeys)]
    print('replay FREE',len(oldvals),max(oldvals),'kills',sum(v>3 for v in oldvals))
    checked=set()
    hits={}
    def score(A,p,r):
        key=encode(A)
        checked.add(key)
        best=-1
        for k in np.argsort(-r):
            if r[k]<sum(r)-1-1e-8:break
            cut=rooted(A,k)
            h=hard(*cut,False)[0]
            if h<=1/3+1e-8:
                best=max(best,h+2)
                continue
            v=price(*cut,FREE,exact=False)[0]
            hits[key,int(k)]=v
            best=max(best,v)
        return best
    for n in (10,11,12,13,14,15,16,17,19,22,25,31):
        start={10:masks(PRIME10),14:masks(BEST14)}.get(n)
        search(3,n,75331+n,steps,score,lambda *_:None,initial=start)
    vals=[]
    for key,k in sorted(set(hits)-oldkeys):
        A=masks(key)
        p,r=equalizers(A,3)
        assert min(p+r)>0 and p!=r and prime(A) and saturated(A,3)
        cut=rooted(A,k)
        h=hard(*cut)[0]
        v=price(*cut,FREE)[0]
        assert h>Q(1,3)
        vals.append((v,key,k,h,price(*cut)[0]))
    print('FREE search parents',len(checked),'hard',len(hits),'new',len(vals),
          'kills',sum(v[0]>3 for v in vals),'best',max(vals,default=None))
    return vals


def integers(p):
    den=lcm(*(a.denominator for a in p))
    return [int(den*a) for a in p]


def knots(A,k,T,x):
    """All arithmetic in units of integer weights x."""
    O=set(np.flatnonzero(A[k]))
    I=set(np.flatnonzero(A[:,k]))
    Z=set(range(len(x)))-O-I-{k}
    p=sum(x[j] for j in T)
    h={v:sum(x[j] for j in T if A[v,j]) for v in Z}
    R=max(h.values(),default=0)
    for v in I-set(T):
        h[v]=max(0,sum(x[j] for j in T if A[v,j])-p+R)
    t=sorted(set(h.values())|{0})
    shadow={v:max((h[j] for j in h if A[v,j]),default=0)
            for v in O|{j for j in h if h[j]==0}}
    F=[sum(x[v] for v in O)-sum(x[v] for v,a0 in shadow.items() if a0<=a)
       for a in t]
    return t,F,3*p+2*x[k]


def test_path(t,F,C,d):
    """Cost is three times the excess in the paper, in integer units."""
    if len(t)==1:return None
    def cost(a,b):
        return 3*F[a]+t[a]+2*t[b]-C
    dp={0:(-C-3*sum(abs(a) for a in F)-1,())}
    for _ in range(d):
        nxt=dp.copy()
        for i,(m,path) in dp.items():
            for j in range(i+1,len(t)):
                v=max(m,cost(i,j))
                if j not in nxt or v<nxt[j][0]:
                    nxt[j]=(v,path+(j,))
        dp=nxt
    def greedy(limit):
        i=0
        path=[]
        while i+1<len(t):
            j=max((j for j in range(i+1,len(t)) if cost(i,j)<=limit),default=i)
            if j==i:break
            path.append(j)
            i=j
        return tuple(path)
    end=len(t)-1
    m,path=dp[end]
    # Only strict running minima of 3F+a are possible useful starts.
    rec=[0]
    for j in range(1,end):
        if 3*F[j]+t[j]<3*F[rec[-1]]+t[rec[-1]]:rec.append(j)
    rec.append(end)
    def reaches(limit):
        i=0
        for _ in range(d):
            if i==end:return True
            target=max((j for j in rec if j>i and cost(i,j)<=limit),default=i)
            if target==i:return False
            i=target
        return i==end
    assert reaches(m) and not reaches(m-1)
    assert reaches(0)==(m<=0)
    g=greedy(0)
    gs=greedy(m)
    return m,path,g,gs


def terminal(A,T,I):
    if any(A[v,j] for v in T for j in I-set(T)):return False
    for B in (A,A.T):
        S={T[0]}
        for _ in T:
            S|={j for j in T if any(B[v,j] for v in S)}
        if len(S)!=len(T):return False
    return True


def tally(name,A,verbose=True):
    p,r=equalizers(A,3)
    assert free(A,3)
    count=Counter()
    mins={}
    records=[]
    for side,(B,y) in enumerate(((A,p),(A.T,r))):
        x=integers(y)
        den=sum(x)
        for k in range(len(B)):
            I=set(np.flatnonzero(B[:,k]))
            for d in range(2,len(I)+1):
                for T in combinations(sorted(I),d):
                    count['all']+=1
                    t,F,C=knots(B,k,T,x)
                    result=test_path(t,F,C,d)
                    if result is None:
                        count['zeroR']+=1
                        continue
                    m,path,g,gs=result
                    cost=Q(m,3*den)
                    for tag in (['any']+['pair']*(d==2)+['full']*(d==len(I))
                                +['terminal']*terminal(B,T,I)):
                        item=cost,side,k,tuple(map(int,T))
                        mins[tag]=min(item,mins.get(tag,item))
                    count['negative' if m<0 else 'equal' if m==0 else 'positive']+=1
                    count['stall' if not g or g[-1]<len(t)-1 else
                          'long' if len(g)>d else 'success']+=1
                    for tag,q,lim in (('lost',g,0),('lostOpt',gs,m)):
                        if m<=lim and (not q or q[-1]!=len(t)-1 or len(q)>d):
                            count[tag]+=1
                            if not any(a[0]==tag for a in records):
                                records.append((tag,name,side,k,T,x,t,F,C,m,path,q))
                    if d==len(I):
                        old=ordered_test(B,k,[Q(j,den) for j in x],T,True)
                        assert old[0]==cost
    if verbose:
        print(name,'Lambda',1/sum(p),'tally',dict(count))
        print('minima',mins)
        for rec in records:print('difference',rec[0],rec[2],rec[3],tuple(map(int,rec[4])))
    return count,mins,records


def named():
    data={n:A for n,q,A in controls()[5:] if q==3}
    for name,A in [('Mirror14',data['Mirror14']),('Best14',masks(BEST14)),
                   ('Prime10',masks(PRIME10)),('Z31',data['Z31']),
                   ('C7[C4]',data['C7[C4^7]']),('edit31',data['Z31edit']),
                   ('Arc12',data['Arc12']),('Mirror10',data['Mirror10'])]:
        tally(name,A)
    for d in range(2,9):
        count,mins,records=tally('interval'+str(d),interval(3*d+1,d),False)
        print('interval',d,dict(count),mins['full'][0],mins['pair'][0])
        assert mins['full'][0]==0 and count['equal']==(3*d+1)*d*(d-1)


def free_kills():
    G=interval(7,2)
    O=np.array([0,1,1,0,0,0,0],bool)
    I=np.array([1,0,0,0,0,1,1],bool)
    assert prime(G) and saturated(G,3)
    assert hard(G,O,I)[0]==Q(3,7) and price(G,O,I)[0]==3
    assert price(G,O,I,FREE)[0]==Q(37894,12531)
    A=np.zeros((8,8),int)
    A[:7,:7]=G
    A[7,:7]=O
    A[:7,7]=I
    assert saturated(A,3) and not prime(A)
    assert solve((3*A+np.eye(8,dtype=int)).tolist(),[1]*8)[7]==-Q(301,2105)
    B=3*G+np.eye(7,dtype=int)
    v=np.array([0,5089,3265,4267,3873,1869,6699])
    e=np.array([27,0,0,-36,11,9,9])
    assert sum(v[O])==8354 and sum(v[I])>=8354 and sum(v)==3*8354
    assert (B@v+7267*I==27685+172*e).all()
    assert (27685-Q(7267,3))/8354==Q(37894,12531)
    # Each induced family either avoids vertex 3, has the ordinary
    # uniform law, or has the following nonnegative certificate.
    assert sum(e)>0
    for V,z in [([3,4],[0,18]),([1,2,3,4],[0,0,9,18]),
                ([0,3,4,5,6],[6,0,0,21,0])]:
        assert min(e[V]+(B[np.ix_(V,V)]-1)@z)>=0
    total=np.array([0,0,927,0,0,0,0])
    for X,rev,z,lift in [
       (O,False,[9,9,18,0,27,0],[301,0,301,301,0,301,0]),
       (I,False,[18,0,0,9,0],[0,754,906,830,0,1256,2064]),
       (O,True,[0,6,0,9,12,0],[0]*7),
       (I,True,[0,0,8,3,22],[0,1275,0,765,2295,255,0])]:
        V=np.flatnonzero(~X)
        D=G.T if rev else G
        A=np.zeros((1+len(V),)*2,int)
        A[1:,1:]=D[np.ix_(V,V)]
        A[0,1:]=D[X][:,V].all(0)
        A[1:,0]=D[V][:,X].any(1)
        if rev:A=A.T
        C=3*A+np.eye(len(A),dtype=int)
        assert min(np.r_[min(e[X]),e[V]]+(C-1)@z)>=0
        L=np.array(lift)
        assert max((C.T-1)@np.r_[sum(L[X]),L[V]])<=0
        total+=L
    assert total.sum()==12531 and sum(total[I])==4177
    levels=B.T@total
    assert tuple(max(levels[X]) for X in (O,I,~O))==(9124,14385,14385)
    A=masks((134,1036,1048,1584,96,65,131,1294,1598,1137,48))
    cut=rooted(A,1)
    assert prime(A) and saturated(A,3) and prime(cut[0])
    assert solve((3*A+np.eye(11,dtype=int)).tolist(),[1]*11)[1]==-Q(58625,94933)
    assert hard(*cut)[0]==Q(3,7) and price(*cut)[0]==3
    assert price(*cut,FREE)[0]==Q(4102,1353)
    print('FREE certificates',Q(37894,12531),Q(4102,1353))


def area(A,p):
    x=integers(p)
    den=sum(x)
    lhs=rhs=0
    for k in range(len(A)):
        I=set(np.flatnonzero(A[:,k]))
        O=set(np.flatnonzero(A[k]))
        Z=set(range(len(x)))-O-I-{k}
        t,F,C=knots(A,k,I,x)
        area0=sum(f*(v-u) for f,u,v in zip(F,t,t[1:]))
        i=sum(x[v] for v in I)
        o=sum(x[v] for v in O)
        atom=sum(x[v]**2 for v in O)
        f=sum(x[a]*x[b] for a,b in combinations(O,2) if not A[a,b] and not A[b,a])
        G=0
        for u in O:
            L=max(sum(x[w] for w in I if A[v,w]) for v in Z if A[u,v])
            gap=i-sum(x[w] for w in I if A[w,u])-L
            assert gap>=0
            G+=x[u]*gap
        lhs+=x[k]*(2*area0-i*i-atom)
        rhs+=x[k]*(2*(f-G)-(i-o)**2)
    assert lhs==rhs
    return Q(lhs,2*den**3)


def chain_example():
    # s1,s2,k,a1,a2 followed by a square labelled 1,2,1,2.
    D=np.zeros((9,9),dtype=int)
    for i in range(5):
        D[i,i+1:min(5,i+3)]=1
    D[5:,5:]=interval(4)
    for v,j in enumerate((1,2,1,2),5):
        D[v,:j]=1
        D[2+j:5,v]=1
    assert prime(D) and saturated(D,3)
    p,r=equalizers(D,3)
    print('two links',encode(D),*p,'sum',sum(p))
    assert [9064*a for a in p]==[2182,4,2290,730,1528,625,631,625,631]
    return D


def integrals():
    for name,q,A in controls()[5:]:
        if q!=3 or not saturated(A,q):continue
        p,r=equalizers(A,q)
        value=area(A,p),area(A.T,r)
        if name in ('Mirror14','Z31','C7[C4^7]'):print('areas',name,*value)
    for d in range(1,9):
        A=interval(3*d+1,d)
        assert area(A,equalizers(A,3)[0])==0


def two_layers(A,x,k,T):
    """Sufficient two-layer search at Lambda. Assign unused mass to k.
    Use the old demands without crediting the gain at k and allow total
    layer mass at most p. The two-cost minimization is exact for this test."""
    O=set(np.flatnonzero(A[k]))
    I=set(np.flatnonzero(A[:,k]))
    W=set(range(len(A)))-O-set(T)-{k}
    p=sum(x[j] for j in T)
    demands={v:sum(x[j] for j in T if A[v,j]) for v in W}
    H={v for v in W if demands[v]}
    R=max(demands.values(),default=0)
    U=O|(W-H)
    options={}
    # The largest set of senders for a given set of excluded exits suffices.
    pred={v:frozenset(j for j in U if A[j,v]) for v in H}
    unions={frozenset()}
    for S in pred.values():unions|={V|S for V in unions}
    for S in unions:
        G=frozenset(v for v in H if pred[v]<=S)
        options[G]=3*(p+sum(x[j] for j in U-S)-sum(x[j] for j in O))+2*x[k]
    for G1,P1 in options.items():
        m1=max((demands[v] for v in H-G1),default=0)  # required in second
        for G2,P2 in options.items():
            if G1|G2!=H:continue
            a=max((demands[v] for v in H-G2),default=0)
            b=max(m1,R-a)
            if a+b<=p and 2*a<=P1 and 3*a+2*b<=P2:
                return (a,b,G1,G2,P1,P2,p)


def mirror_gain():
    A=next(A for name,_,A in controls() if name=='Mirror14')
    x=integers(equalizers(A,3)[0])
    T=(2,3,8,11)
    k=12
    t,F,C=knots(A,k,T,x)
    assert t==[0,49370,167240,275545,324915] and 3*F[0]>C
    a,b,H,J,P1,P2,p=two_layers(A,x,k,T)
    assert (a,b,H,J)==(49370,324915,{0,1,5,10},{1,5,7,9,10})
    assert a+b==p and (P1-2*a,P2-3*a-2*b)==(324915,68500)
    keep=[v for v in range(len(A)) if v not in T]
    N=len(keep)
    D=np.zeros((N+2,N+2),int)
    D[:N,:N]=A[np.ix_(keep,keep)]
    D[N,N+1]=1
    for j,S in enumerate((H,J),N):
        for h,v in enumerate(keep):
            D[h,j]=int(v in S)
            D[j,h]=int(v not in H|J and not any(A[v,z] for z in S))
    X=np.array([x[v] for v in keep]+[a,b],int)
    scores=X+3*D@X
    assert free(D,3) and X.sum()==sum(x)
    assert min(scores)>=4477292
    assert list(scores[-2:]-4477292)==[324915,68500]
    print('Mirror14 two-layer gain',encode(D),'surplus',*(scores-4477292))


if __name__=='__main__':
    from dag_turn3_lab import negative_cuts
    negative_cuts()
    free_kills()
    chain_example()
    mirror_gain()
    integrals()
    named()
    free_search()
