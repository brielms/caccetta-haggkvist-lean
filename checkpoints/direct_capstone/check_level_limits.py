"""Exact quotient certificate for the upper-level obstruction. Run on Colab."""
from fractions import Fraction as F


def data(z, t):
    # 12t+4 slots with edges to the next 4t+1 slots. Fill locally to
    # the largest external degree using the cyclic interval digraph.
    a,b,c,d = z
    x = sum(z)*t
    r = x+max(z)
    deg = [r-x-z[(i+1)%4] for i in range(4)]
    assert all(0 <= 3*k < n for k,n in zip(deg,z))
    den = a*b*c+a*b*d+a*c*d+b*c*d+x*(a*b+a*c+a*d+b*c+b*d+c*d)+sum(z)*x*x+x**3
    h = [den+(c+d+x)*(c*d-a*b+x*(d-b)),den+(a+d+x)*(a*d-b*c+x*(a-c)),
         den+(a+b+x)*(a*b-c*d+x*(b-d)),den+(b+c+x)*(b*c-a*d+x*(c-a))]
    assert min(h)>0 and sum(u*v for u,v in zip(z,h)) == den*sum(z)
    assert all((r-deg[i])*h[i] == x*den + z[i-1]*h[i-1] for i in range(4))
    indeg = [x+z[i-1]+deg[i] for i in range(4)]
    second = [x+z[(i+2)%4]+deg[i] for i in range(4)]
    f = [i+j-2*r for i,j in zip(indeg,second)]
    bins = [n*(3*t+1) for n in z]
    return r,[F(v,max(h)) for v in h],[n*e for n,e in zip(bins,f)],sum(bins),max(indeg)


def certify():
    r,b,B,nb,db = data([8,10,8,11],1)
    R,a,A,na,da = data([8,7,6,7],298)
    assert R == 8352 and r == 48
    m = R//r
    assert R == m*r and (m,na,nb) == (174,25060,148)
    B = [m*m*x for x in B]
    assert b[0] == 1 and b[1] == max(b[1:])
    assert a[1] == 1 and min(a) == a[3]
    assert B[0] < 0 and sum(A)<0
    # Group j contains copies of A whose largest weight is 1-j/1900.
    counts = []
    running = B[0]
    positive = sum(x for x in A if x>0)
    last = F(1)
    levels = list(zip(b,B))
    incoming, outgoing = 0,0
    for j in range(1,31):
        copies = (-9*running)//(10*positive)
        height = F(1900-j,1900)
        assert copies > 0 and height < last
        last = height*min(a)
        assert last > b[1]
        assert running+copies*positive < 0
        levels.extend((height*g,copies*v) for g,v in zip(a,A))
        running += copies*sum(A)
        counts.append(copies)
        assert 1900*height == (1900-j)*b[0]
        incoming += copies*1900
        outgoing += copies*(1900-j)
    assert running+sum(x for x in B[1:] if x>0) < 0
    # Independently check the actual prefix sums.
    scores = {}
    for g,v in levels:
        scores[g] = scores.get(g,0)+v
    total = 0
    worst = B[0]
    for g in sorted(scores,reverse=True):
        total += scores[g]
        worst = max(worst,total)
    assert worst < 0
    # Blow up by K independent twins. Redirect 1900 A arcs and 1900-j B
    # arcs per copy, using a different tail clone per arc but a common
    # receiving clone in each component. Incoming weight is unchanged.
    K = 10**8
    assert K > max(1900,outgoing)
    edits = incoming+outgoing
    error = edits*(2 + K*(R+max(da,m*db)))
    assert worst*K*K+error < 0
    N = K*(m*nb+sum(counts)*na)
    degree = K*R
    assert N > 3*degree
    assert K*na <= N//2 and 4*1900 < degree*K*na
    # In the optional prime extension use a tight 3k+1 cycle in each
    # fiber. For a whole level the error above s^2 times the old score
    # is bounded above by s*3*degree*N.
    k = 10**8
    s = 3*k+1
    assert s*(worst*K*K+error)+3*degree*N < 0
    assert s*N > 3*((s-1)*degree+k)
    print('copies',sum(counts),'levels',len(scores),'largest pre-scaling prefix',worst)
    print('order',K*(m*nb+sum(counts)*na),'degree',K*R,
          'largest post-edit prefix at most',worst*K*K+error)


if __name__ == "__main__":
    certify()
