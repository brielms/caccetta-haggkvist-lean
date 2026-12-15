"""Heuristic stationary level stress test on Colab. Counts are sample visits."""
import numpy as np

from check_period_four import ring


def scores(a, vectors):
    """Compare the stationary selectors on one batch of cyclic block weights."""
    w = vectors / vectors.sum(axis=1,keepdims=True)
    o = w @ a.T
    L = np.eye(len(a))[None,:,:]*o[:,:,None] - a.T[None,:,:]*w[:,None,:]
    L[:,-1] = w
    b = np.zeros((len(w),len(a),1))
    b[:,-1,0] = 1
    g = np.linalg.solve(L,b)[:,:,0]
    assert g.min() > 0
    f = w@a + w@((a@a > 0) & (a == 0)).T - 2*o
    charge = w*f
    idx = np.argsort(-g,axis=1)
    levels = np.take_along_axis(g,idx,axis=1)
    ends = np.diff(np.c_[levels,np.zeros(len(w))],axis=1) < -1.e-10
    totals = np.cumsum(np.take_along_axis(charge,idx,axis=1),axis=1)
    masses = np.cumsum(np.take_along_axis(w,idx,axis=1),axis=1)
    prefix = np.where(ends,totals/masses,-np.inf)
    highest = prefix[np.arange(len(w)),ends.argmax(axis=1)]
    vote = (g > 1+1.e-10).astype(float) + .5*(abs(g-1) <= 1.e-10)
    return np.stack([(charge*g).sum(axis=1), (charge*(g-g.min(axis=1)[:,None])).sum(axis=1),
                     prefix.max(axis=1), highest, (charge*vote).sum(axis=1),
                     charge.sum(axis=1)],axis=1) / np.maximum(1.e-15,abs(f).max(axis=1))[:,None]


def search():
    rng = np.random.default_rng(5261)
    bad = np.zeros(6,dtype=int)
    n = 0
    for r in [2,3,4,5,6,7,8,9,10,11,12,13,14,16,17,20,21,24,25,26]:
        a = ring(3*r+1,r)
        w = 1 + rng.normal(0,.1,size=(224,len(a)))
        for it in range(95):
            if it:
                parents = w[rng.integers(24,size=200)]
                noise = rng.normal(0,1,size=(200,len(a)))
                w[24:] = parents+noise*(rng.random((200,1))**4*.24+1.e-5)
            # Maintain 3*(largest outgoing mass - outgoing mass) < block size.
            o = w@a.T
            scale = .99/np.maximum(1,np.max(3*(o.max(axis=1)[:,None]-o)-(w-1),axis=1))
            w = 1+(w-1)*scale[:,None]
            o = w@a.T
            assert np.all(3*(o.max(axis=1)[:,None]-o) < w)
            v = scores(a,w)
            bad += (v < -1.e-8).sum(axis=0)
            n += len(v)
            if v[:,2].min() < -1.e-8:
                print('candidate',r,w[v[:,2].argmin()].tolist())
                return
            # Retain six challengers per objective, including repeated visits.
            idx = np.concatenate([np.argsort(v[:,j])[:6] for j in [0,1,2,4]])
            w[:24] = w[idx].copy()
    print('visits',n,'negative scores',dict(zip(
        ('stationary','subtract minimum','best level','highest','mean votes','uniform'),
        bad.tolist())))


if __name__ == '__main__':
    search()
