"""Check exact tagged-certificate slopes and search for one certificate on a degree interval."""
import argparse
import json
from collections import defaultdict
from pathlib import Path

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix, hstack, vstack

from direct_moments import accumulate, export
from rich_profiles import profile
from sdp_factors import separate


def freeze(x):
    return tuple(map(freeze, x)) if isinstance(x, list) else x


def aligned(matrices, labels):
    keys = sorted(set.union(*(set(row) for row in labels)), key=repr)
    out = []
    for matrix, row in zip(matrices, labels):
        zero = csr_matrix((1, matrix.shape[1]), dtype=np.int64)
        out.append(vstack([matrix.getrow(row[k]) if k in row else zero for k in keys], format="csr"))
    return {key: i for i, key in enumerate(keys)}, out


def evaluate(cert, model):
    eq,ub,_,blocks,rows,_,samples = model
    score = [0]*len(samples)
    for matrix, labels, entries in zip((eq,ub),rows,(cert["equalities"],cert["inequalities"])):
        weights = [0]*len(labels)
        for key, value in entries:
            if freeze(key) in labels:
                weights[labels[freeze(key)]] = value
        accumulate(score,matrix,weights)
    coeffs = defaultdict(lambda: [0]*(54*54))
    for pair, vec, weight in cert["squares"]:
        gram = coeffs[tuple(pair)]
        support = [(i,v) for i,v in enumerate(vec) if v]
        for i,x in support:
            for j,y in support:
                gram[54*i+j] -= weight*x*y
    for pair, weights in coeffs.items():
        accumulate(score,blocks[pair],weights)
    return score


def seed_lp(eq,ub,rows,grams,certificate,params,out,seconds,ray,samples):
    # Re-optimize the old integer square directions together with all signed
    # equalities and nonnegative inequalities. A flat limiting score is valid.
    eq_terms=[(k,i) for k,i in rows[0].items() if k!="mass"]
    ub_terms=list(rows[1].items())
    blocks=[eq[[i for _,i in eq_terms]],ub[[i for _,i in ub_terms]]]
    names=[("e",k) for k,_ in eq_terms]+[("u",k) for k,_ in ub_terms]
    distinct=set()
    for pair,w,_ in certificate["squares"]:
        key=(tuple(pair),tuple(w))
        if key in distinct:
            continue
        distinct.add(key)
        vec=np.array(w,dtype=np.int64)
        gram=grams[key[0]]
        bound=int(np.max(abs(vec)))**2*int(np.max(abs(gram).sum(axis=0)))
        if bound>=2**63:
            raise OverflowError("Seed square exceeds int64 coefficient range")
        blocks.append(csr_matrix(-np.asarray(np.outer(vec,vec).ravel()@gram).ravel()))
        names.append(("s",key))
    exact=vstack(blocks,format="csr",dtype=np.int64)
    norms=np.maximum(1,abs(exact).max(axis=1).toarray().ravel())
    columns=exact.T.tocsr()
    target=np.ones(columns.shape[0])
    if ray:
        target[samples:]=0
    normalized=columns.multiply((1/norms)[None,:])
    objective=np.zeros(len(names)+1)
    objective[-1]=-1
    bounds=[(-1,1) if k=="e" else (0,1) for k,_ in names]+[(0,None)]
    result=linprog(objective,A_ub=hstack([-normalized,csr_matrix(target[:,None])],format="csr"),
        b_ub=np.zeros(len(target)),bounds=bounds,method="highs-ipm",
        options={"time_limit":seconds,"primal_feasibility_tolerance":1e-9,"dual_feasibility_tolerance":1e-9})
    print(f"seed squares={len(distinct)} status={result.status} {result.message}",flush=True)
    if not result.success or result.x[-1]<=1e-10:
        return
    print(f"normalized margin={result.x[-1]}",flush=True)
    values=result.x[:-1]/norms
    def candidates():
        for scale in (10**10,10**15,10**20,10**25):
            yield [round(float(x)*scale) for x in values]
        if ray:
            from ray_flags import rational_face
            yield from rational_face(columns[samples:],values/max(abs(values)))
    for weights in candidates():
        score=[0]*exact.shape[1]
        accumulate(score,exact,weights)
        low,end=min(score[:samples]),min(score[samples:])
        print(f"exact first={low} {'slope' if ray else 'last'}={end}",flush=True)
        if low<=0 or (end<0 if ray else end<=0) or any(x<0 and kind!="e" for (kind,_),x in zip(names,weights)):
            continue
        selected={t:[[k,x] for (kind,k),x in zip(names,weights) if x and kind==t] for t in ("e","u","s")}
        cert=dict(params,minimum=low,end_minimum=end,equalities=selected["e"],inequalities=selected["u"],
                  squares=[[p,w,x] for (p,w),x in selected["s"]])
        out.write_text(json.dumps(cert,separators=(",",":"))+"\n")
        print(f"exact region certificate {out}",flush=True)
        return


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("certificate",type=Path)
    p.add_argument("--last",type=int)
    p.add_argument("--rank-bounds",action="store_true")
    p.add_argument("--seed-lp",action="store_true",help="Use the input integer squares and allow zero slope on an infinite ray")
    p.add_argument("--ray",action="store_true")
    p.add_argument("--seconds",type=int,default=220)
    p.add_argument("--out",type=Path)
    a = p.parse_args()
    c = json.loads(a.certificate.read_text())
    assert c["no_reach"] and c["plain_tags"] and c["static"] and not c["charge"]
    first = c["d"]
    last = a.last or first+1
    assert last>first>=6
    models = [profile(3*d,d,d+1,False,True,no_reach=True,static=True,plain_tags=True,rank_bounds=a.rank_bounds) for d in (first,last)]
    assert models[0][-1]==models[1][-1]
    base, end = [evaluate(c, model) for model in models]
    assert min(base)==c["minimum"]
    slopes = [(v-u)//(last-first) for u,v in zip(base,end)]
    assert all(u+(last-first)*m==v for u,m,v in zip(base,slopes,end))
    upper = min((first+(u-1)//(-m) for u,m in zip(base,slopes) if m<0), default=None)
    lower = max([6,*[first-(u-1)//m for u,m in zip(base,slopes) if m>0]])
    print(f"base={first} minimum={min(base)} minimum_slope={min(slopes)} "
          f"exact_degree_interval={lower}..{upper} endpoint={last} margin={min(end)}",flush=True)
    if not a.out:
        return
    def join(pair):
        left,right = pair
        return hstack((left,right-left if a.ray else right),format="csr")
    rows = []
    matrices = []
    for side in (0,1):
        keys, blocks = aligned([m[side] for m in models],[m[4][side] for m in models])
        rows.append(keys)
        matrices.append(join(blocks))
    eq,ub = matrices
    rhs = np.zeros(eq.shape[0])
    rhs[rows[0]["mass"]]=1
    gram = {key:join([m[3][key] for m in models]) for key in models[0][3]}
    params = {key:value for key,value in c.items() if key not in ("equalities","inequalities","squares","minimum")}
    params.update(end=last,ray=a.ray,rank_bounds=a.rank_bounds)
    print(f"search first={first} last={last} ray={a.ray} samples={eq.shape[1]}",flush=True)
    if a.seed_lp:
        seed_lp(eq,ub,rows,gram,c,params,a.out,a.seconds,a.ray,len(base))
        return
    def emit(y,z,psd,scale):
        return export(eq,ub,rows,gram,y,z,psd,scale,a.out,params)
    separate(eq,ub,rhs,gram,3*first-4,a.seconds,"CLARABEL",direct=emit,grids=(16,))


if __name__=="__main__":
    main()
