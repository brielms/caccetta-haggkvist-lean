"""Re-evaluate the fifteen archived positive-return tables using Python integers."""
import hashlib
import io
import json
import pathlib
import tarfile
from collections import defaultdict

from direct_moments import accumulate
from pair_moments import moments
from root_budget_flags import system
from transfer_case import immutable


def checked(source, rho):
    cert=json.loads(source)
    assert tuple(cert[k] for k in ("n","d","h","rho","k"))==(54,18,20,rho,4)
    assert cert.get("max_returns") is None
    assert all(not cert.get(k) for k in ("underpaid","edge_growth","deletion","second_group",
        "pivot","common_heads","no_rich_return","saturated_zero","completion","max_reach"))
    eq,ub,rows=system(54,18,20,rho,4,cert["simple"],False)
    score=[0]*eq.shape[1]
    for mat,keys,section,signed in ((eq,rows[0],"equalities",True),(ub,rows[1],"inequalities",False)):
        weights=[0]*len(keys)
        for key,v in cert[section]:
            assert signed or v>=0
            assert key!="mass"
            weights[keys[immutable(key)]]=v
        accumulate(score,mat,weights)
    if cert["squares"]:
        grams=moments(54,18,20,rho)
        sums=defaultdict(lambda:[0]*1296)
        for pair,vec,mul in cert["squares"]:
            assert mul>=0 and len(vec)==36
            entries=[(i,v) for i,v in enumerate(vec) if v]
            block=sums[tuple(pair)]
            for i,x in entries:
                for j,y in entries:
                    block[36*i+j]-=mul*x*y
        for pair,block in sums.items():
            accumulate(score,grams[pair],block)
    exact=min(score)
    assert exact>0 and exact==cert["minimum"]
    return dict(rho=rho,witness=not cert["simple"],samples=len(score),squares=len(cert["squares"]),
                minimum=exact,sha256=hashlib.sha256(source).hexdigest())


if __name__=="__main__":
    with tarfile.open("/content/archive.tgz") as tar:
        for rho in range(1,16):
            fn=f"tri18-h20-r{rho}.dual.json" if rho>1 else "tri18-alt-54-20-1-witness.dual.json"
            record=checked(tar.extractfile("./"+fn).read(),rho)
            print(json.dumps(dict(file=fn,**record)),flush=True)
