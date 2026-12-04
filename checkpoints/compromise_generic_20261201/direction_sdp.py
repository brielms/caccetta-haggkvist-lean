"""Test whether the asymptotic direction itself separates, independently of any base case."""
import argparse
from pathlib import Path

import numpy as np
from scipy.sparse import csr_matrix, hstack, vstack

from pair_moments import moments, export_dual
from ray_flags import materialize
from sdp_factors import separate


def run(directions, seconds, out):
    d, h = 13, 16
    origin, width = materialize(d, h)
    baseline = moments(3*d, d, h, None)
    endpoints = [materialize(d+dd, h+dh) for dd, dh in directions]
    assert all(count == width for _, count in endpoints)
    empty = csr_matrix((1, width))
    keys = sorted(set(origin).union(*(set(rows) for rows, _ in endpoints)), key=repr)
    delta = vstack([hstack([rows.get(key, empty) - origin.get(key, empty)
                            for rows, _ in endpoints]) for key in keys], format="csr")
    eqrows = [(key[1], i) for i, key in enumerate(keys) if key[0] == "eq"]
    ubrows = [(key[1], i) for i, key in enumerate(keys) if key[0] == "ub"]
    rows = [dict(mass=0), {}]
    rows[0].update({key: j+1 for j, (key, _) in enumerate(eqrows)})
    rows[1].update({key: j for j, (key, _) in enumerate(ubrows)})
    eq = vstack([csr_matrix(np.ones(delta.shape[1])), delta[[i for _, i in eqrows]]], format="csr")
    ub = delta[[i for _, i in ubrows]]
    gram_ends = [moments(3*(d+dd), d+dd, h+dh, None) for dd, dh in directions]
    grams = {key: hstack([end[key]-start for end in gram_ends],format="csr")
             for key, start in baseline.items()}
    rhs = np.zeros(eq.shape[0])
    rhs[0] = 1
    print(f"pure directions={directions}, samples={delta.shape[1]}", flush=True)
    record, raw, normed, slack = separate(eq, ub, rhs, grams, max(1,3*max(x for x,_ in directions)),
                                          seconds, "CLARABEL", grids=(8,32,128,512,2048))
    if slack is not None and slack > 1e-9:
        export_dual(eq, vstack([ub,*normed],format="csr"), rows, ub.shape[0], record, raw,
                    seconds, out, dict(d=d,h=h,n=3*d,rho=None,k=4,simple=True,points=[],directions=directions))


if __name__ == "__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--direction", type=int, nargs=2, action="append", required=True)
    p.add_argument("--seconds", type=int, default=120)
    p.add_argument("--out", type=Path, required=True)
    a=p.parse_args()
    run(a.direction, a.seconds, a.out)
