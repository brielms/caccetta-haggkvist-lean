"""Read the exact range of parent/degree slopes admitted by one pooled certificate."""
import argparse
import json
from fractions import Fraction
from pathlib import Path

from ray_flags import materialize


def freeze(key):
    return tuple(map(freeze,key)) if isinstance(key,list) else key


def score(d,h,weights):
    cuts=[key for (side,key),value in weights if side=="square"]
    records,count=materialize(d,h,cuts)
    values=[0]*count
    for key,weight in weights:
        row=records.get(key)
        if row is not None:
            for j,v in zip(row.indices,row.data):
                values[j]+=weight*int(v)
    return values


def run(path):
    data=json.loads(path.read_text())
    d,h=data["d"],data["h"]
    weights=[(freeze(key),value) for key,value in data["weights"]]
    base=score(d,h,weights)
    degree=score(d+1,h,weights)
    parents=score(d,h+1,weights)
    lo,hi=None,None
    for x,y,z in zip(base,degree,parents):
        a,b=y-x,z-x
        if b>0:
            v=Fraction(-a,b)
            lo=v if lo is None else max(lo,v)
        elif b<0:
            v=Fraction(-a,b)
            hi=v if hi is None else min(hi,v)
        elif a<0:
            raise ArithmeticError("No parent slope works for this degree direction")
    print(f"base=({d},{h}) minimum={min(base)} slope_interval=[{lo},{hi}]",flush=True)


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate",type=Path)
    run(parser.parse_args().certificate)
