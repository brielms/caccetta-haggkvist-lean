"""Index exact four-colour certificates and identify uncovered single-partner profiles."""
import argparse
import json
from collections import Counter
from pathlib import Path


def index(directory, output):
    cases = []
    patterns = ("tri17-box-1-*.json","tri17-refine-1-*.json","tri17-narrow-*.json","tri17-bands-1-*.json",
                "tri17-pathband-*.json","tri17-lastpaths-*.json","tri17-rank-*.json","tri17-faces-*.json",
                "tri17-fill-*.json","tri17-deep-*.json")
    for pattern in patterns:
        for path in directory.glob(pattern):
            try:
                data = json.loads(path.read_text())
            except (OSError, ValueError):
                continue
            advanced = ("pivot","limit","reach","parents","root_reach","returns","uniform","aggregate","rank","head_floor","floors")
            if data.get("model")!="fixed-partner" or data.get("shared")!=1 or data.get("layer")!="plain":
                continue
            if any(data.get(key) for key in advanced) or int(data["minimum"])<=0:
                continue
            cases.append([path.name,data.get("low"),data.get("high"),data.get("ports",[])])
    output.write_text(json.dumps(cases))


def profiles():
    for k in range(1,14):
        for b in range(14-k):
            for j in range(k+b,19):
                for a in range(2+b,17):
                    if a+j-k-b<=18:
                        yield (k,b,j,a)


def matches(profile, case):
    _, low, high, ports = case
    k,b,j,a = profile
    if low is not None and not low<=j<=high:
        return False
    counts = {("in",0):k,("in",2):b,("in",3):j-k-b,("out",0):1,("out",2):16-a,("out",3):a}
    return all(l<=counts[direction,group]<=h for direction,group,l,h in ports)


def cover(inputs):
    cases = {c[0]:c for path in inputs for c in json.loads(path.read_text())}
    domain = set(profiles())
    eligible = {name:{p for p in domain if matches(p,c)} for name,c in cases.items()}
    todo = domain.copy()
    take = []
    while todo:
        if not eligible:
            break
        name = max(eligible, key=lambda n:len(eligible[n]&todo))
        area = eligible.pop(name) & todo
        if not area:
            break
        take.append((name,len(area)))
        todo -= area
    print("Exact ordinary tables",len(cases),"covered profiles",len(domain)-len(todo),"of",len(domain))
    print("Greedy cover",take)
    print("Uncovered by paths",sorted(Counter(p[0] for p in todo).items()))
    for key in sorted({p[:3] for p in todo if p[0]>=12}):
        print("missing paths, neutral parents, indegree",*key,"outgoing parents",sorted(p[3] for p in todo if p[:3]==key))


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--index",type=Path)
    p.add_argument("--directory",type=Path,default=Path("/content"))
    p.add_argument("indices",type=Path,nargs="*")
    a=p.parse_args()
    if a.index:index(a.directory,a.index)
    else:cover(a.indices)
