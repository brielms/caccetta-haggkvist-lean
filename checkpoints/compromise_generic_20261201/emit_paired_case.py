"""Emit the affine four-label kernel checks for a pair of zero-return roots."""
import argparse
import json
from collections import defaultdict
from itertools import combinations_with_replacement
from pathlib import Path
from emit_tag_case import triple_key
from emit_budget_case import lookup_tree
from emit_gram_cache import fin_cases

def generate(src,folder,module):
    cert=json.loads(src.read_text())
    if cert["model"]!="paired-zero-roots" or cert["k"]!=4 or cert.get("squares"):
        raise ValueError("A four-label affine paired certificate is required")
    n,d,h,t=(cert[k] for k in ("n","d","h","t"));z=n-1-d-h
    sizes=(t,d-1-t,d-t,z+t-d,h+t-d,d-t)
    if min(sizes)<4:raise ValueError("This replay admits every four-label multiplicity")
    ns=f"CH.CompromiseGeneric.PairedCases.n{n}d{d}h{h}t{t}"
    folder.mkdir(parents=True,exist_ok=True)
    def write(name,imports,lines):
        contents=[*["import "+x for x in imports],"","set_option maxRecDepth 100000","set_option maxHeartbeats 0",
                  "",f"namespace {ns}","open CH.CompromiseGeneric CH.CompromiseGeneric.Paired","",*lines,"",f"end {ns}",""]
        (folder/(name+".lean")).write_text("\n".join(contents))
    rows=defaultdict(lambda:[0]*11)
    for side in ("equalities","inequalities"):
        for row,val in cert[side]:
            flag,kind,*args=row
            if kind=="out":i=5
            elif kind=="in":i=6
            elif kind=="size":i=args[0];assert 0<=i<5
            elif kind=="budget":i=7+2*args[0]+(args[1]==2)
            else:raise ValueError(kind)
            assert (i<6)==(side=="equalities") and (val>=0 or i<6)
            key=triple_key(flag)
            assert rows[key][i]==0
            rows[key][i]=val
    lines=[f"def frame : Tagged.Frame := ⟨{d},{h},{z}⟩",f"def overlap : Nat := {t}"]
    unique={}
    for vals in rows.values():
        vals=tuple(vals)
        if vals not in unique:
            name=f"w{len(unique)}";unique[vals]=name
            lines.append(f"private def {name} : Row := ⟨"+",".join(map(str,vals))+"⟩")
    entries=sorted((k,unique[tuple(v)]) for k,v in rows.items())
    chunks=[]
    for i in range(0,len(entries),28):
        sub=entries[i:i+28];name=f"chunk{i}"
        lines.append(f"private def {name} (code : Nat) : Row := "+lookup_tree(sub))
        chunks.append((sub[-1][0],name))
    expr="default"
    for end,name in reversed(chunks):expr=f"if code ≤ {end} then {name} code else ({expr})"
    lines.extend(["def weights (code : Nat) : Row := "+expr,"def value := score frame overlap weights",
                  "def pass (a b c d : Nat) := !(a≤b && b≤c && c≤d) || palette value a b c d"])
    write("data",["checkpoints.compromise_generic_20261201.cg_PairedChecks"],lines)
    tuples=list(combinations_with_replacement(range(6),4))
    for colors in tuples:
        tag="".join(map(str,colors));args=" ".join(map(str,colors))
        lines=[f"private theorem b{i} : block value {args} {27*i} 27=true := by decide +kernel" for i in range(27)]
        lines+=fin_cases(27,lambda i:f"b{i}",f"private theorem blocks : ∀ i : Fin 27, block value {args} (27*i.val) 27=true")
        lines.append(f"theorem checked{tag} : palette value {args}=true := parts _ _ _ _ _ blocks")
        write("p"+tag,[module+".data"],lines)
    lines=["private theorem use_palette {a b c d : Nat} (good : palette value a b c d=true) : pass a b c d=true := by simp [pass,good]"]
    def collect(prefix):
        tag="".join(map(str,prefix));args=" ".join(map(str,prefix))
        if prefix!=sorted(prefix):
            rest=" ".join("_" for _ in range(4-len(prefix)))
            return f"(fun {rest} => rfl)" if rest else "rfl"
        if len(prefix)==4:return "use_palette checked"+tag
        child=[collect([*prefix,i]) for i in range(6)]
        rest=list("abcd"[len(prefix):])
        bind=" ".join(rest);calls=" ".join(x+".val" for x in rest)
        name="level"+tag if tag else "checked"
        lines.extend(fin_cases(6,lambda i:child[i],("private theorem " if tag else "theorem ")+name+f" : ∀ {bind} : Fin 6, pass {args} {calls}=true"))
        return name
    collect([])
    write("checks",[module+".p"+"".join(map(str,p)) for p in tuples],lines)
    print(f"{len(rows)} nonzero flags, {len(tuples)} palettes at t={t}",flush=True)

if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("source",type=Path);p.add_argument("folder",type=Path);p.add_argument("module");a=p.parse_args()
    generate(a.source,a.folder,a.module)
