"""Emit independent Lean checks for tagged four-label scores and their integer Gram factors."""
import argparse
import json
from collections import defaultdict
from itertools import combinations_with_replacement
from pathlib import Path
from emit_budget_case import lookup_tree
from emit_gram_cache import emit_blocks, fin_cases


def triple_key(flag):
    (u,b,c),bits=flag
    mode=lambda i,j:((bits>>(3*i+j))&1)+2*((bits>>(3*j+i))&1)
    code=lambda b,c,ub,uc,bc:((6*u+b)*6+c)*27+ub+3*uc+9*bc
    return min(code(b,c,mode(0,1),mode(0,2),mode(1,2)),code(c,b,mode(0,2),mode(0,1),mode(2,1)))


def emit(source,folder,module):
    cert=json.loads(source.read_text())
    if cert["tiers"] or cert["reverse"] or cert["rich_interval"] is not None or not cert["colored"]:
        raise ValueError("This replay checks the two-tier forward certificate with free multiplicity")
    n,d,h=[cert[k] for k in ("n","d","h")]
    ns=f"CH.CompromiseGeneric.TagCases.n{n}d{d}h{h}"
    folder.mkdir(parents=True,exist_ok=True)
    def write(name,imports,lines,sub=""):
        namespace=ns+sub
        result=[*["import "+m for m in imports],"","set_option maxRecDepth 100000",
                "set_option maxHeartbeats 0","",f"namespace {namespace}",
                "open CH.CompromiseGeneric CH.CompromiseGeneric.Tagged CH.CompromiseGeneric.PairMoment","",
                *lines,"",f"end {namespace}",""]
        (folder/(name+".lean")).write_text("\n".join(result))
    weights=defaultdict(lambda:[0]*8); fee=0
    for side in ("equalities","inequalities"):
        for row,val in cert[side]:
            if row=="root_charge":
                assert side=="inequalities" and val>=0
                fee=val;continue
            flag,kind,*tail=row
            if kind=="size":index={0:0,2:1,3:2}[tail[0]]
            elif kind=="budget":index={0:6,2:7}[tail[0]]
            else:index={"out":3,"exact_in":4,"rich_in":4,"in":5}[kind]
            assert (side=="equalities")==(index<5) and (val>=0 or index<5)
            key=triple_key(flag)
            assert weights[key][index]==0
            weights[key][index]=val
    lines=[f"def frame : Frame := ⟨{d},{h},{n-d-h-1}⟩",f"def fee : Nat := {fee}",
           f"def plain : Bool := {str(cert['plain_tags']).lower()}",""]
    unique={}
    for w in weights.values():
        row=tuple(w)
        if row not in unique:
            name=f"w{len(unique)}";unique[row]=name
            lines.append(f"private def {name} : Weights := ⟨"+",".join(map(str,row))+"⟩")
    entries=sorted((k,unique[tuple(w)]) for k,w in weights.items())
    chunks=[]
    for i in range(0,len(entries),28):
        sub=entries[i:i+28];name=f"group{i}"
        lines.append(f"private def {name} (code : Nat) : Weights := "+lookup_tree(sub))
        chunks.append((sub[-1][0],name))
    expr="default"
    for end,name in reversed(chunks):expr=f"if code ≤ {end} then {name} code else ({expr})"
    lines.append("def weights (code : Nat) : Weights := "+expr)
    generic="checkpoints.compromise_generic_20261201.cg_TagChecks"
    write("weights",[generic],lines)
    pair_ids=emit_blocks(cert,6,write,generic,module)
    dat=["def gram (p x y : Nat) : Int := match p with",
         *[f"  | {p} => G{p}.value x y" for p in pair_ids],"  | _ => 0",
         "def value := score frame weights gram fee",
         "def pass (a b c d : Nat) := !(a≤b && b≤c && c≤d) || palette frame plain value a b c d"]
    write("data",[f"{module}.weights",*[f"{module}.g{p}" for p in pair_ids]],dat)
    proof=["def factors (p : Nat) : Factors := match p with",*[f"  | {p} => G{p}.factors" for p in pair_ids],"  | _ => []",
           "def index (p x : Nat) : Nat := match p with",*[f"  | {p} => (G{p}.idx x).val" for p in pair_ids],
           "  | _ => 0","theorem gram_correct : ∀ p x y, gram p x y=dot (factors p) (index p x) (index p y)",
           *[(f"  | {p},x,y => G{p}.exactValue x y" if p in pair_ids else f"  | {p},_,_ => rfl") for p in range(max(pair_ids)+1)],
           f"  | _+{max(pair_ids)+1},_,_ => rfl"]
    write("factors",[f"{module}.data",*[f"{module}.proof{p}" for p in pair_ids]],proof)
    tuples=list(combinations_with_replacement(range(6),4))
    for a,b,c,d0 in tuples:
        tag=f"{a}{b}{c}{d0}"; args=f"{a} {b} {c} {d0}"
        check=[f"private theorem b{i} : block frame plain value {args} {27*i} 27=true := by decide +kernel" for i in range(27)]
        check+=fin_cases(27,lambda i:f"b{i}",f"private theorem blocks : ∀ i : Fin 27, block frame plain value {args} (27*i.val) 27=true")
        check.append(f"theorem checked{tag} : palette frame plain value {args}=true := parts _ _ _ _ _ _ _ blocks")
        write("p"+tag,[f"{module}.data"],check)
    checks=["private theorem of_palette {a b c d : Nat} (good : palette frame plain value a b c d=true) :",
            "    pass a b c d=true := by simp [pass,good]"]
    def rec(values):
        args=" ".join(map(str,values));tag="".join(map(str,values))
        if values!=sorted(values):
            binders=" ".join("_" for _ in range(4-len(values)))
            return f"(fun {binders} => rfl)" if binders else "rfl"
        if len(values)==4:
            return f"of_palette checked{tag}"
        names=[rec([*values,i]) for i in range(6)]
        rest=["abcd"[j] for j in range(len(values),4)]
        goal=f"∀ {' '.join(rest)} : Fin 6, pass {args} "+" ".join(x+".val" for x in rest)+"=true"
        name="level"+tag if tag else "checked"
        checks.extend(fin_cases(6,lambda i:names[i],("private theorem " if tag else "theorem ")+name+" : "+goal))
        return name
    rec([])
    write("checks",[f"{module}.p{a}{b}{c}{d0}" for a,b,c,d0 in tuples],checks)
    print(f"tagged sample generated: {len(weights)} flags, {len(pair_ids)} Gram blocks and {len(tuples)} palettes",flush=True)


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__);p.add_argument("certificate",type=Path);p.add_argument("folder",type=Path);p.add_argument("module")
    a=p.parse_args();emit(a.certificate,a.folder,a.module)
