"""Replay an ordinary four-colour certificate with independent Gram blocks and palettes."""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from emit_budget_case import emit, lookup_tree, triple_code
from emit_gram_cache import emit_blocks, fin_cases


def generate(source,folder,module):
    cert=json.loads(source.read_text())
    n,d,h,r=(cert[key] for key in ("n","d","h","rho"))
    z=n-1-d-h
    marked=z if r is None else r
    sizes=(d,marked,z-marked,h)
    name=f"n{n}_d{d}_h{h}_r{r if r is not None else 'pooled'}"
    fixed=cert.get("model")=="fixed-partner"
    if cert.get("model")=="carrier-mask":
        raise ValueError("The carrier restriction needs a masked sample replay")
    if fixed and any(cert.get(key) for key in ("pivot","limit","reach","parents","root_reach","returns",
                                               "uniform","aggregate","rank","head_floor","floors")):
        raise ValueError("The compact port replay covers unconditional four-colour intervals")
    intervals=fixed and (cert["low"] is not None or bool(cert["ports"]))
    ns=f"CH.CompromiseGeneric.Compact.{name}"
    if intervals:
        from emit_port_weights import port_table
        basics,suffix,port_defs=port_table(cert)
        ns+=suffix
    elif fixed:
        if not cert["simple"] or cert["layer"]!="plain":
            raise ValueError("This replay handles the ordinary fixed-partner equality")
        ns+=f"_t{cert['shared']}"
    folder.mkdir(parents=True,exist_ok=True)
    if intervals:
        with TemporaryDirectory() as tmp:
            basic=Path(tmp)/"basic.json"
            basic.write_text(json.dumps(basics))
            emit(basic,folder,module,table_only=True)
    elif fixed:
        equalities=[]
        shared={}
        for record in cert["equalities"]:
            ((colours,mask),tag),value=record
            if tag!="shared":
                equalities.append(record)
                continue
            if colours[0]!=1:raise ValueError("The shared-head multiplier must be centred at the partner")
            code=min(triple_code([colours[i] for i in p],lambda i,j:(mask>>(3*p[i]+p[j]))&1)
                     for p in ((0,1,2),(0,2,1)))
            if code in shared:raise ValueError("Duplicate shared-head multiplier")
            shared[code]=str(value)
        with TemporaryDirectory() as tmp:
            basic=Path(tmp)/"basic.json"
            basic.write_text(json.dumps(dict(cert,equalities=equalities)))
            emit(basic,folder,module,table_only=True)
    else:
        emit(source,folder,module,table_only=True)
    table=folder/f"{name}_table.lean"
    weights=table.read_text().replace(f"CH.CompromiseGeneric.Cases.{name}",ns)
    if intervals:
        weights="import checkpoints.compromise_generic_20261201.cg_PortScore\n"+weights
        weights=weights.replace(f"end {ns}",f"{port_defs}\n\nend {ns}")
    elif fixed:
        weights="import checkpoints.compromise_generic_20261201.cg_FixedPartnerScore\n"+weights
        weights=weights.replace(f"end {ns}",f"def shared (code : Nat) : Int := {lookup_tree(sorted(shared.items()))}\n\nend {ns}")
    (folder/"weights.lean").write_text(weights)
    table.unlink()

    def write(name,imports,lines,sub=""):
        result=[*["import "+m for m in imports],"","set_option maxRecDepth 100000",
                "set_option maxHeartbeats 0","",f"namespace {ns+sub}",
                "open CH.CompromiseGeneric CH.CompromiseGeneric.PairMoment CH.CompromiseGeneric.BudgetTable","",
                *lines,"",f"end {ns+sub}",""]
        (folder/(name+".lean")).write_text("\n".join(result))

    generic="checkpoints.compromise_generic_20261201.cg_FactorPullback"
    ids=emit_blocks(cert,4,write,generic,module)
    if not ids:
        raise ValueError("Use the affine replay for a certificate with no squares")
    score="PairMoment.netScore" if cert["simple"] else "WitnessBudget.score"
    applied=f"{score} shape weights"
    if intervals:
        applied="Ports.score shape weights ports portWeights"
    elif fixed:
        applied=f"FixedPartner.score shape {cert['shared']} weights shared"
    write("data",[module+".weights",*[f"{module}.g{p}" for p in ids]],
          ["def gram (p x y : Nat) : Int := match p with",*[f"  | {p} => G{p}.value x y" for p in ids],
           "  | _ => 0",f"def value := {applied} gram"])
    factors=["def factors (p : Nat) : Factors := match p with",
             *[f"  | {p} => pullFactors (fun x => (G{p}.idx x).val) G{p}.factors" for p in ids],"  | _ => []",
             "theorem gram_correct : ∀ p x y, gram p x y=dot (factors p) x y"]
    for p in range(max(ids)+1):
        if p in ids:
            factors.extend([f"  | {p},x,y => by",
                f"    change G{p}.value x y=dot (pullFactors (fun j => (G{p}.idx j).val) G{p}.factors) x y",
                f"    rw [dot_pull]; exact G{p}.exactValue x y"])
        else:
            factors.append(f"  | {p},_,_ => rfl")
    factors.append(f"  | _+{max(ids)+1},_,_ => rfl")
    write("factors",[module+".data",*[f"{module}.proof{p}" for p in ids]],factors)
    palettes=[]
    for p in range(256):
        cols=[(p//k)%4 for k in (64,16,4,1)]
        if cols!=sorted(cols) or any(cols.count(i)>sizes[i] for i in range(4)):continue
        palettes.append(p)
        args=" ".join(map(str,cols))
        checks=[f"private theorem b{i} : FullFour.checkBlock value {args} {27*i} 27=true := by decide +kernel"
                for i in range(27)]
        checks+=fin_cases(27,lambda i:f"b{i}",f"private theorem blocks : ∀ i : Fin 27, FullFour.checkBlock value {args} (27*i.val) 27=true")
        checks.append(f"theorem checked{p} : FullFour.checkPalette value (admit shape) {p}=true := FullFour.palette_of_full _ _ _ (FullFour.coverOrientations _ {args} blocks)")
        write("p"+str(p),[module+".data"],checks)
    checks=[f"private theorem skip{i} : FullFour.checkPalette value (admit shape) {i}=true := by decide +kernel" for i in range(256) if i not in palettes]
    checks+=fin_cases(256,lambda i:f"checked{i}" if i in palettes else f"skip{i}",
                     "private theorem cached : ∀ p : Fin 256, FullFour.checkPalette value (admit shape) p.val=true")
    checks.extend([f"theorem checked : ∀ p : Fin 256, FullFour.checkPalette ({applied} (fun i => dot (factors i))) (admit shape) p.val=true := by",
                   "  have exactGram : gram=(fun i => dot (factors i)) := funext (fun p => funext (fun x => funext (gram_correct p x)))",
                   "  simpa only [value,exactGram] using cached"])
    write("checks",[module+".factors",*[f"{module}.p{p}" for p in palettes]],checks)
    print(f"{len(ids)} Gram blocks and {len(palettes)} palettes for {name}",flush=True)


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("certificate",type=Path);p.add_argument("folder",type=Path);p.add_argument("module")
    a=p.parse_args();generate(a.certificate,a.folder,a.module)
