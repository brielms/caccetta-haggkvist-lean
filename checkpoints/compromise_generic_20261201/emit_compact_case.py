"""Replay an ordinary four-colour certificate with independent Gram blocks and palettes."""
import argparse
import json
from pathlib import Path

from emit_budget_case import emit
from emit_gram_cache import emit_blocks, fin_cases


def generate(source,folder,module):
    cert=json.loads(source.read_text())
    n,d,h,r=(cert[key] for key in ("n","d","h","rho"))
    z=n-1-d-h
    marked=z if r is None else r
    sizes=(d,marked,z-marked,h)
    name=f"n{n}_d{d}_h{h}_r{r if r is not None else 'pooled'}"
    ns=f"CH.CompromiseGeneric.Compact.{name}"
    folder.mkdir(parents=True,exist_ok=True)
    emit(source,folder,module,table_only=True)
    table=folder/f"{name}_table.lean"
    (folder/"weights.lean").write_text(table.read_text().replace(f"CH.CompromiseGeneric.Cases.{name}",ns))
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
    write("data",[module+".weights",*[f"{module}.g{p}" for p in ids]],
          ["def gram (p x y : Nat) : Int := match p with",*[f"  | {p} => G{p}.value x y" for p in ids],
           "  | _ => 0",f"def value := {score} shape weights gram"])
    factors=["def factors (p : Nat) : Factors := match p with",
             *[f"  | {p} => pullFactors (fun x => (G{p}.idx x).val) G{p}.factors" for p in ids],"  | _ => []",
             "theorem gram_correct : ∀ p x y, gram p x y=dot (factors p) x y"]
    for p in range(max(ids)+1):
        if p in ids:
            factors.append(f"  | {p},x,y => by simpa only [gram,factors,dot_pull] using G{p}.exactValue x y")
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
    checks.extend([f"theorem checked : ∀ p : Fin 256, FullFour.checkPalette ({score} shape weights (fun i => dot (factors i))) (admit shape) p.val=true := by",
                   "  have exactGram : gram=(fun i => dot (factors i)) := funext (fun p => funext (fun x => funext (gram_correct p x)))",
                   "  simpa only [value,exactGram] using cached"])
    write("checks",[module+".factors",*[f"{module}.p{p}" for p in palettes]],checks)
    print(f"{len(ids)} Gram blocks and {len(palettes)} palettes for {name}",flush=True)


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("certificate",type=Path);p.add_argument("folder",type=Path);p.add_argument("module")
    a=p.parse_args();generate(a.certificate,a.folder,a.module)
