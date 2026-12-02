"""Emit the moment polynomial and independent finite checks for samples and vertex states."""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from emit_moment_case import emit_moment


def fin_match(limit, call):
    return "\n".join([*(f"  | ⟨{i},_⟩ => {call(i)}" for i in range(limit)),
                      f"  | ⟨v+{limit},bad⟩ => by omega"])


def emit(source, directory, module):
    data=json.loads(source.read_text())
    assert data["simple"] and not data["underpaid"] and not data["peel"] and data["rho"]==0
    n,d,h=(data[key] for key in ("n","d","h"))
    z=n-1-d-h; bound=max(d,h,z)+1
    terms=[]; plain=[]
    for key,val in data["equalities"]:
        if key[0]=="star":
            _,a,pat=key
            assert len(pat)<=3 and all(i in (1,2,7,8,10,11) for i in pat)
            terms.append(f"⟨{a},{pat},{val}⟩")
        else:
            plain.append([key,val])
    directory.mkdir(parents=True,exist_ok=True)
    stem=f"n{n}_d{d}_h{h}_r0"
    ns=f"CH.CompromiseGeneric.Cases.{stem}"
    with TemporaryDirectory() as tmp:
        cert=Path(tmp)/"basic.json"
        cert.write_text(json.dumps(dict(data,equalities=plain)))
        emit_moment(cert,directory,module,cache=True)
    table=directory/f"{stem}_table.lean"
    table.rename(directory/f"{stem}_data.lean")
    defs=[f"open StarSampling","",f"def starWeights : List StarSampling.Weight := [",
          "  "+",\n  ".join(terms)+"]","",
          "theorem lengths : ∀ t ∈ starWeights, t.pattern.length ≤ 3 := by decide +kernel",
          "theorem support : ∀ t ∈ starWeights, ∀ i ∈ t.pattern, i ∈ [1,2,7,8,10,11] := by decide +kernel",""]
    (directory/f"{stem}_weights.lean").write_text("import checkpoints.compromise_generic_20261201.cg_StarScore\n\n"+
        f"namespace {ns}\n"+"\n".join(defs)+f"\nend {ns}\n")
    defs=["open StarSampling",f"def starNet : FullFour.Score := fun a b c v ab ac av bc bv cv =>",
          f"  score a b c v ab ac av bc bv cv + sampleScore {n-1} starWeights a b c v ab ac av bc bv cv",
          "def cachedStar : FullFour.Score := fun a b c v ab ac av bc bv cv =>",
          f"  cachedScore a b c v ab ac av bc bv cv + sampleScore {n-1} starWeights a b c v ab ac av bc bv cv",
          "theorem cachedStar_eq : cachedStar=starNet :=",
          f"  congrArg (fun (g : FullFour.Score) a b c v ab ac av bc bv cv =>",
          f"    g a b c v ab ac av bc bv cv + sampleScore {n-1} starWeights a b c v ab ac av bc bv cv) cachedScore_eq","",
          f"end {ns}"]
    table.write_text(f"import {module}.{stem}_data\nimport {module}.{stem}_weights\n\nnamespace {ns}\n"+
                     "\n".join(defs)+"\n")
    checks=directory/f"{stem}_checks.lean"
    checks.write_text(checks.read_text().replace(" cachedScore "," cachedStar ").replace("checkPalette score ",
        "checkPalette starNet ").replace("[cachedScore_eq]","[cachedStar_eq]"))
    for a in (0,2,3):
        lines=[f"import {module}.{stem}_weights","",f"namespace {ns}","open StarSampling","",
            "set_option maxHeartbeats 0","set_option maxRecDepth 16384",""]
        for x in range(bound):
            for y in range(bound):
                if a==0:
                    lines.append(f"private theorem s{x}_{y} (v : Fin {bound}) : stateCheck {d} {h} {z} {a} {x} {y} v.val 0 starWeights = true := by revert v; decide +kernel")
                else:
                    lines.append(f"private theorem s{x}_{y} : ∀ v w : Fin {bound}, stateCheck {d} {h} {z} {a} {x} {y} v.val w.val starWeights = true := by decide +kernel")
            lines.append(f"private theorem s{x} : ∀ y v w : Fin {bound}, stateCheck {d} {h} {z} {a} {x} y.val v.val w.val starWeights = true")
            lines.append(fin_match(bound,lambda y: f"fun v _ => s{x}_{y} v" if a==0 else f"s{x}_{y}"))
        lines+=[f"theorem states{a} : ∀ x y v w : Fin {bound}, stateCheck {d} {h} {z} {a} x.val y.val v.val w.val starWeights = true",
                fin_match(bound,lambda x:f"s{x}"),"",f"end {ns}"]
        (directory/f"{stem}_states{a}.lean").write_text("\n".join(lines)+"\n")


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("certificate",type=Path);p.add_argument("directory",type=Path);p.add_argument("module")
    a=p.parse_args();emit(a.certificate,a.directory,a.module)
