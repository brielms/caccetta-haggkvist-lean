"""Generate a pure Lean table and a kernel replay for a simple maximum-root certificate."""
import argparse
import json
import sys
from pathlib import Path

sys.path.insert(0,str(Path(__file__).resolve().parents[1] / "compromise_eleven_20261201"))
from emit_order33_weights import lookup_tree
from verify_order33 import triple_code


def emit(src,folder,module,table_only=False):
    cert = json.loads(src.read_text())
    assert cert["k"]==4
    n,d,h,rho = (cert[key] for key in ("n","d","h","rho"))
    z = n-1-d-h
    marked = z if rho is None else rho
    sizes = (d,marked,z-marked,h)
    table = {}
    witness = not cert["simple"] and rho != 0
    if witness and (any(cert.get(k) for k in ("second_group","underpaid","edge_growth","deletion","common_heads","completion","pivot"))
                    or cert.get("max_returns") is not None):
        raise ValueError("The witnessed replay supports the ordinary row budgets")
    double = (not witness and not cert["simple"]) or any(
        tag in ("neutral_budget", "row_ceiling") for (_,tag),_ in cert["inequalities"])
    if double:
        assert rho == 0
    tags = {0:0,1:1,2:2,"out":3,"in":4,"budget":7 if double else 5,"hit":6}
    if double:
        tags.update(neutral_budget=8,row_ceiling=9)
    for side in ("equalities","inequalities"):
        for ((colours,mask),tag),value in cert[side]:
            slot = tags[tag]
            assert (slot < 4) == (side=="equalities")
            assert slot < 4 or value >= 0
            keys = [triple_code([colours[i] for i in p],lambda i,j:(mask >> (3*p[i]+p[j]))&1)
                    for p in ((0,1,2),(0,2,1))]
            vec = table.setdefault(min(keys),[0]*(10 if double else 7))
            assert vec[slot]==0
            vec[slot] = value
    case = f"n{n}_d{d}_h{h}_r{rho if rho is not None else 'pooled'}"
    proof_type = "TwoGroup.Weights" if double else "Row"
    proof_term = "affineTerm (extensions shape) (TwoGroup.forms shape weights)" if double else "term shape weights"
    imports = "cg_TwoGroupTable" if double else "cg_BudgetTable"
    if witness:
        proof_term = "WitnessBudget.witnessTerm shape weights"
        imports = "cg_WitnessScore"
    start = [f"import checkpoints.compromise_generic_20261201.{imports}","",
             f"namespace CH.CompromiseGeneric.Cases.{case}","open BudgetTable Four","",
             f"def shape : Shape := ⟨{d},{h},{z},{marked},{str(rho is not None).lower()}⟩",""]
    table_lines = start.copy()
    entries = []
    for key,values in sorted(table.items()):
        vec = "⟨"+",".join(map(str,values[:7]))+"⟩"
        if double:
            vec = "⟨"+vec+","+",".join(map(str,values[7:]))+"⟩"
        table_lines.append(f"private def w{key} : {proof_type} := "+vec)
        entries.append((key,f"w{key}"))
    def tree(chunks):
        if len(chunks)==1:
            return f"part{chunks[0][0]} code"
        mid = len(chunks)//2
        return f"if code < {chunks[mid][0]} then ({tree(chunks[:mid])}) else ({tree(chunks[mid:])})"
    chunks = []
    for i in range(0,len(entries),24):
        chunk = entries[i:i+24]
        chunks.append(chunk[0])
        table_lines += ["",f"private def part{chunk[0][0]} (code : Nat) : {proof_type} :=",
                        "  "+lookup_tree(chunk)]
    table_lines += ["",f"def weights (code : Nat) : {proof_type} :=","  "+tree(chunks),"",
                    f"end CH.CompromiseGeneric.Cases.{case}",""]
    (folder/f"{case}_table.lean").write_text("\n".join(table_lines))
    if table_only:
        return
    lines = [f"import {module}.{case}_table","",f"namespace CH.CompromiseGeneric.Cases.{case}",
             "open BudgetTable Four","","set_option maxHeartbeats 0","set_option maxRecDepth 16384",""]
    for p in range(256):
        group = [(p//factor)%4 for factor in (64,16,4,1)]
        feasible = group==sorted(group) and all(group.count(i)<=sizes[i] for i in range(4))
        args = " ".join(map(str,group))
        name = f"p{p}"
        if feasible:
            for j in range(27):
                lines.append(f"private theorem {name}_{j} : checkBlock (term shape weights) {args} {27*j} 27 = true := by decide +kernel")
            lines += ["",f"private theorem {name} : checkPalette (term shape weights) (admit shape) {p} = true := by",
                      f"  apply palette_of_full _ _ {p}", f"  apply coverOrientations (term shape weights) {args}",
                      "  intro i","  exact match i with"]
            lines += [f"    | ⟨{j},_⟩ => {name}_{j}" for j in range(27)]
            lines += ["    | ⟨n+27,h⟩ => by omega",""]
        else:
            lines.append(f"private theorem {name} : checkPalette (term shape weights) (admit shape) {p} = true := by decide +kernel")
    lines += ["","theorem checked : ∀ p : Fin 256, checkPalette (term shape weights) (admit shape) p.val = true"]
    lines += [f"  | ⟨{p},_⟩ => p{p}" for p in range(256)]
    lines += ["  | ⟨n+256,h⟩ => by omega","",f"end CH.CompromiseGeneric.Cases.{case}",""]
    source = "\n".join(lines).replace("(term shape weights)",f"({proof_term})")
    (folder/f"{case}_checks.lean").write_text(source)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory",type=Path)
    parser.add_argument("module")
    parser.add_argument("certificates",type=Path,nargs="+")
    args = parser.parse_args()
    args.directory.mkdir(parents=True,exist_ok=True)
    for cert in args.certificates:
        emit(cert,args.directory,args.module)
