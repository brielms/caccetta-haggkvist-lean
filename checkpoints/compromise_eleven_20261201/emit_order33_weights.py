"""Emit the three sparse integer duals as complete, symmetric triple lookup tables for Lean."""
from argparse import ArgumentParser
from pathlib import Path
from verify_order33 import read_weights, ZERO


def array(values):
    return "#[" + ",".join(str(x) for x in values) + "]"


def emit(paths,output):
    lines = ["namespace CH.CompromiseEleven.Flags","",
             "/-- Signed colour and outdegree equalities, then nonnegative multipliers for",
             "incoming degree, return cost, row growth and a positive return count. -/",
             "structure Weights where", "  rowEq : Int", "  returnEq : Int", "  columnEq : Int",
             "  outEq : Int", "  inCap : Nat", "  returnCost : Nat", "  rowGrowth : Nat",
             "  positiveReturn : Nat", "  deriving Inhabited, Repr",""]
    for path in paths:
        items,_,rho = read_weights(path)
        distinct = list(dict.fromkeys([ZERO]+[items[key] for key in sorted(items)]))
        positions = {v:i for i,v in enumerate(distinct)}
        lines.extend([f"private def values{rho} : Array Weights := #[",
            ",\n".join("  ⟨"+",".join(str(x) for x in v)+"⟩" for v in distinct), "]","",
            f"private def indices{rho} : Array Nat := " + array(
                positions[items.get(key,ZERO)] for key in range(4**3*27)),""])
    lines.extend(["/-- Index a rooted triple by its three colours and three oriented pair states. -/",
        "def weights (rho code : Nat) : Weights :=",
        "  match rho with","  | 1 => values1[indices1[code]?.getD 0]?.getD default",
        "  | 2 => values2[indices2[code]?.getD 0]?.getD default",
        "  | 3 => values3[indices3[code]?.getD 0]?.getD default",
        "  | _ => default","","end CH.CompromiseEleven.Flags",""])
    output.write_text("\n".join(lines))
    print(f"wrote {output} ({output.stat().st_size} bytes)",flush=True)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("output",type=Path)
    parser.add_argument("inputs",nargs="+",type=Path)
    args = parser.parse_args()
    emit(args.inputs,args.output)
