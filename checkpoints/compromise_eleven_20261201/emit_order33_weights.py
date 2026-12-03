"""Emit the three sparse integer duals as complete, symmetric triple lookup tables for Lean."""
from argparse import ArgumentParser
from pathlib import Path
from verify_order33 import read_weights, ZERO


def lookup_tree(entries):
    """Emit comparisons on literal naturals so the Lean kernel only opens one branch."""
    if not entries:
        return "default"
    if len(entries)==1:
        key,value=entries[0]
        return f"if code == {key} then {value} else default"
    center = len(entries)//2
    pivot = entries[center][0]
    return f"if code < {pivot} then ({lookup_tree(entries[:center])}) else ({lookup_tree(entries[center:])})"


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
        lines.extend(f"private def w{rho}_{i} : Weights := ⟨"+",".join(str(x) for x in v)+"⟩"
                     for i,v in enumerate(distinct) if v != ZERO)
        entries = sorted((key,f"w{rho}_{positions[value]}") for key,value in items.items() if value!=ZERO)
        blocks = []
        for first in range(0,len(entries),24):
            chunk = entries[first:first+24]
            name = f"w{rho}b{first//24}"
            lines.extend([f"private def {name} (code : Nat) : Weights :=", "  "+lookup_tree(chunk),""])
            blocks.append((chunk[0][0],name))
        def choose(blocks):
            if len(blocks)==1:
                return blocks[0][1]+" code"
            mid=len(blocks)//2
            return f"if code < {blocks[mid][0]} then ({choose(blocks[:mid])}) else ({choose(blocks[mid:])})"
        lines.extend([f"private def lookup{rho} (code : Nat) : Weights :=", "  "+choose(blocks),""])
    lines.extend(["/-- Index a rooted triple by its three colours and three oriented pair states. -/",
        "def weights (rho code : Nat) : Weights :=",
        "  match rho with","  | 1 => lookup1 code",
        "  | 2 => lookup2 code",
        "  | 3 => lookup3 code",
        "  | _ => default","","end CH.CompromiseEleven.Flags",""])
    output.write_text("\n".join(lines))
    print(f"wrote {output} ({output.stat().st_size} bytes)",flush=True)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("output",type=Path)
    parser.add_argument("inputs",nargs="+",type=Path)
    args = parser.parse_args()
    emit(args.inputs,args.output)
