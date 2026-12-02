"""Generate small kernel reductions and compose their proofs into full palette coverage."""
from argparse import ArgumentParser
from pathlib import Path


def write_case(folder,rho):
    lines = ["import checkpoints.compromise_eleven_20261201.el_FlagLocal","",
             "namespace CH.CompromiseEleven.Flags","",
             "set_option maxHeartbeats 0","set_option maxRecDepth 16384",""]
    all_palettes = []
    for p in range(256):
        colours = ((p//64)%4,(p//16)%4,(p//4)%4,p%4)
        params = " ".join(map(str,(rho,*colours)))
        feasible = tuple(sorted(colours))==colours and colours.count(1)<=rho
        name = f"palette_{rho}_{p}"
        if feasible:
            for block in range(27):
                lines.append(f"private theorem {name}_{block} : checkBlock {params} {27*block} 27 = true := by decide +kernel")
            lines.extend(["",f"private theorem {name} : checkPalette {rho} {p} = true := by",
                          f"  change checkBlock {params} 0 729 = true",f"  apply coverOrientations",
                          "  intro i","  exact match i with"])
            lines.extend(f"    | ⟨{j},_⟩ => {name}_{j}" for j in range(27))
            lines.append("")
        all_palettes.append(name if feasible else "by decide +kernel")
    lines.append(f"private theorem paletteAll{rho} : ∀ p : Fin 256, checkPalette {rho} p.val = true")
    lines.extend(f"  | ⟨{p},_⟩ => {value}" for p,value in enumerate(all_palettes))
    lines.extend(["",f"theorem pass_{rho} (b : Fin 16) : checkPaletteBlock {rho} b.val = true := by",
                  "  apply List.all_eq_true.mpr","  intro i hi","  have h := List.mem_range.mp hi",
                  f"  exact paletteAll{rho} ⟨16*b.val+i,by omega⟩","",
                  "end CH.CompromiseEleven.Flags",""])
    (folder/f"el_FlagCount{rho}.lean").write_text("\n".join(lines))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("directory",type=Path)
    args = parser.parse_args()
    for rho in (1,2,3):
        write_case(args.directory,rho)
