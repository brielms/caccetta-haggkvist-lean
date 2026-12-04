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
                          f"  apply checkPalette_of_full {rho} {p}",f"  apply coverOrientations {params}",
                          "  intro i","  exact match i with"])
            lines.extend(f"    | ⟨{j},_⟩ => {name}_{j}" for j in range(27))
            lines.append("    | ⟨n+27,h⟩ => by omega")
            lines.append("")
        else:
            lines.append(f"private theorem {name} : checkPalette {rho} {p} = true := by decide +kernel")
        all_palettes.append(name)
    lines.append(f"private theorem paletteAll{rho} : ∀ p : Fin 256, checkPalette {rho} p.val = true")
    lines.extend(f"  | ⟨{p},_⟩ => {value}" for p,value in enumerate(all_palettes))
    lines.append("  | ⟨n+256,h⟩ => by omega")
    lines.extend(["",f"theorem pass_{rho} (b : Fin 16) : checkPaletteBlock {rho} b.val = true :=",
                  f"  coverPalettes {rho} paletteAll{rho} b","",
                  "end CH.CompromiseEleven.Flags",""])
    (folder/f"el_FlagCount{rho}.lean").write_text("\n".join(lines))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("directory",type=Path)
    args = parser.parse_args()
    for rho in (1,2,3):
        write_case(args.directory,rho)
