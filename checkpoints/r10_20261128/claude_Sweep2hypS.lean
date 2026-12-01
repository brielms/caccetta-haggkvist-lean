import checkpoints.r10_20261128.claude_Sweep2hyp

/-! HYPOTHETICAL: survivors of the climb with `allPat || H2` at the first non-full radius. -/

namespace LeanCH.BR.ClaudeSweep2
open Finset BRq2 BRq3 BypassRepair MixedRadiusCompletion RecursivePrefixBudget ShapeClimbDead3 ShapeClimb ShapeClimbX ShapeClimbAt4 ShapeClimbFast R10Close

def blockWith (X : ℕ → ℕ → List ℕ → ℕ → Bool) (q r : ℕ) : String :=
  let n := floorsWith X q r
  match (List.range (q - q/2 - 1)).find? (fun k => n.getD (k + 2) 0 < 1 + r * (k + 2)) with
  | none => "all floors full"
  | some k =>
    let F := n.getD (k + 2) 0
    let fs := n.take (k + 2)
    let bank := library q (bankDegree r)
    let T := tableAt q r bank fs k
    let deg := bank.map Comparison.degree
    let s := (List.range (F + 1)).flatMap fun x => if x < fs.getD (k + 1) 0 then [] else
      (List.range (x - fs.getD k 0 + 1)).flatMap fun c =>
        if bank.any (fun b => decide (Pass x c F r b.degree (q * b.degree + 1) (b.left + b.right))) then []
        else ((splits r k (x - 1 - c)).filter
          (fun ws => good fs k ws && !Dead4F T q r deg fs (ws ++ [c]) (F - x) && !X q r (ws ++ [c]) (F - x))).map
            (fun ws => (x, c, ws ++ [c]))
    s!"q={q} r={r} H2 radius {k+2}: floor {F} (full {1 + r*(k+2)}); {s.length} survivors; first 12: {s.take 12}"

end LeanCH.BR.ClaudeSweep2
