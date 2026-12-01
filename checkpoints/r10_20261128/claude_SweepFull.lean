import checkpoints.r10_20261128.claude_Reg23
import checkpoints.r10_20261128.claude_Sweep2hypS

/-! Measurement helper (claude, 30 Nov): survivors at the first non-full radius, ALL of them
(`blockWith` prints only the first 12), from a floor list computed once. Same filter as `blockWith`. -/

namespace LeanCH.BR.ClaudeSweep2
open Finset BRq2 BRq3 BypassRepair MixedRadiusCompletion CHRuleCatalog ProjectedQuotaTransfer RecursivePrefixBudget ShapeClimbDead3 ShapeClimb ShapeClimbX ShapeClimbAt4 ShapeClimbFast R10Close
open ShapeClimbAt (library_bankAt)

/-- Generic soundness of the printed sweep floors for `allPat23` (pruned evaluation = sound climb). -/
theorem floorsWith23_sound {q r : ℕ} (hq : 2 ≤ q) (hr : 1 ≤ r) :
    ∀ i, Floor q r i ((floorsWith allPat23 q r).getD i 0) := by
  have e : floorsWith allPat23 q r = ShapeClimbX.layersX (allPat23 q r) q r (library q (bankDegree r))
      (ShapeClimbMono.seedAt q r (bankDegree r) (q - q/2 - 1)) (q - q/2 - 1) := by
    simp only [floorsWith, ShapeClimbMono.seedAtF, ShapeClimbMono.seedAt, ShapeClimbX.layersXF_eq,
      ShapeClimbFast.layers3F_eq]
  rw [e]
  have pf : 0 < projectionFloor := Nat.succ_pos _
  have known : ∀ q' t, t ≤ bankDegree r → NoHost q' t := fun q' t ht =>
    ShapeClimbMono.lower_hosts_every q' t (by
      have := ht.trans (min_le_right (r - 1) (projectionFloor - 1))
      omega)
  have cr : bankDegree r < r := lt_of_le_of_lt (min_le_left ..) (by omega)
  have bank := library_bankAt (r := r) hq cr (known q)
  have seeds := ShapeClimbMono.seedAt_sound (q := q) (K := q - q/2 - 1) cr known
  exact (ShapeClimbX.layersX_sound (allPat23_sound q r) (by omega) bank seeds _ (by omega)).2

/-- The printed `bound` of a sweep cell is a strict lower bound on the order: every `q`-free digraph of
minimum out-degree `r` has more than `boundOf q r (floorsWith allPat23 q r)` vertices. -/
theorem bound23_sound {q r : ℕ} (hq : 2 ≤ q) (hr : 1 ≤ r) {D : CH.Digraph} {V : Finset ℕ}
    (free : QFree D V q) (ne : V.Nonempty) (deg : ∀ v ∈ V, r ≤ (outN D V v).card) :
    LeanCH.BR.ShapeClimbMono.boundOf q r (floorsWith allPat23 q r) < V.card :=
  ShapeClimbMono.boundOf_sound hq (floorsWith23_sound hq hr) free ne deg

#print axioms bound23_sound


def blockAllF (X : ℕ → ℕ → List ℕ → ℕ → Bool) (q r : ℕ) (n : List ℕ) : String :=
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
    s!"q={q} r={r} radius {k+2}: floor {F} (full {1 + r*(k+2)}); {s.length} survivors; ALL: {s}"

def cellFull (X : ℕ → ℕ → List ℕ → ℕ → Bool) (q r : ℕ) : String :=
  let f := floorsWith X q r
  s!"q={q} r={r} qr={q*r} bound={LeanCH.BR.ShapeClimbMono.boundOf q r f} gap={((q*r:ℕ):ℤ) - LeanCH.BR.ShapeClimbMono.boundOf q r f} floors={f}\n" ++
    blockAllF X q r f

end LeanCH.BR.ClaudeSweep2
