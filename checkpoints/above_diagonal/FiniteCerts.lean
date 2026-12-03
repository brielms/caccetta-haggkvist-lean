import checkpoints.above_diagonal.certs.Shard01
import checkpoints.above_diagonal.certs.Shard02
import checkpoints.above_diagonal.certs.Shard03
import checkpoints.above_diagonal.certs.Shard04
import checkpoints.above_diagonal.certs.Shard05
import checkpoints.above_diagonal.certs.Shard06
import checkpoints.above_diagonal.certs.Shard07
import checkpoints.above_diagonal.certs.Shard08

/-!
# Complete 722-Cell Finite Certificate Aggregator (`checkpoints/above_diagonal/FiniteCerts.lean`)

Zero-Mathlib aggregator combining all 8 verified shards (`Shard01`..`Shard08`) and proving:
1. `allCells_ok`: every `cc ∈ allCells` satisfies `cCheckCell cc = true`.
2. `finite_box_covered`: every `(q, r)` with `10 ≤ r ≤ 89`, `r ≤ q ≤ min (r + 12) (2 * r - 6)`,
   `q³ ≤ 89 * r²` has an entry in `allCells`!
-/

namespace LeanCH.AboveDiagonal.Certs

def allCells : List CellCert :=
  shard01Cells ++
  shard02Cells ++
  shard03Cells ++
  shard04Cells ++
  shard05Cells ++
  shard06Cells ++
  shard07Cells ++
  shard08Cells

theorem allCells_ok : allCells.all cCheckCell = true := by
  unfold allCells
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨shard01_ok, shard02_ok⟩, shard03_ok⟩, shard04_ok⟩, shard05_ok⟩, shard06_ok⟩, shard07_ok⟩, shard08_ok⟩

def allCellPairs : List (Nat × Nat) :=
  allCells.map fun cc => (cc.q, cc.r)

def finiteBoxCovered : Bool :=
  (List.range 80).all fun ri =>
    let r := 10 + ri
    (List.range 13).all fun dq =>
      let q := r + dq
      decide (2 * r - 6 < q ∨ 89 * r * r < q * q * q) ||
        allCellPairs.any fun p => p.1 == q && p.2 == r

theorem finite_box_covered : finiteBoxCovered = true := by
  decide +kernel

end LeanCH.AboveDiagonal.Certs
