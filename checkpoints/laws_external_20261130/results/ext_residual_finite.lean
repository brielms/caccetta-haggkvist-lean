import checkpoints.laws_external_20261130.results.ext_residual_core

namespace LeanCH.BR.ExtResidualCore
open Finset

/-- Residual emptiness can be tested on k+1 coordinates, each strictly below
the target punctured order. -/
def finiteEmpty (degs : Finset ℕ) (shape : List ℕ → ℕ → Bool) (q r k : ℕ) : Prop :=
  ∀ f : Fin (k+1) → Fin (r*(k+2)), ¬Survives degs shape q r k (List.ofFn fun i => (f i).val)

instance (degs : Finset ℕ) (shape : List ℕ → ℕ → Bool) (q r k : ℕ) :
    Decidable (finiteEmpty degs shape q r k) := by
  unfold finiteEmpty
  infer_instance

theorem finiteEmpty_iff {degs : Finset ℕ} {shape : List ℕ → ℕ → Bool} {q r k : ℕ} :
    finiteEmpty degs shape q r k ↔ ∀ ws, ¬Survives degs shape q r k ws := by
  constructor
  · intro empty ws witness
    rcases witness with ⟨len,first,pos,earlier,er,rest⟩
    have before := earlier (k+1) (mem_range.mpr (by omega))
    have cap : order ws (k+1)<r*(k+2) := by
      dsimp only [endpoint] at er
      rw [show r*(k+2)=r*(k+1)+r by ring]
      omega
    have coord (i : Fin (k+1)) : ws.getD i 0<r*(k+2) := by
      apply lt_of_le_of_lt _ cap
      exact single_le_sum (f := fun j => ws.getD j 0) (fun _ _ => Nat.zero_le _) (mem_range.mpr i.isLt)
    let f (i : Fin (k+1)) : Fin (r*(k+2)) := ⟨ws.getD i 0,coord i⟩
    have exactList : (List.ofFn fun i => (f i).val)=ws := by
      apply List.ext_getElem
      · simp [len]
      intro i _ il
      rw [List.getElem_ofFn]
      exact List.getD_eq_getElem _ _ il
    apply empty f
    rw [exactList]
    exact ⟨len,first,pos,earlier,er,rest⟩
  intro all f
  exact all _

#print axioms finiteEmpty_iff

/-- A Boolean emptiness certificate for direct computation on small bounds. -/
def emptyCheck (degs : Finset ℕ) (shape : List ℕ → ℕ → Bool) (q r k : ℕ) : Bool :=
  decide (finiteEmpty degs shape q r k)

theorem emptyCheck_iff {degs : Finset ℕ} {shape : List ℕ → ℕ → Bool} {q r k : ℕ} :
    emptyCheck degs shape q r k=true ↔ ∀ ws, ¬Survives degs shape q r k ws := by
  rw [emptyCheck,decide_eq_true_eq,finiteEmpty_iff]

#print axioms emptyCheck_iff
end LeanCH.BR.ExtResidualCore
