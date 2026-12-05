import checkpoints.laws_external_20261130.results.ext_inbox_excursion_trace

namespace LeanCH.BR.ExtInboxExcursionPrice
open Finset ExtInboxExcursionTrace

instance (q r m p A b : ℕ) : Decidable (May q r m p A b) := by
  unfold May
  infer_instance

/-- The impossible value cap+1 is sufficient because the available area is
at most cap. The base row uses exact regularity of the first BFS layer. -/
def price (q r T cap : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | 1, A, b => if A=0 ∧ T<b then 0 else cap+1
  | m+2, A, b =>
    if T<b ∧ A ≤ b then 0 else
      min (cap+1) ((range (cap+1)).inf' (by simp) (fun p =>
        if May q r (m+1) p A b ∧ (m+1=1 → p=0) then
          p+(if T<A ∨ T<b then 0 else price q r T cap (m+1) p A)
        else cap+1))

/-- A single computable price table serves all excesses at every degree. -/
theorem price_valid (q r T cap : ℕ) : PriceTable q r T cap (price q r T cap) := by
  constructor
  · intro b _ big
    simp [price,big]
  intro m m1 p pc A _ b _ allowed first
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  rw [price]
  split
  · omega
  next =>
    have bound := Finset.inf'_le (s := range (cap+1))
      (fun v => if May q r (j+1) v A b ∧ (j+1=1 → v=0) then
        v+(if T<A ∨ T<b then 0 else price q r T cap (j+1) v A) else cap+1)
      (mem_range.mpr (show p<cap+1 by omega))
    rw [ite_eq_left (show May q r (j+1) p A b ∧ (j+1=1 → p=0) from ⟨allowed,first⟩)] at bound
    exact (min_le_right _ _).trans bound

#print axioms price_valid
end LeanCH.BR.ExtInboxExcursionPrice
