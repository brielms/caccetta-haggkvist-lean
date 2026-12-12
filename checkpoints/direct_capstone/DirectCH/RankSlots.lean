import checkpoints.direct_capstone.DirectCH.RankArea

/-! # Finite lists over a digraph

Each slot contains any vertex. The same vertex can occur in many
slots. Count exits to the next list, with multiplicities.
-/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.RankPath
open Finset
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]
    {m L k t : ℕ} {e : Equiv.Perm I} {d c : I → ℕ → ℕ}

variable {V : Type*} {D : V → V → Prop} [DecidableRel D] {v : I → ℕ → V}

def miss (D : V → V → Prop) [DecidableRel D] (e : Equiv.Perm I)
    (v : I → ℕ → V) (m : ℕ) (i : I) (x : ℕ) :=
  ((range m).filter fun y => ¬D (v i x) (v (e i) y)).card

def incoming (D : V → V → Prop) [DecidableRel D] (e : Equiv.Perm I)
    (v : I → ℕ → V) (m L : ℕ) (i : I) (x : ℕ) :=
  ((range m).filter fun y => D (v ((e ^ L) i) y) (v i x)).card

/-- Entries of each list are in decreasing order of exits to the
next one, equivalently increasing order of the missing count. -/
def Ordered (D : V → V → Prop) [DecidableRel D] (e : Equiv.Perm I)
    (v : I → ℕ → V) (m : ℕ) : Prop :=
  ∀ i x y, x ≤ y → y < m → miss D e v m i x ≤ miss D e v m i y

omit [Fintype I] [DecidableEq I] in
lemma miss_cap (D : V → V → Prop) [DecidableRel D] (e : Equiv.Perm I)
    (v : I → ℕ → V) (m : ℕ) (i : I) (x : ℕ) : miss D e v m i x ≤ m :=
  (card_le_card (filter_subset _ _)).trans_eq (card_range m)

omit [Fintype I] [DecidableEq I] in
lemma incoming_cap (D : V → V → Prop) [DecidableRel D] (e : Equiv.Perm I)
    (v : I → ℕ → V) (m L : ℕ) (i : I) (x : ℕ) : incoming D e v m L i x ≤ m :=
  (card_le_card (filter_subset _ _)).trans_eq (card_range m)

omit [DecidableEq I] in
theorem totals (cycle : ∀ i, (e ^ (L + 1)) i = i)
    (D : V → V → Prop) [DecidableRel D] (v : I → ℕ → V) (m : ℕ) :
    (∑ z ∈ grid I m, miss D e v m z.1 z.2) +
      (∑ z ∈ grid I m, incoming D e v m L z.1 z.2) = Fintype.card I * m * m := by
  let exits (i : I) := ∑ x ∈ range m, ((range m).filter fun y => D (v i x) (v (e i) y)).card
  have pair (i : I) : (∑ x ∈ range m, miss D e v m i x) + exits i = m * m := by
    unfold exits
    rw [← sum_add_distrib]
    have each (x : ℕ) : miss D e v m i x +
        ((range m).filter fun y => D (v i x) (v (e i) y)).card = m := by
      rw [add_comm, miss, card_filter_add_card_filter_not, card_range]
    simp [each]
  have inc (i : I) : (∑ x ∈ range m, incoming D e v m L i x) = exits ((e ^ L) i) := by
    have nxt : e ((e ^ L) i) = i := by
      simpa only [pow_succ', Equiv.Perm.mul_apply] using cycle i
    simp only [exits, incoming, card_filter, nxt]
    rw [sum_comm]
  rw [grid, sum_product, sum_product]
  simp only [inc, Equiv.sum_comp]
  rw [← sum_add_distrib]
  simp only [pair, sum_const, card_univ, smul_eq_mul, mul_assoc]

omit [Fintype I] [DecidableEq I] in
lemma exit_below {i : I} {x y : ℕ} (small : miss D e v m i x ≤ y) (ym : y < m) :
    ∃ z ≤ y, D (v i x) (v (e i) z) := by
  by_contra! none
  have sub : range (y + 1) ⊆ (range m).filter fun z => ¬D (v i x) (v (e i) z) := by
    intro z hz
    have a := mem_range.mp hz
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), none z (by omega)⟩
  have bad : (range (y + 1)).card ≤ miss D e v m i x := card_le_card sub
  rw [card_range] at bad
  omega

end
end LeanCH.DirectCapstone.RankPath
