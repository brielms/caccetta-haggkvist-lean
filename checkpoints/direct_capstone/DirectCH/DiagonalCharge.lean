import checkpoints.direct_capstone.DirectCH.DiagonalMask

/-! # A local cost for square diagonals and their longer analogues -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.DiagonalRepair
open Finset
open scoped Classical
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
    {D P H : V → V → Prop} {k i : ℕ}


variable {B : Finset V}

def bare (D : V → V → Prop) (k i : ℕ) (x : V) :=
  if i < k - 1 then closedReachLe D (k - 2) {x} else ∅

def toll (D : V → V → Prop) (k i : ℕ) (x : V) :=
  extras D k (bare D k i x) (closedReachLe D (k - 1) {x}) +
    if i < k - 1 then 0 else i

def priceAt (D : V → V → Prop) (k i : ℕ) (B : Finset V) (x : V) :=
  if affected D k i B x then toll D k i x else 0

def cost (D : V → V → Prop) (k : ℕ) (B : Finset V) :=
  ∑ i ∈ Icc 1 (k - 1), ∑ x, priceAt D k i B x

def budget (k n : ℕ) := ∑ i ∈ Icc 1 (k - 1), n * i

theorem local_cost (hk : 3 ≤ k) (best : Best D k (protect D k B) H)
    (hi : 1 ≤ i) (hi' : i ≤ k - 1) (x : V) :
    bill D k (protect D k B) H i x + i ≤ saving D H i x + priceAt D k i B x := by
  have sub : multiRowSet (protect D k B) x ⊆ closedReachLe D (k - 1) {x} := by
    intro y hy
    rcases mem_multiRowSet.mp hy with h | h
    · exact closedReachLe_mono_radius D (by omega : k - 2 ≤ k - 1) _ h
    exact h.1
  unfold priceAt bill saving
  split_ifs with ne hit hit'
  · unfold toll
    have br : bare D k i x ⊆ raw D H i x := by
      unfold bare
      split
      · next l =>
        exact fun y hy => (residual_expand_closedExt best.ext hi (by omega : i ≤ k - 1 - 1)).contains_reach x y hy
      exact empty_subset _
    have a := sum_le_sum (s := Icc 1 (k - 1)) fun j _ =>
      card_le_card (sdiff_subset_sdiff (closedReachLe_mono_set D j sub) (closedReachLe_mono_set D j br))
    unfold extras
    omega
  · have u := (unexposed hk hi hi' best.sub hit).2
    have e : extras D k (raw D H i x) (multiRowSet (protect D k B) x) = 0 := by
      apply sum_eq_zero
      intro j _
      rw [sdiff_eq_empty_iff_subset.mpr (closedReachLe_mono_set D j (sub.trans u)),card_empty]
    omega
  · have late : ¬ i < k - 1 := fun l =>
      ne ⟨x,self_mem_multiResidualSet best.ext (by omega : i ≤ k - 1 - 1) x⟩
    have br : bare D k i x ⊆ raw D H i x := by simp [bare,late]
    have a := sum_le_sum (s := Icc 1 (k - 1)) fun j _ =>
      card_le_card (sdiff_subset_sdiff (closedReachLe_mono_set D j sub) (closedReachLe_mono_set D j br))
    unfold toll
    rw [ite_eq_right late]
    unfold extras
    omega
  exact (ne ⟨x,(unexposed hk hi hi' best.sub hit').1⟩).elim

theorem obstruction [Nontrivial V] (hk : 3 ≤ k) (free : IsQFree D (2 * k - 3))
    (hit : Cover D k B) (drop : Drop D k) :
    budget k (Fintype.card V) ≤ cost D k B := by
  have base := protect_ext hk free hit
  obtain ⟨H,best⟩ := exists_best base
  have short : IsQFree D (k - 1) := fun l hl le => free l hl (by omega)
  have p := price hk short base best drop
  have q := sum_le_sum (s := Icc 1 (k - 1)) fun i hi =>
    sum_le_sum (s := univ) fun x _ => local_cost hk best (mem_Icc.mp hi).1 (mem_Icc.mp hi).2 x
  simp only [sum_add_distrib,sum_const,card_univ,smul_eq_mul] at q
  unfold cost budget
  omega

end
end LeanCH.DirectCapstone.DiagonalRepair
