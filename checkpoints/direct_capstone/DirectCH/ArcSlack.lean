import checkpoints.direct_capstone.DirectCH.ArcAlternative

/-! # A support budget for both paying rows and their slack -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareLift
open Finset
open scoped Classical
noncomputable section

namespace Table
variable {I X : Type} [Fintype I] [Fintype X]
  {C : I → X → ℝ} {p : I → ℝ} {z : X → ℝ}

def augment (C : I → X → ℝ) : I ⊕ X → X → ℝ
  | .inl i => C i
  | .inr x => fun y => if y = x then 1 else 0

theorem unit_frame (C : I → X → ℝ) : ∃ R, Frame (augment C) R := by
  refine ⟨fun i x => if i = Sum.inr x then 1 else 0, fun _ _ => by dsimp only; split <;> norm_num,?_⟩
  intro x i
  simp [mul_ite,augment]

def used {Y : Type} [Fintype Y] (q : Y → ℝ) := (univ.filter fun i => q i ≠ 0).card

/-- Every strictly negative column uses one unit row to cancel it. -/
def SparsePay (C : I → X → ℝ) : Prop :=
  ∃ q : I → ℝ, (∀ i, 0 ≤ q i) ∧ 0 < ∑ i, q i ∧ (∀ x, blend C q x ≤ 0) ∧
    used q + used (blend C q) ≤ Fintype.card X + 1

theorem Neutral.vector (neutral : Neutral C) :
    ∃ q, (∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1 ∧
      (∀ x, blend C q x = 0) ∧ used q ≤ Fintype.card X + 1 := by
  obtain ⟨S,r,size,pos,mass,off⟩ := neutral
  let q (i) := if i ∈ S then r i else 0
  refine ⟨q,fun i => by unfold q; split; exact (pos _ ‹_›).le; exact le_rfl,?_,?_,?_⟩
  · simpa [q,← sum_filter] using mass
  · intro x
    simpa [blend,q,ite_mul,← sum_filter] using off x
  refine le_trans (card_le_card ?_) size
  intro i hi
  by_contra miss
  exact (mem_filter.mp hi).2 (by simp [q,miss])

theorem unpack (n : Neutral (augment C)) : SparsePay C := by
  obtain ⟨q,nn,one,off,size⟩ := n.vector
  let r (i : I) := q (.inl i)
  have nr (i) : 0 ≤ r i := nn _
  have eq (x : X) : blend C r x = -q (.inr x) := by
    have h := off x
    rw [blend,Fintype.sum_sum_type] at h
    simpa [augment,r,blend,mul_ite] using (eq_neg_of_add_eq_zero_left h)
  refine ⟨r,nr,?_,fun x => (eq x).trans_le (neg_nonpos.mpr (nn _)),?_⟩
  · by_contra! low
    have r0 := (sum_eq_zero_iff_of_nonneg (s := univ) (f := r)
      (fun i _ => nr i)).mp (le_antisymm low (sum_nonneg fun i _ => nr i))
    have v0 (x : X) : q (.inr x) = 0 := by
      have e := eq x
      simpa only [blend,fun i => r0 i (mem_univ _),zero_mul,sum_const_zero,eq_neg_iff_add_eq_zero,
        zero_add] using e
    rw [Fintype.sum_sum_type] at one
    change (∑ i, r i) + _ = 1 at one
    simp [v0,fun i => r0 i (mem_univ _)] at one
  · have cards : used q = used r + used (blend C r) := by
      unfold used
      simp only [card_eq_sum_ones, sum_filter, Fintype.sum_sum_type,eq,neg_ne_zero,r]
    rwa [cards] at size

variable {w : X → ℝ}

theorem forbid {S : Finset (I ⊕ X)} {r : I ⊕ X → ℝ}
    (b : Basis (augment C) S r w)
    (p : I → ℝ) (nn : ∀ i, 0 ≤ p i) (mass : 0 < ∑ i, p i) :
    ∃ x, 0 < blend C p x := by
  have floor (x) : 1 ≤ w x := by
    simpa [eval,augment,ite_mul] using b.high (.inr x)
  have hi (i : I) : 1 ≤ eval C w i := b.high (.inl i)
  by_contra! bad
  have low : 0 < ∑ i, p i * eval C w i :=
    mass.trans_le (sum_le_sum fun i _ => le_mul_of_one_le_right (nn i) (hi i))
  rw [exchange] at low
  exact low.not_ge (sum_nonpos fun x _ =>
    mul_nonpos_of_nonpos_of_nonneg (bad x) (zero_le_one.trans (floor x)))

end Table

end
end LeanCH.DirectCapstone.SquareLift
