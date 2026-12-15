import checkpoints.direct_capstone.DirectCH.DeletionScale

/-! # Exact induction on the number of vertices deleted at cutoff three -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareLift
open Finset
open scoped Classical
noncomputable section

namespace Peel

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
  {t : ℝ}

/-- Survivors pay once per lost edge. Their old prices can be used throughout. -/
def charge (D : V → V → Prop) [DecidableRel D] (t : ℝ) (T : Finset V) :=
  ∑ i ∈ Tᶜ, fee D t i * (1 + 3 * t) ^ ((outN D i ∩ T).card)

def Step (D : V → V → Prop) [DecidableRel D] (t : ℝ) : Prop :=
  ∃ T : Finset V, T.Nonempty ∧ T ≠ univ ∧
    charge D t T ≤ (1 + t) ^ T.card * ∑ i, fee D t i

/-- The change in energy depends only on the final deleted set. -/
theorem reprice (D : V → V → Prop) [DecidableRel D] (ht : 0 < t) (T : Finset V) :
    energy (fun i j : ↥(Tᶜ) => D i.val j.val) t =
      (1 + t) ^ Tᶜ.card * charge D t T := by
  let S := Tᶜ
  let E (i j : S) := D i.val j.val
  have count (i : S) : (outN E i).card + (outN D i.val ∩ T).card = (outN D i.val).card := by
    have eq : (outN E i).image Subtype.val = outN D i.val \ T := by
      ext y
      simp only [mem_image,mem_sdiff,mem_outN,E]
      constructor
      · rintro ⟨x,h,rfl⟩
        exact ⟨h,mem_compl.mp x.property⟩
      exact fun h => ⟨⟨y,mem_compl.mpr h.2⟩,h.1,rfl⟩
    have e := card_sdiff_add_card_inter (outN D i.val) T
    rw [← eq,card_image_of_injective _ Subtype.val_injective] at e
    exact e
  unfold energy charge
  rw [Fintype.card_coe,← sum_coe_sort Tᶜ
    (fun i => fee D t i * (1 + 3*t) ^ (outN D i ∩ T).card)]
  congr 1
  apply sum_congr rfl
  intro i _
  unfold fee
  rw [← count i,pow_add]
  have p : 0 < 1 + 3 * t := by positivity
  field_simp
  rfl

/-- For a singleton, the deleted row pays for excess incoming mass. -/
lemma charge_one (hf : IsQFree D 3) (t : ℝ) (j : V) :
    charge D t {j} + fee D t j = (∑ i, fee D t i) + 3 * t * inLoad D (fee D t) j := by
  let f (i) := fee D t i * (1 + 3 * t) ^ ((outN D i ∩ {j}).card)
  have eq (i : V) : f i = fee D t i + 3 * t * (if D i j then fee D t i else 0) := by
    by_cases h : D i j
    · have h1 : outN D i ∩ {j} = {j} := inter_eq_right.mpr
        (singleton_subset_iff.mpr (mem_outN.mpr h))
      simp only [f,h1,card_singleton,pow_one,h,↓reduceIte]
      ring
    have h2 : outN D i ∩ {j} = ∅ := by ext x; simp [mem_outN,h]
    simp [f,h2,h]
  have fj : f j = fee D t j := by rw [eq]; simp [isQFree_irrefl (by decide) hf j]
  calc
    _ = ∑ i, f i := by
      rw [← sum_add_sum_compl ({j} : Finset V) f, sum_singleton,fj,add_comm]
      rfl
    _ = _ := by
      simp_rw [eq]
      rw [sum_add_distrib,← mul_sum]
      simp [inLoad,inN,sum_filter]

omit [DecidableEq V] in
private lemma single [Nonempty V] (hf : IsQFree D 3) (ht : 0 < t)
    (h : Fintype.card V ≤ 1) : 1 ≤ energy D t := by
  have sub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp h
  let u : V := Classical.arbitrary V
  have he : outN D u = ∅ := by
    ext y
    rw [Subsingleton.elim y u]
    simp [mem_outN,isQFree_irrefl (by decide) hf u]
  have hu : (univ : Finset V) = {u} := by ext x; simp [Subsingleton.elim x u]
  have hi : Fintype.card V = 1 := by rw [← card_univ,hu,card_singleton]
  simp only [energy,hi,pow_one,hu,sum_singleton,fee,he,card_empty,pow_zero,div_one,mul_one]
  linarith

def Stuck (D : V → V → Prop) [DecidableRel D] (t : ℝ) : Prop :=
  energy D t < 1 ∧ ¬ Step D t

/-- Iterate successful deletions until no proper batch can pay.
The rate is fixed for the entire recursion. -/
theorem descend {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop}
    [DecidableRel D] [Nonempty V] (hf : IsQFree D 3) (ht : 0 < t) (low : energy D t < 1) :
    ∃ (X : Type) (_ : Fintype X) (_ : Nonempty X) (_ : DecidableEq X)
      (E : X → X → Prop) (_ : DecidableRel E), IsQFree E 3 ∧ Stuck E t := by
  by_cases h : Step D t
  · obtain ⟨T,ne,miss,le⟩ := h
    have lt : Fintype.card ↥(Tᶜ) < Fintype.card V := by
      rw [Fintype.card_coe,card_compl]
      have a := card_le_univ T
      have b := card_pos.mpr ne
      omega
    have nei : Tᶜ.Nonempty := by
      by_contra h
      exact miss (by simpa using not_nonempty_iff_eq_empty.mp h)
    let _ : Nonempty ↥(Tᶜ) := nei.to_subtype
    apply descend (isQFree_subtype hf (· ∈ Tᶜ)) ht
    rw [reprice D ht T]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left le (by positivity)) _
    have eq : Tᶜ.card + T.card = Fintype.card V := by
      rw [card_compl, Nat.sub_add_cancel (card_le_univ T)]
    rw [← mul_assoc,← pow_add,eq]
    exact low
  exact ⟨V,inferInstance,inferInstance,inferInstance,D,inferInstance,hf,low,h⟩
termination_by Fintype.card V
decreasing_by exact lt

def One (D : V → V → Prop) [DecidableRel D] (t : ℝ) : Prop :=
  ∃ j, 3 * t * inLoad D (fee D t) j ≤ t * (∑ i, fee D t i) + fee D t j

theorem One.step (hf : IsQFree D 3) (hn : 1 < Fintype.card V) (h : One D t) :
    Step D t := by
  obtain ⟨j,hj⟩ := h
  have miss : ({j} : Finset V) ≠ univ := by
    intro e
    rw [← card_univ,← e,card_singleton] at hn
    omega
  refine ⟨{j},singleton_nonempty _,miss,?_⟩
  rw [card_singleton,pow_one]
  linarith only [hj,charge_one hf t j]

theorem Stuck.large [Nonempty V] (s : Stuck D t) (hf : IsQFree D 3) (ht : 0 < t) :
    1 < Fintype.card V :=
  lt_of_not_ge fun h => (single hf ht h).not_gt s.1

theorem Stuck.reverse [Nonempty V] (hf : IsQFree D 3) (ht : 0 < t)
    (s : Stuck D t) (j : V) :
    t * (∑ i, fee D t i) + fee D t j < 3 * t * inLoad D (fee D t) j := by
  exact lt_of_not_ge fun le => s.2 (One.step hf (s.large hf ht) ⟨j,le⟩)

end Peel

end
end LeanCH.DirectCapstone.SquareLift
