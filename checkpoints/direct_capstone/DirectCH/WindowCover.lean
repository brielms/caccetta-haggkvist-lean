import checkpoints.direct_capstone.DirectCH.WindowRate

/-! # Weighted CH at three from consecutive covers with optional arcs -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareLift
open Finset
open scoped Classical
noncomputable section

namespace Window
variable {V : Type} [Fintype V] [DecidableEq V] {t : Equiv.Perm V} {q : V → ℝ}
    {D : V → V → Prop} [DecidableRel D] {B : V → Finset V}

def bit (D : V → V → Prop) [DecidableRel D] (t : Equiv.Perm V) (i : V) :=
  decide (D i (t i))

def mark (B : V → Finset V) (j i : V) : ℝ := if j ∈ B i then 1 else 0

/-- The base rows at i, t i and t² i partition all but the two
indicated labels. An arc to the next label is optional. If two
consecutive optional arcs occur, the opposite arc in the third
base row must be absent. -/
structure Frame (D : V → V → Prop) (t : Equiv.Perm V) (B : V → Finset V) : Prop where
  cover : ∀ i j, mark B j i + mark B j (t i) + mark B j (t (t i)) =
    1 - (if t i = j then 1 else 0) - if t (t i) = j then 1 else 0
  back : ∀ j, j ∈ B (t (t j))
  sub : ∀ i j, D i j → j ∈ B i ∨ j = t i

omit [DecidableEq V] in
lemma sum_price_mul (t : Equiv.Perm V) (q f : V → ℝ) :
    (∑ i, price t q i * f i) = ∑ i, q i * (f i + f (t i) + f (t (t i))) := by
  have shift (g h : V → ℝ) : (∑ i, g (t.symm i) * h i) = ∑ i, g i * h (t i) := by
    rw [← Equiv.sum_comp t (fun i => g (t.symm i) * h i)]
    simp only [Equiv.symm_apply_apply]
  simp only [price,add_mul,mul_add,sum_add_distrib]
  rw [shift (fun i => q (t.symm i)) f,shift q (fun i => f (t i)),shift q f]
  ring

omit [DecidableEq V] in
lemma sum_price (t : Equiv.Perm V) (q : V → ℝ) :
    ∑ i, price t q i = 3 * ∑ i, q i := by
  have h := sum_price_mul t q (fun _ => 1)
  simpa only [mul_one,one_mul,← sum_mul,show (1 : ℝ) + 1 + 1 = 3 by norm_num,mul_comm] using h

omit [DecidableRel D] in
lemma Frame.base (h : Frame D t B) (q : V → ℝ) (j : V) :
    (∑ i, price t q i * mark B j i) =
      (∑ i, q i) - q (t.symm j) - q (t.symm (t.symm j)) := by
  rw [sum_price_mul]
  simp only [h.cover,mul_sub,mul_one,mul_ite,mul_zero,sum_sub_distrib,
    ← Equiv.eq_symm_apply,sum_ite_eq',mem_univ,ite_true]

lemma Frame.bill (h : Frame D t B) (hf : IsQFree D 3)
    {p : V → ℝ} (np : ∀ i, 0 ≤ p i) (j : V) :
    (∑ i ∈ inN D j, p i) + (if bit D t j && bit D t (t j) then p (t (t j)) else 0) ≤
      (∑ i, p i * mark B j i) + if bit D t (t.symm j) then p (t.symm j) else 0 := by
  let C := univ.filter fun i => j ∈ B i
  let T := if bit D t (t.symm j) then insert (t.symm j) C else C
  have sub : inN D j ⊆ T := by
    intro i hi
    have edge := mem_inN.mp hi
    rcases h.sub i j edge with hit|eq
    · have c : i ∈ C := mem_filter.mpr ⟨mem_univ _,hit⟩
      unfold T
      split
      · exact mem_insert_of_mem c
      exact c
    subst j
    simp [T,bit,edge]
  have upper : (∑ i ∈ T, p i) ≤
      (∑ i, p i * mark B j i) + if bit D t (t.symm j) then p (t.symm j) else 0 := by
    have base : (∑ i, p i * mark B j i) = ∑ i ∈ C, p i := by simp [C,mark,mul_ite,sum_filter]
    rw [base]
    unfold T
    split
    · by_cases hj : t.symm j ∈ C
      · rw [insert_eq_of_mem hj]
        exact le_add_of_nonneg_right (np _)
      rw [sum_insert hj,add_comm]
    rw [add_zero]
  refine le_trans ?_ upper
  split
  · rename_i active
    simp only [bit,Bool.and_eq_true,decide_eq_true_eq] at active
    have nh : t (t j) ∉ inN D j :=
      fun e => isQFree_no_tri le_rfl hf active.1 active.2 (mem_inN.mp e)
    have inside : t (t j) ∈ C := mem_filter.mpr ⟨mem_univ _,h.back j⟩
    have extra : t (t j) ∈ T := by
      unfold T
      split
      · exact mem_insert_of_mem inside
      exact inside
    rw [add_comm,← sum_insert nh]
    exact sum_le_sum_of_subset_of_nonneg (insert_subset extra sub) (fun i _ _ => np i)
  rw [add_zero]
  exact sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => np i)

theorem Frame.column (h : Frame D t B) (hf : IsQFree D 3) (r : Rates t (bit D t) q)
    (j : V) : price t q j + 3 * (∑ i ∈ inN D j, price t q i) ≤ ∑ i, price t q i := by
  have e := h.bill hf r.nn j
  rw [h.base] at e
  rw [sum_price]
  have law := r.col j
  unfold price at e law ⊢
  linarith only [e,law]

def Law (D : V → V → Prop) [DecidableRel D] : Prop :=
  ∃ p : V → ℝ, (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧ ∀ j, 0 ≤ Donor.slack D p j

theorem Frame.law [Nonempty V] (h : Frame D t B) (hf : IsQFree D 3) : Law D := by
  obtain ⟨c,r⟩ := rates t (bit D t)
  let p := price t c
  let m := ∑ i, p i
  obtain ⟨i,hi⟩ := r.nz
  have pos : 0 < m := hi.trans_le (single_le_sum (f := p) (fun j _ => r.nn j) (mem_univ i))
  refine ⟨fun j => p j / m,fun j => div_nonneg (r.nn _) pos.le,?_,fun j => ?_⟩
  · rw [← sum_div]
    exact div_self pos.ne'
  rw [Donor.slack,← sum_div,← mul_div_assoc,sub_nonneg]
  rw [le_sub_iff_add_le,← add_div,div_le_iff₀ pos,one_mul,add_comm]
  exact h.column hf r j

omit [DecidableEq V] in
theorem Law.weighted (h : Law D) {w : V → ℝ} (nw : ∀ j, 0 ≤ w j) :
    ∃ i, w i + 3 * (∑ j ∈ outN D i, w j) ≤ ∑ j, w j := by
  obtain ⟨p,np,one,cols⟩ := h
  exact Donor.weighted np one cols nw

end Window

end
end LeanCH.DirectCapstone.SquareLift
