import checkpoints.direct_capstone.DirectCH.ArcCoupling
import checkpoints.direct_capstone.DirectCH.ResidualFlowCapstone

/-! # A shared bound for all prices up to the vertex weights -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SharedPayment
open Finset
open scoped Classical
noncomputable section

open ResidualFlow
variable {V : Type*} [Fintype V] {D : V → V → Prop} {w p x : V → ℝ}

/-- Exact second neighbors exclude the source and direct successors. -/
def second (D : V → V → Prop) (i j : V) :=
  j ≠ i ∧ ¬ D i j ∧ ∃ k, D i k ∧ D k j

def drift (D : V → V → Prop) (i j : V) : ℝ :=
  (if D j i then 1 else 0) - (if D i j then 1 else 0)

def diff (D : V → V → Prop) (i j : V) : ℝ :=
  (if second D i j then 1 else 0) - (if D i j then 1 else 0)

def col (M : V → V → ℝ) (p : V → ℝ) (j : V) : ℝ := ∑ i, p i * M i j

def score (D : V → V → Prop) (w x : V → ℝ) (i : V) : ℝ :=
  ∑ j, (drift D i j * w j + diff D i j * x j)

def margin (D : V → V → Prop) (p w : V → ℝ) : ℝ :=
  ∑ j, (col (drift D) p j + min 0 (col (diff D) p j)) * w j

def Law (p : V → ℝ) : Prop := (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1

lemma interchange (D : V → V → Prop) (p w x : V → ℝ) :
    ∑ i, p i * score D w x i =
      ∑ j, (col (drift D) p j * w j + col (diff D) p j * x j) := by
  simp only [score,col,mul_sum,sum_mul,mul_add,← mul_assoc,← sum_add_distrib]
  rw [sum_comm]

theorem lower (nx : ∀ j, 0 ≤ x j) (xw : ∀ j, x j ≤ w j) :
    margin D p w ≤ ∑ i, p i * score D w x i := by
  rw [interchange]
  apply sum_le_sum
  intro j _
  rw [add_mul]
  apply add_le_add le_rfl
  rcases le_total 0 (col (diff D) p j) with h | h
  · rw [min_eq_left h,zero_mul]
    exact mul_nonneg h (nx j)
  rw [min_eq_right h]
  exact mul_le_mul_of_nonpos_left (xw j) h

def corner (w : V → ℝ) (S : Finset V) (j : V) := if j ∈ S then w j else 0

/-- One subset realizes the entire negative part, including when some
vertex weights vanish. -/
theorem sharp (D : V → V → Prop) (p w : V → ℝ) :
    ∃ S, margin D p w = ∑ i, p i * score D w (corner w S) i := by
  refine ⟨univ.filter fun j => col (diff D) p j ≤ 0,?_⟩
  rw [interchange]
  apply sum_congr rfl
  intro j _
  simp only [corner,mem_filter,mem_univ,true_and,add_mul]
  split
  · next h => rw [min_eq_right h]
  · next h => rw [min_eq_left (le_of_not_ge h),zero_mul,mul_zero]

lemma exists_row (law : Law p) (ok : 0 ≤ margin D p w)
    (nx : ∀ j, 0 ≤ x j) (xw : ∀ j, x j ≤ w j) : ∃ i, 0 ≤ score D w x i := by
  by_contra! h
  have live : ∃ i, 0 < p i := by
    by_contra! bad
    have h0 (i) := le_antisymm (bad i) (law.1 i)
    simpa [h0] using law.2
  obtain ⟨i,hi⟩ := live
  exact (ok.trans (lower nx xw)).not_gt (sum_neg'
    (fun j _ => mul_nonpos_of_nonneg_of_nonpos (law.1 j) (h j).le)
    ⟨i,mem_univ _,mul_neg_of_pos_of_neg hi (h i)⟩)

/-- The two-step comparison pays the standard shifted bound at one
vertex. This uses the ban on directed triangles at the selected row. -/
theorem weighted [DecidableRel D] (free : IsQFree D 3) (law : Law p)
    (nw : ∀ j, 0 ≤ w j) (ok : 0 ≤ margin D p w) :
    ∃ i, w i + 3 * (∑ j ∈ outN D i, w j) ≤ ∑ j, w j := by
  obtain ⟨i,hi⟩ := exists_row law ok nw (fun _ => le_rfl)
  have bound (j) (_ : j ∈ univ) :
      drift D i j * w j + diff D i j * w j +
        (if j = i then w j else 0) + 3 * (if D i j then w j else 0) ≤ w j := by
    unfold drift diff
    by_cases eq : j = i
    · subst j
      simp [second,isQFree_irrefl (by decide : 1 ≤ 3) free i]
    by_cases ij : D i j
    · have ji := isQFree_asymm (by decide : 2 ≤ 3) free ij
      simp [second,eq,ij,ji]
      linarith
    by_cases ji : D j i
    · have miss : ¬ second D i j := by
        rintro ⟨_,_,k,ik,kj⟩
        exact ResidualFlow.isQFree_no_tri free ik kj ji
      simp [eq,ij,ji,miss]
    simp only [ite_eq_right eq,ite_eq_right ij,ite_eq_right ji]
    split <;> linarith [nw j]
  have le := sum_le_sum bound
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,sum_ite_eq',ite_eq_left (mem_univ i),
    ← sum_filter] at le
  refine ⟨i,?_⟩
  change score D w w i + w i + 3 * (∑ j ∈ outN D i, w j) ≤ _ at le
  linarith

theorem order [DecidableRel D] (free : IsQFree D 3) (law : Law p)
    (ok : 0 ≤ margin D p (fun _ => 1)) {r : ℕ}
    (deg : ∀ i, r ≤ (outN D i).card) : 3 * r < Fintype.card V := by
  obtain ⟨i,le⟩ := weighted free law (fun _ => zero_le_one) ok
  simp only [sum_const,nsmul_eq_mul,mul_one,card_univ] at le
  have : 1 + 3 * (outN D i).card ≤ Fintype.card V := by exact_mod_cast le
  have := deg i
  omega

/-- If the winning row can depend arbitrarily on the prices, one
common probability still suffices to pay all prices. -/
theorem iff_prices [Nonempty V] (nw : ∀ j, 0 ≤ w j) :
    (∃ p, Law p ∧ 0 ≤ margin D p w) ↔
      ∀ x : V → ℝ, (∀ j, 0 ≤ x j) → (∀ j, x j ≤ w j) → ∃ i, 0 ≤ score D w x i := by
  constructor
  · rintro ⟨p,law,ok⟩ x nx xw
    exact exists_row law ok nx xw
  intro test
  let M (i : V) (S : Finset V) := score D w (corner w S) i
  have games (a : Finset V → ℝ) (nn : ∀ S, 0 ≤ a S) :
      ∃ i, 0 ≤ ∑ S, M i S * a S := by
    let t := ∑ S, a S
    rcases (show 0 ≤ t from sum_nonneg fun S _ => nn S).eq_or_lt with eq | pos
    · have z (S) : a S = 0 := le_antisymm
        ((single_le_sum (f := a) (fun T _ => nn T) (mem_univ S)).trans_eq eq.symm) (nn S)
      exact ⟨Classical.arbitrary V,by simp [z]⟩
    let x (j : V) := (∑ S, corner w S j * a S) / t
    have nx (j : V) : 0 ≤ x j := by
      refine div_nonneg (sum_nonneg fun S _ => mul_nonneg ?_ (nn S)) pos.le
      unfold corner
      split <;> [exact nw j; exact le_rfl]
    have xw (j : V) : x j ≤ w j := by
      apply (div_le_iff₀ pos).mpr
      unfold t
      rw [mul_sum]
      apply sum_le_sum
      intro S _
      apply mul_le_mul_of_nonneg_right _ (nn S)
      unfold corner
      split <;> [exact le_rfl; exact nw j]
    obtain ⟨i,hi⟩ := test x nx xw
    refine ⟨i, (mul_nonneg hi pos.le).trans_eq ?_⟩
    unfold M score
    simp only [sum_mul]
    conv_rhs => rw [sum_comm]
    apply sum_congr rfl
    intro j _
    rw [add_mul,mul_assoc (diff D i j),show x j * t = ∑ S, corner w S j * a S from
      div_mul_cancel₀ _ pos.ne',mul_sum]
    simp only [add_mul,sum_add_distrib]
    rw [← mul_sum]
    congr 1
    rw [mul_sum]
    simp only [mul_assoc]
  obtain ⟨p,nn,one,best⟩ := (Endpoint.minimax M).mp games
  refine ⟨p,⟨nn,one⟩,?_⟩
  obtain ⟨S,eq⟩ := sharp D p w
  rw [eq]
  exact best S

end
end LeanCH.DirectCapstone.SharedPayment
