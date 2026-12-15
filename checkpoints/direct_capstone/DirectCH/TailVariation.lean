import checkpoints.direct_capstone.DirectCH.QuadHinge

/-! # Lower degree tails by deleting a fraction of a vertex -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareLift
open Finset
open scoped Classical
noncomputable section

namespace Tail

variable {V : Type*} [Fintype V] {D : V → V → Prop} [DecidableRel D]
  {w : V → ℝ} {t α : ℝ}

def area (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (t : ℝ) : ℝ :=
  ∑ i, quadHingeTerm t (inLoad D w i) (w i)

def score (D : V → V → Prop) [DecidableRel D] (α : ℝ) (w : V → ℝ) (t : ℝ) :=
  area D w t - 2 * α * t

def Best (D : V → V → Prop) [DecidableRel D] (α : ℝ) (w : V → ℝ) (t : ℝ) : Prop :=
  ∀ (p : V → ℝ) (s : ℝ), (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 →
    score D α w t ≤ score D α p s

/-- Test any upper bound on the change at arbitrarily small positive steps. -/
lemma slope {a b c : ℝ} (cp : 0 < c)
    (test : ∀ e : ℝ, 0 < e → e < c → 0 ≤ e * (a + b * e)) : 0 ≤ a := by
  by_contra! h
  let e := min (c / 2) (-a / (|b| + 1))
  have ep : 0 < e := lt_min (by positivity) (div_pos (neg_pos.mpr h) (by positivity))
  have small : e < c := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have le : e * (|b| + 1) ≤ -a :=
    (le_div_iff₀ (by positivity : 0 < |b| + 1)).mp (min_le_right _ _)
  have x : a + b * e < 0 := by
    linarith only [le,ep,mul_le_mul_of_nonneg_right (le_abs_self b) ep.le]
  exact (mul_neg_of_pos_of_neg ep x).not_ge (test e ep small)

lemma mass (nn : ∀ i, 0 ≤ w i)
    (best : ∀ s, score D α w t ≤ score D α w s) :
    (∑ i, qhCut D w t i) = α := by
  have one : (0:ℝ) < 1 := by norm_num
  have hi : 0 ≤ (α - ∑ i, qhCut D w t i) := by
    apply slope (b := Fintype.card V) one
    intro e ep _
    have h := sum_le_sum (s := univ) fun i _ =>
      quadHingeTerm_sub_tau_le (τ := t) (o := inLoad D w i) (nn i) ep.le
    rw [sum_add_distrib,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,
      ← sum_mul,← mul_sum] at h
    have r := best (t - e)
    unfold score area at r
    unfold qhCut
    linarith only [r,h]
  have lo : 0 ≤ (∑ i, qhCut D w t i) - α := by
    apply slope (b := Fintype.card V) one
    intro e ep _
    have h := sum_le_sum (s := univ) fun i _ =>
      quadHingeTerm_add_tau_le (τ := t) (o := inLoad D w i) (nn i) ep.le
    rw [sum_add_distrib,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,
      ← sum_mul,← mul_sum] at h
    have r := best (t + e)
    unfold score area at r
    unfold qhCut
    linarith only [r,h]
  linarith only [hi,lo]

variable [DecidableEq V]

def trim (w : V → ℝ) (v : V) (e : ℝ) (i : V) := w i - if i = v then e else 0

lemma area_trim (irr : ∀ i, ¬D i i) (nn : ∀ i, 0 ≤ w i) (v : V) {e : ℝ}
    (ep : 0 ≤ e) (ew : e ≤ w v) :
    area D (trim w v e) t ≤ area D w t - 2 * qhSlackB D w t v * e +
      2 * outLoad D (qhCut D w t) v * e + 2 * Fintype.card V * e ^ 2 := by
  have cut (i) : inLoad D (trim w v e) i = inLoad D w i - (if D v i then e else 0) := by
    unfold inLoad trim
    rw [sum_sub_distrib]
    simp [mem_inN]
  have row (i) : quadHingeTerm t (inLoad D (trim w v e) i) (trim w v e i) ≤
      quadHingeTerm t (inLoad D w i) (w i) -
      (if i = v then 2 * qhSlackB D w t v * e else 0) +
      (if D v i then 2 * qhCut D w t i * e else 0) + 2 * e ^ 2 := by
    rw [cut]
    by_cases h : i = v
    · subst i
      simp only [trim,irr v,↓reduceIte,sub_zero,add_zero]
      unfold qhSlackB
      exact (quadHingeTerm_sub_w_le ep ew).trans
        (le_add_of_nonneg_right (by positivity))
    by_cases hi : D v i
    · simp only [trim,h,hi,↓reduceIte,sub_zero]
      exact quadHingeTerm_sub_o_le (nn i) ep
    simp only [trim,h,hi,↓reduceIte,sub_zero,add_zero]
    exact le_add_of_nonneg_right (by positivity)
  have s := sum_le_sum (s := univ) fun i _ => row i
  rw [sum_add_distrib,sum_add_distrib,sum_sub_distrib,sum_const,card_univ,
    nsmul_eq_mul,sum_ite_eq',ite_eq_left (mem_univ v),← sum_filter,← sum_mul,← mul_sum] at s
  unfold outLoad outN area
  linarith only [s]

theorem floor (irr : ∀ i, ¬D i i) (nn : ∀ i, 0 ≤ w i) (tot : ∑ i, w i = 1)
    (best : Best D α w t) (v : V) (vp : 0 < w v) :
    α * t - area D w t + qhSlackB D w t v ≤ outLoad D (qhCut D w t) v := by
  apply sub_nonneg.mp
  apply slope (b := (Fintype.card V : ℝ) - score D α w t / 2)
    (lt_min vp (by norm_num : (0:ℝ) < 1))
  intro e ep es
  obtain ⟨ew,lt⟩ := lt_min_iff.mp es
  have pos := sub_pos.mpr lt
  let p := trim w v e
  have pn (i) : 0 ≤ p i := by
    by_cases h : i = v
    · simpa [p,trim,h] using (sub_nonneg.mpr ew.le)
    simpa [p,trim,h] using nn i
  have pt : ∑ i, p i = 1 - e := by simp [p,trim,sum_sub_distrib,tot]
  let c := (1 - e)⁻¹
  have cp : 0 < c := inv_pos.mpr pos
  have eq : ∑ i, c * p i = 1 := by rw [← mul_sum,pt,inv_mul_cancel₀ pos.ne']
  have test := best (fun i => c * p i) (c * t) (fun i => mul_nonneg cp.le (pn i)) eq
  have scale : area D (fun i => c * p i) (c * t) = c ^ 2 * area D p t := by
    simp only [area,inLoad_scale,quadHingeTerm_scale cp.le,mul_sum]
  unfold score at test
  rw [scale] at test
  have a : (1 - e) ^ 2 * (area D w t - 2 * α * t) ≤ area D p t - 2 * α * t * (1 - e) := by
    apply (mul_le_mul_of_nonneg_left test (sq_nonneg (1 - e))).trans
    apply le_of_eq
    unfold c
    field_simp
  unfold score
  have h : area D p t ≤ _ := area_trim (t := t) irr nn v ep.le ew.le
  linarith only [a,h]

end Tail

end
end LeanCH.DirectCapstone.SquareLift
