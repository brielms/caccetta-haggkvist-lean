import checkpoints.direct_capstone.DirectCH.GapChoice

/-! # Computing optimal signed routing losses using cuts alone -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareLift.Shortfall
open Finset
open scoped Classical
noncomputable section

open PathPrune Duplex DiagonalRepair SquareRate

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {w v a x y : V → ℝ} {h f : V → V → ℝ} {c d : ℝ} {r : ℕ}


variable {p b : V → V → ℝ}

def backSign (D : V → V → Prop) [DecidableRel D] (h : V → V → ℝ) (i k : V) :=
  1 - quote D h k i

def bill (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (h b : V → V → ℝ) :=
  ∑ i, w i * ∑ k ∈ rowSet (gaps D) i, b i k * |backSign D h i k|

def Priced (D : V → V → Prop) [DecidableRel D] (w a : V → ℝ) (h : V → V → ℝ)
    (c : ℝ) : Prop :=
  ∃ b, (∀ i, Tariff D w a i (backSign D h i) (b i)) ∧ bill D w h b ≤ c

private lemma priced_of_route (P : Route D w a p) (L : Law D w w h) :
    Priced D w a h (penalty D w h p) := by
  let R i k := w k * p i k
  let s := backSign D h
  let b i k := if 0 < (R i k - w k) * s i k then |R i k - w k| else 0
  have nn (i k) : 0 ≤ b i k := by unfold b; split <;> simp
  have at_sign (i k) : b i k * |s i k| = max 0 ((R i k - w k) * s i k) := by
    unfold b
    split
    · next h => rw [← abs_mul,abs_of_pos h,max_eq_right h.le]
    next h => rw [zero_mul,max_eq_left (le_of_not_gt h)]
  refine ⟨b,fun i => ⟨fun k _ => nn i k,?_,?_⟩,le_of_eq ?_⟩
  · intro t ht T sub
    let Z := rowSet (gaps D) i
    let A := Z.filter fun k => t ≤ -s i k
    let B := reached D i T
    have inc : B ⊆ Z := fun k hk => row_mem.mpr (reach_mem.mp hk).1
    have m : (∑ k ∈ Z \ B, R i k) ≤ ∑ j ∈ outN D i \ T, a j := by
      rw [sum_sdiff_eq_sub inc,sum_sdiff_eq_sub sub]
      exact sub_le_sub (P.mass i).le (P.cover i T sub)
    have stay : A \ B ⊆ Z \ B := sdiff_subset_sdiff (filter_subset _ _) (Subset.refl B)
    refine le_trans (b := ∑ k ∈ A \ B, (R i k + b i k)) ?_ ?_
    · refine sum_le_sum fun k hk => ?_
      have neg : s i k < 0 := neg_pos.mp (ht.trans_le (mem_filter.mp (mem_sdiff.mp hk).1).2)
      rcases lt_or_ge (R i k) (w k) with lt|le
      · rw [show b i k = |R i k - w k| from ite_eq_left
          (mul_pos_of_neg_of_neg (sub_neg.mpr lt) neg),abs_of_neg (sub_neg.mpr lt)]
        linarith only
      exact le.trans (le_add_of_nonneg_right (nn i k))
    rw [sum_add_distrib]
    exact add_le_add ((sum_le_sum_of_subset_of_nonneg stay (fun k hk _ =>
      mul_nonneg (L.pw k).le (P.prices i k (mem_sdiff.mp hk).1))).trans m)
      (sum_le_sum_of_subset_of_nonneg sdiff_subset (fun k _ _ => nn i k))
  · intro t ht T sub Y
    refine (P.cover i T sub).trans ?_
    refine le_trans (b := ∑ k ∈ reached D i T, (w k + b i k)) ?_ ?_
    · refine sum_le_sum fun k hk => ?_
      change R i k ≤ _
      have pos : 0 < s i k := ht.trans_le (Y k hk)
      rcases lt_or_ge (w k) (R i k) with lt|le
      · rw [show b i k = |R i k - w k| from ite_eq_left
          (mul_pos (sub_pos.mpr lt) pos),abs_of_pos (sub_pos.mpr lt)]
        linarith only
      exact le.trans (le_add_of_nonneg_right (nn i k))
    rw [sum_add_distrib]
    exact add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg
      (fun k hk => mem_filter.mpr ⟨row_mem.mpr (reach_mem.mp hk).1,Y k hk⟩)
      (fun k _ _ => nn i k))
  unfold bill penalty pairing
  refine sum_congr rfl fun i _ => congrArg (w i * ·) (sum_congr rfl fun k _ => ?_)
  rw [at_sign,mul_max_of_nonneg _ _ (L.pw k).le,mul_zero]
  unfold R s backSign
  rw [← mul_assoc,mul_sub (w k) (p i k) 1,mul_one]

/-- For fixed head demands, the two families of threshold cuts capture
the entire optimum. The cost bound need not be strict. -/
theorem priced_iff_route (L : Law D w w h) (na : ∀ j, 0 ≤ a j) :
    Priced D w a h c ↔ ∃ p, Route D w a p ∧ penalty D w h p ≤ c := by
  constructor
  · rintro ⟨b,cut,ub⟩
    choose r nn mass cover pay using fun i => (cut i).row L na
    let p i k := r i k / w k
    have eq (i k) : w k * p i k = r i k := mul_div_cancel₀ _ (L.pw k).ne'
    refine ⟨p,⟨na,fun i k hk => div_nonneg (nn i k hk) (L.pw k).le,
      fun i => by simp only [eq,mass],fun i T sub => by simp only [eq]; exact cover i T sub⟩,?_⟩
    refine le_trans ?_ ub
    unfold penalty bill pairing
    refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (L.pw i).le
    refine le_trans (le_of_eq ?_) (pay i)
    refine sum_congr rfl fun k _ => ?_
    rw [mul_max_of_nonneg _ _ (L.pw k).le,mul_zero,← mul_assoc,mul_sub (w k) (p i k) 1,eq,mul_one]
    rfl
  rintro ⟨p,P,ub⟩
  obtain ⟨b,B,e⟩ := priced_of_route P L
  exact ⟨b,B,e.trans ub⟩

end
end LeanCH.DirectCapstone.SquareLift.Shortfall
