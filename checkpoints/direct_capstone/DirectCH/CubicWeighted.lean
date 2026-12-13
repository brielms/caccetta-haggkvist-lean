import checkpoints.direct_capstone.DirectCH.CubicDegree

/-! # Uniform improvement with arbitrary nonnegative weights -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.PathPrune.Separation
open Finset Cost
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} {b δ d : ℝ} {T : V → Finset V}

private def Bound (c : ℝ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (D : V → V → Prop)
    [DecidableRel D] (r : ℕ), IsQFree D 3 → (∀ i, r ≤ (outN D i).card) →
      (r : ℝ) ≤ c * ((Fintype.card V : ℝ) - 1)

variable {c : ℝ}

/-- Round only after obtaining one common strictly positive margin. -/
private lemma probability [Nonempty V] (hc : 0 ≤ c) (bound : Bound c)
    (free : IsQFree D 3) (nn : ∀ i, 0 ≤ w i) (tot : ∑ i, w i = 1) :
    ∃ i, (∑ j ∈ outN D i, w j) ≤ c := by
  classical
  by_contra! strict
  obtain ⟨u, _, lo⟩ := exists_min_image univ (fun i => ∑ j ∈ outN D i, w j) univ_nonempty
  let ε := (∑ j ∈ outN D u, w j) - c
  have ep : 0 < ε := sub_pos.mpr (strict u)
  obtain ⟨k, hk⟩ := exists_nat_gt (c * Fintype.card V / ε)
  have kp : 0 < (k : ℝ) := lt_of_le_of_lt (by positivity) hk
  let m (i : V) := ⌈(k : ℝ) * w i⌉₊
  have up : (Fintype.card (Copy m) : ℝ) ≤ (k : ℝ) + Fintype.card V := by
    have q := sum_le_sum (s := univ) fun i _ =>
      (Nat.ceil_lt_add_one (mul_nonneg kp.le (nn i))).le
    rw [Fintype.card_sigma]
    simp only [sum_add_distrib, ← mul_sum, tot, sum_const, card_univ, nsmul_eq_mul, mul_one] at q
    simpa only [Fintype.card_fin, Nat.cast_sum, m] using q
  obtain ⟨i, hi⟩ : ∃ i, 0 < w i := by
    by_contra! no
    simp [fun i => le_antisymm (no i) (nn i)] at tot
  let _ : Nonempty (Copy m) := ⟨⟨i, ⟨0, Nat.ceil_pos.mpr (mul_pos kp hi)⟩⟩⟩
  obtain ⟨a, _, sm⟩ := exists_min_image univ
    (fun j => (outN (liftD D m) j).card) univ_nonempty
  have test := bound (Copy m) (liftD D m) _ (lift_free free m) (fun j => sm j (mem_univ j))
  have eq : outN (liftD D m) a = fiberAll m (outN D a.1) := by
    ext j
    rw [mem_outN, fiberAll_mem, mem_outN]
    rfl
  rw [eq, fiberAll_size] at test
  have mult : (k : ℝ) * (∑ j ∈ outN D a.1, w j) ≤ ∑ j ∈ outN D a.1, (m j : ℝ) := by
    rw [mul_sum]
    exact sum_le_sum fun j _ => Nat.le_ceil _
  have strict' := (div_lt_iff₀ ep).mp hk
  unfold ε at strict'
  linarith only [strict', mult, test, mul_le_mul_of_nonneg_left up hc, hc,
    mul_le_mul_of_nonneg_left (lo a.1 (mem_univ _)) kp.le]

private lemma product_row {U : Type} [Fintype U] [DecidableEq U]
    {E : U → U → Prop} [DecidableRel E] [DecidableRel (lex D E)]
    (free : IsQFree D 3) (w : V → ℝ) (v : U → ℝ) (tv : ∑ i, v i = 1) (x : V × U) :
    (∑ p ∈ outN (lex D E) x, w p.1 * v p.2) =
      (∑ j ∈ outN D x.1, w j) + w x.1 * ∑ j ∈ outN E x.2, v j := by
  have eq : outN (lex D E) x =
      (outN D x.1 ×ˢ univ) ∪ ({x.1} ×ˢ outN E x.2) := by
    ext p
    simp only [mem_outN, lex, mem_union, mem_product, mem_univ, and_true, mem_singleton, eq_comm]
  have dis : Disjoint (outN D x.1 ×ˢ (univ : Finset U)) ({x.1} ×ˢ outN E x.2) := by
    refine disjoint_left.mpr fun p hp h => ?_
    have e := mem_singleton.mp (mem_product.mp h).1
    have arc := mem_outN.mp (mem_product.mp hp).1
    rw [e] at arc
    exact isQFree_irrefl (by decide) free _ arc
  rw [eq, sum_union dis, sum_product, sum_product]
  simp only [← mul_sum, tv, mul_one, sum_singleton]

private lemma remove_atom [Nonempty V] (hc : 0 ≤ c) (bound : Bound c)
    (free : IsQFree D 3) (nn : ∀ i, 0 ≤ w i) (tot : ∑ i, w i = 1) :
    ∃ i, (∑ j ∈ outN D i, w j) ≤ c * (1 - w i) := by
  classical
  by_contra! strict
  obtain ⟨a, _, lo⟩ := exists_min_image univ
    (fun i => (∑ j ∈ outN D i, w j) - c * (1 - w i)) univ_nonempty
  let ε := (∑ j ∈ outN D a, w j) - c * (1 - w a)
  have ep : 0 < ε := sub_pos.mpr (strict a)
  have strengthen (k : ℕ) : ∀ (U : Type) [Fintype U] [DecidableEq U] [Nonempty U]
      (E : U → U → Prop) [DecidableRel E] (v : U → ℝ), IsQFree E 3 →
      (∀ i, 0 ≤ v i) → (∑ i, v i) = 1 →
      ∃ i, (∑ j ∈ outN E i, v j) ≤ c - k * ε := by
    induction k with
    | zero =>
      intro U _ _ _ E _ v he nv tv
      simpa using probability hc bound he nv tv
    | succ k ih =>
      intro U _ _ _ E _ v he nv tv
      by_contra! bad
      obtain ⟨x,h⟩ := ih (V × U) (lex D E) (fun p => w p.1 * v p.2) (lex_free free he)
        (fun p => mul_nonneg (nn _) (nv _)) (by
          rw [Fintype.sum_prod_type]
          simp only [← mul_sum, tv, mul_one, tot])
      rw [product_row free w v tv x] at h
      have le : w x.1 ≤ 1 := (single_le_sum (s := univ) (f := w)
        (fun i _ => nn i) (mem_univ _)).trans tot.le
      have step : c - ((k + 1 : ℕ) : ℝ) * ε < ∑ j ∈ outN E x.2, v j := bad x.2
      have l : ε ≤ (∑ j ∈ outN D x.1, w j) - c * (1 - w x.1) := lo x.1 (mem_univ _)
      have inc := mul_nonneg (sub_nonneg.mpr le) (show 0 < ((k : ℝ)+1) * ε by positivity).le
      rw [Nat.cast_add, Nat.cast_one] at step
      rcases (nn x.1).eq_or_lt with e | p
      · rw [← e, zero_mul, add_zero] at h
        rw [← e] at l
        linarith only [l, h, ep, mul_nonneg (Nat.cast_nonneg (α := ℝ) k) ep.le]
      linarith only [mul_lt_mul_of_pos_left step p, inc, l, h]
  obtain ⟨k,hk⟩ := exists_nat_gt (c / ε)
  obtain ⟨i,hi⟩ := strengthen k V D w free nn tot
  linarith only [hi, (div_lt_iff₀ ep).mp hk,
    show 0 ≤ ∑ j ∈ outN D i, w j from sum_nonneg fun j _ => nn j]

theorem weighted_gap (sep : Separated) :
    ∃ η : ℝ, 0 < η ∧ ∀ b : ℝ, 342 / 1000 ≤ b → b ≤ 343 / 1000 → cubic b = 0 →
      ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (D : V → V → Prop)
        [DecidableRel D] (w : V → ℝ), IsQFree D 3 → (∀ i, 0 ≤ w i) →
        ∃ i, (∑ j ∈ outN D i, w j) ≤ (b - η) * ((∑ j, w j) - w i) := by
  obtain ⟨η, pos, h⟩ := degree_gap sep
  refine ⟨min η (1/1000), lt_min pos (by norm_num), ?_⟩
  intro b lo hi root V _ _ _ D _ w hf nn
  let c := b - min η (1/1000)
  have hc : 0 ≤ c := by unfold c; linarith [min_le_right η (1/1000)]
  have bound : Bound c := by
    intro U _ _ _ E _ r he d
    exact (h b lo hi root U E r he d).trans (mul_le_mul_of_nonneg_right
      (sub_le_sub_left (min_le_left _ _) _) (sub_nonneg.mpr (by exact_mod_cast Fintype.card_pos)))
  let W := ∑ j, w j
  rcases (show 0 ≤ W from sum_nonneg fun j _ => nn j).eq_or_lt with e | p
  · obtain ⟨i⟩ := ‹Nonempty V›
    have zero (j) : w j = 0 := le_antisymm
      ((single_le_sum (s := univ) (f := w) (fun k _ => nn k) (mem_univ j)).trans e.ge) (nn j)
    exact ⟨i, by simp [zero]⟩
  obtain ⟨i, row⟩ := remove_atom (w := fun i => w i / W) hc bound hf
    (fun i => div_nonneg (nn i) p.le) (by rw [← sum_div]; exact div_self p.ne')
  rw [← sum_div] at row
  refine ⟨i, ?_⟩
  change _ ≤ c * (W - w i)
  rw [← div_le_div_iff_of_pos_right p, mul_div_assoc, sub_div, div_self p.ne']
  exact row

end
end LeanCH.DirectCapstone.PathPrune.Separation
