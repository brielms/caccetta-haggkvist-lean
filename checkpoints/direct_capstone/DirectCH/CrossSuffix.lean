import checkpoints.direct_capstone.DirectCH.CrossPivot

/-! # Exact threshold costs of the cut prices -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareRate
open Finset PathPrune
noncomputable section

variable {V : Type*} [DecidableEq V] {X : Finset V} {w h : V → ℝ}
    {f : Finset V → ℝ}

/-- Add the witness of a cheapest unused source. Submodularity
bounds the marginal cost at the current set. -/
private lemma Rates.augment (H : Rates f w X h)
    (submod : ∀ A B, f (A ∪ B) + f (A ∩ B) ≤ f A + f B)
    {T : Finset V} (small : T ⊂ X) :
    ∃ i ∈ X \ T, (∀ j ∈ X \ T, h i ≤ h j) ∧
      ∃ B ⊆ X, i ∈ B ∧ f (T ∪ B) - f T ≤ ∑ j ∈ B \ T, w j * h i := by
  obtain ⟨i, hi, lo⟩ := exists_min_image (X \ T) h (sdiff_nonempty.mpr small.2)
  obtain ⟨B, sub, hit, pay⟩ := H.witness i (mem_sdiff.mp hi).1
  have b := pay (B \ T) sdiff_subset
  rw [show B \ (B \ T) = T ∩ B by ext; simp; tauto] at b
  refine ⟨i, hi, lo, B, sub, hit, ?_⟩
  rw [← sum_mul, mul_comm]
  linarith only [b, submod T B]

theorem Rates.dominated (H : Rates f w X h) (pw : ∀ i, 0 < w i)
    (submod : ∀ A B, f (A ∪ B) + f (A ∩ B) ≤ f A + f B)
    {T : Finset V} (sub : T ⊆ X) : (∑ j ∈ T, w j * h j) ≤ f T := by
  by_contra! bad
  let K := X.powerset.filter fun U => f U < ∑ j ∈ U, w j * h j
  obtain ⟨U, uk, mx⟩ := exists_max_image K Finset.card
    ⟨T, mem_filter.mpr ⟨mem_powerset.mpr sub, bad⟩⟩
  obtain ⟨ux, viol⟩ := mem_filter.mp uk
  have us := mem_powerset.mp ux
  have lt : U ⊂ X := ⟨us, fun xu => by rw [Subset.antisymm us xu, H.total] at viol; exact lt_irrefl _ viol⟩
  obtain ⟨i, hi, lo, B, bs, ib, step⟩ := H.augment submod lt
  have inc : U ⊂ U ∪ B := ⟨subset_union_left, fun rev =>
    (mem_sdiff.mp hi).2 (rev (mem_union_right _ ib))⟩
  apply (card_lt_card inc).not_ge (mx (U ∪ B) (mem_filter.mpr ⟨mem_powerset.mpr (union_subset us bs), ?_⟩))
  have le := sum_le_sum (s := B \ U) fun j hj => mul_le_mul_of_nonneg_left
    (lo j (mem_sdiff.mpr ⟨bs (mem_sdiff.mp hj).1, (mem_sdiff.mp hj).2⟩)) (pw j).le
  rw [← sum_sdiff inc.1, show (U ∪ B) \ U = B \ U by ext; simp; tauto]
  linarith only [step, viol, le]

/-- Every strict sublevel set pays its exact coverage cost. This
holds for any witness system satisfying Rates, independently of tie
choices in the construction. -/
theorem Rates.suffix (H : Rates f w X h) (pw : ∀ i, 0 < w i) (zero : f ∅ = 0)
    (submod : ∀ A B, f (A ∪ B) + f (A ∩ B) ≤ f A + f B) (t : ℝ) :
    let Y := X.filter fun i => h i < t
    (∑ j ∈ Y, w j * h j) = f Y := by
  intro Y
  let K := Y.powerset.filter fun U => (∑ j ∈ U, w j * h j) = f U
  obtain ⟨U, uk, mx⟩ := exists_max_image K Finset.card
    ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by simp [zero]⟩⟩
  obtain ⟨uy, eq⟩ := mem_filter.mp uk
  have sub := mem_powerset.mp uy
  by_cases full : Y ⊆ U
  · rwa [Subset.antisymm full sub]
  obtain ⟨k, ky, ku⟩ := not_subset.mp full
  have us : U ⊆ X := sub.trans (filter_subset _ _)
  have kx : k ∈ X \ U := mem_sdiff.mpr ⟨(mem_filter.mp ky).1, ku⟩
  obtain ⟨i, hi, lo, B, bs, ib, step⟩ := H.augment submod ⟨us, fun xu => ku (xu (mem_sdiff.mp kx).1)⟩
  have inc : U ⊂ U ∪ B := ⟨subset_union_left, fun rev =>
    (mem_sdiff.mp hi).2 (rev (mem_union_right _ ib))⟩
  have aux (j) (hj : j ∈ B \ U) := lo j (mem_sdiff.mpr ⟨bs (mem_sdiff.mp hj).1, (mem_sdiff.mp hj).2⟩)
  have le (j) (hj : j ∈ B \ U) := mul_le_mul_of_nonneg_left (aux j hj) (pw j).le
  have small := H.dominated pw submod (union_subset us bs)
  have split : (∑ j ∈ B \ U, w j * h j) + f U = ∑ j ∈ U ∪ B, w j * h j := by
    rw [← eq, ← sum_sdiff inc.1 (f := fun j => w j * h j), show (U ∪ B) \ U = B \ U by ext; simp; tauto]
  have same : (∑ j ∈ U ∪ B, w j * h j) = f (U ∪ B) := by linarith only [sum_le_sum le, step, small, split]
  have inside : B ⊆ Y := by
    intro j hj
    by_cases old : j ∈ U
    · exact sub old
    refine mem_filter.mpr ⟨bs hj, ?_⟩
    by_contra! high
    have lt := (lo k kx).trans_lt ((mem_filter.mp ky).2.trans_le high)
    have strict := sum_lt_sum le ⟨j, mem_sdiff.mpr ⟨hj, old⟩, mul_lt_mul_of_pos_left lt (pw j)⟩
    linarith only [strict, step, small, split]
  exact ((card_lt_card inc).not_ge (mx _ (mem_filter.mpr
    ⟨mem_powerset.mpr (union_subset sub inside), same⟩))).elim

variable [Fintype V] {D : V → V → Prop} [DecidableRel D] {E : Finset (V × V)}

lemma cost_submodular (D : V → V → Prop) [DecidableRel D] (E : Finset (V × V))
    (nw : ∀ i, 0 ≤ w i) (i : V) (A B : Finset V) :
    cost D E w i (A ∪ B) + cost D E w i (A ∩ B) ≤ cost D E w i A + cost D E w i B := by
  let R := targets D E i
  have un : R (A ∪ B) = R A ∪ R B := by
    ext
    simp only [R, mem_union, mem_targets]
    grind
  have inc : R (A ∩ B) ⊆ R A ∩ R B := by
    intro j hj
    obtain ⟨m, k, hk, e⟩ := mem_targets.mp hj
    exact mem_inter.mpr ⟨mem_targets.mpr ⟨m, k, (mem_inter.mp hk).1, e⟩,
      mem_targets.mpr ⟨m, k, (mem_inter.mp hk).2, e⟩⟩
  change (∑ j ∈ R (A ∪ B), w j) + (∑ j ∈ R (A ∩ B), w j) ≤ _
  rw [un]
  exact (add_le_add_right (sum_le_sum_of_subset_of_nonneg inc (f := w)
    (fun j _ _ => nw j)) _).trans_eq sum_union_inter

/-- At threshold t the strict sublevel set maximizes the deficit
calculated at rate t among all subsets of the row. -/
theorem Prices.threshold {S : Finset (V × V)} {p : V → V → ℝ}
    (H : Prices D S E w w p) (pw : ∀ i, 0 < w i) (i : V) (t : ℝ) :
    let Y := (rowSet S i).filter fun j => p i j < t
    (∑ j ∈ Y, w j * p i j) = cost D E w i Y ∧
      ∀ T ⊆ rowSet S i, t * (∑ j ∈ T, w j) - cost D E w i T ≤
        t * (∑ j ∈ Y, w j) - cost D E w i Y := by
  intro Y
  have sub := cost_submodular D E (fun k => (pw k).le) i
  have eq : (∑ j ∈ Y, w j * p i j) = cost D E w i Y :=
    (H i).suffix pw (by simp [cost, targets]) sub t
  refine ⟨eq, fun T st => ?_⟩
  apply (sub_le_sub_left ((H i).dominated pw sub st) _).trans
  rw [← eq, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
  let d (j : V) := t * w j - w j * p i j
  have low : (∑ j ∈ T \ Y, d j) ≤ 0 := by
    apply sum_nonpos
    intro j hj
    obtain ⟨jt, no⟩ := mem_sdiff.mp hj
    have ge : t ≤ p i j := le_of_not_gt fun lt => no (mem_filter.mpr ⟨st jt, lt⟩)
    exact sub_nonpos.mpr ((mul_comm _ _).trans_le (mul_le_mul_of_nonneg_left ge (pw j).le))
  have high : (∑ j ∈ T ∩ Y, d j) ≤ ∑ j ∈ Y, d j :=
    sum_le_sum_of_subset_of_nonneg inter_subset_right (fun j h _ => sub_nonneg.mpr
      ((mul_le_mul_of_nonneg_left (mem_filter.mp h).2.le (pw j).le).trans_eq (mul_comm _ _)))
  exact (sum_inter_add_sum_sdiff T Y d).symm.trans_le ((add_le_of_nonpos_right low).trans high)
end
end LeanCH.DirectCapstone.SquareRate
