import checkpoints.direct_capstone.DirectCH.RowChildren

/-! # Rigidity of the interpolated scores on tight interval trees -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.RowChoice
open Finset UnitLoads Skew
open scoped Matrix
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {S : Finset V} {x : V → ℝ}

open Contact TiedNeighborhoods TiedNeighborhoods.Interval
variable {d : ℕ} {t : ℝ}

private lemma windows (hd : 0 < d) (f : Label d → ℝ) (ht : t ≤ 1)
    (c : ℝ) (flat : ∀ a, (2 - t) * (f (start (start a)) - f (start a)) +
      (1 - t) * (f (start a) - f a) = c) : ∀ a b, f a = f b := by
  let g (a) := f (start a) - f a
  have surj (b : Label d) : ∃ a, start a = b := by
    refine ⟨b - ⟨2 * d + 1, by omega⟩, ?_⟩
    rw [start, dite_eq_left hd, sub_add_cancel]
  obtain ⟨a, _, low⟩ := exists_min_image univ g univ_nonempty
  obtain ⟨b, _, high⟩ := exists_max_image univ g univ_nonempty
  obtain ⟨i, hi⟩ := surj a
  obtain ⟨j, hj⟩ := surj b
  have h (k) : (2 - t) * g (start k) + (1 - t) * g k = c := flat k
  have l := h i
  have u := h j
  rw [hi] at l
  rw [hj] at u
  have le : g b ≤ g a := by
    linarith only [l, u, mul_le_mul_of_nonneg_left (high i (mem_univ _)) (sub_nonneg.mpr ht),
      mul_le_mul_of_nonneg_left (low j (mem_univ _)) (sub_nonneg.mpr ht)]
  rcases le_total (g a) 0 with neg | pos
  · exact IntervalOn.window_constant hd f fun k =>
      sub_nonpos.mp ((high k (mem_univ _)).trans (le.trans neg))
  have eq := IntervalOn.window_constant hd (fun a => -f a) (fun k =>
    neg_le_neg (sub_nonneg.mp (pos.trans (low k (mem_univ _)))))
  exact fun x y => neg_injective (eq x y)

omit [Fintype V] [DecidableEq V] in
/-- Flat scores on a tight interval tree are independent of the parameter.
The input vector need not be positive. -/
theorem flat_tree {w : V → ℝ} (T : Tree D w S) (hf : IsQFree D 3)
    (ht : t ≤ 1) (x : V → ℝ) (b : ℝ)
    (flat : ∀ i ∈ S, x i + (3 - t) * (∑ j ∈ children D S i, x j) +
      t * (∑ j ∈ parents D S i, x j) = b) :
    b = (∑ j ∈ S, x j) ∧ ∀ i ∈ S,
      (∑ j ∈ children D S i, x j) = ∑ j ∈ parents D S i, x j := by
  induction T generalizing b with
  | one i =>
    have h := flat i (mem_singleton_self _)
    simp [children, parents, sum_filter, no_self hf] at h ⊢
    exact h.symm
  | @node d S c m L _ ih =>
    let f (a : Label d) := ∑ j ∈ S.filter (fun j => step (c j) a), x j
    have par (a) (i) (hi : i ∈ cell S c a) : (∑ j ∈ parents D S i, x j) =
        (∑ j ∈ parents D (cell S c a) i, x j) + f a := by
      obtain ⟨si, eq⟩ := mem_filter.mp hi
      simp only [parents, cell, f, sum_filter, ← sum_add_distrib]
      refine sum_congr rfl fun j hj => ?_
      by_cases h : c j = a
      · simp [h, no_self (Interval.free d)]
      have e := L.join j hj i si (by rw [eq]; exact h)
      rw [eq] at e
      simp [e, h]
    have out (a) (i) (hi : i ∈ cell S c a) : (∑ j ∈ children D S i, x j) =
        (∑ j ∈ children D (cell S c a) i, x j) + f (start (start a)) := by
      obtain ⟨si, eq⟩ := mem_filter.mp hi
      simp only [children, cell, f, sum_filter, ← sum_add_distrib, before_twice L.hd]
      refine sum_congr rfl fun j hj => ?_
      by_cases h : c j = a
      · simp [h, no_self (Interval.free d)]
      have e := L.join i si j hj (by rw [eq]; exact Ne.symm h)
      rw [eq] at e
      simp [e, h]
    let g a := b - (3 - t) * f (start (start a)) - t * f a
    have inner (a) := ih a (g a) (by
      intro i hi
      have h := flat i (mem_filter.mp hi).1
      rw [out a i hi, par a i hi] at h
      unfold g
      linarith only [h])
    have total (a : Label d) :
        (∑ j ∈ cell S c a, x j) + f a + f (start a) + f (start (start a)) = ∑ j ∈ S, x j := by
      simp only [cell, f, sum_filter, ← sum_add_distrib, before_twice L.hd, before_start L.hd]
      refine sum_congr rfl fun j _ => ?_
      by_cases e : c j = a
      · simp [e, Far, no_self (Interval.free d)]
      by_cases e1 : step (c j) a
      · simp [e, e1, Far, asym (Interval.free d) e1]
      by_cases k : step a (c j) <;> simp [e, e1, k, Far]
    have law (a) : (2 - t) * (f (start (start a)) - f (start a)) +
        (1 - t) * (f (start a) - f a) = b - ∑ j ∈ S, x j := by
      have h := (inner a).1
      unfold g at h
      linarith only [h, total a]
    have eq := windows L.hd f ht _ law
    constructor
    · have h := law 0
      rw [eq (start (start 0)) 0, eq (start 0) 0] at h
      linarith only [h]
    intro i hi
    have a : i ∈ cell S c (c i) := mem_filter.mpr ⟨hi, rfl⟩
    rw [out _ _ a, par _ _ a, (inner (c i)).2 i a, eq (start (start (c i))) (c i)]

end
end LeanCH.DirectCapstone.RowChoice
