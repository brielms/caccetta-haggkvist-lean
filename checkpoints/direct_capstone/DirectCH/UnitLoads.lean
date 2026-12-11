import checkpoints.direct_capstone.DirectCH.DoubleBoundary

/-! # Exact unit loads on a least weighted support

Start from outgoing loads at least one with total mass at most q.
Minimize the cutoff, then the order, and take a maximal completion.
The system on this graph has a useful property even for signed inputs.
Every feasible vector is strictly positive. This forces the unshifted
binary adjacency to be invertible, with positive row and column sums
of its inverse.
-/

set_option autoImplicit false
namespace LeanCH.DirectCapstone
open Finset
open scoped Matrix
noncomputable section
namespace UnitLoads

variable {q m : ℕ} {V : Type*} [Fintype V] {D : V → V → Prop} [DecidableRel D]

/-- No sign constraint on the vector. -/
def Fits (D : V → V → Prop) [DecidableRel D] (q : ℕ) (a : V → ℝ) : Prop :=
  (∑ i, a i) ≤ (q : ℝ) ∧ ∀ i, 1 ≤ ∑ j ∈ outN D i, a j

/-- A q-free graph with a positive feasible vector. -/
def Failure (q m : ℕ) : Prop :=
  2 ≤ q ∧ 0 < m ∧ ∃ (D : Fin m → Fin m → Prop) (_ : DecidableRel D), IsQFree D q ∧
    ∃ a : Fin m → ℝ, (∀ i, 0 < a i) ∧ Fits D q a

/-- First minimize the cutoff, then the support size. -/
def Prior (q m : ℕ) : Prop :=
  ∀ k l, k < q ∨ (k = q ∧ l < m) → ¬ Failure k l

theorem failure [Nonempty V] (hq : 2 ≤ q) (hf : IsQFree D q)
    {a : V → ℝ} (pos : ∀ i, 0 < a i) (fits : Fits D q a) :
    Failure q (Fintype.card V) := by
  let e := Fintype.equivFin V
  let E := fun i j => D (e.symm i) (e.symm j)
  let _ : DecidableRel E := fun i j => inferInstanceAs (Decidable (D (e.symm i) (e.symm j)))
  refine ⟨hq, Fintype.card_pos, E, inferInstance, isQFree_transport e hf, fun i => a (e.symm i),
    fun i => pos _, (e.symm.sum_comp a).le.trans fits.1, ?_⟩
  intro i
  apply (fits.2 (e.symm i)).trans
  rw [outN, outN, sum_filter, sum_filter]
  exact (e.symm.sum_comp (fun j => if D (e.symm i) j then a j else 0)).symm.le

/-- A first graph with its initial feasible vector. Maximality is
only used later for the short returns. -/
structure First (D : V → V → Prop) [DecidableRel D] (q : ℕ) (w : V → ℝ) : Prop where
  hq : 2 ≤ q
  free : IsQFree D q
  prior : Prior q (Fintype.card V)
  pos : ∀ i, 0 < w i
  fits : Fits D q w

namespace First

variable [Nonempty V] {w : V → ℝ} (F : First D q w)
include F

omit [Nonempty V] in
private theorem positive_of_nonneg {a : V → ℝ} (nn : ∀ i, 0 ≤ a i)
    (fits : Fits D q a) : ∀ i, 0 < a i := by
  classical
  intro i
  by_contra! bad
  let S := univ.filter fun j => 0 < a j
  have lt : S.card < Fintype.card V := by
    rw [← card_univ]
    exact card_lt_card ⟨subset_univ _, fun h => bad.not_gt (mem_filter.mp (h (mem_univ i))).2⟩
  have cut (f : V → ℝ) (vanish : ∀ i, a i = 0 → f i = 0) : ∑ j ∈ S, f j = ∑ j, f j := by
    apply sum_subset (subset_univ _)
    intro j hj miss
    exact vanish j (le_antisymm (le_of_not_gt fun h => miss (mem_filter.mpr ⟨hj, h⟩)) (nn j))
  have ne : S.Nonempty := by
    by_contra hn
    have zero (j : V) : a j = 0 := le_antisymm
      (le_of_not_gt fun h => hn ⟨j, mem_filter.mpr ⟨mem_univ _, h⟩⟩) (nn j)
    have := fits.2 i
    norm_num [zero] at this
  let _ : Nonempty S := ne.to_subtype
  let E := fun i j : S => D i j
  let _ : DecidableRel E := fun i j => inferInstanceAs (Decidable (D i j))
  apply F.prior q (Fintype.card S) (.inr ⟨rfl, by simpa using lt⟩)
  apply failure F.hq (D := E) (isQFree_subtype F.free (fun i => i ∈ S))
    (a := fun j => a j) (fun j => (mem_filter.mp j.property).2)
  constructor
  · rw [sum_coe_sort S a, cut a (fun _ e => e)]
    exact fits.1
  intro j
  have h := fits.2 j
  rw [outN, sum_filter] at h ⊢
  rw [sum_coe_sort S (fun k => if D j k then a k else 0), cut _ (fun k e => by simp [e])]
  exact h

/-- A signed feasible point outside the positive orthant would give
a smaller support at the first zero on the segment from w. -/
theorem signed_positive {a : V → ℝ} (fits : Fits D q a) : ∀ i, 0 < a i := by
  classical
  intro i
  by_contra! bad
  obtain ⟨b, _, best⟩ := exists_min_image univ (fun j => a j / w j) univ_nonempty
  let r := a b / w b
  have hr : r ≤ 0 := (best i (mem_univ _)).trans (div_nonpos_of_nonpos_of_nonneg bad (F.pos i).le)
  have denom : 0 < 1 - r := by linarith
  let u := fun j => (a j - r * w j) / (1 - r)
  have nn (j : V) : 0 ≤ u j :=
    div_nonneg (sub_nonneg.mpr ((le_div_iff₀ (F.pos j)).mp (best j (mem_univ j)))) denom.le
  have sum (S : Finset V) :
      ∑ j ∈ S, u j = ((∑ j ∈ S, a j) - r * ∑ j ∈ S, w j) / (1 - r) := by
    simp only [u, ← sum_div, sum_sub_distrib, ← mul_sum]
  have ok : Fits D q u := by
    constructor
    · rw [sum, div_le_iff₀ denom]
      linarith only [fits.1, mul_le_mul_of_nonpos_left F.fits.1 hr]
    intro j
    rw [sum, le_div_iff₀ denom]
    linarith only [fits.2 j, mul_le_mul_of_nonpos_left (F.fits.2 j) hr]
  have pos := F.positive_of_nonneg nn ok b
  have zero : u b = 0 := by unfold u r; rw [div_mul_cancel₀ _ (F.pos b).ne', sub_self, zero_div]
  exact pos.ne' zero

/-- A direction that weakly raises every load must strictly increase
total mass unless it vanishes. -/
theorem strict_direction {c : V → ℝ} (ne : c ≠ 0) (gain : ∀ i, 0 ≤ ∑ j ∈ outN D i, c j) :
    0 < ∑ i, c i := by
  by_contra! total
  have neg : ∃ i, c i < 0 := by
    by_contra! nn
    have eq := le_antisymm total (sum_nonneg (fun i _ => nn i))
    exact ne (funext fun i => (sum_eq_zero_iff_of_nonneg (fun j _ => nn j)).mp eq i (mem_univ _))
  obtain ⟨i, hi⟩ := neg
  let t := -w i / c i
  have ht : 0 ≤ t := div_nonneg_of_nonpos (neg_nonpos.mpr (F.pos i).le) hi.le
  have ok : Fits D q (fun j => w j + t * c j) := by
    constructor
    · rw [sum_add_distrib, ← mul_sum]
      exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht total)).trans F.fits.1
    intro j
    rw [sum_add_distrib, ← mul_sum]
    exact (F.fits.2 j).trans (le_add_of_nonneg_right (mul_nonneg ht (gain j)))
  have pos := F.signed_positive ok i
  dsimp only [t] at pos
  rw [div_mul_cancel₀ _ hi.ne, add_neg_cancel] at pos
  exact lt_irrefl _ pos

/-- The full binary adjacency, with no diagonal shift, is invertible. -/
theorem invertible [DecidableEq V] : IsUnit (Matrix.of (adjMat D)) := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro a b eq
  have same (i) : ∑ j ∈ outN D i, a j = ∑ j ∈ outN D i, b j := by
    rw [← matVec_adjMat_eq_outN, ← matVec_adjMat_eq_outN]
    exact congrFun eq i
  by_contra ne
  have pos := F.strict_direction (sub_ne_zero.mpr ne)
    (fun i => by simp only [Pi.sub_apply, sum_sub_distrib, same, sub_self, le_refl])
  have neg := F.strict_direction (sub_ne_zero.mpr (Ne.symm ne))
    (fun i => by simp only [Pi.sub_apply, sum_sub_distrib, same, sub_self, le_refl])
  simp only [Pi.sub_apply, sum_sub_distrib] at pos neg
  linarith

/-- Every right-hand side has a solution, even for signed loads. -/
theorem solve (b : V → ℝ) : ∃ a : V → ℝ, ∀ i, ∑ j ∈ outN D i, a j = b i := by
  classical
  obtain ⟨a, ha⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr F.invertible b
  refine ⟨a, fun i => ?_⟩
  rw [← matVec_adjMat_eq_outN]
  exact congrFun ha i

/-- Both orientations admit unit loads with the same total mass. -/
theorem balanced :
    ∃ a b : V → ℝ, First D q a ∧ First (revAdj D) q b ∧
      (∀ i, ∑ j ∈ outN D i, a j = 1) ∧ (∀ j, ∑ i ∈ inN D j, b i = 1) ∧
      (∑ i, a i) = ∑ i, b i := by
  classical
  obtain ⟨a, row⟩ := F.solve (fun _ => 1)
  have fits : Fits D q a := by
    refine ⟨?_, fun i => (row i).ge⟩
    by_cases ne : w = a
    · rw [← ne]; exact F.fits.1
    have h := F.strict_direction (sub_ne_zero.mpr ne) (fun i => by
      simp only [Pi.sub_apply, sum_sub_distrib, row]
      exact sub_nonneg.mpr (F.fits.2 i))
    simp only [Pi.sub_apply, sum_sub_distrib] at h
    exact (sub_pos.mp h).le.trans F.fits.1
  have inv : IsUnit (Matrix.of (adjMat D))ᵀ := by rw [Matrix.isUnit_transpose]; exact F.invertible
  obtain ⟨b, hb⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr inv (fun _ => 1)
  have col (j) : ∑ i ∈ inN D j, b i = 1 := by
    change ∑ i ∈ outN (revAdj D) j, b i = _
    rw [← matVec_adjMat_eq_outN]
    exact congrFun hb j
  have dual (c : V → ℝ) :
      ∑ i, b i * ∑ j ∈ outN D i, c j = ∑ j, c j := by
    simp_rw [← matVec_adjMat_eq_outN, matVec, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl (fun j _ => ?_)
    calc
      _ = (∑ i, adjMat D i j * b i) * c j := by
        rw [sum_mul]
        exact sum_congr rfl fun i _ => by ring
      _ = _ := by rw [show ∑ i, adjMat D i j * b i = 1 from congrFun hb j, one_mul]
  have eq : (∑ i, b i) = ∑ i, a i := by simpa only [row, mul_one] using dual a
  have pos (j : V) : 0 < b j := by
    obtain ⟨c, gain⟩ := F.solve (fun i => if i = j then 1 else 0)
    have ne : c ≠ 0 := by
      intro bad
      have h := gain j
      norm_num [bad] at h
    have good := F.strict_direction ne (fun i => by rw [gain]; split <;> norm_num)
    rw [← dual] at good
    simpa [gain] using good
  exact ⟨a, b, ⟨F.hq, F.free, F.prior, F.signed_positive fits, fits⟩,
    ⟨F.hq, isQFree_revAdj F.free, F.prior, pos, eq.le.trans fits.1, fun i => (col i).ge⟩,
    row, col, eq.symm⟩

end First
end UnitLoads
end
end LeanCH.DirectCapstone
