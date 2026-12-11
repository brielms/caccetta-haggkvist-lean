import checkpoints.direct_capstone.DirectCH.InverseCuts
import checkpoints.direct_capstone.DirectCH.ConeSigns

/-! # The sign of the binary adjacency determinant

At a least support the negative adjacency matrix has negative
determinant. The proof centers each column of the negative adjacency
matrix at the constant vector −1/W. No slack in W ≤ q is required.
-/

set_option autoImplicit false
namespace LeanCH.DirectCapstone.UnitLoads
noncomputable section
open Finset ConeSigns
open scoped Matrix

variable {V : Type*} [Fintype V] {q : ℕ} {D : V → V → Prop} [DecidableRel D]
    {a b : V → ℝ}

private def bill (p : V → ℝ) : (V → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ j, p j * x j
  map_add' := by intro f g; simp [mul_add, sum_add_distrib]
  map_smul' := by
    intro t f
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    exact sum_congr rfl fun j _ => by ring

private lemma bill_const (p : V → ℝ) {u : V → ℝ} {s : ℝ} (h : ∀ i, u i = -s⁻¹) :
    bill p u = -((∑ i, p i) / s) := by
  change ∑ j, p j * u j = _
  simp only [h, mul_neg, sum_neg_distrib, ← sum_mul, div_eq_mul_inv]

private lemma bill_adj (D : V → V → Prop) [DecidableRel D] (p : V → ℝ) (j : V) :
    bill p (fun k => (-Matrix.of (adjMat D)) k j) = -∑ i ∈ inN D j, p i := by
  change ∑ k, p k * (-Matrix.of (adjMat D)) k j = _
  simp [inN, sum_filter, adjMat, mul_ite]

variable [Nonempty V] (T : Tight D q a b)
include T

/-- Delete one column constraint from the dual. All other loads
can stay exactly one while the total price strictly decreases. -/
theorem Tight.cheaper_except (x : V) :
    ∃ p : V → ℝ, (∀ i, 0 < p i) ∧ (∑ i, p i) < ∑ i, a i ∧
      ∀ j, j ≠ x → ∑ i ∈ inN D j, p i = 1 := by
  classical
  obtain ⟨d, hd⟩ := T.left.solve (fun j => if j = x then 1 else 0)
  change ∀ j, ∑ i ∈ inN D j, d i = if j = x then 1 else 0 at hd
  have total : ∑ i, d i = a x := by
    calc
      _ = ∑ i, d i * ∑ j ∈ outN D i, a j := by simp only [T.row, mul_one]
      _ = ∑ j, (∑ i ∈ inN D j, d i) * a j := by
        simp only [outN, inN, sum_filter, mul_sum, sum_mul, mul_ite, ite_mul, mul_zero, zero_mul]
        exact sum_comm
      _ = _ := by simp [hd]
  obtain ⟨y, _, best⟩ := exists_min_image univ (fun i => b i / (|d i| + 1)) univ_nonempty
  let t := b y / (|d y| + 1)
  have ht : 0 < t := div_pos (T.left.pos y) (by positivity)
  refine ⟨fun i => b i - t * d i, ?_, ?_, ?_⟩
  · intro i
    apply sub_pos.mpr
    have hi := (le_div_iff₀ (by positivity : 0 < |d i| + 1)).mp (best i (mem_univ i))
    exact (mul_lt_mul_of_pos_left (lt_add_of_le_of_pos (le_abs_self (d i)) zero_lt_one) ht).trans_le hi
  · rw [sum_sub_distrib, ← mul_sum, total, T.mass]
    exact sub_lt_self _ (mul_pos ht (T.right.pos x))
  intro j ne
  simp only [sum_sub_distrib, ← mul_sum, T.col, hd, ne, ↓reduceIte, mul_zero, sub_zero]

variable [DecidableEq V]

private lemma separates (u : V → ℝ) (hu : ∀ i, u i = -(∑ j, a j)⁻¹)
    (S : Finset V) (proper : S ≠ univ) :
    ∃ f : (V → ℝ) →ₗ[ℝ] ℝ,
      (∀ i, f (fun k => mixed (centered (-Matrix.of (adjMat D)) u) S k i) < 0) ∧
      f u < 0 := by
  obtain ⟨x, hx⟩ : ∃ i, i ∉ S := by
    by_contra! h
    exact proper (Subset.antisymm (subset_univ _) (fun j _ => h j))
  obtain ⟨p, pos, lt, exact'⟩ := T.cheaper_except x
  have hp : 0 < ∑ i, p i := sum_pos (fun i _ => pos i) univ_nonempty
  have ha := hp.trans lt
  refine ⟨bill p, ?_, by rw [bill_const p hu]; exact neg_neg_of_pos (div_pos hp ha)⟩
  intro i
  by_cases hi : i ∈ S
  · have ne : i ≠ x := by rintro rfl; exact hx hi
    have val : (fun k => mixed (centered (-Matrix.of (adjMat D)) u) S k i) =
        (fun k => (-Matrix.of (adjMat D)) k i) - u := by
      funext k
      simp [mixed, centered, hi]
    rw [val, map_sub, bill_adj, exact' i ne, bill_const p hu]
    linarith only [(div_lt_one ha).mpr lt]
  change ∑ k, p k * mixed (centered (-Matrix.of (adjMat D)) u) S k i < 0
  simpa [mixed, hi, Matrix.one_apply] using pos i


/-- A proper nonempty mixture producing a strictly negative vector
would leave a smaller feasible support after normalizing its mass. -/
private lemma excludes (u : V → ℝ) (hu : ∀ i, u i = -(∑ j, a j)⁻¹)
    (S : Finset V) (proper : S ≠ univ) (nonempty : S ≠ ∅)
    (c : V → ℝ) (hc : ∀ i, c i < 0) :
    ¬ Active c (mixed (centered (-Matrix.of (adjMat D)) u) S) := by
  rintro ⟨_, v, eq, hv⟩
  let w := fun j => if j ∈ S then v j else 0
  have nn (i : V) : 0 ≤ w i := by unfold w; split; exact (hv i).le; exact le_rfl
  obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr nonempty
  obtain ⟨y, hy⟩ : ∃ i, i ∉ S := by
    by_contra! h
    exact proper (Subset.antisymm (subset_univ _) (fun j _ => h j))
  have wx : 0 < w x := by simpa [w, hx] using hv x
  have wy : w y ≤ 0 := by simp [w, hy]
  have wp : 0 < ∑ j, w j := sum_pos' (fun j _ => nn j) ⟨x, mem_univ _, wx⟩
  have ap : 0 < ∑ j, a j := sum_pos (fun j _ => T.right.pos j) univ_nonempty
  let t := (∑ j, w j) / (∑ j, a j)
  have ht : 0 < t := div_pos wp ap
  have good (i : V) (hi : 0 < w i) : t ≤ ∑ j ∈ outN D i, w j := by
    have mem : i ∈ S := by by_contra h; simp [w, h] at hi
    have terms (j : V) :
        mixed (centered (-Matrix.of (adjMat D)) u) S i j * v j =
          w j / (∑ k, a k) - adjMat D i j * w j := by
      by_cases hj : j ∈ S
      · simp only [mixed, centered, Matrix.of_apply, Matrix.neg_apply, w, hj, hu, ↓reduceIte,
          div_eq_mul_inv]
        ring
      have ne : i ≠ j := by rintro rfl; exact hj mem
      simp [w, hj, mixed, Matrix.one_apply, ne]
    have h : c i = t - ∑ j ∈ outN D i, w j := by
      rw [← eq, Matrix.mulVec, dotProduct, ← matVec_adjMat_eq_outN, matVec]
      simp only [terms, sum_sub_distrib, ← sum_div, t]
    exact le_of_sub_nonpos (h ▸ (hc i).le)
  have bad := T.right.positive_part_mass w ht ⟨x, wx⟩ ⟨y, wy⟩ good
  simp only [max_eq_left (nn _)] at bad
  have bound := mul_le_mul_of_nonneg_right T.right.fits.1 ht.le
  exact (bound.trans_lt bad).ne (by unfold t; exact mul_div_cancel₀ _ ap.ne')

/-- The determinant of negative adjacency is strictly negative at every
least support. Equivalently the signed cycle-cover count has a strict
excess of covers with an odd number of cycles. -/
theorem Tight.det_negative : (-Matrix.of (adjMat D)).det < 0 := by
  let M := -Matrix.of (adjMat D)
  let r := fun i => a i / (∑ j, a j)
  let u := M *ᵥ r
  have ap : 0 < ∑ j, a j := sum_pos (fun j _ => T.right.pos j) univ_nonempty
  have rp (i : V) : 0 < r i := div_pos (T.right.pos i) ap
  have hu (i : V) : u i = -(∑ j, a j)⁻¹ := by
    unfold u M
    rw [Matrix.neg_mulVec]
    change -(matVec (adjMat D) r i) = _
    rw [matVec_adjMat_eq_outN, show (∑ j ∈ outN D i, r j) =
      (∑ j ∈ outN D i, a j) / (∑ j, a j) by simp only [r, sum_div], T.row, one_div]
  have det : M.det ≠ 0 := by
    have inv := T.right.invertible
    unfold M
    rw [Matrix.det_neg]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num))
      (((Matrix.of (adjMat D)).isUnit_iff_isUnit_det.mp inv).ne_zero)
  refine negative_det M det r rp (fun i => by change u i < 0; rw [hu]; exact neg_neg_of_pos (inv_pos.mpr ap))
    ⟨bill b, ?_, ?_⟩ (separates T u hu) (excludes T u hu)
  · intro i
    rw [show (fun k => M k i) = (fun k => (-Matrix.of (adjMat D)) k i) by rfl, bill_adj, T.col]
    norm_num
  rw [bill_const b hu, ← T.mass, div_self ap.ne']
  norm_num

end

end LeanCH.DirectCapstone.UnitLoads
