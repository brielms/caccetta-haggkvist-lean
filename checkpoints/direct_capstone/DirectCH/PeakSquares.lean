import checkpoints.direct_capstone.DirectCH.RowPeak

/-! # A corrected quadratic inequality on one cap -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.RowTop
open Finset UnitLoads
noncomputable section

open Skew RowChoice
open scoped Matrix

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {S T : Finset V} {x a b : V → ℝ}

/-- One homogeneous semidefinite system. Only the last inequality
quantifies over prices, and it is PSD on unrestricted real inputs. -/
def PeakCertificate (D : V → V → Prop) [DecidableRel D] : Prop :=
  ∃ (d a b z : V → ℝ) (R N W M : Matrix V V ℝ),
    (∀ i, 1 ≤ d i) ∧ (∀ i, 0 ≤ a i ∧ 0 ≤ b i ∧ 0 < a i + b i) ∧
    (∀ i, 0 ≤ z i) ∧ (∀ i j, 0 ≤ R i j) ∧ (∀ i j, 0 ≤ N i j) ∧
    (∀ i j, 0 ≤ W i j) ∧ (∀ i j, 0 ≤ M i j) ∧
    ∀ (x : V → ℝ) (t : ℝ),
      let h := game D 0 *ᵥ x
      let f := game D 1 *ᵥ x
      (∑ i, (a i * h i - b i * f i + (R *ᵥ x) i)^2) +
        f ⬝ᵥ (N *ᵥ f) + x ⬝ᵥ (W *ᵥ (fun i => t - h i)) + x ⬝ᵥ (M *ᵥ x) + t * (z ⬝ᵥ x) ≤
        ∑ i, d i * (h i - t) * f i

omit [DecidableEq V] in
private theorem quad_nn {M : Matrix V V ℝ} {y : V → ℝ} (m : ∀ i j, 0 ≤ M i j)
    (nx : ∀ i, 0 ≤ x i) (ny : ∀ i, 0 ≤ y i) : 0 ≤ x ⬝ᵥ (M *ᵥ y) :=
  sum_nonneg fun i _ => mul_nonneg (nx i) (sum_nonneg fun j _ => mul_nonneg (m i j) (ny j))

omit [DecidableEq V] in
private theorem quad_floor {N : Matrix V V ℝ} (n : ∀ i j, 0 ≤ N i j) (f : V → ℝ) :
    -((∑ i, ∑ j, N i j) * ∑ i, (f i)^2) ≤ f ⬝ᵥ (N *ᵥ f) := by
  let L := ∑ i, (f i)^2
  have bound (i) : (f i)^2 ≤ L :=
    single_le_sum (f := fun k => (f k)^2) (fun k _ => sq_nonneg _) (mem_univ i)
  rw [sum_mul, ← sum_neg_distrib]
  simp only [dotProduct, Matrix.mulVec]
  apply sum_le_sum
  intro i _
  rw [sum_mul, ← sum_neg_distrib, mul_sum]
  refine sum_le_sum fun j _ => ?_
  have h : -L ≤ f i * f j := by nlinarith only [bound i, bound j, sq_nonneg (f i + f j)]
  have pay := mul_le_mul_of_nonneg_left h (n i j)
  unfold L at pay
  simpa only [mul_neg, mul_left_comm (N i j) (f i)] using pay

/-- A zero of the quadratic test with nonpositive Seymour scores
would have to annul every correction square. A negative score then
requires the shifted score to be one, so its own square is positive. -/
theorem PeakCertificate.excludes [Nonempty V] (test : PeakCertificate D) (C : Core D S) : False := by
  obtain ⟨d, a, b, z, R, N, W, M, pd, weights, nz, nr, nn, nw, nm, psd⟩ := test
  let c := ∑ i, ∑ j, N i j
  have nc : 0 ≤ c := sum_nonneg fun i _ => sum_nonneg fun j _ => nn i j
  have pc : 0 < c + 1 := add_pos_of_nonneg_of_pos nc one_pos
  obtain ⟨x, X⟩ := peak C (one_div_pos.mpr pc)
  let h := game D 0 *ᵥ x
  let f := game D 1 *ᵥ x
  let corr (i) := a i * h i - b i * f i + (R *ᵥ x) i
  let val (i) := d i * (h i - 1) * f i
  have pn : 0 ≤ (1 : ℝ) * (z ⬝ᵥ x) := by
    rw [one_mul]
    exact sum_nonneg fun i _ => mul_nonneg (nz i) (X.nn i)
  have pay : (∑ i, (corr i)^2) + f ⬝ᵥ (N *ᵥ f) ≤ ∑ i, val i :=
    le_trans (le_add_of_nonneg_right
      (quad_nn nw X.nn (y := fun i => 1 - h i) (fun i => sub_nonneg.mpr (X.cap i))))
      ((le_add_of_nonneg_right (quad_nn nm X.nn X.nn)).trans ((le_add_of_nonneg_right pn).trans (psd x 1)))
  have zero (k) (le : f k ≤ 0) : val k = 0 := by
    rcases le.lt_or_eq with neg | eq
    · have t : h k = 1 := X.tight k neg
      simp [val, t]
    simp [val, eq]
  by_cases pos : ∃ i, 0 < f i
  · obtain ⟨i, hi⟩ := pos
    obtain ⟨neg, small, other⟩ := X.except i hi
    have lt : c * (∑ j, (f j)^2) < f i := by
      rw [one_div, inv_mul_eq_div] at small
      have l : (∑ j, (f j)^2) * (c + 1) < f i := (lt_div_iff₀ pc).mp small
      nlinarith only [l, show 0 ≤ ∑ j, (f j)^2 from sum_nonneg fun _ _ => sq_nonneg _]
    have upper : val i ≤ -f i := by
      have t : h i < 0 := neg
      have l : d i * (h i - 1) ≤ -1 := by nlinarith only [pd i, t]
      simpa using mul_le_mul_of_nonneg_right l hi.le
    rw [sum_eq_single i (fun k _ ne => zero k (other k ne)) (by simp)] at pay
    have low : -(c * ∑ j, (f j)^2) ≤ f ⬝ᵥ (N *ᵥ f) := quad_floor nn f
    linarith only [pay, upper, lt, low,
      show 0 ≤ ∑ j, (corr j)^2 from sum_nonneg fun _ _ => sq_nonneg _]
  push Not at pos
  have hit : ∃ i, f i < 0 := by
    by_contra! all
    exact X.nonzero (funext fun i => le_antisymm (pos i) (all i))
  obtain ⟨i, neg⟩ := hit
  have good : 0 < corr i := by
    have t : h i = 1 := X.tight i neg
    obtain ⟨na, nb, some⟩ := weights i
    have r : 0 ≤ (R *ᵥ x) i := sum_nonneg fun j _ => mul_nonneg (nr i j) (X.nn j)
    unfold corr
    rw [t]
    rcases nb.eq_or_lt with same | gt
    · rw [← same] at some ⊢
      linarith
    linarith only [mul_neg_of_pos_of_neg gt neg, na, r]
  have positive : 0 < ∑ j, (corr j)^2 :=
    sum_pos' (fun j _ => sq_nonneg _) ⟨i, mem_univ _, pow_pos good _⟩
  have nq : 0 ≤ f ⬝ᵥ (N *ᵥ f) := by
    have n (i) : 0 ≤ (-f) i := neg_nonneg.mpr (pos i)
    simpa only [Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg] using quad_nn nn n n
  rw [sum_eq_zero (fun j _ => zero j (pos j))] at pay
  linarith only [positive, nq, pay]

end
end LeanCH.DirectCapstone.RowTop

namespace LeanCH.DirectCapstone

theorem literal_CH3_of_peak_certificates {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (hloop : CH.Loopless G n)
    (hmin : CH.MinOutdegreeAtLeast G n r) (hnr : n ≤ 3 * r)
    (test : RowProduct.OnPrimes (fun D _ =>
      RowTop.PeakCertificate D ∨ RowTop.Separation D ∨ RowTop.Squares D ∨ RowTop.Discount D) n) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  apply literal_CH3_of_row_switch hn hr hloop hmin hnr
  intro V _ _ _ size D _ S C
  rcases test V size D C.free C.complete (RowProduct.strong C) (RowProduct.prime C)
    with cert | sep | sq | disc
  · exact (cert.excludes C).elim
  · exact (sep.excludes C).elim
  · obtain ⟨x, nx, top, _⟩ := RowTop.greatest (a := 1) (b := 1) C
      (fun _ => zero_le_one) (fun _ => zero_le_one)
    exact (sq.no_top x nx top).elim
  exact (disc.excludes C).elim

end LeanCH.DirectCapstone
