import checkpoints.direct_capstone.DirectCH.EnergySubstitution

/-! # Descent along a signed change of prices

The direction may have either sign at each vertex. We can move
backwards until the target or one positively charged vertex reaches
zero. Both endpoints have nonnegative prices. The row inequalities
pay for the shift, and the nonedge inequalities pay for the lost loads.
-/

set_option autoImplicit false
namespace LeanCH.DirectCapstone.NonedgeEnergy
open Finset
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    {D : V → V → Prop} [DecidableRel D]
    {d v : V → ℝ} {r : ℝ}

local notation "ρ" => ((q : ℝ) * ((q : ℝ) - 2))

/-- A linear certificate. Only the row payments v must be nonnegative.
A fixed-target direction (r = 0) needs at least one positive entry. -/
structure Direction (q : ℕ) (D : V → V → Prop) [DecidableRel D]
    (d v : V → ℝ) (r : ℝ) : Prop where
  active : 0 < r ∨ ∃ i, 0 < d i
  nn : ∀ i, 0 ≤ v i
  total : (∑ i, v i) = (q : ℝ) * ((q : ℝ) - 2) * r
  row : ∀ i, v i ≤ (q : ℝ) * ((q : ℝ) - 2) * (r - ∑ j ∈ outN D i, d j)
  column : ∀ j, (∑ i ∈ inN D j, v i) ≤ ∑ i ∈ noneAt D j, d i

private lemma row_gain {a b L w : ℝ} (pos : 0 < L) (hn : 0 ≤ w)
    (le : w ≤ L * (b - a)) :
    w * (a + b) ≤ L * (max b 0 ^ 2 - max a 0 ^ 2) := by
  have inc : a ≤ b := by
    have := nonneg_of_mul_nonneg_right (hn.trans le) pos
    linarith
  rcases le_total (a + b) 0 with h | h
  · apply le_trans (mul_nonpos_of_nonneg_of_nonpos hn h)
    exact mul_nonneg pos.le (sub_nonneg.mpr
      (pow_le_pow_left₀ (le_max_right _ _) (max_le_max inc le_rfl) _))
  have hsq : max a 0 ^ 2 ≤ a ^ 2 := by
    rcases le_total 0 a with ha | ha
    · rw [max_eq_left ha]
    rw [max_eq_right ha]
    simpa using sq_nonneg a
  rw [max_eq_left (show 0 ≤ b by linarith)]
  apply (mul_le_mul_of_nonneg_right le h).trans
  nlinarith only [mul_le_mul_of_nonneg_left hsq pos.le]

omit [DecidableEq V] in
private lemma arc_transpose (D : V → V → Prop) [DecidableRel D] (x v : V → ℝ) :
    (∑ i, v i * ∑ j ∈ outN D i, x j) = ∑ j, x j * ∑ i ∈ inN D j, v i := by
  simp only [sum_outN_eq, sum_inN_eq, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [mul_comm]

private lemma nonedge_transpose (D : V → V → Prop) [DecidableRel D] (x d : V → ℝ) :
    (∑ i, d i * ∑ j ∈ noneAt D i, x j) = ∑ j, x j * ∑ i ∈ noneAt D j, d i := by
  simp only [noneAt, sum_filter, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
    simp only [ne_comm (a := j) (b := i), and_comm, mul_comm (d j)]

private lemma change (D : V → V → Prop) [DecidableRel D] {x y : V → ℝ} {h : ℝ}
    (eq : ∀ j, y j = x j + h * d j) :
    missingMass D y - missingMass D x =
      h * ∑ j, (x j + y j) * ∑ i ∈ noneAt D j, d i := by
  rw [missing_eq, missing_eq, ← sum_sub_distrib]
  have pt (i) :
      y i * (∑ j ∈ noneAt D i, y j) - x i * (∑ j ∈ noneAt D i, x j) =
        h * (d i * ∑ j ∈ noneAt D i, x j) + h * (y i * ∑ j ∈ noneAt D i, d j) := by
    simp_rw [eq, sum_add_distrib, ← mul_sum]
    ring
  simp_rw [pt]
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, nonedge_transpose]
  simp_rw [add_mul, sum_add_distrib]
  ring

namespace Direction

/-- The endpoint estimate needs no differentiability or optimality. -/
theorem monotone (cert : Direction q D d v r) (hq : 3 ≤ q)
    {x y : V → ℝ} (hx : ∀ j, 0 ≤ x j) (hy : ∀ j, 0 ≤ y j)
    {h t s : ℝ} (hh : 0 ≤ h) (shift : s = t + h * r)
    (eq : ∀ j, y j = x j + h * d j) :
    clipped q D x t ≤ clipped q D y s := by
  let a (i) := t - ∑ j ∈ outN D i, x j
  let b (i) := s - ∑ j ∈ outN D i, y j
  have pos : 0 < ρ := by
    have : (3 : ℝ) ≤ q := by exact_mod_cast hq
    exact mul_pos (by linarith) (by linarith)
  have gain (i) : h * v i * (a i + b i) ≤ ρ * (max (b i) 0 ^ 2 - max (a i) 0 ^ 2) := by
    apply row_gain pos (mul_nonneg hh (cert.nn i))
    unfold a b
    simp_rw [eq, sum_add_distrib, ← mul_sum, shift]
    linarith only [mul_le_mul_of_nonneg_left (cert.row i) hh]
  have summed := sum_le_sum (s := univ) fun i _ => gain i
  have pay :
      (∑ i, h * v i * (a i + b i)) = ρ * (s ^ 2 - t ^ 2) -
        h * ∑ j, (x j + y j) * ∑ i ∈ inN D j, v i := by
    have pt (i) : h * v i * (a i + b i) =
        h * (t + s) * v i - h * (v i * ∑ j ∈ outN D i, (x j + y j)) := by
      unfold a b
      rw [sum_add_distrib]
      ring
    simp_rw [pt]
    rw [sum_sub_distrib, ← mul_sum, ← mul_sum, arc_transpose, cert.total, shift]
    ring
  have cols := sum_le_sum (s := univ) fun j _ =>
    mul_le_mul_of_nonneg_left (cert.column j) (add_nonneg (hx j) (hy j))
  have lower := mul_le_mul_of_nonneg_left cols hh
  rw [← change D eq] at lower
  rw [pay, ← mul_sum, sum_sub_distrib] at summed
  unfold a b at summed
  unfold clipped
  linarith only [summed, lower]


private lemma first_zero {W : Type*} [Fintype W] (a b : W → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∃ i, 0 < b i) :
    ∃ h : ℝ, 0 ≤ h ∧ (∀ i, 0 ≤ a i - h * b i) ∧ ∃ j, 0 < b j ∧ a j - h * b j = 0 := by
  classical
  let P := univ.filter fun i => 0 < b i
  obtain ⟨j, hj, low⟩ := exists_min_image P (fun i => a i / b i) (by
    obtain ⟨i, hi⟩ := hb
    exact ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩)
  have pos := (mem_filter.mp hj).2
  have hn := div_nonneg (ha j) pos.le
  refine ⟨_, hn, ?_, j, pos, by rw [div_mul_cancel₀ _ pos.ne', sub_self]⟩
  intro i
  apply sub_nonneg.mpr
  rcases lt_or_ge 0 (b i) with hi | hi
  · exact (le_div_iff₀ hi).mp (low i (mem_filter.mpr ⟨mem_univ _, hi⟩))
  exact (mul_nonpos_of_nonneg_of_nonpos hn hi).trans (ha i)

/-- Reach a face of the nonnegative orthant, paying all changes with
the same certificate. Only faces indexed by positive directions arise. -/
theorem reduce (cert : Direction q D d v r) (hq : 3 ≤ q)
    (y : V → ℝ) (hy : ∀ j, 0 ≤ y j) (s : ℝ) (hs : 0 ≤ s) :
    ∃ (x : V → ℝ) (t : ℝ), (∀ j, 0 ≤ x j) ∧ 0 ≤ t ∧
      (t = 0 ∨ ∃ i, 0 < d i ∧ x i = 0) ∧ clipped q D x t ≤ clipped q D y s := by
  let a : Option V → ℝ := fun j => j.elim s y
  let b : Option V → ℝ := fun j => j.elim r d
  have nn (j) : 0 ≤ a j := by
    cases j with
    | none => exact hs
    | some j => exact hy j
  have live : ∃ j, 0 < b j := by
    rcases cert.active with hr | ⟨i, hi⟩
    · exact ⟨none, hr⟩
    exact ⟨some i, hi⟩
  obtain ⟨h, hh, ok, j, hj, tight⟩ := first_zero a b nn live
  let x := fun i => y i - h * d i
  have hx (i) : 0 ≤ x i := ok (some i)
  refine ⟨x, s - h * r, hx, ok none, ?_, cert.monotone hq hx hy hh
    (sub_add_cancel _ _).symm (fun _ => (sub_add_cancel _ _).symm)⟩
  cases j with
  | none => exact Or.inl tight
  | some j => exact Or.inr ⟨j, hj, tight⟩

theorem eliminate (cert : Direction q D d v r) (hq : 3 ≤ q)
    (faces : ∀ i, 0 < d i → ∀ x : V → ℝ, (∀ j, 0 ≤ x j) → x i = 0 →
      ∀ t : ℝ, 0 ≤ t → 0 ≤ clipped q D x t)
    (y : V → ℝ) (hy : ∀ j, 0 ≤ y j) (s : ℝ) (hs : 0 ≤ s) :
    0 ≤ clipped q D y s := by
  obtain ⟨x, t, hx, ht, face, le⟩ := cert.reduce hq y hy s hs
  apply le_trans _ le
  rcases face with zero | ⟨i, hi, eq⟩
  · subst t
    have hq' : (3 : ℝ) ≤ q := by exact_mod_cast hq
    unfold clipped
    rw [zero_pow (by decide : 2 ≠ 0), sub_zero, missing_eq]
    exact add_nonneg
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith))
        (sum_nonneg fun _ _ => sq_nonneg _))
      (sum_nonneg fun i _ => mul_nonneg (hx i) (sum_nonneg fun j _ => hx j))
  exact faces i hi x hx eq t ht

end Direction
end
end LeanCH.DirectCapstone.NonedgeEnergy
