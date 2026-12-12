import checkpoints.direct_capstone.DirectCH.EnergySecant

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

/-- The constraints needed from clipped residuals. The last inequality
also controls the cost of comparing two rows that are not nested. -/
structure Shortfalls (D : V → V → Prop) [DecidableRel D]
    (x z : V → ℝ) (t : ℝ) : Prop where
  nn : ∀ i, 0 ≤ z i
  cover : ∀ i, t - ∑ j ∈ outN D i, x j ≤ z i
  diff : ∀ i j, z i - z j ≤ ∑ k ∈ outN D j \ outN D i, x k

lemma Shortfalls.order {x z : V → ℝ} {t : ℝ} (h : Shortfalls D x z t) {i j : V}
    (sub : ∀ k, D j k → D i k) : z i ≤ z j := by
  have inc : outN D j ⊆ outN D i := fun _ hk => mem_outN.mpr (sub _ (mem_outN.mp hk))
  have b := h.diff i j
  rw [sdiff_eq_empty_iff_subset.mpr inc, sum_empty] at b
  exact sub_nonpos.mp b

/-- A price change with nonnegative first variation throughout the
linear region of admissible shortfalls. -/
structure Motion (q : ℕ) (D : V → V → Prop) [DecidableRel D]
    (d : V → ℝ) (r : ℝ) : Prop where
  active : 0 < r ∨ ∃ i, 0 < d i
  pay : ∀ (x z : V → ℝ) (t : ℝ), (∀ i, 0 ≤ x i) → Shortfalls D x z t →
    (q : ℝ) * ((q : ℝ) - 2) * r * t ≤
      (∑ i, (q : ℝ) * ((q : ℝ) - 2) * (r - ∑ j ∈ outN D i, d j) * z i) +
        ∑ j, x j * ∑ i ∈ noneAt D j, d i

/-- Row payments may be compared after summation against the actual
shortfalls. Only the order implied by inclusion of rows is used. -/
theorem motion_of_order
    (active : 0 < r ∨ ∃ i, 0 < d i)
    (nn : ∀ i, 0 ≤ v i) (total : (∑ i, v i) = ρ * r)
    (ordered : ∀ z : V → ℝ, (∀ i, 0 ≤ z i) →
      (∀ i j, (∀ k, D j k → D i k) → z i ≤ z j) →
      (∑ i, v i * z i) ≤ ∑ i, ρ * (r - ∑ j ∈ outN D i, d j) * z i)
    (column : ∀ j, (∑ i ∈ inN D j, v i) ≤ ∑ i ∈ noneAt D j, d i) :
    Motion q D d r := by
  refine ⟨active, ?_⟩
  intro x z t hx h
  have rows := sum_le_sum (s := univ) fun i _ =>
    mul_le_mul_of_nonneg_left (h.cover i) (nn i)
  simp only [mul_sub, sum_sub_distrib] at rows
  rw [← sum_mul, total, arc_transpose] at rows
  have cols := sum_le_sum (s := univ) fun j _ => mul_le_mul_of_nonneg_left (column j) (hx j)
  exact sub_le_iff_le_add.mp ((sub_le_sub_left cols _).trans
    (rows.trans (ordered z h.nn (fun _ _ sub => h.order sub))))

theorem Direction.motion (cert : Direction q D d v r) : Motion q D d r :=
  motion_of_order cert.active cert.nn cert.total
    (fun _ nn _ => sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (cert.row i) (nn i))
    cert.column

namespace Motion

private lemma residual_diff (D : V → V → Prop) [DecidableRel D]
    (x : V → ℝ) (hx : ∀ i, 0 ≤ x i) (t : ℝ) (i j : V) :
    t - ∑ k ∈ outN D i, x k ≤ (t - ∑ k ∈ outN D j, x k) +
      ∑ k ∈ outN D j \ outN D i, x k := by
  have sub := sum_le_sum_of_subset_of_nonneg (inter_subset_right : outN D j ∩ outN D i ⊆ outN D i)
    (f := x) (fun k _ _ => hx k)
  have eq := sum_sdiff (f := x) (inter_subset_left : outN D j ∩ outN D i ⊆ outN D j)
  rw [show outN D j \ (outN D j ∩ outN D i) = outN D j \ outN D i by
    ext k; simp only [mem_sdiff, mem_inter]; tauto] at eq
  linarith only [sub, eq]

/-- Exact comparison on a segment. Twice its average clipped residual
is an admissible shortfall for the sum of the two endpoint prices. -/
theorem monotone (cert : Motion q D d r)
    {x y : V → ℝ} (hx : ∀ j, 0 ≤ x j) (hy : ∀ j, 0 ≤ y j)
    {h t s : ℝ} (hh : 0 ≤ h) (shift : s = t + h * r)
    (eq : ∀ j, y j = x j + h * d j) :
    clipped q D x t ≤ clipped q D y s := by
  let a (i) := t - ∑ j ∈ outN D i, x j
  let b (i) := s - ∑ j ∈ outN D i, y j
  let z (i) := 2 * Secant.avg (a i) (b i)
  have hz : Shortfalls D (fun j => x j + y j) z (t + s) := by
    constructor
    · intro i
      exact mul_nonneg (by norm_num) (Secant.nn _ _)
    · intro i
      rw [sum_add_distrib]
      have lo := Secant.lower (a i) (b i)
      unfold a b at lo
      unfold z a b
      linarith only [lo]
    intro i j
    rw [sum_add_distrib]
    have he := Secant.excess
      (sum_nonneg (s := outN D j \ outN D i) fun k _ => hx k)
      (sum_nonneg (s := outN D j \ outN D i) fun k _ => hy k)
      (residual_diff D x hx t i j) (residual_diff D y hy s i j)
    unfold z a b
    linarith only [he]
  have paid := mul_le_mul_of_nonneg_left
    (cert.pay _ _ _ (fun j => add_nonneg (hx j) (hy j)) hz) hh
  have gain (i) : h * (ρ * (r - ∑ j ∈ outN D i, d j) * z i) =
      ρ * (max (b i) 0 ^ 2 - max (a i) 0 ^ 2) := by
    rw [Secant.identity, show b i - a i = h * (r - ∑ j ∈ outN D i, d j) by
      unfold a b
      simp_rw [eq, sum_add_distrib, ← mul_sum, shift]
      ring]
    unfold z
    ring
  have fee : h * (ρ * r * (t + s)) = ρ * (s ^ 2 - t ^ 2) := by rw [shift]; ring
  rw [fee, mul_add h, ← change D eq, mul_sum] at paid
  simp_rw [gain] at paid
  rw [← mul_sum, sum_sub_distrib] at paid
  unfold a b at paid
  unfold clipped
  linarith only [paid]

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
theorem reduce (cert : Motion q D d r)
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
  refine ⟨x, s - h * r, hx, ok none, ?_, cert.monotone hx hy hh
    (sub_add_cancel _ _).symm (fun _ => (sub_add_cancel _ _).symm)⟩
  cases j with
  | none => exact Or.inl tight
  | some j => exact Or.inr ⟨j, hj, tight⟩

theorem eliminate (cert : Motion q D d r) (hq : 3 ≤ q)
    (faces : ∀ i, 0 < d i → ∀ x : V → ℝ, (∀ j, 0 ≤ x j) → x i = 0 →
      ∀ t : ℝ, 0 ≤ t → 0 ≤ clipped q D x t)
    (y : V → ℝ) (hy : ∀ j, 0 ≤ y j) (s : ℝ) (hs : 0 ≤ s) :
    0 ≤ clipped q D y s := by
  obtain ⟨x, t, hx, ht, face, le⟩ := cert.reduce y hy s hs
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

end Motion

namespace Direction

theorem monotone (cert : Direction q D d v r) (_hq : 3 ≤ q)
    {x y : V → ℝ} (hx : ∀ j, 0 ≤ x j) (hy : ∀ j, 0 ≤ y j)
    {h t s : ℝ} (hh : 0 ≤ h) (shift : s = t + h * r)
    (eq : ∀ j, y j = x j + h * d j) :
    clipped q D x t ≤ clipped q D y s :=
  cert.motion.monotone hx hy hh shift eq

theorem reduce (cert : Direction q D d v r) (_hq : 3 ≤ q)
    (y : V → ℝ) (hy : ∀ j, 0 ≤ y j) (s : ℝ) (hs : 0 ≤ s) :
    ∃ (x : V → ℝ) (t : ℝ), (∀ j, 0 ≤ x j) ∧ 0 ≤ t ∧
      (t = 0 ∨ ∃ i, 0 < d i ∧ x i = 0) ∧ clipped q D x t ≤ clipped q D y s :=
  cert.motion.reduce y hy s hs

theorem eliminate (cert : Direction q D d v r) (hq : 3 ≤ q)
    (faces : ∀ i, 0 < d i → ∀ x : V → ℝ, (∀ j, 0 ≤ x j) → x i = 0 →
      ∀ t : ℝ, 0 ≤ t → 0 ≤ clipped q D x t)
    (y : V → ℝ) (hy : ∀ j, 0 ≤ y j) (s : ℝ) (hs : 0 ≤ s) :
    0 ≤ clipped q D y s :=
  cert.motion.eliminate hq faces y hy s hs

end Direction

/-- A strictly feasible pair for the dual linear equations rules out
every ordinary direction if the two incidence matrices have no common
kernel. This hypothesis does not address ordered payments. -/
theorem no_direction (hq : 3 ≤ q) (x z : V → ℝ)
    (hx : ∀ i, 0 < x i) (hz : ∀ i, 0 < z i)
    (balance : ∀ j, (∑ i ∈ noneAt D j, x i) = ρ * ∑ i ∈ inN D j, z i)
    (gap : ∀ i, (∑ j, z j) - z i < ∑ j ∈ outN D i, x j)
    (ker : ∀ a : V → ℝ, (∀ i, (∑ j ∈ outN D i, a j) = 0) →
      (∀ i, (∑ j ∈ noneAt D i, a j) = 0) → ∀ i, a i = 0) :
    ¬ ∃ d v r, Direction q D d v r := by
  rintro ⟨d, v, r, dir⟩
  have pos : 0 < ρ := by
    have hq' : (3 : ℝ) ≤ q := by exact_mod_cast hq
    exact mul_pos (by linarith) (by linarith)
  have col (j) : x j * (∑ i ∈ inN D j, v i) ≤ x j * ∑ i ∈ noneAt D j, d i :=
    mul_le_mul_of_nonneg_left (dir.column j) (hx j).le
  have row (i) : ρ * (z i * ∑ j ∈ outN D i, d j) ≤ z i * (ρ * r - v i) := by
    have le : ρ * (∑ j ∈ outN D i, d j) ≤ ρ * r - v i := by linarith only [dir.row i]
    linarith only [mul_le_mul_of_nonneg_left le (hz i).le]
  have last (i) : v i * ((∑ j, z j) - z i) ≤ v i * ∑ j ∈ outN D i, x j :=
    mul_le_mul_of_nonneg_left (gap i).le (dir.nn i)
  have left : (∑ j, x j * ∑ i ∈ noneAt D j, d i) =
      ∑ i, ρ * (z i * ∑ j ∈ outN D i, d j) := by
    rw [nonedge_transpose, ← mul_sum, arc_transpose, mul_sum]
    exact sum_congr rfl fun i _ => by rw [balance]; ring
  have middle : (∑ i, z i * (ρ * r - v i)) =
      ∑ i, v i * ((∑ j, z j) - z i) := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, dir.total]
    rw [mul_comm (∑ i, z i)]
    congr 1
    exact sum_congr rfl fun _ _ => mul_comm _ _
  have c := sum_le_sum (s := univ) fun i _ => col i
  have a := sum_le_sum (s := univ) fun i _ => row i
  have b := sum_le_sum (s := univ) fun i _ => last i
  have right := arc_transpose D x v
  have eqc := c.antisymm (left.le.trans (a.trans (middle.le.trans (b.trans right.le))))
  have eqa := a.antisymm (middle.le.trans (b.trans (right.le.trans (c.trans left.le))))
  have eqb := b.antisymm (right.le.trans (c.trans (left.le.trans (a.trans middle.le))))
  have zero (i) : v i = 0 := by
    have eq := (sum_eq_sum_iff_of_le (s := univ) (fun j _ => last j)).mp eqb i (mem_univ _)
    by_contra bad
    exact (mul_lt_mul_of_pos_left (gap i) (lt_of_le_of_ne (dir.nn i) (Ne.symm bad))).ne eq
  have hr := dir.total
  simp only [zero, sum_const_zero] at hr
  have zr := (mul_eq_zero.mp hr.symm).resolve_left pos.ne'
  have out (i) : (∑ j ∈ outN D i, d j) = 0 := by
    have eq := (sum_eq_sum_iff_of_le (s := univ) (fun j _ => row j)).mp eqa i (mem_univ _)
    rw [zr, zero, mul_zero, sub_zero, mul_zero] at eq
    exact (mul_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left pos.ne')).resolve_left (hz i).ne'
  have miss (i) : (∑ j ∈ noneAt D i, d j) = 0 := by
    have eq := (sum_eq_sum_iff_of_le (s := univ) (fun j _ => col j)).mp eqc i (mem_univ _)
    simp only [zero, sum_const_zero, mul_zero] at eq
    exact (mul_eq_zero.mp eq.symm).resolve_left (hx i).ne'
  rcases dir.active with h | ⟨i, h⟩
  · exact h.ne' zr
  exact h.ne' (ker d out miss i)

end
end LeanCH.DirectCapstone.NonedgeEnergy
