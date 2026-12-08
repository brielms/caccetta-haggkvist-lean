import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Complete Lean 4 formalization of the Looped Ring Inequality on `ZMod (q + 1)`
for all `q ≥ 1` (resolving the open looped-ring closure problem for `C_{q+1}[H_0..H_q]`).

For any `q ≥ 1`, `c : ZMod (q + 1) → ℝ` with `0 ≤ c u < 1 / q`, and any
probability distribution `s` on `ZMod (q + 1)`:
  `q * t ≤ 1 - (∑ u, (1 - q * c u)⁻¹)⁻¹`
whenever `t ≤ s (u + 1) + c u * s u` for all `u`.
-/

namespace LeanCH.Breakthroughs20261207.LoopedRingBallQuad

open scoped BigOperators
open Finset

noncomputable section

/-- Alternating sum of a nonnegative antitone sequence with strict first drop is strictly positive. -/
private lemma alt_sum_pos {g : ℕ → ℝ} (hg0 : ∀ k, 0 ≤ g k)
    (hanti : ∀ k, g (k + 1) ≤ g k) (hdrop : g 1 < g 0) :
    ∀ n : ℕ, 2 ≤ n → 0 < ∑ k ∈ range n, (-1 : ℝ) ^ k * g k := by
  have hpair : ∀ t : ℕ, 1 ≤ t → 0 < ∑ k ∈ range (2 * t), (-1 : ℝ) ^ k * g k := by
    intro t ht
    induction t with
    | zero => omega
    | succ t' iht =>
      rcases eq_or_lt_of_le (Nat.zero_le t') with rfl | ht'
      · simp only [Nat.mul_one, sum_range_succ, sum_range_zero, zero_add, pow_zero,
          one_mul, pow_one, neg_one_mul]
        linarith
      · have hp := iht (by omega)
        rw [show 2 * (t' + 1) = 2 * t' + 1 + 1 by omega, sum_range_succ, sum_range_succ]
        have hev : (-1 : ℝ) ^ (2 * t') = 1 := by rw [pow_mul]; norm_num
        have hodd : (-1 : ℝ) ^ (2 * t' + 1) = -1 := by rw [pow_succ, hev]; norm_num
        rw [hev, hodd]
        linarith [hanti (2 * t')]
  intro n hn
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [show k + k = 2 * k by omega]
    exact hpair k (by omega)
  · rw [sum_range_succ]
    have hp := hpair k (by omega)
    have hev : (-1 : ℝ) ^ (2 * k) = 1 := by rw [pow_mul]; norm_num
    rw [hev, one_mul]
    linarith [hg0 (2 * k)]

/-- Cyclic reindexing helper on `ZMod m`: shifting by `+ 1` preserves full sums. -/
private lemma sum_shift_add_one {m : ℕ} [NeZero m] (f : ZMod m → ℝ) :
    ∑ u : ZMod m, f (u + 1) = ∑ u : ZMod m, f u :=
  Equiv.sum_comp (Equiv.addRight (1 : ZMod m)) f

/-- Cyclic reindexing helper on `ZMod m`: shifting by `- 1` preserves full sums. -/
private lemma sum_shift_sub_one {m : ℕ} [NeZero m] (f : ZMod m → ℝ) :
    ∑ u : ZMod m, f (u - 1) = ∑ u : ZMod m, f u :=
  Equiv.sum_comp (Equiv.subRight (1 : ZMod m)) f

/-- Cyclic product over all `m` consecutive steps equals the full product over `ZMod m`. -/
private lemma prod_range_eq_univ {m : ℕ} [NeZero m] (c : ZMod m → ℝ) (u : ZMod m) :
    ∏ j ∈ range m, c (u - (j : ZMod m)) = ∏ v : ZMod m, c v := by
  let f : Fin m → ZMod m := fun i => u - (i.val : ZMod m)
  have hf_inj : Function.Injective f := by
    intro i j hij
    have h1 : (i.val : ZMod m) = (j.val : ZMod m) := by
      dsimp [f] at hij
      exact sub_right_inj.mp hij
    have h2 : i.val % m = j.val % m := (ZMod.natCast_eq_natCast_iff' i.val j.val m).mp h1
    rw [Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] at h2
    exact Fin.ext h2
  have hcard : Fintype.card (Fin m) = Fintype.card (ZMod m) := by
    rw [Fintype.card_fin, ZMod.card]
  have hf_bij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcard⟩
  let e : Fin m ≃ ZMod m := Equiv.ofBijective f hf_bij
  have h1 : ∏ j ∈ range m, c (u - (j : ZMod m)) = ∏ i : Fin m, c (e i) := by
    rw [← Fin.prod_univ_eq_prod_range (fun j : ℕ => c (u - (j : ZMod m)))]
    rfl
  rw [h1]
  exact Equiv.prod_comp e c

/-- Existence of a strictly positive solution `x` to the cyclic system `x (u + 1) + c u * x u = 1`
whenever `0 ≤ c u < 1` on `ZMod m` (`m ≥ 2`). -/
private lemma exists_pos_cyclic_sol {m : ℕ} [NeZero m] (hm : 2 ≤ m)
    (c : ZMod m → ℝ) (hc0 : ∀ u, 0 ≤ c u) (hc1 : ∀ u, c u < 1) :
    ∃ x : ZMod m → ℝ, (∀ u, 0 < x u) ∧ ∀ u, x (u + 1) + c u * x u = 1 := by
  let P : ℝ := ∏ v : ZMod m, c v
  have hP0 : 0 ≤ P := Finset.prod_nonneg (fun v _ => hc0 v)
  have hP1 : P < 1 := by
    have hle : ∀ v ∈ (Finset.univ : Finset (ZMod m)), c v ≤ 1 := fun v _ => (hc1 v).le
    have hex : ∃ v ∈ (Finset.univ : Finset (ZMod m)), c v < 1 := ⟨0, Finset.mem_univ 0, hc1 0⟩
    -- Directly compare P to c 0 * (∏_{v ≠ 0} c v) ≤ c 0 * 1 < 1
    have hsplit : P = c 0 * ∏ v ∈ Finset.univ.erase 0, c v := by
      simpa [P] using (Finset.mul_prod_erase Finset.univ c (Finset.mem_univ (0 : ZMod m))).symm
    have hrest_le : ∏ v ∈ Finset.univ.erase 0, c v ≤ 1 := by
      classical
      have hgen : ∀ s : Finset (ZMod m), ∏ v ∈ s, c v ≤ 1 := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s' ha ih =>
          rw [Finset.prod_insert ha]
          have hnn : 0 ≤ ∏ v ∈ s', c v := Finset.prod_nonneg (fun v _ => hc0 v)
          nlinarith [hc0 a, hc1 a]
      exact hgen _
    have hrest_nn : 0 ≤ ∏ v ∈ Finset.univ.erase 0, c v :=
      Finset.prod_nonneg (fun v _ => hc0 v)
    rw [hsplit]
    nlinarith [hc0 0, hc1 0]
  let D : ℝ := 1 - (-1 : ℝ) ^ m * P
  have hDpos : 0 < D := by
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have : (-1 : ℝ) ^ (k + k) = 1 := by
        rw [show k + k = 2 * k by omega, pow_mul]; norm_num
      dsimp [D]; rw [this]; linarith
    · have : (-1 : ℝ) ^ (2 * k + 1) = -1 := by
        rw [pow_succ, pow_mul]; norm_num
      dsimp [D]; rw [this]; linarith
  let g (u : ZMod m) (k : ℕ) : ℝ := ∏ j ∈ range k, c (u - 1 - (j : ZMod m))
  let A (u : ZMod m) : ℝ := ∑ k ∈ range m, (-1 : ℝ) ^ k * g u k
  have hApos : ∀ u, 0 < A u := by
    intro u
    apply alt_sum_pos (g := g u)
    · intro k
      exact Finset.prod_nonneg (fun j _ => hc0 _)
    · intro k
      dsimp [g]
      rw [Finset.prod_range_succ]
      have hnn : 0 ≤ ∏ j ∈ range k, c (u - 1 - (j : ZMod m)) :=
        Finset.prod_nonneg (fun j _ => hc0 _)
      nlinarith [hc1 (u - 1 - (k : ZMod m))]
    · simpa [g] using hc1 (u - 1)
    · exact hm
  have hAeq : ∀ u, A (u + 1) + c u * A u = D := by
    intro u
    have hshift : ∀ k : ℕ, c u * g u k = g (u + 1) (k + 1) := by
      intro k
      dsimp [g]
      rw [Finset.prod_range_succ']
      simp only [Nat.cast_zero, sub_zero, add_sub_cancel_right]
      rw [mul_comm]
      congr 1
      refine Finset.prod_congr rfl (fun j _ => ?_)
      congr 1
      push_cast
      ring
    have hmul : c u * A u = ∑ k ∈ range m, (-1 : ℝ) ^ k * g (u + 1) (k + 1) := by
      dsimp [A]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [← hshift k]
      ring
    have hA1 : A (u + 1) = 1 + ∑ k ∈ range (m - 1), (-1 : ℝ) ^ (k + 1) * g (u + 1) (k + 1) := by
      dsimp [A]
      rw [show range m = range ((m - 1) + 1) by congr 1; omega, Finset.sum_range_succ']
      simp [g]
      ring
    have hmul2 :
        c u * A u = (∑ k ∈ range (m - 1), (-1 : ℝ) ^ k * g (u + 1) (k + 1)) +
          (-1 : ℝ) ^ (m - 1) * g (u + 1) m := by
      rw [hmul, show range m = range ((m - 1) + 1) by congr 1; omega, Finset.sum_range_succ,
        show (m - 1) + 1 = m by omega]
    have hcancel :
        (∑ k ∈ range (m - 1), (-1 : ℝ) ^ (k + 1) * g (u + 1) (k + 1)) +
          (∑ k ∈ range (m - 1), (-1 : ℝ) ^ k * g (u + 1) (k + 1)) = 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero (fun k _ => ?_)
      rw [pow_succ]
      ring
    have hgm : g (u + 1) m = P := by
      dsimp [g, P]
      have harg : ∀ j : ℕ, u + 1 - 1 - (j : ZMod m) = u - (j : ZMod m) := fun j => by ring
      simp_rw [harg]
      exact prod_range_eq_univ c u
    have hsign : (-1 : ℝ) ^ (m - 1) = -((-1 : ℝ) ^ m) := by
      conv_rhs => rw [show m = (m - 1) + 1 by omega]
      rw [pow_succ]
      ring
    rw [hA1, hmul2, hgm, hsign]
    dsimp [D]
    linarith [hcancel]
  refine ⟨fun u => A u / D, fun u => div_pos (hApos u) hDpos, fun u => ?_⟩
  have h := hAeq u
  field_simp [hDpos.ne']
  linarith

/-- Quadratic lower bound `Y^2 ≤ q * ∑ y_u^2 + ∑ y_u * y_{u+1}` on `ZMod (q + 1)` for `q ≥ 1`. -/
private lemma cyclic_quad_ge_sq_sum {q : ℕ} (hq : 1 ≤ q) (y : ZMod (q + 1) → ℝ) :
    (∑ u : ZMod (q + 1), y u) ^ 2 ≤
      (q : ℝ) * (∑ u : ZMod (q + 1), (y u) ^ 2) + ∑ u : ZMod (q + 1), y u * y (u + 1) := by
  let Y : ℝ := ∑ u : ZMod (q + 1), y u
  let ybar : ℝ := Y / ((q : ℝ) + 1)
  let z : ZMod (q + 1) → ℝ := fun u => y u - ybar
  have hq1 : (0 : ℝ) < (q : ℝ) + 1 := by positivity
  have hcard : (Fintype.card (ZMod (q + 1)) : ℝ) = (q : ℝ) + 1 := by
    rw [ZMod.card]; push_cast; ring
  have hzsum : ∑ u : ZMod (q + 1), z u = 0 := by
    dsimp [z]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
    dsimp [ybar, Y]
    field_simp [hq1.ne']
    ring
  have hsq : ∑ u : ZMod (q + 1), (y u) ^ 2 =
      (∑ u : ZMod (q + 1), (z u) ^ 2) + Y ^ 2 / ((q : ℝ) + 1) := by
    have h1 : ∀ u : ZMod (q + 1), (y u) ^ 2 = (z u) ^ 2 + 2 * ybar * z u + ybar ^ 2 := by
      intro u; dsimp [z]; ring
    simp_rw [h1]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hzsum, mul_zero,
      add_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
    dsimp [ybar]
    field_simp [hq1.ne']
  have hcross : ∑ u : ZMod (q + 1), y u * y (u + 1) =
      (∑ u : ZMod (q + 1), z u * z (u + 1)) + Y ^ 2 / ((q : ℝ) + 1) := by
    have h1 : ∀ u : ZMod (q + 1),
        y u * y (u + 1) = z u * z (u + 1) + ybar * z u + ybar * z (u + 1) + ybar ^ 2 := by
      intro u; dsimp [z]; ring
    simp_rw [h1]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, sum_shift_add_one z, hzsum, mul_zero,
      add_zero, add_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
    dsimp [ybar]
    field_simp [hq1.ne']
  have hshift_sq : ∑ u : ZMod (q + 1), (z (u + 1)) ^ 2 = ∑ u : ZMod (q + 1), (z u) ^ 2 :=
    sum_shift_add_one (fun u => (z u) ^ 2)
  have hnn_pair : 0 ≤ ∑ u : ZMod (q + 1), (z u + z (u + 1)) ^ 2 :=
    Finset.sum_nonneg (fun u _ => sq_nonneg _)
  have hexp : ∑ u : ZMod (q + 1), (z u + z (u + 1)) ^ 2 =
      2 * (∑ u : ZMod (q + 1), (z u) ^ 2) + 2 * (∑ u : ZMod (q + 1), z u * z (u + 1)) := by
    have h1 : ∀ u : ZMod (q + 1), (z u + z (u + 1)) ^ 2 = (z u) ^ 2 + (z (u + 1)) ^ 2 + 2 * (z u * z (u + 1)) := by
      intro u; ring
    simp_rw [h1]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hshift_sq, ← Finset.mul_sum]
    ring
  have hsum_z2 : 0 ≤ ∑ u : ZMod (q + 1), (z u) ^ 2 := Finset.sum_nonneg (fun u _ => sq_nonneg _)
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hfrac : (q : ℝ) * (Y ^ 2 / ((q : ℝ) + 1)) + Y ^ 2 / ((q : ℝ) + 1) = Y ^ 2 := by
    field_simp [hq1.ne']
  rw [hsq, hcross]
  nlinarith

/-- **Theorem (Looped Ring Inequality on `ZMod (q + 1)`, all `q ≥ 1`):**
For any `q ≥ 1`, any `c : ZMod (q + 1) → ℝ` with `0 ≤ c u < 1 / q`, and any
probability distribution `s` on `ZMod (q + 1)` with `t ≤ s (u + 1) + c u * s u` for all `u`,
  `q * t ≤ 1 - (∑ u, (1 - q * c u)⁻¹)⁻¹`. -/
theorem looped_ring_inequality {q : ℕ} (hq : 1 ≤ q)
    (c : ZMod (q + 1) → ℝ) (hc0 : ∀ u, 0 ≤ c u) (hc1 : ∀ u, c u < 1 / (q : ℝ))
    (s : ZMod (q + 1) → ℝ) (hs1 : ∑ u, s u = 1)
    {t : ℝ} (ht : ∀ u, t ≤ s (u + 1) + c u * s u) :
    (q : ℝ) * t ≤ 1 - (∑ u : ZMod (q + 1), (1 - (q : ℝ) * c u)⁻¹)⁻¹ := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hqge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hc_lt1 : ∀ u, c u < 1 := by
    intro u
    have h1 : 1 / (q : ℝ) ≤ 1 := by rw [div_le_one hqpos]; exact hqge1
    linarith [hc1 u]
  have h1qc_pos : ∀ u, 0 < 1 - (q : ℝ) * c u := by
    intro u
    have := (lt_div_iff₀ hqpos).mp (hc1 u)
    linarith
  -- Step 1: Unique strictly positive solutions x (M x = 1) and p (M^T p = 1)
  obtain ⟨x, hxpos, hxeq⟩ := exists_pos_cyclic_sol (m := q + 1) (by omega) c hc0 hc_lt1
  let cRev : ZMod (q + 1) → ℝ := fun u => c (-u)
  obtain ⟨xRev, hxRev_pos, hxRev_eq⟩ := exists_pos_cyclic_sol (m := q + 1) (by omega)
    cRev (fun u => hc0 (-u)) (fun u => hc_lt1 (-u))
  let p : ZMod (q + 1) → ℝ := fun u => xRev (-u)
  have hppos : ∀ u, 0 < p u := fun u => hxRev_pos (-u)
  have hpeq : ∀ u, p (u - 1) + c u * p u = 1 := by
    intro u
    have h := hxRev_eq (-u)
    have hneg : -u + 1 = -(u - 1) := by ring
    dsimp [p, cRev] at h ⊢
    rw [hneg, neg_neg] at h
    exact h
  let X : ℝ := ∑ u : ZMod (q + 1), x u
  have hXpos : 0 < X := Finset.sum_pos (fun u _ => hxpos u) Finset.univ_nonempty
  have hsum_p : ∑ u : ZMod (q + 1), p u = X := by
    calc
      ∑ u : ZMod (q + 1), p u
          = ∑ u : ZMod (q + 1), p u * (x (u + 1) + c u * x u) := by
            refine Finset.sum_congr rfl (fun u _ => ?_); rw [hxeq u, mul_one]
      _ = (∑ u : ZMod (q + 1), p u * x (u + 1)) + ∑ u : ZMod (q + 1), c u * p u * x u := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl (fun u _ => by ring)
      _ = (∑ u : ZMod (q + 1), p (u - 1) * x u) + ∑ u : ZMod (q + 1), c u * p u * x u := by
            congr 1
            have h := sum_shift_sub_one (fun u : ZMod (q + 1) => p u * x (u + 1))
            rw [← h]
            refine Finset.sum_congr rfl (fun u _ => by rw [sub_add_cancel])
      _ = ∑ u : ZMod (q + 1), (p (u - 1) + c u * p u) * x u := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl (fun u _ => by ring)
      _ = X := by
            dsimp [X]
            refine Finset.sum_congr rfl (fun u _ => ?_); rw [hpeq u, one_mul]
  -- Weak duality: t ≤ 1 / X
  have hXt : X * t ≤ 1 := by
    calc
      X * t = ∑ u : ZMod (q + 1), p u * t := by rw [← Finset.sum_mul, hsum_p]
      _ ≤ ∑ u : ZMod (q + 1), p u * (s (u + 1) + c u * s u) :=
            Finset.sum_le_sum (fun u _ => mul_le_mul_of_nonneg_left (ht u) (hppos u).le)
      _ = (∑ u : ZMod (q + 1), p u * s (u + 1)) + ∑ u : ZMod (q + 1), c u * p u * s u := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl (fun u _ => by ring)
      _ = (∑ u : ZMod (q + 1), p (u - 1) * s u) + ∑ u : ZMod (q + 1), c u * p u * s u := by
            congr 1
            have h := sum_shift_sub_one (fun u : ZMod (q + 1) => p u * s (u + 1))
            rw [← h]
            refine Finset.sum_congr rfl (fun u _ => by rw [sub_add_cancel])
      _ = ∑ u : ZMod (q + 1), (p (u - 1) + c u * p u) * s u := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl (fun u _ => by ring)
      _ = 1 := by
            rw [← hs1]
            refine Finset.sum_congr rfl (fun u _ => ?_); rw [hpeq u, one_mul]
  -- Step 2: Change of variables y u := 1 - x u
  let y : ZMod (q + 1) → ℝ := fun u => 1 - x u
  let Y : ℝ := ∑ u : ZMod (q + 1), y u
  have hcard : (Fintype.card (ZMod (q + 1)) : ℝ) = (q : ℝ) + 1 := by
    rw [ZMod.card]; push_cast; ring
  have hYeq : Y = ((q : ℝ) + 1) - X := by
    dsimp [Y, y, X]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, mul_one]
  have hy_step : ∀ u, y (u + 1) = c u * x u := by
    intro u
    dsimp [y]
    linarith [hxeq u]
  have hy0 : ∀ u, 0 ≤ y u := by
    intro u
    have h := hy_step (u - 1)
    rw [sub_add_cancel] at h
    rw [h]
    exact mul_nonneg (hc0 (u - 1)) (hxpos (u - 1)).le
  have hY0 : 0 ≤ Y := Finset.sum_nonneg (fun u _ => hy0 u)
  -- Exact cyclic identity: d u := 1 - q * y (u + 1) - y u = (1 - q * c u) * x u > 0
  let d : ZMod (q + 1) → ℝ := fun u => 1 - (q : ℝ) * y (u + 1) - y u
  have hd_eq : ∀ u, d u = (1 - (q : ℝ) * c u) * x u := by
    intro u
    dsimp [d]
    rw [hy_step u]
    dsimp [y]
    ring
  have hd_pos : ∀ u, 0 < d u := fun u => by
    rw [hd_eq u]
    exact mul_pos (h1qc_pos u) (hxpos u)
  -- Step 3: Summing d u > 0 gives 0 ≤ Y < 1
  have hY_lt1 : Y < 1 := by
    have hsum_d_pos : 0 < ∑ u : ZMod (q + 1), d u :=
      Finset.sum_pos (fun u _ => hd_pos u) Finset.univ_nonempty
    have hsum_d : ∑ u : ZMod (q + 1), d u = ((q : ℝ) + 1) * (1 - Y) := by
      dsimp [d]
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, hcard, mul_one, ← Finset.mul_sum, sum_shift_add_one y]
      dsimp [Y]
      ring
    rw [hsum_d] at hsum_d_pos
    nlinarith
  let S : ℝ := ∑ u : ZMod (q + 1), (1 - (q : ℝ) * c u)⁻¹
  have hSpos : 0 < S :=
    Finset.sum_pos (fun u _ => inv_pos.mpr (h1qc_pos u)) Finset.univ_nonempty
  -- Step 4 & 5: Lower bound S ≥ X / (X - q)
  have hXq_pos : 0 < X - (q : ℝ) := by linarith [hYeq, hY_lt1]
  have hS_lower : X / (X - (q : ℝ)) ≤ S := by
    rcases eq_or_lt_of_le hY0 with hYzero | hYpos
    · -- Y = 0 => X = q + 1 and every term (1 - q c u)⁻¹ ≥ 1
      have hXeq : X = (q : ℝ) + 1 := by linarith [hYeq, hYzero]
      have hterm : ∀ u : ZMod (q + 1), 1 ≤ (1 - (q : ℝ) * c u)⁻¹ := by
        intro u
        rw [one_le_inv₀ (h1qc_pos u)]
        nlinarith [hc0 u]
      have hSge : (q : ℝ) + 1 ≤ S := by
        calc
          (q : ℝ) + 1 = ∑ _u : ZMod (q + 1), (1 : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, mul_one]
          _ ≤ S := Finset.sum_le_sum (fun u _ => hterm u)
      rw [hXeq]
      have : ((q : ℝ) + 1) / (((q : ℝ) + 1) - (q : ℝ)) = (q : ℝ) + 1 := by ring
      linarith
    · -- Main case Y > 0: rewrite S = (q + 1) + q * T and apply Cauchy-Schwarz (Titu's Lemma)
      let T : ℝ := ∑ u : ZMod (q + 1), y (u + 1) / d u
      have hS_rewrite : S = ((q : ℝ) + 1) + (q : ℝ) * T := by
        have hterm : ∀ u : ZMod (q + 1),
            (1 - (q : ℝ) * c u)⁻¹ = 1 + (q : ℝ) * (y (u + 1) / d u) := by
          intro u
          have hdne : d u ≠ 0 := (hd_pos u).ne'
          have h1ne : (1 - (q : ℝ) * c u) ≠ 0 := (h1qc_pos u).ne'
          have hdeq' := hd_eq u
          have hdu_def : d u = 1 - (q : ℝ) * y (u + 1) - (1 - x u) := rfl
          field_simp [hdne, h1ne]
          linarith [hdeq', hdu_def]
        dsimp [S, T]
        simp_rw [hterm]
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard,
          mul_one, ← Finset.mul_sum]
      -- Cauchy-Schwarz: Y^2 ≤ T * (∑ u, y (u + 1) * d u)
      have hCS : Y ^ 2 ≤ T * (∑ u : ZMod (q + 1), y (u + 1) * d u) := by
        let a : ZMod (q + 1) → ℝ := fun u => Real.sqrt (y (u + 1) / d u)
        let b : ZMod (q + 1) → ℝ := fun u => Real.sqrt (y (u + 1) * d u)
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ZMod (q + 1))) a b
        have hab : ∑ u : ZMod (q + 1), a u * b u = Y := by
          have h1 : ∀ u : ZMod (q + 1), a u * b u = y (u + 1) := by
            intro u
            dsimp [a, b]
            rw [← Real.sqrt_mul (div_nonneg (hy0 (u + 1)) (hd_pos u).le)]
            have hmul : y (u + 1) / d u * (y (u + 1) * d u) = (y (u + 1)) ^ 2 := by
              field_simp [(hd_pos u).ne']
            rw [hmul, Real.sqrt_sq (hy0 (u + 1))]
          simp_rw [h1]
          exact sum_shift_add_one y
        have ha2 : ∑ u : ZMod (q + 1), (a u) ^ 2 = T := by
          refine Finset.sum_congr rfl (fun u _ => ?_)
          exact Real.sq_sqrt (div_nonneg (hy0 (u + 1)) (hd_pos u).le)
        have hb2 : ∑ u : ZMod (q + 1), (b u) ^ 2 = ∑ u : ZMod (q + 1), y (u + 1) * d u := by
          refine Finset.sum_congr rfl (fun u _ => ?_)
          exact Real.sq_sqrt (mul_nonneg (hy0 (u + 1)) (hd_pos u).le)
        rw [hab, ha2, hb2] at hcs
        exact hcs
      have hdenom_le : ∑ u : ZMod (q + 1), y (u + 1) * d u ≤ Y * (1 - Y) := by
        have hexp : ∑ u : ZMod (q + 1), y (u + 1) * d u =
            Y - (q : ℝ) * (∑ u : ZMod (q + 1), (y u) ^ 2) -
              ∑ u : ZMod (q + 1), y u * y (u + 1) := by
          have h1 : ∀ u : ZMod (q + 1),
              y (u + 1) * d u = y (u + 1) - (q : ℝ) * (y (u + 1)) ^ 2 - y u * y (u + 1) := by
            intro u; dsimp [d]; ring
          simp_rw [h1]
          rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, sum_shift_add_one y,
            ← Finset.mul_sum, sum_shift_add_one (fun u => (y u) ^ 2)]
        have hquad := cyclic_quad_ge_sq_sum hq y
        dsimp [Y] at hexp ⊢
        linarith
      have hTnn : 0 ≤ T := Finset.sum_nonneg (fun u _ => div_nonneg (hy0 (u + 1)) (hd_pos u).le)
      have hT_lower : Y / (1 - Y) ≤ T := by
        have h1 : Y ^ 2 ≤ T * (Y * (1 - Y)) := hCS.trans (mul_le_mul_of_nonneg_left hdenom_le hTnn)
        rw [div_le_iff₀ (sub_pos.mpr hY_lt1)]
        nlinarith
      rw [hS_rewrite]
      have hX_ident : X / (X - (q : ℝ)) = ((q : ℝ) + 1) + (q : ℝ) * (Y / (1 - Y)) := by
        have h1 : X - (q : ℝ) = 1 - Y := by linarith [hYeq]
        have h2 : X = ((q : ℝ) + 1) - Y := by linarith [hYeq]
        rw [h1, h2]
        field_simp [(sub_pos.mpr hY_lt1).ne']
        ring
      rw [hX_ident]
      nlinarith
  -- Conclude: q * t ≤ q / X ≤ 1 - S⁻¹
  have ht_le : (q : ℝ) * t ≤ (q : ℝ) / X := by
    rw [le_div_iff₀ hXpos]
    nlinarith
  have hS_inv : S⁻¹ ≤ (X - (q : ℝ)) / X := by
    have h1 : (X / (X - (q : ℝ)))⁻¹ = (X - (q : ℝ)) / X := by
      field_simp [hXpos.ne', hXq_pos.ne']
    rw [← h1]
    exact inv_anti₀ (div_pos hXpos hXq_pos) hS_lower
  have hident : 1 - (X - (q : ℝ)) / X = (q : ℝ) / X := by
    field_simp [hXpos.ne']
    ring
  linarith

end
end LeanCH.Breakthroughs20261207.LoopedRingBallQuad

/-- info: 'LeanCH.Breakthroughs20261207.LoopedRingBallQuad.looped_ring_inequality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Breakthroughs20261207.LoopedRingBallQuad.looped_ring_inequality
