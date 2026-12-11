import checkpoints.direct_capstone.DirectCH.Primitives
import checkpoints.direct_capstone.DirectCH.Obstructions
import checkpoints.direct_capstone.DirectCH.CH3SmallR
import checkpoints.direct_capstone.DirectCH.PhiFunctional
import checkpoints.direct_capstone.DirectCH.CriticalCore
import checkpoints.direct_capstone.DirectCH.SpectralEngine
import checkpoints.direct_capstone.DirectCH.EllipsoidObstruction

/-! # Direct Capstone §5.6 (Refutations): Out-Regular `CH(3)` / `BCW(4)` / `q = 5` & Irregular Trace Pinching

All-`q` degree-variance bound, `53 / 20 < q₀` on arbitrary irregular 3-free
critical obstructions, AM-GM summed 1-vertex deletion, complete non-uniform
refutation of out-regular `m ≤ 3r` (`CH(3)`) and `m ≤ 4r` (`BCW(4)`),
`q = 5, m = 5r - 1 (r ≥ 4)` septic contradiction, irregular `E_reg` principal-PSD
bound, out-regular `q₀²` identity, and weighted HM–AM trace pinching.
-/

set_option autoImplicit false

namespace LeanCH.DirectCapstone

open scoped BigOperators
open Finset

noncomputable section

/-! ### Part 27B: All-`q` Degree-Variance Bound, Non-Uniformity at `m = 3r (r ≥ 6)` & `m = 4r (r ≥ 8)`, and `53 / 20 < q₀` on Arbitrary Irregular `PurePSDCriticalObstruction 3 m` -/

/-- For any `q`-free digraph `adj` on `Fin m`, the `0–1` adjacency matrix `A = adjMat adj`
    satisfies `tr(A ^ k) = 0` for every `1 ≤ k ≤ q`. -/
theorem isQFree_trace_pow_eq_zero {m q : ℕ} {adj : Fin m → Fin m → Prop} [DecidableRel adj]
    (hfree : IsQFree adj q) {k : ℕ} (hk1 : 1 ≤ k) (hkq : k ≤ q) :
    ((Matrix.of (adjMat adj) : Matrix (Fin m) (Fin m) ℝ) ^ k).trace = 0 := by
  let A : Matrix (Fin m) (Fin m) ℝ := Matrix.of (adjMat adj)
  have hnn : ∀ n : ℕ, ∀ u v : Fin m, 0 ≤ (A ^ n) u v := by
    intro n
    induction n with
    | zero =>
      intro u v; simp [Matrix.one_apply]; split_ifs <;> norm_num
    | succ n ih =>
      intro u v
      rw [pow_succ', Matrix.mul_apply]
      refine Finset.sum_nonneg fun w _ => mul_nonneg ?_ (ih w v)
      simp only [A, Matrix.of_apply, adjMat]; split_ifs <;> norm_num
  have hwalk : ∀ n : ℕ, ∀ u v : Fin m, 0 < (A ^ n) u v → hasWalk adj n u v := by
    intro n
    induction n with
    | zero =>
      intro u v hpos
      change u = v
      by_contra hne
      simp [hne] at hpos
    | succ n ih =>
      intro u v hpos
      rw [pow_succ', Matrix.mul_apply] at hpos
      by_contra hno
      have h0 : ∑ w : Fin m, A u w * (A ^ n) w v = 0 := by
        refine Finset.sum_eq_zero fun w _ => ?_
        by_cases huw : adj u w
        · have hnw : ¬ hasWalk adj n w v := fun hw => hno ⟨w, huw, hw⟩
          have hle : (A ^ n) w v ≤ 0 := by
            by_contra hgt; push Not at hgt; exact hnw (ih w v hgt)
          have heq0 : (A ^ n) w v = 0 := le_antisymm hle (hnn n w v)
          rw [heq0, mul_zero]
        · have : A u w = 0 := by simp [A, adjMat, huw]
          rw [this, zero_mul]
      linarith
  rw [Matrix.trace]
  refine Finset.sum_eq_zero fun u _ => ?_
  rw [Matrix.diag_apply]
  have hle : (A ^ k) u u ≤ 0 := by
    by_contra hgt; push Not at hgt
    exact hfree k hk1 hkq u (hwalk k u u hgt)
  exact le_antisymm hle (hnn k u u)

/-- **Theorem D3 (All-`q` Degree-Variance Bound & Out-Regular Threshold Ceiling `q₀ ≤ (m - 1) / r`):**
    Testing `z = 1` in `P.hPSD` and `P.hPSD_rev` proves unconditionally on EVERY
    `PurePSDCriticalCore q m`:
    1. Out-degree variance bound:
       `q₀² * ( (∑ d⁺)² / (m (m - 1)) - ∑ (d⁺_u - d̄)² ) ≤ m (m - 1)`,
    2. In-degree variance bound:
       `q₀² * ( (∑ d⁻)² / (m (m - 1)) - ∑ (d⁻_u - d̄)² ) ≤ m (m - 1)`,
    3. Out-regular ceiling: if every vertex has out-degree `r ≥ 1`, then `P.q₀ ≤ (m - 1) / r`. -/
theorem PurePSDCriticalCore.degreeVariance_and_outRegular_q0_le {q m : ℕ}
    (P : PurePSDCriticalCore q m) :
    let _ := P.decAdj
    let dOut : Fin m → ℝ := fun u => ∑ v : Fin m, adjMat P.adj u v
    let dIn : Fin m → ℝ := fun v => ∑ u : Fin m, adjMat P.adj u v
    (P.q₀ ^ 2 * ((∑ u, dOut u) ^ 2 / ((m : ℝ) * ((m : ℝ) - 1)) -
        ∑ u, (dOut u - (∑ v, dOut v) / (m : ℝ)) ^ 2) ≤ (m : ℝ) * ((m : ℝ) - 1)) ∧
    (P.q₀ ^ 2 * ((∑ u, dIn u) ^ 2 / ((m : ℝ) * ((m : ℝ) - 1)) -
        ∑ u, (dIn u - (∑ v, dIn v) / (m : ℝ)) ^ 2) ≤ (m : ℝ) * ((m : ℝ) - 1)) ∧
    (∀ r : ℕ, 1 ≤ r → (∀ u : Fin m, dOut u = (r : ℝ)) → P.q₀ ≤ ((m : ℝ) - 1) / (r : ℝ)) := by
  let _ := P.decAdj
  have hm4 : 4 ≤ m := by have := P.hq; have := P.hm; omega
  have hm2 : 2 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm4
    linarith
  have hvar_aux : ∀ (adj : Fin m → Fin m → Prop) [DecidableRel adj],
      (∀ (z : Fin m → ℝ) (s : ℝ), 0 ≤ normUsqShiftR P.q₀ adj z s) →
      let deg : Fin m → ℝ := fun u => ∑ v : Fin m, adjMat adj u v
      P.q₀ ^ 2 * ((∑ u, deg u) ^ 2 / ((m : ℝ) * ((m : ℝ) - 1)) -
        ∑ u, (deg u - (∑ v, deg v) / (m : ℝ)) ^ 2) ≤ (m : ℝ) * ((m : ℝ) - 1) := by
    intro adj _ hpsd deg
    have hmSub_nn : 0 ≤ mSubMatFormR (adjMat adj) P.q₀ (fun _ => (1 : ℝ)) := by
      let s0 : ℝ := P.q₀ * (∑ u : Fin m, matVec (adjMat adj) (fun _ => (1 : ℝ)) u) / ((m : ℝ) - 1)
      have h := hpsd (fun _ => (1 : ℝ)) s0
      rw [normUsqShiftR_eq_normUsqShiftMat,
        normUsqShiftMat_eq_mSubMatFormR_add_sq (by rw [Fintype.card_fin]; exact hm2)] at h
      rw [Fintype.card_fin] at h
      have h0 : s0 - P.q₀ * (∑ u : Fin m, matVec (adjMat adj) (fun _ => (1 : ℝ)) u) / ((m : ℝ) - 1) = 0 :=
        sub_self _
      rw [h0, zero_pow (by decide), mul_zero, add_zero] at h
      exact h
    have hmv1 : ∀ u : Fin m, matVec (adjMat adj) (fun _ => (1 : ℝ)) u = deg u := fun u => by
      simp [matVec, deg]
    unfold mSubMatFormR at hmSub_nn
    rw [Fintype.card_fin] at hmSub_nn
    simp_rw [hmv1] at hmSub_nn
    have hsum1 : ∑ _ : Fin m, (1 : ℝ) = (m : ℝ) := by simp
    have hsum1sq : ∑ _ : Fin m, ((1 : ℝ) ^ 2) = (m : ℝ) := by simp
    rw [hsum1, hsum1sq] at hmSub_nn
    set S : ℝ := ∑ u : Fin m, deg u
    have hvar_id : ∑ u : Fin m, (deg u - S / (m : ℝ)) ^ 2 =
        (∑ u : Fin m, (deg u) ^ 2) - S ^ 2 / (m : ℝ) := by
      have ht : ∀ u, (deg u - S / (m : ℝ)) ^ 2 =
          (deg u) ^ 2 - (2 * (S / (m : ℝ))) * deg u + (S / (m : ℝ)) ^ 2 := fun u => by ring
      simp_rw [ht, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      change (∑ u, deg u ^ 2) - 2 * (S / (m : ℝ)) * S + (m : ℝ) * (S / (m : ℝ)) ^ 2 = _
      field_simp [hm_pos.ne']; ring
    have hdiff_id : (∑ u : Fin m, (deg u) ^ 2) - S ^ 2 / ((m : ℝ) - 1) =
        (∑ u : Fin m, (deg u - S / (m : ℝ)) ^ 2) - S ^ 2 / ((m : ℝ) * ((m : ℝ) - 1)) := by
      rw [hvar_id]; field_simp [hm_pos.ne', hm1_pos.ne']; ring
    rw [hdiff_id] at hmSub_nn
    linarith
  have hout := hvar_aux P.adj P.hPSD
  have hin : P.q₀ ^ 2 * ((∑ u : Fin m, ∑ v : Fin m, adjMat P.adj v u) ^ 2 / ((m : ℝ) * ((m : ℝ) - 1)) -
      ∑ u : Fin m, ((∑ v : Fin m, adjMat P.adj v u) -
        (∑ w : Fin m, ∑ v : Fin m, adjMat P.adj v w) / (m : ℝ)) ^ 2) ≤ (m : ℝ) * ((m : ℝ) - 1) := by
    have hrev := hvar_aux (revAdj P.adj) P.hPSD_rev
    have hdeg_rev : ∀ u : Fin m, (∑ v : Fin m, adjMat (revAdj P.adj) u v) =
        ∑ v : Fin m, adjMat P.adj v u := fun u =>
      Finset.sum_congr rfl fun v _ => by unfold adjMat revAdj; rfl
    simpa [hdeg_rev] using hrev
  refine ⟨hout, hin, ?_⟩
  intro r hr hreg
  dsimp only at hreg hout
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hsum_reg : ∑ u : Fin m, ∑ v : Fin m, adjMat P.adj u v = (m : ℝ) * (r : ℝ) := by
    simp_rw [hreg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hvar0 : ∑ u : Fin m, ((∑ v : Fin m, adjMat P.adj u v) -
      (∑ w : Fin m, ∑ v : Fin m, adjMat P.adj w v) / (m : ℝ)) ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun u _ => ?_
    rw [hreg u, hsum_reg, mul_div_cancel_left₀ _ hm_pos.ne', sub_self, zero_pow (by decide)]
  rw [hvar0, hsum_reg, sub_zero] at hout
  have hsq_le : P.q₀ ^ 2 ≤ (((m : ℝ) - 1) / (r : ℝ)) ^ 2 := by
    have h1 : ((m : ℝ) * (r : ℝ)) ^ 2 / ((m : ℝ) * ((m : ℝ) - 1)) =
        (m : ℝ) * (r : ℝ) ^ 2 / ((m : ℝ) - 1) := by field_simp [hm_pos.ne', hm1_pos.ne']
    rw [h1] at hout
    have h2 : P.q₀ ^ 2 * (r : ℝ) ^ 2 ≤ ((m : ℝ) - 1) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_right hout hm1_pos.le
      have hl : P.q₀ ^ 2 * ((m : ℝ) * (r : ℝ) ^ 2 / ((m : ℝ) - 1)) * ((m : ℝ) - 1) =
          (m : ℝ) * (P.q₀ ^ 2 * (r : ℝ) ^ 2) := by field_simp [hm1_pos.ne']
      have hr' : (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 1) = (m : ℝ) * ((m : ℝ) - 1) ^ 2 := by ring
      nlinarith
    rw [div_pow, le_div_iff₀ (sq_pos_of_pos hr_pos)]; exact h2
  have hq₀_nn : 0 ≤ P.q₀ := by linarith [P.hq₀_ge]
  have hrhs_nn : 0 ≤ ((m : ℝ) - 1) / (r : ℝ) := div_nonneg hm1_pos.le hr_pos.le
  nlinarith

/-- **Theorem D3 (All-`q` Degree-Variance Bound & Out-Regular Threshold Ceiling `q₀ ≤ (m - 1) / r`):** -/
theorem PurePSDCriticalObstruction.degreeVariance_and_outRegular_q0_le {q m : ℕ}
    (P : PurePSDCriticalObstruction q m) :
    let _ := P.decAdj
    let dOut : Fin m → ℝ := fun u => ∑ v : Fin m, adjMat P.adj u v
    let dIn : Fin m → ℝ := fun v => ∑ u : Fin m, adjMat P.adj u v
    (P.q₀ ^ 2 * ((∑ u, dOut u) ^ 2 / ((m : ℝ) * ((m : ℝ) - 1)) -
        ∑ u, (dOut u - (∑ v, dOut v) / (m : ℝ)) ^ 2) ≤ (m : ℝ) * ((m : ℝ) - 1)) ∧
    (P.q₀ ^ 2 * ((∑ u, dIn u) ^ 2 / ((m : ℝ) * ((m : ℝ) - 1)) -
        ∑ u, (dIn u - (∑ v, dIn v) / (m : ℝ)) ^ 2) ≤ (m : ℝ) * ((m : ℝ) - 1)) ∧
    (∀ r : ℕ, 1 ≤ r → (∀ u : Fin m, dOut u = (r : ℝ)) → P.q₀ ≤ ((m : ℝ) - 1) / (r : ℝ)) :=
  P.toPurePSDCriticalCore.degreeVariance_and_outRegular_q0_le

private lemma PurePSDCriticalObstruction.exists_nonuniform_of_q0_lt_outRegular {q m r : ℕ}
    (P : PurePSDCriticalObstruction q m) (hr : 1 ≤ r)
    (hreg : let _ := P.decAdj; ∀ u : Fin m, ∑ v : Fin m, adjMat P.adj u v = (r : ℝ))
    (hlt : P.q₀ < ((m : ℝ) - 1) / (r : ℝ)) :
    ∃ u v : Fin m, P.w u ≠ P.w v := by
  let _ := P.decAdj
  dsimp only at hreg
  by_contra hunif; push Not at hunif
  have hm4 : 4 ≤ m := by have := P.hq; have := P.hm; omega
  have hm2 : 2 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm4
    linarith
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hw_const : ∀ u : Fin m, P.w u = 1 / (m : ℝ) := by
    intro u
    have hsum : ∑ v : Fin m, P.w v = (m : ℝ) * P.w u := by
      have ht : ∀ v : Fin m, P.w v = P.w u := fun v => hunif v u
      simp_rw [ht, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [P.hw_sum] at hsum
    field_simp [hm_pos.ne']; linarith
  have hmSub0 : mSubMatFormR (adjMat P.adj) P.q₀ P.w = 0 := by
    have hz := P.hzero
    rw [normUsqShiftR_eq_normUsqShiftMat,
      normUsqShiftMat_eq_mSubMatFormR_add_sq (by rw [Fintype.card_fin]; exact hm2)] at hz
    rw [Fintype.card_fin] at hz
    have hsum_r : ∑ u : Fin m, P.r u = (m : ℝ) * P.t - P.q₀ * ∑ u : Fin m, matVec (adjMat P.adj) P.w u := by
      simp_rw [P.hr_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    have ht_eq : P.t = P.q₀ * (∑ u : Fin m, matVec (adjMat P.adj) P.w u) / ((m : ℝ) - 1) := by
      rw [eq_div_iff hm1_pos.ne']; linarith [P.hr_sum]
    rw [ht_eq, sub_self, zero_pow (by decide), mul_zero, add_zero] at hz
    exact hz
  have hmv : ∀ u : Fin m, matVec (adjMat P.adj) P.w u = (r : ℝ) / (m : ℝ) := fun u => by
    unfold matVec; simp_rw [hw_const, ← Finset.sum_mul, hreg u]; ring
  unfold mSubMatFormR at hmSub0
  rw [Fintype.card_fin, P.hw_sum, one_pow] at hmSub0
  simp_rw [hmv, hw_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hmSub0
  have hfact : P.q₀ ^ 2 * ((m : ℝ) * ((r : ℝ) / (m : ℝ)) ^ 2 - ((m : ℝ) * ((r : ℝ) / (m : ℝ))) ^ 2 / ((m : ℝ) - 1)) +
      (1 - (m : ℝ) * (1 / (m : ℝ)) ^ 2) =
      (((m : ℝ) - 1) / (m : ℝ)) * (1 - (P.q₀ * (r : ℝ) / ((m : ℝ) - 1)) ^ 2) := by
    field_simp [hm_pos.ne', hm1_pos.ne']; ring
  rw [hfact] at hmSub0
  have hpref : 0 < ((m : ℝ) - 1) / (m : ℝ) := div_pos hm1_pos hm_pos
  have h1 : (P.q₀ * (r : ℝ) / ((m : ℝ) - 1)) ^ 2 = 1 := by nlinarith
  have hq₀_nn : 0 ≤ P.q₀ := by linarith [P.hq₀_ge]
  have hlt1 : P.q₀ * (r : ℝ) / ((m : ℝ) - 1) < 1 := by
    rw [div_lt_one hm1_pos]
    exact (lt_div_iff₀ hr_pos).mp hlt
  have hnn1 : 0 ≤ P.q₀ * (r : ℝ) / ((m : ℝ) - 1) := div_nonneg (mul_nonneg hq₀_nn hr_pos.le) hm1_pos.le
  nlinarith

/-- **Corollary D4a (No Uniform-Weight Critical Obstruction at `q = 3, m = 3r, r ≥ 6`):**
    On any `r`-out-regular `PurePSDCriticalObstruction 3 (3 * r)` (`r ≥ 6`), the critical
    threshold satisfies `P.q₀ < 3 * (1 - 1 / m)` STRICTLY, and `P.w` MUST be non-uniform! -/
theorem PurePSDCriticalObstruction.q0_lt_and_nonuniform_of_outRegular_3r {m r : ℕ}
    (hm : m = 3 * r) (hr : 6 ≤ r) (P : PurePSDCriticalObstruction 3 m)
    (hreg : let _ := P.decAdj; ∀ u : Fin m, ∑ v : Fin m, adjMat P.adj u v = (r : ℝ)) :
    P.q₀ < 3 * (1 - 1 / (m : ℝ)) ∧ ∃ u v : Fin m, P.w u ≠ P.w v := by
  let _ := P.decAdj
  dsimp only at hreg
  have hm2 : 2 ≤ m := by omega
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hm_eq : (m : ℝ) = 3 * (r : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (18 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 18 ≤ m)
    linarith
  have hq_le := P.degreeVariance_and_outRegular_q0_le.2.2 r (by omega) hreg
  have hthresh : ((m : ℝ) - 1) / (r : ℝ) = 3 * (1 - 1 / (m : ℝ)) := by
    field_simp [hm_pos.ne', hr_pos.ne']; linarith
  have hlt : P.q₀ < ((m : ℝ) - 1) / (r : ℝ) := by
    refine lt_of_le_of_ne hq_le ?_
    intro heq
    let A : Matrix (Fin m) (Fin m) ℝ := Matrix.of (adjMat P.adj)
    have hA01 : ∀ i j, A i j = 0 ∨ A i j = 1 := fun i j => by
      simp only [A, Matrix.of_apply, adjMat]; split_ifs <;> simp
    have htr3 : (A ^ 3).trace = 0 := isQFree_trace_pow_eq_zero P.hfree (by decide) (le_refl 3)
    have hM_psd : ∀ x : Fin m → ℝ,
        let q0 : ℝ := 3 * (1 - 1 / (m : ℝ))
        0 ≤ q0 ^ 2 * ((∑ i, (∑ j, A i j * x j) ^ 2) - (∑ i, ∑ j, A i j * x j) ^ 2 / ((m : ℝ) - 1)) +
          (∑ i, x i) ^ 2 - ∑ i, (x i) ^ 2 := by
      intro x; dsimp only; rw [← hthresh, ← heq]
      let s0 : ℝ := P.q₀ * (∑ i, matVec (adjMat P.adj) x i) / ((m : ℝ) - 1)
      have h := P.hPSD x s0
      rw [normUsqShiftR_eq_normUsqShiftMat,
        normUsqShiftMat_eq_mSubMatFormR_add_sq (by rw [Fintype.card_fin]; exact hm2)] at h
      rw [Fintype.card_fin] at h
      have h0 : s0 - P.q₀ * (∑ i, matVec (adjMat P.adj) x i) / ((m : ℝ) - 1) = 0 := sub_self _
      rw [h0, zero_pow (by decide), mul_zero, add_zero] at h
      unfold mSubMatFormR at h; rw [Fintype.card_fin] at h
      simpa [A, matVec, sub_eq_add_neg, add_assoc] using h
    have hsub_psd : ∀ (v : Fin m) (y : Fin m → ℝ), y v = 0 →
        0 ≤ 9 * ((∑ i, (∑ j, A i j * y j) ^ 2) - (∑ i, ∑ j, A i j * y j) ^ 2 / ((m : ℝ) - 1)) +
          (∑ i, y i) ^ 2 - ∑ i, (y i) ^ 2 := by
      intro v y hyv
      have h := P.proper_submatrix_PSD v y hyv
      unfold mSubMatFormR at h; rw [Fintype.card_fin] at h
      norm_num at h
      simpa [A, matVec, sub_eq_add_neg, add_assoc] using h
    exact EllipsoidSpectral.no_outRegular_3r_spectral_of_r_ge_6 hm hr A hA01 hreg htr3 hM_psd hsub_psd
  exact ⟨by rwa [← hthresh], P.exists_nonuniform_of_q0_lt_outRegular (by omega) hreg hlt⟩

/-- **Corollary D4b (No Uniform-Weight Critical Obstruction at `q = 4, m = 4r, r ≥ 8`, `BCW(4)` Regime):**
    On any `r`-out-regular `PurePSDCriticalObstruction 4 (4 * r)` (`r ≥ 8`), the critical
    threshold satisfies `P.q₀ < 4 * (1 - 1 / m)` STRICTLY, and `P.w` MUST be non-uniform! -/
theorem PurePSDCriticalObstruction.q0_lt_and_nonuniform_of_outRegular_4r {m r : ℕ}
    (hm : m = 4 * r) (hr : 8 ≤ r) (P : PurePSDCriticalObstruction 4 m)
    (hreg : let _ := P.decAdj; ∀ u : Fin m, ∑ v : Fin m, adjMat P.adj u v = (r : ℝ)) :
    P.q₀ < 4 * (1 - 1 / (m : ℝ)) ∧ ∃ u v : Fin m, P.w u ≠ P.w v := by
  let _ := P.decAdj
  dsimp only at hreg
  have hm2 : 2 ≤ m := by omega
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hm_eq : (m : ℝ) = 4 * (r : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (32 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 32 ≤ m)
    linarith
  have hq_le := P.degreeVariance_and_outRegular_q0_le.2.2 r (by omega) hreg
  have hthresh : ((m : ℝ) - 1) / (r : ℝ) = 4 * (1 - 1 / (m : ℝ)) := by
    field_simp [hm_pos.ne', hr_pos.ne']; linarith
  have hlt : P.q₀ < ((m : ℝ) - 1) / (r : ℝ) := by
    refine lt_of_le_of_ne hq_le ?_
    intro heq
    let A : Matrix (Fin m) (Fin m) ℝ := Matrix.of (adjMat P.adj)
    have hA01 : ∀ i j, A i j = 0 ∨ A i j = 1 := fun i j => by
      simp only [A, Matrix.of_apply, adjMat]; split_ifs <;> simp
    have htr4 : (A ^ 4).trace = 0 := isQFree_trace_pow_eq_zero P.hfree (by decide) (le_refl 4)
    have hM_psd : ∀ x : Fin m → ℝ,
        let q0 : ℝ := 4 * (1 - 1 / (m : ℝ))
        0 ≤ q0 ^ 2 * ((∑ i, (∑ j, A i j * x j) ^ 2) - (∑ i, ∑ j, A i j * x j) ^ 2 / ((m : ℝ) - 1)) +
          (∑ i, x i) ^ 2 - ∑ i, (x i) ^ 2 := by
      intro x; dsimp only; rw [← hthresh, ← heq]
      let s0 : ℝ := P.q₀ * (∑ i, matVec (adjMat P.adj) x i) / ((m : ℝ) - 1)
      have h := P.hPSD x s0
      rw [normUsqShiftR_eq_normUsqShiftMat,
        normUsqShiftMat_eq_mSubMatFormR_add_sq (by rw [Fintype.card_fin]; exact hm2)] at h
      rw [Fintype.card_fin] at h
      have h0 : s0 - P.q₀ * (∑ i, matVec (adjMat P.adj) x i) / ((m : ℝ) - 1) = 0 := sub_self _
      rw [h0, zero_pow (by decide), mul_zero, add_zero] at h
      unfold mSubMatFormR at h; rw [Fintype.card_fin] at h
      simpa [A, matVec, sub_eq_add_neg, add_assoc] using h
    have hsub_psd : ∀ (v : Fin m) (y : Fin m → ℝ), y v = 0 →
        0 ≤ 16 * ((∑ i, (∑ j, A i j * y j) ^ 2) - (∑ i, ∑ j, A i j * y j) ^ 2 / ((m : ℝ) - 1)) +
          (∑ i, y i) ^ 2 - ∑ i, (y i) ^ 2 := by
      intro v y hyv
      have h := P.proper_submatrix_PSD v y hyv
      unfold mSubMatFormR at h; rw [Fintype.card_fin] at h
      norm_num at h
      simpa [A, matVec, sub_eq_add_neg, add_assoc] using h
    exact EllipsoidSpectral.no_outRegular_4r_spectral_of_r_ge_8 hm hr A hA01 hreg htr4 hM_psd hsub_psd
  exact ⟨by rwa [← hthresh], P.exists_nonuniform_of_q0_lt_outRegular (by omega) hreg hlt⟩

private lemma bernstein_case1_negB (q₀ t : ℝ)
    (hq1 : (11 / 5 : ℝ) ≤ q₀) (hq2 : q₀ ≤ 5 / 2)
    (ht1 : (79 / 100 : ℝ) ≤ t) (ht2 : t ≤ 1) :
    0 ≤ -(-18 * q₀ ^ 4 * t ^ 2 + 72 * q₀ ^ 3 * t ^ 2 + 18 * q₀ ^ 3 * t -
      72 * q₀ ^ 2 * t ^ 2 - 34 * q₀ ^ 2 * t - 9 * q₀ ^ 2 + 9 * q₀ * t - 9) := by
  let a : ℝ := (q₀ - 11 / 5) / (3 / 10)
  let c : ℝ := (t - 79 / 100) / (21 / 100)
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have hb : 0 ≤ 1 - a := by dsimp [a]; linarith
  have hc : 0 ≤ c := by dsimp [c]; linarith
  have hd : 0 ≤ 1 - c := by dsimp [c]; linarith
  have hq : q₀ = (11 / 5 : ℝ) * (1 - a) + (5 / 2 : ℝ) * a := by dsimp [a]; ring
  have ht : t = (79 / 100 : ℝ) * (1 - c) + c := by dsimp [c]; ring
  rw [hq, ht]
  have hid :
      -(-18 * (11 / 5 * (1 - a) + 5 / 2 * a) ^ 4 * (79 / 100 * (1 - c) + c) ^ 2 +
        72 * (11 / 5 * (1 - a) + 5 / 2 * a) ^ 3 * (79 / 100 * (1 - c) + c) ^ 2 +
        18 * (11 / 5 * (1 - a) + 5 / 2 * a) ^ 3 * (79 / 100 * (1 - c) + c) -
        72 * (11 / 5 * (1 - a) + 5 / 2 * a) ^ 2 * (79 / 100 * (1 - c) + c) ^ 2 -
        34 * (11 / 5 * (1 - a) + 5 / 2 * a) ^ 2 * (79 / 100 * (1 - c) + c) -
        9 * (11 / 5 * (1 - a) + 5 / 2 * a) ^ 2 +
        9 * (11 / 5 * (1 - a) + 5 / 2 * a) * (79 / 100 * (1 - c) + c) - 9) =
      (55252199 / 3125000 : ℝ) * (1 - a) ^ 4 * (1 - c) ^ 2 +
      (1666739 / 62500 : ℝ) * (1 - a) ^ 4 * c * (1 - c) +
      (5713 / 625 : ℝ) * (1 - a) ^ 4 * c ^ 2 +
      (38187769 / 625000 : ℝ) * a * (1 - a) ^ 3 * (1 - c) ^ 2 +
      (2090069 / 25000 : ℝ) * a * (1 - a) ^ 3 * c * (1 - c) +
      (1181 / 50 : ℝ) * a * (1 - a) ^ 3 * c ^ 2 +
      (19677777 / 250000 : ℝ) * a ^ 2 * (1 - a) ^ 2 * (1 - c) ^ 2 +
      (478779 / 5000 : ℝ) * a ^ 2 * (1 - a) ^ 2 * c * (1 - c) +
      (399 / 20 : ℝ) * a ^ 2 * (1 - a) ^ 2 * c ^ 2 +
      (459157 / 10000 : ℝ) * a ^ 3 * (1 - a) * (1 - c) ^ 2 +
      (100381 / 2000 : ℝ) * a ^ 3 * (1 - a) * c * (1 - c) +
      (149 / 20 : ℝ) * a ^ 3 * (1 - a) * c ^ 2 +
      (34289 / 3200 : ℝ) * a ^ 4 * (1 - c) ^ 2 +
      (58 / 5 : ℝ) * a ^ 4 * c * (1 - c) +
      (17 / 8 : ℝ) * a ^ 4 * c ^ 2 := by ring
  rw [hid]; positivity

private lemma bernstein_case1_Plin (q₀ t : ℝ)
    (hq1 : (11 / 5 : ℝ) ≤ q₀) (hq2 : q₀ ≤ 5 / 2)
    (ht1 : (79 / 100 : ℝ) ≤ t) (ht2 : t ≤ 1) :
    1 ≤ q₀ * (q₀ ^ 2 * t ^ 2 * (9 * q₀ ^ 2 * t ^ 2 - 36 * q₀ * t ^ 2 - 18 * q₀ * t +
        36 * t ^ 2 + 34 * t + 10)) +
      (-18 * q₀ ^ 4 * t ^ 2 + 72 * q₀ ^ 3 * t ^ 2 + 18 * q₀ ^ 3 * t -
        72 * q₀ ^ 2 * t ^ 2 - 34 * q₀ ^ 2 * t - 9 * q₀ ^ 2 + 9 * q₀ * t - 9) *
      (q₀ * t ^ 2 - q₀ + t) := by
  let a : ℝ := (q₀ - 11 / 5) / (3 / 10)
  let c : ℝ := (t - 79 / 100) / (21 / 100)
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have hb : 0 ≤ 1 - a := by dsimp [a]; linarith
  have hc : 0 ≤ c := by dsimp [c]; linarith
  have hd : 0 ≤ 1 - c := by dsimp [c]; linarith
  have hq : q₀ = (11 / 5 : ℝ) * (1 - a) + (5 / 2 : ℝ) * a := by dsimp [a]; ring
  have ht : t = (79 / 100 : ℝ) * (1 - c) + c := by dsimp [c]; ring
  suffices h : 0 ≤ (q₀ * (q₀ ^ 2 * t ^ 2 * (9 * q₀ ^ 2 * t ^ 2 - 36 * q₀ * t ^ 2 - 18 * q₀ * t +
        36 * t ^ 2 + 34 * t + 10)) +
      (-18 * q₀ ^ 4 * t ^ 2 + 72 * q₀ ^ 3 * t ^ 2 + 18 * q₀ ^ 3 * t -
        72 * q₀ ^ 2 * t ^ 2 - 34 * q₀ ^ 2 * t - 9 * q₀ ^ 2 + 9 * q₀ * t - 9) *
      (q₀ * t ^ 2 - q₀ + t)) - 1 by linarith only [h]
  rw [hq, ht]
  have hid :
      ((11 / 5 * (1 - a) + 5 / 2 * a) * ((11 / 5 * (1 - a) + 5 / 2 * a) ^ 2 * (79 / 100 * (1 - c) + c) ^ 2 *
        (9 * (11 / 5 * (1 - a) + 5 / 2 * a) ^ 2 * (79 / 100 * (1 - c) + c) ^ 2 -
         36 * (11 / 5 * (1 - a) + 5 / 2 * a) * (79 / 100 * (1 - c) + c) ^ 2 -
         18 * (11 / 5 * (1 - a) + 5 / 2 * a) * (79 / 100 * (1 - c) + c) +
         36 * (79 / 100 * (1 - c) + c) ^ 2 + 34 * (79 / 100 * (1 - c) + c) + 10)) +
      (-18 * (11 / 5 * (1 - a) + 5 / 2 * a) ^ 4 * (79 / 100 * (1 - c) + c) ^ 2 +
        72 * (11 / 5 * (1 - a) + 5 / 2 * a) ^ 3 * (79 / 100 * (1 - c) + c) ^ 2 +
        18 * (11 / 5 * (1 - a) + 5 / 2 * a) ^ 3 * (79 / 100 * (1 - c) + c) -
        72 * (11 / 5 * (1 - a) + 5 / 2 * a) ^ 2 * (79 / 100 * (1 - c) + c) ^ 2 -
        34 * (11 / 5 * (1 - a) + 5 / 2 * a) ^ 2 * (79 / 100 * (1 - c) + c) -
        9 * (11 / 5 * (1 - a) + 5 / 2 * a) ^ 2 +
        9 * (11 / 5 * (1 - a) + 5 / 2 * a) * (79 / 100 * (1 - c) + c) - 9) *
      ((11 / 5 * (1 - a) + 5 / 2 * a) * (79 / 100 * (1 - c) + c) ^ 2 -
        (11 / 5 * (1 - a) + 5 / 2 * a) + (79 / 100 * (1 - c) + c))) - 1 =
      (11938044426201 / 312500000000 : ℝ) * (1 - a) ^ 5 * (1 - c) ^ 4 +
      (466684133541 / 3125000000 : ℝ) * (1 - a) ^ 5 * c * (1 - c) ^ 3 +
      (1752849981 / 7812500 : ℝ) * (1 - a) ^ 5 * c ^ 2 * (1 - c) ^ 2 +
      (2402793 / 15625 : ℝ) * (1 - a) ^ 5 * c ^ 3 * (1 - c) +
      (126699 / 3125 : ℝ) * (1 - a) ^ 5 * c ^ 4 +
      (23068272045867 / 125000000000 : ℝ) * a * (1 - a) ^ 4 * (1 - c) ^ 4 +
      (223335598797 / 312500000 : ℝ) * a * (1 - a) ^ 4 * c * (1 - c) ^ 3 +
      (532626021 / 500000 : ℝ) * a * (1 - a) ^ 4 * c ^ 2 * (1 - c) ^ 2 +
      (45348987 / 62500 : ℝ) * a * (1 - a) ^ 4 * c ^ 3 * (1 - c) +
      (118998 / 625 : ℝ) * a * (1 - a) ^ 4 * c ^ 4 +
      (8772053824353 / 25000000000 : ℝ) * a ^ 2 * (1 - a) ^ 3 * (1 - c) ^ 4 +
      (670192126923 / 500000000 : ℝ) * a ^ 2 * (1 - a) ^ 3 * c * (1 - c) ^ 3 +
      (154108251 / 78125 : ℝ) * a ^ 2 * (1 - a) ^ 3 * c ^ 2 * (1 - c) ^ 2 +
      (66406803 / 50000 : ℝ) * a ^ 2 * (1 - a) ^ 3 * c ^ 3 * (1 - c) +
      (6897 / 20 : ℝ) * a ^ 2 * (1 - a) ^ 3 * c ^ 4 +
      (655470782829 / 2000000000 : ℝ) * a ^ 3 * (1 - a) ^ 2 * (1 - c) ^ 4 +
      (122748300597 / 100000000 : ℝ) * a ^ 3 * (1 - a) ^ 2 * c * (1 - c) ^ 3 +
      (3540423861 / 2000000 : ℝ) * a ^ 3 * (1 - a) ^ 2 * c ^ 2 * (1 - c) ^ 2 +
      (2335257 / 2000 : ℝ) * a ^ 3 * (1 - a) ^ 2 * c ^ 3 * (1 - c) +
      (5937 / 20 : ℝ) * a ^ 3 * (1 - a) ^ 2 * c ^ 4 +
      (48080462613 / 320000000 : ℝ) * a ^ 4 * (1 - a) * (1 - c) ^ 4 +
      (4374865269 / 8000000 : ℝ) * a ^ 4 * (1 - a) * c * (1 - c) ^ 3 +
      (61073721 / 80000 : ℝ) * a ^ 4 * (1 - a) * c ^ 2 * (1 - c) ^ 2 +
      (38823 / 80 : ℝ) * a ^ 4 * (1 - a) * c ^ 3 * (1 - c) +
      (9459 / 80 : ℝ) * a ^ 4 * (1 - a) * c ^ 4 +
      (693057351 / 25600000 : ℝ) * a ^ 5 * (1 - c) ^ 4 +
      (7560399 / 80000 : ℝ) * a ^ 5 * c * (1 - c) ^ 3 +
      (400113 / 3200 : ℝ) * a ^ 5 * c ^ 2 * (1 - c) ^ 2 +
      (29631 / 400 : ℝ) * a ^ 5 * c ^ 3 * (1 - c) +
      (525 / 32 : ℝ) * a ^ 5 * c ^ 4 := by ring
  rw [hid]; positivity

private lemma bernstein_case2_disc (q₀ t : ℝ)
    (hq1 : (5 / 2 : ℝ) ≤ q₀) (hq2 : q₀ ≤ 53 / 20)
    (ht1 : (4 / 5 : ℝ) ≤ t) (ht2 : t ≤ 1) :
    1 ≤ 4 * (9 * q₀ ^ 2 * (q₀ - 2) ^ 2) *
        (q₀ ^ 2 * t ^ 2 * (9 * q₀ ^ 2 * t ^ 2 - 36 * q₀ * t ^ 2 - 18 * q₀ * t +
          36 * t ^ 2 + 34 * t + 10)) -
      (-18 * q₀ ^ 4 * t ^ 2 + 72 * q₀ ^ 3 * t ^ 2 + 18 * q₀ ^ 3 * t -
        72 * q₀ ^ 2 * t ^ 2 - 34 * q₀ ^ 2 * t - 9 * q₀ ^ 2 + 9 * q₀ * t - 9) ^ 2 := by
  let a : ℝ := (q₀ - 5 / 2) / (3 / 20)
  let c : ℝ := (t - 4 / 5) / (1 / 5)
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have hb : 0 ≤ 1 - a := by dsimp [a]; linarith
  have hc : 0 ≤ c := by dsimp [c]; linarith
  have hd : 0 ≤ 1 - c := by dsimp [c]; linarith
  have hq : q₀ = (5 / 2 : ℝ) * (1 - a) + (53 / 20 : ℝ) * a := by dsimp [a]; ring
  have ht : t = (4 / 5 : ℝ) * (1 - c) + c := by dsimp [c]; ring
  suffices h : 0 ≤ (4 * (9 * q₀ ^ 2 * (q₀ - 2) ^ 2) *
        (q₀ ^ 2 * t ^ 2 * (9 * q₀ ^ 2 * t ^ 2 - 36 * q₀ * t ^ 2 - 18 * q₀ * t +
          36 * t ^ 2 + 34 * t + 10)) -
      (-18 * q₀ ^ 4 * t ^ 2 + 72 * q₀ ^ 3 * t ^ 2 + 18 * q₀ ^ 3 * t -
        72 * q₀ ^ 2 * t ^ 2 - 34 * q₀ ^ 2 * t - 9 * q₀ ^ 2 + 9 * q₀ * t - 9) ^ 2) - 1 by
    linarith only [h]
  rw [hq, ht]
  have hid :
      (4 * (9 * (5 / 2 * (1 - a) + 53 / 20 * a) ^ 2 * ((5 / 2 * (1 - a) + 53 / 20 * a) - 2) ^ 2) *
        ((5 / 2 * (1 - a) + 53 / 20 * a) ^ 2 * (4 / 5 * (1 - c) + c) ^ 2 *
          (9 * (5 / 2 * (1 - a) + 53 / 20 * a) ^ 2 * (4 / 5 * (1 - c) + c) ^ 2 -
           36 * (5 / 2 * (1 - a) + 53 / 20 * a) * (4 / 5 * (1 - c) + c) ^ 2 -
           18 * (5 / 2 * (1 - a) + 53 / 20 * a) * (4 / 5 * (1 - c) + c) +
           36 * (4 / 5 * (1 - c) + c) ^ 2 + 34 * (4 / 5 * (1 - c) + c) + 10)) -
      (-18 * (5 / 2 * (1 - a) + 53 / 20 * a) ^ 4 * (4 / 5 * (1 - c) + c) ^ 2 +
        72 * (5 / 2 * (1 - a) + 53 / 20 * a) ^ 3 * (4 / 5 * (1 - c) + c) ^ 2 +
        18 * (5 / 2 * (1 - a) + 53 / 20 * a) ^ 3 * (4 / 5 * (1 - c) + c) -
        72 * (5 / 2 * (1 - a) + 53 / 20 * a) ^ 2 * (4 / 5 * (1 - c) + c) ^ 2 -
        34 * (5 / 2 * (1 - a) + 53 / 20 * a) ^ 2 * (4 / 5 * (1 - c) + c) -
        9 * (5 / 2 * (1 - a) + 53 / 20 * a) ^ 2 +
        9 * (5 / 2 * (1 - a) + 53 / 20 * a) * (4 / 5 * (1 - c) + c) - 9) ^ 2) - 1 =
      (7807 / 16 : ℝ) * (1 - a) ^ 6 * (1 - c) ^ 3 +
      (25879 / 16 : ℝ) * (1 - a) ^ 6 * c * (1 - c) ^ 2 +
      (24853 / 16 : ℝ) * (1 - a) ^ 6 * c ^ 2 * (1 - c) +
      (6943 / 16 : ℝ) * (1 - a) ^ 6 * c ^ 3 +
      (79128 / 25 : ℝ) * a * (1 - a) ^ 5 * (1 - c) ^ 3 +
      (4066113 / 400 : ℝ) * a * (1 - a) ^ 5 * c * (1 - c) ^ 2 +
      (235686 / 25 : ℝ) * a * (1 - a) ^ 5 * c ^ 2 * (1 - c) +
      (99837 / 40 : ℝ) * a * (1 - a) ^ 5 * c ^ 3 +
      (168248607 / 20000 : ℝ) * a ^ 2 * (1 - a) ^ 4 * (1 - c) ^ 3 +
      (523342179 / 20000 : ℝ) * a ^ 2 * (1 - a) ^ 4 * c * (1 - c) ^ 2 +
      (93221343 / 4000 : ℝ) * a ^ 2 * (1 - a) ^ 4 * c ^ 2 * (1 - c) +
      (4595307 / 800 : ℝ) * a ^ 2 * (1 - a) ^ 4 * c ^ 3 +
      (5864251369 / 500000 : ℝ) * a ^ 3 * (1 - a) ^ 3 * (1 - c) ^ 3 +
      (3525888071 / 100000 : ℝ) * a ^ 3 * (1 - a) ^ 3 * c * (1 - c) ^ 2 +
      (119545199 / 4000 : ℝ) * a ^ 3 * (1 - a) ^ 3 * c ^ 2 * (1 - c) +
      (1329217 / 200 : ℝ) * a ^ 3 * (1 - a) ^ 3 * c ^ 3 +
      (180804339891 / 20000000 : ℝ) * a ^ 4 * (1 - a) ^ 2 * (1 - c) ^ 3 +
      (104620554507 / 4000000 : ℝ) * a ^ 4 * (1 - a) ^ 2 * c * (1 - c) ^ 2 +
      (3326358297 / 160000 : ℝ) * a ^ 4 * (1 - a) ^ 2 * c ^ 2 * (1 - c) +
      (627049431 / 160000 : ℝ) * a ^ 4 * (1 - a) ^ 2 * c ^ 3 +
      (182327349561 / 50000000 : ℝ) * a ^ 5 * (1 - a) * (1 - c) ^ 3 +
      (201596870169 / 20000000 : ℝ) * a ^ 5 * (1 - a) * c * (1 - c) ^ 2 +
      (14648171409 / 2000000 : ℝ) * a ^ 5 * (1 - a) * c ^ 2 * (1 - c) +
      (400080423 / 400000 : ℝ) * a ^ 5 * (1 - a) * c ^ 3 +
      (11991655703 / 20000000 : ℝ) * a ^ 6 * (1 - c) ^ 3 +
      (78215714669 / 50000000 : ℝ) * a ^ 6 * c * (1 - c) ^ 2 +
      (19788586379 / 20000000 : ℝ) * a ^ 6 * c ^ 2 * (1 - c) +
      (180310333 / 4000000 : ℝ) * a ^ 6 * c ^ 3 := by ring
  rw [hid]; positivity

private lemma q0_53_20_poly_contradiction (q₀ t R₂ : ℝ)
    (hq_lo : (11 / 5 : ℝ) < q₀) (hq_hi : q₀ ≤ 53 / 20)
    (ht_pos : 0 < t) (ht_le1 : t ≤ 1)
    (hR₂_pos : 0 < R₂) (hR₂_lt : R₂ < t ^ 2 - 1 + t / q₀)
    (hmain :
      9 * (((t + 2 - q₀) / q₀ + (1 - 2 / q₀) * (1 - t ^ 2 + R₂))) ^ 2 <
        (-t ^ 2 + 2 * t * (t ^ 2 - R₂)) / q₀ ^ 2 +
        (9 / q₀ ^ 2) * (1 - t / q₀ + 1 / q₀ ^ 2) * R₂) :
    False := by
  have hq0_pos : 0 < q₀ := by linarith
  generalize hA : 9 * q₀ ^ 2 * (q₀ - 2) ^ 2 = A
  generalize hB : -18 * q₀ ^ 4 * t ^ 2 + 72 * q₀ ^ 3 * t ^ 2 + 18 * q₀ ^ 3 * t -
      72 * q₀ ^ 2 * t ^ 2 - 34 * q₀ ^ 2 * t - 9 * q₀ ^ 2 + 9 * q₀ * t - 9 = B
  generalize hC : q₀ ^ 2 * t ^ 2 * (9 * q₀ ^ 2 * t ^ 2 - 36 * q₀ * t ^ 2 - 18 * q₀ * t +
      36 * t ^ 2 + 34 * t + 10) = C
  have hP_neg : A * R₂ ^ 2 + B * R₂ + C < 0 := by
    have hmul := mul_lt_mul_of_pos_right hmain (pow_pos hq0_pos 4)
    have hident : (9 * (((t + 2 - q₀) / q₀ + (1 - 2 / q₀) * (1 - t ^ 2 + R₂))) ^ 2 -
        ((-t ^ 2 + 2 * t * (t ^ 2 - R₂)) / q₀ ^ 2 +
          (9 / q₀ ^ 2) * (1 - t / q₀ + 1 / q₀ ^ 2) * R₂)) * q₀ ^ 4 =
        A * R₂ ^ 2 + B * R₂ + C := by
      rw [← hA, ← hB, ← hC]; field_simp [hq0_pos.ne']; ring
    linarith only [hmul, hident]
  have hpinch : 1 < t ^ 2 + t / q₀ := by linarith only [hR₂_pos, hR₂_lt]
  by_cases hcase : q₀ ≤ 5 / 2
  · have ht_lo : (79 / 100 : ℝ) ≤ t := by
      by_contra hlt; push Not at hlt
      have hdiv : t / q₀ ≤ t / (11 / 5) := div_le_div_of_nonneg_left ht_pos.le (by norm_num) hq_lo.le
      nlinarith only [ht_pos, hlt, hdiv, hpinch]
    have hB_le : B ≤ 0 := by
      have h := bernstein_case1_negB q₀ t hq_lo.le hcase ht_lo ht_le1
      rw [hB] at h; linarith only [h]
    have hPlin_ge : 1 ≤ q₀ * C + B * (q₀ * t ^ 2 - q₀ + t) := by
      have h := bernstein_case1_Plin q₀ t hq_lo.le hcase ht_lo ht_le1
      rw [hB, hC] at h; exact h
    have hqR : q₀ * (C + B * (t ^ 2 - 1 + t / q₀)) = q₀ * C + B * (q₀ * t ^ 2 - q₀ + t) := by
      field_simp [hq0_pos.ne']
    have hCB_pos : 0 < C + B * (t ^ 2 - 1 + t / q₀) := by
      nlinarith only [hq0_pos, hPlin_ge, hqR]
    have hA_nn : 0 ≤ A := by rw [← hA]; positivity
    have hAR2 : 0 ≤ A * R₂ ^ 2 := mul_nonneg hA_nn (sq_nonneg R₂)
    have hBR : B * (t ^ 2 - 1 + t / q₀) ≤ B * R₂ := mul_le_mul_of_nonpos_left hR₂_lt.le hB_le
    linarith only [hP_neg, hCB_pos, hAR2, hBR]
  · push Not at hcase
    have ht_lo : (4 / 5 : ℝ) ≤ t := by
      by_contra hlt; push Not at hlt
      have hdiv : t / q₀ ≤ t / (5 / 2) := div_le_div_of_nonneg_left ht_pos.le (by norm_num) hcase.le
      nlinarith only [ht_pos, hlt, hdiv, hpinch]
    have hDisc_ge : 1 ≤ 4 * A * C - B ^ 2 := by
      have h := bernstein_case2_disc q₀ t hcase.le hq_hi ht_lo ht_le1
      rw [hA, hB, hC] at h; exact h
    have hA_pos : 0 < A := by
      rw [← hA]
      have hq2 : 0 < q₀ - 2 := by linarith only [hcase]
      positivity
    have hsq : 4 * A * (A * R₂ ^ 2 + B * R₂ + C) = (2 * A * R₂ + B) ^ 2 + (4 * A * C - B ^ 2) := by ring
    have hmul_neg : 4 * A * (A * R₂ ^ 2 + B * R₂ + C) < 0 := mul_neg_of_pos_of_neg (by linarith only [hA_pos]) hP_neg
    linarith only [hsq, hmul_neg, hDisc_ge, sq_nonneg (2 * A * R₂ + B)]

private lemma q0_53_20_elim_alpha (q₀ t W₂ R₂ α Y : ℝ)
    (hq_lo : (11 / 5 : ℝ) < q₀) (hq_hi : q₀ ≤ 53 / 20)
    (ht_pos : 0 < t) (ht_le1 : t ≤ 1) (_ht_lo : 1 < t ^ 2 + t / q₀)
    (hW₂_pos : 0 < W₂) (hR₂_pos : 0 < R₂) (hR₂_eq : R₂ = t ^ 2 - 1 + W₂)
    (hR₂_lt : R₂ < t ^ 2 - 1 + t / q₀)
    (hturan : 1 - W₂ < q₀ * α)
    (hybar_ge : 3 * (t / q₀ - 1 + W₂ + 2 * α) ≤ Y)
    (hsq_rhs_lt : Y ^ 2 < (-t ^ 2 + 2 * q₀ * t * α) / q₀ ^ 2 +
      (9 / q₀ ^ 2) * (1 - t / q₀ + 1 / q₀ ^ 2) * R₂) :
    False := by
  have hq₀_pos : 0 < q₀ := by linarith
  set α₀ : ℝ := (1 - W₂) / q₀
  have hα_gt : α₀ < α := by dsimp [α₀]; rw [div_lt_iff₀ hq₀_pos]; linarith
  have ht_lo79 : (79 / 100 : ℝ) ≤ t := by
    by_contra hlt; push Not at hlt
    have hdiv : t / q₀ ≤ t / (11 / 5) := div_le_div_of_nonneg_left ht_pos.le (by norm_num) hq_lo.le
    nlinarith [hR₂_pos, hR₂_lt]
  set y₀ : ℝ := (t + 2 - q₀) / q₀ + (1 - 2 / q₀) * W₂
  have hy0_eq : y₀ = t / q₀ - 1 + W₂ + 2 * α₀ := by
    dsimp [y₀, α₀]; field_simp [hq₀_pos.ne']; ring
  have hy0_lb : (7 / 50 : ℝ) / q₀ < y₀ := by
    have h1 : (7 / 50 : ℝ) ≤ t + 2 - q₀ := by linarith
    have h2 : 0 < (1 - 2 / q₀) * W₂ := by
      have : 0 < 1 - 2 / q₀ := by
        have : 2 / q₀ < 1 := (div_lt_one hq₀_pos).mpr (by linarith)
        linarith
      exact mul_pos this hW₂_pos
    have h3 : (7 / 50 : ℝ) / q₀ ≤ (t + 2 - q₀) / q₀ := div_le_div_of_nonneg_right h1 hq₀_pos.le
    dsimp [y₀]; linarith
  have hy0_pos : 0 < y₀ := lt_trans (div_pos (by norm_num) hq₀_pos) hy0_lb
  have hy_pos : 0 < t / q₀ - 1 + W₂ + 2 * α := by linarith
  have hsq : (3 * (t / q₀ - 1 + W₂ + 2 * α)) ^ 2 ≤ Y ^ 2 := by nlinarith
  have hlhs_α : (3 * (t / q₀ - 1 + W₂ + 2 * α)) ^ 2 <
      (-t ^ 2 + 2 * q₀ * t * α) / q₀ ^ 2 +
      (9 / q₀ ^ 2) * (1 - t / q₀ + 1 / q₀ ^ 2) * R₂ := by linarith
  have hmono : 9 * y₀ ^ 2 - (-t ^ 2 + 2 * q₀ * t * α₀) / q₀ ^ 2 <
      (3 * (t / q₀ - 1 + W₂ + 2 * α)) ^ 2 - (-t ^ 2 + 2 * q₀ * t * α) / q₀ ^ 2 := by
    set δ : ℝ := α - α₀
    have hδ : 0 < δ := sub_pos.mpr hα_gt
    have hdiff : ((3 * (t / q₀ - 1 + W₂ + 2 * α)) ^ 2 - (-t ^ 2 + 2 * q₀ * t * α) / q₀ ^ 2) -
        (9 * y₀ ^ 2 - (-t ^ 2 + 2 * q₀ * t * α₀) / q₀ ^ 2) =
        δ * ((36 * y₀ - 2 * t / q₀) + 36 * δ) := by
      have hα_sub : α = α₀ + δ := by dsimp [δ]; ring
      rw [hα_sub]
      have hy_sub : t / q₀ - 1 + W₂ + 2 * (α₀ + δ) = y₀ + 2 * δ := by linarith
      rw [hy_sub]; field_simp [hq₀_pos.ne']; ring
    have hslope : 0 < 36 * y₀ - 2 * t / q₀ := by
      have h1 : 2 * t / q₀ ≤ 2 / q₀ := div_le_div_of_nonneg_right (by linarith) hq₀_pos.le
      have h2 : (36 * (7 / 50 : ℝ)) / q₀ < 36 * y₀ := by
        have := mul_lt_mul_of_pos_left hy0_lb (by norm_num : (0 : ℝ) < 36)
        linarith [mul_div_assoc (36 : ℝ) (7 / 50 : ℝ) q₀]
      have h3 : (2 : ℝ) / q₀ < (36 * (7 / 50 : ℝ)) / q₀ :=
        div_lt_div_of_pos_right (by norm_num) hq₀_pos
      linarith
    have hpos : 0 < δ * ((36 * y₀ - 2 * t / q₀) + 36 * δ) := mul_pos hδ (by linarith)
    linarith
  have hW2_sub : W₂ = 1 - t ^ 2 + R₂ := by linarith
  have h2α0 : 2 * q₀ * t * α₀ = 2 * t * (t ^ 2 - R₂) := by
    dsimp [α₀]; rw [hW2_sub]; field_simp [hq₀_pos.ne']; ring
  have hmain : 9 * (((t + 2 - q₀) / q₀ + (1 - 2 / q₀) * (1 - t ^ 2 + R₂))) ^ 2 <
      (-t ^ 2 + 2 * t * (t ^ 2 - R₂)) / q₀ ^ 2 +
      (9 / q₀ ^ 2) * (1 - t / q₀ + 1 / q₀ ^ 2) * R₂ := by
    have h1 : 9 * y₀ ^ 2 < (-t ^ 2 + 2 * q₀ * t * α₀) / q₀ ^ 2 +
        (9 / q₀ ^ 2) * (1 - t / q₀ + 1 / q₀ ^ 2) * R₂ := by linarith
    rw [h2α0] at h1
    simpa [y₀, hW2_sub] using h1
  exact q0_53_20_poly_contradiction q₀ t R₂ hq_lo hq_hi ht_pos ht_le1 hR₂_pos hR₂_lt hmain

private lemma PurePSDCriticalObstruction.q0_gt_53_20_at_q3_of_t_le_one {m : ℕ}
    (P : PurePSDCriticalObstruction 3 m) (ht_le1 : P.t ≤ 1) : (53 / 20 : ℝ) < P.q₀ := by
  let _ := P.decAdj
  classical
  by_contra hq_le; push Not at hq_le
  have hm4 : 4 ≤ m := by have := P.hm; omega
  have hq_lo : (11 / 5 : ℝ) < P.q₀ := P.q0_gt_eleven_fifths_at_q3
  have hq₀_pos : 0 < P.q₀ := by linarith
  have ht_pos : 0 < P.t := P.ht_pos
  obtain ⟨hw_lt, hr_lt, ht_lo, _⟩ := P.pointwise_ceilings_and_t_pinch
  obtain ⟨hturan, _, _, _⟩ := P.strict_asymmetry_and_conjE_violation_q3
  obtain ⟨hqid1, _, hqid3, hqid4, _⟩ := P.quad_arc_identities
  set W₂ : ℝ := ∑ u : Fin m, (P.w u) ^ 2
  set R₂ : ℝ := ∑ u : Fin m, (P.r u) ^ 2
  set α : ℝ := ∑ u : Fin m, P.w u * matVec (adjMat P.adj) P.w u
  have hR₂_eq : R₂ = P.t ^ 2 - 1 + W₂ := by dsimp [R₂, W₂]; linarith
  have hW₂_pos : 0 < W₂ := by
    have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
    exact Finset.sum_pos (fun u _ => sq_pos_of_pos (P.hw_pos u)) Finset.univ_nonempty
  have hR₂_pos : 0 < R₂ := by
    have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
    exact Finset.sum_pos (fun u _ => sq_pos_of_pos (P.hr_pos u)) Finset.univ_nonempty
  have hW₂_lt : W₂ < P.t / P.q₀ := by
    have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
    calc W₂ = ∑ u : Fin m, P.w u * P.w u := Finset.sum_congr rfl fun u _ => by ring
      _ < ∑ u : Fin m, P.w u * (P.t / P.q₀) :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun u _ =>
            mul_lt_mul_of_pos_left (hw_lt u) (P.hw_pos u)
      _ = P.t / P.q₀ := by rw [← Finset.sum_mul, P.hw_sum, one_mul]
  have hR₂_lt : R₂ < P.t ^ 2 - 1 + P.t / P.q₀ := by linarith
  -- Disjointness: `w_u + (Aw)_u + (Aᵀ w)_u + (N₂ w)_u ≤ 1` for every `u`.
  have hdisj4 : ∀ u : Fin m,
      P.w u + matVec (adjMat P.adj) P.w u + (∑ z : Fin m, adjMat P.adj z u * P.w z) +
        (∑ z ∈ OAI.SeymourSecondNeighborhood.secondNeighbors P.adj u, P.w z) ≤ 1 := by
    intro u
    have hpt : ∀ z : Fin m,
        ((if z = u then (1 : ℝ) else 0) + adjMat P.adj u z + adjMat P.adj z u +
          (if z ∈ OAI.SeymourSecondNeighborhood.secondNeighbors P.adj u then (1 : ℝ) else 0)) * P.w z ≤ P.w z := by
      intro z
      suffices h1 : (if z = u then (1 : ℝ) else 0) + adjMat P.adj u z + adjMat P.adj z u +
          (if z ∈ OAI.SeymourSecondNeighborhood.secondNeighbors P.adj u then (1 : ℝ) else 0) ≤ 1 by
        nlinarith [P.hw_pos z]
      unfold adjMat
      by_cases hzu : z = u
      · subst hzu
        have hirr : ¬ P.adj z z := isQFree_irrefl (by decide : 1 ≤ 3) P.hfree z
        have hnot2 : z ∉ OAI.SeymourSecondNeighborhood.secondNeighbors P.adj z := fun h =>
          (OAI.SeymourSecondNeighborhood.mem_secondNeighbors.mp h).1 rfl
        simp [hirr, hnot2]
      · by_cases huz : P.adj u z
        · have hnot_zu : ¬ P.adj z u := isQFree_asym (by decide : 2 ≤ 3) P.hfree huz
          have hnot2 : z ∉ OAI.SeymourSecondNeighborhood.secondNeighbors P.adj u := fun h =>
            (OAI.SeymourSecondNeighborhood.mem_secondNeighbors.mp h).2.1 huz
          simp [hzu, huz, hnot_zu, hnot2]
        · by_cases hzu_adj : P.adj z u
          · have hnot2 : z ∉ OAI.SeymourSecondNeighborhood.secondNeighbors P.adj u := fun h => by
              obtain ⟨_, _, k, huk, hkz⟩ := OAI.SeymourSecondNeighborhood.mem_secondNeighbors.mp h
              exact isQFree_no_tri (le_refl 3) P.hfree huk hkz hzu_adj
            simp [hzu, huz, hzu_adj, hnot2]
          · by_cases h2 : z ∈ OAI.SeymourSecondNeighborhood.secondNeighbors P.adj u <;>
              simp [hzu, huz, hzu_adj, h2]
    have hsum_le := Finset.sum_le_sum fun z (_ : z ∈ Finset.univ) => hpt z
    rw [P.hw_sum] at hsum_le
    have hlhs : ∑ z : Fin m,
        ((if z = u then (1 : ℝ) else 0) + adjMat P.adj u z + adjMat P.adj z u +
          (if z ∈ OAI.SeymourSecondNeighborhood.secondNeighbors P.adj u then (1 : ℝ) else 0)) * P.w z =
        P.w u + matVec (adjMat P.adj) P.w u + (∑ z : Fin m, adjMat P.adj z u * P.w z) +
          (∑ z ∈ OAI.SeymourSecondNeighborhood.secondNeighbors P.adj u, P.w z) := by
      simp_rw [add_mul, Finset.sum_add_distrib]
      have hself : ∑ z : Fin m, (if z = u then (1 : ℝ) else 0) * P.w z = P.w u := by
        rw [Finset.sum_eq_single u]
        · simp
        · intro z _ hzu; simp [hzu]
        · intro h; exact absurd (Finset.mem_univ u) h
      have hsec : ∑ z : Fin m,
          (if z ∈ OAI.SeymourSecondNeighborhood.secondNeighbors P.adj u then (1 : ℝ) else 0) * P.w z =
          ∑ z ∈ OAI.SeymourSecondNeighborhood.secondNeighbors P.adj u, P.w z := by
        have hite : ∀ z : Fin m,
            (if z ∈ OAI.SeymourSecondNeighborhood.secondNeighbors P.adj u then (1 : ℝ) else 0) * P.w z =
            if z ∈ OAI.SeymourSecondNeighborhood.secondNeighbors P.adj u then P.w z else 0 := fun z => by
          split_ifs <;> ring
        simp_rw [hite, ← Finset.sum_filter]
        congr 1; ext z; simp
      rw [hself, hsec]; rfl
    linarith
  -- Weighted sum: `wᵀ N₂ w ≤ 1 - W₂ - 2 α`.
  have hwN2_le : ∑ u : Fin m, P.w u * (∑ z ∈ OAI.SeymourSecondNeighborhood.secondNeighbors P.adj u, P.w z) ≤
      1 - W₂ - 2 * α := by
    have hsum := Finset.sum_le_sum fun u (_ : u ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (hdisj4 u) (P.hw_pos u).le
    rw [← Finset.sum_mul, P.hw_sum, one_mul] at hsum
    have hswap : ∑ u : Fin m, P.w u * (∑ z : Fin m, adjMat P.adj z u * P.w z) = α := by
      dsimp only [α, matVec]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun u _ => by ring
    have hexp : ∑ u : Fin m, P.w u * (P.w u + matVec (adjMat P.adj) P.w u +
        (∑ z : Fin m, adjMat P.adj z u * P.w z) +
        (∑ z ∈ OAI.SeymourSecondNeighborhood.secondNeighbors P.adj u, P.w z)) =
        W₂ + α + α + ∑ u : Fin m, P.w u * (∑ z ∈ OAI.SeymourSecondNeighborhood.secondNeighbors P.adj u, P.w z) := by
      have hpt : ∀ u, P.w u * (P.w u + matVec (adjMat P.adj) P.w u +
          (∑ z : Fin m, adjMat P.adj z u * P.w z) +
          (∑ z ∈ OAI.SeymourSecondNeighborhood.secondNeighbors P.adj u, P.w z)) =
          (P.w u) ^ 2 + P.w u * matVec (adjMat P.adj) P.w u +
          P.w u * (∑ z : Fin m, adjMat P.adj z u * P.w z) +
          P.w u * (∑ z ∈ OAI.SeymourSecondNeighborhood.secondNeighbors P.adj u, P.w z) := fun u => by ring
      simp_rw [hpt, Finset.sum_add_distrib, hswap]; rfl
    linarith
  -- Jensen on `y_v = max(3 t / q₀ - 3 (N₂ w)_v, 0)`.
  let y : Fin m → ℝ := fun v =>
    max ((3 / P.q₀) * P.t - 3 * ∑ z ∈ OAI.SeymourSecondNeighborhood.secondNeighbors P.adj v, P.w z) 0
  have hjensen : (∑ v : Fin m, P.w v * y v) ^ 2 ≤ ∑ v : Fin m, P.w v * (y v) ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
      (fun v => Real.sqrt (P.w v)) (fun v => Real.sqrt (P.w v) * y v)
    have h1 : ∀ v, Real.sqrt (P.w v) * (Real.sqrt (P.w v) * y v) = P.w v * y v := fun v => by
      rw [← mul_assoc, Real.mul_self_sqrt (P.hw_pos v).le]
    have h2 : ∀ v, (Real.sqrt (P.w v)) ^ 2 = P.w v := fun v => Real.sq_sqrt (P.hw_pos v).le
    have h3 : ∀ v, (Real.sqrt (P.w v) * y v) ^ 2 = P.w v * (y v) ^ 2 := fun v => by
      rw [mul_pow, Real.sq_sqrt (P.hw_pos v).le]
    simp_rw [h1, h2, h3, P.hw_sum, one_mul] at hcs; exact hcs
  have hybar_ge : 3 * (P.t / P.q₀ - 1 + W₂ + 2 * α) ≤ ∑ v : Fin m, P.w v * y v := by
    have h1 : ∑ v : Fin m, P.w v * ((3 / P.q₀) * P.t - 3 * ∑ z ∈ OAI.SeymourSecondNeighborhood.secondNeighbors P.adj v, P.w z) ≤
        ∑ v : Fin m, P.w v * y v :=
      Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (le_max_left _ _) (P.hw_pos v).le
    have h2 : ∑ v : Fin m, P.w v * ((3 / P.q₀) * P.t - 3 * ∑ z ∈ OAI.SeymourSecondNeighborhood.secondNeighbors P.adj v, P.w z) =
        (3 / P.q₀) * P.t - 3 * ∑ v : Fin m, P.w v * ∑ z ∈ OAI.SeymourSecondNeighborhood.secondNeighbors P.adj v, P.w z := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, P.hw_sum, one_mul]
      congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by ring
    have h3 : (3 / P.q₀) * P.t = 3 * (P.t / P.q₀) := by ring
    linarith only [h1, h2, h3, hwN2_le]
  -- Upper bound on `∑ w_v y_v²` with exact `+(1/q₀²) ∑ w_v r_v² - (9/q₀²) ∑ w_x r_x² ≤ 0` cancellation!
  have hrhs_le : ∑ v : Fin m, P.w v * (y v) ^ 2 ≤
      (∑ v : Fin m, P.w v * (matVec (adjMat P.adj) P.w v) ^ 2) +
      (9 / P.q₀ ^ 2) * ∑ x : Fin m, (P.r x) ^ 2 * ∑ v : Fin m, adjMat P.adj v x * P.w v := by
    have hpt : ∀ v : Fin m, P.w v * (y v) ^ 2 ≤
        P.w v * (matVec (adjMat P.adj) P.w v) ^ 2 +
        (9 / P.q₀ ^ 2) * (P.w v * ∑ x ∈ outN P.adj v, (P.r x) ^ 2) := fun v => by
      have hf := P.secondNeighborhood_floor_allq v
      dsimp only at hf; norm_num at hf
      have hdrop : 0 ≤ ∑ x ∈ outN P.adj v, (P.w x) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hle1 : (y v) ^ 2 ≤ (matVec (adjMat P.adj) P.w v) ^ 2 + (9 / P.q₀ ^ 2) * ∑ x ∈ outN P.adj v, (P.r x) ^ 2 := by
        dsimp only [y]; linarith
      have hmul := mul_le_mul_of_nonneg_left hle1 (P.hw_pos v).le
      linarith
    have hsum := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hpt v
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    have hswap : ∑ v : Fin m, P.w v * ∑ x ∈ outN P.adj v, (P.r x) ^ 2 =
        ∑ x : Fin m, (P.r x) ^ 2 * ∑ v : Fin m, adjMat P.adj v x * P.w v := by
      have h1 : ∀ v : Fin m, P.w v * ∑ x ∈ outN P.adj v, (P.r x) ^ 2 =
          ∑ x : Fin m, (P.r x) ^ 2 * (adjMat P.adj v x * P.w v) := fun v => by
        rw [sum_outN_eq P.adj v (fun x => (P.r x) ^ 2), Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => by unfold adjMat; split_ifs <;> ring
      simp_rw [h1]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
    rw [hswap] at hsum; exact hsum
  -- Exact expansion of Term 1: `∑ w_v (Aw)_v² = (-t² + 2 q₀ t α)/q₀² + (1/q₀²) ∑ w_v r_v²`.
  have ht1_eq : ∑ v : Fin m, P.w v * (matVec (adjMat P.adj) P.w v) ^ 2 =
      (-P.t ^ 2 + 2 * P.q₀ * P.t * α) / P.q₀ ^ 2 + (1 / P.q₀ ^ 2) * ∑ v : Fin m, P.w v * (P.r v) ^ 2 := by
    have hpt : ∀ v : Fin m, P.w v * (matVec (adjMat P.adj) P.w v) ^ 2 =
        (P.t ^ 2 / P.q₀ ^ 2) * P.w v - (2 * P.t / P.q₀ ^ 2) * (P.r v * P.w v) +
        (1 / P.q₀ ^ 2) * (P.w v * (P.r v) ^ 2) := fun v => by
      have hAw : matVec (adjMat P.adj) P.w v = (P.t - P.r v) / P.q₀ := by
        rw [eq_div_iff hq₀_pos.ne']; linarith [P.hr_def v]
      rw [hAw]; field_simp [hq₀_pos.ne']; ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, P.hw_sum]
    have hrw : ∑ v : Fin m, P.r v * P.w v = P.t - P.q₀ * α := by dsimp [α]; linarith
    rw [hrw]; field_simp [hq₀_pos.ne']; ring
  -- Tight bound on Term 2 using `(Aᵀ w)_x ≤ 1 - w_x - (t - r_x)/q₀` and `r_x < 1/q₀`!
  have ht2_lt : (9 / P.q₀ ^ 2) * ∑ x : Fin m, (P.r x) ^ 2 * ∑ v : Fin m, adjMat P.adj v x * P.w v <
      (9 / P.q₀ ^ 2) * (1 - P.t / P.q₀ + 1 / P.q₀ ^ 2) * R₂ -
      (9 / P.q₀ ^ 2) * ∑ x : Fin m, P.w x * (P.r x) ^ 2 := by
    have hpt : ∀ x : Fin m, (P.r x) ^ 2 * (∑ v : Fin m, adjMat P.adj v x * P.w v) <
        (1 - P.t / P.q₀ + 1 / P.q₀ ^ 2) * (P.r x) ^ 2 - P.w x * (P.r x) ^ 2 := by
      intro x
      have hd := hdisj4 x
      have hsec_nn : 0 ≤ ∑ z ∈ OAI.SeymourSecondNeighborhood.secondNeighbors P.adj x, P.w z :=
        Finset.sum_nonneg fun z _ => (P.hw_pos z).le
      have hAw : matVec (adjMat P.adj) P.w x = (P.t - P.r x) / P.q₀ := by
        rw [eq_div_iff hq₀_pos.ne']; linarith [P.hr_def x]
      have hAT : ∑ v : Fin m, adjMat P.adj v x * P.w v ≤ 1 - P.w x - (P.t - P.r x) / P.q₀ := by linarith
      have hrx_lt : P.r x / P.q₀ < 1 / P.q₀ ^ 2 := by
        have h1 := hr_lt x
        have h2 : P.r x / P.q₀ < (1 / P.q₀) / P.q₀ := div_lt_div_of_pos_right h1 hq₀_pos
        have h3 : (1 / P.q₀) / P.q₀ = 1 / P.q₀ ^ 2 := by field_simp [hq₀_pos.ne']
        linarith
      have hAT_lt : ∑ v : Fin m, adjMat P.adj v x * P.w v < 1 - P.t / P.q₀ + 1 / P.q₀ ^ 2 - P.w x := by
        have hsub : (P.t - P.r x) / P.q₀ = P.t / P.q₀ - P.r x / P.q₀ := sub_div _ _ _
        linarith
      have hr2_pos : 0 < (P.r x) ^ 2 := sq_pos_of_pos (P.hr_pos x)
      have hmul := mul_lt_mul_of_pos_left hAT_lt hr2_pos
      linarith
    have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
    have hsum := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun x _ => hpt x
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
    have h9pos : 0 < 9 / P.q₀ ^ 2 := by positivity
    have hmul := mul_lt_mul_of_pos_left hsum h9pos
    dsimp only [R₂]; linarith
  -- Cancellation of `∑ w_v r_v²`: `(1/q₀² - 9/q₀²) ∑ w_v r_v² ≤ 0`!
  have hwr2_nn : 0 ≤ ∑ v : Fin m, P.w v * (P.r v) ^ 2 :=
    Finset.sum_nonneg fun v _ => mul_nonneg (P.hw_pos v).le (sq_nonneg _)
  have hcancel : (1 / P.q₀ ^ 2) * (∑ v : Fin m, P.w v * (P.r v) ^ 2) -
      (9 / P.q₀ ^ 2) * (∑ v : Fin m, P.w v * (P.r v) ^ 2) ≤ 0 := by
    have : (1 / P.q₀ ^ 2) * (∑ v : Fin m, P.w v * (P.r v) ^ 2) -
        (9 / P.q₀ ^ 2) * (∑ v : Fin m, P.w v * (P.r v) ^ 2) =
        -(8 / P.q₀ ^ 2) * (∑ v : Fin m, P.w v * (P.r v) ^ 2) := by ring
    rw [this]
    have h8 : 0 ≤ 8 / P.q₀ ^ 2 := by positivity
    nlinarith
  have hsq_rhs_lt : (∑ v : Fin m, P.w v * y v) ^ 2 <
      (-P.t ^ 2 + 2 * P.q₀ * P.t * α) / P.q₀ ^ 2 +
      (9 / P.q₀ ^ 2) * (1 - P.t / P.q₀ + 1 / P.q₀ ^ 2) * R₂ := by
    linarith only [hjensen, hrhs_le, ht1_eq, ht2_lt, hcancel]
  exact q0_53_20_elim_alpha P.q₀ P.t W₂ R₂ α (∑ v : Fin m, P.w v * y v)
    hq_lo hq_le ht_pos ht_le1 ht_lo hW₂_pos hR₂_pos hR₂_eq hR₂_lt
    (by dsimp [α, W₂]; exact hturan) hybar_ge hsq_rhs_lt

/-- **Theorem D5 (Unconditional `m`-Independent Lower Bound `53 / 20 < q₀` (`2.65 < q₀`) on EVERY `PurePSDCriticalObstruction 3 m`):**
    Strengthens `q0_gt_eleven_fifths_at_q3` (`2.20 < q₀`) all the way to **`2.65 < q₀`**
    (within `0.017` of the `8/3` 1-step barrier!) for arbitrary irregular 3-free obstructions of
    arbitrary order `m`, via `P ↔ P.rev` (`t ≤ 1` WLOG), exact `+(1/q₀²) ∑ w_v r_v² - (9/q₀²) ∑ w_x r_x² ≤ 0`
    cancellation, `α`-monotonicity, and exact bivariate Bernstein positivity certificates. -/
theorem PurePSDCriticalObstruction.q0_gt_53_20_at_q3 {m : ℕ}
    (P : PurePSDCriticalObstruction 3 m) : (53 / 20 : ℝ) < P.q₀ := by
  by_cases ht : P.t ≤ 1
  · exact P.q0_gt_53_20_at_q3_of_t_le_one ht
  · push Not at ht
    have hrev_t : P.rev.t ≤ 1 := by
      change 1 / P.t ≤ 1
      exact (div_le_one P.ht_pos).mpr ht.le
    exact P.rev.q0_gt_53_20_at_q3_of_t_le_one hrev_t

/-! ### Part 28: AM-GM Summed 1-Vertex Deletion, Signed Total-Domination Ceiling, Complete Non-Uniform Refutation of Out-Regular `m ≤ 3r` (`CH(3)`) & `m ≤ 4r` (`BCW(4)`), and Exact 1-Step Leap from `Φ_q` to Literal `CH` -/

open scoped Matrix

/-- Exact AM-GM / pair-difference / univariate-variance identities for `∑_v S_v' / w_v²`. -/
theorem amgm_delta_identities {m : ℕ} (hm : 3 ≤ m) (w : Fin m → ℝ)
    (hw_pos : ∀ u : Fin m, 0 < w u) (hw_sum : ∑ u : Fin m, w u = 1) :
    let Sv' : Fin m → ℝ := fun v =>
      (∑ u ∈ Finset.univ.erase v, w u) ^ 2 - ∑ u ∈ Finset.univ.erase v, (w u) ^ 2
    let Δ : ℝ := (∑ v : Fin m, Sv' v / (w v) ^ 2) - (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2)
    let x : Fin m → ℝ := fun u => (m : ℝ) * w u
    let V : ℝ := ∑ u : Fin m, (x u - 1) ^ 2
    0 ≤ Δ ∧
    ((m : ℝ) - 2) * ((∑ u : Fin m, 1 / w u) - (m : ℝ) ^ 2) ≤ Δ ∧
    Δ = ∑ u : Fin m, (x u - 1) ^ 2 *
      ((((m : ℝ) ^ 2 - (m : ℝ) - V) * (2 * x u + 1)) / (x u) ^ 2 - 2 * (m : ℝ) / x u - (m : ℝ)) := by
  dsimp only
  set W2 : ℝ := ∑ u : Fin m, (w u) ^ 2
  set S1 : ℝ := ∑ u : Fin m, 1 / w u
  set S2 : ℝ := ∑ u : Fin m, 1 / (w u) ^ 2
  have hm_ge3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hSv'_eq : ∀ v : Fin m,
      ((∑ u ∈ Finset.univ.erase v, w u) ^ 2 - ∑ u ∈ Finset.univ.erase v, (w u) ^ 2) =
      (1 - W2) - 2 * w v + 2 * (w v) ^ 2 := fun v => by
    have h1 := Finset.add_sum_erase Finset.univ w (Finset.mem_univ v)
    have h2 := Finset.add_sum_erase Finset.univ (fun u => (w u) ^ 2) (Finset.mem_univ v)
    have hsum1 : ∑ u ∈ Finset.univ.erase v, w u = 1 - w v := by linarith [hw_sum]
    have hsum2 : ∑ u ∈ Finset.univ.erase v, (w u) ^ 2 = W2 - (w v) ^ 2 := by dsimp [W2]; linarith
    rw [hsum1, hsum2]; ring
  have hsum_div : (∑ v : Fin m, ((∑ u ∈ Finset.univ.erase v, w u) ^ 2 -
      ∑ u ∈ Finset.univ.erase v, (w u) ^ 2) / (w v) ^ 2) =
      (1 - W2) * S2 - 2 * S1 + 2 * (m : ℝ) := by
    have ht : ∀ v : Fin m, ((∑ u ∈ Finset.univ.erase v, w u) ^ 2 -
        ∑ u ∈ Finset.univ.erase v, (w u) ^ 2) / (w v) ^ 2 =
        (1 - W2) * (1 / (w v) ^ 2) - 2 * (1 / w v) + 2 := fun v => by
      rw [hSv'_eq v]
      have hwne := (hw_pos v).ne'
      field_simp [hwne]
    simp_rw [ht, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    change (1 - W2) * S2 - 2 * S1 + (m : ℝ) * 2 = _
    ring
  set Δ : ℝ := (∑ v : Fin m, ((∑ u ∈ Finset.univ.erase v, w u) ^ 2 -
      ∑ u ∈ Finset.univ.erase v, (w u) ^ 2) / (w v) ^ 2) -
      (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2)
  have hΔ_eq : Δ = (1 - W2) * S2 - 2 * S1 - (m : ℝ) ^ 3 + 3 * (m : ℝ) ^ 2 := by
    dsimp only [Δ]; rw [hsum_div]; ring
  have hT1 : ∑ u : Fin m, ∑ v : Fin m, (w u - w v) ^ 2 / (w u * w v) = 2 * (S1 - (m : ℝ) ^ 2) := by
    have ht : ∀ u v : Fin m, (w u - w v) ^ 2 / (w u * w v) =
        w u * (1 / w v) + (1 / w u) * w v - 2 := fun u v => by
      have hu := (hw_pos u).ne'; have hv := (hw_pos v).ne'
      field_simp [hu, hv]; ring
    simp_rw [ht, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hw_sum]
    change 1 * S1 + S1 * 1 - (m : ℝ) * ((m : ℝ) * 2) = _
    ring
  have hT2 : ∑ u : Fin m, ∑ v : Fin m,
      (w u - w v) ^ 2 * (1 - w u - w v) * (w u + w v) / ((w u) ^ 2 * (w v) ^ 2) =
      2 * ((1 - W2) * S2 - (m : ℝ) * S1 + (m : ℝ) ^ 2) := by
    have ht : ∀ u v : Fin m,
        (w u - w v) ^ 2 * (1 - w u - w v) * (w u + w v) / ((w u) ^ 2 * (w v) ^ 2) =
        (w u * (1 / (w v) ^ 2) + (1 / (w u) ^ 2) * w v - 1 / w u - 1 / w v) -
        ((w u) ^ 2 * (1 / (w v) ^ 2) + (1 / (w u) ^ 2) * (w v) ^ 2 - 2) := fun u v => by
      have hu := (hw_pos u).ne'; have hv := (hw_pos v).ne'
      field_simp [hu, hv]; ring
    simp_rw [ht, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hw_sum]
    have hsm : ∑ x : Fin m, (m : ℝ) * (1 / w x) = (m : ℝ) * S1 := by rw [← Finset.mul_sum]
    rw [hsm]
    change 1 * S2 + S2 * 1 - (m : ℝ) * S1 - (m : ℝ) * S1 -
      (W2 * S2 + S2 * W2 - (m : ℝ) * ((m : ℝ) * 2)) = _
    ring
  have hT2_nn : 0 ≤ ∑ u : Fin m, ∑ v : Fin m,
      (w u - w v) ^ 2 * (1 - w u - w v) * (w u + w v) / ((w u) ^ 2 * (w v) ^ 2) := by
    refine Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => ?_
    by_cases huv : u = v
    · subst huv; simp
    · have hle1 : w u + w v ≤ 1 := by
        have h1 : w u + w v = ∑ z ∈ ({u, v} : Finset (Fin m)), w z := by rw [Finset.sum_pair huv]
        rw [h1, ← hw_sum]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun z _ _ => (hw_pos z).le)
      exact div_nonneg
        (mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by linarith [hw_pos u, hw_pos v]))
        (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hΔ_ge_S1 : ((m : ℝ) - 2) * (S1 - (m : ℝ) ^ 2) ≤ Δ := by
    have hcomb : Δ = ((m : ℝ) - 2) * (S1 - (m : ℝ) ^ 2) +
        (1 / 2) * (∑ u : Fin m, ∑ v : Fin m,
          (w u - w v) ^ 2 * (1 - w u - w v) * (w u + w v) / ((w u) ^ 2 * (w v) ^ 2)) := by
      rw [hT2, hΔ_eq]; ring
    linarith
  have hT1_nn : 0 ≤ ∑ u : Fin m, ∑ v : Fin m, (w u - w v) ^ 2 / (w u * w v) :=
    Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ =>
      div_nonneg (sq_nonneg _) (mul_pos (hw_pos u) (hw_pos v)).le
  have hΔ_nn : 0 ≤ Δ := by
    have hS1_ge : 0 ≤ S1 - (m : ℝ) ^ 2 := by linarith
    nlinarith only [hm_ge3, hS1_ge, hΔ_ge_S1]
  let x : Fin m → ℝ := fun u => (m : ℝ) * w u
  set V : ℝ := ∑ u : Fin m, (x u - 1) ^ 2
  have hV_eq : V = (m : ℝ) ^ 2 * W2 - (m : ℝ) := by
    dsimp only [V, x, W2]
    have ht : ∀ u : Fin m, ((m : ℝ) * w u - 1) ^ 2 = (m : ℝ) ^ 2 * (w u) ^ 2 - 2 * (m : ℝ) * w u + 1 :=
      fun u => by ring
    simp_rw [ht, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hw_sum]; ring
  have hD2 : ∑ u : Fin m, (x u - 1) ^ 2 * (2 * x u + 1) / (x u) ^ 2 = S2 / (m : ℝ) ^ 2 - (m : ℝ) := by
    have ht : ∀ u : Fin m, (x u - 1) ^ 2 * (2 * x u + 1) / (x u) ^ 2 =
        1 / ((m : ℝ) ^ 2 * (w u) ^ 2) + 2 * (m : ℝ) * w u - 3 := fun u => by
      dsimp [x]; have hwne := (hw_pos u).ne'; have hmne := hm_pos.ne'
      field_simp [hwne, hmne]; ring
    simp_rw [ht, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hw_sum]
    have hS2_div : ∑ u : Fin m, 1 / ((m : ℝ) ^ 2 * (w u) ^ 2) = S2 / (m : ℝ) ^ 2 := by
      dsimp [S2]; rw [Finset.sum_div]; refine Finset.sum_congr rfl fun u _ => by ring
    rw [hS2_div]; ring
  have hD1 : ∑ u : Fin m, (x u - 1) ^ 2 / x u = S1 / (m : ℝ) - (m : ℝ) := by
    have ht : ∀ u : Fin m, (x u - 1) ^ 2 / x u = 1 / ((m : ℝ) * w u) + (m : ℝ) * w u - 2 := fun u => by
      dsimp [x]; have hwne := (hw_pos u).ne'; have hmne := hm_pos.ne'
      field_simp [hwne, hmne]; ring
    simp_rw [ht, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hw_sum]
    have hS1_div : ∑ u : Fin m, 1 / ((m : ℝ) * w u) = S1 / (m : ℝ) := by
      dsimp [S1]; rw [Finset.sum_div]; refine Finset.sum_congr rfl fun u _ => by ring
    rw [hS1_div]; ring
  have hΔ_uni : Δ = ∑ u : Fin m, (x u - 1) ^ 2 *
      ((((m : ℝ) ^ 2 - (m : ℝ) - V) * (2 * x u + 1)) / (x u) ^ 2 - 2 * (m : ℝ) / x u - (m : ℝ)) := by
    have hsp : ∀ u : Fin m, (x u - 1) ^ 2 *
        ((((m : ℝ) ^ 2 - (m : ℝ) - V) * (2 * x u + 1)) / (x u) ^ 2 - 2 * (m : ℝ) / x u - (m : ℝ)) =
        ((m : ℝ) ^ 2 - (m : ℝ) - V) * ((x u - 1) ^ 2 * (2 * x u + 1) / (x u) ^ 2) -
        (2 * (m : ℝ)) * ((x u - 1) ^ 2 / x u) - (m : ℝ) * (x u - 1) ^ 2 := fun u => by ring
    simp_rw [hsp, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hD2, hD1]
    change Δ = ((m : ℝ) ^ 2 - (m : ℝ) - V) * (S2 / (m : ℝ) ^ 2 - (m : ℝ)) -
      2 * (m : ℝ) * (S1 / (m : ℝ) - (m : ℝ)) - (m : ℝ) * V
    rw [hV_eq, hΔ_eq]
    field_simp [hm_pos.ne']; ring
  exact ⟨hΔ_nn, hΔ_ge_S1, hΔ_uni⟩

private lemma real_B_lb_aux {m_r V xu : ℝ} (hm : 18 ≤ m_r) (hV : V ≤ (7 / 4 : ℝ) * m_r)
    (hxu_pos : 0 < xu) (hxu_lt : xu < 11 / 4) :
    (3 / 5 : ℝ) * m_r ^ 2 ≤
      ((m_r ^ 2 - m_r - V) * (2 * xu + 1)) / xu ^ 2 - 2 * m_r / xu - m_r := by
  have hinv_ge : (4 / 11 : ℝ) ≤ 1 / xu := by rw [le_div_iff₀ hxu_pos]; linarith
  have hinv2_ge : (16 / 121 : ℝ) ≤ 1 / xu ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hxu_pos)]; nlinarith only [hxu_pos, hxu_lt]
  have hrew : ((m_r ^ 2 - m_r - V) * (2 * xu + 1)) / xu ^ 2 - 2 * m_r / xu - m_r =
      (m_r ^ 2 - m_r - V) * (1 / xu ^ 2) + 2 * (m_r ^ 2 - 2 * m_r - V) * (1 / xu) - m_r := by
    field_simp [hxu_pos.ne']; ring
  rw [hrew]
  have hc1 : m_r ^ 2 - (11 / 4 : ℝ) * m_r ≤ m_r ^ 2 - m_r - V := by linarith
  have hc2 : m_r ^ 2 - (15 / 4 : ℝ) * m_r ≤ m_r ^ 2 - 2 * m_r - V := by linarith
  have hc1_nn : 0 ≤ m_r ^ 2 - (11 / 4 : ℝ) * m_r := by nlinarith only [hm]
  have hc2_nn : 0 ≤ m_r ^ 2 - (15 / 4 : ℝ) * m_r := by nlinarith only [hm]
  have ht1 : (m_r ^ 2 - (11 / 4 : ℝ) * m_r) * (16 / 121 : ℝ) ≤
      (m_r ^ 2 - m_r - V) * (1 / xu ^ 2) := by
    nlinarith only [hc1, hc1_nn, hinv2_ge]
  have ht2 : 2 * (m_r ^ 2 - (15 / 4 : ℝ) * m_r) * (4 / 11 : ℝ) ≤
      2 * (m_r ^ 2 - 2 * m_r - V) * (1 / xu) := by
    nlinarith only [hc2, hc2_nn, hinv_ge]
  nlinarith only [hm, ht1, ht2]

/-- Closed-form near-uniformity bound `m * W2 ≤ 1 + 5 / (3 * m)` from `Δ ≤ m * (m - 1)` for all `m ≥ 18`. -/
theorem mW2_bound_of_amgm_delta {m : ℕ} (hm : 18 ≤ m) (w : Fin m → ℝ)
    (hw_pos : ∀ u : Fin m, 0 < w u) (hw_sum : ∑ u : Fin m, w u = 1)
    (hΔ_le : (∑ v : Fin m,
        ((∑ u ∈ Finset.univ.erase v, w u) ^ 2 - ∑ u ∈ Finset.univ.erase v, (w u) ^ 2) / (w v) ^ 2) -
        (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) ≤ (m : ℝ) * ((m : ℝ) - 1)) :
    (m : ℝ) * (∑ u : Fin m, (w u) ^ 2) ≤ 1 + 5 / (3 * (m : ℝ)) := by
  have hm_ge18 : (18 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  obtain ⟨_, hΔ_S1, hΔ_uni⟩ := amgm_delta_identities (by omega : 3 ≤ m) w hw_pos hw_sum
  dsimp only at hΔ_S1 hΔ_uni
  have hx_lt : ∀ u : Fin m, (m : ℝ) * w u < 11 / 4 := by
    intro u
    have h1mw : ∑ v ∈ Finset.univ.erase u, w v = 1 - w u := by
      have h := Finset.add_sum_erase Finset.univ w (Finset.mem_univ u); linarith [hw_sum]
    have h1mw_pos : 0 < 1 - w u := by
      rw [← h1mw]
      have hcard : (Finset.univ.erase u : Finset (Fin m)).card = m - 1 := by
        simp [Finset.card_erase_of_mem (Finset.mem_univ u)]
      obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.erase u : Finset (Fin m)).card)
      exact lt_of_lt_of_le (hw_pos v₀)
        (Finset.single_le_sum (fun v _ => (hw_pos v).le) hv₀)
    have hcs : ((m : ℝ) - 1) ^ 2 / (1 - w u) ≤ ∑ v ∈ Finset.univ.erase u, 1 / w v := by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ.erase u)
        (fun v => Real.sqrt (w v)) (fun v => 1 / Real.sqrt (w v))
      have hlhs : ∑ v ∈ Finset.univ.erase u, Real.sqrt (w v) * (1 / Real.sqrt (w v)) = (m : ℝ) - 1 := by
        have ht : ∀ v ∈ Finset.univ.erase u, Real.sqrt (w v) * (1 / Real.sqrt (w v)) = 1 := fun v _ => by
          have hpos := Real.sqrt_pos.mpr (hw_pos v); field_simp [hpos.ne']
        rw [Finset.sum_congr rfl ht, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ u),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_sub (by omega : 1 ≤ m)]
        simp
      have hr1 : ∑ v ∈ Finset.univ.erase u, (Real.sqrt (w v)) ^ 2 = 1 - w u := by
        rw [← h1mw]; exact Finset.sum_congr rfl fun v _ => Real.sq_sqrt (hw_pos v).le
      have hr2 : ∑ v ∈ Finset.univ.erase u, (1 / Real.sqrt (w v)) ^ 2 = ∑ v ∈ Finset.univ.erase u, 1 / w v := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [div_pow, one_pow, Real.sq_sqrt (hw_pos v).le]
      rw [hlhs, hr1, hr2] at h1
      exact (div_le_iff₀ h1mw_pos).mpr (by linarith)
    have hS1_lb : ((m : ℝ) * w u - 1) ^ 2 / (w u * (1 - w u)) ≤ (∑ v : Fin m, 1 / w v) - (m : ℝ) ^ 2 := by
      have hsp := Finset.add_sum_erase Finset.univ (fun v : Fin m => 1 / w v) (Finset.mem_univ u)
      have hid : 1 / w u + ((m : ℝ) - 1) ^ 2 / (1 - w u) - (m : ℝ) ^ 2 =
          ((m : ℝ) * w u - 1) ^ 2 / (w u * (1 - w u)) := by
        field_simp [(hw_pos u).ne', h1mw_pos.ne']; ring
      linarith
    have hmul : ((m : ℝ) - 2) * (((m : ℝ) * w u - 1) ^ 2 / (w u * (1 - w u))) ≤ (m : ℝ) * ((m : ℝ) - 1) :=
      (mul_le_mul_of_nonneg_left hS1_lb (by linarith)).trans (hΔ_S1.trans hΔ_le)
    have hden_pos : 0 < w u * (1 - w u) := mul_pos (hw_pos u) h1mw_pos
    have hclear : ((m : ℝ) - 2) * ((m : ℝ) * w u - 1) ^ 2 ≤ (m : ℝ) * ((m : ℝ) - 1) * (w u * (1 - w u)) := by
      have h1 := mul_le_mul_of_nonneg_right hmul hden_pos.le
      have h2 : ((m : ℝ) - 2) * (((m : ℝ) * w u - 1) ^ 2 / (w u * (1 - w u))) * (w u * (1 - w u)) =
          ((m : ℝ) - 2) * ((m : ℝ) * w u - 1) ^ 2 := by
        field_simp [(hw_pos u).ne', h1mw_pos.ne']
      linarith
    have hlt1 : w u * (1 - w u) < w u := by nlinarith only [hw_pos u]
    have hm_m1_pos : 0 < (m : ℝ) * ((m : ℝ) - 1) := by nlinarith only [hm_ge18]
    have hstrict : ((m : ℝ) - 2) * ((m : ℝ) * w u - 1) ^ 2 < ((m : ℝ) - 1) * ((m : ℝ) * w u) := by
      have h1 : (m : ℝ) * ((m : ℝ) - 1) * (w u * (1 - w u)) < (m : ℝ) * ((m : ℝ) - 1) * w u :=
        mul_lt_mul_of_pos_left hlt1 hm_m1_pos
      linarith
    set xu : ℝ := (m : ℝ) * w u
    have hxu_pos : 0 < xu := mul_pos hm_pos (hw_pos u)
    by_contra hge; push Not at hge
    have h17 : 16 * ((m : ℝ) - 1) ≤ 17 * ((m : ℝ) - 2) := by linarith
    have hpoly : 17 * xu ≤ 16 * (xu - 1) ^ 2 := by
      have : 16 * (xu - 1) ^ 2 - 17 * xu = 16 * (xu - 11 / 4) ^ 2 + 39 * (xu - 11 / 4) + 9 / 4 := by ring
      nlinarith only [this, hge, sq_nonneg (xu - 11 / 4)]
    nlinarith only [hstrict, h17, hpoly, hxu_pos, hm_ge18]
  let x : Fin m → ℝ := fun u => (m : ℝ) * w u
  set V : ℝ := ∑ u : Fin m, (x u - 1) ^ 2
  have hx_sum : ∑ u : Fin m, x u = (m : ℝ) := by
    dsimp [x]; rw [← Finset.mul_sum, hw_sum, mul_one]
  have hV_prelim : V ≤ (7 / 4 : ℝ) * (m : ℝ) := by
    have hV_exp : V = (∑ u : Fin m, (x u) ^ 2) - (m : ℝ) := by
      dsimp only [V]
      have ht : ∀ u : Fin m, (x u - 1) ^ 2 = (x u) ^ 2 - 2 * x u + 1 := fun u => by ring
      simp_rw [ht, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hx_sum]; ring
    have hsq_le : ∑ u : Fin m, (x u) ^ 2 ≤ (11 / 4 : ℝ) * ∑ u : Fin m, x u := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun u _ => ?_
      have hx_pos : 0 < x u := mul_pos hm_pos (hw_pos u)
      nlinarith only [hx_pos, hx_lt u]
    rw [hx_sum] at hsq_le; linarith
  have hsum_lb : (3 / 5 : ℝ) * (m : ℝ) ^ 2 * V ≤ (m : ℝ) * ((m : ℝ) - 1) := by
    have h1 : (3 / 5 : ℝ) * (m : ℝ) ^ 2 * V ≤
        ∑ u : Fin m, (x u - 1) ^ 2 *
          ((((m : ℝ) ^ 2 - (m : ℝ) - V) * (2 * x u + 1)) / (x u) ^ 2 - 2 * (m : ℝ) / x u - (m : ℝ)) := by
      dsimp only [V]; rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun u _ => ?_
      have h := real_B_lb_aux hm_ge18 hV_prelim (mul_pos hm_pos (hw_pos u)) (hx_lt u)
      have hmul' := mul_le_mul_of_nonneg_left h (sq_nonneg (x u - 1))
      dsimp only [x] at hmul' ⊢; linarith
    linarith [hΔ_uni]
  have hV_final : V ≤ 5 / 3 := by
    have h1 : (3 / 5 : ℝ) * (m : ℝ) ^ 2 * V ≤ (m : ℝ) ^ 2 := by nlinarith only [hsum_lb, hm_pos]
    nlinarith only [h1, sq_pos_of_pos hm_pos]
  have hV_W2 : V = (m : ℝ) ^ 2 * (∑ u : Fin m, (w u) ^ 2) - (m : ℝ) := by
    dsimp only [V, x]
    have ht : ∀ u : Fin m, ((m : ℝ) * w u - 1) ^ 2 = (m : ℝ) ^ 2 * (w u) ^ 2 - 2 * (m : ℝ) * w u + 1 :=
      fun u => by ring
    simp_rw [ht, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hw_sum]; ring
  have hsub : (m : ℝ) * (∑ u : Fin m, (w u) ^ 2) - 1 = V / (m : ℝ) := by
    rw [hV_W2]; field_simp [hm_pos.ne']
  have hdiv : V / (m : ℝ) ≤ 5 / (3 * (m : ℝ)) := by
    calc V / (m : ℝ) ≤ (5 / 3 : ℝ) / (m : ℝ) := div_le_div_of_nonneg_right hV_final hm_pos.le
      _ = 5 / (3 * (m : ℝ)) := by ring
  linarith

/-- Pure real inequality: `K_inv ≤ 11 / 2` for all `m ≥ 21`, `m * W2 ≤ 1 + 5 / (3 * m)`, `γ ≥ (2*m - 1) / (m - 1)^2`. -/
theorem K_inv_le_eleven_halves {m : ℕ} (hm : 21 ≤ m) {W2 γ : ℝ}
    (hW2_lb : 1 ≤ (m : ℝ) * W2) (hW2_ub : (m : ℝ) * W2 ≤ 1 + 5 / (3 * (m : ℝ)))
    (hγ_lb : (2 * (m : ℝ) - 1) / ((m : ℝ) - 1) ^ 2 ≤ γ) :
    9 * ((1 - 1 / ((m : ℝ) * W2)) / (γ + 1) + W2 / (γ * (1 - W2))) ≤ 11 / 2 := by
  have hm_ge21 : (21 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hγ_pos : 0 < γ := lt_of_lt_of_le (div_pos (by linarith) (sq_pos_of_pos (by linarith))) hγ_lb
  have ht1 : (1 - 1 / ((m : ℝ) * W2)) / (γ + 1) ≤ 5 / (3 * (m : ℝ) + 5) := by
    have hle1 : (1 - 1 / ((m : ℝ) * W2)) / (γ + 1) ≤ 1 - 1 / ((m : ℝ) * W2) := by
      rw [div_le_iff₀ (by linarith : 0 < γ + 1)]
      have hnn : 0 ≤ 1 - 1 / ((m : ℝ) * W2) := by
        rw [sub_nonneg, div_le_one (by linarith)]; exact hW2_lb
      nlinarith only [hnn, hγ_pos]
    have hle2 : 1 - 1 / ((m : ℝ) * W2) ≤ 5 / (3 * (m : ℝ) + 5) := by
      have h1 : 1 / (1 + 5 / (3 * (m : ℝ))) ≤ 1 / ((m : ℝ) * W2) :=
        one_div_le_one_div_of_le (by linarith) hW2_ub
      have h2 : 1 - 1 / (1 + 5 / (3 * (m : ℝ))) = 5 / (3 * (m : ℝ) + 5) := by
        have hd1 : (3 * (m : ℝ) + 5) ≠ 0 := by linarith
        have hd2 : 3 * (m : ℝ) ≠ 0 := by linarith
        field_simp [hd1, hd2]; ring
      linarith
    linarith
  have hW2_le : W2 ≤ (3 * (m : ℝ) + 5) / (3 * (m : ℝ) ^ 2) := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 3 * (m : ℝ) ^ 2)]
    have h1 : (m : ℝ) * W2 * (3 * (m : ℝ)) ≤ (1 + 5 / (3 * (m : ℝ))) * (3 * (m : ℝ)) :=
      mul_le_mul_of_nonneg_right hW2_ub (by linarith)
    have h2 : (1 + 5 / (3 * (m : ℝ))) * (3 * (m : ℝ)) = 3 * (m : ℝ) + 5 := by
      field_simp [hm_pos.ne']
    linarith
  have h1mW2_ge : (3 * (m : ℝ) ^ 2 - 3 * (m : ℝ) - 5) / (3 * (m : ℝ) ^ 2) ≤ 1 - W2 := by
    have : 1 - (3 * (m : ℝ) + 5) / (3 * (m : ℝ) ^ 2) =
        (3 * (m : ℝ) ^ 2 - 3 * (m : ℝ) - 5) / (3 * (m : ℝ) ^ 2) := by
      field_simp [hm_pos.ne']; ring
    linarith
  have hnum_pos : 0 < 3 * (m : ℝ) ^ 2 - 3 * (m : ℝ) - 5 := by nlinarith only [hm_ge21]
  have hden2_lb : ((2 * (m : ℝ) - 1) / ((m : ℝ) - 1) ^ 2) *
      ((3 * (m : ℝ) ^ 2 - 3 * (m : ℝ) - 5) / (3 * (m : ℝ) ^ 2)) ≤ γ * (1 - W2) :=
    mul_le_mul hγ_lb h1mW2_ge (div_nonneg hnum_pos.le (by positivity)) hγ_pos.le
  have ht2 : W2 / (γ * (1 - W2)) ≤
      (3 * (m : ℝ) + 5) * ((m : ℝ) - 1) ^ 2 / ((2 * (m : ℝ) - 1) * (3 * (m : ℝ) ^ 2 - 3 * (m : ℝ) - 5)) := by
    have hd_pos : 0 < ((2 * (m : ℝ) - 1) / ((m : ℝ) - 1) ^ 2) *
        ((3 * (m : ℝ) ^ 2 - 3 * (m : ℝ) - 5) / (3 * (m : ℝ) ^ 2)) :=
      mul_pos (div_pos (by linarith) (sq_pos_of_pos (by linarith))) (div_pos hnum_pos (by positivity))
    calc W2 / (γ * (1 - W2))
        ≤ ((3 * (m : ℝ) + 5) / (3 * (m : ℝ) ^ 2)) /
            (((2 * (m : ℝ) - 1) / ((m : ℝ) - 1) ^ 2) *
              ((3 * (m : ℝ) ^ 2 - 3 * (m : ℝ) - 5) / (3 * (m : ℝ) ^ 2))) :=
          div_le_div₀ (by positivity) hW2_le hd_pos hden2_lb
      _ = (3 * (m : ℝ) + 5) * ((m : ℝ) - 1) ^ 2 /
            ((2 * (m : ℝ) - 1) * (3 * (m : ℝ) ^ 2 - 3 * (m : ℝ) - 5)) := by
          have hd1 : (3 * (m : ℝ) ^ 2) ≠ 0 := by positivity
          have hd2 : ((m : ℝ) - 1) ^ 2 ≠ 0 := (sq_pos_of_pos (by linarith)).ne'
          have hd3 : 2 * (m : ℝ) - 1 ≠ 0 := by linarith
          have hd4 : 3 * (m : ℝ) ^ 2 - 3 * (m : ℝ) - 5 ≠ 0 := hnum_pos.ne'
          field_simp [hd1, hd2, hd3, hd4]
  have hcomb : 9 * (5 / (3 * (m : ℝ) + 5) +
      (3 * (m : ℝ) + 5) * ((m : ℝ) - 1) ^ 2 /
        ((2 * (m : ℝ) - 1) * (3 * (m : ℝ) ^ 2 - 3 * (m : ℝ) - 5))) ≤ 11 / 2 := by
    rw [← sub_nonneg]
    set D3 : ℝ := 3 * (m : ℝ) ^ 2 - 3 * (m : ℝ) - 5
    have hne1 : 3 * (m : ℝ) + 5 ≠ 0 := by positivity
    have hne2 : 2 * (m : ℝ) - 1 ≠ 0 := by linarith
    have hne3 : D3 ≠ 0 := hnum_pos.ne'
    have hden_pos : 0 < 2 * (2 * (m : ℝ) - 1) * (3 * (m : ℝ) + 5) * D3 := by
      have h1 : 0 < 2 * (m : ℝ) - 1 := by linarith
      have h2 : 0 < 3 * (m : ℝ) + 5 := by positivity
      have h3 : 0 < D3 := hnum_pos
      positivity
    have hid : (11 / 2 : ℝ) - 9 * (5 / (3 * (m : ℝ) + 5) +
        (3 * (m : ℝ) + 5) * ((m : ℝ) - 1) ^ 2 / ((2 * (m : ℝ) - 1) * D3)) =
        (36 * ((m : ℝ) - 21) ^ 4 + 2301 * ((m : ℝ) - 21) ^ 3 + 50259 * ((m : ℝ) - 21) ^ 2 +
          401009 * ((m : ℝ) - 21) + 564590) /
        (2 * (2 * (m : ℝ) - 1) * (3 * (m : ℝ) + 5) * D3) := by
      field_simp [hne1, hne2, hne3]; dsimp only [D3]; ring
    rw [hid]
    have hy : 0 ≤ (m : ℝ) - 21 := by linarith
    exact div_nonneg (by positivity) hden_pos.le
  linarith

/-- One-line quintic dual polynomial contradiction for ALL `r ≥ 7` with `K_inv ≤ 11 / 2`. -/
theorem quintic_spectral_contradiction_r_ge_7 {r : ℕ} (hr : 7 ≤ r)
    (d : Fin (3 * r - 1) → ℂ)
    (hd_pos : ∀ j, 0 < ‖d j‖)
    (hsq : ∑ j, ‖d j‖ ^ 2 ≤ 2 * (r : ℝ) ^ 2)
    (hinv : ∑ j, (‖d j‖ ^ 2)⁻¹ ≤ 11 / 2)
    (hcube : ∑ j, (d j) ^ 3 = -((r : ℂ) ^ 3)) :
    False := by
  have hr_ge7 : (7 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
  set t : ℝ := Real.sqrt (r : ℝ)
  have ht_sq : t ^ 2 = (r : ℝ) := Real.sq_sqrt hr_pos.le
  have ht_ge : (13 / 5 : ℝ) ≤ t := by
    have : (13 / 5 : ℝ) ^ 2 ≤ t ^ 2 := by rw [ht_sq]; norm_num; linarith
    nlinarith [Real.sqrt_nonneg (r : ℝ)]
  have ht_pos : 0 < t := by linarith
  set U : ℝ := (2 / 3 : ℝ) * t ^ 2 + 3 / 2
  set s : ℝ := (4 / 5 : ℝ) * t
  have hU_pos : 0 < U := by positivity
  have hs_pos : 0 < s := by positivity
  have hle_U : ∀ j : Fin (3 * r - 1), ‖d j‖ ≤ U := by
    intro j
    set E : Finset (Fin (3 * r - 1)) := Finset.univ.erase j
    have hE_card : (E.card : ℝ) = 3 * (r : ℝ) - 2 := by
      have hc : E.card = 3 * r - 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]; omega
      rw [hc, Nat.cast_sub (by omega : 2 ≤ 3 * r)]; push_cast; ring
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq E (fun i => ‖d i‖) (fun i => (‖d i‖)⁻¹)
    have h1 : ∑ i ∈ E, ‖d i‖ * (‖d i‖)⁻¹ = (E.card : ℝ) := by
      have ht : ∀ i ∈ E, ‖d i‖ * (‖d i‖)⁻¹ = 1 := fun i _ => mul_inv_cancel₀ (hd_pos i).ne'
      rw [Finset.sum_congr rfl ht, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hrem_sq : ∑ i ∈ E, ‖d i‖ ^ 2 ≤ 2 * (r : ℝ) ^ 2 - ‖d j‖ ^ 2 := by
      have hsp := Finset.add_sum_erase Finset.univ (fun i => ‖d i‖ ^ 2) (Finset.mem_univ j)
      linarith
    have hrem_inv : ∑ i ∈ E, (‖d i‖)⁻¹ ^ 2 ≤ 11 / 2 := by
      have heq : ∑ i ∈ E, (‖d i‖)⁻¹ ^ 2 = ∑ i ∈ E, (‖d i‖ ^ 2)⁻¹ :=
        Finset.sum_congr rfl fun i _ => by rw [inv_pow]
      rw [heq]
      have hsp := Finset.add_sum_erase Finset.univ (fun i => (‖d i‖ ^ 2)⁻¹) (Finset.mem_univ j)
      have hj_nn : 0 ≤ (‖d j‖ ^ 2)⁻¹ := inv_nonneg.mpr (sq_nonneg _)
      linarith
    rw [h1, hE_card] at hcs
    have hsum_nn : 0 ≤ ∑ i ∈ E, ‖d i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hprod : (3 * (r : ℝ) - 2) ^ 2 ≤ (2 * (r : ℝ) ^ 2 - ‖d j‖ ^ 2) * (11 / 2) :=
      hcs.trans (mul_le_mul hrem_sq hrem_inv (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by linarith [hsum_nn, hrem_sq]))
    have hdj2_le : ‖d j‖ ^ 2 ≤ U ^ 2 := by
      have hU2_gap : U ^ 2 - (2 * (r : ℝ) ^ 2 - (2 / 11 : ℝ) * (3 * (r : ℝ) - 2) ^ 2) =
          (32 * ((r : ℝ) - 9 / 8) ^ 2 + 2277 / 2) / 396 := by
        dsimp only [U]; rw [ht_sq]; ring
      have hgap_nn : 0 ≤ (32 * ((r : ℝ) - 9 / 8) ^ 2 + 2277 / 2) / 396 := by positivity
      linarith
    nlinarith only [hdj2_le, hd_pos j, hU_pos]
  set cR : ℝ := (2 * U ^ 3 + 4 * U ^ 2 * s + 6 * U * s ^ 2 + 3 * s ^ 3) / (2 * (U + s) ^ 2)
  set c1 : ℝ := -(s ^ 2 * (4 * U ^ 3 + 3 * U ^ 2 * s + 2 * U * s ^ 2 + s ^ 3)) / (2 * (U + s) ^ 2)
  set cinv : ℝ := U ^ 2 * s ^ 4 * (2 * U + s) / (2 * (U + s) ^ 2)
  have hcR_nn : 0 ≤ cR := by positivity
  have hcinv_nn : 0 ≤ cinv := by positivity
  have hpt : ∀ j : Fin (3 * r - 1),
      ‖d j‖ ^ 3 ≤ cR * ‖d j‖ ^ 2 + c1 + cinv * (‖d j‖ ^ 2)⁻¹ := by
    intro j
    set u : ℝ := ‖d j‖
    have hu_pos : 0 < u := hd_pos j
    have hu_le : u ≤ U := hle_U j
    have hid : cR * u ^ 2 + c1 + cinv * (u ^ 2)⁻¹ - u ^ 3 =
        (U - u) * (u - s) ^ 2 *
          (2 * (U + s) ^ 2 * u ^ 2 + s * (2 * U + s) ^ 2 * u + U * s ^ 2 * (2 * U + s)) /
        (2 * (U + s) ^ 2 * u ^ 2) := by
      dsimp only [cR, c1, cinv]
      have hUs : U + s ≠ 0 := by positivity
      have hu2 : u ^ 2 ≠ 0 := (sq_pos_of_pos hu_pos).ne'
      field_simp [hUs, hu2]; ring
    have hnn : 0 ≤ (U - u) * (u - s) ^ 2 *
          (2 * (U + s) ^ 2 * u ^ 2 + s * (2 * U + s) ^ 2 * u + U * s ^ 2 * (2 * U + s)) /
        (2 * (U + s) ^ 2 * u ^ 2) := by
      have hUu : 0 ≤ U - u := by linarith
      positivity
    linarith
  have hcube_lb : (r : ℝ) ^ 3 ≤ ∑ j : Fin (3 * r - 1), ‖d j‖ ^ 3 := by
    have h1 : ‖-(r : ℂ) ^ 3‖ = (r : ℝ) ^ 3 := by
      rw [norm_neg, norm_pow, Complex.norm_natCast]
    calc (r : ℝ) ^ 3 = ‖∑ j : Fin (3 * r - 1), (d j) ^ 3‖ := by rw [hcube, h1]
      _ ≤ ∑ j : Fin (3 * r - 1), ‖(d j) ^ 3‖ := norm_sum_le _ _
      _ = ∑ j : Fin (3 * r - 1), ‖d j‖ ^ 3 := Finset.sum_congr rfl fun j _ => norm_pow _ _
  have hsum_ub : ∑ j : Fin (3 * r - 1), ‖d j‖ ^ 3 ≤
      cR * (2 * (r : ℝ) ^ 2) + c1 * (3 * (r : ℝ) - 1) + cinv * (11 / 2) := by
    have h1 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hpt j
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at h1
    have hcard : ((3 * r - 1 : ℕ) : ℝ) = 3 * (r : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 3 * r)]; push_cast; ring
    rw [hcard] at h1
    have h2 : cR * ∑ j, ‖d j‖ ^ 2 ≤ cR * (2 * (r : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hsq hcR_nn
    have h3 : cinv * ∑ j, (‖d j‖ ^ 2)⁻¹ ≤ cinv * (11 / 2) := mul_le_mul_of_nonneg_left hinv hcinv_nn
    linarith
  set y : ℝ := t - 13 / 5
  have hy_nn : 0 ≤ y := by dsimp [y]; linarith
  have hgap_pos : 0 < (r : ℝ) ^ 3 - (cR * (2 * (r : ℝ) ^ 2) + c1 * (3 * (r : ℝ) - 1) + cinv * (11 / 2)) := by
    have ht_eq : t = y + 13 / 5 := by dsimp [y]; ring
    have hr_eq : (r : ℝ) = (y + 13 / 5) ^ 2 := by rw [← ht_sq, ht_eq]
    have hden_pos : (0 : ℝ) < 375 * (20 * (y + 13 / 5) ^ 2 + 24 * (y + 13 / 5) + 45) ^ 2 := by positivity
    have hid : (r : ℝ) ^ 3 - (cR * (2 * (r : ℝ) ^ 2) + c1 * (3 * (r : ℝ) - 1) + cinv * (11 / 2)) =
        (108720 * y ^ 10 + 2917152 * y ^ 9 + (175427864 / 5) * y ^ 8 + (6207364048 / 25) * y ^ 7 +
          (142415456951 / 125) * y ^ 6 + (2197081585186 / 625) * y ^ 5 +
          (22799034568736 / 3125) * y ^ 4 + (153640813359352 / 15625) * y ^ 3 +
          (612712640533139 / 78125) * y ^ 2 + (1125219529788718 / 390625) * y +
          152193943334342 / 1953125) /
        (375 * (20 * (y + 13 / 5) ^ 2 + 24 * (y + 13 / 5) + 45) ^ 2) := by
      dsimp only [cR, c1, cinv, U, s]
      rw [hr_eq, ht_eq]
      have hUs : ((2 / 3 : ℝ) * (y + 13 / 5) ^ 2 + 3 / 2 + 4 / 5 * (y + 13 / 5)) ≠ 0 := by positivity
      have hden_ne : (20 * (y + 13 / 5) ^ 2 + 24 * (y + 13 / 5) + 45) ≠ 0 := by positivity
      field_simp [hUs, hden_ne]; ring
    rw [hid]
    positivity
  linarith

/-- **Theorem E1 (Exact AM-GM Summed 1-Vertex Deletion Master Inequality — ALL `q ≥ 3`, ALL Irregular Digraphs):**
    Dividing `oneVertexDeletion_degree_tightened v` by `(w v)²` and summing over all `v : Fin m`
    eliminates all weight dependence on the right-hand side and exposes THREE nonnegative excess terms
    (`Δ_AMGM(w) ≥ 0`, residual-ratio deviation `∑ (r_v/(q₀ w_v) - d⁻(v)/(m-1))²`, and in-degree variance):
    `(1/q₀² - 1/q²)(m(m-1)(m-2) + Δ_AMGM(w)) + ((m-1)/(m-2)) ∑ (r_v/(q₀ w_v) - d⁻(v)/(m-1))²
      + (1/(m-1)) ∑ (d⁻(v) - d̄)² ≤ m d̄ (m - 1 - d̄) / (m - 1)`. -/
theorem PurePSDCriticalCore.amgm_oneVertexDeletion_master {q m : ℕ}
    (P : PurePSDCriticalCore q m) :
    let _ := P.decAdj
    let Sv' : Fin m → ℝ := fun v =>
      (∑ u ∈ Finset.univ.erase v, P.w u) ^ 2 - ∑ u ∈ Finset.univ.erase v, (P.w u) ^ 2
    let Δ : ℝ := (∑ v : Fin m, Sv' v / (P.w v) ^ 2) - (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2)
    let din : Fin m → ℝ := fun v => ((inN P.adj v).card : ℝ)
    let dbar : ℝ := (∑ v : Fin m, din v) / (m : ℝ)
    (1 / P.q₀ ^ 2 - 1 / (q : ℝ) ^ 2) * ((m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) + Δ) +
      (((m : ℝ) - 1) / ((m : ℝ) - 2)) *
        ∑ v : Fin m, (P.r v / (P.q₀ * P.w v) - din v / ((m : ℝ) - 1)) ^ 2 +
      (1 / ((m : ℝ) - 1)) * ∑ v : Fin m, (din v - dbar) ^ 2 ≤
    (m : ℝ) * dbar * ((m : ℝ) - 1 - dbar) / ((m : ℝ) - 1) := by
  let _ := P.decAdj
  dsimp only
  have hm4 : 4 ≤ m := by have := P.hq; have := P.hm; omega
  have hm_ge4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm4
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hm2_pos : (0 : ℝ) < (m : ℝ) - 2 := by linarith
  have hq₀_pos : 0 < P.q₀ := by linarith [P.hq₀_ge]
  let din : Fin m → ℝ := fun v => ((inN P.adj v).card : ℝ)
  let dbar : ℝ := (∑ v : Fin m, din v) / (m : ℝ)
  have hper_v : ∀ v : Fin m,
      (1 / P.q₀ ^ 2 - 1 / (q : ℝ) ^ 2) *
          (((∑ u ∈ Finset.univ.erase v, P.w u) ^ 2 - ∑ u ∈ Finset.univ.erase v, (P.w u) ^ 2) / (P.w v) ^ 2) +
        (((m : ℝ) - 1) / ((m : ℝ) - 2)) * (P.r v / (P.q₀ * P.w v) - din v / ((m : ℝ) - 1)) ^ 2 ≤
      din v * ((m : ℝ) - 1 - din v) / ((m : ℝ) - 1) := by
    intro v
    have h1 := P.oneVertexDeletion_degree_tightened v
    dsimp only at h1
    have hw2_pos : 0 < (P.w v) ^ 2 := sq_pos_of_pos (P.hw_pos v)
    have hdiv := div_le_div_of_nonneg_right h1 hw2_pos.le
    have hrew1 : ((1 / P.q₀ ^ 2 - 1 / (q : ℝ) ^ 2) *
          ((∑ u ∈ Finset.univ.erase v, P.w u) ^ 2 - ∑ u ∈ Finset.univ.erase v, (P.w u) ^ 2) +
          (((m : ℝ) - 1) * (P.r v / P.q₀) - din v * P.w v) ^ 2 / (((m : ℝ) - 1) * ((m : ℝ) - 2))) /
          (P.w v) ^ 2 =
        (1 / P.q₀ ^ 2 - 1 / (q : ℝ) ^ 2) *
          (((∑ u ∈ Finset.univ.erase v, P.w u) ^ 2 - ∑ u ∈ Finset.univ.erase v, (P.w u) ^ 2) / (P.w v) ^ 2) +
        (((m : ℝ) - 1) / ((m : ℝ) - 2)) * (P.r v / (P.q₀ * P.w v) - din v / ((m : ℝ) - 1)) ^ 2 := by
      have hwne := (P.hw_pos v).ne'
      field_simp [hwne, hq₀_pos.ne', hm1_pos.ne', hm2_pos.ne']
    have hrew2 : (din v * ((m : ℝ) - 1 - din v) / ((m : ℝ) - 1)) * (P.w v) ^ 2 / (P.w v) ^ 2 =
        din v * ((m : ℝ) - 1 - din v) / ((m : ℝ) - 1) :=
      mul_div_cancel_right₀ _ hw2_pos.ne'
    change _ ≤ _ at hdiv
    rw [hrew1, hrew2] at hdiv
    exact hdiv
  have hsum := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hper_v v
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hrhs_id : ∑ v : Fin m, din v * ((m : ℝ) - 1 - din v) / ((m : ℝ) - 1) =
      (m : ℝ) * dbar * ((m : ℝ) - 1 - dbar) / ((m : ℝ) - 1) -
      (1 / ((m : ℝ) - 1)) * ∑ v : Fin m, (din v - dbar) ^ 2 := by
    have hvar : ∑ v : Fin m, (din v - dbar) ^ 2 =
        (∑ v : Fin m, (din v) ^ 2) - (m : ℝ) * dbar ^ 2 := by
      have ht : ∀ v : Fin m, (din v - dbar) ^ 2 = (din v) ^ 2 - (2 * dbar) * din v + dbar ^ 2 :=
        fun v => by ring
      simp_rw [ht, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hsd : ∑ v : Fin m, din v = (m : ℝ) * dbar := by
        dsimp [dbar]; field_simp [hm_pos.ne']
      rw [hsd]; ring
    have hsum_din : ∑ v : Fin m, din v * ((m : ℝ) - 1 - din v) / ((m : ℝ) - 1) =
        (∑ v : Fin m, din v) - (∑ v : Fin m, (din v) ^ 2) / ((m : ℝ) - 1) := by
      have ht : ∀ v : Fin m, din v * ((m : ℝ) - 1 - din v) / ((m : ℝ) - 1) =
          din v - (din v) ^ 2 / ((m : ℝ) - 1) := fun v => by field_simp [hm1_pos.ne']
      simp_rw [ht, Finset.sum_sub_distrib, ← Finset.sum_div]
    have hsd : ∑ v : Fin m, din v = (m : ℝ) * dbar := by
      dsimp [dbar]; field_simp [hm_pos.ne']
    rw [hsum_din, hvar, hsd]; field_simp [hm1_pos.ne']; ring
  have hlhs_id : (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) +
      ((∑ v : Fin m, ((∑ u ∈ Finset.univ.erase v, P.w u) ^ 2 -
        ∑ u ∈ Finset.univ.erase v, (P.w u) ^ 2) / (P.w v) ^ 2) -
        (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2)) =
      ∑ v : Fin m, ((∑ u ∈ Finset.univ.erase v, P.w u) ^ 2 -
        ∑ u ∈ Finset.univ.erase v, (P.w u) ^ 2) / (P.w v) ^ 2 := by ring
  rw [hlhs_id]
  linarith [hsum, hrhs_id]

/-- **Corollary E1a (Degree-Variance-Sharpened All-`q` Spectral-Threshold Bound — Strictly Sharpens `1 / (4(m-2))`):**
    On EVERY arbitrary irregular `PurePSDCriticalCore q m`:
    `1/q₀² - 1/q² ≤ (d̄(m - 1 - d̄) - σ_in²) / ((m - 1)² (m - 2))`. -/
theorem PurePSDCriticalCore.inv_q0_sq_sub_inv_q_sq_le_avgDeg {q m : ℕ}
    (P : PurePSDCriticalCore q m) :
    let _ := P.decAdj
    let din : Fin m → ℝ := fun v => ((inN P.adj v).card : ℝ)
    let dbar : ℝ := (∑ v : Fin m, din v) / (m : ℝ)
    let σ2_in : ℝ := (∑ v : Fin m, (din v - dbar) ^ 2) / (m : ℝ)
    1 / P.q₀ ^ 2 - 1 / (q : ℝ) ^ 2 ≤
      (dbar * ((m : ℝ) - 1 - dbar) - σ2_in) / (((m : ℝ) - 1) ^ 2 * ((m : ℝ) - 2)) := by
  let _ := P.decAdj
  dsimp only
  have hm4 : 4 ≤ m := by have := P.hq; have := P.hm; omega
  have hm_ge4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm4
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hm2_pos : (0 : ℝ) < (m : ℝ) - 2 := by linarith
  have hq₀_pos : 0 < P.q₀ := by linarith [P.hq₀_ge]
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by have := P.hq; omega : 0 < q)
  have hmaster := P.amgm_oneVertexDeletion_master
  dsimp only at hmaster
  have hΔ_nn : 0 ≤ (∑ v : Fin m,
      ((∑ u ∈ Finset.univ.erase v, P.w u) ^ 2 - ∑ u ∈ Finset.univ.erase v, (P.w u) ^ 2) / (P.w v) ^ 2) -
      (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) :=
    (amgm_delta_identities (by omega : 3 ≤ m) P.w P.hw_pos P.hw_sum).1
  have hdiff_nn : 0 ≤ 1 / P.q₀ ^ 2 - 1 / (q : ℝ) ^ 2 := by
    have h1 : P.q₀ ^ 2 ≤ (q : ℝ) ^ 2 := by nlinarith [P.hq₀_lt]
    have h2 : 1 / (q : ℝ) ^ 2 ≤ 1 / P.q₀ ^ 2 := one_div_le_one_div_of_le (sq_pos_of_pos hq₀_pos) h1
    linarith
  have hsq_nn : 0 ≤ (((m : ℝ) - 1) / ((m : ℝ) - 2)) *
      ∑ v : Fin m, (P.r v / (P.q₀ * P.w v) - ((inN P.adj v).card : ℝ) / ((m : ℝ) - 1)) ^ 2 :=
    mul_nonneg (div_nonneg hm1_pos.le hm2_pos.le) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hprod_nn : 0 ≤ (1 / P.q₀ ^ 2 - 1 / (q : ℝ) ^ 2) *
      ((∑ v : Fin m,
        ((∑ u ∈ Finset.univ.erase v, P.w u) ^ 2 - ∑ u ∈ Finset.univ.erase v, (P.w u) ^ 2) / (P.w v) ^ 2) -
        (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2)) := mul_nonneg hdiff_nn hΔ_nn
  set din : Fin m → ℝ := fun v => ((inN P.adj v).card : ℝ)
  set dbar : ℝ := (∑ v : Fin m, din v) / (m : ℝ)
  set σ2 : ℝ := (∑ v : Fin m, (din v - dbar) ^ 2) / (m : ℝ)
  have hσ_eq : ∑ v : Fin m, (din v - dbar) ^ 2 = (m : ℝ) * σ2 := by
    dsimp [σ2]; field_simp [hm_pos.ne']
  have hdrop : (1 / P.q₀ ^ 2 - 1 / (q : ℝ) ^ 2) * ((m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2)) ≤
      (m : ℝ) * (dbar * ((m : ℝ) - 1 - dbar) - σ2) / ((m : ℝ) - 1) := by
    have hrhs_rew : (m : ℝ) * dbar * ((m : ℝ) - 1 - dbar) / ((m : ℝ) - 1) -
        (1 / ((m : ℝ) - 1)) * ∑ v : Fin m, (din v - dbar) ^ 2 =
        (m : ℝ) * (dbar * ((m : ℝ) - 1 - dbar) - σ2) / ((m : ℝ) - 1) := by
      rw [hσ_eq]; field_simp [hm1_pos.ne']
    linarith [hmaster, hsq_nn, hprod_nn, hrhs_rew]
  have hden_pos : 0 < ((m : ℝ) - 1) ^ 2 * ((m : ℝ) - 2) := mul_pos (sq_pos_of_pos hm1_pos) hm2_pos
  rw [le_div_iff₀ hden_pos]
  have hmul := mul_le_mul_of_nonneg_right hdrop hm1_pos.le
  have hl : (1 / P.q₀ ^ 2 - 1 / (q : ℝ) ^ 2) * ((m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2)) * ((m : ℝ) - 1) =
      (m : ℝ) * ((1 / P.q₀ ^ 2 - 1 / (q : ℝ) ^ 2) * (((m : ℝ) - 1) ^ 2 * ((m : ℝ) - 2))) := by ring
  have hr : (m : ℝ) * (dbar * ((m : ℝ) - 1 - dbar) - σ2) / ((m : ℝ) - 1) * ((m : ℝ) - 1) =
      (m : ℝ) * (dbar * ((m : ℝ) - 1 - dbar) - σ2) := by field_simp [hm1_pos.ne']
  nlinarith only [hmul, hl, hr, hm_pos]

/-- **Theorem E2 (Exact Signed Fractional Total-Domination Ceiling — ALL `q ≥ 3`, ALL Irregular Digraphs):**
    For ANY signed vector `z : Fin m → ℝ` solving `A z = 1`:
    `q₀² ≤ ((m - 1) / m) * ((∑ z)² - ∑ z²) ≤ ((m - 1) / m * ∑ z)²`. -/
theorem PurePSDCriticalCore.signed_total_domination_q0_le {q m : ℕ}
    (P : PurePSDCriticalCore q m) (z : Fin m → ℝ)
    (hAz : let _ := P.decAdj; ∀ u : Fin m, matVec (adjMat P.adj) z u = 1) :
    P.q₀ ^ 2 ≤ (((m : ℝ) - 1) / (m : ℝ)) * ((∑ u : Fin m, z u) ^ 2 - ∑ u : Fin m, (z u) ^ 2) := by
  let _ := P.decAdj
  dsimp only at hAz
  have hm4 : 4 ≤ m := by have := P.hq; have := P.hm; omega
  have hm_ge4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm4
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  set s0 : ℝ := P.q₀ * (m : ℝ) / ((m : ℝ) - 1)
  have hpsd := P.hPSD z s0
  rw [normUsqShiftR_eq_normUsqShiftMat,
    normUsqShiftMat_eq_mSubMatFormR_add_sq (by rw [Fintype.card_fin]; omega)] at hpsd
  rw [Fintype.card_fin] at hpsd
  have hsum_Az : ∑ u : Fin m, matVec (adjMat P.adj) z u = (m : ℝ) := by
    simp [hAz]
  have hsum_Az2 : ∑ u : Fin m, (matVec (adjMat P.adj) z u) ^ 2 = (m : ℝ) := by
    simp [hAz]
  rw [hsum_Az] at hpsd
  have hzero_sq : (s0 - P.q₀ * (m : ℝ) / ((m : ℝ) - 1)) ^ 2 = 0 := by
    dsimp only [s0]; ring
  rw [hzero_sq, mul_zero, add_zero] at hpsd
  unfold mSubMatFormR at hpsd
  rw [Fintype.card_fin, hsum_Az2, hsum_Az] at hpsd
  have hdiff : (m : ℝ) - (m : ℝ) ^ 2 / ((m : ℝ) - 1) = -((m : ℝ) / ((m : ℝ) - 1)) := by
    field_simp [hm1_pos.ne']; ring
  rw [hdiff] at hpsd
  have hle : P.q₀ ^ 2 * ((m : ℝ) / ((m : ℝ) - 1)) ≤ (∑ u : Fin m, z u) ^ 2 - ∑ u : Fin m, (z u) ^ 2 := by
    linarith
  have hmul := mul_le_mul_of_nonneg_left hle (div_nonneg hm1_pos.le hm_pos.le)
  have hl : (((m : ℝ) - 1) / (m : ℝ)) * (P.q₀ ^ 2 * ((m : ℝ) / ((m : ℝ) - 1))) = P.q₀ ^ 2 := by
    field_simp [hm_pos.ne', hm1_pos.ne']
  linarith

/-- **Theorem E3 (General All-`q` Out-Regular Sub-Threshold Kill — ARBITRARY Non-Uniform Weights `w`!):**
    NO `r`-out-regular `PurePSDCriticalCore q m` (`r ≥ 1`) can satisfy
    `(m - 1) * (m - 2) < q² * r * (r - 1)`.
    Immediate special cases:
    - `q = 3, m ≤ 3r - 1` (ALL `r ≥ 1`, arbitrary non-uniform weights `w`!),
    - `q = 4, m ≤ 4r - 1` (ALL `r ≥ 1`, arbitrary non-uniform weights `w`!),
    - ALL `q ≥ 3, m ≤ qr - (q - 2)` (ALL `r ≥ 1`, arbitrary non-uniform weights `w`!). -/
theorem PurePSDCriticalCore.no_outRegular_of_sub_threshold {q m r : ℕ}
    (P : PurePSDCriticalCore q m) (hr : 1 ≤ r)
    (hreg : let _ := P.decAdj; ∀ u : Fin m, (outN P.adj u).card = r)
    (hsub : (m - 1) * (m - 2) < q ^ 2 * r * (r - 1)) :
    False := by
  let _ := P.decAdj
  dsimp only at hreg
  have hm4 : 4 ≤ m := by have := P.hq; have := P.hm; omega
  have hm_ge4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm4
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hm2_pos : (0 : ℝ) < (m : ℝ) - 2 := by linarith
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by have := P.hq; omega : 0 < q)
  have hq₀_pos : 0 < P.q₀ := by linarith [P.hq₀_ge]
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hreg_sum : ∀ u : Fin m, ∑ v : Fin m, adjMat P.adj u v = (r : ℝ) := fun u => by
    have h1 : ∑ v : Fin m, adjMat P.adj u v = ((outN P.adj u).card : ℝ) := by
      unfold adjMat outN; rw [Finset.sum_boole]
    rw [h1, hreg u]
  have hq0_le : P.q₀ ≤ ((m : ℝ) - 1) / (r : ℝ) :=
    P.degreeVariance_and_outRegular_q0_le.2.2 r hr hreg_sum
  have hinv_lb : (r : ℝ) ^ 2 / ((m : ℝ) - 1) ^ 2 - 1 / (q : ℝ) ^ 2 ≤ 1 / P.q₀ ^ 2 - 1 / (q : ℝ) ^ 2 := by
    have hsq : P.q₀ ^ 2 ≤ (((m : ℝ) - 1) / (r : ℝ)) ^ 2 := by
      nlinarith [hq0_le, hq₀_pos, div_nonneg hm1_pos.le hr_pos.le]
    have h1 : 1 / (((m : ℝ) - 1) / (r : ℝ)) ^ 2 ≤ 1 / P.q₀ ^ 2 :=
      one_div_le_one_div_of_le (sq_pos_of_pos hq₀_pos) hsq
    have h2 : 1 / (((m : ℝ) - 1) / (r : ℝ)) ^ 2 = (r : ℝ) ^ 2 / ((m : ℝ) - 1) ^ 2 := by
      field_simp [hm1_pos.ne', hr_pos.ne']
    linarith
  have hdbar_eq : (∑ v : Fin m, ((inN P.adj v).card : ℝ)) / (m : ℝ) = (r : ℝ) := by
    have hhand : ∑ v : Fin m, ((inN P.adj v).card : ℝ) = ∑ u : Fin m, ((outN P.adj u).card : ℝ) := by
      have hi : ∀ v, ((inN P.adj v).card : ℝ) = ∑ u : Fin m, adjMat P.adj u v := fun v => by
        unfold adjMat inN; rw [Finset.sum_boole]
      have ho : ∀ u, ((outN P.adj u).card : ℝ) = ∑ v : Fin m, adjMat P.adj u v := fun u => by
        unfold adjMat outN; rw [Finset.sum_boole]
      simp_rw [hi, ho]; exact Finset.sum_comm
    rw [hhand]
    simp_rw [hreg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hm_pos.ne']
  have hinv_ub := P.inv_q0_sq_sub_inv_q_sq_le_avgDeg
  dsimp only at hinv_ub
  rw [hdbar_eq] at hinv_ub
  have hσ_nn : 0 ≤ (∑ v : Fin m, (((inN P.adj v).card : ℝ) - (r : ℝ)) ^ 2) / (m : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hm_pos.le
  have hden_pos : 0 < ((m : ℝ) - 1) ^ 2 * ((m : ℝ) - 2) := mul_pos (sq_pos_of_pos hm1_pos) hm2_pos
  have hcomb : (r : ℝ) ^ 2 / ((m : ℝ) - 1) ^ 2 - 1 / (q : ℝ) ^ 2 ≤
      (r : ℝ) * ((m : ℝ) - 1 - (r : ℝ)) / (((m : ℝ) - 1) ^ 2 * ((m : ℝ) - 2)) := by
    have hdrop : ((r : ℝ) * ((m : ℝ) - 1 - (r : ℝ)) -
        (∑ v : Fin m, (((inN P.adj v).card : ℝ) - (r : ℝ)) ^ 2) / (m : ℝ)) /
        (((m : ℝ) - 1) ^ 2 * ((m : ℝ) - 2)) ≤
        (r : ℝ) * ((m : ℝ) - 1 - (r : ℝ)) / (((m : ℝ) - 1) ^ 2 * ((m : ℝ) - 2)) :=
      div_le_div_of_nonneg_right (by linarith) hden_pos.le
    linarith
  have hclear := mul_le_mul_of_nonneg_right hcomb (mul_pos (sq_pos_of_pos hq_pos) hden_pos).le
  have hl : ((r : ℝ) ^ 2 / ((m : ℝ) - 1) ^ 2 - 1 / (q : ℝ) ^ 2) *
        ((q : ℝ) ^ 2 * (((m : ℝ) - 1) ^ 2 * ((m : ℝ) - 2))) =
      ((q : ℝ) ^ 2 * (r : ℝ) ^ 2 - ((m : ℝ) - 1) ^ 2) * ((m : ℝ) - 2) := by
    field_simp [hm1_pos.ne', hq_pos.ne']
  have hr' : (r : ℝ) * ((m : ℝ) - 1 - (r : ℝ)) / (((m : ℝ) - 1) ^ 2 * ((m : ℝ) - 2)) *
        ((q : ℝ) ^ 2 * (((m : ℝ) - 1) ^ 2 * ((m : ℝ) - 2))) =
      (q : ℝ) ^ 2 * (r : ℝ) * ((m : ℝ) - 1 - (r : ℝ)) := by
    field_simp [hm1_pos.ne', hm2_pos.ne']
  have hfac : ((q : ℝ) ^ 2 * (r : ℝ) ^ 2 - ((m : ℝ) - 1) ^ 2) * ((m : ℝ) - 2) -
      (q : ℝ) ^ 2 * (r : ℝ) * ((m : ℝ) - 1 - (r : ℝ)) =
      ((m : ℝ) - 1) * ((q : ℝ) ^ 2 * (r : ℝ) * ((r : ℝ) - 1) - ((m : ℝ) - 1) * ((m : ℝ) - 2)) := by ring
  have hsub_r : ((m : ℝ) - 1) * ((m : ℝ) - 2) < (q : ℝ) ^ 2 * (r : ℝ) * ((r : ℝ) - 1) := by
    have h1 : (((m - 1) * (m - 2) : ℕ) : ℝ) < ((q ^ 2 * r * (r - 1) : ℕ) : ℝ) := by
      exact_mod_cast hsub
    push_cast [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_sub (by omega : 2 ≤ m),
      Nat.cast_sub hr] at h1
    exact h1
  nlinarith only [hclear, hl, hr', hfac, hsub_r, hm1_pos]

/-- Immediate `q = 3, m ≤ 3r - 1` non-uniform kill (ALL `r ≥ 1`). -/
theorem PurePSDCriticalCore.no_outRegular_le_3r_sub_one {m r : ℕ}
    (P : PurePSDCriticalCore 3 m) (hr : 1 ≤ r) (hm : m ≤ 3 * r - 1)
    (hreg : let _ := P.decAdj; ∀ u : Fin m, (outN P.adj u).card = r) :
    False := by
  have hm4 : 4 ≤ m := by have := P.hm; omega
  have hr2 : 2 ≤ r := by omega
  apply P.no_outRegular_of_sub_threshold hr hreg
  have h1 : (m - 1) * (m - 2) ≤ (3 * r - 2) * (3 * r - 3) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h2 : (3 * r - 2) * (3 * r - 3) < 3 ^ 2 * r * (r - 1) := by
    zify [show 2 ≤ 3 * r by omega, show 3 ≤ 3 * r by omega, hr]
    nlinarith
  omega

/-- Immediate `q = 4, m ≤ 4r - 1` non-uniform kill (ALL `r ≥ 1`). -/
theorem PurePSDCriticalCore.no_outRegular_le_4r_sub_one {m r : ℕ}
    (P : PurePSDCriticalCore 4 m) (hr : 1 ≤ r) (hm : m ≤ 4 * r - 1)
    (hreg : let _ := P.decAdj; ∀ u : Fin m, (outN P.adj u).card = r) :
    False := by
  have hm5 : 5 ≤ m := by have := P.hm; omega
  have hr2 : 2 ≤ r := by omega
  apply P.no_outRegular_of_sub_threshold hr hreg
  have h1 : (m - 1) * (m - 2) ≤ (4 * r - 2) * (4 * r - 3) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h2 : (4 * r - 2) * (4 * r - 3) < 4 ^ 2 * r * (r - 1) := by
    zify [show 2 ≤ 4 * r by omega, show 3 ≤ 4 * r by omega, hr]
    nlinarith
  omega

/-- **Theorem E4 (Exact Near-Uniformity `m * ‖w‖² ≤ 1 + 5 / (3m)` on `r`-Out-Regular `m = 3r`, ALL `r ≥ 6`):**
    On any `r`-out-regular `PurePSDCriticalCore 3 (3 * r)` (`r ≥ 6`), the leading `O(m²)` terms of
    AM-GM 1-vertex deletion cancel identically, leaving exact slack `(2/9) m`, which forces
    `Δ_AMGM(w) ≤ m(m - 1)` and hence `m * ‖w‖² ≤ 1 + 5 / (3 * m)` for arbitrary non-uniform `w`! -/
theorem PurePSDCriticalCore.mW2_bound_of_outRegular_3r {m r : ℕ}
    (P : PurePSDCriticalCore 3 m) (hm : m = 3 * r) (hr : 6 ≤ r)
    (hreg : let _ := P.decAdj; ∀ u : Fin m, (outN P.adj u).card = r) :
    (m : ℝ) * (∑ u : Fin m, (P.w u) ^ 2) ≤ 1 + 5 / (3 * (m : ℝ)) := by
  let _ := P.decAdj
  dsimp only at hreg
  have hm18 : 18 ≤ m := by omega
  have hm_ge18 : (18 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm18
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hm2_pos : (0 : ℝ) < (m : ℝ) - 2 := by linarith
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hq₀_pos : 0 < P.q₀ := by linarith [P.hq₀_ge]
  have hm_eq : (m : ℝ) = 3 * (r : ℝ) := by exact_mod_cast hm
  have hreg_sum : ∀ u : Fin m, ∑ v : Fin m, adjMat P.adj u v = (r : ℝ) := fun u => by
    have h1 : ∑ v : Fin m, adjMat P.adj u v = ((outN P.adj u).card : ℝ) := by
      unfold adjMat outN; rw [Finset.sum_boole]
    rw [h1, hreg u]
  have hq0_le : P.q₀ ≤ ((m : ℝ) - 1) / (r : ℝ) :=
    P.degreeVariance_and_outRegular_q0_le.2.2 r (by omega) hreg_sum
  have hdiff_lb : (2 * (m : ℝ) - 1) / (9 * ((m : ℝ) - 1) ^ 2) ≤ 1 / P.q₀ ^ 2 - 1 / (3 : ℝ) ^ 2 := by
    have hsq : P.q₀ ^ 2 ≤ (((m : ℝ) - 1) / (r : ℝ)) ^ 2 := by
      nlinarith [hq0_le, hq₀_pos, div_nonneg hm1_pos.le hr_pos.le]
    have h1 : 1 / (((m : ℝ) - 1) / (r : ℝ)) ^ 2 ≤ 1 / P.q₀ ^ 2 :=
      one_div_le_one_div_of_le (sq_pos_of_pos hq₀_pos) hsq
    have h2 : 1 / (((m : ℝ) - 1) / (r : ℝ)) ^ 2 - 1 / (3 : ℝ) ^ 2 =
        (2 * (m : ℝ) - 1) / (9 * ((m : ℝ) - 1) ^ 2) := by
      rw [hm_eq]; field_simp [hr_pos.ne', (by linarith : 3 * (r : ℝ) - 1 ≠ 0)]; ring
    linarith
  have hdbar_eq : (∑ v : Fin m, ((inN P.adj v).card : ℝ)) / (m : ℝ) = (r : ℝ) := by
    have hhand : ∑ v : Fin m, ((inN P.adj v).card : ℝ) = ∑ u : Fin m, ((outN P.adj u).card : ℝ) := by
      have hi : ∀ v, ((inN P.adj v).card : ℝ) = ∑ u : Fin m, adjMat P.adj u v := fun v => by
        unfold adjMat inN; rw [Finset.sum_boole]
      have ho : ∀ u, ((outN P.adj u).card : ℝ) = ∑ v : Fin m, adjMat P.adj u v := fun u => by
        unfold adjMat outN; rw [Finset.sum_boole]
      simp_rw [hi, ho]; exact Finset.sum_comm
    rw [hhand]
    simp_rw [hreg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hm_pos.ne']
  have hmaster := P.amgm_oneVertexDeletion_master
  dsimp only at hmaster
  rw [hdbar_eq] at hmaster
  set Δ : ℝ := (∑ v : Fin m,
      ((∑ u ∈ Finset.univ.erase v, P.w u) ^ 2 - ∑ u ∈ Finset.univ.erase v, (P.w u) ^ 2) / (P.w v) ^ 2) -
      (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2)
  have hΔ_nn : 0 ≤ Δ := (amgm_delta_identities (by omega : 3 ≤ m) P.w P.hw_pos P.hw_sum).1
  have hsq_nn : 0 ≤ (((m : ℝ) - 1) / ((m : ℝ) - 2)) *
      ∑ v : Fin m, (P.r v / (P.q₀ * P.w v) - ((inN P.adj v).card : ℝ) / ((m : ℝ) - 1)) ^ 2 :=
    mul_nonneg (div_nonneg hm1_pos.le hm2_pos.le) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hvar_nn : 0 ≤ (1 / ((m : ℝ) - 1)) * ∑ v : Fin m, (((inN P.adj v).card : ℝ) - (r : ℝ)) ^ 2 :=
    mul_nonneg (one_div_nonneg.mpr hm1_pos.le) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hbase_nn : 0 ≤ (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) + Δ := by
    have : 0 ≤ (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) := by positivity
    linarith
  have hle_m : (2 * (m : ℝ) - 1) / (9 * ((m : ℝ) - 1) ^ 2) *
      ((m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) + Δ) ≤
      (m : ℝ) * (r : ℝ) * ((m : ℝ) - 1 - (r : ℝ)) / ((m : ℝ) - 1) := by
    have h1 := mul_le_mul_of_nonneg_right hdiff_lb hbase_nn
    have hcast : ((3 : ℕ) : ℝ) = (3 : ℝ) := by norm_num
    rw [hcast] at hmaster
    linarith
  have hslack : (m : ℝ) * (r : ℝ) * ((m : ℝ) - 1 - (r : ℝ)) / ((m : ℝ) - 1) -
      (2 * (m : ℝ) - 1) / (9 * ((m : ℝ) - 1) ^ 2) * ((m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2)) =
      (2 / 9 : ℝ) * (m : ℝ) := by
    rw [hm_eq]; field_simp [(by linarith : 3 * (r : ℝ) - 1 ≠ 0)]; ring
  have hΔ_bound : (2 * (m : ℝ) - 1) / (9 * ((m : ℝ) - 1) ^ 2) * Δ ≤ (2 / 9 : ℝ) * (m : ℝ) := by
    linarith [hle_m, hslack]
  have hΔ_le : Δ ≤ (m : ℝ) * ((m : ℝ) - 1) := by
    have hmul := mul_le_mul_of_nonneg_right hΔ_bound (by positivity : (0 : ℝ) ≤ 9 * ((m : ℝ) - 1) ^ 2)
    have hl : (2 * (m : ℝ) - 1) / (9 * ((m : ℝ) - 1) ^ 2) * Δ * (9 * ((m : ℝ) - 1) ^ 2) =
        (2 * (m : ℝ) - 1) * Δ := by field_simp [hm1_pos.ne']
    have hr' : (2 / 9 : ℝ) * (m : ℝ) * (9 * ((m : ℝ) - 1) ^ 2) = 2 * (m : ℝ) * ((m : ℝ) - 1) ^ 2 := by ring
    have h2 : (2 * (m : ℝ) - 1) * Δ ≤ (2 * (m : ℝ) - 1) * ((m : ℝ) * ((m : ℝ) - 1)) := by
      have hgap : 2 * (m : ℝ) * ((m : ℝ) - 1) ^ 2 ≤ (2 * (m : ℝ) - 1) * ((m : ℝ) * ((m : ℝ) - 1)) := by
        nlinarith only [hm_ge18]
      linarith
    nlinarith only [h2, hm_ge18]
  exact mW2_bound_of_amgm_delta hm18 P.w P.hw_pos P.hw_sum hΔ_le

/-- **Theorem E5 (Complete Non-Uniform Spectral Refutation of `r`-Out-Regular `m = 3r`, ALL `r ≥ 7`!):**
    NO `r`-out-regular `3`-free `PurePSDCriticalCore 3 (3 * r)` (`r ≥ 7`) exists for ANY
    (possibly non-uniform!) positive weights `w, r`, ANY in-degree sequence (NO in-regularity!),
    NO edge-maximality `hmax`, NO normality, and NO Seymour! -/
theorem PurePSDCriticalCore.no_outRegular_3r_nonuniform_of_r_ge_7 {m r : ℕ}
    (P : PurePSDCriticalCore 3 m) (hm : m = 3 * r) (hr : 7 ≤ r)
    (hreg : let _ := P.decAdj; ∀ u : Fin m, (outN P.adj u).card = r) :
    False := by
  let _ := P.decAdj
  dsimp only at hreg
  subst hm
  have hm21 : 21 ≤ 3 * r := by omega
  have hm2 : 2 ≤ 3 * r := by omega
  have hm_pos : (0 : ℝ) < ((3 * r : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 3 * r)
  have hm1_pos : (0 : ℝ) < ((3 * r : ℕ) : ℝ) - 1 := by
    have : (21 : ℝ) ≤ ((3 * r : ℕ) : ℝ) := by exact_mod_cast hm21
    linarith
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hq₀_pos : 0 < P.q₀ := by linarith [P.hq₀_ge]
  -- Step 1: Out-regular threshold ceiling `q₀ ≤ (m - 1) / r` ⇒ `γ ≥ (2m - 1) / (m - 1)²`.
  let A : Matrix (Fin (3 * r)) (Fin (3 * r)) ℝ := Matrix.of (adjMat P.adj)
  have hrow : ∀ u : Fin (3 * r), ∑ v : Fin (3 * r), A u v = (r : ℝ) := fun u => by
    have h1 : ∑ v : Fin (3 * r), adjMat P.adj u v = ((outN P.adj u).card : ℝ) := by
      unfold adjMat outN; rw [Finset.sum_boole]
    simpa [A] using h1.trans (by exact_mod_cast hreg u)
  have hq0_le : P.q₀ ≤ (((3 * r : ℕ) : ℝ) - 1) / (r : ℝ) :=
    P.degreeVariance_and_outRegular_q0_le.2.2 r (by omega) (fun u => hrow u)
  set c : ℝ := ((3 : ℕ) : ℝ) ^ 2 / P.q₀ ^ 2
  set γ : ℝ := c - 1
  have hc_pos : 0 < c := div_pos (by norm_num) (sq_pos_of_pos hq₀_pos)
  have hγ_lb : (2 * ((3 * r : ℕ) : ℝ) - 1) / (((3 * r : ℕ) : ℝ) - 1) ^ 2 ≤ γ := by
    have hsq : P.q₀ ^ 2 ≤ ((((3 * r : ℕ) : ℝ) - 1) / (r : ℝ)) ^ 2 := by
      nlinarith [hq0_le, hq₀_pos, div_nonneg hm1_pos.le hr_pos.le]
    have h1 : 9 / ((((3 * r : ℕ) : ℝ) - 1) / (r : ℝ)) ^ 2 ≤ c := by
      dsimp only [c]
      have h3sq : ((3 : ℕ) : ℝ) ^ 2 = 9 := by norm_num
      rw [h3sq]
      exact div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hq₀_pos) hsq
    have h2 : 9 / ((((3 * r : ℕ) : ℝ) - 1) / (r : ℝ)) ^ 2 - 1 =
        (2 * ((3 * r : ℕ) : ℝ) - 1) / (((3 * r : ℕ) : ℝ) - 1) ^ 2 := by
      have hm_eq : ((3 * r : ℕ) : ℝ) = 3 * (r : ℝ) := by push_cast; ring
      rw [hm_eq]; field_simp [hr_pos.ne', (by linarith : 3 * (r : ℝ) - 1 ≠ 0)]; ring
    linarith
  have hγ_pos : 0 < γ :=
    lt_of_lt_of_le (div_pos (by linarith) (sq_pos_of_pos hm1_pos)) hγ_lb
  -- Step 2: Near-uniformity `m * W2 ≤ 1 + 5 / (3 * m)` ⇒ `K_inv ≤ 11 / 2`!
  set W2 : ℝ := ∑ u : Fin (3 * r), (P.w u) ^ 2
  have hW2_ub : ((3 * r : ℕ) : ℝ) * W2 ≤ 1 + 5 / (3 * ((3 * r : ℕ) : ℝ)) :=
    P.mW2_bound_of_outRegular_3r rfl (by omega) hreg
  have hW2_lb : 1 ≤ ((3 * r : ℕ) : ℝ) * W2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (3 * r))) (fun _ => (1 : ℝ)) P.w
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, P.hw_sum] at hcs
    linarith
  have hW2_pos : 0 < W2 := by nlinarith only [hW2_lb, hm_pos]
  have hK_ub : 9 * ((1 - 1 / (((3 * r : ℕ) : ℝ) * W2)) / (γ + 1) + W2 / (γ * (1 - W2))) ≤ 11 / 2 :=
    K_inv_le_eleven_halves hm21 hW2_lb hW2_ub hγ_lb
  -- Step 3: Orthonormal basis `Q` of `1⊥`, `B_red = Qᵀ * A * Q`, Frobenius & trace identities!
  obtain ⟨Q, hQTQ, hQQT, hQ_col⟩ := EllipsoidSpectral.exists_orthonormal_compl_ones hm2
  let J : Matrix (Fin (3 * r)) (Fin (3 * r)) ℝ := Matrix.of fun _ _ => (1 : ℝ)
  let B_red : Matrix (Fin (3 * r - 1)) (Fin (3 * r - 1)) ℝ := Qᵀ * A * Q
  have hQTJ : Qᵀ * J = 0 := by
    ext p j; rw [Matrix.mul_apply]; simp [J, Matrix.transpose_apply, hQ_col p]
  have hAJ : A * J = (r : ℝ) • J := by
    ext i j; simp [Matrix.mul_apply, J, hrow i]
  have hAkJ : ∀ k : ℕ, A ^ k * J = ((r : ℝ) ^ k) • J := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Matrix.mul_assoc, ih, Matrix.mul_smul, hAJ, smul_smul, pow_succ',
        mul_comm ((r : ℝ) ^ k) (r : ℝ)]
  have hQTA_QQT : Qᵀ * A * (Q * Qᵀ) = Qᵀ * A := by
    rw [hQQT, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_assoc, hAJ, Matrix.mul_smul,
      hQTJ, smul_zero, smul_zero, sub_zero]
  have hBred_pow : ∀ k : ℕ, 1 ≤ k → B_red ^ k = Qᵀ * A ^ k * Q := by
    intro k hk
    obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
    induction k' with
    | zero => simp [B_red]
    | succ n ih =>
      have hprev := ih (by omega)
      rw [pow_succ, hprev]
      dsimp only [B_red]
      calc Qᵀ * A ^ (n + 1) * Q * (Qᵀ * A * Q)
          = Qᵀ * A ^ (n + 1) * (Q * Qᵀ) * A * Q := by simp only [Matrix.mul_assoc]
        _ = Qᵀ * A ^ (n + 1) * A * Q := by
            have h1 : Qᵀ * A ^ (n + 1) * (Q * Qᵀ) = Qᵀ * A ^ (n + 1) := by
              rw [hQQT, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_assoc,
                hAkJ (n + 1), Matrix.mul_smul, hQTJ, smul_zero, smul_zero, sub_zero]
            rw [h1]
        _ = Qᵀ * A ^ (n + 1 + 1) * Q := by rw [Matrix.mul_assoc (Qᵀ), ← pow_succ]
  have hBred_tr3 : (B_red ^ 3).trace = -((r : ℝ) ^ 3) := by
    rw [hBred_pow 3 (by decide), Matrix.trace_mul_cycle, hQQT, Matrix.sub_mul, Matrix.one_mul,
      Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
    rw [Matrix.trace_mul_comm (Matrix.of fun _ _ : Fin (3 * r) => (1 : ℝ)) (A ^ 3)]
    change (A ^ 3).trace - 1 / ((3 * r : ℕ) : ℝ) * (A ^ 3 * J).trace = -((r : ℝ) ^ 3)
    rw [hAkJ 3, Matrix.trace_smul, smul_eq_mul]
    have htr3 : (A ^ 3).trace = 0 := isQFree_trace_pow_eq_zero P.hfree (by decide) (by decide)
    have htrJ : J.trace = ((3 * r : ℕ) : ℝ) := by simp [Matrix.trace, J]
    rw [htr3, htrJ]
    field_simp [hm_pos.ne']; ring
  -- Frobenius norm `‖B_red‖_F² ≤ 2 * r²` (ZERO in-regularity needed!):
  have hBred_frob : ∑ p₁ : Fin (3 * r - 1), ∑ p₂ : Fin (3 * r - 1), (B_red p₁ p₂) ^ 2 ≤ 2 * (r : ℝ) ^ 2 := by
    have hf1 : ∑ p₁ : Fin (3 * r - 1), ∑ p₂ : Fin (3 * r - 1), (B_red p₁ p₂) ^ 2 = (B_redᵀ * B_red).trace := by
      rw [Matrix.trace]
      have : ∀ p₂, Matrix.diag (B_redᵀ * B_red) p₂ = ∑ p₁, (B_red p₁ p₂) ^ 2 := fun p₂ => by
        rw [Matrix.diag_apply, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun p₁ _ => by rw [Matrix.transpose_apply]; ring
      simp_rw [this]; exact Finset.sum_comm
    have hf2 : (B_redᵀ * B_red).trace ≤ (Qᵀ * (Aᵀ * A) * Q).trace := by
      have hsub_tr : (Qᵀ * (Aᵀ * A) * Q).trace - (B_redᵀ * B_red).trace =
          (1 / ((3 * r : ℕ) : ℝ)) * (Qᵀ * Aᵀ * J * A * Q).trace := by
        have h1 : B_redᵀ * B_red = Qᵀ * Aᵀ * (Q * Qᵀ) * A * Q := by
          dsimp only [B_red]
          rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
          simp only [Matrix.mul_assoc]
        rw [h1, hQQT]
        have h2 : Qᵀ * Aᵀ * (1 - (1 / ((3 * r : ℕ) : ℝ)) • J) * A * Q =
            Qᵀ * (Aᵀ * A) * Q - (1 / ((3 * r : ℕ) : ℝ)) • (Qᵀ * Aᵀ * J * A * Q) := by
          rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_smul,
            Matrix.smul_mul, Matrix.smul_mul]
          simp only [Matrix.mul_assoc]
        rw [h2, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]; ring
      have hnn : 0 ≤ (Qᵀ * Aᵀ * J * A * Q).trace := by
        rw [Matrix.trace]
        refine Finset.sum_nonneg fun p _ => ?_
        have heq : Matrix.diag (Qᵀ * Aᵀ * J * A * Q) p = (∑ i : Fin (3 * r), (A * Q) i p) ^ 2 := by
          rw [Matrix.diag_apply]
          have hassoc : Qᵀ * Aᵀ * J * A * Q = (A * Q)ᵀ * (J * (A * Q)) := by
            rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
          rw [hassoc, Matrix.mul_apply]
          have ht : ∀ i, (A * Q)ᵀ p i * (J * (A * Q)) i p = (A * Q) i p * ∑ k, (A * Q) k p := fun i => by
            rw [Matrix.transpose_apply]; congr 1; rw [Matrix.mul_apply]; simp [J]
          simp_rw [ht, ← Finset.sum_mul, sq]
        rw [heq]; exact sq_nonneg _
      linarith [mul_nonneg (one_div_nonneg.mpr hm_pos.le) hnn]
    have hf3 : (Qᵀ * (Aᵀ * A) * Q).trace = 2 * (r : ℝ) ^ 2 := by
      rw [Matrix.trace_mul_cycle, hQQT, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul,
        Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
      rw [Matrix.trace_mul_comm (Matrix.of fun _ _ : Fin (3 * r) => (1 : ℝ)) (Aᵀ * A)]
      change (Aᵀ * A).trace - 1 / ((3 * r : ℕ) : ℝ) * (Aᵀ * A * J).trace = 2 * (r : ℝ) ^ 2
      have htrAA : (Aᵀ * A).trace = ((3 * r : ℕ) : ℝ) * (r : ℝ) := by
        rw [Matrix.trace]
        have h1 : ∀ j, Matrix.diag (Aᵀ * A) j = ∑ i, A i j := fun j => by
          rw [Matrix.diag_apply, Matrix.mul_apply]
          refine Finset.sum_congr rfl fun i _ => by
            rw [Matrix.transpose_apply]; dsimp [A, adjMat]; split_ifs <;> norm_num
        simp_rw [h1]; rw [Finset.sum_comm]; simp [hrow]
      have htrAAJ : (Aᵀ * A * J).trace = ((3 * r : ℕ) : ℝ) * (r : ℝ) ^ 2 := by
        rw [Matrix.mul_assoc, hAJ, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
        have htrATJ : (Aᵀ * J).trace = ((3 * r : ℕ) : ℝ) * (r : ℝ) := by
          rw [Matrix.trace]
          have h1 : ∀ j, Matrix.diag (Aᵀ * J) j = ∑ i, A i j := fun j => by
            rw [Matrix.diag_apply, Matrix.mul_apply]; simp [J, Matrix.transpose_apply]
          simp_rw [h1]; rw [Finset.sum_comm]; simp [hrow]
        rw [htrATJ]; ring
      rw [htrAA, htrAAJ]
      have hm_eq : ((3 * r : ℕ) : ℝ) = 3 * (r : ℝ) := by push_cast; ring
      rw [hm_eq]; field_simp [hr_pos.ne']; ring
    linarith
  -- Step 4: Non-uniform `B_red⁻¹` Frobenius-trace bound `‖N_red‖_F² ≤ 11 / 2`!
  obtain ⟨k₀, hk₀, hk_pos, hharm, _⟩ := P.harmonic_eig_and_gap_bound
  have hμ_nn : ∀ k : Fin (3 * r), 0 ≤ P.mSubMat_isHermitian.eigenvalues k := fun k => by
    by_cases hk : k = k₀
    · rw [hk, hk₀]
    · exact (hk_pos k hk).le
  have hck0_sq : (∑ i : Fin (3 * r), (P.mSubMat_isHermitian.eigenvectorBasis k₀).ofLp i) ^ 2 = 1 / W2 :=
    EllipsoidSpectral.kernel_unit_vec_sum_sq P.mSubMat P.mSubMat_isHermitian k₀ hk₀
      P.w P.hw_sum hW2_pos (fun x => by rw [P.mSubMat_quad_eq x]; exact P.ker_eq_span_w x)
  have hdom : ∀ y : Fin (3 * r - 1) → ℝ,
      let z : Fin (3 * r) → ℝ := Q *ᵥ y
      c * (∑ i, ∑ j, z i * P.mSubMat i j * z j) + (γ + 1) * (∑ i, (z i) ^ 2) ≤
        9 * ∑ p : Fin (3 * r - 1), ((B_red *ᵥ y) p) ^ 2 := by
    intro y z
    rw [P.mSubMat_quad_eq z]
    have hz_sum : ∑ i : Fin (3 * r), z i = 0 := by
      dsimp only [z, Matrix.mulVec, dotProduct]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun p _ => by rw [← Finset.sum_mul, hQ_col p, zero_mul]
    have hlhs_eq : c * mSubMatFormR (adjMat P.adj) P.q₀ z + (γ + 1) * ∑ i, (z i) ^ 2 =
        9 * ((∑ k : Fin (3 * r), (matVec (adjMat P.adj) z k) ^ 2) -
          (∑ k : Fin (3 * r), matVec (adjMat P.adj) z k) ^ 2 / (((3 * r : ℕ) : ℝ) - 1)) := by
      unfold mSubMatFormR; rw [Fintype.card_fin, hz_sum]
      dsimp only [c, γ]; norm_num; field_simp [hq₀_pos.ne']; ring
    have hrhs_eq : ∑ p : Fin (3 * r - 1), ((B_red *ᵥ y) p) ^ 2 =
        (∑ k : Fin (3 * r), (matVec (adjMat P.adj) z k) ^ 2) -
          (∑ k : Fin (3 * r), matVec (adjMat P.adj) z k) ^ 2 / ((3 * r : ℕ) : ℝ) := by
      have hBy : B_red *ᵥ y = Qᵀ *ᵥ (A *ᵥ z) := by
        dsimp only [B_red, z]; rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      have hAz_eq : A *ᵥ z = matVec (adjMat P.adj) z := funext fun k => rfl
      rw [hBy, hAz_eq]
      set v : Fin (3 * r) → ℝ := matVec (adjMat P.adj) z
      have h1 : ∑ p : Fin (3 * r - 1), ((Qᵀ *ᵥ v) p) ^ 2 = dotProduct v ((Q * Qᵀ) *ᵥ v) := by
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
        simp only [dotProduct, Matrix.vecMul, Matrix.mulVec]
        refine Finset.sum_congr rfl fun p _ => ?_
        have h1' : ∑ i, v i * Q i p = ∑ i, Qᵀ p i * v i :=
          Finset.sum_congr rfl fun i _ => mul_comm _ _
        rw [h1', sq]
      rw [h1, hQQT, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul]
      have hvv : dotProduct v v = ∑ k, (v k) ^ 2 := by
        simp only [dotProduct]; refine Finset.sum_congr rfl fun k _ => by ring
      have hvJv : dotProduct v ((Matrix.of fun _ _ : Fin (3 * r) => (1 : ℝ)) *ᵥ v) = (∑ k, v k) ^ 2 := by
        simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, one_mul, ← Finset.sum_mul, sq]
      rw [hvv, hvJv]; ring
    rw [hlhs_eq, hrhs_eq]
    have hdiv_le : (∑ k : Fin (3 * r), matVec (adjMat P.adj) z k) ^ 2 / ((3 * r : ℕ) : ℝ) ≤
        (∑ k : Fin (3 * r), matVec (adjMat P.adj) z k) ^ 2 / (((3 * r : ℕ) : ℝ) - 1) :=
      div_le_div_of_nonneg_left (sq_nonneg _) hm1_pos (by linarith)
    linarith
  obtain ⟨N_red, hBN, hN_frob⟩ :=
    EllipsoidSpectral.Bred_inv_frob_le_of_G_dom hm2 P.mSubMat P.mSubMat_isHermitian k₀ hk₀ hμ_nn
      c γ W2 hc_pos hγ_pos hck0_sq Q hQTQ hQQT B_red hdom
  have hN_le : ∑ p₁ : Fin (3 * r - 1), ∑ p₂ : Fin (3 * r - 1), (N_red p₁ p₂) ^ 2 ≤ 11 / 2 := by
    have h1 : 9 * ((1 - 1 / (((3 * r : ℕ) : ℝ) * W2)) / (γ + 1) +
        ∑ k ∈ Finset.univ.erase k₀, 1 / (c * P.mSubMat_isHermitian.eigenvalues k + γ)) ≤
        9 * ((1 - 1 / (((3 * r : ℕ) : ℝ) * W2)) / (γ + 1) + W2 / (γ * (1 - W2))) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl hharm) (by norm_num)
    linarith
  -- Step 5: Complex Schur on `B_red` + `quintic_spectral_contradiction_r_ge_7`!
  let B_redC : Matrix (Fin (3 * r - 1)) (Fin (3 * r - 1)) ℂ := B_red.map Complex.ofRealHom
  let N_redC : Matrix (Fin (3 * r - 1)) (Fin (3 * r - 1)) ℂ := N_red.map Complex.ofRealHom
  obtain ⟨U, T, hU, hT, hUMU⟩ := ComplexSchur.exists_unitary_upperTriangular B_redC
  have hBNC : B_redC * N_redC = 1 := by
    have := congrArg (Matrix.map · Complex.ofRealHom) hBN
    simpa [B_redC, N_redC, Matrix.map_mul, Matrix.map_one] using this
  obtain ⟨hdiag_ne, hschur_inv⟩ := ComplexSchur.schur_inv_frobenius_le hU hT hUMU hBNC
  have hschur_fwd := ComplexSchur.schur_frobenius_le hU hUMU
  have hd_pos : ∀ j : Fin (3 * r - 1), 0 < ‖T j j‖ := fun j => norm_pos_iff.mpr (hdiag_ne j)
  have hd_sq : ∑ j : Fin (3 * r - 1), ‖T j j‖ ^ 2 ≤ 2 * (r : ℝ) ^ 2 := by
    have hnorm_eq : ∑ i : Fin (3 * r - 1), ∑ j : Fin (3 * r - 1), ‖B_redC i j‖ ^ 2 =
        ∑ i : Fin (3 * r - 1), ∑ j : Fin (3 * r - 1), (B_red i j) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp [B_redC, Complex.norm_real]
    linarith [hschur_fwd, hnorm_eq, hBred_frob]
  have hd_inv : ∑ j : Fin (3 * r - 1), (‖T j j‖ ^ 2)⁻¹ ≤ 11 / 2 := by
    have hnorm_eq : ∑ i : Fin (3 * r - 1), ∑ j : Fin (3 * r - 1), ‖N_redC i j‖ ^ 2 =
        ∑ i : Fin (3 * r - 1), ∑ j : Fin (3 * r - 1), (N_red i j) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp [N_redC, Complex.norm_real]
    linarith [hschur_inv, hnorm_eq, hN_le]
  have hd_cube : ∑ j : Fin (3 * r - 1), (T j j) ^ 3 = -((r : ℂ) ^ 3) := by
    rw [← ComplexSchur.trace_pow_eq_sum_diag hU hT hUMU 3]
    have hmap : (B_redC ^ 3).trace = ((B_red ^ 3).trace : ℂ) := by
      have hpow : B_redC ^ 3 = (B_red ^ 3).map Complex.ofRealHom := by
        simp [B_redC, pow_succ, Matrix.map_mul]
      rw [hpow, Matrix.trace, Matrix.trace]; simp [Complex.ofReal_sum]
    rw [hmap, hBred_tr3]; push_cast; ring
  exact quintic_spectral_contradiction_r_ge_7 hr (fun j => T j j) hd_pos hd_sq hd_inv hd_cube

/-- **Helper (Arc-Trimming + Uniform Failure Witness):**
    Given a `q`-free digraph `adj` on `Fin m` (`3 ≤ q < m`) with `∀ u, r ≤ (outN adj u).card`
    and `m ≤ q * r`, trimming each vertex's out-neighborhood to size `r` yields an `r`-out-regular
    `q`-free spanning subgraph `adj'` that fails `MSubFracCopos q m` (witnessed by uniform `x = 1/m`). -/
private lemma exists_outRegular_fail_of_minOutDeg {q m r : ℕ} (hq3 : 3 ≤ q) (hmq : q < m)
    (_hr : 1 ≤ r) (hm_le : m ≤ q * r)
    (adj : Fin m → Fin m → Prop) [DecidableRel adj] (hfree : IsQFree adj q)
    (hdeg : ∀ u : Fin m, r ≤ (outN adj u).card) :
    ∃ (adj' : Fin m → Fin m → Prop) (_ : DecidableRel adj'),
      IsQFree adj' q ∧
      (∀ u : Fin m, (outN adj' u).card = r) ∧
      ∃ A ∈ matBox adj', ∃ x ∈ simplex m, mSubMatForm A q x < 0 := by
  classical
  have hsub_ex : ∀ u : Fin m, ∃ S : Finset (Fin m), S ⊆ outN adj u ∧ S.card = r :=
    fun u => Finset.exists_subset_card_eq (hdeg u)
  choose S hS_sub hS_card using hsub_ex
  let adj' : Fin m → Fin m → Prop := fun u v => v ∈ S u
  have hmono : ∀ u v, adj' u v → adj u v := fun u v huv => mem_outN.mp (hS_sub u huv)
  have hfree' : IsQFree adj' q := isQFree_mono hmono hfree
  have hout' : ∀ u : Fin m, (outN adj' u).card = r := fun u => by
    have heq : outN adj' u = S u := by ext v; simp [outN, adj']
    rw [heq]; exact hS_card u
  let x : Fin m → ℝ := fun _ => 1 / (m : ℝ)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 4 ≤ m)
    linarith
  have hx_simp : x ∈ simplex m :=
    ⟨fun _ => div_nonneg zero_le_one hm_pos.le, by simp [x, hm_pos.ne']⟩
  have hneg : mSubMatForm (adjMat adj') q x < 0 := by
    unfold mSubMatForm
    rw [Fintype.card_fin]
    have hmv : ∀ u : Fin m, matVec (adjMat adj') x u = (r : ℝ) / (m : ℝ) := fun u => by
      rw [matVec_adjMat_eq_outN]
      simp [x, hout' u, div_eq_mul_inv]
    simp_rw [hmv, x]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hm_le_r : (m : ℝ) ≤ (q : ℝ) * (r : ℝ) := by exact_mod_cast hm_le
    have hval : (q : ℝ) ^ 2 * ((m : ℝ) * ((r : ℝ) / (m : ℝ)) ^ 2 -
        ((m : ℝ) * ((r : ℝ) / (m : ℝ))) ^ 2 / ((m : ℝ) - 1)) +
        (((m : ℝ) * (1 / (m : ℝ))) ^ 2 - (m : ℝ) * (1 / (m : ℝ)) ^ 2) =
        (((m : ℝ) - 1) ^ 2 - (q : ℝ) ^ 2 * (r : ℝ) ^ 2) / ((m : ℝ) * ((m : ℝ) - 1)) := by
      field_simp [hm_pos.ne', hm1_pos.ne']; ring
    rw [hval]
    have hnum_neg : ((m : ℝ) - 1) ^ 2 - (q : ℝ) ^ 2 * (r : ℝ) ^ 2 < 0 := by
      have : (m : ℝ) ^ 2 ≤ (q : ℝ) ^ 2 * (r : ℝ) ^ 2 := by nlinarith
      nlinarith
    exact div_neg_of_neg_of_pos hnum_neg (mul_pos hm_pos hm1_pos)
  exact ⟨adj', inferInstance, hfree', hout', adjMat adj', adjMat_mem_matBox adj', x, hx_simp, hneg⟩

/-- **MASTER THEOREM E6 (Zero-Exception 1-Step Leap from `Φ_3` to Literal `CH(3)` — ALL `r ≥ 1`, ALL `m ≥ 1`!):**
    If `MSubFracCopos 3 k` holds on all smaller orders `2 ≤ k < m`, then **LITERAL `CH(3)` HOLDS
    UNCONDITIONALLY AT ORDER `m`**: for EVERY `r ≥ 1` with `m ≤ 3 * r`, NO `3`-free digraph on
    `Fin m` can have minimum out-degree `≥ r`!
    Combines `CH3SmallR.ch3_of_le_eight` (`r ≤ 8`), arc-trimming + `exists_purePSDCriticalCore_of_fail`,
    Theorem E3 (`m ≤ 3r - 1`), and Theorem E5 (`m = 3r, r ≥ 7`, arbitrary non-uniform `w`). -/
theorem literal_CH3_of_lt_mSubFracCopos {m r : ℕ} (hm0 : 0 < m) (hr : 1 ≤ r) (hm : m ≤ 3 * r)
    (adj : Fin m → Fin m → Prop) [DecidableRel adj] (hfree : IsQFree adj 3)
    (hdeg : ∀ u : Fin m, r ≤ (outN adj u).card)
    (hIH : ∀ k : ℕ, 2 ≤ k → k < m → MSubFracCopos 3 k) :
    False := by
  have : Nonempty (Fin m) := ⟨⟨0, hm0⟩⟩
  by_cases hr8 : r ≤ 8
  · have hbig := CH3SmallR.ch3_of_le_eight adj hfree hr hr8 hdeg
    rw [Fintype.card_fin] at hbig; omega
  · have hr9 : 9 ≤ r := by omega
    have hmq : 3 < m := by
      have hcard := hdeg ⟨0, hm0⟩
      have hle : (outN adj ⟨0, hm0⟩).card ≤ m := by
        have := Finset.card_le_univ (outN adj ⟨0, hm0⟩)
        simpa using this
      omega
    obtain ⟨adj', hdec', hfree', hreg', A', hA', x', hx', hneg'⟩ :=
      exists_outRegular_fail_of_minOutDeg (q := 3) (by decide) hmq hr hm adj hfree hdeg
    let _ := hdec'
    obtain ⟨Pcore, hPadj⟩ := exists_purePSDCriticalCore_of_fail (by decide) hmq hIH adj' hfree'
      ⟨A', hA', x', hx', hneg'⟩
    have hreg_P : let _ := Pcore.decAdj; ∀ u : Fin m, (outN Pcore.adj u).card = r := by
      let _ := Pcore.decAdj
      dsimp only
      intro u
      have heq : outN Pcore.adj u = outN adj' u := by ext v; simp [outN, hPadj]
      rw [heq]; exact hreg' u
    by_cases hlt : m ≤ 3 * r - 1
    · exact Pcore.no_outRegular_le_3r_sub_one hr hlt hreg_P
    · have heq : m = 3 * r := by omega
      exact Pcore.no_outRegular_3r_nonuniform_of_r_ge_7 heq (by omega) hreg_P

/-- **Corollary E6a (Strict Minimum-Degree Sub-Criticality of EVERY `PurePSDCriticalObstruction 3 m`):**
    On EVERY arbitrary irregular `PurePSDCriticalObstruction 3 m` (the sole remaining obstruction
    to full literal `CH(3)` and `Φ_3 ≥ 0`):
    BOTH `3 * δ⁺(D) < m` AND `3 * δ⁻(D) < m`!
    In particular, NO `PurePSDCriticalObstruction 3 m` can ever be a literal `CH(3)` counterexample
    or an `r`-out-regular / `r`-in-regular digraph with `m ≤ 3r` (for ANY `r ≥ 1`, ANY weights `w`). -/
theorem PurePSDCriticalObstruction.minOutDeg_and_minInDeg_lt_third {m : ℕ}
    (P : PurePSDCriticalObstruction 3 m) :
    let _ := P.decAdj
    (∃ u : Fin m, 3 * (outN P.adj u).card < m) ∧
    (∃ v : Fin m, 3 * (inN P.adj v).card < m) := by
  let _ := P.decAdj
  have haux : ∀ (Q : PurePSDCriticalObstruction 3 m),
      let _ := Q.decAdj
      ∃ u : Fin m, 3 * (outN Q.adj u).card < m := by
    intro Q
    let _ := Q.decAdj
    dsimp only
    by_contra hall; push Not at hall
    have hm4 : 4 ≤ m := by have := Q.hm; omega
    set r : ℕ := (m + 2) / 3
    have hr1 : 1 ≤ r := by omega
    have hm_le : m ≤ 3 * r := by omega
    have hdeg : ∀ u : Fin m, r ≤ (outN Q.adj u).card := fun u => by
      have hu := hall u; omega
    exact literal_CH3_of_lt_mSubFracCopos (by omega) hr1 hm_le Q.adj Q.hfree hdeg Q.hIH_frac
  refine ⟨haux P, ?_⟩
  obtain ⟨v, hv⟩ := haux P.rev
  let _ := P.rev.decAdj
  refine ⟨v, ?_⟩
  have heq : inN P.adj v = outN P.rev.adj v := by
    ext u; simp [inN, outN, PurePSDCriticalObstruction.rev, PurePSDCriticalCore.rev, revAdj]
  rw [heq]; exact hv

/-- **Theorem E7 (1-Step Leap for `q = 4, m ≤ 4r - 1` & Minimum-Degree Ceiling `4 δ⁺ ≤ m, 4 δ⁻ ≤ m`):**
    If `MSubFracCopos 4 k` holds on all smaller orders `2 ≤ k < m`, then NO `4`-free digraph on
    `Fin m` with `m ≤ 4 * r - 1` (`r ≥ 1`) has minimum out-degree `≥ r`!
    Hence EVERY arbitrary irregular `PurePSDCriticalObstruction 4 m` satisfies `4 δ⁺ ≤ m` and `4 δ⁻ ≤ m`. -/
theorem literal_CH4_sub_one_of_lt_mSubFracCopos {m r : ℕ} (hm0 : 0 < m) (hr : 1 ≤ r) (hm : m ≤ 4 * r - 1)
    (adj : Fin m → Fin m → Prop) [DecidableRel adj] (hfree : IsQFree adj 4)
    (hdeg : ∀ u : Fin m, r ≤ (outN adj u).card)
    (hIH : ∀ k : ℕ, 2 ≤ k → k < m → MSubFracCopos 4 k) :
    False := by
  have hmq : 4 < m := by
    by_contra hle; push Not at hle
    have hu0 : r ≤ (outN adj ⟨0, hm0⟩).card := hdeg ⟨0, hm0⟩
    have hm_ge2 : 2 ≤ m := by
      have hcard := Finset.card_le_univ (outN adj ⟨0, hm0⟩)
      have hirr : ⟨0, hm0⟩ ∉ outN adj ⟨0, hm0⟩ := fun h =>
        isQFree_irrefl (by decide) hfree _ (mem_outN.mp h)
      have hsub : outN adj ⟨0, hm0⟩ ⊆ Finset.univ.erase ⟨0, hm0⟩ := fun v hv =>
        Finset.mem_erase.mpr ⟨fun heq => hirr (heq ▸ hv), Finset.mem_univ v⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at hc
      omega
    -- On `m ≤ 4` with `4`-freeness and `δ⁺ ≥ 1`: every vertex has `d⁺ ≥ 1` gives a cycle of length ≤ 4!
    have hcyc : ∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧ ∃ u : Fin m, hasWalk adj k u u := by
      have hnext : ∀ u : Fin m, ∃ v : Fin m, adj u v := fun u => by
        obtain ⟨v, hv⟩ := Finset.card_pos.mp (by have := hdeg u; omega : 0 < (outN adj u).card)
        exact ⟨v, mem_outN.mp hv⟩
      choose f hf using hnext
      let seq : Fin (m + 1) → Fin m := fun i => f^[i.val] ⟨0, hm0⟩
      have hnotinj : ¬ Function.Injective seq := fun hinj => by
        have := Fintype.card_le_of_injective seq hinj
        simp at this
      rw [Function.Injective] at hnotinj; push Not at hnotinj
      obtain ⟨i, j, hij_eq, hij_ne⟩ := hnotinj
      have hwalk_iter : ∀ (k : ℕ) (x : Fin m), hasWalk adj k x (f^[k] x) := fun k => by
        induction k with
        | zero => intro x; rfl
        | succ k ih =>
          intro x
          rw [Function.iterate_succ_apply]
          exact ⟨f x, hf x, ih (f x)⟩
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij_ne) with hlt | hgt
      · refine ⟨j.val - i.val, by omega, by omega, seq i, ?_⟩
        have h1 := hwalk_iter (j.val - i.val) (seq i)
        have h2 : f^[j.val - i.val] (seq i) = seq j := by
          dsimp only [seq]; rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le]
        rw [h2, ← hij_eq] at h1; exact h1
      · refine ⟨i.val - j.val, by omega, by omega, seq j, ?_⟩
        have h1 := hwalk_iter (i.val - j.val) (seq j)
        have h2 : f^[i.val - j.val] (seq j) = seq i := by
          dsimp only [seq]; rw [← Function.iterate_add_apply, Nat.sub_add_cancel hgt.le]
        rw [h2, hij_eq] at h1; exact h1
    obtain ⟨k, hk1, hkm, u, hwu⟩ := hcyc
    exact hfree k hk1 (by omega) u hwu
  obtain ⟨adj', hdec', hfree', hreg', A', hA', x', hx', hneg'⟩ :=
    exists_outRegular_fail_of_minOutDeg (q := 4) (by decide) hmq hr (by omega) adj hfree hdeg
  let _ := hdec'
  obtain ⟨Pcore, hPadj⟩ := exists_purePSDCriticalCore_of_fail (by decide) hmq hIH adj' hfree'
    ⟨A', hA', x', hx', hneg'⟩
  have hreg_P : let _ := Pcore.decAdj; ∀ u : Fin m, (outN Pcore.adj u).card = r := by
    let _ := Pcore.decAdj
    dsimp only
    intro u
    have heq : outN Pcore.adj u = outN adj' u := by ext v; simp [outN, hPadj]
    rw [heq]; exact hreg' u
  exact Pcore.no_outRegular_le_4r_sub_one hr hm hreg_P

/-- **Corollary E7a (Minimum-Degree Ceiling `4 δ⁺ ≤ m` and `4 δ⁻ ≤ m` on EVERY `PurePSDCriticalObstruction 4 m`):** -/
theorem PurePSDCriticalObstruction.minOutDeg_and_minInDeg_le_quarter {m : ℕ}
    (P : PurePSDCriticalObstruction 4 m) :
    let _ := P.decAdj
    (∃ u : Fin m, 4 * (outN P.adj u).card ≤ m) ∧
    (∃ v : Fin m, 4 * (inN P.adj v).card ≤ m) := by
  let _ := P.decAdj
  have haux : ∀ (Q : PurePSDCriticalObstruction 4 m),
      let _ := Q.decAdj
      ∃ u : Fin m, 4 * (outN Q.adj u).card ≤ m := by
    intro Q
    let _ := Q.decAdj
    dsimp only
    by_contra hall; push Not at hall
    have hm5 : 5 ≤ m := by have := Q.hm; omega
    set r : ℕ := m / 4 + 1
    have hr1 : 1 ≤ r := by omega
    have hm_le : m ≤ 4 * r - 1 := by omega
    have hdeg : ∀ u : Fin m, r ≤ (outN Q.adj u).card := fun u => by
      have hu := hall u; omega
    exact literal_CH4_sub_one_of_lt_mSubFracCopos (by omega) hr1 hm_le Q.adj Q.hfree hdeg Q.hIH_frac
  refine ⟨haux P, ?_⟩
  obtain ⟨v, hv⟩ := haux P.rev
  let _ := P.rev.decAdj
  refine ⟨v, ?_⟩
  have heq : inN P.adj v = outN P.rev.adj v := by
    ext u; simp [inN, outN, PurePSDCriticalObstruction.rev, PurePSDCriticalCore.rev, revAdj]
  rw [heq]; exact hv

/-- Convenience `PurePSDCriticalObstruction` wrappers for Part 28 Theorems E1–E5. -/
theorem PurePSDCriticalObstruction.inv_q0_sq_sub_inv_q_sq_le_avgDeg {q m : ℕ}
    (P : PurePSDCriticalObstruction q m) :
    let _ := P.decAdj
    let din : Fin m → ℝ := fun v => ((inN P.adj v).card : ℝ)
    let dbar : ℝ := (∑ v : Fin m, din v) / (m : ℝ)
    let σ2_in : ℝ := (∑ v : Fin m, (din v - dbar) ^ 2) / (m : ℝ)
    1 / P.q₀ ^ 2 - 1 / (q : ℝ) ^ 2 ≤
      (dbar * ((m : ℝ) - 1 - dbar) - σ2_in) / (((m : ℝ) - 1) ^ 2 * ((m : ℝ) - 2)) :=
  P.toPurePSDCriticalCore.inv_q0_sq_sub_inv_q_sq_le_avgDeg

theorem PurePSDCriticalObstruction.signed_total_domination_q0_le {q m : ℕ}
    (P : PurePSDCriticalObstruction q m) (z : Fin m → ℝ)
    (hAz : let _ := P.decAdj; ∀ u : Fin m, matVec (adjMat P.adj) z u = 1) :
    P.q₀ ^ 2 ≤ (((m : ℝ) - 1) / (m : ℝ)) * ((∑ u : Fin m, z u) ^ 2 - ∑ u : Fin m, (z u) ^ 2) :=
  P.toPurePSDCriticalCore.signed_total_domination_q0_le z hAz

theorem PurePSDCriticalObstruction.no_outRegular_3r_nonuniform_of_r_ge_7 {m r : ℕ}
    (P : PurePSDCriticalObstruction 3 m) (hm : m = 3 * r) (hr : 7 ≤ r)
    (hreg : let _ := P.decAdj; ∀ u : Fin m, (outN P.adj u).card = r) :
    False :=
  P.toPurePSDCriticalCore.no_outRegular_3r_nonuniform_of_r_ge_7 hm hr hreg

/-- **Theorem E8b (Barycenter-Ellipsoid Refutation of `q = 3, m = 3r (r ≥ 6)` on `PurePSDCriticalCore`, ARBITRARY Non-Uniform `w`, NO In-Regularity!):** -/
theorem PurePSDCriticalCore.no_outRegular_3r_barycenter_of_r_ge_6 {m r : ℕ}
    (P : PurePSDCriticalCore 3 m) (hm : m = 3 * r) (hr : 6 ≤ r)
    (hreg : let _ := P.decAdj; ∀ u : Fin m, (outN P.adj u).card = r) :
    False := by
  let _ := P.decAdj
  dsimp only at hreg
  let A : Matrix (Fin m) (Fin m) ℝ := Matrix.of (adjMat P.adj)
  have hA01 : ∀ i j, A i j = 0 ∨ A i j = 1 := fun i j => by
    dsimp [A, adjMat]; split_ifs <;> simp
  have hrow : ∀ i, ∑ j, A i j = (r : ℝ) := fun i => by
    have h1 : ∑ j : Fin m, adjMat P.adj i j = ((outN P.adj i).card : ℝ) := by
      unfold adjMat outN; rw [Finset.sum_boole]
    simpa [A] using h1.trans (by exact_mod_cast hreg i)
  have htr3 : (A ^ 3).trace = 0 := isQFree_trace_pow_eq_zero P.hfree (by decide) (by decide)
  have hsub : ∀ (v : Fin m) (y : Fin m → ℝ), y v = 0 →
      0 ≤ 9 * ((∑ i, (∑ j, A i j * y j) ^ 2) - (∑ i, ∑ j, A i j * y j) ^ 2 / ((m : ℝ) - 1)) +
        ((∑ i, y i) ^ 2 - ∑ i, (y i) ^ 2) := fun v y hyv => by
    have hp := P.proper_submatrix_PSD v y hyv
    unfold mSubMatFormR matVec at hp; rw [Fintype.card_fin] at hp
    norm_num at hp; exact hp
  exact EllipsoidSpectral.no_outRegular_3r_subpsd_of_r_ge_6 hm hr A hA01 hrow htr3 hsub

/-- **Theorem E9b (Complete Non-Uniform, Non-In-Regular `BCW(4)` Refutation at `m = 4r, r ≥ 8` on `PurePSDCriticalCore`!):** -/
theorem PurePSDCriticalCore.no_outRegular_4r_nonuniform_of_r_ge_8 {m r : ℕ}
    (P : PurePSDCriticalCore 4 m) (hm : m = 4 * r) (hr : 8 ≤ r)
    (hreg : let _ := P.decAdj; ∀ u : Fin m, (outN P.adj u).card = r) :
    False := by
  let _ := P.decAdj
  dsimp only at hreg
  let A : Matrix (Fin m) (Fin m) ℝ := Matrix.of (adjMat P.adj)
  have hA01 : ∀ i j, A i j = 0 ∨ A i j = 1 := fun i j => by
    dsimp [A, adjMat]; split_ifs <;> simp
  have hrow : ∀ i, ∑ j, A i j = (r : ℝ) := fun i => by
    have h1 : ∑ j : Fin m, adjMat P.adj i j = ((outN P.adj i).card : ℝ) := by
      unfold adjMat outN; rw [Finset.sum_boole]
    simpa [A] using h1.trans (by exact_mod_cast hreg i)
  have htr4 : (A ^ 4).trace = 0 := isQFree_trace_pow_eq_zero P.hfree (by decide) (by decide)
  have hsub : ∀ (v : Fin m) (y : Fin m → ℝ), y v = 0 →
      0 ≤ 16 * ((∑ i, (∑ j, A i j * y j) ^ 2) - (∑ i, ∑ j, A i j * y j) ^ 2 / ((m : ℝ) - 1)) +
        ((∑ i, y i) ^ 2 - ∑ i, (y i) ^ 2) := fun v y hyv => by
    have hp := P.proper_submatrix_PSD v y hyv
    unfold mSubMatFormR matVec at hp; rw [Fintype.card_fin] at hp
    norm_num at hp; exact hp
  exact EllipsoidSpectral.no_outRegular_4r_subpsd_of_r_ge_8 hm hr A hA01 hrow htr4 hsub

/-- **MASTER THEOREM E10 (1-Step Leap from `Φ_4` to Literal `BCW(4)` for ALL `r ≥ 8`, `m ≤ 4r`!):**
    If `MSubFracCopos 4 k` holds on all smaller orders `2 ≤ k < m`, then NO `4`-free digraph on
    `Fin m` (`m ≤ 4 * r`, `r ≥ 8`) can have minimum out-degree `≥ r`!
    Combines arc-trimming + `exists_purePSDCriticalCore_of_fail`, Theorem E3 (`m ≤ 4r - 1`),
    and the Barycenter-Ellipsoid Theorem E9b (`m = 4r, r ≥ 8`, arbitrary non-uniform `w`). -/
theorem literal_CH4_of_lt_mSubFracCopos_r_ge_8 {m r : ℕ} (hm0 : 0 < m) (hr : 8 ≤ r) (hm : m ≤ 4 * r)
    (adj : Fin m → Fin m → Prop) [DecidableRel adj] (hfree : IsQFree adj 4)
    (hdeg : ∀ u : Fin m, r ≤ (outN adj u).card)
    (hIH : ∀ k : ℕ, 2 ≤ k → k < m → MSubFracCopos 4 k) :
    False := by
  by_cases hlt : m ≤ 4 * r - 1
  · exact literal_CH4_sub_one_of_lt_mSubFracCopos hm0 (by omega) hlt adj hfree hdeg hIH
  · have heq : m = 4 * r := by omega
    have hmq : 4 < m := by omega
    obtain ⟨adj', hdec', hfree', hreg', A', hA', x', hx', hneg'⟩ :=
      exists_outRegular_fail_of_minOutDeg (q := 4) (by decide) hmq (by omega) hm adj hfree hdeg
    let _ := hdec'
    obtain ⟨Pcore, hPadj⟩ := exists_purePSDCriticalCore_of_fail (by decide) hmq hIH adj' hfree'
      ⟨A', hA', x', hx', hneg'⟩
    have hreg_P : let _ := Pcore.decAdj; ∀ u : Fin m, (outN Pcore.adj u).card = r := by
      let _ := Pcore.decAdj
      dsimp only
      intro u
      have heq' : outN Pcore.adj u = outN adj' u := by ext v; simp [outN, hPadj]
      rw [heq']; exact hreg' u
    exact Pcore.no_outRegular_4r_nonuniform_of_r_ge_8 heq hr hreg_P

/-- **Corollary E10a (Strict Minimum-Degree Sub-Criticality `4 δ⁺ < m ∧ 4 δ⁻ < m` for ALL `m ≥ 29`):**
    On EVERY arbitrary irregular `PurePSDCriticalObstruction 4 m` with `m ≥ 29`,
    BOTH `4 * δ⁺(D) < m` AND `4 * δ⁻(D) < m`! -/
theorem PurePSDCriticalObstruction.minOutDeg_and_minInDeg_lt_quarter_of_ge_29 {m : ℕ}
    (hm29 : 29 ≤ m) (P : PurePSDCriticalObstruction 4 m) :
    let _ := P.decAdj
    (∃ u : Fin m, 4 * (outN P.adj u).card < m) ∧
    (∃ v : Fin m, 4 * (inN P.adj v).card < m) := by
  let _ := P.decAdj
  have haux : ∀ (Q : PurePSDCriticalObstruction 4 m),
      let _ := Q.decAdj
      ∃ u : Fin m, 4 * (outN Q.adj u).card < m := by
    intro Q
    let _ := Q.decAdj
    dsimp only
    by_contra hall; push Not at hall
    set r : ℕ := (m + 3) / 4
    have hr8 : 8 ≤ r := by omega
    have hm_le : m ≤ 4 * r := by omega
    have hdeg : ∀ u : Fin m, r ≤ (outN Q.adj u).card := fun u => by
      have hu := hall u; omega
    exact literal_CH4_of_lt_mSubFracCopos_r_ge_8 (by omega) hr8 hm_le Q.adj Q.hfree hdeg Q.hIH_frac
  refine ⟨haux P, ?_⟩
  obtain ⟨v, hv⟩ := haux P.rev
  let _ := P.rev.decAdj
  refine ⟨v, ?_⟩
  have heq : inN P.adj v = outN P.rev.adj v := by
    ext u; simp [inN, outN, PurePSDCriticalObstruction.rev, PurePSDCriticalCore.rev, revAdj]
  rw [heq]; exact hv

theorem PurePSDCriticalObstruction.no_outRegular_3r_barycenter_of_r_ge_6 {m r : ℕ}
    (P : PurePSDCriticalObstruction 3 m) (hm : m = 3 * r) (hr : 6 ≤ r)
    (hreg : let _ := P.decAdj; ∀ u : Fin m, (outN P.adj u).card = r) :
    False :=
  P.toPurePSDCriticalCore.no_outRegular_3r_barycenter_of_r_ge_6 hm hr hreg

theorem PurePSDCriticalObstruction.no_outRegular_4r_nonuniform_of_r_ge_8 {m r : ℕ}
    (P : PurePSDCriticalObstruction 4 m) (hm : m = 4 * r) (hr : 8 ≤ r)
    (hreg : let _ := P.decAdj; ∀ u : Fin m, (outN P.adj u).card = r) :
    False :=
  P.toPurePSDCriticalCore.no_outRegular_4r_nonuniform_of_r_ge_8 hm hr hreg


/-! ### Part 29B: `q = 5, m = 5r - 1 (r ≥ 4)` Septic Refutation, Irregular `E_reg` Principal-PSD Bound, Out-Regular `q₀²` Identity, and Concentration-Free Weighted HM–AM Trace Pinching -/

namespace EllipsoidSpectral

/-! ### Part 29B: `q = 5, m = 5r - 1 (r ≥ 4)` Septic Spectral Contradiction -/

theorem q5_m5r1_septic_contradiction {r : ℕ} (hr : 4 ≤ r)
    (d : Fin (5 * r - 2) → ℂ)
    (hd_pos : ∀ j, 0 < ‖d j‖)
    (hd_le : ∀ j, ‖d j‖ ≤ (r : ℝ))
    (hd_sq : ∑ j, ‖d j‖ ^ 2 ≤ 4 * (r : ℝ) ^ 2 - (r : ℝ))
    (hd_inv : (1 / 25 : ℝ) * ∑ j, (‖d j‖ ^ 2)⁻¹ < (5 * (r : ℝ) - 2) / (4 * (5 * (r : ℝ) - 1)))
    (hd_five : ∑ j, (d j) ^ 5 = -((r : ℂ) ^ 5)) :
    False := by
  have hr4 : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
  let t : Fin (5 * r - 2) → ℝ := fun j => ‖d j‖ / (r : ℝ)
  have ht_pos : ∀ j, 0 < t j := fun j => div_pos (hd_pos j) hr_pos
  have ht_le1 : ∀ j, t j ≤ 1 := fun j => (div_le_one hr_pos).mpr (hd_le j)
  have ht_sq : ∑ j, (t j) ^ 2 ≤ 4 - 1 / (r : ℝ) := by
    have h1 : ∑ j, (t j) ^ 2 = (∑ j, ‖d j‖ ^ 2) / (r : ℝ) ^ 2 := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun j _ => by dsimp [t]; ring
    rw [h1, div_le_iff₀ (sq_pos_of_pos hr_pos)]
    have h2 : (4 - 1 / (r : ℝ)) * (r : ℝ) ^ 2 = 4 * (r : ℝ) ^ 2 - (r : ℝ) := by field_simp [hr_pos.ne']
    linarith
  have ht_five : 1 ≤ ∑ j, (t j) ^ 5 := by
    have hnorm : (r : ℝ) ^ 5 ≤ ∑ j, ‖d j‖ ^ 5 := by
      have h1 : (r : ℝ) ^ 5 = ‖∑ j, (d j) ^ 5‖ := by rw [hd_five, norm_neg, norm_pow, Complex.norm_natCast]
      rw [h1]
      calc ‖∑ j, (d j) ^ 5‖ ≤ ∑ j, ‖(d j) ^ 5‖ := norm_sum_le _ _
        _ = ∑ j, ‖d j‖ ^ 5 := Finset.sum_congr rfl fun j _ => norm_pow _ _
    have h2 : ∑ j, (t j) ^ 5 = (∑ j, ‖d j‖ ^ 5) / (r : ℝ) ^ 5 := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun j _ => by dsimp [t]; ring
    rw [h2, one_le_div (pow_pos hr_pos 5)]; exact hnorm
  have hsum_inv_lt : ∑ j, ((t j) ^ 2)⁻¹ < 25 * (r : ℝ) ^ 2 * ((5 * (r : ℝ) - 2) / (4 * (5 * (r : ℝ) - 1))) := by
    have h1 : ∑ j, ((t j) ^ 2)⁻¹ = (r : ℝ) ^ 2 * ∑ j, (‖d j‖ ^ 2)⁻¹ := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by dsimp [t]; rw [div_pow, inv_div]; ring
    rw [h1]; nlinarith [sq_pos_of_pos hr_pos]
  set s : ℝ := Real.sqrt (5 * (r : ℝ) / 3)
  have hs2 : s ^ 2 = 5 * (r : ℝ) / 3 := Real.sq_sqrt (by positivity)
  have hs_ge : (5 / 2 : ℝ) ≤ s := by
    have h1 : (5 / 2 : ℝ) ^ 2 ≤ 5 * (r : ℝ) / 3 := by nlinarith
    have := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 2)] at this
  have hs_pos : 0 < s := by linarith
  set t0 : ℝ := 1 / s
  have ht0_pos : 0 < t0 := one_div_pos.mpr hs_pos
  set D0 : ℝ := 3 * t0 ^ 3 + 6 * t0 ^ 2 + 4 * t0 + 2
  have hD0_pos : 0 < D0 := by positivity
  set c0 : ℝ := 1 / t0 ^ 2
  set c1 : ℝ := (t0 + 2) / t0 ^ 3
  set c2 : ℝ := 2 * (t0 + 1) ^ 2 * (3 * t0 ^ 2 + 2 * t0 + 1) / (t0 ^ 4 * D0)
  set c3 : ℝ := 2 * (t0 + 1) ^ 2 * (2 * t0 + 1) / (t0 ^ 4 * D0)
  set c4 : ℝ := 2 * (t0 + 1) ^ 2 / (t0 ^ 4 * D0)
  set C0 : ℝ := (3 * t0 ^ 5 + 6 * t0 ^ 4 + 9 * t0 ^ 3 + 12 * t0 ^ 2 + 8 * t0 + 4) / (t0 ^ 2 * D0)
  set A0 : ℝ := (5 * t0 ^ 5 + 10 * t0 ^ 4 + 8 * t0 ^ 3 + 6 * t0 ^ 2 + 4 * t0 + 2) / (t0 ^ 4 * D0)
  set B0 : ℝ := 2 * (t0 + 1) ^ 2 / (t0 ^ 4 * D0)
  have hA0_pos : 0 < A0 := by positivity
  have hB0_pos : 0 < B0 := by positivity
  have hpt : ∀ j : Fin (5 * r - 2), C0 - A0 * (t j) ^ 2 + B0 * (t j) ^ 5 ≤ ((t j) ^ 2)⁻¹ := by
    intro j
    have htj : 0 < t j := ht_pos j
    have hsep : 1 - C0 * (t j) ^ 2 + A0 * (t j) ^ 4 - B0 * (t j) ^ 7 =
        (1 - t j) * (t j - t0) ^ 2 * (c4 * (t j) ^ 4 + c3 * (t j) ^ 3 + c2 * (t j) ^ 2 + c1 * t j + c0) := by
      dsimp only [C0, A0, B0, c0, c1, c2, c3, c4, D0]
      field_simp [ht0_pos.ne', hD0_pos.ne']; ring
    have hnn : 0 ≤ 1 - C0 * (t j) ^ 2 + A0 * (t j) ^ 4 - B0 * (t j) ^ 7 := by
      rw [hsep]
      have h1 : 0 ≤ 1 - t j := sub_nonneg.mpr (ht_le1 j)
      have h2 : 0 ≤ c4 * (t j) ^ 4 + c3 * (t j) ^ 3 + c2 * (t j) ^ 2 + c1 * t j + c0 := by positivity
      exact mul_nonneg (mul_nonneg h1 (sq_nonneg _)) h2
    rw [inv_eq_one_div, le_div_iff₀ (sq_pos_of_pos htj)]
    linarith
  have hsum_lb : ((5 * r - 2 : ℕ) : ℝ) * C0 - (4 - 1 / (r : ℝ)) * A0 + B0 ≤ ∑ j : Fin (5 * r - 2), ((t j) ^ 2)⁻¹ := by
    have hs1 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hpt j
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum] at hs1
    nlinarith [ht_sq, ht_five, hA0_pos, hB0_pos]
  have hcard_eq : ((5 * r - 2 : ℕ) : ℝ) = 5 * (r : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ 5 * r)]; push_cast; ring
  rw [hcard_eq] at hsum_lb
  have hlt : (5 * (r : ℝ) - 2) * C0 - (4 - 1 / (r : ℝ)) * A0 + B0 <
      25 * (r : ℝ) ^ 2 * ((5 * (r : ℝ) - 2) / (4 * (5 * (r : ℝ) - 1))) := by linarith
  set δ : ℝ := s - 5 / 2
  have hδ : 0 ≤ δ := by dsimp [δ]; linarith
  have hs_sub : s = δ + 5 / 2 := by dsimp [δ]; ring
  have hr_sub : (r : ℝ) = 3 * s ^ 2 / 5 := by linarith [hs2]
  have hden_pos : 0 < 12 * (3 * s ^ 2 - 1) * (2 * s ^ 3 + 4 * s ^ 2 + 6 * s + 3) := by
    have : 0 < 3 * s ^ 2 - 1 := by nlinarith
    positivity
  have hgap : (5 * (r : ℝ) - 2) * C0 - (4 - 1 / (r : ℝ)) * A0 + B0 -
      25 * (r : ℝ) ^ 2 * ((5 * (r : ℝ) - 2) / (4 * (5 * (r : ℝ) - 1))) =
      (54 * δ ^ 9 + 1323 * δ ^ 8 + 14196 * δ ^ 7 + 87093 * δ ^ 6 +
        (1335719 / 4 : ℝ) * δ ^ 5 + (6553885 / 8 : ℝ) * δ ^ 4 + 1258050 * δ ^ 3 +
        (17843977 / 16 : ℝ) * δ ^ 2 + (58626287 / 128 : ℝ) * δ + 7564067 / 256) /
      (12 * (3 * s ^ 2 - 1) * (2 * s ^ 3 + 4 * s ^ 2 + 6 * s + 3)) := by
    rw [hr_sub]
    dsimp only [C0, A0, B0, D0, t0]
    have h1 : 3 * s ^ 2 - 1 ≠ 0 := by nlinarith
    have h2 : 2 * s ^ 3 + 4 * s ^ 2 + 6 * s + 3 ≠ 0 := by positivity
    have h3 : 4 * (5 * (3 * s ^ 2 / 5) - 1) ≠ 0 := by nlinarith
    have h4 : 3 * (1 / s) ^ 3 + 6 * (1 / s) ^ 2 + 4 * (1 / s) + 2 ≠ 0 := by positivity
    field_simp [hs_pos.ne', h1, h2, h3, h4]
    rw [hs_sub]; ring
  have hpos : 0 < (54 * δ ^ 9 + 1323 * δ ^ 8 + 14196 * δ ^ 7 + 87093 * δ ^ 6 +
      (1335719 / 4 : ℝ) * δ ^ 5 + (6553885 / 8 : ℝ) * δ ^ 4 + 1258050 * δ ^ 3 +
      (17843977 / 16 : ℝ) * δ ^ 2 + (58626287 / 128 : ℝ) * δ + 7564067 / 256) /
    (12 * (3 * s ^ 2 - 1) * (2 * s ^ 3 + 4 * s ^ 2 + 6 * s + 3)) := by positivity
  linarith


/-- **Householder Orthonormal Complement of ANY Strictly Positive Unit Vector `u₀`:** -/
theorem exists_orthonormal_compl_unitVec {m : ℕ} (hm : 2 ≤ m)
    (u0 : Fin m → ℝ) (hu0_pos : ∀ i, 0 < u0 i) (hu0_norm : ∑ i, (u0 i) ^ 2 = 1) :
    ∃ Q : Matrix (Fin m) (Fin (m - 1)) ℝ,
      Qᵀ * Q = 1 ∧
      Q * Qᵀ = 1 - Matrix.of (fun i j => u0 i * u0 j) ∧
      (∀ p : Fin (m - 1), ∑ i : Fin m, u0 i * Q i p = 0) := by
  let i0 : Fin m := ⟨0, by omega⟩
  let v : Fin m → ℝ := fun i => u0 i + if i = i0 then 1 else 0
  have hv_sq : ∑ i : Fin m, (v i) ^ 2 = 2 * (1 + u0 i0) := by
    have ht : ∀ i : Fin m, (v i) ^ 2 = (u0 i) ^ 2 + if i = i0 then 2 * u0 i0 + 1 else 0 := fun i => by
      dsimp only [v]; by_cases h : i = i0
      · subst h; simp; ring
      · simp [h]
    simp_rw [ht, Finset.sum_add_distrib, hu0_norm]
    simp; ring
  have hden_pos : 0 < 1 + u0 i0 := by linarith [hu0_pos i0]
  let H : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j =>
    (if i = j then (1 : ℝ) else 0) - v i * v j / (1 + u0 i0)
  have hH_symm : ∀ a b : Fin m, H a b = H b a := fun a b => by
    simp only [H, Matrix.of_apply, eq_comm]; ring
  have hHH : H * H = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have ht : ∀ k : Fin m, H i k * H k j =
        (if i = k ∧ k = j then (1 : ℝ) else 0) -
        (if i = k then v i * v j / (1 + u0 i0) else 0) -
        (if k = j then v i * v j / (1 + u0 i0) else 0) +
        (v i * v j / (1 + u0 i0) ^ 2) * (v k) ^ 2 := fun k => by
      simp only [H, Matrix.of_apply]
      by_cases hik : i = k
      · subst hik; by_cases hkj : i = j
        · subst hkj; simp; field_simp [hden_pos.ne']; ring
        · simp [hkj]; field_simp [hden_pos.ne']; ring
      · by_cases hkj : k = j
        · subst hkj; simp [hik]; field_simp [hden_pos.ne']; ring
        · simp [hik, hkj]; field_simp [hden_pos.ne']
    simp_rw [ht, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hv_sq]
    have hs1 : ∑ k : Fin m, (if i = k ∧ k = j then (1 : ℝ) else 0) = if i = j then 1 else 0 := by
      by_cases hij : i = j
      · subst hij; rw [Finset.sum_eq_single i]; simp; intro k _ hki; simp [hki.symm]; intro h; exact absurd (Finset.mem_univ i) h
      · simp only [hij, ↓reduceIte]; exact Finset.sum_eq_zero fun k _ => by
          have hnot : ¬ (i = k ∧ k = j) := fun ⟨h1, h2⟩ => hij (h1.trans h2)
          simp [hnot]
    have hs2 : ∑ k : Fin m, (if i = k then v i * v j / (1 + u0 i0) else 0) = v i * v j / (1 + u0 i0) := by
      rw [Finset.sum_eq_single i]; simp; intro k _ hki; simp [hki.symm]; intro h; exact absurd (Finset.mem_univ i) h
    have hs3 : ∑ k : Fin m, (if k = j then v i * v j / (1 + u0 i0) else 0) = v i * v j / (1 + u0 i0) := by
      rw [Finset.sum_eq_single j]; simp; intro k _ hkj; simp [hkj]; intro h; exact absurd (Finset.mem_univ j) h
    rw [hs1, hs2, hs3]; field_simp [hden_pos.ne']; ring
  have hH_col0 : ∀ i : Fin m, H i i0 = -u0 i := fun i => by
    simp only [H, Matrix.of_apply, v]
    by_cases h : i = i0
    · subst h; simp; field_simp [hden_pos.ne']; ring
    · simp [h]; field_simp [hden_pos.ne']; ring
  let Q : Matrix (Fin m) (Fin (m - 1)) ℝ := Matrix.of fun i p => H i ⟨p.val + 1, by omega⟩
  refine ⟨Q, ?_, ?_, ?_⟩
  · ext p q
    rw [Matrix.mul_apply, Matrix.one_apply]
    have h1 := congrFun (congrFun hHH ⟨p.val + 1, by omega⟩) ⟨q.val + 1, by omega⟩
    rw [Matrix.mul_apply, Matrix.one_apply] at h1
    have hl : ∑ k : Fin m, Qᵀ p k * Q k q = ∑ k : Fin m, H ⟨p.val + 1, by omega⟩ k * H k ⟨q.val + 1, by omega⟩ := by
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Matrix.transpose_apply, Q, Matrix.of_apply]
      rw [hH_symm k ⟨p.val + 1, by omega⟩]
    rw [hl, h1]
    by_cases hpq : p = q
    · subst hpq; simp
    · have hne : (⟨p.val + 1, by omega⟩ : Fin m) ≠ ⟨q.val + 1, by omega⟩ := fun h =>
        hpq (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
      simp [hpq, hne]
  · ext i j
    rw [Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply]
    have h1 := congrFun (congrFun hHH i) j
    rw [Matrix.mul_apply, Matrix.one_apply] at h1
    have hsp := Finset.add_sum_erase Finset.univ (fun k : Fin m => H i k * H k j) (Finset.mem_univ i0)
    have h0 : H i i0 * H i0 j = u0 i * u0 j := by
      rw [hH_symm i0 j, hH_col0 i, hH_col0 j]; ring
    have hbij : ∑ p : Fin (m - 1), Q i p * Qᵀ p j = ∑ k ∈ Finset.univ.erase i0, H i k * H k j := by
      refine Finset.sum_bij (fun p _ => (⟨p.val + 1, by omega⟩ : Fin m)) ?_ ?_ ?_ ?_
      · intro p _; exact Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; dsimp [i0] at this; omega, Finset.mem_univ _⟩
      · intro p1 _ p2 _ h; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
      · intro k hk
        have hk0 : k.val ≠ 0 := fun h => (Finset.mem_erase.mp hk).1 (Fin.ext h)
        exact ⟨⟨k.val - 1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
      · intro p _
        simp only [Q, Matrix.transpose_apply, Matrix.of_apply]
        rw [hH_symm j ⟨p.val + 1, by omega⟩]
    rw [hbij]; linarith
  · intro p
    have h1 := congrFun (congrFun hHH i0) ⟨p.val + 1, by omega⟩
    rw [Matrix.mul_apply, Matrix.one_apply] at h1
    have hne : i0 ≠ ⟨p.val + 1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp [i0] at this; omega
    simp only [hne, ↓reduceIte] at h1
    have hsum : ∑ i : Fin m, u0 i * Q i p = -(∑ i : Fin m, H i0 i * H i ⟨p.val + 1, by omega⟩) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Q, Matrix.of_apply]
      rw [hH_symm i0 i, hH_col0 i]; ring
    rw [hsum, h1, neg_zero]



/-- **Universal Unit-Vector Ellipsoid Trace & HM–AM Theorem (Arbitrary Strictly Positive Unit Vector `u₀`):**
    Let `M` be symmetric on `Fin m` (`m ≥ 3`), `u0 > 0` with `‖u0‖₂ = 1`, `u0ᵀ M u0 < 0`,
    and every `(m - 1) × (m - 1)` principal submatrix of `M` PSD (`y v = 0 → yᵀ M y ≥ 0`).
    For any orthonormal basis `Q` of `u0⊥` (`Qᵀ Q = 1`, `Q Qᵀ = I - u0 u0ᵀ`, `u0ᵀ Q = 0`):
    1. `Pperp := Qᵀ * M * Q` is strictly positive definite,
    2. `tr(Pperp⁻¹) ≤ 1 / (-u0ᵀ M u0)`, and
    3. **HM–AM trace bound:** `m * (m - 2) * (-u0ᵀ M u0) ≤ M.trace`! -/
theorem unitVec_ellipsoid_trace_bound {m : ℕ} (hm : 3 ≤ m)
    (M : Matrix (Fin m) (Fin m) ℝ) (hM : M.IsHermitian)
    (u0 : Fin m → ℝ) (hu0_pos : ∀ i, 0 < u0 i) (hu0_norm : ∑ i, (u0 i) ^ 2 = 1)
    (hu0_neg : ∑ i : Fin m, ∑ j : Fin m, u0 i * M i j * u0 j < 0)
    (hsub_psd : ∀ (v : Fin m) (y : Fin m → ℝ), y v = 0 → 0 ≤ ∑ i, ∑ j, y i * M i j * y j)
    (Q : Matrix (Fin m) (Fin (m - 1)) ℝ)
    (hQTQ : Qᵀ * Q = 1)
    (hQQT : Q * Qᵀ = 1 - Matrix.of (fun i j => u0 i * u0 j))
    (hQ_col : ∀ p : Fin (m - 1), ∑ i : Fin m, u0 i * Q i p = 0) :
    ∃ hP : (Qᵀ * M * Q).IsHermitian,
      (∀ k : Fin (m - 1), 0 < hP.eigenvalues k) ∧
      (∑ k : Fin (m - 1), 1 / hP.eigenvalues k) ≤ 1 / (-(∑ i : Fin m, ∑ j : Fin m, u0 i * M i j * u0 j)) ∧
      (m : ℝ) * ((m : ℝ) - 2) * (-(∑ i : Fin m, ∑ j : Fin m, u0 i * M i j * u0 j)) ≤ M.trace := by
  have hM_symm : ∀ i j : Fin m, M i j = M j i := fun i j => by
    have h := congrFun (congrFun hM i) j
    simpa [Matrix.conjTranspose_apply] using h.symm
  let Pperp : Matrix (Fin (m - 1)) (Fin (m - 1)) ℝ := Qᵀ * M * Q
  have hP : Pperp.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    dsimp only [Pperp]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
    have hMT : Mᵀ = M := by ext i j; exact hM_symm j i
    rw [hMT, Matrix.mul_assoc]
  have hquad_P : ∀ y : Fin (m - 1) → ℝ,
      ∑ p₁, ∑ p₂, y p₁ * Pperp p₁ p₂ * y p₂ =
        ∑ i, ∑ j, ((Q *ᵥ y) i) * M i j * ((Q *ᵥ y) j) := fun y => by
    have hl : ∑ p₁, ∑ p₂, y p₁ * Pperp p₁ p₂ * y p₂ = dotProduct y (Pperp *ᵥ y) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun p₂ _ => by ring
    have hr : ∑ i, ∑ j, ((Q *ᵥ y) i) * M i j * ((Q *ᵥ y) j) = dotProduct (Q *ᵥ y) (M *ᵥ (Q *ᵥ y)) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hl, hr]
    calc dotProduct y (Pperp *ᵥ y)
        = dotProduct y (Qᵀ *ᵥ (M *ᵥ (Q *ᵥ y))) := by
            dsimp only [Pperp]; rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = dotProduct (Q *ᵥ y) (M *ᵥ (Q *ᵥ y)) := by
            rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have hQz_orth : ∀ y : Fin (m - 1) → ℝ, ∑ i : Fin m, u0 i * (Q *ᵥ y) i = 0 := fun y => by
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun p _ => ?_
    have ht : ∑ i : Fin m, u0 i * (Q i p * y p) = (∑ i : Fin m, u0 i * Q i p) * y p := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [ht, hQ_col p, zero_mul]
  have hQz_sq : ∀ y : Fin (m - 1) → ℝ, ∑ i : Fin m, ((Q *ᵥ y) i) ^ 2 = ∑ p : Fin (m - 1), (y p) ^ 2 := fun y => by
    have h1 : ∑ i : Fin m, ((Q *ᵥ y) i) ^ 2 = dotProduct y ((Qᵀ * Q) *ᵥ y) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      simp only [dotProduct]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [h1, hQTQ, Matrix.one_mulVec]; simp only [dotProduct]
    refine Finset.sum_congr rfl fun p _ => by ring
  -- Step 1: `Pperp ≻ 0` on `ℝ^{m - 1}`!
  have hP_pos : ∀ k : Fin (m - 1), 0 < hP.eigenvalues k := by
    intro k
    let y : Fin (m - 1) → ℝ := fun p => (hP.eigenvectorBasis k).ofLp p
    have hy_norm : ∑ p : Fin (m - 1), (y p) ^ 2 = 1 := by
      have h1 := basis_inner_eq_dot Pperp hP k k; simp only [↓reduceIte] at h1
      simpa [y, sq] using h1
    let z : Fin m → ℝ := Q *ᵥ y
    have hz_norm : ∑ i : Fin m, (z i) ^ 2 = 1 := (hQz_sq y).trans hy_norm
    have hz_orth : ∑ i : Fin m, u0 i * z i = 0 := hQz_orth y
    have hquad_k : ∑ i, ∑ j, z i * M i j * z j = hP.eigenvalues k := by
      rw [← hquad_P y, basis_quad_eq Pperp hP y]
      rw [Finset.sum_eq_single k]
      · have h1 := basis_inner_eq_dot Pperp hP k k; simp only [↓reduceIte] at h1
        change hP.eigenvalues k * (∑ p, y p * (hP.eigenvectorBasis k).ofLp p) ^ 2 = hP.eigenvalues k
        rw [show ∑ p, y p * (hP.eigenvectorBasis k).ofLp p = 1 from h1]; ring
      · intro j _ hjk
        have h1 := basis_inner_eq_dot Pperp hP k j; simp only [hjk.symm, ↓reduceIte] at h1
        change hP.eigenvalues j * (∑ p, y p * (hP.eigenvectorBasis j).ofLp p) ^ 2 = 0
        rw [show ∑ p, y p * (hP.eigenvectorBasis j).ofLp p = 0 from h1]; ring
      · intro h; exact absurd (Finset.mem_univ k) h
    have hex_pos : ∃ u : Fin m, 0 < z u := by
      by_contra hall; push Not at hall
      have h0 : ∀ i : Fin m, z i = 0 := fun i =>
        le_antisymm (hall i) (by
          by_contra hlt; push Not at hlt
          have hsum_neg : ∑ j : Fin m, u0 j * z j < 0 :=
            (Finset.sum_lt_sum (fun j _ => mul_nonpos_of_nonneg_of_nonpos (hu0_pos j).le (hall j))
              ⟨i, Finset.mem_univ i, mul_neg_of_pos_of_neg (hu0_pos i) hlt⟩).trans_eq (by simp)
          linarith)
      have : ∑ i : Fin m, (z i) ^ 2 = 0 := Finset.sum_eq_zero fun i _ => by rw [h0 i]; ring
      linarith
    have hex_neg : ∃ v : Fin m, z v < 0 := by
      by_contra hall; push Not at hall
      have h0 : ∀ i : Fin m, z i = 0 := fun i =>
        le_antisymm (by
          by_contra hgt; push Not at hgt
          have hsum_pos : 0 < ∑ j : Fin m, u0 j * z j :=
            (Finset.sum_lt_sum (fun j _ => mul_nonneg (hu0_pos j).le (hall j))
              ⟨i, Finset.mem_univ i, mul_pos (hu0_pos i) hgt⟩).trans_eq' (by simp)
          linarith) (hall i)
      have : ∑ i : Fin m, (z i) ^ 2 = 0 := Finset.sum_eq_zero fun i _ => by rw [h0 i]; ring
      linarith
    obtain ⟨u, hzu⟩ := hex_pos
    obtain ⟨v, hzv⟩ := hex_neg
    by_contra hle; push Not at hle
    set S : ℝ := ∑ i : Fin m, ∑ j : Fin m, u0 i * M i j * u0 j
    set b0 : ℝ := ∑ i : Fin m, ∑ j : Fin m, u0 i * M i j * z j
    have hexp : ∀ t : ℝ, ∑ i : Fin m, ∑ j : Fin m, (u0 i + t * z i) * M i j * (u0 j + t * z j) =
        S + 2 * b0 * t + hP.eigenvalues k * t ^ 2 := fun t => by
      have hpt : ∀ i j : Fin m, (u0 i + t * z i) * M i j * (u0 j + t * z j) =
          u0 i * M i j * u0 j + t * (u0 i * M i j * z j) +
          t * (z i * M i j * u0 j) + t ^ 2 * (z i * M i j * z j) := fun i j => by ring
      have hsp : ∑ i : Fin m, ∑ j : Fin m, (u0 i + t * z i) * M i j * (u0 j + t * z j) =
          (∑ i, ∑ j, u0 i * M i j * u0 j) + t * (∑ i, ∑ j, u0 i * M i j * z j) +
          t * (∑ i, ∑ j, z i * M i j * u0 j) + t ^ 2 * (∑ i, ∑ j, z i * M i j * z j) := by
        simp_rw [hpt, Finset.sum_add_distrib]
        congr 1
        · congr 1
          · congr 1
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
          · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
        · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
      have hsym : ∑ i : Fin m, ∑ j : Fin m, z i * M i j * u0 j = b0 := by
        dsimp only [b0]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by rw [hM_symm i j]; ring
      rw [hsp, hsym, hquad_k]; dsimp only [S, b0]; ring
    set t1 : ℝ := -(u0 u) / z u
    set t2 : ℝ := -(u0 v) / z v
    have ht1_neg : t1 < 0 := div_neg_of_neg_of_pos (by linarith [hu0_pos u]) hzu
    have ht2_pos : 0 < t2 := div_pos_of_neg_of_neg (by linarith [hu0_pos v]) hzv
    have hz1 : u0 u + t1 * z u = 0 := by dsimp [t1]; rw [div_mul_cancel₀ _ hzu.ne']; ring
    have hz2 : u0 v + t2 * z v = 0 := by dsimp [t2]; rw [div_mul_cancel₀ _ hzv.ne]; ring
    have hf1 : 0 ≤ S + 2 * b0 * t1 + hP.eigenvalues k * t1 ^ 2 := by
      rw [← hexp t1]; exact hsub_psd u (fun i => u0 i + t1 * z i) hz1
    have hf2 : 0 ≤ S + 2 * b0 * t2 + hP.eigenvalues k * t2 ^ 2 := by
      rw [← hexp t2]; exact hsub_psd v (fun i => u0 i + t2 * z i) hz2
    have hcomb : 0 ≤ t2 * (S + 2 * b0 * t1 + hP.eigenvalues k * t1 ^ 2) +
        (-t1) * (S + 2 * b0 * t2 + hP.eigenvalues k * t2 ^ 2) := by
      nlinarith only [hf1, hf2, ht1_neg, ht2_pos]
    have hid : t2 * (S + 2 * b0 * t1 + hP.eigenvalues k * t1 ^ 2) +
        (-t1) * (S + 2 * b0 * t2 + hP.eigenvalues k * t2 ^ 2) =
        (t2 - t1) * (S + hP.eigenvalues k * (-t1 * t2)) := by ring
    have hneg_prod : 0 < -t1 * t2 := mul_pos (by linarith) ht2_pos
    have ha_le : hP.eigenvalues k * (-t1 * t2) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle hneg_prod.le
    nlinarith only [hcomb, hid, ht1_neg, ht2_pos, hu0_neg, ha_le]
  -- Step 2: 5-line Unit-Vector Ellipsoid Trace Cancellation!
  let u : Fin (m - 1) → Fin (m - 1) → ℝ := fun k p => (hP.eigenvectorBasis k).ofLp p
  let lam : Fin (m - 1) → ℝ := fun k => hP.eigenvalues k
  set S : ℝ := ∑ i : Fin m, ∑ j : Fin m, u0 i * M i j * u0 j
  set ρ0 : ℝ := -S
  have hρ0_pos : 0 < ρ0 := by dsimp [ρ0, S]; linarith
  let bvec : Fin (m - 1) → ℝ := fun p => ∑ i : Fin m, Q i p * ∑ j : Fin m, M i j * u0 j
  let bk : Fin (m - 1) → ℝ := fun k => ∑ p : Fin (m - 1), bvec p * u k p
  let ystar : Fin (m - 1) → ℝ := fun p => -∑ k : Fin (m - 1), (bk k / lam k) * u k p
  have hystar_coord : ∀ k : Fin (m - 1), ∑ p : Fin (m - 1), ystar p * u k p = -(bk k / lam k) := fun k => by
    dsimp only [ystar]
    simp_rw [neg_mul, Finset.sum_neg_distrib, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm, Finset.sum_eq_single k]
    · rw [← Finset.mul_sum]
      have h1 := basis_inner_eq_dot Pperp hP k k; simp only [↓reduceIte] at h1
      change -((bk k / lam k) * ∑ p, u k p * u k p) = -(bk k / lam k)
      rw [h1, mul_one]
    · intro j _ hjk
      rw [← Finset.mul_sum]
      have h1 := basis_inner_eq_dot Pperp hP j k; simp only [hjk, ↓reduceIte] at h1
      change (bk j / lam j) * ∑ p, u j p * u k p = 0
      rw [h1, mul_zero]
    · intro h; exact absurd (Finset.mem_univ k) h
  set Qstar : ℝ := ∑ k : Fin (m - 1), (bk k) ^ 2 / lam k
  set Nstar : ℝ := ∑ k : Fin (m - 1), (bk k) ^ 2 / (lam k) ^ 2
  set R2 : ℝ := ρ0 + Qstar
  have hystar_norm : ∑ p : Fin (m - 1), (ystar p) ^ 2 = Nstar := by
    have hp := basis_parseval Pperp hP ystar ystar
    have hl : ∑ p : Fin (m - 1), ystar p * ystar p = ∑ p : Fin (m - 1), (ystar p) ^ 2 :=
      Finset.sum_congr rfl fun p _ => by ring
    rw [← hl, ← hp]
    refine Finset.sum_congr rfl fun k _ => ?_
    change (∑ p, ystar p * u k p) * (∑ p, ystar p * u k p) = (bk k) ^ 2 / (lam k) ^ 2
    rw [hystar_coord k]; ring
  have hcomplete : ∀ z : Fin (m - 1) → ℝ,
      ∑ i : Fin m, ∑ j : Fin m,
        (u0 i + (Q *ᵥ (ystar + z)) i) * M i j * (u0 j + (Q *ᵥ (ystar + z)) j) =
      (∑ k : Fin (m - 1), lam k * (∑ p : Fin (m - 1), z p * u k p) ^ 2) - R2 := by
    intro z
    set y : Fin (m - 1) → ℝ := ystar + z
    have hpt : ∀ i j : Fin m, (u0 i + (Q *ᵥ y) i) * M i j * (u0 j + (Q *ᵥ y) j) =
        u0 i * M i j * u0 j + (Q *ᵥ y) i * M i j * u0 j + u0 i * M i j * (Q *ᵥ y) j +
        (Q *ᵥ y) i * M i j * (Q *ᵥ y) j := fun i j => by ring
    have hsp : ∑ i : Fin m, ∑ j : Fin m, (u0 i + (Q *ᵥ y) i) * M i j * (u0 j + (Q *ᵥ y) j) =
        (∑ i, ∑ j, u0 i * M i j * u0 j) + (∑ i, ∑ j, (Q *ᵥ y) i * M i j * u0 j) +
        (∑ i, ∑ j, u0 i * M i j * (Q *ᵥ y) j) + (∑ i, ∑ j, (Q *ᵥ y) i * M i j * (Q *ᵥ y) j) := by
      simp_rw [hpt, Finset.sum_add_distrib]
    rw [hsp]
    have h10 : ∑ i : Fin m, ∑ j : Fin m, (Q *ᵥ y) i * M i j * u0 j = ∑ p : Fin (m - 1), bvec p * y p := by
      have h1 : ∀ i : Fin m, ∑ j : Fin m, (Q *ᵥ y) i * M i j * u0 j =
          ∑ p : Fin (m - 1), (Q i p * y p) * (∑ j : Fin m, M i j * u0 j) := fun i => by
        calc ∑ j : Fin m, (Q *ᵥ y) i * M i j * u0 j
            = (Q *ᵥ y) i * ∑ j : Fin m, M i j * u0 j := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
          _ = (∑ p : Fin (m - 1), Q i p * y p) * ∑ j : Fin m, M i j * u0 j := rfl
          _ = ∑ p : Fin (m - 1), (Q i p * y p) * ∑ j : Fin m, M i j * u0 j := Finset.sum_mul _ _ _
      have h2 : ∑ i : Fin m, ∑ j : Fin m, (Q *ᵥ y) i * M i j * u0 j =
          ∑ i : Fin m, ∑ p : Fin (m - 1), (Q i p * y p) * (∑ j : Fin m, M i j * u0 j) :=
        Finset.sum_congr rfl fun i _ => h1 i
      rw [h2, Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      dsimp only [bvec]; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by ring
    have h01 : ∑ i : Fin m, ∑ j : Fin m, u0 i * M i j * (Q *ᵥ y) j = ∑ p : Fin (m - 1), bvec p * y p := by
      rw [← h10, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by rw [hM_symm i j]; ring
    have h11 : ∑ i : Fin m, ∑ j : Fin m, (Q *ᵥ y) i * M i j * (Q *ᵥ y) j =
        ∑ k : Fin (m - 1), lam k * (∑ p : Fin (m - 1), y p * u k p) ^ 2 := by
      rw [← hquad_P y, basis_quad_eq Pperp hP y]
    have hby : ∑ p : Fin (m - 1), bvec p * y p = ∑ k : Fin (m - 1), bk k * (∑ p : Fin (m - 1), y p * u k p) :=
      (basis_parseval Pperp hP bvec y).symm
    rw [h10, h01, h11, hby]
    have hcoord : ∀ k : Fin (m - 1), ∑ p : Fin (m - 1), y p * u k p =
        -(bk k / lam k) + ∑ p : Fin (m - 1), z p * u k p := fun k => by
      dsimp only [y, Pi.add_apply]; simp_rw [add_mul, Finset.sum_add_distrib, hystar_coord k]
    have hsum_eq : (∑ k : Fin (m - 1), bk k * (∑ p : Fin (m - 1), y p * u k p)) +
        (∑ k : Fin (m - 1), bk k * (∑ p : Fin (m - 1), y p * u k p)) +
        (∑ k : Fin (m - 1), lam k * (∑ p : Fin (m - 1), y p * u k p) ^ 2) =
        (∑ k : Fin (m - 1), lam k * (∑ p : Fin (m - 1), z p * u k p) ^ 2) - Qstar := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      dsimp only [Qstar]; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hcoord k]; have hlk : lam k ≠ 0 := (hP_pos k).ne'; field_simp [hlk]; ring
    have hS_def : ∑ i : Fin m, ∑ j : Fin m, u0 i * M i j * u0 j = S := rfl
    rw [hS_def]; dsimp only [R2, ρ0]; linarith
  let av : Fin m → Fin (m - 1) → ℝ := fun v p => Q v p
  let qv : Fin m → ℝ := fun v => ∑ k : Fin (m - 1), (∑ p : Fin (m - 1), av v p * u k p) ^ 2 / lam k
  let cv : Fin m → ℝ := fun v => u0 v + (Q *ᵥ ystar) v
  have hper_v : ∀ v : Fin m, R2 * qv v ≤ (cv v) ^ 2 := by
    intro v
    have hsum_av2 : ∑ k : Fin (m - 1), (∑ p : Fin (m - 1), av v p * u k p) ^ 2 = 1 - (u0 v) ^ 2 := by
      have hp := basis_parseval Pperp hP (av v) (av v)
      have h1 : ∑ k : Fin (m - 1), (∑ p : Fin (m - 1), av v p * u k p) ^ 2 =
          ∑ p : Fin (m - 1), av v p * av v p := by simpa [sq] using hp
      rw [h1]
      have h2 := congrFun (congrFun hQQT v) v
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.sub_apply, Matrix.one_apply, ↓reduceIte,
        Matrix.of_apply] at h2
      linarith [sq (u0 v)]
    have hqv_pos : 0 < qv v := by
      have h1mu : 0 < 1 - (u0 v) ^ 2 := by
        have hsp := Finset.add_sum_erase Finset.univ (fun i : Fin m => (u0 i) ^ 2) (Finset.mem_univ v)
        have hne : (Finset.univ.erase v : Finset (Fin m)).Nonempty := by
          refine Finset.card_pos.mp ?_
          rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]; omega
        obtain ⟨v2, hv2⟩ := hne
        have hpos2 : 0 < ∑ i ∈ Finset.univ.erase v, (u0 i) ^ 2 :=
          lt_of_lt_of_le (sq_pos_of_pos (hu0_pos v2))
            (Finset.single_le_sum (fun i _ => sq_nonneg (u0 i)) hv2)
        linarith
      have hex : ∃ k : Fin (m - 1), 0 < (∑ p : Fin (m - 1), av v p * u k p) ^ 2 := by
        by_contra hall; push Not at hall
        have h0 : ∑ k : Fin (m - 1), (∑ p : Fin (m - 1), av v p * u k p) ^ 2 = 0 :=
          Finset.sum_eq_zero fun k _ => le_antisymm (hall k) (sq_nonneg _)
        linarith
      obtain ⟨k₁, hk₁⟩ := hex
      exact lt_of_lt_of_le (div_pos hk₁ (hP_pos k₁))
        (Finset.single_le_sum (f := fun k => (∑ p : Fin (m - 1), av v p * u k p) ^ 2 / lam k)
          (fun k _ => div_nonneg (sq_nonneg _) (hP_pos k).le) (Finset.mem_univ k₁))
    let zv : Fin (m - 1) → ℝ := fun p =>
      -(cv v / qv v) * ∑ k : Fin (m - 1), ((∑ j : Fin (m - 1), av v j * u k j) / lam k) * u k p
    have hzv_coord : ∀ k : Fin (m - 1), ∑ p : Fin (m - 1), zv p * u k p =
        -(cv v / qv v) * ((∑ j : Fin (m - 1), av v j * u k j) / lam k) := fun k => by
      dsimp only [zv]
      have ht : ∀ p : Fin (m - 1),
          (-(cv v / qv v) * ∑ j : Fin (m - 1), ((∑ l, av v l * u j l) / lam j) * u j p) * u k p =
          -(cv v / qv v) * ∑ j : Fin (m - 1), ((∑ l, av v l * u j l) / lam j) * (u j p * u k p) := fun p => by
        rw [mul_assoc, Finset.sum_mul]; congr 1; refine Finset.sum_congr rfl fun j _ => by ring
      simp_rw [ht, ← Finset.mul_sum]; congr 1; rw [Finset.sum_comm, Finset.sum_eq_single k]
      · rw [← Finset.mul_sum]
        have h1 := basis_inner_eq_dot Pperp hP k k; simp only [↓reduceIte] at h1
        change ((∑ l, av v l * u k l) / lam k) * ∑ p, u k p * u k p = _
        rw [h1, mul_one]
      · intro j _ hjk
        rw [← Finset.mul_sum]
        have h1 := basis_inner_eq_dot Pperp hP j k; simp only [hjk, ↓reduceIte] at h1
        change ((∑ l, av v l * u j l) / lam j) * ∑ p, u j p * u k p = 0
        rw [h1, mul_zero]
      · intro h; exact absurd (Finset.mem_univ k) h
    have hxv_zero : u0 v + (Q *ᵥ (ystar + zv)) v = 0 := by
      rw [Matrix.mulVec_add, Pi.add_apply, ← add_assoc]
      change cv v + ∑ p : Fin (m - 1), av v p * zv p = 0
      have hdot : ∑ p : Fin (m - 1), av v p * zv p =
          ∑ k : Fin (m - 1), (∑ p, av v p * u k p) * (∑ p, zv p * u k p) :=
        (basis_parseval Pperp hP (av v) zv).symm
      rw [hdot]; simp_rw [hzv_coord]
      have hrew : ∑ k : Fin (m - 1), (∑ p, av v p * u k p) *
            (-(cv v / qv v) * ((∑ j, av v j * u k j) / lam k)) = -(cv v / qv v) * qv v := by
        dsimp only [qv]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      rw [hrew]; field_simp [hqv_pos.ne']; ring
    have hpsd_v := hsub_psd v (fun i => u0 i + (Q *ᵥ (ystar + zv)) i) hxv_zero
    rw [hcomplete zv] at hpsd_v
    have hquad_zv : ∑ k : Fin (m - 1), lam k * (∑ p : Fin (m - 1), zv p * u k p) ^ 2 = (cv v) ^ 2 / qv v := by
      simp_rw [hzv_coord]
      have hrew : ∑ k : Fin (m - 1), lam k * (-(cv v / qv v) * ((∑ j, av v j * u k j) / lam k)) ^ 2 =
          ((cv v) ^ 2 / (qv v) ^ 2) * qv v := by
        dsimp only [qv]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by have hlk := (hP_pos k).ne'; field_simp [hlk]
      rw [hrew]; field_simp [hqv_pos.ne']
    rw [hquad_zv] at hpsd_v
    exact (le_div_iff₀ hqv_pos).mp (by linarith)
  set T : ℝ := ∑ k : Fin (m - 1), 1 / lam k
  have hsum_qv : ∑ v : Fin m, qv v = T := by
    dsimp only [qv, T]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_div]; congr 1
    have h1 : ∀ v : Fin m, (∑ p : Fin (m - 1), av v p * u k p) ^ 2 = ((Q *ᵥ u k) v) ^ 2 := fun _ => rfl
    simp_rw [h1, hQz_sq (u k)]
    have h2 := basis_inner_eq_dot Pperp hP k k; simp only [↓reduceIte] at h2
    simpa [u, sq] using h2
  have hsum_cv2 : ∑ v : Fin m, (cv v) ^ 2 = 1 + Nstar := by
    have ht : ∀ v : Fin m, (cv v) ^ 2 = (u0 v) ^ 2 + 2 * (u0 v * (Q *ᵥ ystar) v) + ((Q *ᵥ ystar) v) ^ 2 :=
      fun v => by dsimp only [cv]; ring
    simp_rw [ht, Finset.sum_add_distrib, ← Finset.mul_sum, hu0_norm, hQz_orth ystar, mul_zero, add_zero,
      hQz_sq ystar, hystar_norm]
  have hNstar_le : Nstar ≤ T * Qstar := by
    dsimp only [Nstar, Qstar]; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have hleT : 1 / lam k ≤ T :=
      Finset.single_le_sum (fun j _ => one_div_nonneg.mpr (hP_pos j).le) (Finset.mem_univ k)
    have hterm : (bk k) ^ 2 / (lam k) ^ 2 = (1 / lam k) * ((bk k) ^ 2 / lam k) := by ring
    rw [hterm]; exact mul_le_mul_of_nonneg_right hleT (div_nonneg (sq_nonneg _) (hP_pos k).le)
  have hsum_bd := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hper_v v
  rw [← Finset.mul_sum, hsum_qv, hsum_cv2] at hsum_bd
  have hTρ : T * ρ0 ≤ 1 := by dsimp only [R2] at hsum_bd; linarith
  have hT_le : T ≤ 1 / ρ0 := (le_div_iff₀ hρ0_pos).mpr hTρ
  -- Step 3: HM–AM trace bound `m * (m - 2) * ρ0 ≤ M.trace`!
  have htr_P : ∑ k : Fin (m - 1), lam k = M.trace + ρ0 := by
    have h1 : ∑ k : Fin (m - 1), lam k = Pperp.trace := by
      have htr_eq := hP.trace_eq_sum_eigenvalues
      simpa [lam] using htr_eq.symm
    have h2 : Pperp.trace = (M * (Q * Qᵀ)).trace := by
      dsimp only [Pperp]; rw [Matrix.trace_mul_cycle, Matrix.trace_mul_comm (Q * Qᵀ) M]
    rw [h1, h2, hQQT, Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub]
    have h3 : (M * Matrix.of (fun i j => u0 i * u0 j)).trace = S := by
      rw [Matrix.trace]
      have ht : ∀ i : Fin m, Matrix.diag (M * Matrix.of (fun a b => u0 a * u0 b)) i =
          ∑ j : Fin m, u0 i * M i j * u0 j := fun i => by
        rw [Matrix.diag_apply, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun j _ => by simp only [Matrix.of_apply]; ring
      simp_rw [ht]; rfl
    rw [h3]; dsimp only [ρ0]; ring
  have hcs : (((m - 1 : ℕ) : ℝ)) ^ 2 ≤ (∑ k : Fin (m - 1), lam k) * T := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (m - 1)))
      (fun k => Real.sqrt (lam k)) (fun k => 1 / Real.sqrt (lam k))
    have hl : ∑ k : Fin (m - 1), Real.sqrt (lam k) * (1 / Real.sqrt (lam k)) = ((m - 1 : ℕ) : ℝ) := by
      have ht : ∀ k : Fin (m - 1), Real.sqrt (lam k) * (1 / Real.sqrt (lam k)) = 1 := fun k => by
        have hpos : 0 < Real.sqrt (lam k) := Real.sqrt_pos.mpr (hP_pos k)
        field_simp [hpos.ne']
      simp_rw [ht, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hr1 : ∑ k : Fin (m - 1), (Real.sqrt (lam k)) ^ 2 = ∑ k : Fin (m - 1), lam k :=
      Finset.sum_congr rfl fun k _ => Real.sq_sqrt (hP_pos k).le
    have hr2 : ∑ k : Fin (m - 1), (1 / Real.sqrt (lam k)) ^ 2 = T :=
      Finset.sum_congr rfl fun k _ => by rw [div_pow, one_pow, Real.sq_sqrt (hP_pos k).le]
    rw [hl, hr1, hr2] at h1; exact h1
  have htr_nn : 0 ≤ ∑ k : Fin (m - 1), lam k := Finset.sum_nonneg fun k _ => (hP_pos k).le
  have hhmam : (((m - 1 : ℕ) : ℝ)) ^ 2 * ρ0 ≤ M.trace + ρ0 := by
    have h1 : (((m - 1 : ℕ) : ℝ)) ^ 2 ≤ (M.trace + ρ0) * (1 / ρ0) := by
      rw [← htr_P]; exact hcs.trans (mul_le_mul_of_nonneg_left hT_le htr_nn)
    have h2 := mul_le_mul_of_nonneg_right h1 hρ0_pos.le
    have h3 : (M.trace + ρ0) * (1 / ρ0) * ρ0 = M.trace + ρ0 := by field_simp [hρ0_pos.ne']
    linarith
  have hm1_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ m)]; simp
  rw [hm1_cast] at hhmam
  refine ⟨hP, hP_pos, hT_le, ?_⟩
  have hid : (m : ℝ) * ((m : ℝ) - 2) * ρ0 = (((m : ℝ) - 1) ^ 2 - 1) * ρ0 := by ring
  linarith

/-- **Proposition 6.2(2) (Universal Irregular `E_reg` Principal-Submatrix-PSD Bound — ZERO Out-Regularity, ZERO `w`, ZERO `q₀`!):**
    For ANY `m ≥ 3`, ANY `q > 0`, and ANY `0-1` matrix `A : Matrix (Fin m) (Fin m) ℝ` whose
    all-shift matrix `M̃_{Φ_q}(A)` has every `(m - 1) × (m - 1)` principal submatrix PSD:
    putting `rbar := (1/m) ∑_{i,j} A i j`, `V_+ := (1/m) ∑_i (d⁺_i - rbar)²`, `V_- := (1/m) ∑_j (d⁻_j - rbar)²`,
    and `E_reg := q² rbar² - (m - 1)² - q² (m - 1) V_+`, whenever `0 < E_reg` we MUST have
    `(m - 1) * E_reg < q² * (m * rbar - rbar² - V_+ - V_-)`! -/
theorem irregular_Ereg_subpsd_bound {m : ℕ} (hm : 3 ≤ m) {q : ℝ} (hq_pos : 0 < q)
    (A : Matrix (Fin m) (Fin m) ℝ)
    (hA01 : ∀ i j, A i j = 0 ∨ A i j = 1)
    (hsub_psd : ∀ (v : Fin m) (y : Fin m → ℝ), y v = 0 →
      0 ≤ q ^ 2 * ((∑ i, (∑ j, A i j * y j) ^ 2) -
            (∑ i, ∑ j, A i j * y j) ^ 2 / ((m : ℝ) - 1)) +
          ((∑ i, y i) ^ 2 - ∑ i, (y i) ^ 2))
    (hE_pos :
      let dOut : Fin m → ℝ := fun i => ∑ j : Fin m, A i j
      let rbar : ℝ := (∑ i : Fin m, dOut i) / (m : ℝ)
      let Vp : ℝ := (∑ i : Fin m, (dOut i - rbar) ^ 2) / (m : ℝ)
      0 < q ^ 2 * rbar ^ 2 - ((m : ℝ) - 1) ^ 2 - q ^ 2 * ((m : ℝ) - 1) * Vp) :
    let dOut : Fin m → ℝ := fun i => ∑ j : Fin m, A i j
    let dIn : Fin m → ℝ := fun j => ∑ i : Fin m, A i j
    let rbar : ℝ := (∑ i : Fin m, dOut i) / (m : ℝ)
    let Vp : ℝ := (∑ i : Fin m, (dOut i - rbar) ^ 2) / (m : ℝ)
    let Vm : ℝ := (∑ j : Fin m, (dIn j - rbar) ^ 2) / (m : ℝ)
    let Ereg : ℝ := q ^ 2 * rbar ^ 2 - ((m : ℝ) - 1) ^ 2 - q ^ 2 * ((m : ℝ) - 1) * Vp
    ((m : ℝ) - 1) * Ereg < q ^ 2 * ((m : ℝ) * rbar - rbar ^ 2 - Vp - Vm) := by
  dsimp only at hE_pos ⊢
  have hm_ge3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  let dOut : Fin m → ℝ := fun i => ∑ j : Fin m, A i j
  let dIn : Fin m → ℝ := fun j => ∑ i : Fin m, A i j
  set rbar : ℝ := (∑ i : Fin m, dOut i) / (m : ℝ)
  set Vp : ℝ := (∑ i : Fin m, (dOut i - rbar) ^ 2) / (m : ℝ)
  set Vm : ℝ := (∑ j : Fin m, (dIn j - rbar) ^ 2) / (m : ℝ)
  set Ereg : ℝ := q ^ 2 * rbar ^ 2 - ((m : ℝ) - 1) ^ 2 - q ^ 2 * ((m : ℝ) - 1) * Vp
  have hsum_out : ∑ i : Fin m, dOut i = (m : ℝ) * rbar := by dsimp [rbar]; field_simp [hm_pos.ne']
  have hsum_in : ∑ j : Fin m, dIn j = (m : ℝ) * rbar := by
    have : ∑ j : Fin m, dIn j = ∑ i : Fin m, dOut i := Finset.sum_comm
    rw [this, hsum_out]
  have hsum_out2 : ∑ i : Fin m, (dOut i) ^ 2 = (m : ℝ) * Vp + (m : ℝ) * rbar ^ 2 := by
    have h1 : ∑ i : Fin m, (dOut i - rbar) ^ 2 = (m : ℝ) * Vp := by dsimp [Vp]; field_simp [hm_pos.ne']
    have ht : ∀ i, (dOut i - rbar) ^ 2 = (dOut i) ^ 2 - 2 * rbar * dOut i + rbar ^ 2 := fun _ => by ring
    simp_rw [ht, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsum_out] at h1
    linarith
  have hsum_in2 : ∑ j : Fin m, (dIn j) ^ 2 = (m : ℝ) * Vm + (m : ℝ) * rbar ^ 2 := by
    have h1 : ∑ j : Fin m, (dIn j - rbar) ^ 2 = (m : ℝ) * Vm := by dsimp [Vm]; field_simp [hm_pos.ne']
    have ht : ∀ j, (dIn j - rbar) ^ 2 = (dIn j) ^ 2 - 2 * rbar * dIn j + rbar ^ 2 := fun _ => by ring
    simp_rw [ht, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsum_in] at h1
    linarith
  let Mq : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j =>
    q ^ 2 * ((∑ k : Fin m, A k i * A k j) - dIn i * dIn j / ((m : ℝ) - 1)) +
      (1 - if i = j then (1 : ℝ) else 0)
  have hMq : Mq.IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, Mq, Matrix.of_apply]
    have h1 : ∑ k : Fin m, A k j * A k i = ∑ k : Fin m, A k i * A k j :=
      Finset.sum_congr rfl fun k _ => mul_comm _ _
    rw [h1, mul_comm (dIn j)]; by_cases hij : i = j <;> simp [hij, eq_comm]
  have hMq_quad : ∀ y : Fin m → ℝ,
      ∑ i : Fin m, ∑ j : Fin m, y i * Mq i j * y j =
        q ^ 2 * ((∑ k : Fin m, (∑ j : Fin m, A k j * y j) ^ 2) -
          (∑ k : Fin m, ∑ j : Fin m, A k j * y j) ^ 2 / ((m : ℝ) - 1)) +
        ((∑ i : Fin m, y i) ^ 2 - ∑ i : Fin m, (y i) ^ 2) := fun y => by
    have hterm : ∀ i j : Fin m, y i * Mq i j * y j =
        q ^ 2 * (∑ k : Fin m, (A k i * y i) * (A k j * y j)) -
        (q ^ 2 / ((m : ℝ) - 1)) * ((dIn i * y i) * (dIn j * y j)) +
        y i * y j - (if i = j then (y i) ^ 2 else 0) := fun i j => by
      simp only [Mq, Matrix.of_apply]
      have hsum : y i * (∑ k, A k i * A k j) * y j = ∑ k, (A k i * y i) * (A k j * y j) := by
        rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte]
        have : y i * (q ^ 2 * ((∑ k, A k i * A k i) - dIn i * dIn i / ((m : ℝ) - 1)) + (1 - 1)) * y i =
            q ^ 2 * (y i * (∑ k, A k i * A k i) * y i) -
            (q ^ 2 / ((m : ℝ) - 1)) * ((dIn i * y i) * (dIn i * y i)) := by ring
        rw [this, hsum]; ring
      · simp only [hij, ↓reduceIte]
        have : y i * (q ^ 2 * ((∑ k, A k i * A k j) - dIn i * dIn j / ((m : ℝ) - 1)) + (1 - 0)) * y j =
            q ^ 2 * (y i * (∑ k, A k i * A k j) * y j) -
            (q ^ 2 / ((m : ℝ) - 1)) * ((dIn i * y i) * (dIn j * y j)) + y i * y j := by ring
        rw [this, hsum]; ring
    simp_rw [hterm]
    have hsplit : ∑ i : Fin m, ∑ j : Fin m,
        (q ^ 2 * (∑ k : Fin m, (A k i * y i) * (A k j * y j)) -
          (q ^ 2 / ((m : ℝ) - 1)) * ((dIn i * y i) * (dIn j * y j)) +
          y i * y j - (if i = j then (y i) ^ 2 else 0)) =
        q ^ 2 * (∑ i, ∑ j, ∑ k, (A k i * y i) * (A k j * y j)) -
        (q ^ 2 / ((m : ℝ) - 1)) * (∑ i, ∑ j, (dIn i * y i) * (dIn j * y j)) +
        (∑ i, ∑ j, y i * y j) - (∑ i, ∑ j, if i = j then (y i) ^ 2 else 0) := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsplit]
    have hS1 : ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, (A k i * y i) * (A k j * y j) =
        ∑ k : Fin m, (∑ j : Fin m, A k j * y j) ^ 2 := by
      calc ∑ i, ∑ j, ∑ k, (A k i * y i) * (A k j * y j)
          = ∑ i, ∑ k, ∑ j, (A k i * y i) * (A k j * y j) := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ k, ∑ i, ∑ j, (A k i * y i) * (A k j * y j) := Finset.sum_comm
        _ = ∑ k, (∑ j, A k j * y j) ^ 2 := Finset.sum_congr rfl fun k _ => by
              rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    have hS2 : ∑ i : Fin m, ∑ j : Fin m, (dIn i * y i) * (dIn j * y j) =
        (∑ k : Fin m, ∑ j : Fin m, A k j * y j) ^ 2 := by
      have hsum : ∑ i : Fin m, dIn i * y i = ∑ k : Fin m, ∑ j : Fin m, A k j * y j := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => by dsimp [dIn]; rw [Finset.sum_mul]
      rw [← hsum, sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    have hS3 : ∑ i : Fin m, ∑ j : Fin m, y i * y j = (∑ i : Fin m, y i) ^ 2 := by
      rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    have hS4 : ∑ i : Fin m, ∑ j : Fin m, (if i = j then (y i) ^ 2 else 0) = ∑ i : Fin m, (y i) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]; simp; intro j _ hji; simp [hji.symm]; intro h; exact absurd (Finset.mem_univ i) h
    rw [hS1, hS2, hS3, hS4]; ring
  have hones_eq : ∑ i : Fin m, ∑ j : Fin m, Mq i j = -((m : ℝ) * Ereg / ((m : ℝ) - 1)) := by
    have h1 := hMq_quad (fun _ => (1 : ℝ))
    simp only [one_mul, mul_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h1
    rw [h1]
    change q ^ 2 * ((∑ k : Fin m, (dOut k) ^ 2) - (∑ k : Fin m, dOut k) ^ 2 / ((m : ℝ) - 1)) +
      ((m : ℝ) ^ 2 - (m : ℝ)) = -((m : ℝ) * Ereg / ((m : ℝ) - 1))
    rw [hsum_out2, hsum_out]; dsimp only [Ereg]; field_simp [hm1_pos.ne']; ring
  have hones_neg : ∑ i : Fin m, ∑ j : Fin m, Mq i j < 0 := by
    rw [hones_eq]
    have hpos : 0 < (m : ℝ) * Ereg / ((m : ℝ) - 1) := div_pos (mul_pos hm_pos hE_pos) hm1_pos
    linarith
  obtain ⟨Q, hQTQ, hQQT, hQ_col⟩ := exists_orthonormal_compl_ones (by omega : 2 ≤ m)
  obtain ⟨hP, hP_pos, htr_le⟩ := barycenter_ellipsoid_trace_bound hm Mq hMq hones_neg
    (fun v y hyv => by rw [hMq_quad y]; exact hsub_psd v y hyv) Q hQTQ hQQT hQ_col
  have htr_bound : ∑ k : Fin (m - 1), 1 / hP.eigenvalues k ≤ ((m : ℝ) - 1) / Ereg := by
    have heq : (m : ℝ) / (-(∑ i : Fin m, ∑ j : Fin m, Mq i j)) = ((m : ℝ) - 1) / Ereg := by
      rw [hones_eq, neg_neg]; field_simp [hm_pos.ne', hm1_pos.ne', hE_pos.ne']
    linarith
  let J : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun _ _ => (1 : ℝ)
  let B_red : Matrix (Fin (m - 1)) (Fin (m - 1)) ℝ := Qᵀ * A * Q
  have hdom : ∀ y : Fin (m - 1) → ℝ,
      (∑ i, ∑ j, y i * (Qᵀ * Mq * Q) i j * y j) + (∑ i, (y i) ^ 2) ≤
        q ^ 2 * ∑ p, ((B_red *ᵥ y) p) ^ 2 := by
    intro y
    let z : Fin m → ℝ := Q *ᵥ y
    have hz_sum : ∑ i : Fin m, z i = 0 := by
      dsimp only [z, Matrix.mulVec, dotProduct]; rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun p _ => by rw [← Finset.sum_mul, hQ_col p, zero_mul]
    have hz_sq : ∑ i : Fin m, (z i) ^ 2 = ∑ p : Fin (m - 1), (y p) ^ 2 := by
      have h1 : ∑ i : Fin m, (z i) ^ 2 = dotProduct y ((Qᵀ * Q) *ᵥ y) := by
        dsimp only [z]; rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
        simp only [dotProduct]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [h1, hQTQ, Matrix.one_mulVec]; simp only [dotProduct]
      refine Finset.sum_congr rfl fun p _ => by ring
    have hPquad : ∑ i, ∑ j, y i * (Qᵀ * Mq * Q) i j * y j = ∑ i, ∑ j, z i * Mq i j * z j := by
      have hl : ∑ p₁, ∑ p₂, y p₁ * (Qᵀ * Mq * Q) p₁ p₂ * y p₂ = dotProduct y ((Qᵀ * Mq * Q) *ᵥ y) := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun p₂ _ => by ring
      have hr : ∑ i, ∑ j, z i * Mq i j * z j = dotProduct z (Mq *ᵥ z) := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [hl, hr]
      calc dotProduct y ((Qᵀ * Mq * Q) *ᵥ y)
          = dotProduct y (Qᵀ *ᵥ (Mq *ᵥ z)) := by dsimp only [z]; rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = dotProduct z (Mq *ᵥ z) := by dsimp only [z]; rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    rw [hPquad, hMq_quad z, hz_sum, ← hz_sq]
    have hrhs_eq : ∑ p : Fin (m - 1), ((B_red *ᵥ y) p) ^ 2 =
        (∑ k : Fin m, (∑ j : Fin m, A k j * z j) ^ 2) -
          (∑ k : Fin m, ∑ j : Fin m, A k j * z j) ^ 2 / (m : ℝ) := by
      have hBy : B_red *ᵥ y = Qᵀ *ᵥ (A *ᵥ z) := by
        dsimp only [B_red, z]; rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      rw [hBy]; set v : Fin m → ℝ := A *ᵥ z
      have h1 : ∑ p : Fin (m - 1), ((Qᵀ *ᵥ v) p) ^ 2 = dotProduct v ((Q * Qᵀ) *ᵥ v) := by
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
        simp only [dotProduct, Matrix.vecMul, Matrix.mulVec]
        refine Finset.sum_congr rfl fun p _ => ?_
        have h1' : ∑ i, v i * Q i p = ∑ i, Qᵀ p i * v i := Finset.sum_congr rfl fun i _ => mul_comm _ _
        rw [h1', sq]
      rw [h1, hQQT, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul]
      have hvv : dotProduct v v = ∑ k, (v k) ^ 2 := by
        simp only [dotProduct]; refine Finset.sum_congr rfl fun k _ => by ring
      have hvJv : dotProduct v ((Matrix.of fun _ _ : Fin m => (1 : ℝ)) *ᵥ v) = (∑ k, v k) ^ 2 := by
        simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, one_mul, ← Finset.sum_mul, sq]
      rw [hvv, hvJv]; dsimp only [v, Matrix.mulVec, dotProduct]; ring
    rw [hrhs_eq]
    have hdiv_le : (∑ k : Fin m, ∑ j : Fin m, A k j * z j) ^ 2 / (m : ℝ) ≤
        (∑ k : Fin m, ∑ j : Fin m, A k j * z j) ^ 2 / ((m : ℝ) - 1) :=
      div_le_div_of_nonneg_left (sq_nonneg _) hm1_pos (by linarith)
    nlinarith [sq_nonneg q, hdiv_le]
  obtain ⟨N_red, hBN, hN_frob⟩ :=
    Bred_inv_frob_le_of_Pperp_dom (Qᵀ * Mq * Q) hP hP_pos q hq_pos B_red hdom
  have hN_strict : (1 / q ^ 2) * ∑ p₁, ∑ p₂, (N_red p₁ p₂) ^ 2 < ((m : ℝ) - 1) / Ereg := by
    have huniv_ne : (Finset.univ : Finset (Fin (m - 1))).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    have hlt : ∑ k : Fin (m - 1), 1 / (hP.eigenvalues k + 1) < ∑ k : Fin (m - 1), 1 / hP.eigenvalues k :=
      Finset.sum_lt_sum_of_nonempty huniv_ne fun k _ => one_div_lt_one_div_of_lt (hP_pos k) (by linarith)
    linarith
  -- Exact Frobenius identity `‖B_red‖_F² = m * rbar - rbar² - Vp - Vm`!
  have hBred_frob : ∑ p₁ : Fin (m - 1), ∑ p₂ : Fin (m - 1), (B_red p₁ p₂) ^ 2 =
      (m : ℝ) * rbar - rbar ^ 2 - Vp - Vm := by
    have hf1 : ∑ p₁, ∑ p₂, (B_red p₁ p₂) ^ 2 = (B_redᵀ * B_red).trace := by
      rw [Matrix.trace]
      have : ∀ p₂, Matrix.diag (B_redᵀ * B_red) p₂ = ∑ p₁, (B_red p₁ p₂) ^ 2 := fun p₂ => by
        rw [Matrix.diag_apply, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun p₁ _ => by rw [Matrix.transpose_apply]; ring
      simp_rw [this]; exact Finset.sum_comm
    rw [hf1]
    have hf2 : (B_redᵀ * B_red).trace =
        (Aᵀ * A).trace - (1 / (m : ℝ)) * (Aᵀ * J * A).trace -
        (1 / (m : ℝ)) * (Aᵀ * A * J).trace + (1 / (m : ℝ) ^ 2) * (Aᵀ * J * A * J).trace := by
      have h1 : B_redᵀ * B_red = Qᵀ * Aᵀ * (Q * Qᵀ) * A * Q := by
        dsimp only [B_red]; rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
        simp only [Matrix.mul_assoc]
      rw [h1, Matrix.trace_mul_cycle]
      have h2 : (Q * Qᵀ) * Aᵀ * (Q * Qᵀ) * A =
          (1 - (1 / (m : ℝ)) • J) * Aᵀ * (1 - (1 / (m : ℝ)) • J) * A := by
        rw [hQQT]
      have h3 : Q * (Qᵀ * Aᵀ * (Q * Qᵀ)) * A = (Q * Qᵀ) * Aᵀ * (Q * Qᵀ) * A := by
        simp only [Matrix.mul_assoc]
      rw [h3, h2]
      have hexp : (1 - (1 / (m : ℝ)) • J) * Aᵀ * (1 - (1 / (m : ℝ)) • J) * A =
          Aᵀ * A - (1 / (m : ℝ)) • (Aᵀ * J * A) - (1 / (m : ℝ)) • (J * Aᵀ * A) +
          (1 / (m : ℝ) ^ 2) • (J * Aᵀ * J * A) := by
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
          Matrix.smul_mul, Matrix.mul_smul, smul_sub, smul_smul, Matrix.mul_assoc]
        have hsq : (1 / (m : ℝ)) * (1 / (m : ℝ)) = 1 / (m : ℝ) ^ 2 := by ring
        rw [hsq]; abel
      rw [hexp, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub,
        Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      have hc1 : (J * Aᵀ * A).trace = (Aᵀ * A * J).trace := by
        rw [Matrix.mul_assoc J Aᵀ A, Matrix.trace_mul_comm J (Aᵀ * A)]
      have hc2 : (J * Aᵀ * J * A).trace = (Aᵀ * J * A * J).trace := by
        rw [Matrix.mul_assoc J Aᵀ J, Matrix.mul_assoc J (Aᵀ * J) A, Matrix.trace_mul_comm J (Aᵀ * J * A)]
      rw [hc1, hc2]
    have htrAA : (Aᵀ * A).trace = (m : ℝ) * rbar := by
      rw [Matrix.trace]
      have h1 : ∀ j, Matrix.diag (Aᵀ * A) j = ∑ i, A i j := fun j => by
        rw [Matrix.diag_apply, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun i _ => by
          rw [Matrix.transpose_apply]; rcases hA01 i j with h | h <;> simp [h]
      simp_rw [h1]; exact hsum_in
    have htrAJA : (Aᵀ * J * A).trace = (m : ℝ) * Vm + (m : ℝ) * rbar ^ 2 := by
      rw [Matrix.trace]
      have h1 : ∀ j, Matrix.diag (Aᵀ * J * A) j = (dIn j) ^ 2 := fun j => by
        rw [Matrix.diag_apply, Matrix.mul_apply]
        have h2 : ∀ k, (Aᵀ * J) j k = dIn j := fun k => by
          rw [Matrix.mul_apply]; simp [J, Matrix.transpose_apply, dIn]
        simp_rw [h2, ← Finset.mul_sum]; dsimp only [dIn]; ring
      simp_rw [h1]; exact hsum_in2
    have htrAAJ : (Aᵀ * A * J).trace = (m : ℝ) * Vp + (m : ℝ) * rbar ^ 2 := by
      have hcyc : (Aᵀ * A * J).trace = (A * J * Aᵀ).trace := by
        rw [Matrix.mul_assoc, Matrix.trace_mul_comm Aᵀ (A * J)]
      rw [hcyc, Matrix.trace]
      have h1 : ∀ i, Matrix.diag (A * J * Aᵀ) i = (dOut i) ^ 2 := fun i => by
        rw [Matrix.diag_apply, Matrix.mul_apply]
        have h2 : ∀ k, (A * J) i k = dOut i := fun k => by
          rw [Matrix.mul_apply]; simp [J, dOut]
        simp_rw [h2, ← Finset.mul_sum]
        have h3 : ∑ k, Aᵀ k i = dOut i := by simp [Matrix.transpose_apply, dOut]
        rw [h3]; ring
      simp_rw [h1]; exact hsum_out2
    have htrAJAJ : (Aᵀ * J * A * J).trace = (m : ℝ) ^ 2 * rbar ^ 2 := by
      rw [Matrix.trace]
      have h1 : ∀ j, Matrix.diag (Aᵀ * J * A * J) j = dIn j * ((m : ℝ) * rbar) := fun j => by
        rw [Matrix.diag_apply, Matrix.mul_apply]
        have h2 : ∀ k, (Aᵀ * J * A) j k = dIn j * dIn k := fun k => by
          rw [Matrix.mul_apply]
          have h3 : ∀ l, (Aᵀ * J) j l = dIn j := fun l => by
            rw [Matrix.mul_apply]; simp [J, Matrix.transpose_apply, dIn]
          simp_rw [h3, ← Finset.mul_sum]; rfl
        simp_rw [h2, J, Matrix.of_apply, mul_one, ← Finset.mul_sum, hsum_in]
      simp_rw [h1, ← Finset.sum_mul, hsum_in]; ring
    rw [hf2, htrAA, htrAJA, htrAAJ, htrAJAJ]; field_simp [hm_pos.ne']; ring
  -- Cauchy–Schwarz on `m - 1 = tr(B_red * N_red) ≤ ‖B_red‖_F * ‖N_red‖_F`!
  have hcs : ((m : ℝ) - 1) ^ 2 ≤
      (∑ p₁ : Fin (m - 1), ∑ p₂ : Fin (m - 1), (B_red p₁ p₂) ^ 2) *
      (∑ p₁ : Fin (m - 1), ∑ p₂ : Fin (m - 1), (N_red p₁ p₂) ^ 2) := by
    have htr : ∑ p : Fin (m - 1) × Fin (m - 1), B_red p.1 p.2 * N_red p.2 p.1 = (m : ℝ) - 1 := by
      rw [Fintype.sum_prod_type]
      have h1 : ∀ i : Fin (m - 1), ∑ j : Fin (m - 1), B_red i j * N_red j i = 1 := fun i => by
        have h := congrFun (congrFun hBN i) i; simpa [Matrix.mul_apply, Matrix.one_apply] using h
      simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
        Nat.cast_sub (by omega : 1 ≤ m)]; simp
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (m - 1) × Fin (m - 1)))
      (fun p => B_red p.1 p.2) (fun p => N_red p.2 p.1)
    rw [htr, Fintype.sum_prod_type, Fintype.sum_prod_type] at h1
    have hswap : ∑ x : Fin (m - 1), ∑ y : Fin (m - 1), (N_red y x) ^ 2 =
        ∑ p₁ : Fin (m - 1), ∑ p₂ : Fin (m - 1), (N_red p₁ p₂) ^ 2 := Finset.sum_comm
    rw [hswap] at h1; exact h1
  have hN_lt : ∑ p₁, ∑ p₂, (N_red p₁ p₂) ^ 2 < q ^ 2 * (((m : ℝ) - 1) / Ereg) := by
    have h1 := mul_lt_mul_of_pos_left hN_strict (sq_pos_of_pos hq_pos)
    have h2 : q ^ 2 * ((1 / q ^ 2) * ∑ p₁, ∑ p₂, (N_red p₁ p₂) ^ 2) =
        ∑ p₁, ∑ p₂, (N_red p₁ p₂) ^ 2 := by field_simp [hq_pos.ne']
    linarith
  have hB_pos : 0 < ∑ p₁ : Fin (m - 1), ∑ p₂ : Fin (m - 1), (B_red p₁ p₂) ^ 2 := by
    have hnn : 0 ≤ ∑ p₁ : Fin (m - 1), ∑ p₂ : Fin (m - 1), (B_red p₁ p₂) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    by_contra hle; push Not at hle
    have h0 : ∑ p₁ : Fin (m - 1), ∑ p₂ : Fin (m - 1), (B_red p₁ p₂) ^ 2 = 0 := le_antisymm hle hnn
    rw [h0, zero_mul] at hcs; nlinarith [sq_pos_of_pos hm1_pos]
  have hprod : ((m : ℝ) - 1) ^ 2 <
      ((m : ℝ) * rbar - rbar ^ 2 - Vp - Vm) * (q ^ 2 * (((m : ℝ) - 1) / Ereg)) := by
    rw [← hBred_frob]
    exact lt_of_le_of_lt hcs (mul_lt_mul_of_pos_left hN_lt hB_pos)
  have hclear := mul_lt_mul_of_pos_right hprod hE_pos
  have hr : ((m : ℝ) * rbar - rbar ^ 2 - Vp - Vm) * (q ^ 2 * (((m : ℝ) - 1) / Ereg)) * Ereg =
      ((m : ℝ) - 1) * (q ^ 2 * ((m : ℝ) * rbar - rbar ^ 2 - Vp - Vm)) := by
    field_simp [hE_pos.ne']
  nlinarith only [hclear, hr, hm1_pos]

/-- **Theorem E11 (Barycenter-Ellipsoid Septic Refutation of `q = 5, m = 5r - 1 (r ≥ 4)` — ZERO `w`, ZERO `q₀`, ZERO Global PSD, ZERO In-Regularity!):** -/
theorem no_outRegular_5r_sub_one_subpsd_of_r_ge_4 {m r : ℕ} (hm : m = 5 * r - 1) (hr : 4 ≤ r)
    (A : Matrix (Fin m) (Fin m) ℝ)
    (hA01 : ∀ i j, A i j = 0 ∨ A i j = 1)
    (hrow : ∀ i, ∑ j, A i j = (r : ℝ))
    (htr5 : (A ^ 5).trace = 0)
    (hsub_psd : ∀ (v : Fin m) (y : Fin m → ℝ), y v = 0 →
      0 ≤ 25 * ((∑ i, (∑ j, A i j * y j) ^ 2) - (∑ i, ∑ j, A i j * y j) ^ 2 / ((m : ℝ) - 1)) +
        ((∑ i, y i) ^ 2 - ∑ i, (y i) ^ 2)) :
    False := by
  subst hm
  have hm19 : 19 ≤ 5 * r - 1 := by omega
  have hm_pos : (0 : ℝ) < ((5 * r - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 5 * r - 1)
  have hm_eq : ((5 * r - 1 : ℕ) : ℝ) = 5 * (r : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 5 * r)]; push_cast; ring
  have hm1_pos : (0 : ℝ) < ((5 * r - 1 : ℕ) : ℝ) - 1 := by
    have : (19 : ℝ) ≤ ((5 * r - 1 : ℕ) : ℝ) := by exact_mod_cast hm19
    linarith
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  let dIn : Fin (5 * r - 1) → ℝ := fun j => ∑ k : Fin (5 * r - 1), A k j
  let Mq : Matrix (Fin (5 * r - 1)) (Fin (5 * r - 1)) ℝ := Matrix.of fun i j =>
    25 * ((∑ k : Fin (5 * r - 1), A k i * A k j) - dIn i * dIn j / (((5 * r - 1 : ℕ) : ℝ) - 1)) +
      (1 - if i = j then (1 : ℝ) else 0)
  have hMq : Mq.IsHermitian := by
    ext i j; simp only [Matrix.conjTranspose_apply, star_trivial, Mq, Matrix.of_apply]
    have h1 : ∑ k, A k j * A k i = ∑ k, A k i * A k j := Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [h1, mul_comm (dIn j)]; by_cases hij : i = j <;> simp [hij, eq_comm]
  have hMq_quad : ∀ y : Fin (5 * r - 1) → ℝ,
      ∑ i, ∑ j, y i * Mq i j * y j =
        25 * ((∑ k, (∑ j, A k j * y j) ^ 2) -
          (∑ k, ∑ j, A k j * y j) ^ 2 / (((5 * r - 1 : ℕ) : ℝ) - 1)) +
        ((∑ i, y i) ^ 2 - ∑ i, (y i) ^ 2) := fun y => by
    have hterm : ∀ i j, y i * Mq i j * y j =
        25 * (∑ k, (A k i * y i) * (A k j * y j)) -
        (25 / (((5 * r - 1 : ℕ) : ℝ) - 1)) * ((dIn i * y i) * (dIn j * y j)) +
        y i * y j - (if i = j then (y i) ^ 2 else 0) := fun i j => by
      simp only [Mq, Matrix.of_apply]
      have hsum : y i * (∑ k, A k i * A k j) * y j = ∑ k, (A k i * y i) * (A k j * y j) := by
        rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by ring
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte]
        have : y i * (25 * ((∑ k, A k i * A k i) - dIn i * dIn i / (((5 * r - 1 : ℕ) : ℝ) - 1)) + (1 - 1)) * y i =
            25 * (y i * (∑ k, A k i * A k i) * y i) -
            (25 / (((5 * r - 1 : ℕ) : ℝ) - 1)) * ((dIn i * y i) * (dIn i * y i)) := by ring
        rw [this, hsum]; ring
      · simp only [hij, ↓reduceIte]
        have : y i * (25 * ((∑ k, A k i * A k j) - dIn i * dIn j / (((5 * r - 1 : ℕ) : ℝ) - 1)) + (1 - 0)) * y j =
            25 * (y i * (∑ k, A k i * A k j) * y j) -
            (25 / (((5 * r - 1 : ℕ) : ℝ) - 1)) * ((dIn i * y i) * (dIn j * y j)) + y i * y j := by ring
        rw [this, hsum]; ring
    simp_rw [hterm]
    have hsplit : ∑ i, ∑ j,
        (25 * (∑ k, (A k i * y i) * (A k j * y j)) -
          (25 / (((5 * r - 1 : ℕ) : ℝ) - 1)) * ((dIn i * y i) * (dIn j * y j)) +
          y i * y j - (if i = j then (y i) ^ 2 else 0)) =
        25 * (∑ i, ∑ j, ∑ k, (A k i * y i) * (A k j * y j)) -
        (25 / (((5 * r - 1 : ℕ) : ℝ) - 1)) * (∑ i, ∑ j, (dIn i * y i) * (dIn j * y j)) +
        (∑ i, ∑ j, y i * y j) - (∑ i, ∑ j, if i = j then (y i) ^ 2 else 0) := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsplit]
    have hS1 : ∑ i, ∑ j, ∑ k, (A k i * y i) * (A k j * y j) = ∑ k, (∑ j, A k j * y j) ^ 2 := by
      calc ∑ i, ∑ j, ∑ k, (A k i * y i) * (A k j * y j)
          = ∑ i, ∑ k, ∑ j, (A k i * y i) * (A k j * y j) := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ k, ∑ i, ∑ j, (A k i * y i) * (A k j * y j) := Finset.sum_comm
        _ = ∑ k, (∑ j, A k j * y j) ^ 2 := Finset.sum_congr rfl fun k _ => by
              rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
    have hS2 : ∑ i, ∑ j, (dIn i * y i) * (dIn j * y j) = (∑ k, ∑ j, A k j * y j) ^ 2 := by
      have hsum : ∑ i, dIn i * y i = ∑ k, ∑ j, A k j * y j := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => by dsimp [dIn]; rw [Finset.sum_mul]
      rw [← hsum, sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
    have hS3 : ∑ i, ∑ j, y i * y j = (∑ i, y i) ^ 2 := by
      rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
    have hS4 : ∑ i, ∑ j, (if i = j then (y i) ^ 2 else 0) = ∑ i, (y i) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]; simp; intro j _ hji; simp [hji.symm]; intro h; exact absurd (Finset.mem_univ i) h
    rw [hS1, hS2, hS3, hS4]; ring
  have hones_eq : ∑ i, ∑ j, Mq i j = -(4 * (5 * (r : ℝ) - 1) ^ 2 / (5 * (r : ℝ) - 2)) := by
    have h1 := hMq_quad (fun _ => (1 : ℝ))
    simp only [one_mul, mul_one, one_pow, hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h1
    rw [h1, hm_eq]
    have hr4 : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hden : 5 * (r : ℝ) - 2 ≠ 0 := by linarith
    have hden1 : 5 * (r : ℝ) - 1 - 1 = 5 * (r : ℝ) - 2 := by ring
    rw [hden1]; field_simp [hden]; ring
  have hones_neg : ∑ i, ∑ j, Mq i j < 0 := by
    rw [hones_eq]
    have hr4 : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hpos : 0 < 4 * (5 * (r : ℝ) - 1) ^ 2 / (5 * (r : ℝ) - 2) :=
      div_pos (by nlinarith) (by linarith)
    linarith
  obtain ⟨Q, hQTQ, hQQT, hQ_col⟩ := exists_orthonormal_compl_ones (by omega : 2 ≤ 5 * r - 1)
  obtain ⟨hP, hP_pos, htr_le⟩ := barycenter_ellipsoid_trace_bound (by omega : 3 ≤ 5 * r - 1) Mq hMq hones_neg
    (fun v y hyv => by rw [hMq_quad y]; exact hsub_psd v y hyv) Q hQTQ hQQT hQ_col
  have htr_bound : ∑ k : Fin (5 * r - 1 - 1), 1 / hP.eigenvalues k ≤
      (5 * (r : ℝ) - 2) / (4 * (5 * (r : ℝ) - 1)) := by
    have heq : ((5 * r - 1 : ℕ) : ℝ) / (-(∑ i, ∑ j, Mq i j)) =
        (5 * (r : ℝ) - 2) / (4 * (5 * (r : ℝ) - 1)) := by
      rw [hones_eq, neg_neg, hm_eq]
      have hr4 : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      field_simp [(by linarith : 5 * (r : ℝ) - 1 ≠ 0), (by linarith : 5 * (r : ℝ) - 2 ≠ 0)]
    linarith
  let J : Matrix (Fin (5 * r - 1)) (Fin (5 * r - 1)) ℝ := Matrix.of fun _ _ => (1 : ℝ)
  let B_red : Matrix (Fin (5 * r - 1 - 1)) (Fin (5 * r - 1 - 1)) ℝ := Qᵀ * A * Q
  have hdom : ∀ y : Fin (5 * r - 1 - 1) → ℝ,
      (∑ i, ∑ j, y i * (Qᵀ * Mq * Q) i j * y j) + (∑ i, (y i) ^ 2) ≤
        (5 : ℝ) ^ 2 * ∑ p, ((B_red *ᵥ y) p) ^ 2 := by
    intro y; let z : Fin (5 * r - 1) → ℝ := Q *ᵥ y
    have hz_sum : ∑ i, z i = 0 := by
      dsimp only [z, Matrix.mulVec, dotProduct]; rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun p _ => by rw [← Finset.sum_mul, hQ_col p, zero_mul]
    have hz_sq : ∑ i, (z i) ^ 2 = ∑ p, (y p) ^ 2 := by
      have h1 : ∑ i, (z i) ^ 2 = dotProduct y ((Qᵀ * Q) *ᵥ y) := by
        dsimp only [z]; rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
        simp only [dotProduct]; refine Finset.sum_congr rfl fun _ _ => by ring
      rw [h1, hQTQ, Matrix.one_mulVec]; simp only [dotProduct]; refine Finset.sum_congr rfl fun _ _ => by ring
    have hPquad : ∑ i, ∑ j, y i * (Qᵀ * Mq * Q) i j * y j = ∑ i, ∑ j, z i * Mq i j * z j := by
      have hl : ∑ p₁, ∑ p₂, y p₁ * (Qᵀ * Mq * Q) p₁ p₂ * y p₂ = dotProduct y ((Qᵀ * Mq * Q) *ᵥ y) := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      have hr' : ∑ i, ∑ j, z i * Mq i j * z j = dotProduct z (Mq *ᵥ z) := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      rw [hl, hr']
      calc dotProduct y ((Qᵀ * Mq * Q) *ᵥ y)
          = dotProduct y (Qᵀ *ᵥ (Mq *ᵥ z)) := by dsimp only [z]; rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = dotProduct z (Mq *ᵥ z) := by dsimp only [z]; rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    rw [hPquad, hMq_quad z, hz_sum, ← hz_sq]
    have hrhs_eq : ∑ p, ((B_red *ᵥ y) p) ^ 2 =
        (∑ k, (∑ j, A k j * z j) ^ 2) - (∑ k, ∑ j, A k j * z j) ^ 2 / ((5 * r - 1 : ℕ) : ℝ) := by
      have hBy : B_red *ᵥ y = Qᵀ *ᵥ (A *ᵥ z) := by
        dsimp only [B_red, z]; rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      rw [hBy]; set v : Fin (5 * r - 1) → ℝ := A *ᵥ z
      have h1 : ∑ p, ((Qᵀ *ᵥ v) p) ^ 2 = dotProduct v ((Q * Qᵀ) *ᵥ v) := by
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
        simp only [dotProduct, Matrix.vecMul, Matrix.mulVec]
        refine Finset.sum_congr rfl fun p _ => ?_
        have h1' : ∑ i, v i * Q i p = ∑ i, Qᵀ p i * v i := Finset.sum_congr rfl fun _ _ => mul_comm _ _
        rw [h1', sq]
      rw [h1, hQQT, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul]
      have hvv : dotProduct v v = ∑ k, (v k) ^ 2 := by simp only [dotProduct]; refine Finset.sum_congr rfl fun _ _ => by ring
      have hvJv : dotProduct v ((Matrix.of fun _ _ : Fin (5 * r - 1) => (1 : ℝ)) *ᵥ v) = (∑ k, v k) ^ 2 := by
        simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, one_mul, ← Finset.sum_mul, sq]
      rw [hvv, hvJv]; dsimp only [v, Matrix.mulVec, dotProduct]; ring
    rw [hrhs_eq]
    have hdiv_le : (∑ k, ∑ j, A k j * z j) ^ 2 / ((5 * r - 1 : ℕ) : ℝ) ≤
        (∑ k, ∑ j, A k j * z j) ^ 2 / (((5 * r - 1 : ℕ) : ℝ) - 1) :=
      div_le_div_of_nonneg_left (sq_nonneg _) hm1_pos (by linarith)
    nlinarith [hdiv_le]
  obtain ⟨N_red, hBN, hN_frob⟩ :=
    Bred_inv_frob_le_of_Pperp_dom (Qᵀ * Mq * Q) hP hP_pos 5 (by norm_num) B_red hdom
  have hN_strict : (1 / 25 : ℝ) * ∑ p₁, ∑ p₂, (N_red p₁ p₂) ^ 2 <
      (5 * (r : ℝ) - 2) / (4 * (5 * (r : ℝ) - 1)) := by
    have huniv_ne : (Finset.univ : Finset (Fin (5 * r - 1 - 1))).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    have hlt : ∑ k : Fin (5 * r - 1 - 1), 1 / (hP.eigenvalues k + 1) < ∑ k : Fin (5 * r - 1 - 1), 1 / hP.eigenvalues k :=
      Finset.sum_lt_sum_of_nonempty huniv_ne fun k _ => one_div_lt_one_div_of_lt (hP_pos k) (by linarith)
    have hN' : (1 / 25 : ℝ) * ∑ p₁, ∑ p₂, (N_red p₁ p₂) ^ 2 ≤ ∑ k : Fin (5 * r - 1 - 1), 1 / (hP.eigenvalues k + 1) := by
      simpa only [show (5 : ℝ) ^ 2 = 25 by norm_num] using hN_frob
    linarith
  have hQTJ : Qᵀ * J = 0 := by ext p j; rw [Matrix.mul_apply]; simp [J, Matrix.transpose_apply, hQ_col p]
  have hAJ : A * J = (r : ℝ) • J := by ext i j; simp [Matrix.mul_apply, J, hrow i]
  have hAkJ : ∀ k : ℕ, A ^ k * J = ((r : ℝ) ^ k) • J := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', Matrix.mul_assoc, ih, Matrix.mul_smul, hAJ, smul_smul, pow_succ', mul_comm ((r : ℝ) ^ k) (r : ℝ)]
  have hBred_pow : ∀ k : ℕ, 1 ≤ k → B_red ^ k = Qᵀ * A ^ k * Q := by
    intro k hk; obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
    induction k' with
    | zero => simp [B_red]
    | succ n ih =>
      rw [pow_succ, ih (by omega)]; dsimp only [B_red]
      calc Qᵀ * A ^ (n + 1) * Q * (Qᵀ * A * Q)
          = Qᵀ * A ^ (n + 1) * (Q * Qᵀ) * A * Q := by simp only [Matrix.mul_assoc]
        _ = Qᵀ * A ^ (n + 1) * A * Q := by
            have h1 : Qᵀ * A ^ (n + 1) * (Q * Qᵀ) = Qᵀ * A ^ (n + 1) := by
              rw [hQQT, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_assoc,
                hAkJ (n + 1), Matrix.mul_smul, hQTJ, smul_zero, smul_zero, sub_zero]
            rw [h1]
        _ = Qᵀ * A ^ (n + 1 + 1) * Q := by rw [Matrix.mul_assoc (Qᵀ), ← pow_succ]
  have hBred_tr5 : (B_red ^ 5).trace = -((r : ℝ) ^ 5) := by
    rw [hBred_pow 5 (by decide), Matrix.trace_mul_cycle, hQQT, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul,
      Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul,
      Matrix.trace_mul_comm (Matrix.of fun _ _ : Fin (5 * r - 1) => (1 : ℝ)) (A ^ 5)]
    change (A ^ 5).trace - 1 / ((5 * r - 1 : ℕ) : ℝ) * (A ^ 5 * J).trace = -((r : ℝ) ^ 5)
    rw [htr5, hAkJ 5, Matrix.trace_smul, smul_eq_mul]
    have htrJ : J.trace = ((5 * r - 1 : ℕ) : ℝ) := by simp [Matrix.trace, J]
    rw [htrJ]; field_simp [hm_pos.ne']; ring
  have hBred_frob : ∑ p₁, ∑ p₂, (B_red p₁ p₂) ^ 2 ≤ 4 * (r : ℝ) ^ 2 - (r : ℝ) := by
    have hf1 : ∑ p₁, ∑ p₂, (B_red p₁ p₂) ^ 2 = (B_redᵀ * B_red).trace := by
      rw [Matrix.trace]
      have : ∀ p₂, Matrix.diag (B_redᵀ * B_red) p₂ = ∑ p₁, (B_red p₁ p₂) ^ 2 := fun p₂ => by
        rw [Matrix.diag_apply, Matrix.mul_apply]; refine Finset.sum_congr rfl fun _ _ => by rw [Matrix.transpose_apply]; ring
      simp_rw [this]; exact Finset.sum_comm
    have hf2 : (B_redᵀ * B_red).trace ≤ (Qᵀ * (Aᵀ * A) * Q).trace := by
      have hsub_tr : (Qᵀ * (Aᵀ * A) * Q).trace - (B_redᵀ * B_red).trace =
          (1 / ((5 * r - 1 : ℕ) : ℝ)) * (Qᵀ * Aᵀ * J * A * Q).trace := by
        have h1 : B_redᵀ * B_red = Qᵀ * Aᵀ * (Q * Qᵀ) * A * Q := by
          dsimp only [B_red]; rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
          simp only [Matrix.mul_assoc]
        rw [h1, hQQT]
        have h2 : Qᵀ * Aᵀ * (1 - (1 / ((5 * r - 1 : ℕ) : ℝ)) • J) * A * Q =
            Qᵀ * (Aᵀ * A) * Q - (1 / ((5 * r - 1 : ℕ) : ℝ)) • (Qᵀ * Aᵀ * J * A * Q) := by
          rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_smul,
            Matrix.smul_mul, Matrix.smul_mul]; simp only [Matrix.mul_assoc]
        rw [h2, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]; ring
      have hnn : 0 ≤ (Qᵀ * Aᵀ * J * A * Q).trace := by
        rw [Matrix.trace]; refine Finset.sum_nonneg fun p _ => ?_
        have heq : Matrix.diag (Qᵀ * Aᵀ * J * A * Q) p = (∑ i, (A * Q) i p) ^ 2 := by
          rw [Matrix.diag_apply]
          have hassoc : Qᵀ * Aᵀ * J * A * Q = (A * Q)ᵀ * (J * (A * Q)) := by
            rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
          rw [hassoc, Matrix.mul_apply]
          have ht : ∀ i, (A * Q)ᵀ p i * (J * (A * Q)) i p = (A * Q) i p * ∑ k, (A * Q) k p := fun i => by
            rw [Matrix.transpose_apply]; congr 1; rw [Matrix.mul_apply]; simp [J]
          simp_rw [ht, ← Finset.sum_mul, sq]
        rw [heq]; exact sq_nonneg _
      linarith [mul_nonneg (one_div_nonneg.mpr hm_pos.le) hnn]
    have hf3 : (Qᵀ * (Aᵀ * A) * Q).trace = 4 * (r : ℝ) ^ 2 - (r : ℝ) := by
      rw [Matrix.trace_mul_cycle, hQQT, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul,
        Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul,
        Matrix.trace_mul_comm (Matrix.of fun _ _ : Fin (5 * r - 1) => (1 : ℝ)) (Aᵀ * A)]
      change (Aᵀ * A).trace - 1 / ((5 * r - 1 : ℕ) : ℝ) * (Aᵀ * A * J).trace = 4 * (r : ℝ) ^ 2 - (r : ℝ)
      have htrAA : (Aᵀ * A).trace = ((5 * r - 1 : ℕ) : ℝ) * (r : ℝ) := by
        rw [Matrix.trace]
        have h1 : ∀ j, Matrix.diag (Aᵀ * A) j = ∑ i, A i j := fun j => by
          rw [Matrix.diag_apply, Matrix.mul_apply]
          refine Finset.sum_congr rfl fun i _ => by rw [Matrix.transpose_apply]; rcases hA01 i j with h | h <;> simp [h]
        simp_rw [h1]; rw [Finset.sum_comm]; simp [hrow]
      have htrAAJ : (Aᵀ * A * J).trace = ((5 * r - 1 : ℕ) : ℝ) * (r : ℝ) ^ 2 := by
        rw [Matrix.mul_assoc, hAJ, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
        have htrATJ : (Aᵀ * J).trace = ((5 * r - 1 : ℕ) : ℝ) * (r : ℝ) := by
          rw [Matrix.trace]
          have h1 : ∀ j, Matrix.diag (Aᵀ * J) j = ∑ i, A i j := fun j => by
            rw [Matrix.diag_apply, Matrix.mul_apply]; simp [J, Matrix.transpose_apply]
          simp_rw [h1]; rw [Finset.sum_comm]; simp [hrow]
        rw [htrATJ]; ring
      rw [htrAA, htrAAJ, hm_eq]
      have hne : 5 * (r : ℝ) - 1 ≠ 0 := by rw [← hm_eq]; exact hm_pos.ne'
      field_simp [hne]; ring
    linarith
  -- Complex Schur triangularization + reindex `Fin (5 * r - 1 - 1) ≃ Fin (5 * r - 2)`!
  let B_redC : Matrix (Fin (5 * r - 1 - 1)) (Fin (5 * r - 1 - 1)) ℂ := B_red.map Complex.ofRealHom
  let N_redC : Matrix (Fin (5 * r - 1 - 1)) (Fin (5 * r - 1 - 1)) ℂ := N_red.map Complex.ofRealHom
  obtain ⟨U, T, hU, hT, hUMU⟩ := ComplexSchur.exists_unitary_upperTriangular B_redC
  have hBNC : B_redC * N_redC = 1 := by
    have := congrArg (Matrix.map · Complex.ofRealHom) hBN
    simpa [B_redC, N_redC, Matrix.map_mul, Matrix.map_one] using this
  obtain ⟨hdiag_ne, hschur_inv⟩ := ComplexSchur.schur_inv_frobenius_le hU hT hUMU hBNC
  have hschur_fwd := ComplexSchur.schur_frobenius_le hU hUMU
  let eIdx : Fin (5 * r - 2) ≃ Fin (5 * r - 1 - 1) := finCongr (by omega)
  let d : Fin (5 * r - 2) → ℂ := fun j => T (eIdx j) (eIdx j)
  have hd_pos : ∀ j, 0 < ‖d j‖ := fun j => norm_pos_iff.mpr (hdiag_ne (eIdx j))
  have hd_le : ∀ j, ‖d j‖ ≤ (r : ℝ) := fun j => by
    let μ : ℂ := d j
    have hdetT0 : (μ • (1 : Matrix (Fin (5 * r - 1 - 1)) (Fin (5 * r - 1 - 1)) ℂ) - T).det = 0 := by
      have htri : (μ • (1 : Matrix (Fin (5 * r - 1 - 1)) (Fin (5 * r - 1 - 1)) ℂ) - T).BlockTriangular id := by
        intro a b hba
        have hne : a ≠ b := ne_of_gt hba
        simp [hne, hT a b hba]
      rw [Matrix.det_of_isUpperTriangular htri]
      exact Finset.prod_eq_zero (Finset.mem_univ (eIdx j)) (by simp [μ, d])
    have hdetB0 : (μ • (1 : Matrix (Fin (5 * r - 1 - 1)) (Fin (5 * r - 1 - 1)) ℂ) - B_redC).det = 0 := by
      have hsim : Uᴴ * (μ • (1 : Matrix (Fin (5 * r - 1 - 1)) (Fin (5 * r - 1 - 1)) ℂ) - B_redC) * U = μ • 1 - T := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU, hUMU]
      have hdet_mul := congrArg Matrix.det hsim
      rw [Matrix.det_mul, Matrix.det_mul, hdetT0] at hdet_mul
      have hdetU : Uᴴ.det * U.det = 1 := by rw [← Matrix.det_mul, hU, Matrix.det_one]
      have hprod : (Uᴴ.det * U.det) * (μ • (1 : Matrix (Fin (5 * r - 1 - 1)) (Fin (5 * r - 1 - 1)) ℂ) - B_redC).det = 0 := by
        linear_combination hdet_mul
      rw [hdetU, one_mul] at hprod; exact hprod
    exact outRegular_Bred_eig_le_r A hA01 hrow Q hQTQ hQQT hQ_col μ hdetB0
  have hd_sq : ∑ j, ‖d j‖ ^ 2 ≤ 4 * (r : ℝ) ^ 2 - (r : ℝ) := by
    have hre : ∑ j, ‖d j‖ ^ 2 = ∑ k : Fin (5 * r - 1 - 1), ‖T k k‖ ^ 2 :=
      Equiv.sum_comp eIdx (fun k => ‖T k k‖ ^ 2)
    have hf : ∑ i, ∑ j, ‖B_redC i j‖ ^ 2 = ∑ i, ∑ j, (B_red i j) ^ 2 :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by simp [B_redC, Complex.norm_real]
    linarith
  have hd_inv : (1 / 25 : ℝ) * ∑ j, (‖d j‖ ^ 2)⁻¹ < (5 * (r : ℝ) - 2) / (4 * (5 * (r : ℝ) - 1)) := by
    have hre : ∑ j, (‖d j‖ ^ 2)⁻¹ = ∑ k : Fin (5 * r - 1 - 1), (‖T k k‖ ^ 2)⁻¹ :=
      Equiv.sum_comp eIdx (fun k => (‖T k k‖ ^ 2)⁻¹)
    have hf : ∑ i, ∑ j, ‖N_redC i j‖ ^ 2 = ∑ i, ∑ j, (N_red i j) ^ 2 :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by simp [N_redC, Complex.norm_real]
    rw [hre]; linarith [mul_le_mul_of_nonneg_left hschur_inv (by norm_num : (0 : ℝ) ≤ 1 / 25)]
  have hd_five : ∑ j, (d j) ^ 5 = -((r : ℂ) ^ 5) := by
    have hre : ∑ j, (d j) ^ 5 = ∑ k : Fin (5 * r - 1 - 1), (T k k) ^ 5 :=
      Equiv.sum_comp eIdx (fun k => (T k k) ^ 5)
    rw [hre, ← ComplexSchur.trace_pow_eq_sum_diag hU hT hUMU 5]
    have hpowC : B_redC ^ 5 = (B_red ^ 5).map Complex.ofRealHom := by simp [B_redC, pow_succ, Matrix.map_mul]
    rw [hpowC]
    have htrC : ((B_red ^ 5).map Complex.ofRealHom).trace = ((B_red ^ 5).trace : ℂ) := by
      simp [Matrix.trace, Matrix.diag_apply]
    rw [htrC, hBred_tr5]; push_cast; ring
  exact q5_m5r1_septic_contradiction hr d hd_pos hd_le hd_sq hd_inv hd_five

end EllipsoidSpectral

/-- Immediate `q = 5, m ≤ 5r - 2` non-uniform kill (ALL `r ≥ 1`, via Theorem E3 `no_outRegular_of_sub_threshold`). -/
theorem PurePSDCriticalCore.no_outRegular_le_5r_sub_two {m r : ℕ}
    (P : PurePSDCriticalCore 5 m) (hr : 1 ≤ r) (hm : m ≤ 5 * r - 2)
    (hreg : let _ := P.decAdj; ∀ u : Fin m, (outN P.adj u).card = r) :
    False := by
  have hm6 : 6 ≤ m := by have := P.hm; omega
  have hr2 : 2 ≤ r := by omega
  apply P.no_outRegular_of_sub_threshold hr hreg
  have h1 : (m - 1) * (m - 2) ≤ (5 * r - 3) * (5 * r - 4) := Nat.mul_le_mul (by omega) (by omega)
  have h2 : (5 * r - 3) * (5 * r - 4) < 5 ^ 2 * r * (r - 1) := by
    zify [show 3 ≤ 5 * r by omega, show 4 ≤ 5 * r by omega, hr]
    nlinarith
  omega

/-- Barycenter-ellipsoid septic refutation of `q = 5, m = 5r - 1 (r ≥ 4)` on `PurePSDCriticalCore`! -/
theorem PurePSDCriticalCore.no_outRegular_5r_sub_one_of_r_ge_4 {m r : ℕ}
    (P : PurePSDCriticalCore 5 m) (hm : m = 5 * r - 1) (hr : 4 ≤ r)
    (hreg : let _ := P.decAdj; ∀ u : Fin m, (outN P.adj u).card = r) :
    False := by
  let _ := P.decAdj
  dsimp only at hreg
  let A : Matrix (Fin m) (Fin m) ℝ := Matrix.of (adjMat P.adj)
  have hA01 : ∀ i j, A i j = 0 ∨ A i j = 1 := fun i j => by dsimp [A, adjMat]; split_ifs <;> simp
  have hrow : ∀ i, ∑ j, A i j = (r : ℝ) := fun i => by
    have h1 : ∑ j : Fin m, adjMat P.adj i j = ((outN P.adj i).card : ℝ) := by
      unfold adjMat outN; rw [Finset.sum_boole]
    simpa [A] using h1.trans (by exact_mod_cast hreg i)
  have htr5 : (A ^ 5).trace = 0 := isQFree_trace_pow_eq_zero P.hfree (by decide) (by decide)
  have hsub : ∀ (v : Fin m) (y : Fin m → ℝ), y v = 0 →
      0 ≤ 25 * ((∑ i, (∑ j, A i j * y j) ^ 2) - (∑ i, ∑ j, A i j * y j) ^ 2 / ((m : ℝ) - 1)) +
        ((∑ i, y i) ^ 2 - ∑ i, (y i) ^ 2) := fun v y hyv => by
    have hp := P.proper_submatrix_PSD v y hyv
    unfold mSubMatFormR matVec at hp; rw [Fintype.card_fin] at hp
    norm_num at hp; exact hp
  exact EllipsoidSpectral.no_outRegular_5r_sub_one_subpsd_of_r_ge_4 hm hr A hA01 hrow htr5 hsub

/-- **Theorem E12 (1-Step Leap from `Φ_5` to `m ≤ 5r - 1` for ALL `r ≥ 4`, and `5 δ⁺ ≤ m ∧ 5 δ⁻ ≤ m` for ALL `m ≥ 15`!):** -/
theorem literal_CH5_sub_one_of_lt_mSubFracCopos_r_ge_4 {m r : ℕ} (hm0 : 0 < m) (hr : 4 ≤ r)
    (hm : m ≤ 5 * r - 1)
    (adj : Fin m → Fin m → Prop) [DecidableRel adj] (hfree : IsQFree adj 5)
    (hdeg : ∀ u : Fin m, r ≤ (outN adj u).card)
    (hIH : ∀ k : ℕ, 2 ≤ k → k < m → MSubFracCopos 5 k) :
    False := by
  have hmq : 5 < m := by
    by_contra hle; push Not at hle
    have hnext : ∀ u : Fin m, ∃ v : Fin m, adj u v := fun u => by
      obtain ⟨v, hv⟩ := Finset.card_pos.mp (by have := hdeg u; omega : 0 < (outN adj u).card)
      exact ⟨v, mem_outN.mp hv⟩
    choose f hf using hnext
    let seq : Fin (m + 1) → Fin m := fun i => f^[i.val] ⟨0, hm0⟩
    have hnotinj : ¬ Function.Injective seq := fun hinj => by
      have := Fintype.card_le_of_injective seq hinj; simp at this
    rw [Function.Injective] at hnotinj; push Not at hnotinj
    obtain ⟨i, j, hij_eq, hij_ne⟩ := hnotinj
    have hwalk_iter : ∀ (k : ℕ) (x : Fin m), hasWalk adj k x (f^[k] x) := fun k => by
      induction k with
      | zero => intro x; rfl
      | succ k ih => intro x; rw [Function.iterate_succ_apply]; exact ⟨f x, hf x, ih (f x)⟩
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij_ne) with hlt | hgt
    · have h1 := hwalk_iter (j.val - i.val) (seq i)
      have h2 : f^[j.val - i.val] (seq i) = seq j := by
        dsimp only [seq]; rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le]
      rw [h2, ← hij_eq] at h1; exact hfree (j.val - i.val) (by omega) (by omega) (seq i) h1
    · have h1 := hwalk_iter (i.val - j.val) (seq j)
      have h2 : f^[i.val - j.val] (seq j) = seq i := by
        dsimp only [seq]; rw [← Function.iterate_add_apply, Nat.sub_add_cancel hgt.le]
      rw [h2, hij_eq] at h1; exact hfree (i.val - j.val) (by omega) (by omega) (seq j) h1
  obtain ⟨adj', hdec', hfree', hreg', A', hA', x', hx', hneg'⟩ :=
    exists_outRegular_fail_of_minOutDeg (q := 5) (by decide) hmq (by omega) (by omega) adj hfree hdeg
  let _ := hdec'
  obtain ⟨Pcore, hPadj⟩ := exists_purePSDCriticalCore_of_fail (by decide) hmq hIH adj' hfree'
    ⟨A', hA', x', hx', hneg'⟩
  have hreg_P : let _ := Pcore.decAdj; ∀ u : Fin m, (outN Pcore.adj u).card = r := by
    let _ := Pcore.decAdj; dsimp only; intro u
    have heq : outN Pcore.adj u = outN adj' u := by ext v; simp [outN, hPadj]
    rw [heq]; exact hreg' u
  by_cases hlt : m ≤ 5 * r - 2
  · exact Pcore.no_outRegular_le_5r_sub_two (by omega) hlt hreg_P
  · exact Pcore.no_outRegular_5r_sub_one_of_r_ge_4 (by omega) hr hreg_P

theorem PurePSDCriticalObstruction.minOutDeg_and_minInDeg_le_fifth_of_ge_15 {m : ℕ}
    (hm15 : 15 ≤ m) (P : PurePSDCriticalObstruction 5 m) :
    let _ := P.decAdj
    (∃ u : Fin m, 5 * (outN P.adj u).card ≤ m) ∧
    (∃ v : Fin m, 5 * (inN P.adj v).card ≤ m) := by
  let _ := P.decAdj
  have haux : ∀ (Q : PurePSDCriticalObstruction 5 m),
      let _ := Q.decAdj
      ∃ u : Fin m, 5 * (outN Q.adj u).card ≤ m := by
    intro Q; let _ := Q.decAdj; dsimp only
    by_contra hall; push Not at hall
    set r : ℕ := m / 5 + 1
    have hr4 : 4 ≤ r := by omega
    have hm_le : m ≤ 5 * r - 1 := by omega
    have hdeg : ∀ u : Fin m, r ≤ (outN Q.adj u).card := fun u => by have := hall u; omega
    exact literal_CH5_sub_one_of_lt_mSubFracCopos_r_ge_4 (by omega) hr4 hm_le Q.adj Q.hfree hdeg Q.hIH_frac
  refine ⟨haux P, ?_⟩
  obtain ⟨v, hv⟩ := haux P.rev
  let _ := P.rev.decAdj
  refine ⟨v, ?_⟩
  have heq : inN P.adj v = outN P.rev.adj v := by
    ext u; simp [inN, outN, PurePSDCriticalObstruction.rev, PurePSDCriticalCore.rev, revAdj]
  rw [heq]; exact hv

/-- **Proposition 6.2(3) (Universal Degree–Weight Identities & Exact Out-Regular `q₀²` Formula):**
    On EVERY `PurePSDCriticalCore q m`:
    1. `(m - 1) * t = q₀ * ∑ v, d⁻(v) * w v`,
    2. `m - 1 = q₀ * ∑ u, d⁺(u) * r u`, and
    3. whenever `D` is `r`-out-regular, `q₀² * (r * ∑ v, d⁻(v) * w v) = (m - 1)²`! -/
theorem PurePSDCriticalCore.degree_weight_identities {q m : ℕ}
    (P : PurePSDCriticalCore q m) :
    let _ := P.decAdj
    ((m : ℝ) - 1) * P.t = P.q₀ * ∑ v : Fin m, ((inN P.adj v).card : ℝ) * P.w v ∧
    ((m : ℝ) - 1) = P.q₀ * ∑ u : Fin m, ((outN P.adj u).card : ℝ) * P.r u := by
  let _ := P.decAdj; dsimp only
  constructor
  · have hsum : ∑ u : Fin m, P.r u = (m : ℝ) * P.t - P.q₀ * ∑ u : Fin m, matVec (adjMat P.adj) P.w u := by
      simp_rw [P.hr_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.mul_sum]
    have hswap : ∑ u : Fin m, matVec (adjMat P.adj) P.w u =
        ∑ v : Fin m, ((inN P.adj v).card : ℝ) * P.w v := by
      dsimp only [matVec]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← Finset.sum_mul]; congr 1; unfold adjMat inN; rw [Finset.sum_boole]
    rw [P.hr_sum, hswap] at hsum; linarith
  · have hsum : ∑ v : Fin m, (P.q₀ * (∑ u : Fin m, adjMat P.adj u v * P.r u) + P.w v) = (m : ℝ) := by
      simp_rw [P.hKKT, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, P.hw_sum] at hsum
    have hswap : ∑ v : Fin m, ∑ u : Fin m, adjMat P.adj u v * P.r u =
        ∑ u : Fin m, ((outN P.adj u).card : ℝ) * P.r u := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.sum_mul]; congr 1; unfold adjMat outN; rw [Finset.sum_boole]
    rw [hswap] at hsum; linarith

theorem PurePSDCriticalCore.outRegular_q0_sq_eq {q m r : ℕ}
    (P : PurePSDCriticalCore q m)
    (hreg : let _ := P.decAdj; ∀ u : Fin m, (outN P.adj u).card = r) :
    let _ := P.decAdj
    P.q₀ ^ 2 * ((r : ℝ) * ∑ v : Fin m, ((inN P.adj v).card : ℝ) * P.w v) = ((m : ℝ) - 1) ^ 2 := by
  let _ := P.decAdj; dsimp only at hreg ⊢
  obtain ⟨h1, h2⟩ := P.degree_weight_identities
  have h2' : (m : ℝ) - 1 = P.q₀ * (r : ℝ) * P.t := by
    have : ∑ u : Fin m, ((outN P.adj u).card : ℝ) * P.r u = (r : ℝ) * P.t := by
      simp_rw [hreg, ← Finset.mul_sum, P.hr_sum]
    rw [this] at h2; linarith
  have hmul : ((m : ℝ) - 1) ^ 2 = (P.q₀ * (r : ℝ)) * (((m : ℝ) - 1) * P.t) := by
    calc ((m : ℝ) - 1) ^ 2 = ((m : ℝ) - 1) * ((m : ℝ) - 1) := sq _
      _ = ((m : ℝ) - 1) * (P.q₀ * (r : ℝ) * P.t) := by rw [← h2']
      _ = (P.q₀ * (r : ℝ)) * (((m : ℝ) - 1) * P.t) := by ring
  rw [hmul, h1]; ring

theorem PurePSDCriticalObstruction.outRegular_q0_sq_eq {q m r : ℕ}
    (P : PurePSDCriticalObstruction q m)
    (hreg : let _ := P.decAdj; ∀ u : Fin m, (outN P.adj u).card = r) :
    let _ := P.decAdj
    P.q₀ ^ 2 * ((r : ℝ) * ∑ v : Fin m, ((inN P.adj v).card : ℝ) * P.w v) = ((m : ℝ) - 1) ^ 2 :=
  P.toPurePSDCriticalCore.outRegular_q0_sq_eq hreg

/-- **Theorem 6.5 (Concentration-Free Weighted HM–AM Trace Pinching — ALL `q ≥ 3`, ALL Arbitrary Irregular Cores!):**
    Applying `unitVec_ellipsoid_trace_bound` to `u0 = √w` and `M = diag(√w) M̃_{Φ_q}(D) diag(√w)` yields
    `(1/q₀² - 1/q²) * m * (m - 2) * (1 - ‖w‖₂²) ≤ ∑ u, w u * (d⁻(u) * (m - 1 - d⁻(u)) / (m - 1))`
    with ZERO `1/w_u²` concentration blowup! -/
theorem PurePSDCriticalCore.weighted_hmam_trace_bound {q m : ℕ}
    (P : PurePSDCriticalCore q m) :
    let _ := P.decAdj
    (1 / P.q₀ ^ 2 - 1 / (q : ℝ) ^ 2) * (m : ℝ) * ((m : ℝ) - 2) * (1 - ∑ u : Fin m, (P.w u) ^ 2) ≤
      ∑ u : Fin m, P.w u * (((inN P.adj u).card : ℝ) * ((m : ℝ) - 1 - ((inN P.adj u).card : ℝ)) / ((m : ℝ) - 1)) := by
  let _ := P.decAdj; dsimp only
  have hm4 : 4 ≤ m := by have := P.hq; have := P.hm; omega
  have hm_ge4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm4
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by have := P.hq; omega : 0 < q)
  have hq₀_pos : 0 < P.q₀ := by linarith [P.hq₀_ge]
  let u0 : Fin m → ℝ := fun i => Real.sqrt (P.w i)
  have hu0_pos : ∀ i, 0 < u0 i := fun i => Real.sqrt_pos.mpr (P.hw_pos i)
  have hu0_norm : ∑ i : Fin m, (u0 i) ^ 2 = 1 := by
    have : ∀ i, (u0 i) ^ 2 = P.w i := fun i => Real.sq_sqrt (P.hw_pos i).le
    simp_rw [this, P.hw_sum]
  let A : Matrix (Fin m) (Fin m) ℝ := Matrix.of (adjMat P.adj)
  let dIn : Fin m → ℝ := fun j => ∑ k : Fin m, A k j
  have hdIn_eq : ∀ j : Fin m, dIn j = ((inN P.adj j).card : ℝ) := fun j => by
    simp only [dIn, A, Matrix.of_apply]; unfold adjMat inN; rw [Finset.sum_boole]
  let Mq : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j =>
    (q : ℝ) ^ 2 * ((∑ k : Fin m, A k i * A k j) - dIn i * dIn j / ((m : ℝ) - 1)) +
      (1 - if i = j then (1 : ℝ) else 0)
  let Mhat : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j => u0 i * Mq i j * u0 j
  have hMhat : Mhat.IsHermitian := by
    ext i j; simp only [Matrix.conjTranspose_apply, star_trivial, Mhat, Mq, Matrix.of_apply]
    have h1 : ∑ k : Fin m, A k j * A k i = ∑ k : Fin m, A k i * A k j :=
      Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [h1, mul_comm (dIn j)]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]; ring
  have hMq_quad : ∀ x : Fin m → ℝ, ∑ i, ∑ j, x i * Mq i j * x j = mSubMatFormR (adjMat P.adj) (q : ℝ) x := fun x => by
    unfold mSubMatFormR matVec; rw [Fintype.card_fin]
    have hterm : ∀ i j : Fin m, x i * Mq i j * x j =
        (q : ℝ) ^ 2 * (∑ k : Fin m, (A k i * x i) * (A k j * x j)) -
        ((q : ℝ) ^ 2 / ((m : ℝ) - 1)) * ((dIn i * x i) * (dIn j * x j)) +
        x i * x j - (if i = j then (x i) ^ 2 else 0) := fun i j => by
      simp only [Mq, Matrix.of_apply]
      have hsum : x i * (∑ k, A k i * A k j) * x j = ∑ k, (A k i * x i) * (A k j * x j) := by
        rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by ring
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte]
        have : x i * ((q : ℝ) ^ 2 * ((∑ k, A k i * A k i) - dIn i * dIn i / ((m : ℝ) - 1)) + (1 - 1)) * x i =
            (q : ℝ) ^ 2 * (x i * (∑ k, A k i * A k i) * x i) -
            ((q : ℝ) ^ 2 / ((m : ℝ) - 1)) * ((dIn i * x i) * (dIn i * x i)) := by ring
        rw [this, hsum]; ring
      · simp only [hij, ↓reduceIte]
        have : x i * ((q : ℝ) ^ 2 * ((∑ k, A k i * A k j) - dIn i * dIn j / ((m : ℝ) - 1)) + (1 - 0)) * x j =
            (q : ℝ) ^ 2 * (x i * (∑ k, A k i * A k j) * x j) -
            ((q : ℝ) ^ 2 / ((m : ℝ) - 1)) * ((dIn i * x i) * (dIn j * x j)) + x i * x j := by ring
        rw [this, hsum]; ring
    simp_rw [hterm]
    have hsplit : ∑ i, ∑ j,
        ((q : ℝ) ^ 2 * (∑ k, (A k i * x i) * (A k j * x j)) -
          ((q : ℝ) ^ 2 / ((m : ℝ) - 1)) * ((dIn i * x i) * (dIn j * x j)) +
          x i * x j - (if i = j then (x i) ^ 2 else 0)) =
        (q : ℝ) ^ 2 * (∑ i, ∑ j, ∑ k, (A k i * x i) * (A k j * x j)) -
        ((q : ℝ) ^ 2 / ((m : ℝ) - 1)) * (∑ i, ∑ j, (dIn i * x i) * (dIn j * x j)) +
        (∑ i, ∑ j, x i * x j) - (∑ i, ∑ j, if i = j then (x i) ^ 2 else 0) := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsplit]
    have hS1 : ∑ i, ∑ j, ∑ k, (A k i * x i) * (A k j * x j) = ∑ k, (∑ j, A k j * x j) ^ 2 := by
      calc ∑ i, ∑ j, ∑ k, (A k i * x i) * (A k j * x j)
          = ∑ i, ∑ k, ∑ j, (A k i * x i) * (A k j * x j) := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ k, ∑ i, ∑ j, (A k i * x i) * (A k j * x j) := Finset.sum_comm
        _ = ∑ k, (∑ j, A k j * x j) ^ 2 := Finset.sum_congr rfl fun k _ => by
              rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
    have hS2 : ∑ i, ∑ j, (dIn i * x i) * (dIn j * x j) = (∑ k, ∑ j, A k j * x j) ^ 2 := by
      have hsum : ∑ i, dIn i * x i = ∑ k, ∑ j, A k j * x j := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => by dsimp [dIn]; rw [Finset.sum_mul]
      rw [← hsum, sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
    have hS3 : ∑ i, ∑ j, x i * x j = (∑ i, x i) ^ 2 := by
      rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
    have hS4 : ∑ i, ∑ j, (if i = j then (x i) ^ 2 else 0) = ∑ i, (x i) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]; simp; intro j _ hji; simp [hji.symm]; intro h; exact absurd (Finset.mem_univ i) h
    rw [hS1, hS2, hS3, hS4]; dsimp only [A, Matrix.of_apply]; ring
  have hMhat_quad : ∀ y : Fin m → ℝ,
      ∑ i, ∑ j, y i * Mhat i j * y j = mSubMatFormR (adjMat P.adj) (q : ℝ) (fun i => u0 i * y i) := fun y => by
    rw [← hMq_quad (fun i => u0 i * y i)]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by simp only [Mhat, Matrix.of_apply]; ring
  have hzero_q0 : mSubMatFormR (adjMat P.adj) P.q₀ P.w = 0 := by
    have h0 := P.hzero
    rw [normUsqShiftR_eq_normUsqShiftMat, normUsqShiftMat_eq_mSubMatFormR_add_sq (by rw [Fintype.card_fin]; omega)] at h0
    have h1 := P.degree_weight_identities.1
    have hsum_Aw : ∑ u : Fin m, matVec (adjMat P.adj) P.w u = ((m : ℝ) - 1) * P.t / P.q₀ := by
      have hswap : ∑ u : Fin m, matVec (adjMat P.adj) P.w u =
          ∑ v : Fin m, ((inN P.adj v).card : ℝ) * P.w v := by
        dsimp only [matVec]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => by rw [← Finset.sum_mul]; congr 1; unfold adjMat inN; rw [Finset.sum_boole]
      rw [hswap, eq_div_iff hq₀_pos.ne']; linarith
    rw [Fintype.card_fin, hsum_Aw] at h0
    have hsq0 : (P.t - P.q₀ * (((m : ℝ) - 1) * P.t / P.q₀) / ((m : ℝ) - 1)) ^ 2 = 0 := by
      have : P.t - P.q₀ * (((m : ℝ) - 1) * P.t / P.q₀) / ((m : ℝ) - 1) = 0 := by
        field_simp [hq₀_pos.ne', hm1_pos.ne']; ring
      rw [this]; ring
    rw [hsq0, mul_zero, add_zero] at h0; exact h0
  have hu0_val : ∑ i, ∑ j, u0 i * Mhat i j * u0 j =
      -((q : ℝ) ^ 2 * (1 / P.q₀ ^ 2 - 1 / (q : ℝ) ^ 2) * (1 - ∑ u : Fin m, (P.w u) ^ 2)) := by
    rw [hMhat_quad u0]
    have hwu : (fun i => u0 i * u0 i) = P.w := funext fun i => Real.mul_self_sqrt (P.hw_pos i).le
    rw [hwu]
    unfold mSubMatFormR at hzero_q0 ⊢
    rw [Fintype.card_fin, P.hw_sum, one_pow] at hzero_q0 ⊢
    set B : ℝ := (∑ u, (matVec (adjMat P.adj) P.w u) ^ 2) -
        (∑ u, matVec (adjMat P.adj) P.w u) ^ 2 / ((m : ℝ) - 1)
    have hB : B = -(1 - ∑ u, (P.w u) ^ 2) / P.q₀ ^ 2 := by
      rw [eq_div_iff (sq_pos_of_pos hq₀_pos).ne']; linarith
    change (q : ℝ) ^ 2 * B + (1 - ∑ u, (P.w u) ^ 2) = _
    rw [hB]; field_simp [hq₀_pos.ne', hq_pos.ne']; ring
  have h1mW2_pos : 0 < 1 - ∑ u : Fin m, (P.w u) ^ 2 := by
    have hpt : ∀ u : Fin m, (P.w u) ^ 2 < P.w u := fun u => by
      have hlt1 : P.w u < 1 := by
        have hsp := Finset.add_sum_erase Finset.univ P.w (Finset.mem_univ u)
        have hne : (Finset.univ.erase u : Finset (Fin m)).Nonempty := by
          refine Finset.card_pos.mp ?_
          rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]; omega
        obtain ⟨v2, hv2⟩ := hne
        have hpos2 : 0 < ∑ i ∈ Finset.univ.erase u, P.w i :=
          lt_of_lt_of_le (P.hw_pos v2) (Finset.single_le_sum (fun i _ => (P.hw_pos i).le) hv2)
        linarith [P.hw_sum]
      nlinarith [P.hw_pos u]
    have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
    have hsum := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun u _ => hpt u
    linarith [P.hw_sum]
  have hdiff_pos : 0 < 1 / P.q₀ ^ 2 - 1 / (q : ℝ) ^ 2 := by
    have h1 : P.q₀ ^ 2 < (q : ℝ) ^ 2 := by nlinarith [P.hq₀_lt, hq₀_pos, hq_pos]
    have h2 : 1 / (q : ℝ) ^ 2 < 1 / P.q₀ ^ 2 := one_div_lt_one_div_of_lt (sq_pos_of_pos hq₀_pos) h1
    linarith
  have hu0_neg : ∑ i, ∑ j, u0 i * Mhat i j * u0 j < 0 := by
    rw [hu0_val]; have : 0 < (q : ℝ) ^ 2 * (1 / P.q₀ ^ 2 - 1 / (q : ℝ) ^ 2) * (1 - ∑ u, (P.w u) ^ 2) := by positivity
    linarith
  have hsub_psd : ∀ (v : Fin m) (y : Fin m → ℝ), y v = 0 → 0 ≤ ∑ i, ∑ j, y i * Mhat i j * y j := fun v y hyv => by
    rw [hMhat_quad y]; exact P.proper_submatrix_PSD v (fun i => u0 i * y i) (by simp [hyv])
  obtain ⟨Q, hQTQ, hQQT, hQ_col⟩ :=
    EllipsoidSpectral.exists_orthonormal_compl_unitVec (by omega : 2 ≤ m) u0 hu0_pos hu0_norm
  obtain ⟨_, _, _, hhmam⟩ :=
    EllipsoidSpectral.unitVec_ellipsoid_trace_bound (by omega : 3 ≤ m) Mhat hMhat u0 hu0_pos hu0_norm
      hu0_neg hsub_psd Q hQTQ hQQT hQ_col
  have htr_Mhat : Mhat.trace = (q : ℝ) ^ 2 *
      ∑ u : Fin m, P.w u * (((inN P.adj u).card : ℝ) * ((m : ℝ) - 1 - ((inN P.adj u).card : ℝ)) / ((m : ℝ) - 1)) := by
    rw [Matrix.trace, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [Matrix.diag_apply, Mhat, Mq, Matrix.of_apply, ↓reduceIte, sub_self, add_zero]
    have hA2 : ∑ k : Fin m, A k u * A k u = dIn u := by
      dsimp only [dIn]; refine Finset.sum_congr rfl fun k _ => by
        dsimp only [A, Matrix.of_apply, adjMat]; split_ifs <;> norm_num
    rw [hA2, hdIn_eq u]
    have hwu : u0 u * ((q : ℝ) ^ 2 * (((inN P.adj u).card : ℝ) - ((inN P.adj u).card : ℝ) * ((inN P.adj u).card : ℝ) / ((m : ℝ) - 1))) * u0 u =
        (u0 u) ^ 2 * ((q : ℝ) ^ 2 * (((inN P.adj u).card : ℝ) - ((inN P.adj u).card : ℝ) ^ 2 / ((m : ℝ) - 1))) := by ring
    rw [hwu, Real.sq_sqrt (P.hw_pos u).le]; field_simp [hm1_pos.ne']
  rw [hu0_val, neg_neg, htr_Mhat] at hhmam
  have hq2_pos : 0 < (q : ℝ) ^ 2 := sq_pos_of_pos hq_pos
  have hle : (q : ℝ) ^ 2 * ((1 / P.q₀ ^ 2 - 1 / (q : ℝ) ^ 2) * (m : ℝ) * ((m : ℝ) - 2) * (1 - ∑ u, (P.w u) ^ 2)) ≤
      (q : ℝ) ^ 2 * ∑ u : Fin m, P.w u * (((inN P.adj u).card : ℝ) * ((m : ℝ) - 1 - ((inN P.adj u).card : ℝ)) / ((m : ℝ) - 1)) := by
    linarith
  exact le_of_mul_le_mul_left hle hq2_pos

theorem PurePSDCriticalObstruction.weighted_hmam_trace_bound {q m : ℕ}
    (P : PurePSDCriticalObstruction q m) :
    let _ := P.decAdj
    (1 / P.q₀ ^ 2 - 1 / (q : ℝ) ^ 2) * (m : ℝ) * ((m : ℝ) - 2) * (1 - ∑ u : Fin m, (P.w u) ^ 2) ≤
      ∑ u : Fin m, P.w u * (((inN P.adj u).card : ℝ) * ((m : ℝ) - 1 - ((inN P.adj u).card : ℝ)) / ((m : ℝ) - 1)) :=
  P.toPurePSDCriticalCore.weighted_hmam_trace_bound

/-! ### Part 29C: Universal Irregular Out/In-Degree Variance Law & Two-Level `{r, r+1}` Closures (`m ≤ 3r - 1`, `m = 3r + 1`, `m = 3r + 2`) -/

/-- **Universal Irregular Out-Degree Variance Law on `PurePSDCriticalCore q m`:**
    Whenever `E_reg := q² r̄² - (m - 1)² - q² (m - 1) V_+ > 0` on an arbitrary irregular
    `PurePSDCriticalCore q m`, the barycenter-ellipsoid bound forces
    `q² m r̄ (r̄ - 1) - (m - 1)³ < q² m (m - 2) V_+ - q² V_- ≤ q² m (m - 2) V_+`. -/
theorem PurePSDCriticalCore.irregular_outDeg_variance_lower_bound {q m : ℕ}
    (P : PurePSDCriticalCore q m)
    (hE_pos :
      let _ := P.decAdj
      let dOut : Fin m → ℝ := fun i => ((outN P.adj i).card : ℝ)
      let rbar : ℝ := (∑ i : Fin m, dOut i) / (m : ℝ)
      let Vp : ℝ := (∑ i : Fin m, (dOut i - rbar) ^ 2) / (m : ℝ)
      0 < (q : ℝ) ^ 2 * rbar ^ 2 - ((m : ℝ) - 1) ^ 2 - (q : ℝ) ^ 2 * ((m : ℝ) - 1) * Vp) :
    let _ := P.decAdj
    let dOut : Fin m → ℝ := fun i => ((outN P.adj i).card : ℝ)
    let dIn : Fin m → ℝ := fun j => ((inN P.adj j).card : ℝ)
    let rbar : ℝ := (∑ i : Fin m, dOut i) / (m : ℝ)
    let Vp : ℝ := (∑ i : Fin m, (dOut i - rbar) ^ 2) / (m : ℝ)
    let Vm : ℝ := (∑ j : Fin m, (dIn j - rbar) ^ 2) / (m : ℝ)
    (q : ℝ) ^ 2 * (m : ℝ) * rbar * (rbar - 1) - ((m : ℝ) - 1) ^ 3 <
      (q : ℝ) ^ 2 * (m : ℝ) * ((m : ℝ) - 2) * Vp - (q : ℝ) ^ 2 * Vm := by
  let _ := P.decAdj
  dsimp only at hE_pos ⊢
  have hm3 : 3 ≤ m := by have := P.hq; have := P.hm; omega
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by have := P.hq; omega : 0 < q)
  let A : Matrix (Fin m) (Fin m) ℝ := Matrix.of (adjMat P.adj)
  have hA01 : ∀ i j : Fin m, A i j = 0 ∨ A i j = 1 := fun i j => by
    simp only [A, Matrix.of_apply, adjMat]; split_ifs <;> simp
  have hdOut : ∀ i : Fin m, ∑ j : Fin m, A i j = ((outN P.adj i).card : ℝ) := fun i => by
    simp only [A, Matrix.of_apply]; unfold adjMat outN; rw [Finset.sum_boole]
  have hdIn : ∀ j : Fin m, ∑ i : Fin m, A i j = ((inN P.adj j).card : ℝ) := fun j => by
    simp only [A, Matrix.of_apply]; unfold adjMat inN; rw [Finset.sum_boole]
  have hsub : ∀ (v : Fin m) (y : Fin m → ℝ), y v = 0 →
      0 ≤ (q : ℝ) ^ 2 * ((∑ i, (∑ j, A i j * y j) ^ 2) -
            (∑ i, ∑ j, A i j * y j) ^ 2 / ((m : ℝ) - 1)) +
          ((∑ i, y i) ^ 2 - ∑ i, (y i) ^ 2) := fun v y hyv => by
    have hp := P.proper_submatrix_PSD v y hyv
    unfold mSubMatFormR matVec at hp; rw [Fintype.card_fin] at hp
    simpa [A] using hp
  have hE_A :
      let dOutA : Fin m → ℝ := fun i => ∑ j : Fin m, A i j
      let rbarA : ℝ := (∑ i : Fin m, dOutA i) / (m : ℝ)
      let VpA : ℝ := (∑ i : Fin m, (dOutA i - rbarA) ^ 2) / (m : ℝ)
      0 < (q : ℝ) ^ 2 * rbarA ^ 2 - ((m : ℝ) - 1) ^ 2 - (q : ℝ) ^ 2 * ((m : ℝ) - 1) * VpA := by
    dsimp only; simp_rw [hdOut]; exact hE_pos
  have hbd := EllipsoidSpectral.irregular_Ereg_subpsd_bound hm3 hq_pos A hA01 hsub hE_A
  dsimp only at hbd
  simp_rw [hdOut, hdIn] at hbd
  linarith

/-- Symmetric in-degree variance lower bound on `PurePSDCriticalCore q m` via `P.rev`. -/
theorem PurePSDCriticalCore.irregular_inDeg_variance_lower_bound {q m : ℕ}
    (P : PurePSDCriticalCore q m)
    (hE_pos :
      let _ := P.decAdj
      let dIn : Fin m → ℝ := fun j => ((inN P.adj j).card : ℝ)
      let rbar : ℝ := (∑ j : Fin m, dIn j) / (m : ℝ)
      let Vm : ℝ := (∑ j : Fin m, (dIn j - rbar) ^ 2) / (m : ℝ)
      0 < (q : ℝ) ^ 2 * rbar ^ 2 - ((m : ℝ) - 1) ^ 2 - (q : ℝ) ^ 2 * ((m : ℝ) - 1) * Vm) :
    let _ := P.decAdj
    let dOut : Fin m → ℝ := fun i => ((outN P.adj i).card : ℝ)
    let dIn : Fin m → ℝ := fun j => ((inN P.adj j).card : ℝ)
    let rbar : ℝ := (∑ j : Fin m, dIn j) / (m : ℝ)
    let Vp : ℝ := (∑ i : Fin m, (dOut i - rbar) ^ 2) / (m : ℝ)
    let Vm : ℝ := (∑ j : Fin m, (dIn j - rbar) ^ 2) / (m : ℝ)
    (q : ℝ) ^ 2 * (m : ℝ) * rbar * (rbar - 1) - ((m : ℝ) - 1) ^ 3 <
      (q : ℝ) ^ 2 * (m : ℝ) * ((m : ℝ) - 2) * Vm - (q : ℝ) ^ 2 * Vp := by
  let _ := P.decAdj
  have hrev_out : let _ := P.rev.decAdj; ∀ u : Fin m, outN P.rev.adj u = inN P.adj u := fun u => by
    let _ := P.rev.decAdj; ext v; simp [outN, inN, PurePSDCriticalCore.rev, revAdj]
  have hrev_in : let _ := P.rev.decAdj; ∀ v : Fin m, inN P.rev.adj v = outN P.adj v := fun v => by
    let _ := P.rev.decAdj; ext u; simp [outN, inN, PurePSDCriticalCore.rev, revAdj]
  have h := P.rev.irregular_outDeg_variance_lower_bound (by
    let _ := P.rev.decAdj; dsimp only; simp_rw [hrev_out]; exact hE_pos)
  let _ := P.rev.decAdj; dsimp only at h ⊢
  simp_rw [hrev_out, hrev_in] at h
  exact h

/-- Exact mean and variance formulas for a two-level `{r, r + 1}` out-degree sequence. -/
private lemma twoLevel_outDeg_stats {m r : ℕ} (hm0 : 0 < m)
    (d : Fin m → ℕ) (h2 : ∀ u : Fin m, d u = r ∨ d u = r + 1) :
    let k : ℕ := (Finset.univ.filter fun u : Fin m => d u = r + 1).card
    let rbar : ℝ := (∑ u : Fin m, (d u : ℝ)) / (m : ℝ)
    (∑ u : Fin m, (d u : ℝ)) = (m : ℝ) * (r : ℝ) + (k : ℝ) ∧
    (∑ u : Fin m, ((d u : ℝ) - rbar) ^ 2) / (m : ℝ) = (k : ℝ) * ((m : ℝ) - (k : ℝ)) / (m : ℝ) ^ 2 := by
  dsimp only
  let S1 : Finset (Fin m) := Finset.univ.filter fun u : Fin m => d u = r + 1
  let k : ℕ := S1.card
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm0
  have hsum : (∑ u : Fin m, (d u : ℝ)) = (m : ℝ) * (r : ℝ) + (k : ℝ) := by
    have hpt : ∀ u : Fin m, (d u : ℝ) = (r : ℝ) + if d u = r + 1 then (1 : ℝ) else 0 := fun u => by
      rcases h2 u with h | h
      · simp [h]
      · simp [h]
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Finset.sum_boole]
    rfl
  refine ⟨hsum, ?_⟩
  set rbar : ℝ := (∑ u : Fin m, (d u : ℝ)) / (m : ℝ)
  have hrbar : rbar = (r : ℝ) + (k : ℝ) / (m : ℝ) := by
    dsimp [rbar]; rw [hsum]; field_simp [hm_pos.ne']
  have hsq : ∑ u : Fin m, ((d u : ℝ) - rbar) ^ 2 = (k : ℝ) * ((m : ℝ) - (k : ℝ)) / (m : ℝ) := by
    have hpt : ∀ u : Fin m, ((d u : ℝ) - rbar) ^ 2 =
        if d u = r + 1 then (1 - (k : ℝ) / (m : ℝ)) ^ 2 else ((k : ℝ) / (m : ℝ)) ^ 2 := fun u => by
      rcases h2 u with h | h
      · rw [h, ite_eq_right (by omega), hrbar]; ring
      · rw [h, ite_eq_left rfl, hrbar]; push_cast; ring
    simp_rw [hpt]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have hcompl : (Finset.univ.filter fun u : Fin m => ¬ d u = r + 1).card = m - k := by
      have hdisj : Disjoint S1 (Finset.univ.filter fun u : Fin m => ¬ d u = r + 1) :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
      have hunion : S1 ∪ (Finset.univ.filter fun u : Fin m => ¬ d u = r + 1) = Finset.univ := by
        ext u; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, S1]; tauto
      have h1 : k + (Finset.univ.filter fun u : Fin m => ¬ d u = r + 1).card = m := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
      omega
    have hk_le : k ≤ m := by
      calc k ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_univ _
        _ = m := Fintype.card_fin m
    rw [hcompl, Nat.cast_sub hk_le]
    change (k : ℝ) * (1 - (k : ℝ) / (m : ℝ)) ^ 2 + ((m : ℝ) - (k : ℝ)) * ((k : ℝ) / (m : ℝ)) ^ 2 = _
    field_simp [hm_pos.ne']; ring
  rw [hsq]; dsimp only [k, S1]; field_simp [hm_pos.ne']

/-- **Theorem E13a (Zero-`hIH` Closure of ALL Two-Level `{r, r + 1}` Cores at `m ≤ 3r - 1`, ALL `r ≥ 2`):**
    NO `PurePSDCriticalCore 3 m` with `m ≤ 3 * r - 1` (`r ≥ 2`) can have `d⁺(u) ∈ {r, r + 1}`
    for every `u` (arbitrary in-degrees, arbitrary weights, ZERO induction hypothesis `hIH`!). -/
theorem PurePSDCriticalCore.no_twoLevel_outDeg_le_3r_sub_one {m r : ℕ}
    (P : PurePSDCriticalCore 3 m) (hr : 2 ≤ r) (hm : m ≤ 3 * r - 1)
    (h2 : let _ := P.decAdj; ∀ u : Fin m, (outN P.adj u).card = r ∨ (outN P.adj u).card = r + 1) :
    False := by
  let _ := P.decAdj
  dsimp only at h2
  have hm4 : 4 ≤ m := by have := P.hm; omega
  have hm_ge4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm4
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hr_ge : (m : ℝ) + 1 ≤ 3 * (r : ℝ) := by exact_mod_cast (by omega : m + 1 ≤ 3 * r)
  let d : Fin m → ℕ := fun u => (outN P.adj u).card
  let k : ℕ := (Finset.univ.filter fun u : Fin m => d u = r + 1).card
  have hk_le_m : (k : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  obtain ⟨hsum, hVp⟩ := twoLevel_outDeg_stats (by omega) d h2
  set rbar : ℝ := (∑ u : Fin m, (d u : ℝ)) / (m : ℝ)
  set Vp : ℝ := (∑ u : Fin m, ((d u : ℝ) - rbar) ^ 2) / (m : ℝ)
  have hrbar : rbar = ((m : ℝ) * (r : ℝ) + (k : ℝ)) / (m : ℝ) := by dsimp [rbar]; rw [hsum]
  have hE_pos : 0 < ((3 : ℕ) : ℝ) ^ 2 * rbar ^ 2 - ((m : ℝ) - 1) ^ 2 -
      ((3 : ℕ) : ℝ) ^ 2 * ((m : ℝ) - 1) * Vp := by
    rw [hrbar, hVp]
    have hnum : (0 : ℝ) < 9 * ((m : ℝ) * (r : ℝ) + (k : ℝ)) ^ 2 - (m : ℝ) ^ 2 * ((m : ℝ) - 1) ^ 2 -
        9 * ((m : ℝ) - 1) * (k : ℝ) * ((m : ℝ) - (k : ℝ)) := by
      have hamgm : 4 * (k : ℝ) * ((m : ℝ) - (k : ℝ)) ≤ (m : ℝ) ^ 2 := by
        nlinarith only [sq_nonneg ((m : ℝ) - 2 * (k : ℝ))]
      have h9r2 : ((m : ℝ) + 1) ^ 2 ≤ 9 * (r : ℝ) ^ 2 := by nlinarith only [hr_ge, hm_pos]
      have hmrk : (m : ℝ) ^ 2 * (r : ℝ) ^ 2 ≤ ((m : ℝ) * (r : ℝ) + (k : ℝ)) ^ 2 := by
        have hpos : (0 : ℝ) ≤ 2 * (m : ℝ) * (r : ℝ) * (k : ℝ) + (k : ℝ) ^ 2 := by positivity
        have hid : ((m : ℝ) * (r : ℝ) + (k : ℝ)) ^ 2 =
            (m : ℝ) ^ 2 * (r : ℝ) ^ 2 + (2 * (m : ℝ) * (r : ℝ) * (k : ℝ) + (k : ℝ) ^ 2) := by ring
        linarith only [hpos, hid]
      have h1 : (m : ℝ) ^ 2 * ((m : ℝ) + 1) ^ 2 ≤ 9 * ((m : ℝ) * (r : ℝ) + (k : ℝ)) ^ 2 := by
        have h9m := mul_le_mul_of_nonneg_left h9r2 (sq_nonneg (m : ℝ))
        nlinarith only [h9m, hmrk]
      have h2 : 9 * ((m : ℝ) - 1) * (k : ℝ) * ((m : ℝ) - (k : ℝ)) ≤ (9 / 4 : ℝ) * ((m : ℝ) - 1) * (m : ℝ) ^ 2 := by
        have hpos : (0 : ℝ) ≤ (9 / 4 : ℝ) * ((m : ℝ) - 1) := by linarith only [hm_ge4]
        have hmul := mul_le_mul_of_nonneg_left hamgm hpos
        linarith only [hmul]
      have h3 : (m : ℝ) ^ 2 * ((m : ℝ) + 1) ^ 2 - (m : ℝ) ^ 2 * ((m : ℝ) - 1) ^ 2 -
          (9 / 4 : ℝ) * ((m : ℝ) - 1) * (m : ℝ) ^ 2 = (m : ℝ) ^ 2 * ((7 / 4 : ℝ) * (m : ℝ) + 9 / 4) := by ring
      have h4 : (0 : ℝ) < (m : ℝ) ^ 2 * ((7 / 4 : ℝ) * (m : ℝ) + 9 / 4) := by positivity
      linarith only [h1, h2, h3, h4]
    have heq : ((3 : ℕ) : ℝ) ^ 2 * (((m : ℝ) * (r : ℝ) + (k : ℝ)) / (m : ℝ)) ^ 2 - ((m : ℝ) - 1) ^ 2 -
        ((3 : ℕ) : ℝ) ^ 2 * ((m : ℝ) - 1) * ((k : ℝ) * ((m : ℝ) - (k : ℝ)) / (m : ℝ) ^ 2) =
        (9 * ((m : ℝ) * (r : ℝ) + (k : ℝ)) ^ 2 - (m : ℝ) ^ 2 * ((m : ℝ) - 1) ^ 2 -
          9 * ((m : ℝ) - 1) * (k : ℝ) * ((m : ℝ) - (k : ℝ))) / (m : ℝ) ^ 2 := by
      push_cast; field_simp [hm_pos.ne']; ring
    rw [heq]; exact div_pos hnum (sq_pos_of_pos hm_pos)
  have hvar := P.irregular_outDeg_variance_lower_bound hE_pos
  dsimp only at hvar
  change ((3 : ℕ) : ℝ) ^ 2 * (m : ℝ) * rbar * (rbar - 1) - ((m : ℝ) - 1) ^ 3 <
      ((3 : ℕ) : ℝ) ^ 2 * (m : ℝ) * ((m : ℝ) - 2) * Vp -
      ((3 : ℕ) : ℝ) ^ 2 * ((∑ j : Fin m, (((inN P.adj j).card : ℝ) - rbar) ^ 2) / (m : ℝ)) at hvar
  have hVm_nn : (0 : ℝ) ≤ (∑ j : Fin m, (((inN P.adj j).card : ℝ) - rbar) ^ 2) / (m : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hm_pos.le
  have hlt : ((3 : ℕ) : ℝ) ^ 2 * (m : ℝ) * rbar * (rbar - 1) - ((m : ℝ) - 1) ^ 3 <
      ((3 : ℕ) : ℝ) ^ 2 * (m : ℝ) * ((m : ℝ) - 2) * Vp :=
    lt_of_lt_of_le hvar (sub_le_self _ (mul_nonneg (sq_nonneg _) hVm_nn))
  rw [hrbar, hVp] at hlt
  have hD_pos : (0 : ℝ) < 9 * ((m : ℝ) * (r : ℝ) + (k : ℝ)) * ((m : ℝ) * (r : ℝ) + (k : ℝ) - (m : ℝ)) -
      (m : ℝ) * ((m : ℝ) - 1) ^ 3 - 9 * ((m : ℝ) - 2) * (k : ℝ) * ((m : ℝ) - (k : ℝ)) := by
    have hcomp : 4 * ((m : ℝ) - 1) *
        (9 * ((m : ℝ) * (r : ℝ) + (k : ℝ)) * ((m : ℝ) * (r : ℝ) + (k : ℝ) - (m : ℝ)) -
          (m : ℝ) * ((m : ℝ) - 1) ^ 3 - 9 * ((m : ℝ) - 2) * (k : ℝ) * ((m : ℝ) - (k : ℝ))) =
        (6 * ((m : ℝ) - 1) * (k : ℝ) + 3 * (m : ℝ) * (2 * (r : ℝ) + 1 - (m : ℝ))) ^ 2 +
        (m : ℝ) * (36 * (m : ℝ) * ((m : ℝ) - 2) * (r : ℝ) ^ 2 -
          (4 * (m : ℝ) ^ 4 - 7 * (m : ℝ) ^ 3 + 6 * (m : ℝ) ^ 2 - 7 * (m : ℝ) + 4)) := by ring
    have h9r2 : ((m : ℝ) + 1) ^ 2 ≤ 9 * (r : ℝ) ^ 2 := by nlinarith only [hr_ge, hm_pos]
    have h36 : 4 * (m : ℝ) * ((m : ℝ) - 2) * ((m : ℝ) + 1) ^ 2 ≤ 36 * (m : ℝ) * ((m : ℝ) - 2) * (r : ℝ) ^ 2 := by
      have hpos : (0 : ℝ) ≤ 4 * (m : ℝ) * ((m : ℝ) - 2) := by nlinarith only [hm_ge4]
      have hmul := mul_le_mul_of_nonneg_left h9r2 hpos
      linarith only [hmul]
    have hpoly : 4 * (m : ℝ) * ((m : ℝ) - 2) * ((m : ℝ) + 1) ^ 2 -
        (4 * (m : ℝ) ^ 4 - 7 * (m : ℝ) ^ 3 + 6 * (m : ℝ) ^ 2 - 7 * (m : ℝ) + 4) =
        7 * ((m : ℝ) - 4) ^ 3 + 66 * ((m : ℝ) - 4) ^ 2 + 191 * ((m : ℝ) - 4) + 152 := by ring
    have hinner : (0 : ℝ) < 36 * (m : ℝ) * ((m : ℝ) - 2) * (r : ℝ) ^ 2 -
        (4 * (m : ℝ) ^ 4 - 7 * (m : ℝ) ^ 3 + 6 * (m : ℝ) ^ 2 - 7 * (m : ℝ) + 4) := by
      have hge0 : (0 : ℝ) ≤ (m : ℝ) - 4 := by linarith
      have : (0 : ℝ) < 7 * ((m : ℝ) - 4) ^ 3 + 66 * ((m : ℝ) - 4) ^ 2 + 191 * ((m : ℝ) - 4) + 152 := by positivity
      linarith
    have h4pos : (0 : ℝ) < 4 * ((m : ℝ) - 1) := by linarith
    have hprod_pos : (0 : ℝ) < 4 * ((m : ℝ) - 1) *
        (9 * ((m : ℝ) * (r : ℝ) + (k : ℝ)) * ((m : ℝ) * (r : ℝ) + (k : ℝ) - (m : ℝ)) -
          (m : ℝ) * ((m : ℝ) - 1) ^ 3 - 9 * ((m : ℝ) - 2) * (k : ℝ) * ((m : ℝ) - (k : ℝ))) := by
      rw [hcomp]
      have hsq_nn : (0 : ℝ) ≤ (6 * ((m : ℝ) - 1) * (k : ℝ) + 3 * (m : ℝ) * (2 * (r : ℝ) + 1 - (m : ℝ))) ^ 2 := sq_nonneg _
      have hm_inner : (0 : ℝ) < (m : ℝ) * (36 * (m : ℝ) * ((m : ℝ) - 2) * (r : ℝ) ^ 2 -
          (4 * (m : ℝ) ^ 4 - 7 * (m : ℝ) ^ 3 + 6 * (m : ℝ) ^ 2 - 7 * (m : ℝ) + 4)) := mul_pos hm_pos hinner
      linarith
    nlinarith only [hprod_pos, h4pos]
  have hrew : ((3 : ℕ) : ℝ) ^ 2 * (m : ℝ) * (((m : ℝ) * (r : ℝ) + (k : ℝ)) / (m : ℝ)) *
        ((((m : ℝ) * (r : ℝ) + (k : ℝ)) / (m : ℝ)) - 1) - ((m : ℝ) - 1) ^ 3 -
      ((3 : ℕ) : ℝ) ^ 2 * (m : ℝ) * ((m : ℝ) - 2) * ((k : ℝ) * ((m : ℝ) - (k : ℝ)) / (m : ℝ) ^ 2) =
      (9 * ((m : ℝ) * (r : ℝ) + (k : ℝ)) * ((m : ℝ) * (r : ℝ) + (k : ℝ) - (m : ℝ)) -
        (m : ℝ) * ((m : ℝ) - 1) ^ 3 - 9 * ((m : ℝ) - 2) * (k : ℝ) * ((m : ℝ) - (k : ℝ))) / (m : ℝ) := by
    push_cast; field_simp [hm_pos.ne']; ring
  have hneg : (9 * ((m : ℝ) * (r : ℝ) + (k : ℝ)) * ((m : ℝ) * (r : ℝ) + (k : ℝ) - (m : ℝ)) -
        (m : ℝ) * ((m : ℝ) - 1) ^ 3 - 9 * ((m : ℝ) - 2) * (k : ℝ) * ((m : ℝ) - (k : ℝ))) / (m : ℝ) < 0 := by
    linarith
  have hpos_div : (0 : ℝ) < (9 * ((m : ℝ) * (r : ℝ) + (k : ℝ)) * ((m : ℝ) * (r : ℝ) + (k : ℝ) - (m : ℝ)) -
        (m : ℝ) * ((m : ℝ) - 1) ^ 3 - 9 * ((m : ℝ) - 2) * (k : ℝ) * ((m : ℝ) - (k : ℝ))) / (m : ℝ) :=
    div_pos hD_pos hm_pos
  linarith

/-- **Theorem E13b (NEW Genuine `PurePSDCriticalObstruction 3 (3r + 1)` Closure for `{r, r + 1}` with `k ≥ 2r + 1` — ALL `r ≥ 1`!):**
    On order `m = 3r + 1` (where `3 δ⁺ < m` holds, so `minOutDeg_and_minInDeg_lt_third` does NOT apply!),
    NO `PurePSDCriticalCore 3 (3r + 1)` (hence NO `PurePSDCriticalObstruction 3 (3r + 1)`) can have
    `d⁺(u) ∈ {r, r + 1}` with at least `2r + 1` vertices of out-degree `r + 1`! -/
theorem PurePSDCriticalCore.no_twoLevel_outDeg_3r_add_one_of_ge_2r_add_one {m r : ℕ}
    (P : PurePSDCriticalCore 3 m) (hm : m = 3 * r + 1) (hr : 1 ≤ r)
    (h2 : let _ := P.decAdj; ∀ u : Fin m, (outN P.adj u).card = r ∨ (outN P.adj u).card = r + 1)
    (hk : let _ := P.decAdj; 2 * r + 1 ≤ (Finset.univ.filter fun u : Fin m => (outN P.adj u).card = r + 1).card) :
    False := by
  let _ := P.decAdj
  dsimp only at h2 hk
  have hm0 : 0 < m := by omega
  have hm_eq : (m : ℝ) = 3 * (r : ℝ) + 1 := by exact_mod_cast hm
  have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  let d : Fin m → ℕ := fun u => (outN P.adj u).card
  let k : ℕ := (Finset.univ.filter fun u : Fin m => d u = r + 1).card
  set δ : ℝ := (k : ℝ) - (2 * (r : ℝ) + 1)
  have hδ : 0 ≤ δ := by
    have hk_r : 2 * (r : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk
    dsimp [δ]; linarith
  have hk_sub : (k : ℝ) = 2 * (r : ℝ) + 1 + δ := by dsimp [δ]; ring
  obtain ⟨hsum, hVp⟩ := twoLevel_outDeg_stats hm0 d h2
  set rbar : ℝ := (∑ u : Fin m, (d u : ℝ)) / (m : ℝ)
  set Vp : ℝ := (∑ u : Fin m, ((d u : ℝ) - rbar) ^ 2) / (m : ℝ)
  have hrbar : rbar = ((m : ℝ) * (r : ℝ) + (k : ℝ)) / (m : ℝ) := by dsimp [rbar]; rw [hsum]
  have hE_pos : 0 < ((3 : ℕ) : ℝ) ^ 2 * rbar ^ 2 - ((m : ℝ) - 1) ^ 2 -
      ((3 : ℕ) : ℝ) ^ 2 * ((m : ℝ) - 1) * Vp := by
    rw [hrbar, hVp]
    have heq : ((3 : ℕ) : ℝ) ^ 2 * (((m : ℝ) * (r : ℝ) + (k : ℝ)) / (m : ℝ)) ^ 2 - ((m : ℝ) - 1) ^ 2 -
        ((3 : ℕ) : ℝ) ^ 2 * ((m : ℝ) - 1) * ((k : ℝ) * ((m : ℝ) - (k : ℝ)) / (m : ℝ) ^ 2) =
        9 * (k : ℝ) * ((k : ℝ) - (r : ℝ)) / (m : ℝ) := by
      rw [hm_eq]; push_cast; field_simp [(by linarith : 3 * (r : ℝ) + 1 ≠ 0)]; ring
    rw [heq, hk_sub]
    have hnum : (0 : ℝ) < 9 * (2 * (r : ℝ) + 1 + δ) * (2 * (r : ℝ) + 1 + δ - (r : ℝ)) := by
      have : 2 * (r : ℝ) + 1 + δ - (r : ℝ) = (r : ℝ) + 1 + δ := by ring
      rw [this]; positivity
    exact div_pos hnum hm_pos
  have hvar := P.irregular_outDeg_variance_lower_bound hE_pos
  dsimp only at hvar
  change ((3 : ℕ) : ℝ) ^ 2 * (m : ℝ) * rbar * (rbar - 1) - ((m : ℝ) - 1) ^ 3 <
      ((3 : ℕ) : ℝ) ^ 2 * (m : ℝ) * ((m : ℝ) - 2) * Vp -
      ((3 : ℕ) : ℝ) ^ 2 * ((∑ j : Fin m, (((inN P.adj j).card : ℝ) - rbar) ^ 2) / (m : ℝ)) at hvar
  have hVm_nn : (0 : ℝ) ≤ (∑ j : Fin m, (((inN P.adj j).card : ℝ) - rbar) ^ 2) / (m : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hm_pos.le
  have hlt : ((3 : ℕ) : ℝ) ^ 2 * (m : ℝ) * rbar * (rbar - 1) - ((m : ℝ) - 1) ^ 3 <
      ((3 : ℕ) : ℝ) ^ 2 * (m : ℝ) * ((m : ℝ) - 2) * Vp :=
    lt_of_lt_of_le hvar (sub_le_self _ (mul_nonneg (sq_nonneg _) hVm_nn))
  rw [hrbar, hVp] at hlt
  have hrew : ((3 : ℕ) : ℝ) ^ 2 * (m : ℝ) * (((m : ℝ) * (r : ℝ) + (k : ℝ)) / (m : ℝ)) *
        ((((m : ℝ) * (r : ℝ) + (k : ℝ)) / (m : ℝ)) - 1) - ((m : ℝ) - 1) ^ 3 -
      ((3 : ℕ) : ℝ) ^ 2 * (m : ℝ) * ((m : ℝ) - 2) * ((k : ℝ) * ((m : ℝ) - (k : ℝ)) / (m : ℝ) ^ 2) =
      (27 * δ ^ 2 * (r : ℝ) + 81 * δ * (r : ℝ) ^ 2 + 45 * δ * (r : ℝ) +
        18 * (r : ℝ) ^ 2 + 9 * (r : ℝ)) / (m : ℝ) := by
    rw [hm_eq, hk_sub]; push_cast; field_simp [(by linarith : 3 * (r : ℝ) + 1 ≠ 0)]; ring
  have hpos : (0 : ℝ) < (27 * δ ^ 2 * (r : ℝ) + 81 * δ * (r : ℝ) ^ 2 + 45 * δ * (r : ℝ) +
      18 * (r : ℝ) ^ 2 + 9 * (r : ℝ)) / (m : ℝ) := by
    have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
    positivity
  linarith

theorem PurePSDCriticalObstruction.no_twoLevel_outDeg_3r_add_one_of_ge_2r_add_one {m r : ℕ}
    (P : PurePSDCriticalObstruction 3 m) (hm : m = 3 * r + 1) (hr : 1 ≤ r)
    (h2 : let _ := P.decAdj; ∀ u : Fin m, (outN P.adj u).card = r ∨ (outN P.adj u).card = r + 1)
    (hk : let _ := P.decAdj; 2 * r + 1 ≤ (Finset.univ.filter fun u : Fin m => (outN P.adj u).card = r + 1).card) :
    False :=
  P.toPurePSDCriticalCore.no_twoLevel_outDeg_3r_add_one_of_ge_2r_add_one hm hr h2 hk

/-- **Theorem E13c (NEW Genuine `PurePSDCriticalObstruction 3 (3r + 2)` Closure for `{r, r + 1}` with `5s ≤ 2r` — ALL `r ≥ 1`!):**
    On order `m = 3r + 2`, NO `PurePSDCriticalCore 3 (3r + 2)` (hence NO `PurePSDCriticalObstruction 3 (3r + 2)`)
    can have `d⁺(u) ∈ {r, r + 1}` with `5 * |{u : d⁺(u) = r}| ≤ 2 * r`! -/
theorem PurePSDCriticalCore.no_twoLevel_outDeg_3r_add_two_of_low_le {m r : ℕ}
    (P : PurePSDCriticalCore 3 m) (hm : m = 3 * r + 2) (hr : 1 ≤ r)
    (h2 : let _ := P.decAdj; ∀ u : Fin m, (outN P.adj u).card = r ∨ (outN P.adj u).card = r + 1)
    (hs : let _ := P.decAdj; 5 * (Finset.univ.filter fun u : Fin m => (outN P.adj u).card = r).card ≤ 2 * r) :
    False := by
  let _ := P.decAdj
  dsimp only at h2 hs
  have hm0 : 0 < m := by omega
  have hm_eq : (m : ℝ) = 3 * (r : ℝ) + 2 := by exact_mod_cast hm
  have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  let d : Fin m → ℕ := fun u => (outN P.adj u).card
  let k : ℕ := (Finset.univ.filter fun u : Fin m => d u = r + 1).card
  let s : ℕ := (Finset.univ.filter fun u : Fin m => d u = r).card
  have hks : k + s = m := by
    have hdisj : Disjoint (Finset.univ.filter fun u : Fin m => d u = r + 1)
        (Finset.univ.filter fun u : Fin m => d u = r) :=
      Finset.disjoint_filter.mpr fun u _ h1 h2' => by omega
    have hunion : (Finset.univ.filter fun u : Fin m => d u = r + 1) ∪
        (Finset.univ.filter fun u : Fin m => d u = r) = Finset.univ := by
      ext u; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      rcases h2 u with h | h
      · exact Or.inr h
      · exact Or.inl h
    change (Finset.univ.filter fun u : Fin m => d u = r + 1).card +
        (Finset.univ.filter fun u : Fin m => d u = r).card = m
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hk_sub : (k : ℝ) = (m : ℝ) - (s : ℝ) := by
    have : (k : ℝ) + (s : ℝ) = (m : ℝ) := by exact_mod_cast hks
    linarith
  have ha_ge : (0 : ℝ) ≤ (r : ℝ) - 1 := by linarith
  have hlam0_ge : (0 : ℝ) ≤ 5 * (s : ℝ) / (2 * (r : ℝ)) := div_nonneg (by positivity) (by linarith)
  have hlam1_le : 5 * (s : ℝ) / (2 * (r : ℝ)) ≤ 1 := by
    rw [div_le_one (by linarith)]
    have hs_nat : 5 * s ≤ 2 * r := hs
    exact_mod_cast hs_nat
  generalize ha_eq : (r : ℝ) - 1 = a at ha_ge
  generalize hlam_eq : 5 * (s : ℝ) / (2 * (r : ℝ)) = lam at hlam0_ge hlam1_le
  have hx0 : 0 ≤ 1 - lam := by linarith
  generalize hx_eq : 1 - lam = x at hx0
  have hr_sub : (r : ℝ) = 1 + a := by linarith
  have hs_sub : (s : ℝ) = (2 / 5 : ℝ) * (1 + a) * lam := by
    rw [← hlam_eq, ← hr_sub]; field_simp [hr_pos.ne']
  have hxl : x + lam = 1 := by linarith
  have hxy : 0 < x ^ 2 + lam ^ 2 := by nlinarith only [hxl, sq_nonneg (x - lam)]
  obtain ⟨hsum, hVp⟩ := twoLevel_outDeg_stats hm0 d h2
  set rbar : ℝ := (∑ u : Fin m, (d u : ℝ)) / (m : ℝ)
  set Vp : ℝ := (∑ u : Fin m, ((d u : ℝ) - rbar) ^ 2) / (m : ℝ)
  have hrbar : rbar = ((m : ℝ) * (r : ℝ) + (k : ℝ)) / (m : ℝ) := by dsimp [rbar]; rw [hsum]
  have hE_pos : 0 < ((3 : ℕ) : ℝ) ^ 2 * rbar ^ 2 - ((m : ℝ) - 1) ^ 2 -
      ((3 : ℕ) : ℝ) ^ 2 * ((m : ℝ) - 1) * Vp := by
    rw [hrbar, hVp]
    have heq : ((3 : ℕ) : ℝ) ^ 2 * (((m : ℝ) * (r : ℝ) + (k : ℝ)) / (m : ℝ)) ^ 2 - ((m : ℝ) - 1) ^ 2 -
        ((3 : ℕ) : ℝ) ^ 2 * ((m : ℝ) - 1) * ((k : ℝ) * ((m : ℝ) - (k : ℝ)) / (m : ℝ) ^ 2) =
        ((2700 * a ^ 3 + 13500 * a ^ 2 + 22500 * a + 12500) * x ^ 2 +
         (4050 * a ^ 3 + 21240 * a ^ 2 + 36990 * a + 21400) * x * lam +
         (1458 * a ^ 3 + 8136 * a ^ 2 + 14958 * a + 9080) * lam ^ 2) / (25 * (m : ℝ) ^ 2) := by
      rw [hk_sub, hm_eq, hs_sub, hr_sub, ← hx_eq]; push_cast
      field_simp [(by linarith : 3 * (1 + a) + 2 ≠ 0)]; ring
    rw [heq]
    have hnum : (0 : ℝ) < (2700 * a ^ 3 + 13500 * a ^ 2 + 22500 * a + 12500) * x ^ 2 +
        (4050 * a ^ 3 + 21240 * a ^ 2 + 36990 * a + 21400) * x * lam +
        (1458 * a ^ 3 + 8136 * a ^ 2 + 14958 * a + 9080) * lam ^ 2 := by
      have h1 : (0 : ℝ) ≤ (2700 * a ^ 3 + 13500 * a ^ 2 + 22500 * a) * x ^ 2 := by positivity
      have h2 : (0 : ℝ) ≤ (4050 * a ^ 3 + 21240 * a ^ 2 + 36990 * a + 21400) * x * lam := by positivity
      have h3 : (0 : ℝ) ≤ (1458 * a ^ 3 + 8136 * a ^ 2 + 14958 * a) * lam ^ 2 := by positivity
      linarith only [hxy, h1, h2, h3, sq_nonneg x, sq_nonneg lam]
    exact div_pos hnum (by positivity)
  have hvar := P.irregular_outDeg_variance_lower_bound hE_pos
  dsimp only at hvar
  change ((3 : ℕ) : ℝ) ^ 2 * (m : ℝ) * rbar * (rbar - 1) - ((m : ℝ) - 1) ^ 3 <
      ((3 : ℕ) : ℝ) ^ 2 * (m : ℝ) * ((m : ℝ) - 2) * Vp -
      ((3 : ℕ) : ℝ) ^ 2 * ((∑ j : Fin m, (((inN P.adj j).card : ℝ) - rbar) ^ 2) / (m : ℝ)) at hvar
  have hVm_nn : (0 : ℝ) ≤ (∑ j : Fin m, (((inN P.adj j).card : ℝ) - rbar) ^ 2) / (m : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hm_pos.le
  have hlt : ((3 : ℕ) : ℝ) ^ 2 * (m : ℝ) * rbar * (rbar - 1) - ((m : ℝ) - 1) ^ 3 <
      ((3 : ℕ) : ℝ) ^ 2 * (m : ℝ) * ((m : ℝ) - 2) * Vp :=
    lt_of_lt_of_le hvar (sub_le_self _ (mul_nonneg (sq_nonneg _) hVm_nn))
  rw [hrbar, hVp] at hlt
  have hrew : ((3 : ℕ) : ℝ) ^ 2 * (m : ℝ) * (((m : ℝ) * (r : ℝ) + (k : ℝ)) / (m : ℝ)) *
        ((((m : ℝ) * (r : ℝ) + (k : ℝ)) / (m : ℝ)) - 1) - ((m : ℝ) - 1) ^ 3 -
      ((3 : ℕ) : ℝ) ^ 2 * (m : ℝ) * ((m : ℝ) - 2) * ((k : ℝ) * ((m : ℝ) - (k : ℝ)) / (m : ℝ) ^ 2) =
      ((1350 * a ^ 3 + 5625 * a ^ 2 + 7575 * a + 3250) * x ^ 2 +
       (1350 * a ^ 3 + 6030 * a ^ 2 + 8580 * a + 3800) * x * lam +
       (108 * a ^ 3 + 765 * a ^ 2 + 1401 * a + 694) * lam ^ 2) / (25 * (m : ℝ)) := by
    rw [hk_sub, hm_eq, hs_sub, hr_sub, ← hx_eq]; push_cast
    field_simp [(by linarith : 3 * (1 + a) + 2 ≠ 0)]; ring
  have hnum_pos : (0 : ℝ) < (1350 * a ^ 3 + 5625 * a ^ 2 + 7575 * a + 3250) * x ^ 2 +
      (1350 * a ^ 3 + 6030 * a ^ 2 + 8580 * a + 3800) * x * lam +
      (108 * a ^ 3 + 765 * a ^ 2 + 1401 * a + 694) * lam ^ 2 := by
    have h1 : (0 : ℝ) ≤ (1350 * a ^ 3 + 5625 * a ^ 2 + 7575 * a) * x ^ 2 := by positivity
    have h2 : (0 : ℝ) ≤ (1350 * a ^ 3 + 6030 * a ^ 2 + 8580 * a + 3800) * x * lam := by positivity
    have h3 : (0 : ℝ) ≤ (108 * a ^ 3 + 765 * a ^ 2 + 1401 * a) * lam ^ 2 := by positivity
    linarith only [hxy, h1, h2, h3, sq_nonneg x, sq_nonneg lam]
  have hpos : (0 : ℝ) < ((1350 * a ^ 3 + 5625 * a ^ 2 + 7575 * a + 3250) * x ^ 2 +
      (1350 * a ^ 3 + 6030 * a ^ 2 + 8580 * a + 3800) * x * lam +
      (108 * a ^ 3 + 765 * a ^ 2 + 1401 * a + 694) * lam ^ 2) / (25 * (m : ℝ)) :=
    div_pos hnum_pos (by positivity)
  linarith only [hlt, hrew, hpos]

theorem PurePSDCriticalObstruction.no_twoLevel_outDeg_3r_add_two_of_low_le {m r : ℕ}
    (P : PurePSDCriticalObstruction 3 m) (hm : m = 3 * r + 2) (hr : 1 ≤ r)
    (h2 : let _ := P.decAdj; ∀ u : Fin m, (outN P.adj u).card = r ∨ (outN P.adj u).card = r + 1)
    (hs : let _ := P.decAdj; 5 * (Finset.univ.filter fun u : Fin m => (outN P.adj u).card = r).card ≤ 2 * r) :
    False :=
  P.toPurePSDCriticalCore.no_twoLevel_outDeg_3r_add_two_of_low_le hm hr h2 hs

/-! ### Part 29D: Universal Irregular Cubic-Schur + `V_-`-Completion & Two-Level `{r, r+1}` Closures (`m = 3r`, `m = 3r + 1`, `m = 3r + 2`) -/

private lemma irregular_Bred_frob_eq {m : ℕ} (hm4 : 4 ≤ m)
    (A : Matrix (Fin m) (Fin m) ℝ)
    (hA01 : ∀ i j : Fin m, A i j = 0 ∨ A i j = 1)
    (Q : Matrix (Fin m) (Fin (m - 1)) ℝ)
    (hQQT : Q * Qᵀ = 1 - (1 / (m : ℝ)) • (Matrix.of fun _ _ : Fin m => (1 : ℝ))) :
    let dOut : Fin m → ℝ := fun i => ∑ j : Fin m, A i j
    let dIn : Fin m → ℝ := fun j => ∑ i : Fin m, A i j
    let rbar : ℝ := (∑ i : Fin m, dOut i) / (m : ℝ)
    let Vp : ℝ := (∑ i : Fin m, (dOut i - rbar) ^ 2) / (m : ℝ)
    let Vm : ℝ := (∑ j : Fin m, (dIn j - rbar) ^ 2) / (m : ℝ)
    let S2max : ℝ := (m : ℝ) * rbar - rbar ^ 2 - Vp
    ∑ p₁ : Fin (m - 1), ∑ p₂ : Fin (m - 1), ((Qᵀ * A * Q) p₁ p₂) ^ 2 = S2max - Vm := by
  dsimp only
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    have : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm4
    linarith
  set dOut : Fin m → ℝ := fun i => ∑ j : Fin m, A i j
  set dIn : Fin m → ℝ := fun j => ∑ i : Fin m, A i j
  set rbar : ℝ := (∑ i : Fin m, dOut i) / (m : ℝ)
  set Vp : ℝ := (∑ i : Fin m, (dOut i - rbar) ^ 2) / (m : ℝ)
  set Vm : ℝ := (∑ j : Fin m, (dIn j - rbar) ^ 2) / (m : ℝ)
  set S2max : ℝ := (m : ℝ) * rbar - rbar ^ 2 - Vp
  have hsum_out : ∑ i : Fin m, dOut i = (m : ℝ) * rbar := by
    dsimp only [rbar]; exact (mul_div_cancel₀ _ hm_pos.ne').symm
  have hsum_in : ∑ j : Fin m, dIn j = (m : ℝ) * rbar := by
    have : ∑ j : Fin m, dIn j = ∑ i : Fin m, dOut i := Finset.sum_comm
    rw [this, hsum_out]
  have hsum_out2 : ∑ i : Fin m, (dOut i) ^ 2 = (m : ℝ) * Vp + (m : ℝ) * rbar ^ 2 := by
    have h1 : ∑ i : Fin m, (dOut i - rbar) ^ 2 = (m : ℝ) * Vp := by
      dsimp only [Vp]; exact (mul_div_cancel₀ _ hm_pos.ne').symm
    have ht : ∀ i, (dOut i - rbar) ^ 2 = (dOut i) ^ 2 - 2 * rbar * dOut i + rbar ^ 2 := fun _ => by ring
    simp_rw [ht, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsum_out] at h1
    linarith
  have hsum_in2 : ∑ j : Fin m, (dIn j) ^ 2 = (m : ℝ) * Vm + (m : ℝ) * rbar ^ 2 := by
    have h1 : ∑ j : Fin m, (dIn j - rbar) ^ 2 = (m : ℝ) * Vm := by
      dsimp only [Vm]; exact (mul_div_cancel₀ _ hm_pos.ne').symm
    have ht : ∀ j, (dIn j - rbar) ^ 2 = (dIn j) ^ 2 - 2 * rbar * dIn j + rbar ^ 2 := fun _ => by ring
    simp_rw [ht, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsum_in] at h1
    linarith
  let J : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun _ _ => (1 : ℝ)
  let B_red : Matrix (Fin (m - 1)) (Fin (m - 1)) ℝ := Qᵀ * A * Q
  have hf1 : ∑ p₁, ∑ p₂, (B_red p₁ p₂) ^ 2 = (B_redᵀ * B_red).trace := by
    rw [Matrix.trace]
    have : ∀ p₂, Matrix.diag (B_redᵀ * B_red) p₂ = ∑ p₁, (B_red p₁ p₂) ^ 2 := fun p₂ => by
      rw [Matrix.diag_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun p₁ _ => by rw [Matrix.transpose_apply]; ring
    simp_rw [this]; exact Finset.sum_comm
  change ∑ p₁, ∑ p₂, (B_red p₁ p₂) ^ 2 = S2max - Vm
  rw [hf1]
  have hf2 : (B_redᵀ * B_red).trace =
      (Aᵀ * A).trace - (1 / (m : ℝ)) * (Aᵀ * J * A).trace -
      (1 / (m : ℝ)) * (Aᵀ * A * J).trace + (1 / (m : ℝ) ^ 2) * (Aᵀ * J * A * J).trace := by
    have h1 : B_redᵀ * B_red = Qᵀ * Aᵀ * (Q * Qᵀ) * A * Q := by
      dsimp only [B_red]; rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
      simp only [Matrix.mul_assoc]
    rw [h1, Matrix.trace_mul_cycle]
    have h2 : (Q * Qᵀ) * Aᵀ * (Q * Qᵀ) * A =
        (1 - (1 / (m : ℝ)) • J) * Aᵀ * (1 - (1 / (m : ℝ)) • J) * A := by rw [hQQT]
    have h3 : Q * (Qᵀ * Aᵀ * (Q * Qᵀ)) * A = (Q * Qᵀ) * Aᵀ * (Q * Qᵀ) * A := by simp only [Matrix.mul_assoc]
    rw [h3, h2]
    have hexp : (1 - (1 / (m : ℝ)) • J) * Aᵀ * (1 - (1 / (m : ℝ)) • J) * A =
        Aᵀ * A - (1 / (m : ℝ)) • (Aᵀ * J * A) - (1 / (m : ℝ)) • (J * Aᵀ * A) +
        (1 / (m : ℝ) ^ 2) • (J * Aᵀ * J * A) := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
        Matrix.smul_mul, Matrix.mul_smul, smul_sub, smul_smul, Matrix.mul_assoc]
      have hsq : (1 / (m : ℝ)) * (1 / (m : ℝ)) = 1 / (m : ℝ) ^ 2 := by ring
      rw [hsq]; abel
    rw [hexp, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub,
      Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    have hc1 : (J * Aᵀ * A).trace = (Aᵀ * A * J).trace := by
      rw [Matrix.mul_assoc J Aᵀ A, Matrix.trace_mul_comm J (Aᵀ * A)]
    have hc2 : (J * Aᵀ * J * A).trace = (Aᵀ * J * A * J).trace := by
      rw [Matrix.mul_assoc J Aᵀ J, Matrix.mul_assoc J (Aᵀ * J) A, Matrix.trace_mul_comm J (Aᵀ * J * A)]
    rw [hc1, hc2]
  have htrAA : (Aᵀ * A).trace = (m : ℝ) * rbar := by
    rw [Matrix.trace]
    have h1 : ∀ j, Matrix.diag (Aᵀ * A) j = ∑ i, A i j := fun j => by
      rw [Matrix.diag_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ => by
        rw [Matrix.transpose_apply]; rcases hA01 i j with h | h <;> simp [h]
    simp_rw [h1]; exact hsum_in
  have htrAJA : (Aᵀ * J * A).trace = (m : ℝ) * Vm + (m : ℝ) * rbar ^ 2 := by
    rw [Matrix.trace]
    have h1 : ∀ j, Matrix.diag (Aᵀ * J * A) j = (dIn j) ^ 2 := fun j => by
      rw [Matrix.diag_apply, Matrix.mul_apply]
      have h2 : ∀ k, (Aᵀ * J) j k = dIn j := fun k => by rw [Matrix.mul_apply]; simp [J, Matrix.transpose_apply, dIn]
      simp_rw [h2, ← Finset.mul_sum]; dsimp only [dIn]; ring
    simp_rw [h1]; exact hsum_in2
  have htrAAJ : (Aᵀ * A * J).trace = (m : ℝ) * Vp + (m : ℝ) * rbar ^ 2 := by
    have hcyc : (Aᵀ * A * J).trace = (A * J * Aᵀ).trace := by
      rw [Matrix.mul_assoc, Matrix.trace_mul_comm Aᵀ (A * J)]
    rw [hcyc, Matrix.trace]
    have h1 : ∀ i, Matrix.diag (A * J * Aᵀ) i = (dOut i) ^ 2 := fun i => by
      rw [Matrix.diag_apply, Matrix.mul_apply]
      have h2 : ∀ k, (A * J) i k = dOut i := fun k => by rw [Matrix.mul_apply]; simp [J, dOut]
      simp_rw [h2, ← Finset.mul_sum]
      have h3 : ∑ k, Aᵀ k i = dOut i := by simp [Matrix.transpose_apply, dOut]
      rw [h3]; ring
    simp_rw [h1]; exact hsum_out2
  have htrAJAJ : (Aᵀ * J * A * J).trace = (m : ℝ) ^ 2 * rbar ^ 2 := by
    rw [Matrix.trace]
    have h1 : ∀ j, Matrix.diag (Aᵀ * J * A * J) j = dIn j * ((m : ℝ) * rbar) := fun j => by
      rw [Matrix.diag_apply, Matrix.mul_apply]
      have h2 : ∀ k, (Aᵀ * J * A) j k = dIn j * dIn k := fun k => by
        rw [Matrix.mul_apply]
        have h3 : ∀ l, (Aᵀ * J) j l = dIn j := fun l => by rw [Matrix.mul_apply]; simp [J, Matrix.transpose_apply, dIn]
        simp_rw [h3, ← Finset.mul_sum]; rfl
      simp_rw [h2, J, Matrix.of_apply, mul_one, ← Finset.mul_sum, hsum_in]
    simp_rw [h1, ← Finset.sum_mul, hsum_in]; ring
  rw [hf2, htrAA, htrAJA, htrAAJ, htrAJAJ]; dsimp only [S2max]; field_simp [hm_pos.ne']; ring

private lemma irregular_Bred_cube_trace_lb {m : ℕ} (hm4 : 4 ≤ m)
    (A : Matrix (Fin m) (Fin m) ℝ)
    (hA01 : ∀ i j : Fin m, A i j = 0 ∨ A i j = 1)
    (htrA3 : (A ^ 3).trace = 0)
    (Q : Matrix (Fin m) (Fin (m - 1)) ℝ)
    (hQQT : Q * Qᵀ = 1 - (1 / (m : ℝ)) • (Matrix.of fun _ _ : Fin m => (1 : ℝ)))
    (M : ℝ)
    (hM_ge :
      let dOut : Fin m → ℝ := fun i => ∑ j : Fin m, A i j
      let rbar : ℝ := (∑ i : Fin m, dOut i) / (m : ℝ)
      let Vp : ℝ := (∑ i : Fin m, (dOut i - rbar) ^ 2) / (m : ℝ)
      let S2max : ℝ := (m : ℝ) * rbar - rbar ^ 2 - Vp
      rbar + Real.sqrt S2max ≤ M) :
    let dOut : Fin m → ℝ := fun i => ∑ j : Fin m, A i j
    let dIn : Fin m → ℝ := fun j => ∑ i : Fin m, A i j
    let rbar : ℝ := (∑ i : Fin m, dOut i) / (m : ℝ)
    let Vp : ℝ := (∑ i : Fin m, (dOut i - rbar) ^ 2) / (m : ℝ)
    let Vm : ℝ := (∑ j : Fin m, (dIn j - rbar) ^ 2) / (m : ℝ)
    rbar ^ 3 - 3 * M * Real.sqrt Vp * Real.sqrt Vm ≤ |((Qᵀ * A * Q) ^ 3).trace| := by
  dsimp only at hM_ge ⊢
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    have : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm4
    linarith
  set dOut : Fin m → ℝ := fun i => ∑ j : Fin m, A i j
  set dIn : Fin m → ℝ := fun j => ∑ i : Fin m, A i j
  set rbar : ℝ := (∑ i : Fin m, dOut i) / (m : ℝ)
  set Vp : ℝ := (∑ i : Fin m, (dOut i - rbar) ^ 2) / (m : ℝ)
  set Vm : ℝ := (∑ j : Fin m, (dIn j - rbar) ^ 2) / (m : ℝ)
  set S2max : ℝ := (m : ℝ) * rbar - rbar ^ 2 - Vp
  have hrbar_nn : 0 ≤ rbar := by
    refine div_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_) hm_pos.le
    rcases hA01 i j with h | h <;> linarith
  have hVp_nn : 0 ≤ Vp := div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hm_pos.le
  have hVm_nn : 0 ≤ Vm := div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hm_pos.le
  have hsum_out : ∑ i : Fin m, dOut i = (m : ℝ) * rbar := by
    dsimp only [rbar]; exact (mul_div_cancel₀ _ hm_pos.ne').symm
  have hsum_in : ∑ j : Fin m, dIn j = (m : ℝ) * rbar := by
    have : ∑ j : Fin m, dIn j = ∑ i : Fin m, dOut i := Finset.sum_comm
    rw [this, hsum_out]
  have hsum_out2 : ∑ i : Fin m, (dOut i) ^ 2 = (m : ℝ) * Vp + (m : ℝ) * rbar ^ 2 := by
    have h1 : ∑ i : Fin m, (dOut i - rbar) ^ 2 = (m : ℝ) * Vp := by
      dsimp only [Vp]; exact (mul_div_cancel₀ _ hm_pos.ne').symm
    have ht : ∀ i, (dOut i - rbar) ^ 2 = (dOut i) ^ 2 - 2 * rbar * dOut i + rbar ^ 2 := fun _ => by ring
    simp_rw [ht, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsum_out] at h1
    linarith
  have hsum_in2 : ∑ j : Fin m, (dIn j) ^ 2 = (m : ℝ) * Vm + (m : ℝ) * rbar ^ 2 := by
    have h1 : ∑ j : Fin m, (dIn j - rbar) ^ 2 = (m : ℝ) * Vm := by
      dsimp only [Vm]; exact (mul_div_cancel₀ _ hm_pos.ne').symm
    have ht : ∀ j, (dIn j - rbar) ^ 2 = (dIn j) ^ 2 - 2 * rbar * dIn j + rbar ^ 2 := fun _ => by ring
    simp_rw [ht, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsum_in] at h1
    linarith
  let J : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun _ _ => (1 : ℝ)
  let B_red : Matrix (Fin (m - 1)) (Fin (m - 1)) ℝ := Qᵀ * A * Q
  have hBred_frob : ∑ p₁ : Fin (m - 1), ∑ p₂ : Fin (m - 1), (B_red p₁ p₂) ^ 2 = S2max - Vm :=
    irregular_Bred_frob_eq hm4 A hA01 Q hQQT
  have hS2_nn : 0 ≤ S2max - Vm := by
    rw [← hBred_frob]; exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hS2max_nn : 0 ≤ S2max := by linarith
  let fp : Fin (m - 1) → ℝ := fun p => ∑ i : Fin m, Q i p * dOut i
  let fm : Fin (m - 1) → ℝ := fun p => ∑ j : Fin m, Q j p * dIn j
  have hfp_sq : ∑ p : Fin (m - 1), (fp p) ^ 2 = (m : ℝ) * Vp := by
    have h1 : ∑ p : Fin (m - 1), (fp p) ^ 2 = dotProduct dOut ((Q * Qᵀ) *ᵥ dOut) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
      simp only [dotProduct, Matrix.vecMul, Matrix.mulVec, fp]
      refine Finset.sum_congr rfl fun p _ => ?_
      have h1' : ∑ i, dOut i * Q i p = ∑ i, Q i p * dOut i := Finset.sum_congr rfl fun i _ => mul_comm _ _
      have h2' : ∑ i, Qᵀ p i * dOut i = ∑ i, Q i p * dOut i := rfl
      rw [h1', h2', sq]
    rw [h1, hQQT, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul]
    have hdd : dotProduct dOut dOut = ∑ i, (dOut i) ^ 2 := by
      simp only [dotProduct]; refine Finset.sum_congr rfl fun i _ => by ring
    have hdJd : dotProduct dOut (J *ᵥ dOut) = (∑ i, dOut i) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, J, Matrix.of_apply, one_mul, ← Finset.sum_mul, sq]
    rw [hdd, hdJd, hsum_out2, hsum_out]; field_simp [hm_pos.ne']; ring
  have hfm_sq : ∑ p : Fin (m - 1), (fm p) ^ 2 = (m : ℝ) * Vm := by
    have h1 : ∑ p : Fin (m - 1), (fm p) ^ 2 = dotProduct dIn ((Q * Qᵀ) *ᵥ dIn) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
      simp only [dotProduct, Matrix.vecMul, Matrix.mulVec, fm]
      refine Finset.sum_congr rfl fun p _ => ?_
      have h1' : ∑ i, dIn i * Q i p = ∑ i, Q i p * dIn i := Finset.sum_congr rfl fun i _ => mul_comm _ _
      have h2' : ∑ i, Qᵀ p i * dIn i = ∑ i, Q i p * dIn i := rfl
      rw [h1', h2', sq]
    rw [h1, hQQT, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul]
    have hdd : dotProduct dIn dIn = ∑ j, (dIn j) ^ 2 := by
      simp only [dotProduct]; refine Finset.sum_congr rfl fun j _ => by ring
    have hdJd : dotProduct dIn (J *ᵥ dIn) = (∑ j, dIn j) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, J, Matrix.of_apply, one_mul, ← Finset.sum_mul, sq]
    rw [hdd, hdJd, hsum_in2, hsum_in]; field_simp [hm_pos.ne']; ring
  have htr_id : (B_red ^ 3).trace =
      -(rbar ^ 3 + (3 / (m : ℝ)) * rbar * (∑ p, fm p * fp p) +
        (3 / (m : ℝ)) * ∑ p₁, ∑ p₂, fm p₁ * B_red p₁ p₂ * fp p₂) := by
    let R : Matrix (Fin m) (Fin m) ℝ := (1 / (m : ℝ)) • J
    let Pm : Matrix (Fin m) (Fin m) ℝ := Q * Qᵀ
    have hRP : R + Pm = 1 := by dsimp only [R, Pm]; rw [hQQT]; abel
    have hRR : R * R = R := by
      ext i j; simp only [R, Matrix.smul_apply, smul_eq_mul,
        Matrix.mul_apply, J, Matrix.of_apply, mul_one, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      field_simp [hm_pos.ne']
    have hRAR : R * A * R = rbar • R := by
      ext i j; simp only [R, Matrix.smul_apply, smul_eq_mul,
        Matrix.mul_apply, J, Matrix.of_apply, mul_one]
      have h1 : ∑ x : Fin m, (∑ l : Fin m, 1 / (m : ℝ) * A l x) * (1 / (m : ℝ)) =
          (1 / (m : ℝ)) * (∑ x : Fin m, ∑ l : Fin m, A l x) * (1 / (m : ℝ)) := by
        simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul, ← Finset.mul_sum]
      have h2 : ∑ x : Fin m, ∑ l : Fin m, A l x = (m : ℝ) * rbar := hsum_in
      have h3 : (1 / (m : ℝ)) * ((m : ℝ) * rbar) = rbar := by
        rw [← mul_assoc, one_div_mul_cancel hm_pos.ne', one_mul]
      rw [h1, h2, h3]
    have htrR : R.trace = 1 := by
      simp only [Matrix.trace, Matrix.diag_apply, R, Matrix.smul_apply, smul_eq_mul, J,
        Matrix.of_apply, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hm_pos.ne']
    have hQARQ : ∀ p₁ p₂ : Fin (m - 1), (Qᵀ * A * R * A * Q) p₁ p₂ = (1 / (m : ℝ)) * (fp p₁ * fm p₂) := by
      intro p₁ p₂
      have h1 : Qᵀ * A * R * A * Q = (1 / (m : ℝ)) • ((Qᵀ * A * J) * (A * Q)) := by
        dsimp only [R]; simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      rw [h1, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
      congr 1
      have hL : ∀ k : Fin m, (Qᵀ * A * J) p₁ k = fp p₁ := fun k => by
        rw [Matrix.mul_apply]
        have : ∀ i : Fin m, (Qᵀ * A) p₁ i * J i k = ∑ l, Q l p₁ * A l i := fun i => by
          rw [Matrix.mul_apply]; simp [J, Matrix.transpose_apply]
        simp_rw [this]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => by rw [← Finset.mul_sum]
      simp_rw [hL, ← Finset.mul_sum]
      congr 1
      have hR : ∑ k : Fin m, (A * Q) k p₂ = fm p₂ := by
        simp_rw [Matrix.mul_apply]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => by
          dsimp only [dIn]; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => mul_comm _ _
      exact hR
    have htr_RRR : (R * A * R * A * R * A).trace = rbar ^ 3 := by
      have h1 : R * A * R * A * R * A = (R * A * R) * A * R * A := by simp only [Matrix.mul_assoc]
      rw [h1, hRAR, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
      have h2 : R * A * R * A = (R * A * R) * A := rfl
      rw [h2, hRAR, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
      have h3 : (R * A).trace = (R * A * R).trace := by
        calc (R * A).trace = (R * R * A).trace := by rw [hRR]
          _ = (R * (R * A)).trace := by rw [Matrix.mul_assoc]
          _ = ((R * A) * R).trace := Matrix.trace_mul_comm R (R * A)
      rw [h3, hRAR, Matrix.trace_smul, smul_eq_mul, htrR]; ring
    have htr_RRP : (R * A * R * A * Pm * A).trace = (1 / (m : ℝ)) * rbar * ∑ p, fm p * fp p := by
      have h1 : R * A * R * A * Pm * A = (R * A * R) * A * Pm * A := by simp only [Matrix.mul_assoc]
      rw [h1, hRAR, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
      have h2 : (R * A * Pm * A).trace = (Qᵀ * A * R * A * Q).trace := by
        dsimp only [Pm]
        calc (R * A * (Q * Qᵀ) * A).trace = ((R * A * Q) * (Qᵀ * A)).trace := by simp only [Matrix.mul_assoc]
          _ = ((Qᵀ * A) * (R * A * Q)).trace := Matrix.trace_mul_comm _ _
          _ = (Qᵀ * A * R * A * Q).trace := by simp only [Matrix.mul_assoc]
      rw [h2, Matrix.trace]
      have ht : ∀ p, Matrix.diag (Qᵀ * A * R * A * Q) p = (1 / (m : ℝ)) * (fm p * fp p) := fun p => by
        rw [Matrix.diag_apply, hQARQ p p]; ring
      simp_rw [ht, ← Finset.mul_sum]; ring
    have htr_RPP : (R * A * Pm * A * Pm * A).trace = (1 / (m : ℝ)) * ∑ p₁, ∑ p₂, fm p₁ * B_red p₁ p₂ * fp p₂ := by
      have h2 : (R * A * Pm * A * Pm * A).trace = (Qᵀ * A * R * A * Q * B_red).trace := by
        dsimp only [Pm, B_red]
        calc (R * A * (Q * Qᵀ) * A * (Q * Qᵀ) * A).trace
            = ((R * A * Q * (Qᵀ * A * Q)) * (Qᵀ * A)).trace := by simp only [Matrix.mul_assoc]
          _ = ((Qᵀ * A) * (R * A * Q * (Qᵀ * A * Q))).trace := Matrix.trace_mul_comm _ _
          _ = (Qᵀ * A * R * A * Q * (Qᵀ * A * Q)).trace := by simp only [Matrix.mul_assoc]
      rw [h2, Matrix.trace]
      have ht : ∀ p₂, Matrix.diag (Qᵀ * A * R * A * Q * B_red) p₂ =
          (1 / (m : ℝ)) * ∑ p₁, fm p₁ * B_red p₁ p₂ * fp p₂ := fun p₂ => by
        rw [Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p₁ _ => by rw [hQARQ p₂ p₁]; ring
      simp_rw [ht]; rw [← Finset.mul_sum, Finset.sum_comm]
    have htr_PPP : (Pm * A * Pm * A * Pm * A).trace = (B_red ^ 3).trace := by
      dsimp only [Pm, B_red]
      have h3 : (Qᵀ * A * Q) ^ 3 = (Qᵀ * A * Q) * (Qᵀ * A * Q) * (Qᵀ * A * Q) := by rw [pow_succ, pow_succ, pow_one]
      rw [h3]
      calc (Q * Qᵀ * A * (Q * Qᵀ) * A * (Q * Qᵀ) * A).trace
          = (Q * (Qᵀ * A * Q * (Qᵀ * A * Q) * Qᵀ * A)).trace := by simp only [Matrix.mul_assoc]
        _ = (Qᵀ * A * Q * (Qᵀ * A * Q) * Qᵀ * A * Q).trace := Matrix.trace_mul_comm Q _
        _ = (Qᵀ * A * Q * (Qᵀ * A * Q) * (Qᵀ * A * Q)).trace := by simp only [Matrix.mul_assoc]
    have hexp : A ^ 3 =
        R * A * R * A * R * A + R * A * R * A * Pm * A + R * A * Pm * A * R * A + Pm * A * R * A * R * A +
        R * A * Pm * A * Pm * A + Pm * A * R * A * Pm * A + Pm * A * Pm * A * R * A + Pm * A * Pm * A * Pm * A := by
      have hA_eq : A = R * A + Pm * A := by rw [← Matrix.add_mul, hRP, Matrix.one_mul]
      calc A ^ 3 = A * A * A := by rw [pow_succ, pow_succ, pow_one]
        _ = (R * A + Pm * A) * (R * A + Pm * A) * (R * A + Pm * A) := by conv_lhs => rw [hA_eq]
        _ = _ := by
          simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
          abel
    have hc1 : (R * A * Pm * A * R * A).trace = (R * A * R * A * Pm * A).trace := by
      calc (R * A * Pm * A * R * A).trace = ((R * A * Pm * A) * (R * A)).trace := by simp only [Matrix.mul_assoc]
        _ = ((R * A) * (R * A * Pm * A)).trace := Matrix.trace_mul_comm _ _
        _ = (R * A * R * A * Pm * A).trace := by simp only [Matrix.mul_assoc]
    have hc2 : (Pm * A * R * A * R * A).trace = (R * A * R * A * Pm * A).trace := by
      calc (Pm * A * R * A * R * A).trace = ((Pm * A) * (R * A * R * A)).trace := by simp only [Matrix.mul_assoc]
        _ = ((R * A * R * A) * (Pm * A)).trace := Matrix.trace_mul_comm _ _
        _ = (R * A * R * A * Pm * A).trace := by simp only [Matrix.mul_assoc]
    have hc3 : (Pm * A * R * A * Pm * A).trace = (R * A * Pm * A * Pm * A).trace := by
      calc (Pm * A * R * A * Pm * A).trace = ((Pm * A) * (R * A * Pm * A)).trace := by simp only [Matrix.mul_assoc]
        _ = ((R * A * Pm * A) * (Pm * A)).trace := Matrix.trace_mul_comm _ _
        _ = (R * A * Pm * A * Pm * A).trace := by simp only [Matrix.mul_assoc]
    have hc4 : (Pm * A * Pm * A * R * A).trace = (R * A * Pm * A * Pm * A).trace := by
      calc (Pm * A * Pm * A * R * A).trace = ((Pm * A * Pm * A) * (R * A)).trace := by simp only [Matrix.mul_assoc]
        _ = ((R * A) * (Pm * A * Pm * A)).trace := Matrix.trace_mul_comm _ _
        _ = (R * A * Pm * A * Pm * A).trace := by simp only [Matrix.mul_assoc]
    rw [hexp] at htrA3
    simp only [Matrix.trace_add] at htrA3
    rw [hc1, hc2, hc3, hc4, htr_RRR, htr_RRP, htr_RPP, htr_PPP] at htrA3
    have hcomb :
        rbar ^ 3 + 1 / (m : ℝ) * rbar * ∑ p, fm p * fp p +
            1 / (m : ℝ) * rbar * ∑ p, fm p * fp p + 1 / (m : ℝ) * rbar * ∑ p, fm p * fp p +
          1 / (m : ℝ) * ∑ p₁, ∑ p₂, fm p₁ * B_red p₁ p₂ * fp p₂ +
          1 / (m : ℝ) * ∑ p₁, ∑ p₂, fm p₁ * B_red p₁ p₂ * fp p₂ +
          1 / (m : ℝ) * ∑ p₁, ∑ p₂, fm p₁ * B_red p₁ p₂ * fp p₂ + (B_red ^ 3).trace =
        rbar ^ 3 + 3 / (m : ℝ) * rbar * ∑ p, fm p * fp p +
          3 / (m : ℝ) * ∑ p₁, ∑ p₂, fm p₁ * B_red p₁ p₂ * fp p₂ + (B_red ^ 3).trace := by ring
    linarith only [htrA3, hcomb]
  have hcs1 : |∑ p : Fin (m - 1), fm p * fp p| ≤ (m : ℝ) * (Real.sqrt Vp * Real.sqrt Vm) := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (m - 1))) fm fp
    rw [hfm_sq, hfp_sq] at h1
    have hsq : (∑ p, fm p * fp p) ^ 2 ≤ ((m : ℝ) * (Real.sqrt Vp * Real.sqrt Vm)) ^ 2 := by
      have hr : ((m : ℝ) * (Real.sqrt Vp * Real.sqrt Vm)) ^ 2 = ((m : ℝ) * Vm) * ((m : ℝ) * Vp) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hVp_nn, Real.sq_sqrt hVm_nn]; ring
      linarith
    exact abs_le_of_sq_le_sq hsq (by positivity)
  have hcs2 : |∑ p₁ : Fin (m - 1), ∑ p₂ : Fin (m - 1), fm p₁ * B_red p₁ p₂ * fp p₂| ≤
      (m : ℝ) * (Real.sqrt S2max * (Real.sqrt Vp * Real.sqrt Vm)) := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (m - 1) × Fin (m - 1)))
      (fun p => B_red p.1 p.2) (fun p => fm p.1 * fp p.2)
    have hl : ∑ p : Fin (m - 1) × Fin (m - 1), B_red p.1 p.2 * (fm p.1 * fp p.2) =
        ∑ p₁, ∑ p₂, fm p₁ * B_red p₁ p₂ * fp p₂ := by
      rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun p₂ _ => by ring
    have hr1 : ∑ p : Fin (m - 1) × Fin (m - 1), (B_red p.1 p.2) ^ 2 = S2max - Vm := by
      rw [Fintype.sum_prod_type]; exact hBred_frob
    have hr2 : ∑ p : Fin (m - 1) × Fin (m - 1), (fm p.1 * fp p.2) ^ 2 = ((m : ℝ) * Vm) * ((m : ℝ) * Vp) := by
      rw [Fintype.sum_prod_type]
      have ht : ∀ p₁, ∑ p₂, (fm p₁ * fp p₂) ^ 2 = (fm p₁) ^ 2 * ∑ p₂, (fp p₂) ^ 2 := fun p₁ => by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p₂ _ => by ring
      simp_rw [ht, ← Finset.sum_mul, hfm_sq, hfp_sq]
    rw [hl, hr1, hr2] at h1
    have hsq : (∑ p₁, ∑ p₂, fm p₁ * B_red p₁ p₂ * fp p₂) ^ 2 ≤
        ((m : ℝ) * (Real.sqrt S2max * (Real.sqrt Vp * Real.sqrt Vm))) ^ 2 := by
      have hS2_le : S2max - Vm ≤ S2max := by linarith
      have hmul := mul_le_mul_of_nonneg_right hS2_le (by positivity : 0 ≤ ((m : ℝ) * Vm) * ((m : ℝ) * Vp))
      have hr : ((m : ℝ) * (Real.sqrt S2max * (Real.sqrt Vp * Real.sqrt Vm))) ^ 2 =
          S2max * (((m : ℝ) * Vm) * ((m : ℝ) * Vp)) := by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hS2max_nn, Real.sq_sqrt hVp_nn, Real.sq_sqrt hVm_nn]; ring
      linarith
    exact abs_le_of_sq_le_sq hsq (by positivity)
  have herr1 : (3 / (m : ℝ)) * rbar * |∑ p, fm p * fp p| ≤ 3 * rbar * (Real.sqrt Vp * Real.sqrt Vm) := by
    have hmul := mul_le_mul_of_nonneg_left hcs1 (by positivity : 0 ≤ (3 / (m : ℝ)) * rbar)
    have hrew : (3 / (m : ℝ)) * rbar * ((m : ℝ) * (Real.sqrt Vp * Real.sqrt Vm)) =
        3 * rbar * (Real.sqrt Vp * Real.sqrt Vm) := by field_simp [hm_pos.ne']
    linarith
  have herr2 : (3 / (m : ℝ)) * |∑ p₁, ∑ p₂, fm p₁ * B_red p₁ p₂ * fp p₂| ≤
      3 * Real.sqrt S2max * (Real.sqrt Vp * Real.sqrt Vm) := by
    have hmul := mul_le_mul_of_nonneg_left hcs2 (by positivity : 0 ≤ (3 / (m : ℝ)))
    have hrew : (3 / (m : ℝ)) * ((m : ℝ) * (Real.sqrt S2max * (Real.sqrt Vp * Real.sqrt Vm))) =
        3 * Real.sqrt S2max * (Real.sqrt Vp * Real.sqrt Vm) := by field_simp [hm_pos.ne']
    linarith
  have habs_le : -(B_red ^ 3).trace ≤ |(B_red ^ 3).trace| := neg_le_abs _
  have hM_mul : 3 * (rbar + Real.sqrt S2max) * (Real.sqrt Vp * Real.sqrt Vm) ≤
      3 * M * Real.sqrt Vp * Real.sqrt Vm := by
    have h1 := mul_le_mul_of_nonneg_right hM_ge (by positivity : 0 ≤ 3 * (Real.sqrt Vp * Real.sqrt Vm))
    linarith
  have h1_ge := neg_le_abs (∑ p, fm p * fp p)
  have h2_ge := neg_le_abs (∑ p₁, ∑ p₂, fm p₁ * B_red p₁ p₂ * fp p₂)
  have hm1 := mul_le_mul_of_nonneg_left h1_ge (by positivity : 0 ≤ (3 / (m : ℝ)) * rbar)
  have hm2 := mul_le_mul_of_nonneg_left h2_ge (by positivity : 0 ≤ (3 / (m : ℝ)))
  linarith only [htr_id, habs_le, herr1, herr2, hM_mul, hm1, hm2]

private lemma irregular_cubic_schur_quintic_vminus {m : ℕ} (hm4 : 4 ≤ m)
    (B_red N_red : Matrix (Fin (m - 1)) (Fin (m - 1)) ℝ)
    (hBN : B_red * N_red = 1)
    (U s K M rbar Vp Vm S2max : ℝ)
    (hU_pos : 0 < U) (hs_pos : 0 < s) (hK_pos : 0 < K)
    (hVp_nn : 0 ≤ Vp) (hVm_nn : 0 ≤ Vm)
    (hBred_frob : ∑ p₁ : Fin (m - 1), ∑ p₂ : Fin (m - 1), (B_red p₁ p₂) ^ 2 = S2max - Vm)
    (hN_lt_K : ∑ p₁ : Fin (m - 1), ∑ p₂ : Fin (m - 1), (N_red p₁ p₂) ^ 2 < K)
    (hU_sq : S2max - ((m : ℝ) - 2) ^ 2 / K ≤ U ^ 2)
    (htr3_lb : rbar ^ 3 - 3 * M * Real.sqrt Vp * Real.sqrt Vm ≤ |(B_red ^ 3).trace|) :
    let cR : ℝ := (2 * U ^ 3 + 4 * U ^ 2 * s + 6 * U * s ^ 2 + 3 * s ^ 3) / (2 * (U + s) ^ 2)
    let c1 : ℝ := -(s ^ 2 * (4 * U ^ 3 + 3 * U ^ 2 * s + 2 * U * s ^ 2 + s ^ 3)) / (2 * (U + s) ^ 2)
    let cinv : ℝ := U ^ 2 * s ^ 4 * (2 * U + s) / (2 * (U + s) ^ 2)
    rbar ^ 3 - cR * S2max - ((m : ℝ) - 1) * c1 - cinv * K - 9 * M ^ 2 * Vp / (4 * U) ≤ 0 := by
  dsimp only
  let B_redC : Matrix (Fin (m - 1)) (Fin (m - 1)) ℂ := B_red.map Complex.ofRealHom
  let N_redC : Matrix (Fin (m - 1)) (Fin (m - 1)) ℂ := N_red.map Complex.ofRealHom
  obtain ⟨Umat, Tmat, hUmat, hTmat, hUMU⟩ := ComplexSchur.exists_unitary_upperTriangular B_redC
  have hBNC : B_redC * N_redC = 1 := by
    have := congrArg (Matrix.map · Complex.ofRealHom) hBN
    simpa [B_redC, N_redC, Matrix.map_mul, Matrix.map_one] using this
  obtain ⟨hdiag_ne, hschur_inv⟩ := ComplexSchur.schur_inv_frobenius_le hUmat hTmat hUMU hBNC
  have hschur_fwd := ComplexSchur.schur_frobenius_le hUmat hUMU
  let d : Fin (m - 1) → ℂ := fun j => Tmat j j
  have hd_pos : ∀ j : Fin (m - 1), 0 < ‖d j‖ := fun j => norm_pos_iff.mpr (hdiag_ne j)
  have hd_sq : ∑ j : Fin (m - 1), ‖d j‖ ^ 2 ≤ S2max - Vm := by
    have hf : ∑ i : Fin (m - 1), ∑ j : Fin (m - 1), ‖B_redC i j‖ ^ 2 = S2max - Vm := by
      rw [← hBred_frob]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by simp [B_redC, Complex.norm_real]
    linarith
  have hd_inv : ∑ j : Fin (m - 1), (‖d j‖ ^ 2)⁻¹ < K := by
    have hf : ∑ i : Fin (m - 1), ∑ j : Fin (m - 1), ‖N_redC i j‖ ^ 2 = ∑ i, ∑ j, (N_red i j) ^ 2 :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by simp [N_redC, Complex.norm_real]
    linarith
  have hd_cube : |(B_red ^ 3).trace| ≤ ∑ j : Fin (m - 1), ‖d j‖ ^ 3 := by
    have htrC : ∑ j : Fin (m - 1), (d j) ^ 3 = ((B_red ^ 3).trace : ℂ) := by
      rw [← ComplexSchur.trace_pow_eq_sum_diag hUmat hTmat hUMU 3]
      have hpowC : ∀ n : ℕ, B_redC ^ n = (B_red ^ n).map Complex.ofRealHom := by
        intro n; induction n with
        | zero => simp [Matrix.map_one]
        | succ n ih => rw [pow_succ, pow_succ, ih, Matrix.map_mul]
      rw [hpowC 3]; simp [Matrix.trace, Matrix.diag_apply]
    calc |(B_red ^ 3).trace| = ‖((B_red ^ 3).trace : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
      _ = ‖∑ j : Fin (m - 1), (d j) ^ 3‖ := by rw [htrC]
      _ ≤ ∑ j : Fin (m - 1), ‖(d j) ^ 3‖ := norm_sum_le _ _
      _ = ∑ j : Fin (m - 1), ‖d j‖ ^ 3 := Finset.sum_congr rfl fun j _ => norm_pow _ _
  have hd_le_U : ∀ j : Fin (m - 1), ‖d j‖ ≤ U := by
    intro j
    let Rest : Finset (Fin (m - 1)) := Finset.univ.erase j
    have hRest_card : (Rest.card : ℝ) = (m : ℝ) - 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
      have : m - 1 - 1 = m - 2 := by omega
      rw [this, Nat.cast_sub (by omega : 2 ≤ m)]; push_cast; ring
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Rest (fun i => ‖d i‖) (fun i => ‖d i‖⁻¹)
    have hl : ∑ i ∈ Rest, ‖d i‖ * ‖d i‖⁻¹ = (m : ℝ) - 2 := by
      have ht : ∀ i ∈ Rest, ‖d i‖ * ‖d i‖⁻¹ = 1 := fun i _ => mul_inv_cancel₀ (hd_pos i).ne'
      rw [Finset.sum_congr rfl ht, Finset.sum_const, nsmul_eq_mul, mul_one, hRest_card]
    have hr2 : ∑ i ∈ Rest, (‖d i‖⁻¹) ^ 2 ≤ K := by
      have hrew : ∑ i ∈ Rest, (‖d i‖⁻¹) ^ 2 = ∑ i ∈ Rest, (‖d i‖ ^ 2)⁻¹ :=
        Finset.sum_congr rfl fun i _ => inv_pow _ 2
      rw [hrew]
      have hsp := Finset.add_sum_erase Finset.univ (fun i : Fin (m - 1) => (‖d i‖ ^ 2)⁻¹) (Finset.mem_univ j)
      have hposj : 0 < (‖d j‖ ^ 2)⁻¹ := inv_pos.mpr (sq_pos_of_pos (hd_pos j))
      linarith only [hsp, hposj, hd_inv]
    rw [hl] at hcs
    have hsumRest_nn : 0 ≤ ∑ i ∈ Rest, ‖d i‖ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hRest_lb : ((m : ℝ) - 2) ^ 2 / K ≤ ∑ i ∈ Rest, ‖d i‖ ^ 2 := by
      rw [div_le_iff₀ hK_pos]
      have hmul := mul_le_mul_of_nonneg_left hr2 hsumRest_nn
      linarith only [hcs, hmul]
    have hsp := Finset.add_sum_erase Finset.univ (fun i : Fin (m - 1) => ‖d i‖ ^ 2) (Finset.mem_univ j)
    have hdj_sq : ‖d j‖ ^ 2 ≤ U ^ 2 := by linarith only [hsp, hd_sq, hRest_lb, hVm_nn, hU_sq]
    exact le_of_sq_le_sq hdj_sq hU_pos.le
  set cR : ℝ := (2 * U ^ 3 + 4 * U ^ 2 * s + 6 * U * s ^ 2 + 3 * s ^ 3) / (2 * (U + s) ^ 2)
  set c1 : ℝ := -(s ^ 2 * (4 * U ^ 3 + 3 * U ^ 2 * s + 2 * U * s ^ 2 + s ^ 3)) / (2 * (U + s) ^ 2)
  set cinv : ℝ := U ^ 2 * s ^ 4 * (2 * U + s) / (2 * (U + s) ^ 2)
  have hcR_ge_U : U ≤ cR := by
    have hden : 0 < 2 * (U + s) ^ 2 := by positivity
    have hdiff : cR - U = s ^ 2 * (4 * U + 3 * s) / (2 * (U + s) ^ 2) := by
      dsimp only [cR]; field_simp [hden.ne']; ring
    have hpos : 0 ≤ s ^ 2 * (4 * U + 3 * s) / (2 * (U + s) ^ 2) := by positivity
    linarith only [hdiff, hpos]
  have hcR_pos : 0 < cR := lt_of_lt_of_le hU_pos hcR_ge_U
  have hcinv_pos : 0 < cinv := by dsimp only [cinv]; positivity
  have hpt : ∀ j : Fin (m - 1), ‖d j‖ ^ 3 ≤ cR * ‖d j‖ ^ 2 + c1 + cinv * (‖d j‖ ^ 2)⁻¹ := by
    intro j
    set x : ℝ := ‖d j‖
    have hx_pos : 0 < x := hd_pos j
    have hx_le : x ≤ U := hd_le_U j
    set b0 : ℝ := s * (2 * U + s) ^ 2 / (2 * (U + s) ^ 2)
    set c0 : ℝ := U * s ^ 2 * (2 * U + s) / (2 * (U + s) ^ 2)
    have hUs : U + s ≠ 0 := (by linarith : 0 < U + s).ne'
    have hident : cR * x ^ 2 + c1 + cinv * (x ^ 2)⁻¹ - x ^ 3 =
        (U - x) * (x - s) ^ 2 * (x ^ 2 + b0 * x + c0) / x ^ 2 := by
      dsimp only [cR, c1, cinv, b0, c0]
      field_simp [hx_pos.ne', hUs]; ring
    have hnn : 0 ≤ (U - x) * (x - s) ^ 2 * (x ^ 2 + b0 * x + c0) / x ^ 2 := by
      have h1 : 0 ≤ U - x := sub_nonneg.mpr hx_le
      have h2 : 0 ≤ x ^ 2 + b0 * x + c0 := by dsimp only [b0, c0]; positivity
      exact div_nonneg (mul_nonneg (mul_nonneg h1 (sq_nonneg _)) h2) (sq_nonneg x)
    linarith only [hident, hnn]
  have hsum_cube : ∑ j : Fin (m - 1), ‖d j‖ ^ 3 ≤ cR * (S2max - Vm) + ((m : ℝ) - 1) * c1 + cinv * K := by
    have hs1 := Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin (m - 1)))) => hpt j
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum] at hs1
    have hcard : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ m)]; simp
    rw [hcard] at hs1
    have hmul1 := mul_le_mul_of_nonneg_left hd_sq hcR_pos.le
    have hmul2 := mul_le_mul_of_nonneg_left hd_inv.le hcinv_pos.le
    linarith only [hs1, hmul1, hmul2]
  have hvminus_comp : 3 * M * Real.sqrt Vp * Real.sqrt Vm - cR * Vm ≤ 9 * M ^ 2 * Vp / (4 * U) := by
    have hsq : 0 ≤ (Real.sqrt U * Real.sqrt Vm - 3 * M * Real.sqrt Vp / (2 * Real.sqrt U)) ^ 2 := sq_nonneg _
    have hU_sq' : Real.sqrt U ^ 2 = U := Real.sq_sqrt hU_pos.le
    have hVm_sq' : Real.sqrt Vm ^ 2 = Vm := Real.sq_sqrt hVm_nn
    have hVp_sq' : Real.sqrt Vp ^ 2 = Vp := Real.sq_sqrt hVp_nn
    have hsU_pos : 0 < Real.sqrt U := Real.sqrt_pos.mpr hU_pos
    have hid : (Real.sqrt U * Real.sqrt Vm - 3 * M * Real.sqrt Vp / (2 * Real.sqrt U)) ^ 2 =
        U * Vm - 3 * M * Real.sqrt Vp * Real.sqrt Vm + 9 * M ^ 2 * Vp / (4 * U) := by
      have h1 : (Real.sqrt U * Real.sqrt Vm - 3 * M * Real.sqrt Vp / (2 * Real.sqrt U)) ^ 2 =
          (Real.sqrt U ^ 2) * (Real.sqrt Vm ^ 2) -
          3 * M * Real.sqrt Vp * Real.sqrt Vm * (Real.sqrt U / Real.sqrt U) +
          9 * M ^ 2 * (Real.sqrt Vp ^ 2) / (4 * Real.sqrt U ^ 2) := by ring
      rw [h1, hU_sq', hVm_sq', hVp_sq', div_self hsU_pos.ne', mul_one]
    have hcRU : U * Vm ≤ cR * Vm := mul_le_mul_of_nonneg_right hcR_ge_U hVm_nn
    linarith only [hsq, hid, hcRU]
  have hmain_sub : rbar ^ 3 - cR * S2max - ((m : ℝ) - 1) * c1 - cinv * K ≤
      3 * M * Real.sqrt Vp * Real.sqrt Vm - cR * Vm := by
    linarith only [htr3_lb, hd_cube, hsum_cube]
  linarith only [hmain_sub, hvminus_comp]

/-- **Universal Irregular Cubic-Schur + `V_-`-Completion Master Theorem (`q = 3`):**
    For ANY `3`-free `PurePSDCriticalCore 3 m` with `E_reg > 0`, `N := m - 1`,
    `S2max := m * r̄ - r̄² - V_+`, and any parameters `U, s, K, M > 0` satisfying:
    1. `9 * N / E_reg ≤ K`,
    2. `S2max - (N - 1)² / K ≤ U²`,
    3. `r̄ + √S2max ≤ M`,
    the exact quintic tangent + `V_-`-completion inequality forces:
    `r̄³ - c_R * S2max - N * c_1 - c_inv * K - 9 * M² * V_+ / (4 * U) ≤ 0`. -/
theorem PurePSDCriticalCore.irregular_cubic_schur_vminus_bound {m : ℕ}
    (P : PurePSDCriticalCore 3 m)
    (U s K M : ℝ) (hU_pos : 0 < U) (hs_pos : 0 < s) (hK_pos : 0 < K)
    (hE_pos :
      let _ := P.decAdj
      let dOut : Fin m → ℝ := fun i => ((outN P.adj i).card : ℝ)
      let rbar : ℝ := (∑ i : Fin m, dOut i) / (m : ℝ)
      let Vp : ℝ := (∑ i : Fin m, (dOut i - rbar) ^ 2) / (m : ℝ)
      0 < 9 * rbar ^ 2 - ((m : ℝ) - 1) ^ 2 - 9 * ((m : ℝ) - 1) * Vp)
    (hK_ge :
      let _ := P.decAdj
      let dOut : Fin m → ℝ := fun i => ((outN P.adj i).card : ℝ)
      let rbar : ℝ := (∑ i : Fin m, dOut i) / (m : ℝ)
      let Vp : ℝ := (∑ i : Fin m, (dOut i - rbar) ^ 2) / (m : ℝ)
      let Ereg : ℝ := 9 * rbar ^ 2 - ((m : ℝ) - 1) ^ 2 - 9 * ((m : ℝ) - 1) * Vp
      9 * ((m : ℝ) - 1) / Ereg ≤ K)
    (hU_sq :
      let _ := P.decAdj
      let dOut : Fin m → ℝ := fun i => ((outN P.adj i).card : ℝ)
      let rbar : ℝ := (∑ i : Fin m, dOut i) / (m : ℝ)
      let Vp : ℝ := (∑ i : Fin m, (dOut i - rbar) ^ 2) / (m : ℝ)
      let S2max : ℝ := (m : ℝ) * rbar - rbar ^ 2 - Vp
      S2max - ((m : ℝ) - 2) ^ 2 / K ≤ U ^ 2)
    (hM_ge :
      let _ := P.decAdj
      let dOut : Fin m → ℝ := fun i => ((outN P.adj i).card : ℝ)
      let rbar : ℝ := (∑ i : Fin m, dOut i) / (m : ℝ)
      let Vp : ℝ := (∑ i : Fin m, (dOut i - rbar) ^ 2) / (m : ℝ)
      let S2max : ℝ := (m : ℝ) * rbar - rbar ^ 2 - Vp
      rbar + Real.sqrt S2max ≤ M) :
    let _ := P.decAdj
    let dOut : Fin m → ℝ := fun i => ((outN P.adj i).card : ℝ)
    let rbar : ℝ := (∑ i : Fin m, dOut i) / (m : ℝ)
    let Vp : ℝ := (∑ i : Fin m, (dOut i - rbar) ^ 2) / (m : ℝ)
    let S2max : ℝ := (m : ℝ) * rbar - rbar ^ 2 - Vp
    let cR : ℝ := (2 * U ^ 3 + 4 * U ^ 2 * s + 6 * U * s ^ 2 + 3 * s ^ 3) / (2 * (U + s) ^ 2)
    let c1 : ℝ := -(s ^ 2 * (4 * U ^ 3 + 3 * U ^ 2 * s + 2 * U * s ^ 2 + s ^ 3)) / (2 * (U + s) ^ 2)
    let cinv : ℝ := U ^ 2 * s ^ 4 * (2 * U + s) / (2 * (U + s) ^ 2)
    rbar ^ 3 - cR * S2max - ((m : ℝ) - 1) * c1 - cinv * K - 9 * M ^ 2 * Vp / (4 * U) ≤ 0 := by
  let _ := P.decAdj
  dsimp only at hE_pos hK_ge hU_sq hM_ge ⊢
  have hm4 : 4 ≤ m := by have := P.hm; omega
  have hm_ge4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm4
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  let A : Matrix (Fin m) (Fin m) ℝ := Matrix.of (adjMat P.adj)
  have hA01 : ∀ i j : Fin m, A i j = 0 ∨ A i j = 1 := fun i j => by
    simp only [A, Matrix.of_apply, adjMat]; split_ifs <;> simp
  let dOut : Fin m → ℝ := fun i => ∑ j : Fin m, A i j
  let dIn : Fin m → ℝ := fun j => ∑ i : Fin m, A i j
  have hdOut_eq : ∀ i : Fin m, dOut i = ((outN P.adj i).card : ℝ) := fun i => by
    simp only [dOut, A, Matrix.of_apply]; unfold adjMat outN; rw [Finset.sum_boole]
  have hsum_dOut_eq : (∑ i : Fin m, ((outN P.adj i).card : ℝ)) = ∑ i : Fin m, dOut i :=
    Finset.sum_congr rfl fun i _ => (hdOut_eq i).symm
  have hsum_Vp_eq :
      (∑ i : Fin m, (((outN P.adj i).card : ℝ) - (∑ k : Fin m, ((outN P.adj k).card : ℝ)) / (m : ℝ)) ^ 2) =
      ∑ i : Fin m, (dOut i - (∑ k : Fin m, dOut k) / (m : ℝ)) ^ 2 :=
    Finset.sum_congr rfl fun i _ => by rw [hdOut_eq i, hsum_dOut_eq]
  rw [hsum_Vp_eq, hsum_dOut_eq] at hE_pos hK_ge hU_sq hM_ge ⊢
  set rbar : ℝ := (∑ i : Fin m, dOut i) / (m : ℝ)
  set Vp : ℝ := (∑ i : Fin m, (dOut i - rbar) ^ 2) / (m : ℝ)
  set Vm : ℝ := (∑ j : Fin m, (dIn j - rbar) ^ 2) / (m : ℝ)
  set Ereg : ℝ := 9 * rbar ^ 2 - ((m : ℝ) - 1) ^ 2 - 9 * ((m : ℝ) - 1) * Vp
  set S2max : ℝ := (m : ℝ) * rbar - rbar ^ 2 - Vp
  have hVp_nn : 0 ≤ Vp := div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hm_pos.le
  have hVm_nn : 0 ≤ Vm := div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hm_pos.le
  have hsum_out : ∑ i : Fin m, dOut i = (m : ℝ) * rbar := by
    dsimp only [rbar]; exact (mul_div_cancel₀ _ hm_pos.ne').symm
  have hsum_out2 : ∑ i : Fin m, (dOut i) ^ 2 = (m : ℝ) * Vp + (m : ℝ) * rbar ^ 2 := by
    have h1 : ∑ i : Fin m, (dOut i - rbar) ^ 2 = (m : ℝ) * Vp := by
      dsimp only [Vp]; exact (mul_div_cancel₀ _ hm_pos.ne').symm
    have ht : ∀ i, (dOut i - rbar) ^ 2 = (dOut i) ^ 2 - 2 * rbar * dOut i + rbar ^ 2 := fun _ => by ring
    simp_rw [ht, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsum_out] at h1
    linarith
  let Mq : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j =>
    9 * ((∑ k : Fin m, A k i * A k j) - dIn i * dIn j / ((m : ℝ) - 1)) +
      (1 - if i = j then (1 : ℝ) else 0)
  have hMq : Mq.IsHermitian := by
    ext i j; simp only [Matrix.conjTranspose_apply, star_trivial, Mq, Matrix.of_apply]
    have h1 : ∑ k : Fin m, A k j * A k i = ∑ k : Fin m, A k i * A k j :=
      Finset.sum_congr rfl fun k _ => mul_comm _ _
    rw [h1, mul_comm (dIn j)]; by_cases hij : i = j <;> simp [hij, eq_comm]
  have hMq_quad : ∀ y : Fin m → ℝ,
      ∑ i : Fin m, ∑ j : Fin m, y i * Mq i j * y j =
        9 * ((∑ k : Fin m, (∑ j : Fin m, A k j * y j) ^ 2) -
          (∑ k : Fin m, ∑ j : Fin m, A k j * y j) ^ 2 / ((m : ℝ) - 1)) +
        ((∑ i : Fin m, y i) ^ 2 - ∑ i : Fin m, (y i) ^ 2) := fun y => by
    have hterm : ∀ i j : Fin m, y i * Mq i j * y j =
        9 * (∑ k : Fin m, (A k i * y i) * (A k j * y j)) -
        (9 / ((m : ℝ) - 1)) * ((dIn i * y i) * (dIn j * y j)) +
        y i * y j - (if i = j then (y i) ^ 2 else 0) := fun i j => by
      simp only [Mq, Matrix.of_apply]
      have hsum : y i * (∑ k, A k i * A k j) * y j = ∑ k, (A k i * y i) * (A k j * y j) := by
        rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte]
        have : y i * (9 * ((∑ k, A k i * A k i) - dIn i * dIn i / ((m : ℝ) - 1)) + (1 - 1)) * y i =
            9 * (y i * (∑ k, A k i * A k i) * y i) -
            (9 / ((m : ℝ) - 1)) * ((dIn i * y i) * (dIn i * y i)) := by ring
        rw [this, hsum]; ring
      · simp only [hij, ↓reduceIte]
        have : y i * (9 * ((∑ k, A k i * A k j) - dIn i * dIn j / ((m : ℝ) - 1)) + (1 - 0)) * y j =
            9 * (y i * (∑ k, A k i * A k j) * y j) -
            (9 / ((m : ℝ) - 1)) * ((dIn i * y i) * (dIn j * y j)) + y i * y j := by ring
        rw [this, hsum]; ring
    simp_rw [hterm]
    have hsplit : ∑ i : Fin m, ∑ j : Fin m,
        (9 * (∑ k : Fin m, (A k i * y i) * (A k j * y j)) -
          (9 / ((m : ℝ) - 1)) * ((dIn i * y i) * (dIn j * y j)) +
          y i * y j - (if i = j then (y i) ^ 2 else 0)) =
        9 * (∑ i, ∑ j, ∑ k, (A k i * y i) * (A k j * y j)) -
        (9 / ((m : ℝ) - 1)) * (∑ i, ∑ j, (dIn i * y i) * (dIn j * y j)) +
        (∑ i, ∑ j, y i * y j) - (∑ i, ∑ j, if i = j then (y i) ^ 2 else 0) := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsplit]
    have hS1 : ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, (A k i * y i) * (A k j * y j) =
        ∑ k : Fin m, (∑ j : Fin m, A k j * y j) ^ 2 := by
      calc ∑ i, ∑ j, ∑ k, (A k i * y i) * (A k j * y j)
          = ∑ i, ∑ k, ∑ j, (A k i * y i) * (A k j * y j) := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ k, ∑ i, ∑ j, (A k i * y i) * (A k j * y j) := Finset.sum_comm
        _ = ∑ k, (∑ j, A k j * y j) ^ 2 := Finset.sum_congr rfl fun k _ => by
              rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    have hS2 : ∑ i : Fin m, ∑ j : Fin m, (dIn i * y i) * (dIn j * y j) =
        (∑ k : Fin m, ∑ j : Fin m, A k j * y j) ^ 2 := by
      have hsum : ∑ i : Fin m, dIn i * y i = ∑ k : Fin m, ∑ j : Fin m, A k j * y j := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => by dsimp [dIn]; rw [Finset.sum_mul]
      rw [← hsum, sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    have hS3 : ∑ i : Fin m, ∑ j : Fin m, y i * y j = (∑ i : Fin m, y i) ^ 2 := by
      rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    have hS4 : ∑ i : Fin m, ∑ j : Fin m, (if i = j then (y i) ^ 2 else 0) = ∑ i : Fin m, (y i) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]; simp; intro j _ hji; simp [hji.symm]; intro h; exact absurd (Finset.mem_univ i) h
    rw [hS1, hS2, hS3, hS4]; ring
  have hones_eq : ∑ i : Fin m, ∑ j : Fin m, Mq i j = -((m : ℝ) * Ereg / ((m : ℝ) - 1)) := by
    have h1 := hMq_quad (fun _ => (1 : ℝ))
    simp only [one_mul, mul_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h1
    rw [h1]
    change 9 * ((∑ k : Fin m, (dOut k) ^ 2) - (∑ k : Fin m, dOut k) ^ 2 / ((m : ℝ) - 1)) +
      ((m : ℝ) ^ 2 - (m : ℝ)) = -((m : ℝ) * Ereg / ((m : ℝ) - 1))
    rw [hsum_out2, hsum_out]; dsimp only [Ereg]; field_simp [hm1_pos.ne']; ring
  have hones_neg : ∑ i : Fin m, ∑ j : Fin m, Mq i j < 0 := by
    rw [hones_eq]
    have hpos : 0 < (m : ℝ) * Ereg / ((m : ℝ) - 1) := div_pos (mul_pos hm_pos hE_pos) hm1_pos
    linarith
  have hsub_psd : ∀ (v : Fin m) (y : Fin m → ℝ), y v = 0 →
      0 ≤ ∑ i : Fin m, ∑ j : Fin m, y i * Mq i j * y j := fun v y hyv => by
    rw [hMq_quad y]
    have hp := P.proper_submatrix_PSD v y hyv
    unfold mSubMatFormR matVec at hp; rw [Fintype.card_fin] at hp
    norm_num at hp; exact hp
  obtain ⟨Q, hQTQ, hQQT, hQ_col⟩ := EllipsoidSpectral.exists_orthonormal_compl_ones (by omega : 2 ≤ m)
  obtain ⟨hP, hP_pos, htr_le⟩ := EllipsoidSpectral.barycenter_ellipsoid_trace_bound (by omega : 3 ≤ m)
    Mq hMq hones_neg hsub_psd Q hQTQ hQQT hQ_col
  have htr_bound : ∑ k : Fin (m - 1), 1 / hP.eigenvalues k ≤ ((m : ℝ) - 1) / Ereg := by
    have heq : (m : ℝ) / (-(∑ i : Fin m, ∑ j : Fin m, Mq i j)) = ((m : ℝ) - 1) / Ereg := by
      rw [hones_eq, neg_neg]; field_simp [hm_pos.ne', hm1_pos.ne', hE_pos.ne']
    linarith
  let B_red : Matrix (Fin (m - 1)) (Fin (m - 1)) ℝ := Qᵀ * A * Q
  have hdom : ∀ y : Fin (m - 1) → ℝ,
      (∑ i, ∑ j, y i * (Qᵀ * Mq * Q) i j * y j) + (∑ i, (y i) ^ 2) ≤
        (3 : ℝ) ^ 2 * ∑ p, ((B_red *ᵥ y) p) ^ 2 := by
    intro y
    let z : Fin m → ℝ := Q *ᵥ y
    have hz_sum : ∑ i : Fin m, z i = 0 := by
      dsimp only [z, Matrix.mulVec, dotProduct]; rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun p _ => by rw [← Finset.sum_mul, hQ_col p, zero_mul]
    have hz_sq : ∑ i : Fin m, (z i) ^ 2 = ∑ p : Fin (m - 1), (y p) ^ 2 := by
      have h1 : ∑ i : Fin m, (z i) ^ 2 = dotProduct y ((Qᵀ * Q) *ᵥ y) := by
        dsimp only [z]; rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
        simp only [dotProduct]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [h1, hQTQ, Matrix.one_mulVec]; simp only [dotProduct]
      refine Finset.sum_congr rfl fun p _ => by ring
    have hPquad : ∑ i, ∑ j, y i * (Qᵀ * Mq * Q) i j * y j = ∑ i, ∑ j, z i * Mq i j * z j := by
      have hl : ∑ p₁, ∑ p₂, y p₁ * (Qᵀ * Mq * Q) p₁ p₂ * y p₂ = dotProduct y ((Qᵀ * Mq * Q) *ᵥ y) := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun p₂ _ => by ring
      have hr : ∑ i, ∑ j, z i * Mq i j * z j = dotProduct z (Mq *ᵥ z) := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [hl, hr]
      calc dotProduct y ((Qᵀ * Mq * Q) *ᵥ y)
          = dotProduct y (Qᵀ *ᵥ (Mq *ᵥ z)) := by dsimp only [z]; rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = dotProduct z (Mq *ᵥ z) := by dsimp only [z]; rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    rw [hPquad, hMq_quad z, hz_sum, ← hz_sq]
    have hrhs_eq : ∑ p : Fin (m - 1), ((B_red *ᵥ y) p) ^ 2 =
        (∑ k : Fin m, (∑ j : Fin m, A k j * z j) ^ 2) -
          (∑ k : Fin m, ∑ j : Fin m, A k j * z j) ^ 2 / (m : ℝ) := by
      have hBy : B_red *ᵥ y = Qᵀ *ᵥ (A *ᵥ z) := by
        dsimp only [B_red, z]; rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      rw [hBy]; set v : Fin m → ℝ := A *ᵥ z
      have h1 : ∑ p : Fin (m - 1), ((Qᵀ *ᵥ v) p) ^ 2 = dotProduct v ((Q * Qᵀ) *ᵥ v) := by
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
        simp only [dotProduct, Matrix.vecMul, Matrix.mulVec]
        refine Finset.sum_congr rfl fun p _ => ?_
        have h1' : ∑ i, v i * Q i p = ∑ i, Qᵀ p i * v i := Finset.sum_congr rfl fun i _ => mul_comm _ _
        rw [h1', sq]
      rw [h1, hQQT, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul]
      have hvv : dotProduct v v = ∑ k, (v k) ^ 2 := by
        simp only [dotProduct]; refine Finset.sum_congr rfl fun k _ => by ring
      have hvJv : dotProduct v ((Matrix.of fun _ _ : Fin m => (1 : ℝ)) *ᵥ v) = (∑ k, v k) ^ 2 := by
        simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, one_mul, ← Finset.sum_mul, sq]
      rw [hvv, hvJv]; dsimp only [v, Matrix.mulVec, dotProduct]; ring
    rw [hrhs_eq]
    have hdiv_le : (∑ k : Fin m, ∑ j : Fin m, A k j * z j) ^ 2 / (m : ℝ) ≤
        (∑ k : Fin m, ∑ j : Fin m, A k j * z j) ^ 2 / ((m : ℝ) - 1) :=
      div_le_div_of_nonneg_left (sq_nonneg _) hm1_pos (by linarith)
    linarith only [hdiv_le]
  obtain ⟨N_red, hBN, hN_frob⟩ :=
    EllipsoidSpectral.Bred_inv_frob_le_of_Pperp_dom (Qᵀ * Mq * Q) hP hP_pos (3 : ℝ) (by norm_num) B_red hdom
  have hN_lt_K : ∑ p₁, ∑ p₂, (N_red p₁ p₂) ^ 2 < K := by
    have huniv_ne : (Finset.univ : Finset (Fin (m - 1))).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    have hlt : ∑ k : Fin (m - 1), 1 / (hP.eigenvalues k + 1) < ∑ k : Fin (m - 1), 1 / hP.eigenvalues k :=
      Finset.sum_lt_sum_of_nonempty huniv_ne fun k _ => one_div_lt_one_div_of_lt (hP_pos k) (by linarith)
    have h1 : (1 / (3 : ℝ) ^ 2) * ∑ p₁, ∑ p₂, (N_red p₁ p₂) ^ 2 < ((m : ℝ) - 1) / Ereg := by linarith
    have h2 : ∑ p₁, ∑ p₂, (N_red p₁ p₂) ^ 2 < 9 * ((m : ℝ) - 1) / Ereg := by rw [mul_div_assoc]; linarith
    linarith
  have htrA3 : (A ^ 3).trace = 0 := isQFree_trace_pow_eq_zero P.hfree (by decide) (by decide)
  have hBred_frob : ∑ p₁ : Fin (m - 1), ∑ p₂ : Fin (m - 1), (B_red p₁ p₂) ^ 2 = S2max - Vm :=
    irregular_Bred_frob_eq hm4 A hA01 Q hQQT
  have htr3_lb : rbar ^ 3 - 3 * M * Real.sqrt Vp * Real.sqrt Vm ≤ |(B_red ^ 3).trace| :=
    irregular_Bred_cube_trace_lb hm4 A hA01 htrA3 Q hQQT M hM_ge
  exact irregular_cubic_schur_quintic_vminus hm4 B_red N_red hBN U s K M rbar Vp Vm S2max
    hU_pos hs_pos hK_pos hVp_nn hVm_nn hBred_frob hN_lt_K hU_sq htr3_lb

/-- **Theorem E14a (COMPLETE Zero-`hIH` Closure of ALL Two-Level `{r, r + 1}` Cores at `m = 3r`, ALL `r ≥ 9`!):**
    NO `PurePSDCriticalCore 3 (3 * r)` (`r ≥ 9`) can have `d⁺(u) ∈ {r, r + 1}` for every `u`
    (arbitrary in-degrees, arbitrary weights, ZERO `hIH`!). -/
theorem PurePSDCriticalCore.no_twoLevel_outDeg_3r_of_r_ge_9 {m r : ℕ}
    (P : PurePSDCriticalCore 3 m) (hm : m = 3 * r) (hr : 9 ≤ r)
    (h2 : let _ := P.decAdj; ∀ u : Fin m, (outN P.adj u).card = r ∨ (outN P.adj u).card = r + 1) :
    False := by
  let _ := P.decAdj
  dsimp only at h2
  have hm0 : 0 < m := by omega
  have hm_eq : (m : ℝ) = 3 * (r : ℝ) := by exact_mod_cast hm
  have hr_ge9 : (9 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  let d : Fin m → ℕ := fun u => (outN P.adj u).card
  let k : ℕ := (Finset.univ.filter fun u : Fin m => d u = r + 1).card
  have hk_le_m : (k : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  obtain ⟨hsum, hVp_raw⟩ := twoLevel_outDeg_stats hm0 d h2
  set p : ℝ := (k : ℝ) / (m : ℝ)
  have hp0 : 0 ≤ p := div_nonneg hk_nn hm_pos.le
  have hp1 : p ≤ 1 := (div_le_one hm_pos).mpr hk_le_m
  set rbar : ℝ := (∑ u : Fin m, (d u : ℝ)) / (m : ℝ)
  set Vp : ℝ := (∑ u : Fin m, ((d u : ℝ) - rbar) ^ 2) / (m : ℝ)
  have hrbar_eq : rbar = (r : ℝ) + p := by dsimp [rbar, p]; rw [hsum]; dsimp only [k]; field_simp [hm_pos.ne']
  have hVp_eq : Vp = p * (1 - p) := by
    change Vp = (k : ℝ) * ((m : ℝ) - (k : ℝ)) / (m : ℝ) ^ 2 at hVp_raw
    rw [hVp_raw]; dsimp [p]; field_simp [hm_pos.ne']
  have hVp_le : Vp ≤ 1 / 4 := by rw [hVp_eq]; nlinarith only [sq_nonneg (p - 1 / 2)]
  set t : ℝ := Real.sqrt (r : ℝ)
  have ht2 : t ^ 2 = (r : ℝ) := Real.sq_sqrt hr_pos.le
  have ht_ge3 : (3 : ℝ) ≤ t := by
    have h9 : (3 : ℝ) ^ 2 ≤ (r : ℝ) := by linarith
    have := Real.sqrt_le_sqrt h9
    rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)] at this
  have hy_ge : 0 ≤ t - 3 := by linarith
  generalize hy_eq : t - 3 = y at hy_ge
  have ht_sub : t = 3 + y := by linarith
  have hr_sub : (r : ℝ) = (3 + y) ^ 2 := by rw [← ht2, ht_sub]
  set U : ℝ := (2 / 3 : ℝ) * (r : ℝ) + 3 / 2
  set s : ℝ := (4 / 5 : ℝ) * t
  set K : ℝ := 36 / 7
  set M : ℝ := (5 / 2 : ℝ) * (r : ℝ) + 1
  have hU_pos : 0 < U := by dsimp [U]; linarith
  have hs_pos : 0 < s := by dsimp [s]; linarith
  have hK_pos : 0 < K := by dsimp [K]; norm_num
  have hE_lb : (7 / 4 : ℝ) * ((m : ℝ) - 1) < 9 * rbar ^ 2 - ((m : ℝ) - 1) ^ 2 - 9 * ((m : ℝ) - 1) * Vp := by
    have hid : (9 * rbar ^ 2 - ((m : ℝ) - 1) ^ 2 - 9 * ((m : ℝ) - 1) * Vp) - (7 / 4 : ℝ) * ((m : ℝ) - 1) =
        27 * (r : ℝ) * (p - ((r : ℝ) - 1) / (6 * (r : ℝ))) ^ 2 + (9 * (r : ℝ) - 3) / (4 * (r : ℝ)) := by
      rw [hm_eq, hrbar_eq, hVp_eq]; field_simp [hr_pos.ne']; ring
    have h1 : 0 ≤ 27 * (r : ℝ) * (p - ((r : ℝ) - 1) / (6 * (r : ℝ))) ^ 2 := by positivity
    have h2 : 0 < (9 * (r : ℝ) - 3) / (4 * (r : ℝ)) := div_pos (by linarith) (by linarith)
    linarith only [hid, h1, h2]
  have hE_pos : 0 < 9 * rbar ^ 2 - ((m : ℝ) - 1) ^ 2 - 9 * ((m : ℝ) - 1) * Vp := by
    have : 0 < (7 / 4 : ℝ) * ((m : ℝ) - 1) := by linarith
    linarith only [hE_lb, this]
  have hK_ge : 9 * ((m : ℝ) - 1) / (9 * rbar ^ 2 - ((m : ℝ) - 1) ^ 2 - 9 * ((m : ℝ) - 1) * Vp) ≤ K := by
    rw [div_le_iff₀ hE_pos]; dsimp only [K]; linarith only [hE_lb]
  set S2max : ℝ := (m : ℝ) * rbar - rbar ^ 2 - Vp
  have hS2_lin : S2max = 2 * (r : ℝ) ^ 2 + ((r : ℝ) - 1) * p := by
    dsimp only [S2max]; rw [hm_eq, hrbar_eq, hVp_eq]; ring
  have hS2_le_hi : S2max ≤ 2 * (r : ℝ) ^ 2 + (r : ℝ) - 1 := by
    rw [hS2_lin]; nlinarith only [hp1, hr_ge9]
  have hU_sq : S2max - ((m : ℝ) - 2) ^ 2 / K ≤ U ^ 2 := by
    have hgap : U ^ 2 - ((2 * (r : ℝ) ^ 2 + (r : ℝ) - 1) - ((m : ℝ) - 2) ^ 2 / K) =
        (7 * y ^ 4 + 84 * y ^ 3 + 330 * y ^ 2 + 468 * y + 280) / 36 := by
      dsimp only [U, K]; rw [hm_eq, hr_sub]; ring
    have hpos : 0 < (7 * y ^ 4 + 84 * y ^ 3 + 330 * y ^ 2 + 468 * y + 280) / 36 := by positivity
    linarith only [hS2_le_hi, hgap, hpos]
  have hM_ge : rbar + Real.sqrt S2max ≤ M := by
    have hMr : 0 ≤ M - rbar := by dsimp only [M]; rw [hrbar_eq]; linarith
    have hS2_le_sq : S2max ≤ (M - rbar) ^ 2 := by
      have hMr1 : (M - ((r : ℝ) + 1)) ^ 2 ≤ (M - rbar) ^ 2 := by
        have h1 : 0 ≤ M - ((r : ℝ) + 1) := by dsimp only [M]; linarith
        have h2 : M - ((r : ℝ) + 1) ≤ M - rbar := by rw [hrbar_eq]; linarith
        nlinarith only [h1, h2]
      have hgap : (M - ((r : ℝ) + 1)) ^ 2 - (2 * (r : ℝ) ^ 2 + (r : ℝ) - 1) =
          (1 / 4 : ℝ) * y ^ 4 + 3 * y ^ 3 + (25 / 2 : ℝ) * y ^ 2 + 21 * y + 49 / 4 := by
        dsimp only [M]; rw [hr_sub]; ring
      have hpos : 0 ≤ (1 / 4 : ℝ) * y ^ 4 + 3 * y ^ 3 + (25 / 2 : ℝ) * y ^ 2 + 21 * y + 49 / 4 := by positivity
      linarith only [hS2_le_hi, hMr1, hgap, hpos]
    have hsq := Real.sqrt_le_sqrt hS2_le_sq
    rw [Real.sqrt_sq hMr] at hsq
    linarith only [hsq]
  have hbound := P.irregular_cubic_schur_vminus_bound U s K M hU_pos hs_pos hK_pos
    hE_pos hK_ge hU_sq hM_ge
  dsimp only at hbound
  set cR : ℝ := (2 * U ^ 3 + 4 * U ^ 2 * s + 6 * U * s ^ 2 + 3 * s ^ 3) / (2 * (U + s) ^ 2)
  set c1 : ℝ := -(s ^ 2 * (4 * U ^ 3 + 3 * U ^ 2 * s + 2 * U * s ^ 2 + s ^ 3)) / (2 * (U + s) ^ 2)
  set cinv : ℝ := U ^ 2 * s ^ 4 * (2 * U + s) / (2 * (U + s) ^ 2)
  have hmono_p : (r : ℝ) ^ 3 - cR * (2 * (r : ℝ) ^ 2) ≤ rbar ^ 3 - cR * S2max := by
    have hderiv_eq : 3 * (r : ℝ) ^ 2 - cR * ((r : ℝ) - 1) =
        (28000 * y ^ 8 + 739200 * y ^ 7 + 8600480 * y ^ 6 + 57542304 * y ^ 5 + 241925310 * y ^ 4 +
          653957496 * y ^ 3 + 1109199339 * y ^ 2 + 1078991442 * y + 461126034) /
        (30 * (20 * y ^ 2 + 144 * y + 297) ^ 2) := by
      dsimp only [cR, U, s]; rw [hr_sub, ht_sub]
      have hden : 20 * y ^ 2 + 144 * y + 297 ≠ 0 := by positivity
      have hden2 : (2 / 3 : ℝ) * (3 + y) ^ 2 + 3 / 2 + 4 / 5 * (3 + y) ≠ 0 := by positivity
      field_simp [hden, hden2]; ring
    have hderiv_pos : 0 ≤ 3 * (r : ℝ) ^ 2 - cR * ((r : ℝ) - 1) := by rw [hderiv_eq]; positivity
    have hid : (rbar ^ 3 - cR * S2max) - ((r : ℝ) ^ 3 - cR * (2 * (r : ℝ) ^ 2)) =
        p * ((3 * (r : ℝ) ^ 2 - cR * ((r : ℝ) - 1)) + 3 * (r : ℝ) * p + p ^ 2) := by
      rw [hrbar_eq, hS2_lin]; ring
    have hnn : 0 ≤ p * ((3 * (r : ℝ) ^ 2 - cR * ((r : ℝ) - 1)) + 3 * (r : ℝ) * p + p ^ 2) :=
      mul_nonneg hp0 (add_nonneg (add_nonneg hderiv_pos
        (mul_nonneg (mul_nonneg (by norm_num) hr_pos.le) hp0)) (sq_nonneg p))
    linarith only [hid, hnn]
  have hVp_term : 9 * M ^ 2 * Vp / (4 * U) ≤ 9 * M ^ 2 * (1 / 4 : ℝ) / (4 * U) :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hVp_le (mul_nonneg (by norm_num) (sq_nonneg M)))
      (mul_nonneg (by norm_num) hU_pos.le)
  have hmain_pos : 0 < (r : ℝ) ^ 3 - cR * (2 * (r : ℝ) ^ 2) - ((m : ℝ) - 1) * c1 -
      cinv * K - 9 * M ^ 2 * (1 / 4 : ℝ) / (4 * U) := by
    have hgap : (r : ℝ) ^ 3 - cR * (2 * (r : ℝ) ^ 2) - ((m : ℝ) - 1) * c1 -
        cinv * K - 9 * M ^ 2 * (1 / 4 : ℝ) / (4 * U) =
        (110520320 * y ^ 12 + 4067622912 * y ^ 11 + 68827198976 * y ^ 10 + 707288515584 * y ^ 9 +
         4909281090768 * y ^ 8 + 24199056258624 * y ^ 7 + 86619899367432 * y ^ 6 +
         225941229456768 * y ^ 5 + 423614802118797 * y ^ 4 + 551186795123964 * y ^ 3 +
         464063739463242 * y ^ 2 + 218788625559348 * y + 39605810881365) /
        (84000 * (4 * y ^ 2 + 24 * y + 45) * (20 * y ^ 2 + 144 * y + 297) ^ 2) := by
      dsimp only [cR, c1, cinv, U, s, K, M]; rw [hm_eq, hr_sub, ht_sub]
      have h1 : 4 * y ^ 2 + 24 * y + 45 ≠ 0 := by positivity
      have h2 : 20 * y ^ 2 + 144 * y + 297 ≠ 0 := by positivity
      have h3 : (2 / 3 : ℝ) * (3 + y) ^ 2 + 3 / 2 ≠ 0 := by positivity
      have h4 : (2 / 3 : ℝ) * (3 + y) ^ 2 + 3 / 2 + 4 / 5 * (3 + y) ≠ 0 := by positivity
      field_simp [h1, h2, h3, h4]; ring
    rw [hgap]; positivity
  change rbar ^ 3 - cR * S2max - ((m : ℝ) - 1) * c1 - cinv * K - 9 * M ^ 2 * Vp / (4 * U) ≤ 0 at hbound
  linarith only [hbound, hmono_p, hVp_term, hmain_pos]

/-- **MASTER THEOREM E14 (Zero-Exception All-`r ≥ 1`, Zero-`hIH` Closure of ALL `{r, r+1}` Cores with `m ≤ 3r`!):**
    NO `PurePSDCriticalCore 3 m` with `m ≤ 3 * r` (`r ≥ 1`) can have `d⁺(u) ∈ {r, r + 1}` for every `u`!
    Combines `CH3SmallR.ch3_of_le_eight` (`1 ≤ r ≤ 8`), Theorem E13a (`m ≤ 3r - 1`), and Theorem E14a (`m = 3r, r ≥ 9`). -/
theorem PurePSDCriticalCore.no_twoLevel_outDeg_le_3r {m r : ℕ}
    (P : PurePSDCriticalCore 3 m) (hr : 1 ≤ r) (hm : m ≤ 3 * r)
    (h2 : let _ := P.decAdj; ∀ u : Fin m, (outN P.adj u).card = r ∨ (outN P.adj u).card = r + 1) :
    False := by
  let _ := P.decAdj
  dsimp only at h2
  by_cases hr8 : r ≤ 8
  · have hm4 : 4 ≤ m := by have := P.hm; omega
    have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
    have hdeg : ∀ u : Fin m, r ≤ (outN P.adj u).card := fun u => by rcases h2 u with h | h <;> omega
    have hbig := CH3SmallR.ch3_of_le_eight P.adj P.hfree hr hr8 hdeg
    rw [Fintype.card_fin] at hbig; omega
  · by_cases hlt : m ≤ 3 * r - 1
    · exact P.no_twoLevel_outDeg_le_3r_sub_one (by omega) hlt h2
    · exact P.no_twoLevel_outDeg_3r_of_r_ge_9 (by omega) (by omega) h2

/-- **Theorem E14b (GENUINE NEW `PurePSDCriticalObstruction 3 (3r + 1)` Closure for ALL `5k ≥ 3m` (`p ≥ 3/5`), ALL `r ≥ 9`!):**
    Combines Case A (`no_twoLevel_outDeg_3r_add_one_of_ge_2r_add_one` for `k ≥ 2r + 1`) with
    Case B Cert 2 (`p ∈ [3/5, 2/3]` for `k ≤ 2r`, `r ≥ 9`) — ZERO gap at the handoff! -/
theorem PurePSDCriticalCore.no_twoLevel_outDeg_3r_add_one_of_three_fifths {m r : ℕ}
    (P : PurePSDCriticalCore 3 m) (hm : m = 3 * r + 1) (hr : 9 ≤ r)
    (h2 : let _ := P.decAdj; ∀ u : Fin m, (outN P.adj u).card = r ∨ (outN P.adj u).card = r + 1)
    (hk : let _ := P.decAdj; 3 * m ≤ 5 * (Finset.univ.filter fun u : Fin m => (outN P.adj u).card = r + 1).card) :
    False := by
  let _ := P.decAdj
  dsimp only at h2 hk
  let d : Fin m → ℕ := fun u => (outN P.adj u).card
  let k : ℕ := (Finset.univ.filter fun u : Fin m => d u = r + 1).card
  by_cases hA : 2 * r + 1 ≤ k
  · exact P.no_twoLevel_outDeg_3r_add_one_of_ge_2r_add_one hm (by omega) h2 hA
  · push Not at hA
    have hm0 : 0 < m := by omega
    have hm_eq : (m : ℝ) = 3 * (r : ℝ) + 1 := by exact_mod_cast hm
    have hr_ge9 : (9 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
    have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
    obtain ⟨hsum, hVp_raw⟩ := twoLevel_outDeg_stats hm0 d h2
    set p : ℝ := (k : ℝ) / (m : ℝ)
    have hp_lo : (3 / 5 : ℝ) ≤ p := by
      dsimp [p]; rw [div_le_div_iff₀ (by norm_num) hm_pos]
      have : (3 * m : ℝ) ≤ 5 * (k : ℝ) := by exact_mod_cast hk
      linarith
    have hp_hi : p ≤ 2 / 3 := by
      dsimp [p]; rw [div_le_div_iff₀ hm_pos (by norm_num)]
      have : (k : ℝ) ≤ 2 * (r : ℝ) := by exact_mod_cast (by omega : k ≤ 2 * r)
      linarith
    set rbar : ℝ := (∑ u : Fin m, (d u : ℝ)) / (m : ℝ)
    set Vp : ℝ := (∑ u : Fin m, ((d u : ℝ) - rbar) ^ 2) / (m : ℝ)
    have hrbar_eq : rbar = (r : ℝ) + p := by dsimp [rbar, p]; rw [hsum]; dsimp only [k]; field_simp [hm_pos.ne']
    have hVp_eq : Vp = p * (1 - p) := by
      change Vp = (k : ℝ) * ((m : ℝ) - (k : ℝ)) / (m : ℝ) ^ 2 at hVp_raw
      rw [hVp_raw]; dsimp [p]; field_simp [hm_pos.ne']
    have hVp_le : Vp ≤ 6 / 25 := by
      rw [hVp_eq]
      have : (6 / 25 : ℝ) - p * (1 - p) = (p - 3 / 5) * (p - 2 / 5) := by ring
      have h1 : 0 ≤ p - 3 / 5 := by linarith
      have h2' : 0 ≤ p - 2 / 5 := by linarith
      nlinarith only [this, h1, h2']
    set t : ℝ := Real.sqrt (r : ℝ)
    have ht2 : t ^ 2 = (r : ℝ) := Real.sq_sqrt hr_pos.le
    have ht_ge3 : (3 : ℝ) ≤ t := by
      have h9 : (3 : ℝ) ^ 2 ≤ (r : ℝ) := by linarith
      have := Real.sqrt_le_sqrt h9
      rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)] at this
    have hy_ge : 0 ≤ t - 3 := by linarith
    generalize hy_eq : t - 3 = y at hy_ge
    have ht_sub : t = 3 + y := by linarith
    have hr_sub : (r : ℝ) = (3 + y) ^ 2 := by rw [← ht2, ht_sub]
    set U : ℝ := (4 / 5 : ℝ) * (r : ℝ) + 3 / 2
    set s : ℝ := (7 / 10 : ℝ) * t
    set K : ℝ := 25 / 4
    set M : ℝ := (5 / 2 : ℝ) * (r : ℝ) + 2 / 3
    have hU_pos : 0 < U := by dsimp [U]; linarith
    have hs_pos : 0 < s := by dsimp [s]; linarith
    have hK_pos : 0 < K := by dsimp [K]; norm_num
    have hE_eq : 9 * rbar ^ 2 - ((m : ℝ) - 1) ^ 2 - 9 * ((m : ℝ) - 1) * Vp =
        9 * p * ((3 * (r : ℝ) + 1) * p - (r : ℝ)) := by
      rw [hm_eq, hrbar_eq, hVp_eq]; ring
    have hE_lb : (108 * (r : ℝ) + 81) / 25 ≤ 9 * rbar ^ 2 - ((m : ℝ) - 1) ^ 2 - 9 * ((m : ℝ) - 1) * Vp := by
      rw [hE_eq]
      have hdiff : 9 * p * ((3 * (r : ℝ) + 1) * p - (r : ℝ)) - (108 * (r : ℝ) + 81) / 25 =
          9 * (p - 3 / 5) * ((3 * (r : ℝ) + 1) * (p + 3 / 5) - (r : ℝ)) := by ring
      have h1 : 0 ≤ p - 3 / 5 := by linarith
      have h2' : 0 ≤ (3 * (r : ℝ) + 1) * (p + 3 / 5) - (r : ℝ) := by nlinarith only [hp_lo, hr_ge9]
      nlinarith only [hdiff, h1, h2']
    have hE_pos : 0 < 9 * rbar ^ 2 - ((m : ℝ) - 1) ^ 2 - 9 * ((m : ℝ) - 1) * Vp := by linarith
    have hK_ge : 9 * ((m : ℝ) - 1) / (9 * rbar ^ 2 - ((m : ℝ) - 1) ^ 2 - 9 * ((m : ℝ) - 1) * Vp) ≤ K := by
      rw [div_le_iff₀ hE_pos]; dsimp only [K]; rw [hm_eq] at hE_lb ⊢; linarith only [hE_lb, hr_ge9]
    set S2max : ℝ := (m : ℝ) * rbar - rbar ^ 2 - Vp
    have hS2_lin : S2max = 2 * (r : ℝ) ^ 2 + (r : ℝ) + (r : ℝ) * p := by
      dsimp only [S2max]; rw [hm_eq, hrbar_eq, hVp_eq]; ring
    have hS2_le_hi : S2max ≤ 2 * (r : ℝ) ^ 2 + (5 / 3 : ℝ) * (r : ℝ) := by
      rw [hS2_lin]; nlinarith only [hp_hi, hr_ge9]
    have hU_sq : S2max - ((m : ℝ) - 2) ^ 2 / K ≤ U ^ 2 := by
      have hgap : U ^ 2 - ((2 * (r : ℝ) ^ 2 + (5 / 3 : ℝ) * (r : ℝ)) - ((m : ℝ) - 2) ^ 2 / K) =
          (24 * y ^ 4 + 288 * y ^ 3 + 1228 * y ^ 2 + 2184 * y + 2055) / 300 := by
        dsimp only [U, K]; rw [hm_eq, hr_sub]; ring
      have hpos : 0 < (24 * y ^ 4 + 288 * y ^ 3 + 1228 * y ^ 2 + 2184 * y + 2055) / 300 := by positivity
      linarith only [hS2_le_hi, hgap, hpos]
    have hM_ge : rbar + Real.sqrt S2max ≤ M := by
      have hMr : 0 ≤ M - rbar := by dsimp only [M]; rw [hrbar_eq]; linarith
      have hS2_le_sq : S2max ≤ (M - rbar) ^ 2 := by
        have hMr1 : (M - ((r : ℝ) + 2 / 3)) ^ 2 ≤ (M - rbar) ^ 2 := by
          have h1 : 0 ≤ M - ((r : ℝ) + 2 / 3) := by dsimp only [M]; linarith
          have h2' : M - ((r : ℝ) + 2 / 3) ≤ M - rbar := by rw [hrbar_eq]; linarith
          nlinarith only [h1, h2']
        have hgap : (M - ((r : ℝ) + 2 / 3)) ^ 2 - (2 * (r : ℝ) ^ 2 + (5 / 3 : ℝ) * (r : ℝ)) =
            (1 / 4 : ℝ) * y ^ 4 + 3 * y ^ 3 + (71 / 6 : ℝ) * y ^ 2 + 17 * y + 21 / 4 := by
          dsimp only [M]; rw [hr_sub]; ring
        have hpos : 0 ≤ (1 / 4 : ℝ) * y ^ 4 + 3 * y ^ 3 + (71 / 6 : ℝ) * y ^ 2 + 17 * y + 21 / 4 := by positivity
        linarith only [hS2_le_hi, hMr1, hgap, hpos]
      have hsq := Real.sqrt_le_sqrt hS2_le_sq
      rw [Real.sqrt_sq hMr] at hsq
      linarith only [hsq]
    have hbound := P.irregular_cubic_schur_vminus_bound U s K M hU_pos hs_pos hK_pos
      hE_pos hK_ge hU_sq hM_ge
    dsimp only at hbound
    set cR : ℝ := (2 * U ^ 3 + 4 * U ^ 2 * s + 6 * U * s ^ 2 + 3 * s ^ 3) / (2 * (U + s) ^ 2)
    set c1 : ℝ := -(s ^ 2 * (4 * U ^ 3 + 3 * U ^ 2 * s + 2 * U * s ^ 2 + s ^ 3)) / (2 * (U + s) ^ 2)
    set cinv : ℝ := U ^ 2 * s ^ 4 * (2 * U + s) / (2 * (U + s) ^ 2)
    have hmono_p : ((r : ℝ) + 3 / 5) ^ 3 - cR * (2 * (r : ℝ) ^ 2 + (8 / 5 : ℝ) * (r : ℝ)) ≤
        rbar ^ 3 - cR * S2max := by
      have hderiv_eq : 3 * ((r : ℝ) + 3 / 5) ^ 2 - cR * (r : ℝ) =
          (14080 * y ^ 8 + 362560 * y ^ 7 + 4134780 * y ^ 6 + 27255735 * y ^ 5 + 113528727 * y ^ 4 +
            305909010 * y ^ 3 + 520741764 * y ^ 2 + 512169075 * y + 223000857) /
          (100 * (8 * y ^ 2 + 55 * y + 108) ^ 2) := by
        dsimp only [cR, U, s]; rw [hr_sub, ht_sub]
        have h1 : 8 * y ^ 2 + 55 * y + 108 ≠ 0 := by positivity
        have h2' : (4 / 5 : ℝ) * (3 + y) ^ 2 + 3 / 2 + 7 / 10 * (3 + y) ≠ 0 := by positivity
        field_simp [h1, h2']; ring
      have hderiv_pos : 0 ≤ 3 * ((r : ℝ) + 3 / 5) ^ 2 - cR * (r : ℝ) := by rw [hderiv_eq]; positivity
      have hid : (rbar ^ 3 - cR * S2max) - (((r : ℝ) + 3 / 5) ^ 3 - cR * (2 * (r : ℝ) ^ 2 + (8 / 5 : ℝ) * (r : ℝ))) =
          (p - 3 / 5) * ((3 * ((r : ℝ) + 3 / 5) ^ 2 - cR * (r : ℝ)) +
            3 * ((r : ℝ) + 3 / 5) * (p - 3 / 5) + (p - 3 / 5) ^ 2) := by
        rw [hrbar_eq, hS2_lin]; ring
      have hp_sub : 0 ≤ p - 3 / 5 := by linarith
      have hnn : 0 ≤ (p - 3 / 5) * ((3 * ((r : ℝ) + 3 / 5) ^ 2 - cR * (r : ℝ)) +
          3 * ((r : ℝ) + 3 / 5) * (p - 3 / 5) + (p - 3 / 5) ^ 2) :=
        mul_nonneg hp_sub (add_nonneg (add_nonneg hderiv_pos
          (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hp_sub)) (sq_nonneg _))
      linarith only [hid, hnn]
    have hVp_term : 9 * M ^ 2 * Vp / (4 * U) ≤ 9 * M ^ 2 * (6 / 25 : ℝ) / (4 * U) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hVp_le (mul_nonneg (by norm_num) (sq_nonneg M)))
        (mul_nonneg (by norm_num) hU_pos.le)
    have hmain_pos : 0 < ((r : ℝ) + 3 / 5) ^ 3 - cR * (2 * (r : ℝ) ^ 2 + (8 / 5 : ℝ) * (r : ℝ)) -
        ((m : ℝ) - 1) * c1 - cinv * K - 9 * M ^ 2 * (6 / 25 : ℝ) / (4 * U) := by
      have hgap : ((r : ℝ) + 3 / 5) ^ 3 - cR * (2 * (r : ℝ) ^ 2 + (8 / 5 : ℝ) * (r : ℝ)) -
          ((m : ℝ) - 1) * c1 - cinv * K - 9 * M ^ 2 * (6 / 25 : ℝ) / (4 * U) =
          (9035776 * y ^ 12 + 324768256 * y ^ 11 + 5362754048 * y ^ 10 + 53733181888 * y ^ 9 +
           363236095296 * y ^ 8 + 1741003951368 * y ^ 7 + 6045220026504 * y ^ 6 +
           15238940390415 * y ^ 5 + 27440276869743 * y ^ 4 + 33908403466806 * y ^ 3 +
           26502759261006 * y ^ 2 + 10953570594195 * y + 1375783323867) /
          (32000 * (8 * y ^ 2 + 48 * y + 87) * (8 * y ^ 2 + 55 * y + 108) ^ 2) := by
        dsimp only [cR, c1, cinv, U, s, K, M]; rw [hm_eq, hr_sub, ht_sub]
        have h1 : 8 * y ^ 2 + 48 * y + 87 ≠ 0 := by positivity
        have h2' : 8 * y ^ 2 + 55 * y + 108 ≠ 0 := by positivity
        have h3 : (4 / 5 : ℝ) * (3 + y) ^ 2 + 3 / 2 ≠ 0 := by positivity
        have h4 : (4 / 5 : ℝ) * (3 + y) ^ 2 + 3 / 2 + 7 / 10 * (3 + y) ≠ 0 := by positivity
        field_simp [h1, h2', h3, h4]; ring
      rw [hgap]; positivity
    change rbar ^ 3 - cR * S2max - ((m : ℝ) - 1) * c1 - cinv * K - 9 * M ^ 2 * Vp / (4 * U) ≤ 0 at hbound
    linarith only [hbound, hmono_p, hVp_term, hmain_pos]

theorem PurePSDCriticalObstruction.no_twoLevel_outDeg_3r_add_one_of_three_fifths {m r : ℕ}
    (P : PurePSDCriticalObstruction 3 m) (hm : m = 3 * r + 1) (hr : 9 ≤ r)
    (h2 : let _ := P.decAdj; ∀ u : Fin m, (outN P.adj u).card = r ∨ (outN P.adj u).card = r + 1)
    (hk : let _ := P.decAdj; 3 * m ≤ 5 * (Finset.univ.filter fun u : Fin m => (outN P.adj u).card = r + 1).card) :
    False :=
  P.toPurePSDCriticalCore.no_twoLevel_outDeg_3r_add_one_of_three_fifths hm hr h2 hk

/-- **Theorem E14c (GENUINE NEW `PurePSDCriticalObstruction 3 (3r + 2)` Closure for ALL `5s ≤ m` (`p ≥ 4/5`), ALL `r ≥ 10`!):**
    Direct single-shot Case B Cert 3 covering the entire range `p ∈ [4/5, 1]` for all `r ≥ 10`! -/
theorem PurePSDCriticalCore.no_twoLevel_outDeg_3r_add_two_of_four_fifths {m r : ℕ}
    (P : PurePSDCriticalCore 3 m) (hm : m = 3 * r + 2) (hr : 10 ≤ r)
    (h2 : let _ := P.decAdj; ∀ u : Fin m, (outN P.adj u).card = r ∨ (outN P.adj u).card = r + 1)
    (hs : let _ := P.decAdj; 5 * (Finset.univ.filter fun u : Fin m => (outN P.adj u).card = r).card ≤ m) :
    False := by
  let _ := P.decAdj
  dsimp only at h2 hs
  let d : Fin m → ℕ := fun u => (outN P.adj u).card
  let k : ℕ := (Finset.univ.filter fun u : Fin m => d u = r + 1).card
  let sv : ℕ := (Finset.univ.filter fun u : Fin m => d u = r).card
  change 5 * sv ≤ m at hs
  have hm0 : 0 < m := by omega
  have hm_eq : (m : ℝ) = 3 * (r : ℝ) + 2 := by exact_mod_cast hm
  have hr_ge10 : (10 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hks : k + sv = m := by
    have hdisj : Disjoint (Finset.univ.filter fun u : Fin m => d u = r + 1)
        (Finset.univ.filter fun u : Fin m => d u = r) :=
      Finset.disjoint_filter.mpr fun u _ h1 h2' => by omega
    have hunion : (Finset.univ.filter fun u : Fin m => d u = r + 1) ∪
        (Finset.univ.filter fun u : Fin m => d u = r) = Finset.univ := by
      ext u; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      rcases h2 u with h | h
      · exact Or.inr h
      · exact Or.inl h
    change (Finset.univ.filter fun u : Fin m => d u = r + 1).card +
        (Finset.univ.filter fun u : Fin m => d u = r).card = m
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  obtain ⟨hsum, hVp_raw⟩ := twoLevel_outDeg_stats hm0 d h2
  set p : ℝ := (k : ℝ) / (m : ℝ)
  have hp_lo : (4 / 5 : ℝ) ≤ p := by
    dsimp [p]; rw [div_le_div_iff₀ (by norm_num) hm_pos]
    have hnat : 4 * m ≤ 5 * k := by omega
    have : 4 * (m : ℝ) ≤ 5 * (k : ℝ) := by exact_mod_cast hnat
    linarith
  have hp_hi : p ≤ 1 := by
    dsimp [p]; rw [div_le_one hm_pos]
    have hnat : k ≤ m := by omega
    exact_mod_cast hnat
  set rbar : ℝ := (∑ u : Fin m, (d u : ℝ)) / (m : ℝ)
  set Vp : ℝ := (∑ u : Fin m, ((d u : ℝ) - rbar) ^ 2) / (m : ℝ)
  have hrbar_eq : rbar = (r : ℝ) + p := by dsimp [rbar, p]; rw [hsum]; dsimp only [k]; field_simp [hm_pos.ne']
  have hVp_eq : Vp = p * (1 - p) := by
    change Vp = (k : ℝ) * ((m : ℝ) - (k : ℝ)) / (m : ℝ) ^ 2 at hVp_raw
    rw [hVp_raw]; dsimp [p]; field_simp [hm_pos.ne']
  have hVp_le : Vp ≤ 4 / 25 := by
    rw [hVp_eq]
    have : (4 / 25 : ℝ) - p * (1 - p) = (p - 4 / 5) * (p - 1 / 5) := by ring
    have h1 : 0 ≤ p - 4 / 5 := by linarith
    have h2' : 0 ≤ p - 1 / 5 := by linarith
    nlinarith only [this, h1, h2']
  set t : ℝ := Real.sqrt (r : ℝ)
  have ht2 : t ^ 2 = (r : ℝ) := Real.sq_sqrt hr_pos.le
  have ht_ge : (31 / 10 : ℝ) ≤ t := by
    have h961 : (31 / 10 : ℝ) ^ 2 ≤ (r : ℝ) := by norm_num; linarith
    have := Real.sqrt_le_sqrt h961
    rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 31 / 10)] at this
  have hy_ge : 0 ≤ t - 31 / 10 := by linarith
  generalize hy_eq : t - 31 / 10 = y at hy_ge
  have ht_sub : t = 31 / 10 + y := by linarith
  have hr_sub : (r : ℝ) = (31 / 10 + y) ^ 2 := by rw [← ht2, ht_sub]
  set U : ℝ := (4 / 5 : ℝ) * (r : ℝ) + 2
  set s : ℝ := (7 / 10 : ℝ) * t
  set K : ℝ := 225 / 34
  set M : ℝ := (5 / 2 : ℝ) * (r : ℝ) + 2
  have hU_pos : 0 < U := by dsimp [U]; linarith
  have hs_pos : 0 < s := by dsimp [s]; linarith
  have hK_pos : 0 < K := by dsimp [K]; norm_num
  have hE_lb : (102 * (r : ℝ) + 83) / 25 ≤ 9 * rbar ^ 2 - ((m : ℝ) - 1) ^ 2 - 9 * ((m : ℝ) - 1) * Vp := by
    have hdiff : (9 * rbar ^ 2 - ((m : ℝ) - 1) ^ 2 - 9 * ((m : ℝ) - 1) * Vp) - (102 * (r : ℝ) + 83) / 25 =
        9 * (p - 4 / 5) * ((3 * (r : ℝ) + 2) * (p + 4 / 5) - (r : ℝ) - 1) := by
      rw [hm_eq, hrbar_eq, hVp_eq]; ring
    have h1 : 0 ≤ p - 4 / 5 := by linarith
    have h2' : 0 ≤ (3 * (r : ℝ) + 2) * (p + 4 / 5) - (r : ℝ) - 1 := by nlinarith only [hp_lo, hr_ge10]
    nlinarith only [hdiff, h1, h2']
  have hE_pos : 0 < 9 * rbar ^ 2 - ((m : ℝ) - 1) ^ 2 - 9 * ((m : ℝ) - 1) * Vp := by linarith
  have hK_ge : 9 * ((m : ℝ) - 1) / (9 * rbar ^ 2 - ((m : ℝ) - 1) ^ 2 - 9 * ((m : ℝ) - 1) * Vp) ≤ K := by
    rw [div_le_iff₀ hE_pos]; dsimp only [K]; rw [hm_eq] at hE_lb ⊢; linarith only [hE_lb, hr_ge10]
  set S2max : ℝ := (m : ℝ) * rbar - rbar ^ 2 - Vp
  have hS2_lin : S2max = 2 * (r : ℝ) ^ 2 + 2 * (r : ℝ) + ((r : ℝ) + 1) * p := by
    dsimp only [S2max]; rw [hm_eq, hrbar_eq, hVp_eq]; ring
  have hS2_le_hi : S2max ≤ 2 * (r : ℝ) ^ 2 + 3 * (r : ℝ) + 1 := by
    rw [hS2_lin]; nlinarith only [hp_hi, hr_ge10]
  have hU_sq : S2max - ((m : ℝ) - 2) ^ 2 / K ≤ U ^ 2 := by
    have hgap : U ^ 2 - ((2 * (r : ℝ) ^ 2 + 3 * (r : ℝ) + 1) - ((m : ℝ) - 2) ^ 2 / K) =
        (100 * y ^ 2 + 620 * y + 2461) / 500 := by
      dsimp only [U, K]; rw [hm_eq, hr_sub]; ring
    have hpos : 0 < (100 * y ^ 2 + 620 * y + 2461) / 500 := by positivity
    linarith only [hS2_le_hi, hgap, hpos]
  have hM_ge : rbar + Real.sqrt S2max ≤ M := by
    have hMr : 0 ≤ M - rbar := by dsimp only [M]; rw [hrbar_eq]; linarith
    have hS2_le_sq : S2max ≤ (M - rbar) ^ 2 := by
      have hMr1 : (M - ((r : ℝ) + 1)) ^ 2 ≤ (M - rbar) ^ 2 := by
        have h1 : 0 ≤ M - ((r : ℝ) + 1) := by dsimp only [M]; linarith
        have h2' : M - ((r : ℝ) + 1) ≤ M - rbar := by rw [hrbar_eq]; linarith
        nlinarith only [h1, h2']
      have hgap : (M - ((r : ℝ) + 1)) ^ 2 - (2 * (r : ℝ) ^ 2 + 3 * (r : ℝ) + 1) =
          (1 / 4 : ℝ) * y ^ 4 + (31 / 10 : ℝ) * y ^ 3 + (2883 / 200 : ℝ) * y ^ 2 +
          (29791 / 1000 : ℝ) * y + 923521 / 40000 := by
        dsimp only [M]; rw [hr_sub]; ring
      have hpos : 0 ≤ (1 / 4 : ℝ) * y ^ 4 + (31 / 10 : ℝ) * y ^ 3 + (2883 / 200 : ℝ) * y ^ 2 +
          (29791 / 1000 : ℝ) * y + 923521 / 40000 := by positivity
      linarith only [hS2_le_hi, hMr1, hgap, hpos]
    have hsq := Real.sqrt_le_sqrt hS2_le_sq
    rw [Real.sqrt_sq hMr] at hsq
    linarith only [hsq]
  have hbound := P.irregular_cubic_schur_vminus_bound U s K M hU_pos hs_pos hK_pos
    hE_pos hK_ge hU_sq hM_ge
  dsimp only at hbound
  set cR : ℝ := (2 * U ^ 3 + 4 * U ^ 2 * s + 6 * U * s ^ 2 + 3 * s ^ 3) / (2 * (U + s) ^ 2)
  set c1 : ℝ := -(s ^ 2 * (4 * U ^ 3 + 3 * U ^ 2 * s + 2 * U * s ^ 2 + s ^ 3)) / (2 * (U + s) ^ 2)
  set cinv : ℝ := U ^ 2 * s ^ 4 * (2 * U + s) / (2 * (U + s) ^ 2)
  have hmono_p : ((r : ℝ) + 4 / 5) ^ 3 - cR * (2 * (r : ℝ) ^ 2 + (14 / 5 : ℝ) * (r : ℝ) + 4 / 5) ≤
      rbar ^ 3 - cR * S2max := by
    have hderiv_eq : 3 * ((r : ℝ) + 4 / 5) ^ 2 - cR * ((r : ℝ) + 1) =
        (35200000000 * y ^ 8 + 934560000000 * y ^ 7 + 11023686000000 * y ^ 6 + 75358162700000 * y ^ 5 +
          326217924150000 * y ^ 4 + 914977888362000 * y ^ 3 + 1622719284929600 * y ^ 2 +
          1662754667857710 * y + 753236567683467) /
        (100000 * (400 * y ^ 2 + 2830 * y + 5929) ^ 2) := by
      dsimp only [cR, U, s]; rw [hr_sub, ht_sub]
      have h1 : 400 * y ^ 2 + 2830 * y + 5929 ≠ 0 := by positivity
      have h2' : (4 / 5 : ℝ) * (31 / 10 + y) ^ 2 + 2 + 7 / 10 * (31 / 10 + y) ≠ 0 := by positivity
      field_simp [h1, h2']; ring
    have hderiv_pos : 0 ≤ 3 * ((r : ℝ) + 4 / 5) ^ 2 - cR * ((r : ℝ) + 1) := by rw [hderiv_eq]; positivity
    have hid : (rbar ^ 3 - cR * S2max) -
          (((r : ℝ) + 4 / 5) ^ 3 - cR * (2 * (r : ℝ) ^ 2 + (14 / 5 : ℝ) * (r : ℝ) + 4 / 5)) =
        (p - 4 / 5) * ((3 * ((r : ℝ) + 4 / 5) ^ 2 - cR * ((r : ℝ) + 1)) +
          3 * ((r : ℝ) + 4 / 5) * (p - 4 / 5) + (p - 4 / 5) ^ 2) := by
      rw [hrbar_eq, hS2_lin]; ring
    have hp_sub : 0 ≤ p - 4 / 5 := by linarith
    have hnn : 0 ≤ (p - 4 / 5) * ((3 * ((r : ℝ) + 4 / 5) ^ 2 - cR * ((r : ℝ) + 1)) +
        3 * ((r : ℝ) + 4 / 5) * (p - 4 / 5) + (p - 4 / 5) ^ 2) :=
      mul_nonneg hp_sub (add_nonneg (add_nonneg hderiv_pos
        (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hp_sub)) (sq_nonneg _))
    linarith only [hid, hnn]
  have hVp_term : 9 * M ^ 2 * Vp / (4 * U) ≤ 9 * M ^ 2 * (4 / 25 : ℝ) / (4 * U) :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hVp_le (mul_nonneg (by norm_num) (sq_nonneg M)))
      (mul_nonneg (by norm_num) hU_pos.le)
  have hmain_pos : 0 < ((r : ℝ) + 4 / 5) ^ 3 - cR * (2 * (r : ℝ) ^ 2 + (14 / 5 : ℝ) * (r : ℝ) + 4 / 5) -
      ((m : ℝ) - 1) * c1 - cinv * K - 9 * M ^ 2 * (4 / 25 : ℝ) / (4 * U) := by
    have hgap : ((r : ℝ) + 4 / 5) ^ 3 - cR * (2 * (r : ℝ) ^ 2 + (14 / 5 : ℝ) * (r : ℝ) + 4 / 5) -
        ((m : ℝ) - 1) * c1 - cinv * K - 9 * M ^ 2 * (4 / 25 : ℝ) / (4 * U) =
        (130800000000000000 * y ^ 12 + 4848729000000000000 * y ^ 11 + 82718770900000000000 * y ^ 10 +
         857320192075000000000 * y ^ 9 + 5998324916022500000000 * y ^ 8 + 29750484082245500000000 * y ^ 7 +
         106750773086612230000000 * y ^ 6 + 277176348909872128000000 * y ^ 5 +
         510534835229021387000000 * y ^ 4 + 635698334399963689600000 * y ^ 3 +
         482240102960483810900000 * y ^ 2 + 169761310030628607325650 * y +
         1083920009715352019315) /
        (17000000000 * (100 * y ^ 2 + 620 * y + 1211) * (400 * y ^ 2 + 2830 * y + 5929) ^ 2) := by
      dsimp only [cR, c1, cinv, U, s, K, M]; rw [hm_eq, hr_sub, ht_sub]
      have h1 : 100 * y ^ 2 + 620 * y + 1211 ≠ 0 := by positivity
      have h2' : 400 * y ^ 2 + 2830 * y + 5929 ≠ 0 := by positivity
      have h3 : (4 / 5 : ℝ) * (31 / 10 + y) ^ 2 + 2 ≠ 0 := by positivity
      have h4 : (4 / 5 : ℝ) * (31 / 10 + y) ^ 2 + 2 + 7 / 10 * (31 / 10 + y) ≠ 0 := by positivity
      field_simp [h1, h2', h3, h4]; ring
    rw [hgap]; positivity
  change rbar ^ 3 - cR * S2max - ((m : ℝ) - 1) * c1 - cinv * K - 9 * M ^ 2 * Vp / (4 * U) ≤ 0 at hbound
  linarith only [hbound, hmono_p, hVp_term, hmain_pos]

theorem PurePSDCriticalObstruction.no_twoLevel_outDeg_3r_add_two_of_four_fifths {m r : ℕ}
    (P : PurePSDCriticalObstruction 3 m) (hm : m = 3 * r + 2) (hr : 10 ≤ r)
    (h2 : let _ := P.decAdj; ∀ u : Fin m, (outN P.adj u).card = r ∨ (outN P.adj u).card = r + 1)
    (hs : let _ := P.decAdj; 5 * (Finset.univ.filter fun u : Fin m => (outN P.adj u).card = r).card ≤ m) :
    False :=
  P.toPurePSDCriticalCore.no_twoLevel_outDeg_3r_add_two_of_four_fifths hm hr h2 hs

/-! ### Part 29E: Conjugate-Pair + `tr(A²) = 0` Eigenvalue Ceiling & Sharp Two-Level Closures
(`m = 3r + 1` down to `p ≥ 13/25 = 0.52`, `m = 3r + 2` down to `p ≥ 3/4 = 0.75`) -/

private lemma irregular_Bred_sq_trace_le {m : ℕ} (hm4 : 4 ≤ m)
    (A : Matrix (Fin m) (Fin m) ℝ)
    (hA01 : ∀ i j : Fin m, A i j = 0 ∨ A i j = 1)
    (htrA2 : (A ^ 2).trace = 0)
    (Q : Matrix (Fin m) (Fin (m - 1)) ℝ)
    (hQQT : Q * Qᵀ = 1 - (1 / (m : ℝ)) • (Matrix.of fun _ _ : Fin m => (1 : ℝ))) :
    let dOut : Fin m → ℝ := fun i => ∑ j : Fin m, A i j
    let dIn : Fin m → ℝ := fun j => ∑ i : Fin m, A i j
    let rbar : ℝ := (∑ i : Fin m, dOut i) / (m : ℝ)
    let Vp : ℝ := (∑ i : Fin m, (dOut i - rbar) ^ 2) / (m : ℝ)
    let Vm : ℝ := (∑ j : Fin m, (dIn j - rbar) ^ 2) / (m : ℝ)
    ((Qᵀ * A * Q) ^ 2).trace ≤ -rbar ^ 2 + 2 * Real.sqrt Vp * Real.sqrt Vm := by
  dsimp only
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    have : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm4
    linarith
  set dOut : Fin m → ℝ := fun i => ∑ j : Fin m, A i j
  set dIn : Fin m → ℝ := fun j => ∑ i : Fin m, A i j
  set rbar : ℝ := (∑ i : Fin m, dOut i) / (m : ℝ)
  set Vp : ℝ := (∑ i : Fin m, (dOut i - rbar) ^ 2) / (m : ℝ)
  set Vm : ℝ := (∑ j : Fin m, (dIn j - rbar) ^ 2) / (m : ℝ)
  have hVp_nn : 0 ≤ Vp := div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hm_pos.le
  have hVm_nn : 0 ≤ Vm := div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hm_pos.le
  have hsum_out : ∑ i : Fin m, dOut i = (m : ℝ) * rbar := by
    dsimp only [rbar]; exact (mul_div_cancel₀ _ hm_pos.ne').symm
  have hsum_in : ∑ j : Fin m, dIn j = (m : ℝ) * rbar := by
    have : ∑ j : Fin m, dIn j = ∑ i : Fin m, dOut i := Finset.sum_comm
    rw [this, hsum_out]
  have hsum_out2 : ∑ i : Fin m, (dOut i) ^ 2 = (m : ℝ) * Vp + (m : ℝ) * rbar ^ 2 := by
    have h1 : ∑ i : Fin m, (dOut i - rbar) ^ 2 = (m : ℝ) * Vp := by
      dsimp only [Vp]; exact (mul_div_cancel₀ _ hm_pos.ne').symm
    have ht : ∀ i, (dOut i - rbar) ^ 2 = (dOut i) ^ 2 - 2 * rbar * dOut i + rbar ^ 2 := fun _ => by ring
    simp_rw [ht, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsum_out] at h1
    linarith
  have hsum_in2 : ∑ j : Fin m, (dIn j) ^ 2 = (m : ℝ) * Vm + (m : ℝ) * rbar ^ 2 := by
    have h1 : ∑ j : Fin m, (dIn j - rbar) ^ 2 = (m : ℝ) * Vm := by
      dsimp only [Vm]; exact (mul_div_cancel₀ _ hm_pos.ne').symm
    have ht : ∀ j, (dIn j - rbar) ^ 2 = (dIn j) ^ 2 - 2 * rbar * dIn j + rbar ^ 2 := fun _ => by ring
    simp_rw [ht, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsum_in] at h1
    linarith
  let J : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun _ _ => (1 : ℝ)
  let B_red : Matrix (Fin (m - 1)) (Fin (m - 1)) ℝ := Qᵀ * A * Q
  let fp : Fin (m - 1) → ℝ := fun p => ∑ i : Fin m, Q i p * dOut i
  let fm : Fin (m - 1) → ℝ := fun p => ∑ j : Fin m, Q j p * dIn j
  have hfp_sq : ∑ p : Fin (m - 1), (fp p) ^ 2 = (m : ℝ) * Vp := by
    have h1 : ∑ p : Fin (m - 1), (fp p) ^ 2 = dotProduct dOut ((Q * Qᵀ) *ᵥ dOut) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
      simp only [dotProduct, Matrix.vecMul, Matrix.mulVec, fp]
      refine Finset.sum_congr rfl fun p _ => ?_
      have h1' : ∑ i, dOut i * Q i p = ∑ i, Q i p * dOut i := Finset.sum_congr rfl fun i _ => mul_comm _ _
      have h2' : ∑ i, Qᵀ p i * dOut i = ∑ i, Q i p * dOut i := rfl
      rw [h1', h2', sq]
    rw [h1, hQQT, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul]
    have hdd : dotProduct dOut dOut = ∑ i, (dOut i) ^ 2 := by
      simp only [dotProduct]; refine Finset.sum_congr rfl fun i _ => by ring
    have hdJd : dotProduct dOut (J *ᵥ dOut) = (∑ i, dOut i) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, J, Matrix.of_apply, one_mul, ← Finset.sum_mul, sq]
    rw [hdd, hdJd, hsum_out2, hsum_out]; field_simp [hm_pos.ne']; ring
  have hfm_sq : ∑ p : Fin (m - 1), (fm p) ^ 2 = (m : ℝ) * Vm := by
    have h1 : ∑ p : Fin (m - 1), (fm p) ^ 2 = dotProduct dIn ((Q * Qᵀ) *ᵥ dIn) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
      simp only [dotProduct, Matrix.vecMul, Matrix.mulVec, fm]
      refine Finset.sum_congr rfl fun p _ => ?_
      have h1' : ∑ i, dIn i * Q i p = ∑ i, Q i p * dIn i := Finset.sum_congr rfl fun i _ => mul_comm _ _
      have h2' : ∑ i, Qᵀ p i * dIn i = ∑ i, Q i p * dIn i := rfl
      rw [h1', h2', sq]
    rw [h1, hQQT, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul]
    have hdd : dotProduct dIn dIn = ∑ j, (dIn j) ^ 2 := by
      simp only [dotProduct]; refine Finset.sum_congr rfl fun j _ => by ring
    have hdJd : dotProduct dIn (J *ᵥ dIn) = (∑ j, dIn j) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, J, Matrix.of_apply, one_mul, ← Finset.sum_mul, sq]
    rw [hdd, hdJd, hsum_in2, hsum_in]; field_simp [hm_pos.ne']; ring
  let R : Matrix (Fin m) (Fin m) ℝ := (1 / (m : ℝ)) • J
  let Pm : Matrix (Fin m) (Fin m) ℝ := Q * Qᵀ
  have hRP : R + Pm = 1 := by dsimp only [R, Pm]; rw [hQQT]; abel
  have hRR : R * R = R := by
    ext i j; simp only [R, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_apply, J, Matrix.of_apply, mul_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp [hm_pos.ne']
  have hRAR : R * A * R = rbar • R := by
    ext i j; simp only [R, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_apply, J, Matrix.of_apply, mul_one]
    have h1 : ∑ x : Fin m, (∑ l : Fin m, 1 / (m : ℝ) * A l x) * (1 / (m : ℝ)) =
        (1 / (m : ℝ)) * (∑ x : Fin m, ∑ l : Fin m, A l x) * (1 / (m : ℝ)) := by
      simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul, ← Finset.mul_sum]
    have h2 : ∑ x : Fin m, ∑ l : Fin m, A l x = (m : ℝ) * rbar := hsum_in
    have h3 : (1 / (m : ℝ)) * ((m : ℝ) * rbar) = rbar := by
      rw [← mul_assoc, one_div_mul_cancel hm_pos.ne', one_mul]
    rw [h1, h2, h3]
  have htrR : R.trace = 1 := by
    simp only [Matrix.trace, Matrix.diag_apply, R, Matrix.smul_apply, smul_eq_mul, J,
      Matrix.of_apply, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hm_pos.ne']
  have hQARQ : ∀ p₁ p₂ : Fin (m - 1), (Qᵀ * A * R * A * Q) p₁ p₂ = (1 / (m : ℝ)) * (fp p₁ * fm p₂) := by
    intro p₁ p₂
    have h1 : Qᵀ * A * R * A * Q = (1 / (m : ℝ)) • ((Qᵀ * A * J) * (A * Q)) := by
      dsimp only [R]; simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    rw [h1, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
    congr 1
    have hL : ∀ k : Fin m, (Qᵀ * A * J) p₁ k = fp p₁ := fun k => by
      rw [Matrix.mul_apply]
      have : ∀ i : Fin m, (Qᵀ * A) p₁ i * J i k = ∑ l, Q l p₁ * A l i := fun i => by
        rw [Matrix.mul_apply]; simp [J, Matrix.transpose_apply]
      simp_rw [this]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => by rw [← Finset.mul_sum]
    simp_rw [hL, ← Finset.mul_sum]
    congr 1
    have hR : ∑ k : Fin m, (A * Q) k p₂ = fm p₂ := by
      simp_rw [Matrix.mul_apply]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => by
        dsimp only [dIn]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => mul_comm _ _
    exact hR
  have htr_RR : (R * A * R * A).trace = rbar ^ 2 := by
    have h1 : R * A * R * A = (R * A * R) * A := rfl
    rw [h1, hRAR, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    have h2 : (R * A).trace = (R * A * R).trace := by
      calc (R * A).trace = (R * R * A).trace := by rw [hRR]
        _ = (R * (R * A)).trace := by rw [Matrix.mul_assoc]
        _ = ((R * A) * R).trace := Matrix.trace_mul_comm R (R * A)
    rw [h2, hRAR, Matrix.trace_smul, smul_eq_mul, htrR]; ring
  have htr_RP : (R * A * Pm * A).trace = (1 / (m : ℝ)) * ∑ p, fm p * fp p := by
    have h2 : (R * A * Pm * A).trace = (Qᵀ * A * R * A * Q).trace := by
      dsimp only [Pm]
      calc (R * A * (Q * Qᵀ) * A).trace = ((R * A * Q) * (Qᵀ * A)).trace := by simp only [Matrix.mul_assoc]
        _ = ((Qᵀ * A) * (R * A * Q)).trace := Matrix.trace_mul_comm _ _
        _ = (Qᵀ * A * R * A * Q).trace := by simp only [Matrix.mul_assoc]
    rw [h2, Matrix.trace]
    have ht : ∀ p, Matrix.diag (Qᵀ * A * R * A * Q) p = (1 / (m : ℝ)) * (fm p * fp p) := fun p => by
      rw [Matrix.diag_apply, hQARQ p p]; ring
    simp_rw [ht, ← Finset.mul_sum]
  have htr_PR : (Pm * A * R * A).trace = (R * A * Pm * A).trace := by
    calc (Pm * A * R * A).trace = ((Pm * A) * (R * A)).trace := by simp only [Matrix.mul_assoc]
      _ = ((R * A) * (Pm * A)).trace := Matrix.trace_mul_comm _ _
      _ = (R * A * Pm * A).trace := by simp only [Matrix.mul_assoc]
  have htr_PP : (Pm * A * Pm * A).trace = (B_red ^ 2).trace := by
    dsimp only [Pm, B_red]
    rw [sq]
    calc (Q * Qᵀ * A * (Q * Qᵀ) * A).trace
        = (Q * (Qᵀ * A * Q * Qᵀ * A)).trace := by simp only [Matrix.mul_assoc]
      _ = (Qᵀ * A * Q * Qᵀ * A * Q).trace := Matrix.trace_mul_comm Q _
      _ = (Qᵀ * A * Q * (Qᵀ * A * Q)).trace := by simp only [Matrix.mul_assoc]
  have hexp : A ^ 2 = R * A * R * A + R * A * Pm * A + Pm * A * R * A + Pm * A * Pm * A := by
    have hA_eq : A = R * A + Pm * A := by rw [← Matrix.add_mul, hRP, Matrix.one_mul]
    calc A ^ 2 = A * A := sq A
      _ = (R * A + Pm * A) * (R * A + Pm * A) := by conv_lhs => rw [hA_eq]
      _ = _ := by simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]; abel
  have htr2_eq : (B_red ^ 2).trace = -rbar ^ 2 - (2 / (m : ℝ)) * ∑ p, fm p * fp p := by
    rw [hexp] at htrA2
    simp only [Matrix.trace_add] at htrA2
    rw [htr_PR, htr_RR, htr_RP, htr_PP] at htrA2
    have hcomb :
        rbar ^ 2 + 1 / (m : ℝ) * ∑ p, fm p * fp p + 1 / (m : ℝ) * ∑ p, fm p * fp p + (B_red ^ 2).trace =
        rbar ^ 2 + 2 / (m : ℝ) * ∑ p, fm p * fp p + (B_red ^ 2).trace := by ring
    linarith only [htrA2, hcomb]
  have hcs : |∑ p : Fin (m - 1), fm p * fp p| ≤ (m : ℝ) * (Real.sqrt Vp * Real.sqrt Vm) := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (m - 1))) fm fp
    rw [hfm_sq, hfp_sq] at h1
    have hsq : (∑ p, fm p * fp p) ^ 2 ≤ ((m : ℝ) * (Real.sqrt Vp * Real.sqrt Vm)) ^ 2 := by
      have hr : ((m : ℝ) * (Real.sqrt Vp * Real.sqrt Vm)) ^ 2 = ((m : ℝ) * Vm) * ((m : ℝ) * Vp) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hVp_nn, Real.sq_sqrt hVm_nn]; ring
      linarith
    exact abs_le_of_sq_le_sq hsq (by positivity)
  have hneg : -(∑ p, fm p * fp p) ≤ |∑ p, fm p * fp p| := neg_le_abs _
  have hmul := mul_le_mul_of_nonneg_left (hneg.trans hcs) (by positivity : 0 ≤ (2 / (m : ℝ)))
  have hrew : (2 / (m : ℝ)) * ((m : ℝ) * (Real.sqrt Vp * Real.sqrt Vm)) =
      2 * Real.sqrt Vp * Real.sqrt Vm := by field_simp [hm_pos.ne']
  have _ := hA01
  linarith only [htr2_eq, hmul, hrew]

private lemma irregular_cubic_schur_conj_tr2_quintic_vminus {m : ℕ} (hm4 : 4 ≤ m)
    (B_red N_red : Matrix (Fin (m - 1)) (Fin (m - 1)) ℝ)
    (hBN : B_red * N_red = 1)
    (U s K M rbar Vp Vm S2max : ℝ)
    (hU_pos : 0 < U) (hs_pos : 0 < s) (hK_pos : 0 < K)
    (hVp_nn : 0 ≤ Vp) (hVm_nn : 0 ≤ Vm)
    (hBred_frob : ∑ p₁ : Fin (m - 1), ∑ p₂ : Fin (m - 1), (B_red p₁ p₂) ^ 2 = S2max - Vm)
    (hN_lt_K : ∑ p₁ : Fin (m - 1), ∑ p₂ : Fin (m - 1), (N_red p₁ p₂) ^ 2 < K)
    (hU_conj : (S2max - ((m : ℝ) - 3) ^ 2 / K) / 2 ≤ U ^ 2)
    (hU_real : (S2max - rbar ^ 2 + Vp) / 2 ≤ U ^ 2)
    (htr2_le : (B_red ^ 2).trace ≤ -rbar ^ 2 + 2 * Real.sqrt Vp * Real.sqrt Vm)
    (htr3_lb : rbar ^ 3 - 3 * M * Real.sqrt Vp * Real.sqrt Vm ≤ |(B_red ^ 3).trace|) :
    let cR : ℝ := (2 * U ^ 3 + 4 * U ^ 2 * s + 6 * U * s ^ 2 + 3 * s ^ 3) / (2 * (U + s) ^ 2)
    let c1 : ℝ := -(s ^ 2 * (4 * U ^ 3 + 3 * U ^ 2 * s + 2 * U * s ^ 2 + s ^ 3)) / (2 * (U + s) ^ 2)
    let cinv : ℝ := U ^ 2 * s ^ 4 * (2 * U + s) / (2 * (U + s) ^ 2)
    rbar ^ 3 - cR * S2max - ((m : ℝ) - 1) * c1 - cinv * K - 9 * M ^ 2 * Vp / (4 * U) ≤ 0 := by
  dsimp only
  let B_redC : Matrix (Fin (m - 1)) (Fin (m - 1)) ℂ := B_red.map Complex.ofRealHom
  let N_redC : Matrix (Fin (m - 1)) (Fin (m - 1)) ℂ := N_red.map Complex.ofRealHom
  obtain ⟨Umat, Tmat, hUmat, hTmat, hUMU⟩ := ComplexSchur.exists_unitary_upperTriangular B_redC
  have hBNC : B_redC * N_redC = 1 := by
    have := congrArg (Matrix.map · Complex.ofRealHom) hBN
    simpa [B_redC, N_redC, Matrix.map_mul, Matrix.map_one] using this
  obtain ⟨hdiag_ne, hschur_inv⟩ := ComplexSchur.schur_inv_frobenius_le hUmat hTmat hUMU hBNC
  have hschur_fwd := ComplexSchur.schur_frobenius_le hUmat hUMU
  let d : Fin (m - 1) → ℂ := fun j => Tmat j j
  have hd_pos : ∀ j : Fin (m - 1), 0 < ‖d j‖ := fun j => norm_pos_iff.mpr (hdiag_ne j)
  have hd_sq : ∑ j : Fin (m - 1), ‖d j‖ ^ 2 ≤ S2max - Vm := by
    have hf : ∑ i : Fin (m - 1), ∑ j : Fin (m - 1), ‖B_redC i j‖ ^ 2 = S2max - Vm := by
      rw [← hBred_frob]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by simp [B_redC, Complex.norm_real]
    linarith
  have hd_inv : ∑ j : Fin (m - 1), (‖d j‖ ^ 2)⁻¹ < K := by
    have hf : ∑ i : Fin (m - 1), ∑ j : Fin (m - 1), ‖N_redC i j‖ ^ 2 = ∑ i, ∑ j, (N_red i j) ^ 2 :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by simp [N_redC, Complex.norm_real]
    linarith
  have hpowC : ∀ n : ℕ, B_redC ^ n = (B_red ^ n).map Complex.ofRealHom := by
    intro n; induction n with
    | zero => simp [Matrix.map_one]
    | succ n ih => rw [pow_succ, pow_succ, ih, Matrix.map_mul]
  have htr2_diag : ∑ j : Fin (m - 1), ((d j) ^ 2).re = (B_red ^ 2).trace := by
    have htrC : ∑ j : Fin (m - 1), (d j) ^ 2 = ((B_red ^ 2).trace : ℂ) := by
      rw [← ComplexSchur.trace_pow_eq_sum_diag hUmat hTmat hUMU 2, hpowC 2]
      simp [Matrix.trace, Matrix.diag_apply]
    have hre := congrArg Complex.re htrC
    simpa [Complex.re_sum] using hre
  have hd_cube : |(B_red ^ 3).trace| ≤ ∑ j : Fin (m - 1), ‖d j‖ ^ 3 := by
    have htrC : ∑ j : Fin (m - 1), (d j) ^ 3 = ((B_red ^ 3).trace : ℂ) := by
      rw [← ComplexSchur.trace_pow_eq_sum_diag hUmat hTmat hUMU 3, hpowC 3]
      simp [Matrix.trace, Matrix.diag_apply]
    calc |(B_red ^ 3).trace| = ‖((B_red ^ 3).trace : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
      _ = ‖∑ j : Fin (m - 1), (d j) ^ 3‖ := by rw [htrC]
      _ ≤ ∑ j : Fin (m - 1), ‖(d j) ^ 3‖ := norm_sum_le _ _
      _ = ∑ j : Fin (m - 1), ‖d j‖ ^ 3 := Finset.sum_congr rfl fun j _ => norm_pow _ _
  have hconj := ComplexSchur.real_matrix_diag_conj_invariant hUmat hTmat hUMU
  have hd_le_U : ∀ j : Fin (m - 1), ‖d j‖ ≤ U := by
    intro j
    by_cases him : (d j).im = 0
    · -- Real eigenvalue: `|d j|² = (Re d j)² ≤ ∑ (Re d i)² = (∑ |d i|² + tr(B_red²)) / 2 ≤ (S2max - rbar² + Vp) / 2 ≤ U²`!
      have hre_sq : ∀ i : Fin (m - 1), 2 * ((d i).re) ^ 2 = ‖d i‖ ^ 2 + ((d i) ^ 2).re := fun i => by
        rw [Complex.sq_norm, Complex.normSq_apply, sq (d i), Complex.mul_re]; ring
      have hsum_re : 2 * ∑ i : Fin (m - 1), ((d i).re) ^ 2 =
          (∑ i : Fin (m - 1), ‖d i‖ ^ 2) + (B_red ^ 2).trace := by
        rw [Finset.mul_sum, ← htr2_diag, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => hre_sq i
      have hamgm : 2 * Real.sqrt Vp * Real.sqrt Vm - Vm ≤ Vp := by
        have hsq : 0 ≤ (Real.sqrt Vm - Real.sqrt Vp) ^ 2 := sq_nonneg _
        have h1 : (Real.sqrt Vm - Real.sqrt Vp) ^ 2 = Vm - 2 * Real.sqrt Vp * Real.sqrt Vm + Vp := by
          have : (Real.sqrt Vm - Real.sqrt Vp) ^ 2 =
              Real.sqrt Vm ^ 2 - 2 * Real.sqrt Vp * Real.sqrt Vm + Real.sqrt Vp ^ 2 := by ring
          rw [this, Real.sq_sqrt hVm_nn, Real.sq_sqrt hVp_nn]
        linarith only [hsq, h1]
      have hsingle : ((d j).re) ^ 2 ≤ ∑ i : Fin (m - 1), ((d i).re) ^ 2 :=
        Finset.single_le_sum (fun i _ => sq_nonneg ((d i).re)) (Finset.mem_univ j)
      have hnorm_eq : ‖d j‖ ^ 2 = ((d j).re) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, him]; ring
      have hdj_sq : ‖d j‖ ^ 2 ≤ U ^ 2 := by
        linarith only [hnorm_eq, hsingle, hsum_re, hd_sq, htr2_le, hamgm, hU_real]
      exact le_of_sq_le_sq hdj_sq hU_pos.le
    · -- Non-real conjugate pair `{d j, conj (d j)}`: distinct `j' ≠ j` with `‖d j'‖ = ‖d j‖`!
      have hmem : starRingEnd ℂ (d j) ∈ Finset.univ.val.map d := by
        rw [← hconj]
        exact Multiset.mem_map_of_mem (starRingEnd ℂ)
          (Multiset.mem_map_of_mem d (Finset.mem_univ j))
      obtain ⟨j', _, hj'eq⟩ := Multiset.mem_map.mp hmem
      have hne : j' ≠ j := by
        intro heq; subst heq
        have him' := congrArg Complex.im hj'eq
        simp only [Complex.conj_im] at him'
        exact him (by linarith)
      have hnorm_eq : ‖d j'‖ = ‖d j‖ := by rw [hj'eq, Complex.norm_conj]
      let Rest : Finset (Fin (m - 1)) := (Finset.univ.erase j).erase j'
      have hj'_mem : j' ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j'⟩
      have hRest_card : (Rest.card : ℝ) = (m : ℝ) - 3 := by
        rw [Finset.card_erase_of_mem hj'_mem, Finset.card_erase_of_mem (Finset.mem_univ j),
          Finset.card_univ, Fintype.card_fin]
        have : m - 1 - 1 - 1 = m - 3 := by omega
        rw [this, Nat.cast_sub (by omega : 3 ≤ m)]; push_cast; ring
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Rest (fun i => ‖d i‖) (fun i => ‖d i‖⁻¹)
      have hl : ∑ i ∈ Rest, ‖d i‖ * ‖d i‖⁻¹ = (m : ℝ) - 3 := by
        have ht : ∀ i ∈ Rest, ‖d i‖ * ‖d i‖⁻¹ = 1 := fun i _ => mul_inv_cancel₀ (hd_pos i).ne'
        rw [Finset.sum_congr rfl ht, Finset.sum_const, nsmul_eq_mul, mul_one, hRest_card]
      have hr2 : ∑ i ∈ Rest, (‖d i‖⁻¹) ^ 2 ≤ K := by
        have hrew : ∑ i ∈ Rest, (‖d i‖⁻¹) ^ 2 = ∑ i ∈ Rest, (‖d i‖ ^ 2)⁻¹ :=
          Finset.sum_congr rfl fun i _ => inv_pow _ 2
        rw [hrew]
        have hsp1 := Finset.add_sum_erase Finset.univ (fun i : Fin (m - 1) => (‖d i‖ ^ 2)⁻¹) (Finset.mem_univ j)
        have hsp2 := Finset.add_sum_erase (Finset.univ.erase j) (fun i : Fin (m - 1) => (‖d i‖ ^ 2)⁻¹) hj'_mem
        have hposj : 0 < (‖d j‖ ^ 2)⁻¹ := inv_pos.mpr (sq_pos_of_pos (hd_pos j))
        have hposj' : 0 < (‖d j'‖ ^ 2)⁻¹ := inv_pos.mpr (sq_pos_of_pos (hd_pos j'))
        linarith only [hsp1, hsp2, hposj, hposj', hd_inv]
      rw [hl] at hcs
      have hsumRest_nn : 0 ≤ ∑ i ∈ Rest, ‖d i‖ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
      have hRest_lb : ((m : ℝ) - 3) ^ 2 / K ≤ ∑ i ∈ Rest, ‖d i‖ ^ 2 := by
        rw [div_le_iff₀ hK_pos]
        have hmul := mul_le_mul_of_nonneg_left hr2 hsumRest_nn
        linarith only [hcs, hmul]
      have hsp1 := Finset.add_sum_erase Finset.univ (fun i : Fin (m - 1) => ‖d i‖ ^ 2) (Finset.mem_univ j)
      have hsp2 := Finset.add_sum_erase (Finset.univ.erase j) (fun i : Fin (m - 1) => ‖d i‖ ^ 2) hj'_mem
      have hdj_sq : ‖d j‖ ^ 2 ≤ U ^ 2 := by
        rw [hnorm_eq] at hsp2
        linarith only [hsp1, hsp2, hd_sq, hRest_lb, hVm_nn, hU_conj]
      exact le_of_sq_le_sq hdj_sq hU_pos.le
  set cR : ℝ := (2 * U ^ 3 + 4 * U ^ 2 * s + 6 * U * s ^ 2 + 3 * s ^ 3) / (2 * (U + s) ^ 2)
  set c1 : ℝ := -(s ^ 2 * (4 * U ^ 3 + 3 * U ^ 2 * s + 2 * U * s ^ 2 + s ^ 3)) / (2 * (U + s) ^ 2)
  set cinv : ℝ := U ^ 2 * s ^ 4 * (2 * U + s) / (2 * (U + s) ^ 2)
  have hcR_ge_U : U ≤ cR := by
    have hden : 0 < 2 * (U + s) ^ 2 := by positivity
    have hdiff : cR - U = s ^ 2 * (4 * U + 3 * s) / (2 * (U + s) ^ 2) := by
      dsimp only [cR]; field_simp [hden.ne']; ring
    have hpos : 0 ≤ s ^ 2 * (4 * U + 3 * s) / (2 * (U + s) ^ 2) := by positivity
    linarith only [hdiff, hpos]
  have hcR_pos : 0 < cR := lt_of_lt_of_le hU_pos hcR_ge_U
  have hcinv_pos : 0 < cinv := by dsimp only [cinv]; positivity
  have hpt : ∀ j : Fin (m - 1), ‖d j‖ ^ 3 ≤ cR * ‖d j‖ ^ 2 + c1 + cinv * (‖d j‖ ^ 2)⁻¹ := by
    intro j
    set x : ℝ := ‖d j‖
    have hx_pos : 0 < x := hd_pos j
    have hx_le : x ≤ U := hd_le_U j
    set b0 : ℝ := s * (2 * U + s) ^ 2 / (2 * (U + s) ^ 2)
    set c0 : ℝ := U * s ^ 2 * (2 * U + s) / (2 * (U + s) ^ 2)
    have hUs : U + s ≠ 0 := (by linarith : 0 < U + s).ne'
    have hident : cR * x ^ 2 + c1 + cinv * (x ^ 2)⁻¹ - x ^ 3 =
        (U - x) * (x - s) ^ 2 * (x ^ 2 + b0 * x + c0) / x ^ 2 := by
      dsimp only [cR, c1, cinv, b0, c0]
      field_simp [hx_pos.ne', hUs]; ring
    have hnn : 0 ≤ (U - x) * (x - s) ^ 2 * (x ^ 2 + b0 * x + c0) / x ^ 2 := by
      have h1 : 0 ≤ U - x := sub_nonneg.mpr hx_le
      have h2 : 0 ≤ x ^ 2 + b0 * x + c0 := by dsimp only [b0, c0]; positivity
      exact div_nonneg (mul_nonneg (mul_nonneg h1 (sq_nonneg _)) h2) (sq_nonneg x)
    linarith only [hident, hnn]
  have hsum_cube : ∑ j : Fin (m - 1), ‖d j‖ ^ 3 ≤ cR * (S2max - Vm) + ((m : ℝ) - 1) * c1 + cinv * K := by
    have hs1 := Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin (m - 1)))) => hpt j
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum] at hs1
    have hcard : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ m)]; simp
    rw [hcard] at hs1
    have hmul1 := mul_le_mul_of_nonneg_left hd_sq hcR_pos.le
    have hmul2 := mul_le_mul_of_nonneg_left hd_inv.le hcinv_pos.le
    linarith only [hs1, hmul1, hmul2]
  have hvminus_comp : 3 * M * Real.sqrt Vp * Real.sqrt Vm - cR * Vm ≤ 9 * M ^ 2 * Vp / (4 * U) := by
    have hsq : 0 ≤ (Real.sqrt U * Real.sqrt Vm - 3 * M * Real.sqrt Vp / (2 * Real.sqrt U)) ^ 2 := sq_nonneg _
    have hU_sq' : Real.sqrt U ^ 2 = U := Real.sq_sqrt hU_pos.le
    have hVm_sq' : Real.sqrt Vm ^ 2 = Vm := Real.sq_sqrt hVm_nn
    have hVp_sq' : Real.sqrt Vp ^ 2 = Vp := Real.sq_sqrt hVp_nn
    have hsU_pos : 0 < Real.sqrt U := Real.sqrt_pos.mpr hU_pos
    have hid : (Real.sqrt U * Real.sqrt Vm - 3 * M * Real.sqrt Vp / (2 * Real.sqrt U)) ^ 2 =
        U * Vm - 3 * M * Real.sqrt Vp * Real.sqrt Vm + 9 * M ^ 2 * Vp / (4 * U) := by
      have h1 : (Real.sqrt U * Real.sqrt Vm - 3 * M * Real.sqrt Vp / (2 * Real.sqrt U)) ^ 2 =
          (Real.sqrt U ^ 2) * (Real.sqrt Vm ^ 2) -
          3 * M * Real.sqrt Vp * Real.sqrt Vm * (Real.sqrt U / Real.sqrt U) +
          9 * M ^ 2 * (Real.sqrt Vp ^ 2) / (4 * Real.sqrt U ^ 2) := by ring
      rw [h1, hU_sq', hVm_sq', hVp_sq', div_self hsU_pos.ne', mul_one]
    have hcRU : U * Vm ≤ cR * Vm := mul_le_mul_of_nonneg_right hcR_ge_U hVm_nn
    linarith only [hsq, hid, hcRU]
  have hmain_sub : rbar ^ 3 - cR * S2max - ((m : ℝ) - 1) * c1 - cinv * K ≤
      3 * M * Real.sqrt Vp * Real.sqrt Vm - cR * Vm := by
    linarith only [htr3_lb, hd_cube, hsum_cube]
  linarith only [hmain_sub, hvminus_comp]

/-- **Theorem 6.6(a) (Conjugate-Pair + `tr(A²) = 0` Irregular Cubic-Schur Master Engine):**
    Upgrades `irregular_cubic_schur_vminus_bound` by a factor of `√2` on the eigenvalue ceiling:
    using `real_matrix_diag_conj_invariant` (non-real conjugate pairs) and `tr(A²) = 0` with
    exact `V_+`/`V_-` AM-GM cancellation (real eigenvalues), any `U, s, K, M > 0` satisfying
    1. `9 * (m - 1) / E_reg ≤ K`,
    2. `(S2max - (m - 3)² / K) / 2 ≤ U²`,
    3. `(m * r̄ - 2 * r̄²) / 2 ≤ U²`,
    4. `r̄ + √S2max ≤ M`,
    forces `r̄³ - c_R * S2max - (m - 1) * c_1 - c_inv * K - 9 * M² * V_+ / (4 * U) ≤ 0`.
    Smashes the asymptotic regular-excess threshold from `E_reg > 3r` to `E_reg > 3(2 - 2^(1/3)) r ≈ 2.2202 r`! -/
theorem PurePSDCriticalCore.irregular_cubic_schur_conj_tr2_bound {m : ℕ}
    (P : PurePSDCriticalCore 3 m)
    (U s K M : ℝ) (hU_pos : 0 < U) (hs_pos : 0 < s) (hK_pos : 0 < K)
    (hE_pos :
      let _ := P.decAdj
      let dOut : Fin m → ℝ := fun i => ((outN P.adj i).card : ℝ)
      let rbar : ℝ := (∑ i : Fin m, dOut i) / (m : ℝ)
      let Vp : ℝ := (∑ i : Fin m, (dOut i - rbar) ^ 2) / (m : ℝ)
      0 < 9 * rbar ^ 2 - ((m : ℝ) - 1) ^ 2 - 9 * ((m : ℝ) - 1) * Vp)
    (hK_ge :
      let _ := P.decAdj
      let dOut : Fin m → ℝ := fun i => ((outN P.adj i).card : ℝ)
      let rbar : ℝ := (∑ i : Fin m, dOut i) / (m : ℝ)
      let Vp : ℝ := (∑ i : Fin m, (dOut i - rbar) ^ 2) / (m : ℝ)
      let Ereg : ℝ := 9 * rbar ^ 2 - ((m : ℝ) - 1) ^ 2 - 9 * ((m : ℝ) - 1) * Vp
      9 * ((m : ℝ) - 1) / Ereg ≤ K)
    (hU_conj :
      let _ := P.decAdj
      let dOut : Fin m → ℝ := fun i => ((outN P.adj i).card : ℝ)
      let rbar : ℝ := (∑ i : Fin m, dOut i) / (m : ℝ)
      let Vp : ℝ := (∑ i : Fin m, (dOut i - rbar) ^ 2) / (m : ℝ)
      let S2max : ℝ := (m : ℝ) * rbar - rbar ^ 2 - Vp
      (S2max - ((m : ℝ) - 3) ^ 2 / K) / 2 ≤ U ^ 2)
    (hU_real :
      let _ := P.decAdj
      let dOut : Fin m → ℝ := fun i => ((outN P.adj i).card : ℝ)
      let rbar : ℝ := (∑ i : Fin m, dOut i) / (m : ℝ)
      ((m : ℝ) * rbar - 2 * rbar ^ 2) / 2 ≤ U ^ 2)
    (hM_ge :
      let _ := P.decAdj
      let dOut : Fin m → ℝ := fun i => ((outN P.adj i).card : ℝ)
      let rbar : ℝ := (∑ i : Fin m, dOut i) / (m : ℝ)
      let Vp : ℝ := (∑ i : Fin m, (dOut i - rbar) ^ 2) / (m : ℝ)
      let S2max : ℝ := (m : ℝ) * rbar - rbar ^ 2 - Vp
      rbar + Real.sqrt S2max ≤ M) :
    let _ := P.decAdj
    let dOut : Fin m → ℝ := fun i => ((outN P.adj i).card : ℝ)
    let rbar : ℝ := (∑ i : Fin m, dOut i) / (m : ℝ)
    let Vp : ℝ := (∑ i : Fin m, (dOut i - rbar) ^ 2) / (m : ℝ)
    let S2max : ℝ := (m : ℝ) * rbar - rbar ^ 2 - Vp
    let cR : ℝ := (2 * U ^ 3 + 4 * U ^ 2 * s + 6 * U * s ^ 2 + 3 * s ^ 3) / (2 * (U + s) ^ 2)
    let c1 : ℝ := -(s ^ 2 * (4 * U ^ 3 + 3 * U ^ 2 * s + 2 * U * s ^ 2 + s ^ 3)) / (2 * (U + s) ^ 2)
    let cinv : ℝ := U ^ 2 * s ^ 4 * (2 * U + s) / (2 * (U + s) ^ 2)
    rbar ^ 3 - cR * S2max - ((m : ℝ) - 1) * c1 - cinv * K - 9 * M ^ 2 * Vp / (4 * U) ≤ 0 := by
  let _ := P.decAdj
  dsimp only at hE_pos hK_ge hU_conj hU_real hM_ge ⊢
  have hm4 : 4 ≤ m := by have := P.hm; omega
  have hm_ge4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm4
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  let A : Matrix (Fin m) (Fin m) ℝ := Matrix.of (adjMat P.adj)
  have hA01 : ∀ i j : Fin m, A i j = 0 ∨ A i j = 1 := fun i j => by
    simp only [A, Matrix.of_apply, adjMat]; split_ifs <;> simp
  let dOut : Fin m → ℝ := fun i => ∑ j : Fin m, A i j
  let dIn : Fin m → ℝ := fun j => ∑ i : Fin m, A i j
  have hdOut_eq : ∀ i : Fin m, dOut i = ((outN P.adj i).card : ℝ) := fun i => by
    simp only [dOut, A, Matrix.of_apply]; unfold adjMat outN; rw [Finset.sum_boole]
  have hsum_dOut_eq : (∑ i : Fin m, ((outN P.adj i).card : ℝ)) = ∑ i : Fin m, dOut i :=
    Finset.sum_congr rfl fun i _ => (hdOut_eq i).symm
  have hsum_Vp_eq :
      (∑ i : Fin m, (((outN P.adj i).card : ℝ) - (∑ k : Fin m, ((outN P.adj k).card : ℝ)) / (m : ℝ)) ^ 2) =
      ∑ i : Fin m, (dOut i - (∑ k : Fin m, dOut k) / (m : ℝ)) ^ 2 :=
    Finset.sum_congr rfl fun i _ => by rw [hdOut_eq i, hsum_dOut_eq]
  rw [hsum_Vp_eq] at hE_pos hK_ge hU_conj hM_ge ⊢
  rw [hsum_dOut_eq] at hE_pos hK_ge hU_conj hU_real hM_ge ⊢
  set rbar : ℝ := (∑ i : Fin m, dOut i) / (m : ℝ)
  set Vp : ℝ := (∑ i : Fin m, (dOut i - rbar) ^ 2) / (m : ℝ)
  set Vm : ℝ := (∑ j : Fin m, (dIn j - rbar) ^ 2) / (m : ℝ)
  set Ereg : ℝ := 9 * rbar ^ 2 - ((m : ℝ) - 1) ^ 2 - 9 * ((m : ℝ) - 1) * Vp
  set S2max : ℝ := (m : ℝ) * rbar - rbar ^ 2 - Vp
  have hVp_nn : 0 ≤ Vp := div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hm_pos.le
  have hVm_nn : 0 ≤ Vm := div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hm_pos.le
  have hsum_out : ∑ i : Fin m, dOut i = (m : ℝ) * rbar := by
    dsimp only [rbar]; exact (mul_div_cancel₀ _ hm_pos.ne').symm
  have hsum_out2 : ∑ i : Fin m, (dOut i) ^ 2 = (m : ℝ) * Vp + (m : ℝ) * rbar ^ 2 := by
    have h1 : ∑ i : Fin m, (dOut i - rbar) ^ 2 = (m : ℝ) * Vp := by
      dsimp only [Vp]; exact (mul_div_cancel₀ _ hm_pos.ne').symm
    have ht : ∀ i, (dOut i - rbar) ^ 2 = (dOut i) ^ 2 - 2 * rbar * dOut i + rbar ^ 2 := fun _ => by ring
    simp_rw [ht, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsum_out] at h1
    linarith
  let Mq : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j =>
    9 * ((∑ k : Fin m, A k i * A k j) - dIn i * dIn j / ((m : ℝ) - 1)) +
      (1 - if i = j then (1 : ℝ) else 0)
  have hMq : Mq.IsHermitian := by
    ext i j; simp only [Matrix.conjTranspose_apply, star_trivial, Mq, Matrix.of_apply]
    have h1 : ∑ k : Fin m, A k j * A k i = ∑ k : Fin m, A k i * A k j :=
      Finset.sum_congr rfl fun k _ => mul_comm _ _
    rw [h1, mul_comm (dIn j)]; by_cases hij : i = j <;> simp [hij, eq_comm]
  have hMq_quad : ∀ y : Fin m → ℝ,
      ∑ i : Fin m, ∑ j : Fin m, y i * Mq i j * y j =
        9 * ((∑ k : Fin m, (∑ j : Fin m, A k j * y j) ^ 2) -
          (∑ k : Fin m, ∑ j : Fin m, A k j * y j) ^ 2 / ((m : ℝ) - 1)) +
        ((∑ i : Fin m, y i) ^ 2 - ∑ i : Fin m, (y i) ^ 2) := fun y => by
    have hterm : ∀ i j : Fin m, y i * Mq i j * y j =
        9 * (∑ k : Fin m, (A k i * y i) * (A k j * y j)) -
        (9 / ((m : ℝ) - 1)) * ((dIn i * y i) * (dIn j * y j)) +
        y i * y j - (if i = j then (y i) ^ 2 else 0) := fun i j => by
      simp only [Mq, Matrix.of_apply]
      have hsum : y i * (∑ k, A k i * A k j) * y j = ∑ k, (A k i * y i) * (A k j * y j) := by
        rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte]
        have : y i * (9 * ((∑ k, A k i * A k i) - dIn i * dIn i / ((m : ℝ) - 1)) + (1 - 1)) * y i =
            9 * (y i * (∑ k, A k i * A k i) * y i) -
            (9 / ((m : ℝ) - 1)) * ((dIn i * y i) * (dIn i * y i)) := by ring
        rw [this, hsum]; ring
      · simp only [hij, ↓reduceIte]
        have : y i * (9 * ((∑ k, A k i * A k j) - dIn i * dIn j / ((m : ℝ) - 1)) + (1 - 0)) * y j =
            9 * (y i * (∑ k, A k i * A k j) * y j) -
            (9 / ((m : ℝ) - 1)) * ((dIn i * y i) * (dIn j * y j)) + y i * y j := by ring
        rw [this, hsum]; ring
    simp_rw [hterm]
    have hsplit : ∑ i : Fin m, ∑ j : Fin m,
        (9 * (∑ k : Fin m, (A k i * y i) * (A k j * y j)) -
          (9 / ((m : ℝ) - 1)) * ((dIn i * y i) * (dIn j * y j)) +
          y i * y j - (if i = j then (y i) ^ 2 else 0)) =
        9 * (∑ i, ∑ j, ∑ k, (A k i * y i) * (A k j * y j)) -
        (9 / ((m : ℝ) - 1)) * (∑ i, ∑ j, (dIn i * y i) * (dIn j * y j)) +
        (∑ i, ∑ j, y i * y j) - (∑ i, ∑ j, if i = j then (y i) ^ 2 else 0) := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsplit]
    have hS1 : ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, (A k i * y i) * (A k j * y j) =
        ∑ k : Fin m, (∑ j : Fin m, A k j * y j) ^ 2 := by
      calc ∑ i, ∑ j, ∑ k, (A k i * y i) * (A k j * y j)
          = ∑ i, ∑ k, ∑ j, (A k i * y i) * (A k j * y j) := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ k, ∑ i, ∑ j, (A k i * y i) * (A k j * y j) := Finset.sum_comm
        _ = ∑ k, (∑ j, A k j * y j) ^ 2 := Finset.sum_congr rfl fun k _ => by
              rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    have hS2 : ∑ i : Fin m, ∑ j : Fin m, (dIn i * y i) * (dIn j * y j) =
        (∑ k : Fin m, ∑ j : Fin m, A k j * y j) ^ 2 := by
      have hsum : ∑ i : Fin m, dIn i * y i = ∑ k : Fin m, ∑ j : Fin m, A k j * y j := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => by dsimp [dIn]; rw [Finset.sum_mul]
      rw [← hsum, sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    have hS3 : ∑ i : Fin m, ∑ j : Fin m, y i * y j = (∑ i : Fin m, y i) ^ 2 := by
      rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    have hS4 : ∑ i : Fin m, ∑ j : Fin m, (if i = j then (y i) ^ 2 else 0) = ∑ i : Fin m, (y i) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]; simp; intro j _ hji; simp [hji.symm]; intro h; exact absurd (Finset.mem_univ i) h
    rw [hS1, hS2, hS3, hS4]; ring
  have hones_eq : ∑ i : Fin m, ∑ j : Fin m, Mq i j = -((m : ℝ) * Ereg / ((m : ℝ) - 1)) := by
    have h1 := hMq_quad (fun _ => (1 : ℝ))
    simp only [one_mul, mul_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h1
    rw [h1]
    change 9 * ((∑ k : Fin m, (dOut k) ^ 2) - (∑ k : Fin m, dOut k) ^ 2 / ((m : ℝ) - 1)) +
      ((m : ℝ) ^ 2 - (m : ℝ)) = -((m : ℝ) * Ereg / ((m : ℝ) - 1))
    rw [hsum_out2, hsum_out]; dsimp only [Ereg]; field_simp [hm1_pos.ne']; ring
  have hones_neg : ∑ i : Fin m, ∑ j : Fin m, Mq i j < 0 := by
    rw [hones_eq]
    have hpos : 0 < (m : ℝ) * Ereg / ((m : ℝ) - 1) := div_pos (mul_pos hm_pos hE_pos) hm1_pos
    linarith
  have hsub_psd : ∀ (v : Fin m) (y : Fin m → ℝ), y v = 0 →
      0 ≤ ∑ i : Fin m, ∑ j : Fin m, y i * Mq i j * y j := fun v y hyv => by
    rw [hMq_quad y]
    have hp := P.proper_submatrix_PSD v y hyv
    unfold mSubMatFormR matVec at hp; rw [Fintype.card_fin] at hp
    norm_num at hp; exact hp
  obtain ⟨Q, hQTQ, hQQT, hQ_col⟩ := EllipsoidSpectral.exists_orthonormal_compl_ones (by omega : 2 ≤ m)
  obtain ⟨hP, hP_pos, htr_le⟩ := EllipsoidSpectral.barycenter_ellipsoid_trace_bound (by omega : 3 ≤ m)
    Mq hMq hones_neg hsub_psd Q hQTQ hQQT hQ_col
  have htr_bound : ∑ k : Fin (m - 1), 1 / hP.eigenvalues k ≤ ((m : ℝ) - 1) / Ereg := by
    have heq : (m : ℝ) / (-(∑ i : Fin m, ∑ j : Fin m, Mq i j)) = ((m : ℝ) - 1) / Ereg := by
      rw [hones_eq, neg_neg]; field_simp [hm_pos.ne', hm1_pos.ne', hE_pos.ne']
    linarith
  let B_red : Matrix (Fin (m - 1)) (Fin (m - 1)) ℝ := Qᵀ * A * Q
  have hdom : ∀ y : Fin (m - 1) → ℝ,
      (∑ i, ∑ j, y i * (Qᵀ * Mq * Q) i j * y j) + (∑ i, (y i) ^ 2) ≤
        (3 : ℝ) ^ 2 * ∑ p, ((B_red *ᵥ y) p) ^ 2 := by
    intro y
    let z : Fin m → ℝ := Q *ᵥ y
    have hz_sum : ∑ i : Fin m, z i = 0 := by
      dsimp only [z, Matrix.mulVec, dotProduct]; rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun p _ => by rw [← Finset.sum_mul, hQ_col p, zero_mul]
    have hz_sq : ∑ i : Fin m, (z i) ^ 2 = ∑ p : Fin (m - 1), (y p) ^ 2 := by
      have h1 : ∑ i : Fin m, (z i) ^ 2 = dotProduct y ((Qᵀ * Q) *ᵥ y) := by
        dsimp only [z]; rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
        simp only [dotProduct]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [h1, hQTQ, Matrix.one_mulVec]; simp only [dotProduct]
      refine Finset.sum_congr rfl fun p _ => by ring
    have hPquad : ∑ i, ∑ j, y i * (Qᵀ * Mq * Q) i j * y j = ∑ i, ∑ j, z i * Mq i j * z j := by
      have hl : ∑ p₁, ∑ p₂, y p₁ * (Qᵀ * Mq * Q) p₁ p₂ * y p₂ = dotProduct y ((Qᵀ * Mq * Q) *ᵥ y) := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun p₂ _ => by ring
      have hr : ∑ i, ∑ j, z i * Mq i j * z j = dotProduct z (Mq *ᵥ z) := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [hl, hr]
      calc dotProduct y ((Qᵀ * Mq * Q) *ᵥ y)
          = dotProduct y (Qᵀ *ᵥ (Mq *ᵥ z)) := by dsimp only [z]; rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = dotProduct z (Mq *ᵥ z) := by dsimp only [z]; rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    rw [hPquad, hMq_quad z, hz_sum, ← hz_sq]
    have hrhs_eq : ∑ p : Fin (m - 1), ((B_red *ᵥ y) p) ^ 2 =
        (∑ k : Fin m, (∑ j : Fin m, A k j * z j) ^ 2) -
          (∑ k : Fin m, ∑ j : Fin m, A k j * z j) ^ 2 / (m : ℝ) := by
      have hBy : B_red *ᵥ y = Qᵀ *ᵥ (A *ᵥ z) := by
        dsimp only [B_red, z]; rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      rw [hBy]; set v : Fin m → ℝ := A *ᵥ z
      have h1 : ∑ p : Fin (m - 1), ((Qᵀ *ᵥ v) p) ^ 2 = dotProduct v ((Q * Qᵀ) *ᵥ v) := by
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
        simp only [dotProduct, Matrix.vecMul, Matrix.mulVec]
        refine Finset.sum_congr rfl fun p _ => ?_
        have h1' : ∑ i, v i * Q i p = ∑ i, Qᵀ p i * v i := Finset.sum_congr rfl fun i _ => mul_comm _ _
        rw [h1', sq]
      rw [h1, hQQT, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul]
      have hvv : dotProduct v v = ∑ k, (v k) ^ 2 := by
        simp only [dotProduct]; refine Finset.sum_congr rfl fun k _ => by ring
      have hvJv : dotProduct v ((Matrix.of fun _ _ : Fin m => (1 : ℝ)) *ᵥ v) = (∑ k, v k) ^ 2 := by
        simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, one_mul, ← Finset.sum_mul, sq]
      rw [hvv, hvJv]; dsimp only [v, Matrix.mulVec, dotProduct]; ring
    rw [hrhs_eq]
    have hdiv_le : (∑ k : Fin m, ∑ j : Fin m, A k j * z j) ^ 2 / (m : ℝ) ≤
        (∑ k : Fin m, ∑ j : Fin m, A k j * z j) ^ 2 / ((m : ℝ) - 1) :=
      div_le_div_of_nonneg_left (sq_nonneg _) hm1_pos (by linarith)
    linarith only [hdiv_le]
  obtain ⟨N_red, hBN, hN_frob⟩ :=
    EllipsoidSpectral.Bred_inv_frob_le_of_Pperp_dom (Qᵀ * Mq * Q) hP hP_pos (3 : ℝ) (by norm_num) B_red hdom
  have hN_lt_K : ∑ p₁, ∑ p₂, (N_red p₁ p₂) ^ 2 < K := by
    have huniv_ne : (Finset.univ : Finset (Fin (m - 1))).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    have hlt : ∑ k : Fin (m - 1), 1 / (hP.eigenvalues k + 1) < ∑ k : Fin (m - 1), 1 / hP.eigenvalues k :=
      Finset.sum_lt_sum_of_nonempty huniv_ne fun k _ => one_div_lt_one_div_of_lt (hP_pos k) (by linarith)
    have h1 : (1 / (3 : ℝ) ^ 2) * ∑ p₁, ∑ p₂, (N_red p₁ p₂) ^ 2 < ((m : ℝ) - 1) / Ereg := by linarith
    have h2 : ∑ p₁, ∑ p₂, (N_red p₁ p₂) ^ 2 < 9 * ((m : ℝ) - 1) / Ereg := by rw [mul_div_assoc]; linarith
    linarith
  have htrA2 : (A ^ 2).trace = 0 := isQFree_trace_pow_eq_zero P.hfree (by decide) (by decide)
  have htrA3 : (A ^ 3).trace = 0 := isQFree_trace_pow_eq_zero P.hfree (by decide) (by decide)
  have hBred_frob : ∑ p₁ : Fin (m - 1), ∑ p₂ : Fin (m - 1), (B_red p₁ p₂) ^ 2 = S2max - Vm :=
    irregular_Bred_frob_eq hm4 A hA01 Q hQQT
  have htr2_le : (B_red ^ 2).trace ≤ -rbar ^ 2 + 2 * Real.sqrt Vp * Real.sqrt Vm :=
    irregular_Bred_sq_trace_le hm4 A hA01 htrA2 Q hQQT
  have htr3_lb : rbar ^ 3 - 3 * M * Real.sqrt Vp * Real.sqrt Vm ≤ |(B_red ^ 3).trace| :=
    irregular_Bred_cube_trace_lb hm4 A hA01 htrA3 Q hQQT M hM_ge
  have hU_real' : (S2max - rbar ^ 2 + Vp) / 2 ≤ U ^ 2 := by
    have : S2max - rbar ^ 2 + Vp = (m : ℝ) * rbar - 2 * rbar ^ 2 := by dsimp only [S2max]; ring
    rw [this]; exact hU_real
  exact irregular_cubic_schur_conj_tr2_quintic_vminus hm4 B_red N_red hBN U s K M rbar Vp Vm S2max
    hU_pos hs_pos hK_pos hVp_nn hVm_nn hBred_frob hN_lt_K hU_conj hU_real' htr2_le htr3_lb

/-- **Theorem E15a (`m = 3r + 1`, `r ≥ 16`, `11m ≤ 20k`, i.e. `p ≥ 11/20 = 0.55`):** -/
theorem PurePSDCriticalCore.no_twoLevel_outDeg_3r_add_one_of_eleven_twentieths {m r : ℕ}
    (P : PurePSDCriticalCore 3 m) (hm : m = 3 * r + 1) (hr : 16 ≤ r)
    (h2 : let _ := P.decAdj; ∀ u : Fin m, (outN P.adj u).card = r ∨ (outN P.adj u).card = r + 1)
    (hk : let _ := P.decAdj; 11 * m ≤ 20 * (Finset.univ.filter fun u : Fin m => (outN P.adj u).card = r + 1).card) :
    False := by
  let _ := P.decAdj
  dsimp only at h2 hk
  let d : Fin m → ℕ := fun u => (outN P.adj u).card
  let k : ℕ := (Finset.univ.filter fun u : Fin m => d u = r + 1).card
  by_cases hhi : 3 * m ≤ 5 * k
  · exact P.no_twoLevel_outDeg_3r_add_one_of_three_fifths hm (by omega) h2 hhi
  · push Not at hhi
    have hm0 : 0 < m := by omega
    have hm_eq : (m : ℝ) = 3 * (r : ℝ) + 1 := by exact_mod_cast hm
    have hr_ge : (16 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
    have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
    obtain ⟨hsum, hVp_raw⟩ := twoLevel_outDeg_stats hm0 d h2
    set p : ℝ := (k : ℝ) / (m : ℝ)
    have hp_lo : (11 / 20 : ℝ) ≤ p := by
      dsimp [p]; rw [div_le_div_iff₀ (by norm_num) hm_pos]
      have : (11 * m : ℝ) ≤ 20 * (k : ℝ) := by exact_mod_cast hk
      linarith
    have hp_hi : p ≤ 3 / 5 := by
      dsimp [p]; rw [div_le_div_iff₀ hm_pos (by norm_num)]
      have : 5 * (k : ℝ) ≤ 3 * (m : ℝ) := by exact_mod_cast (by omega : 5 * k ≤ 3 * m)
      linarith
    set rbar : ℝ := (∑ u : Fin m, (d u : ℝ)) / (m : ℝ)
    set Vp : ℝ := (∑ u : Fin m, ((d u : ℝ) - rbar) ^ 2) / (m : ℝ)
    have hrbar_eq : rbar = (r : ℝ) + p := by dsimp [rbar, p]; rw [hsum]; dsimp only [k]; field_simp [hm_pos.ne']
    have hVp_eq : Vp = p * (1 - p) := by
      change Vp = (k : ℝ) * ((m : ℝ) - (k : ℝ)) / (m : ℝ) ^ 2 at hVp_raw
      rw [hVp_raw]; dsimp [p]; field_simp [hm_pos.ne']
    have hVp_le : Vp ≤ 99 / 400 := by
      rw [hVp_eq]
      have : (99 / 400 : ℝ) - p * (1 - p) = (p - 11 / 20) * (p - 9 / 20) := by ring
      have h1 : 0 ≤ p - 11 / 20 := by linarith
      have h2' : 0 ≤ p - 9 / 20 := by linarith
      nlinarith only [this, h1, h2']
    set t : ℝ := Real.sqrt (r : ℝ)
    have ht2 : t ^ 2 = (r : ℝ) := Real.sq_sqrt hr_pos.le
    have ht_ge : (4 : ℝ) ≤ t := by
      have h16 : (4 : ℝ) ^ 2 ≤ (r : ℝ) := by norm_num; linarith
      have := Real.sqrt_le_sqrt h16
      rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)] at this
    have hy_ge : 0 ≤ t - 4 := by linarith
    generalize hy_eq : t - 4 = y at hy_ge
    have ht_sub : t = 4 + y := by linarith
    have hr_sub : (r : ℝ) = (4 + y) ^ 2 := by rw [← ht2, ht_sub]
    set U : ℝ := (18 / 25 : ℝ) * (r : ℝ) + 3 / 2
    set s : ℝ := (3 / 5 : ℝ) * t
    set K : ℝ := 1200 / 143
    set M : ℝ := (5 / 2 : ℝ) * (r : ℝ) + 3 / 5
    have hU_pos : 0 < U := by dsimp [U]; linarith
    have hs_pos : 0 < s := by dsimp [s]; linarith
    have hK_pos : 0 < K := by dsimp [K]; norm_num
    have hE_lb : (1287 * (r : ℝ) + 1089) / 400 ≤
        9 * rbar ^ 2 - ((m : ℝ) - 1) ^ 2 - 9 * ((m : ℝ) - 1) * Vp := by
      have hdiff : (9 * rbar ^ 2 - ((m : ℝ) - 1) ^ 2 - 9 * ((m : ℝ) - 1) * Vp) -
            (1287 * (r : ℝ) + 1089) / 400 =
          (9 / 20 : ℝ) * (p - 11 / 20) * (60 * p * (r : ℝ) + 20 * p + 13 * (r : ℝ) + 11) := by
        rw [hm_eq, hrbar_eq, hVp_eq]; ring
      have h1 : 0 ≤ p - 11 / 20 := by linarith
      have h2' : 0 ≤ 60 * p * (r : ℝ) + 20 * p + 13 * (r : ℝ) + 11 := by nlinarith only [hp_lo, hr_ge]
      nlinarith only [hdiff, h1, h2']
    have hE_pos : 0 < 9 * rbar ^ 2 - ((m : ℝ) - 1) ^ 2 - 9 * ((m : ℝ) - 1) * Vp := by linarith
    have hK_ge : 9 * ((m : ℝ) - 1) / (9 * rbar ^ 2 - ((m : ℝ) - 1) ^ 2 - 9 * ((m : ℝ) - 1) * Vp) ≤ K := by
      rw [div_le_iff₀ hE_pos]; dsimp only [K]; rw [hm_eq] at hE_lb ⊢; linarith only [hE_lb, hr_ge]
    set S2max : ℝ := (m : ℝ) * rbar - rbar ^ 2 - Vp
    have hS2_lin : S2max = 2 * (r : ℝ) ^ 2 + (r : ℝ) + (r : ℝ) * p := by
      dsimp only [S2max]; rw [hm_eq, hrbar_eq, hVp_eq]; ring
    have hS2_le_hi : S2max ≤ 2 * (r : ℝ) ^ 2 + (8 / 5 : ℝ) * (r : ℝ) := by
      rw [hS2_lin]; nlinarith only [hp_hi, hr_ge]
    have hU_conj : (S2max - ((m : ℝ) - 3) ^ 2 / K) / 2 ≤ U ^ 2 := by
      have hgap : U ^ 2 - ((2 * (r : ℝ) ^ 2 + (8 / 5 : ℝ) * (r : ℝ)) - ((m : ℝ) - 3) ^ 2 / K) / 2 =
          (3279 * y ^ 4 + 52464 * y ^ 3 + 353484 * y ^ 2 + 1149024 * y + 1607924) / 60000 := by
        dsimp only [U, K]; rw [hm_eq, hr_sub]; ring
      have hpos : 0 < (3279 * y ^ 4 + 52464 * y ^ 3 + 353484 * y ^ 2 + 1149024 * y + 1607924) / 60000 := by
        positivity
      linarith only [hS2_le_hi, hgap, hpos]
    have hU_real : ((m : ℝ) * rbar - 2 * rbar ^ 2) / 2 ≤ U ^ 2 := by
      have hdec : (m : ℝ) * rbar - 2 * rbar ^ 2 ≤ (m : ℝ) * ((r : ℝ) + 11 / 20) - 2 * ((r : ℝ) + 11 / 20) ^ 2 := by
        have hid : ((m : ℝ) * ((r : ℝ) + 11 / 20) - 2 * ((r : ℝ) + 11 / 20) ^ 2) - ((m : ℝ) * rbar - 2 * rbar ^ 2) =
            (p - 11 / 20) * ((r : ℝ) + 2 * p + 1 / 10) := by rw [hm_eq, hrbar_eq]; ring
        have h1 : 0 ≤ p - 11 / 20 := by linarith
        have h2' : 0 ≤ (r : ℝ) + 2 * p + 1 / 10 := by linarith
        nlinarith only [hid, h1, h2']
      have hgap : U ^ 2 - ((m : ℝ) * ((r : ℝ) + 11 / 20) - 2 * ((r : ℝ) + 11 / 20) ^ 2) / 2 =
          (184 * y ^ 4 + 2944 * y ^ 3 + 37014 * y ^ 2 + 201904 * y + 379479) / 10000 := by
        dsimp only [U]; rw [hm_eq, hr_sub]; ring
      have hpos : 0 < (184 * y ^ 4 + 2944 * y ^ 3 + 37014 * y ^ 2 + 201904 * y + 379479) / 10000 := by positivity
      linarith only [hdec, hgap, hpos]
    have hM_ge : rbar + Real.sqrt S2max ≤ M := by
      have hMr : 0 ≤ M - rbar := by dsimp only [M]; rw [hrbar_eq]; linarith
      have hS2_le_sq : S2max ≤ (M - rbar) ^ 2 := by
        have hMr1 : (M - ((r : ℝ) + 3 / 5)) ^ 2 ≤ (M - rbar) ^ 2 := by
          have h1 : 0 ≤ M - ((r : ℝ) + 3 / 5) := by dsimp only [M]; linarith
          have h2' : M - ((r : ℝ) + 3 / 5) ≤ M - rbar := by rw [hrbar_eq]; linarith
          nlinarith only [h1, h2']
        have hgap : (M - ((r : ℝ) + 3 / 5)) ^ 2 - (2 * (r : ℝ) ^ 2 + (8 / 5 : ℝ) * (r : ℝ)) =
            (1 / 4 : ℝ) * y ^ 4 + 4 * y ^ 3 + (112 / 5 : ℝ) * y ^ 2 + (256 / 5 : ℝ) * y + 192 / 5 := by
          dsimp only [M]; rw [hr_sub]; ring
        have hpos : 0 ≤ (1 / 4 : ℝ) * y ^ 4 + 4 * y ^ 3 + (112 / 5 : ℝ) * y ^ 2 +
            (256 / 5 : ℝ) * y + 192 / 5 := by positivity
        linarith only [hS2_le_hi, hMr1, hgap, hpos]
      have hsq := Real.sqrt_le_sqrt hS2_le_sq
      rw [Real.sqrt_sq hMr] at hsq
      linarith only [hsq]
    have hbound := P.irregular_cubic_schur_conj_tr2_bound U s K M hU_pos hs_pos hK_pos
      hE_pos hK_ge hU_conj hU_real hM_ge
    dsimp only at hbound
    set cR : ℝ := (2 * U ^ 3 + 4 * U ^ 2 * s + 6 * U * s ^ 2 + 3 * s ^ 3) / (2 * (U + s) ^ 2)
    set c1 : ℝ := -(s ^ 2 * (4 * U ^ 3 + 3 * U ^ 2 * s + 2 * U * s ^ 2 + s ^ 3)) / (2 * (U + s) ^ 2)
    set cinv : ℝ := U ^ 2 * s ^ 4 * (2 * U + s) / (2 * (U + s) ^ 2)
    have hmono_p : ((r : ℝ) + 11 / 20) ^ 3 - cR * (2 * (r : ℝ) ^ 2 + (31 / 20 : ℝ) * (r : ℝ)) ≤
        rbar ^ 3 - cR * S2max := by
      have hderiv_eq : 3 * ((r : ℝ) + 11 / 20) ^ 2 - cR * (r : ℝ) =
          (131328 * y ^ 8 + 4421376 * y ^ 7 + 65648064 * y ^ 6 + 561243552 * y ^ 5 + 3020826432 * y ^ 4 +
            10479567504 * y ^ 3 + 22879008036 * y ^ 2 + 28738261788 * y + 15901938795) /
          (400 * (12 * y ^ 2 + 106 * y + 257) ^ 2) := by
        dsimp only [cR, U, s]; rw [hr_sub, ht_sub]
        have h1 : 12 * y ^ 2 + 106 * y + 257 ≠ 0 := by positivity
        have h2' : (18 / 25 : ℝ) * (4 + y) ^ 2 + 3 / 2 + 3 / 5 * (4 + y) ≠ 0 := by positivity
        field_simp [h1, h2']; ring
      have hderiv_pos : 0 ≤ 3 * ((r : ℝ) + 11 / 20) ^ 2 - cR * (r : ℝ) := by rw [hderiv_eq]; positivity
      have hid : (rbar ^ 3 - cR * S2max) - (((r : ℝ) + 11 / 20) ^ 3 - cR * (2 * (r : ℝ) ^ 2 + (31 / 20 : ℝ) * (r : ℝ))) =
          (p - 11 / 20) * ((3 * ((r : ℝ) + 11 / 20) ^ 2 - cR * (r : ℝ)) +
            3 * ((r : ℝ) + 11 / 20) * (p - 11 / 20) + (p - 11 / 20) ^ 2) := by
        rw [hrbar_eq, hS2_lin]; ring
      have hp_sub : 0 ≤ p - 11 / 20 := by linarith
      have hnn : 0 ≤ (p - 11 / 20) * ((3 * ((r : ℝ) + 11 / 20) ^ 2 - cR * (r : ℝ)) +
          3 * ((r : ℝ) + 11 / 20) * (p - 11 / 20) + (p - 11 / 20) ^ 2) :=
        mul_nonneg hp_sub (add_nonneg (add_nonneg hderiv_pos
          (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hp_sub)) (sq_nonneg _))
      linarith only [hid, hnn]
    have hVp_term : 9 * M ^ 2 * Vp / (4 * U) ≤ 9 * M ^ 2 * (99 / 400 : ℝ) / (4 * U) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hVp_le (mul_nonneg (by norm_num) (sq_nonneg M)))
        (mul_nonneg (by norm_num) hU_pos.le)
    have hmain_pos : 0 < ((r : ℝ) + 11 / 20) ^ 3 - cR * (2 * (r : ℝ) ^ 2 + (31 / 20 : ℝ) * (r : ℝ)) -
        ((m : ℝ) - 1) * c1 - cinv * K - 9 * M ^ 2 * (99 / 400 : ℝ) / (4 * U) := by
      have hgap : ((r : ℝ) + 11 / 20) ^ 3 - cR * (2 * (r : ℝ) ^ 2 + (31 / 20 : ℝ) * (r : ℝ)) -
          ((m : ℝ) - 1) * c1 - cinv * K - 9 * M ^ 2 * (99 / 400 : ℝ) / (4 * U) =
          (6566289408 * y ^ 12 + 313450205184 * y ^ 11 + 6846996707328 * y ^ 10 + 90414910832640 * y ^ 9 +
           802711790780560 * y ^ 8 + 5037260710369264 * y ^ 7 + 22841317684352572 * y ^ 6 +
           75067541100458324 * y ^ 5 + 176207697428271185 * y ^ 4 + 284693196462278240 * y ^ 3 +
           293932513849849028 * y ^ 2 + 165820087279349144 * y + 33309934790178998) /
          (11440000 * (12 * y ^ 2 + 96 * y + 217) * (12 * y ^ 2 + 106 * y + 257) ^ 2) := by
        dsimp only [cR, c1, cinv, U, s, K, M]; rw [hm_eq, hr_sub, ht_sub]
        have h1 : 12 * y ^ 2 + 96 * y + 217 ≠ 0 := by positivity
        have h2' : 12 * y ^ 2 + 106 * y + 257 ≠ 0 := by positivity
        have h3 : (18 / 25 : ℝ) * (4 + y) ^ 2 + 3 / 2 ≠ 0 := by positivity
        have h4 : (18 / 25 : ℝ) * (4 + y) ^ 2 + 3 / 2 + 3 / 5 * (4 + y) ≠ 0 := by positivity
        field_simp [h1, h2', h3, h4]; ring
      rw [hgap]; positivity
    change rbar ^ 3 - cR * S2max - ((m : ℝ) - 1) * c1 - cinv * K - 9 * M ^ 2 * Vp / (4 * U) ≤ 0 at hbound
    linarith only [hbound, hmono_p, hVp_term, hmain_pos]

theorem PurePSDCriticalObstruction.no_twoLevel_outDeg_3r_add_one_of_eleven_twentieths {m r : ℕ}
    (P : PurePSDCriticalObstruction 3 m) (hm : m = 3 * r + 1) (hr : 16 ≤ r)
    (h2 : let _ := P.decAdj; ∀ u : Fin m, (outN P.adj u).card = r ∨ (outN P.adj u).card = r + 1)
    (hk : let _ := P.decAdj; 11 * m ≤ 20 * (Finset.univ.filter fun u : Fin m => (outN P.adj u).card = r + 1).card) :
    False :=
  P.toPurePSDCriticalCore.no_twoLevel_outDeg_3r_add_one_of_eleven_twentieths hm hr h2 hk

/-- **Theorem E15b (`m = 3r + 1`, `r ≥ 25`, `8m ≤ 15k`, i.e. `p ≥ 8/15 ≈ 0.5333` — BELOW OLD `0.5393` WALL!):** -/
theorem PurePSDCriticalCore.no_twoLevel_outDeg_3r_add_one_of_eight_fifteenths {m r : ℕ}
    (P : PurePSDCriticalCore 3 m) (hm : m = 3 * r + 1) (hr : 25 ≤ r)
    (h2 : let _ := P.decAdj; ∀ u : Fin m, (outN P.adj u).card = r ∨ (outN P.adj u).card = r + 1)
    (hk : let _ := P.decAdj; 8 * m ≤ 15 * (Finset.univ.filter fun u : Fin m => (outN P.adj u).card = r + 1).card) :
    False := by
  let _ := P.decAdj
  dsimp only at h2 hk
  let d : Fin m → ℕ := fun u => (outN P.adj u).card
  let k : ℕ := (Finset.univ.filter fun u : Fin m => d u = r + 1).card
  by_cases hhi : 3 * m ≤ 5 * k
  · exact P.no_twoLevel_outDeg_3r_add_one_of_three_fifths hm (by omega) h2 hhi
  · push Not at hhi
    have hm0 : 0 < m := by omega
    have hm_eq : (m : ℝ) = 3 * (r : ℝ) + 1 := by exact_mod_cast hm
    have hr_ge : (25 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
    have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
    obtain ⟨hsum, hVp_raw⟩ := twoLevel_outDeg_stats hm0 d h2
    set p : ℝ := (k : ℝ) / (m : ℝ)
    have hp_lo : (8 / 15 : ℝ) ≤ p := by
      dsimp [p]; rw [div_le_div_iff₀ (by norm_num) hm_pos]
      have : (8 * m : ℝ) ≤ 15 * (k : ℝ) := by exact_mod_cast hk
      linarith
    have hp_hi : p ≤ 3 / 5 := by
      dsimp [p]; rw [div_le_div_iff₀ hm_pos (by norm_num)]
      have : 5 * (k : ℝ) ≤ 3 * (m : ℝ) := by exact_mod_cast (by omega : 5 * k ≤ 3 * m)
      linarith
    set rbar : ℝ := (∑ u : Fin m, (d u : ℝ)) / (m : ℝ)
    set Vp : ℝ := (∑ u : Fin m, ((d u : ℝ) - rbar) ^ 2) / (m : ℝ)
    have hrbar_eq : rbar = (r : ℝ) + p := by dsimp [rbar, p]; rw [hsum]; dsimp only [k]; field_simp [hm_pos.ne']
    have hVp_eq : Vp = p * (1 - p) := by
      change Vp = (k : ℝ) * ((m : ℝ) - (k : ℝ)) / (m : ℝ) ^ 2 at hVp_raw
      rw [hVp_raw]; dsimp [p]; field_simp [hm_pos.ne']
    have hVp_le : Vp ≤ 56 / 225 := by
      rw [hVp_eq]
      have : (56 / 225 : ℝ) - p * (1 - p) = (p - 8 / 15) * (p - 7 / 15) := by ring
      have h1 : 0 ≤ p - 8 / 15 := by linarith
      have h2' : 0 ≤ p - 7 / 15 := by linarith
      nlinarith only [this, h1, h2']
    set t : ℝ := Real.sqrt (r : ℝ)
    have ht2 : t ^ 2 = (r : ℝ) := Real.sq_sqrt hr_pos.le
    have ht_ge : (5 : ℝ) ≤ t := by
      have h25 : (5 : ℝ) ^ 2 ≤ (r : ℝ) := by norm_num; linarith
      have := Real.sqrt_le_sqrt h25
      rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5)] at this
    have hy_ge : 0 ≤ t - 5 := by linarith
    generalize hy_eq : t - 5 = y at hy_ge
    have ht_sub : t = 5 + y := by linarith
    have hr_sub : (r : ℝ) = (5 + y) ^ 2 := by rw [← ht2, ht_sub]
    set U : ℝ := (73 / 100 : ℝ) * (r : ℝ) + 3 / 2
    set s : ℝ := (11 / 20 : ℝ) * t
    set K : ℝ := 75 / 8
    set M : ℝ := (5 / 2 : ℝ) * (r : ℝ) + 3 / 5
    have hU_pos : 0 < U := by dsimp [U]; linarith
    have hs_pos : 0 < s := by dsimp [s]; linarith
    have hK_pos : 0 < K := by dsimp [K]; norm_num
    have hE_lb : (72 * (r : ℝ) + 64) / 25 ≤
        9 * rbar ^ 2 - ((m : ℝ) - 1) ^ 2 - 9 * ((m : ℝ) - 1) * Vp := by
      have hdiff : (9 * rbar ^ 2 - ((m : ℝ) - 1) ^ 2 - 9 * ((m : ℝ) - 1) * Vp) -
            (72 * (r : ℝ) + 64) / 25 =
          (3 / 5 : ℝ) * (p - 8 / 15) * (45 * p * (r : ℝ) + 15 * p + 9 * (r : ℝ) + 8) := by
        rw [hm_eq, hrbar_eq, hVp_eq]; ring
      have h1 : 0 ≤ p - 8 / 15 := by linarith
      have h2' : 0 ≤ 45 * p * (r : ℝ) + 15 * p + 9 * (r : ℝ) + 8 := by nlinarith only [hp_lo, hr_ge]
      nlinarith only [hdiff, h1, h2']
    have hE_pos : 0 < 9 * rbar ^ 2 - ((m : ℝ) - 1) ^ 2 - 9 * ((m : ℝ) - 1) * Vp := by linarith
    have hK_ge : 9 * ((m : ℝ) - 1) / (9 * rbar ^ 2 - ((m : ℝ) - 1) ^ 2 - 9 * ((m : ℝ) - 1) * Vp) ≤ K := by
      rw [div_le_iff₀ hE_pos]; dsimp only [K]; rw [hm_eq] at hE_lb ⊢; linarith only [hE_lb, hr_ge]
    set S2max : ℝ := (m : ℝ) * rbar - rbar ^ 2 - Vp
    have hS2_lin : S2max = 2 * (r : ℝ) ^ 2 + (r : ℝ) + (r : ℝ) * p := by
      dsimp only [S2max]; rw [hm_eq, hrbar_eq, hVp_eq]; ring
    have hS2_le_hi : S2max ≤ 2 * (r : ℝ) ^ 2 + (8 / 5 : ℝ) * (r : ℝ) := by
      rw [hS2_lin]; nlinarith only [hp_hi, hr_ge]
    have hU_conj : (S2max - ((m : ℝ) - 3) ^ 2 / K) / 2 ≤ U ^ 2 := by
      have hgap : U ^ 2 - ((2 * (r : ℝ) ^ 2 + (8 / 5 : ℝ) * (r : ℝ)) - ((m : ℝ) - 3) ^ 2 / K) / 2 =
          (387 * y ^ 4 + 7740 * y ^ 3 + 80550 * y ^ 2 + 418500 * y + 878275) / 30000 := by
        dsimp only [U, K]; rw [hm_eq, hr_sub]; ring
      have hpos : 0 < (387 * y ^ 4 + 7740 * y ^ 3 + 80550 * y ^ 2 + 418500 * y + 878275) / 30000 := by
        positivity
      linarith only [hS2_le_hi, hgap, hpos]
    have hU_real : ((m : ℝ) * rbar - 2 * rbar ^ 2) / 2 ≤ U ^ 2 := by
      have hdec : (m : ℝ) * rbar - 2 * rbar ^ 2 ≤ (m : ℝ) * ((r : ℝ) + 8 / 15) - 2 * ((r : ℝ) + 8 / 15) ^ 2 := by
        have hid : ((m : ℝ) * ((r : ℝ) + 8 / 15) - 2 * ((r : ℝ) + 8 / 15) ^ 2) - ((m : ℝ) * rbar - 2 * rbar ^ 2) =
            (p - 8 / 15) * ((r : ℝ) + 2 * p + 1 / 15) := by rw [hm_eq, hrbar_eq]; ring
        have h1 : 0 ≤ p - 8 / 15 := by linarith
        have h2' : 0 ≤ (r : ℝ) + 2 * p + 1 / 15 := by linarith
        nlinarith only [hid, h1, h2']
      have hgap : U ^ 2 - ((m : ℝ) * ((r : ℝ) + 8 / 15) - 2 * ((r : ℝ) + 8 / 15) ^ 2) / 2 =
          (2961 * y ^ 4 + 59220 * y ^ 3 + 620250 * y ^ 2 + 3241500 * y + 6457225) / 90000 := by
        dsimp only [U]; rw [hm_eq, hr_sub]; ring
      have hpos : 0 < (2961 * y ^ 4 + 59220 * y ^ 3 + 620250 * y ^ 2 + 3241500 * y + 6457225) / 90000 := by
        positivity
      linarith only [hdec, hgap, hpos]
    have hM_ge : rbar + Real.sqrt S2max ≤ M := by
      have hMr : 0 ≤ M - rbar := by dsimp only [M]; rw [hrbar_eq]; linarith
      have hS2_le_sq : S2max ≤ (M - rbar) ^ 2 := by
        have hMr1 : (M - ((r : ℝ) + 3 / 5)) ^ 2 ≤ (M - rbar) ^ 2 := by
          have h1 : 0 ≤ M - ((r : ℝ) + 3 / 5) := by dsimp only [M]; linarith
          have h2' : M - ((r : ℝ) + 3 / 5) ≤ M - rbar := by rw [hrbar_eq]; linarith
          nlinarith only [h1, h2']
        have hgap : (M - ((r : ℝ) + 3 / 5)) ^ 2 - (2 * (r : ℝ) ^ 2 + (8 / 5 : ℝ) * (r : ℝ)) =
            (1 / 4 : ℝ) * y ^ 4 + 5 * y ^ 3 + (359 / 10 : ℝ) * y ^ 2 + 109 * y + 465 / 4 := by
          dsimp only [M]; rw [hr_sub]; ring
        have hpos : 0 ≤ (1 / 4 : ℝ) * y ^ 4 + 5 * y ^ 3 + (359 / 10 : ℝ) * y ^ 2 +
            109 * y + 465 / 4 := by positivity
        linarith only [hS2_le_hi, hMr1, hgap, hpos]
      have hsq := Real.sqrt_le_sqrt hS2_le_sq
      rw [Real.sqrt_sq hMr] at hsq
      linarith only [hsq]
    have hbound := P.irregular_cubic_schur_conj_tr2_bound U s K M hU_pos hs_pos hK_pos
      hE_pos hK_ge hU_conj hU_real hM_ge
    dsimp only at hbound
    set cR : ℝ := (2 * U ^ 3 + 4 * U ^ 2 * s + 6 * U * s ^ 2 + 3 * s ^ 3) / (2 * (U + s) ^ 2)
    set c1 : ℝ := -(s ^ 2 * (4 * U ^ 3 + 3 * U ^ 2 * s + 2 * U * s ^ 2 + s ^ 3)) / (2 * (U + s) ^ 2)
    set cinv : ℝ := U ^ 2 * s ^ 4 * (2 * U + s) / (2 * (U + s) ^ 2)
    have hmono_p : ((r : ℝ) + 8 / 15) ^ 3 - cR * (2 * (r : ℝ) ^ 2 + (23 / 15 : ℝ) * (r : ℝ)) ≤
        rbar ^ 3 - cR * S2max := by
      have hderiv_eq : 3 * ((r : ℝ) + 8 / 15) ^ 2 - cR * (r : ℝ) =
          (7258098 * y ^ 8 + 301260780 * y ^ 7 + 5500192230 * y ^ 6 + 57679709625 * y ^ 5 +
            379948131323 * y ^ 4 + 1609624324070 * y ^ 3 + 4282336561700 * y ^ 2 +
            6541040593125 * y + 4391651765625) /
          (600 * (73 * y ^ 2 + 785 * y + 2250) ^ 2) := by
        dsimp only [cR, U, s]; rw [hr_sub, ht_sub]
        have h1 : 73 * y ^ 2 + 785 * y + 2250 ≠ 0 := by positivity
        have h2' : (73 / 100 : ℝ) * (5 + y) ^ 2 + 3 / 2 + 11 / 20 * (5 + y) ≠ 0 := by positivity
        field_simp [h1, h2']; ring
      have hderiv_pos : 0 ≤ 3 * ((r : ℝ) + 8 / 15) ^ 2 - cR * (r : ℝ) := by rw [hderiv_eq]; positivity
      have hid : (rbar ^ 3 - cR * S2max) - (((r : ℝ) + 8 / 15) ^ 3 - cR * (2 * (r : ℝ) ^ 2 + (23 / 15 : ℝ) * (r : ℝ))) =
          (p - 8 / 15) * ((3 * ((r : ℝ) + 8 / 15) ^ 2 - cR * (r : ℝ)) +
            3 * ((r : ℝ) + 8 / 15) * (p - 8 / 15) + (p - 8 / 15) ^ 2) := by
        rw [hrbar_eq, hS2_lin]; ring
      have hp_sub : 0 ≤ p - 8 / 15 := by linarith
      have hnn : 0 ≤ (p - 8 / 15) * ((3 * ((r : ℝ) + 8 / 15) ^ 2 - cR * (r : ℝ)) +
          3 * ((r : ℝ) + 8 / 15) * (p - 8 / 15) + (p - 8 / 15) ^ 2) :=
        mul_nonneg hp_sub (add_nonneg (add_nonneg hderiv_pos
          (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hp_sub)) (sq_nonneg _))
      linarith only [hid, hnn]
    have hVp_term : 9 * M ^ 2 * Vp / (4 * U) ≤ 9 * M ^ 2 * (56 / 225 : ℝ) / (4 * U) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hVp_le (mul_nonneg (by norm_num) (sq_nonneg M)))
        (mul_nonneg (by norm_num) hU_pos.le)
    have hmain_pos : 0 < ((r : ℝ) + 8 / 15) ^ 3 - cR * (2 * (r : ℝ) ^ 2 + (23 / 15 : ℝ) * (r : ℝ)) -
        ((m : ℝ) - 1) * c1 - cinv * K - 9 * M ^ 2 * (56 / 225 : ℝ) / (4 * U) := by
      have hgap : ((r : ℝ) + 8 / 15) ^ 3 - cR * (2 * (r : ℝ) ^ 2 + (23 / 15 : ℝ) * (r : ℝ)) -
          ((m : ℝ) - 1) * c1 - cinv * K - 9 * M ^ 2 * (56 / 225 : ℝ) / (4 * U) =
          (25673919937470 * y ^ 12 + 1521034593096105 * y ^ 11 + 41170732315562115 * y ^ 10 +
           672686635302754425 * y ^ 9 + 7380315067148927325 * y ^ 8 + 57182624065146120750 * y ^ 7 +
           320042420330351467930 * y ^ 6 + 1299080628608040986750 * y ^ 5 +
           3775074423456013830300 * y ^ 4 + 7593352107437157427625 * y ^ 3 +
           9885700370544790691875 * y ^ 2 + 7261471859385500015625 * y +
           2117799729785366015625) /
          (276480000 * (73 * y ^ 2 + 730 * y + 1975) * (73 * y ^ 2 + 785 * y + 2250) ^ 2) := by
        dsimp only [cR, c1, cinv, U, s, K, M]; rw [hm_eq, hr_sub, ht_sub]
        have h1 : 73 * y ^ 2 + 730 * y + 1975 ≠ 0 := by positivity
        have h2' : 73 * y ^ 2 + 785 * y + 2250 ≠ 0 := by positivity
        have h3 : (73 / 100 : ℝ) * (5 + y) ^ 2 + 3 / 2 ≠ 0 := by positivity
        have h4 : (73 / 100 : ℝ) * (5 + y) ^ 2 + 3 / 2 + 11 / 20 * (5 + y) ≠ 0 := by positivity
        field_simp [h1, h2', h3, h4]; ring
      rw [hgap]; positivity
    change rbar ^ 3 - cR * S2max - ((m : ℝ) - 1) * c1 - cinv * K - 9 * M ^ 2 * Vp / (4 * U) ≤ 0 at hbound
    linarith only [hbound, hmono_p, hVp_term, hmain_pos]

theorem PurePSDCriticalObstruction.no_twoLevel_outDeg_3r_add_one_of_eight_fifteenths {m r : ℕ}
    (P : PurePSDCriticalObstruction 3 m) (hm : m = 3 * r + 1) (hr : 25 ≤ r)
    (h2 : let _ := P.decAdj; ∀ u : Fin m, (outN P.adj u).card = r ∨ (outN P.adj u).card = r + 1)
    (hk : let _ := P.decAdj; 8 * m ≤ 15 * (Finset.univ.filter fun u : Fin m => (outN P.adj u).card = r + 1).card) :
    False :=
  P.toPurePSDCriticalCore.no_twoLevel_outDeg_3r_add_one_of_eight_fifteenths hm hr h2 hk

/-- **Theorem E15c (`m = 3r + 1`, `r ≥ 36`, `13m ≤ 25k`, i.e. `p ≥ 13/25 = 0.52`!):** -/
theorem PurePSDCriticalCore.no_twoLevel_outDeg_3r_add_one_of_thirteen_twentyfifths {m r : ℕ}
    (P : PurePSDCriticalCore 3 m) (hm : m = 3 * r + 1) (hr : 36 ≤ r)
    (h2 : let _ := P.decAdj; ∀ u : Fin m, (outN P.adj u).card = r ∨ (outN P.adj u).card = r + 1)
    (hk : let _ := P.decAdj; 13 * m ≤ 25 * (Finset.univ.filter fun u : Fin m => (outN P.adj u).card = r + 1).card) :
    False := by
  let _ := P.decAdj
  dsimp only at h2 hk
  let d : Fin m → ℕ := fun u => (outN P.adj u).card
  let k : ℕ := (Finset.univ.filter fun u : Fin m => d u = r + 1).card
  by_cases hhi : 3 * m ≤ 5 * k
  · exact P.no_twoLevel_outDeg_3r_add_one_of_three_fifths hm (by omega) h2 hhi
  · push Not at hhi
    have hm0 : 0 < m := by omega
    have hm_eq : (m : ℝ) = 3 * (r : ℝ) + 1 := by exact_mod_cast hm
    have hr_ge : (36 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
    have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
    obtain ⟨hsum, hVp_raw⟩ := twoLevel_outDeg_stats hm0 d h2
    set p : ℝ := (k : ℝ) / (m : ℝ)
    have hp_lo : (13 / 25 : ℝ) ≤ p := by
      dsimp [p]; rw [div_le_div_iff₀ (by norm_num) hm_pos]
      have : (13 * m : ℝ) ≤ 25 * (k : ℝ) := by exact_mod_cast hk
      linarith
    have hp_hi : p ≤ 3 / 5 := by
      dsimp [p]; rw [div_le_div_iff₀ hm_pos (by norm_num)]
      have : 5 * (k : ℝ) ≤ 3 * (m : ℝ) := by exact_mod_cast (by omega : 5 * k ≤ 3 * m)
      linarith
    set rbar : ℝ := (∑ u : Fin m, (d u : ℝ)) / (m : ℝ)
    set Vp : ℝ := (∑ u : Fin m, ((d u : ℝ) - rbar) ^ 2) / (m : ℝ)
    have hrbar_eq : rbar = (r : ℝ) + p := by dsimp [rbar, p]; rw [hsum]; dsimp only [k]; field_simp [hm_pos.ne']
    have hVp_eq : Vp = p * (1 - p) := by
      change Vp = (k : ℝ) * ((m : ℝ) - (k : ℝ)) / (m : ℝ) ^ 2 at hVp_raw
      rw [hVp_raw]; dsimp [p]; field_simp [hm_pos.ne']
    have hVp_le : Vp ≤ 156 / 625 := by
      rw [hVp_eq]
      have : (156 / 625 : ℝ) - p * (1 - p) = (p - 13 / 25) * (p - 12 / 25) := by ring
      have h1 : 0 ≤ p - 13 / 25 := by linarith
      have h2' : 0 ≤ p - 12 / 25 := by linarith
      nlinarith only [this, h1, h2']
    set t : ℝ := Real.sqrt (r : ℝ)
    have ht2 : t ^ 2 = (r : ℝ) := Real.sq_sqrt hr_pos.le
    have ht_ge : (6 : ℝ) ≤ t := by
      have h36 : (6 : ℝ) ^ 2 ≤ (r : ℝ) := by norm_num; linarith
      have := Real.sqrt_le_sqrt h36
      rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 6)] at this
    have hy_ge : 0 ≤ t - 6 := by linarith
    generalize hy_eq : t - 6 = y at hy_ge
    have ht_sub : t = 6 + y := by linarith
    have hr_sub : (r : ℝ) = (6 + y) ^ 2 := by rw [← ht2, ht_sub]
    set U : ℝ := (19 / 25 : ℝ) * (r : ℝ) + 3 / 2
    set s : ℝ := (11 / 20 : ℝ) * t
    set K : ℝ := 1875 / 182
    set M : ℝ := (5 / 2 : ℝ) * (r : ℝ) + 3 / 5
    have hU_pos : 0 < U := by dsimp [U]; linarith
    have hs_pos : 0 < s := by dsimp [s]; linarith
    have hK_pos : 0 < K := by dsimp [K]; norm_num
    have hE_lb : (1638 * (r : ℝ) + 1521) / 625 ≤
        9 * rbar ^ 2 - ((m : ℝ) - 1) ^ 2 - 9 * ((m : ℝ) - 1) * Vp := by
      have hdiff : (9 * rbar ^ 2 - ((m : ℝ) - 1) ^ 2 - 9 * ((m : ℝ) - 1) * Vp) -
            (1638 * (r : ℝ) + 1521) / 625 =
          (9 / 25 : ℝ) * (p - 13 / 25) * (75 * p * (r : ℝ) + 25 * p + 14 * (r : ℝ) + 13) := by
        rw [hm_eq, hrbar_eq, hVp_eq]; ring
      have h1 : 0 ≤ p - 13 / 25 := by linarith
      have h2' : 0 ≤ 75 * p * (r : ℝ) + 25 * p + 14 * (r : ℝ) + 13 := by nlinarith only [hp_lo, hr_ge]
      nlinarith only [hdiff, h1, h2']
    have hE_pos : 0 < 9 * rbar ^ 2 - ((m : ℝ) - 1) ^ 2 - 9 * ((m : ℝ) - 1) * Vp := by linarith
    have hK_ge : 9 * ((m : ℝ) - 1) / (9 * rbar ^ 2 - ((m : ℝ) - 1) ^ 2 - 9 * ((m : ℝ) - 1) * Vp) ≤ K := by
      rw [div_le_iff₀ hE_pos]; dsimp only [K]; rw [hm_eq] at hE_lb ⊢; linarith only [hE_lb, hr_ge]
    set S2max : ℝ := (m : ℝ) * rbar - rbar ^ 2 - Vp
    have hS2_lin : S2max = 2 * (r : ℝ) ^ 2 + (r : ℝ) + (r : ℝ) * p := by
      dsimp only [S2max]; rw [hm_eq, hrbar_eq, hVp_eq]; ring
    have hS2_le_hi : S2max ≤ 2 * (r : ℝ) ^ 2 + (8 / 5 : ℝ) * (r : ℝ) := by
      rw [hS2_lin]; nlinarith only [hp_hi, hr_ge]
    have hU_conj : (S2max - ((m : ℝ) - 3) ^ 2 / K) / 2 ≤ U ^ 2 := by
      have hgap : U ^ 2 - ((2 * (r : ℝ) ^ 2 + (8 / 5 : ℝ) * (r : ℝ)) - ((m : ℝ) - 3) ^ 2 / K) / 2 =
          (108 * y ^ 4 + 2592 * y ^ 3 + 30060 * y ^ 2 + 174096 * y + 400651) / 7500 := by
        dsimp only [U, K]; rw [hm_eq, hr_sub]; ring
      have hpos : 0 < (108 * y ^ 4 + 2592 * y ^ 3 + 30060 * y ^ 2 + 174096 * y + 400651) / 7500 := by
        positivity
      linarith only [hS2_le_hi, hgap, hpos]
    have hU_real : ((m : ℝ) * rbar - 2 * rbar ^ 2) / 2 ≤ U ^ 2 := by
      have hdec : (m : ℝ) * rbar - 2 * rbar ^ 2 ≤ (m : ℝ) * ((r : ℝ) + 13 / 25) - 2 * ((r : ℝ) + 13 / 25) ^ 2 := by
        have hid : ((m : ℝ) * ((r : ℝ) + 13 / 25) - 2 * ((r : ℝ) + 13 / 25) ^ 2) - ((m : ℝ) * rbar - 2 * rbar ^ 2) =
            (p - 13 / 25) * ((r : ℝ) + 2 * p + 1 / 25) := by rw [hm_eq, hrbar_eq]; ring
        have h1 : 0 ≤ p - 13 / 25 := by linarith
        have h2' : 0 ≤ (r : ℝ) + 2 * p + 1 / 25 := by linarith
        nlinarith only [hid, h1, h2']
      have hgap : U ^ 2 - ((m : ℝ) * ((r : ℝ) + 13 / 25) - 2 * ((r : ℝ) + 13 / 25) ^ 2) / 2 =
          (194 * y ^ 4 + 4656 * y ^ 3 + 47004 * y ^ 2 + 228816 * y + 440675) / 2500 := by
        dsimp only [U]; rw [hm_eq, hr_sub]; ring
      have hpos : 0 < (194 * y ^ 4 + 4656 * y ^ 3 + 47004 * y ^ 2 + 228816 * y + 440675) / 2500 := by
        positivity
      linarith only [hdec, hgap, hpos]
    have hM_ge : rbar + Real.sqrt S2max ≤ M := by
      have hMr : 0 ≤ M - rbar := by dsimp only [M]; rw [hrbar_eq]; linarith
      have hS2_le_sq : S2max ≤ (M - rbar) ^ 2 := by
        have hMr1 : (M - ((r : ℝ) + 3 / 5)) ^ 2 ≤ (M - rbar) ^ 2 := by
          have h1 : 0 ≤ M - ((r : ℝ) + 3 / 5) := by dsimp only [M]; linarith
          have h2' : M - ((r : ℝ) + 3 / 5) ≤ M - rbar := by rw [hrbar_eq]; linarith
          nlinarith only [h1, h2']
        have hgap : (M - ((r : ℝ) + 3 / 5)) ^ 2 - (2 * (r : ℝ) ^ 2 + (8 / 5 : ℝ) * (r : ℝ)) =
            (1 / 4 : ℝ) * y ^ 4 + 6 * y ^ 3 + (262 / 5 : ℝ) * y ^ 2 + (984 / 5 : ℝ) * y + 1332 / 5 := by
          dsimp only [M]; rw [hr_sub]; ring
        have hpos : 0 ≤ (1 / 4 : ℝ) * y ^ 4 + 6 * y ^ 3 + (262 / 5 : ℝ) * y ^ 2 +
            (984 / 5 : ℝ) * y + 1332 / 5 := by positivity
        linarith only [hS2_le_hi, hMr1, hgap, hpos]
      have hsq := Real.sqrt_le_sqrt hS2_le_sq
      rw [Real.sqrt_sq hMr] at hsq
      linarith only [hsq]
    have hbound := P.irregular_cubic_schur_conj_tr2_bound U s K M hU_pos hs_pos hK_pos
      hE_pos hK_ge hU_conj hU_real hM_ge
    dsimp only at hbound
    set cR : ℝ := (2 * U ^ 3 + 4 * U ^ 2 * s + 6 * U * s ^ 2 + 3 * s ^ 3) / (2 * (U + s) ^ 2)
    set c1 : ℝ := -(s ^ 2 * (4 * U ^ 3 + 3 * U ^ 2 * s + 2 * U * s ^ 2 + s ^ 3)) / (2 * (U + s) ^ 2)
    set cinv : ℝ := U ^ 2 * s ^ 4 * (2 * U + s) / (2 * (U + s) ^ 2)
    have hmono_p : ((r : ℝ) + 13 / 25) ^ 3 - cR * (2 * (r : ℝ) ^ 2 + (38 / 25 : ℝ) * (r : ℝ)) ≤
        rbar ^ 3 - cR * S2max := by
      have hderiv_eq : 3 * ((r : ℝ) + 13 / 25) ^ 2 - cR * (r : ℝ) =
          (64691200 * y ^ 8 + 3198809600 * y ^ 7 + 69454309200 * y ^ 6 + 864799866675 * y ^ 5 +
            6753323179206 * y ^ 4 + 33866755331304 * y ^ 3 + 106502316301176 * y ^ 2 +
            192016168794864 * y + 151955131333536) /
          (5000 * (76 * y ^ 2 + 967 * y + 3216) ^ 2) := by
        dsimp only [cR, U, s]; rw [hr_sub, ht_sub]
        have h1 : 76 * y ^ 2 + 967 * y + 3216 ≠ 0 := by positivity
        have h2' : (19 / 25 : ℝ) * (6 + y) ^ 2 + 3 / 2 + 11 / 20 * (6 + y) ≠ 0 := by positivity
        field_simp [h1, h2']; ring
      have hderiv_pos : 0 ≤ 3 * ((r : ℝ) + 13 / 25) ^ 2 - cR * (r : ℝ) := by rw [hderiv_eq]; positivity
      have hid : (rbar ^ 3 - cR * S2max) - (((r : ℝ) + 13 / 25) ^ 3 - cR * (2 * (r : ℝ) ^ 2 + (38 / 25 : ℝ) * (r : ℝ))) =
          (p - 13 / 25) * ((3 * ((r : ℝ) + 13 / 25) ^ 2 - cR * (r : ℝ)) +
            3 * ((r : ℝ) + 13 / 25) * (p - 13 / 25) + (p - 13 / 25) ^ 2) := by
        rw [hrbar_eq, hS2_lin]; ring
      have hp_sub : 0 ≤ p - 13 / 25 := by linarith
      have hnn : 0 ≤ (p - 13 / 25) * ((3 * ((r : ℝ) + 13 / 25) ^ 2 - cR * (r : ℝ)) +
          3 * ((r : ℝ) + 13 / 25) * (p - 13 / 25) + (p - 13 / 25) ^ 2) :=
        mul_nonneg hp_sub (add_nonneg (add_nonneg hderiv_pos
          (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hp_sub)) (sq_nonneg _))
      linarith only [hid, hnn]
    have hVp_term : 9 * M ^ 2 * Vp / (4 * U) ≤ 9 * M ^ 2 * (156 / 625 : ℝ) / (4 * U) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hVp_le (mul_nonneg (by norm_num) (sq_nonneg M)))
        (mul_nonneg (by norm_num) hU_pos.le)
    have hmain_pos : 0 < ((r : ℝ) + 13 / 25) ^ 3 - cR * (2 * (r : ℝ) ^ 2 + (38 / 25 : ℝ) * (r : ℝ)) -
        ((m : ℝ) - 1) * c1 - cinv * K - 9 * M ^ 2 * (156 / 625 : ℝ) / (4 * U) := by
      have hgap : ((r : ℝ) + 13 / 25) ^ 3 - cR * (2 * (r : ℝ) ^ 2 + (38 / 25 : ℝ) * (r : ℝ)) -
          ((m : ℝ) - 1) * c1 - cinv * K - 9 * M ^ 2 * (156 / 625 : ℝ) / (4 * U) =
          (45678778043200 * y ^ 12 + 3204762931267400 * y ^ 11 + 102360429259699600 * y ^ 10 +
           1965392607680309500 * y ^ 9 + 25214814676394766600 * y ^ 8 +
           227041222396515373950 * y ^ 7 + 1464779123766011446124 * y ^ 6 +
           6775618242942444215929 * y ^ 5 + 22047664235364331963010 * y ^ 4 +
           48182814600717538447080 * y ^ 3 + 64091484246937445884560 * y ^ 2 +
           40609517017486157726544 * y + 2888187193283430209184) /
          (1456000000 * (38 * y ^ 2 + 456 * y + 1443) * (76 * y ^ 2 + 967 * y + 3216) ^ 2) := by
        dsimp only [cR, c1, cinv, U, s, K, M]; rw [hm_eq, hr_sub, ht_sub]
        have h1 : 38 * y ^ 2 + 456 * y + 1443 ≠ 0 := by positivity
        have h2' : 76 * y ^ 2 + 967 * y + 3216 ≠ 0 := by positivity
        have h3 : (19 / 25 : ℝ) * (6 + y) ^ 2 + 3 / 2 ≠ 0 := by positivity
        have h4 : (19 / 25 : ℝ) * (6 + y) ^ 2 + 3 / 2 + 11 / 20 * (6 + y) ≠ 0 := by positivity
        field_simp [h1, h2', h3, h4]; ring
      rw [hgap]; positivity
    change rbar ^ 3 - cR * S2max - ((m : ℝ) - 1) * c1 - cinv * K - 9 * M ^ 2 * Vp / (4 * U) ≤ 0 at hbound
    linarith only [hbound, hmono_p, hVp_term, hmain_pos]

theorem PurePSDCriticalObstruction.no_twoLevel_outDeg_3r_add_one_of_thirteen_twentyfifths {m r : ℕ}
    (P : PurePSDCriticalObstruction 3 m) (hm : m = 3 * r + 1) (hr : 36 ≤ r)
    (h2 : let _ := P.decAdj; ∀ u : Fin m, (outN P.adj u).card = r ∨ (outN P.adj u).card = r + 1)
    (hk : let _ := P.decAdj; 13 * m ≤ 25 * (Finset.univ.filter fun u : Fin m => (outN P.adj u).card = r + 1).card) :
    False :=
  P.toPurePSDCriticalCore.no_twoLevel_outDeg_3r_add_one_of_thirteen_twentyfifths hm hr h2 hk

/-- **Theorem E15d (`m = 3r + 2`, `r ≥ 36`, `25s ≤ 6m`, i.e. `p ≥ 19/25 = 0.76` — BELOW OLD `0.7676` WALL!):** -/
theorem PurePSDCriticalCore.no_twoLevel_outDeg_3r_add_two_of_nineteen_twentyfifths {m r : ℕ}
    (P : PurePSDCriticalCore 3 m) (hm : m = 3 * r + 2) (hr : 36 ≤ r)
    (h2 : let _ := P.decAdj; ∀ u : Fin m, (outN P.adj u).card = r ∨ (outN P.adj u).card = r + 1)
    (hs : let _ := P.decAdj; 25 * (Finset.univ.filter fun u : Fin m => (outN P.adj u).card = r).card ≤ 6 * m) :
    False := by
  let _ := P.decAdj
  dsimp only at h2 hs
  let d : Fin m → ℕ := fun u => (outN P.adj u).card
  let k : ℕ := (Finset.univ.filter fun u : Fin m => d u = r + 1).card
  let sv : ℕ := (Finset.univ.filter fun u : Fin m => d u = r).card
  change 25 * sv ≤ 6 * m at hs
  by_cases hhi : 5 * sv ≤ m
  · exact P.no_twoLevel_outDeg_3r_add_two_of_four_fifths hm (by omega) h2 hhi
  · push Not at hhi
    have hm0 : 0 < m := by omega
    have hm_eq : (m : ℝ) = 3 * (r : ℝ) + 2 := by exact_mod_cast hm
    have hr_ge : (36 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
    have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
    have hks : k + sv = m := by
      have hdisj : Disjoint (Finset.univ.filter fun u : Fin m => d u = r + 1)
          (Finset.univ.filter fun u : Fin m => d u = r) :=
        Finset.disjoint_filter.mpr fun u _ h1 h2' => by omega
      have hunion : (Finset.univ.filter fun u : Fin m => d u = r + 1) ∪
          (Finset.univ.filter fun u : Fin m => d u = r) = Finset.univ := by
        ext u; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        rcases h2 u with h | h
        · exact Or.inr h
        · exact Or.inl h
      change (Finset.univ.filter fun u : Fin m => d u = r + 1).card +
          (Finset.univ.filter fun u : Fin m => d u = r).card = m
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    obtain ⟨hsum, hVp_raw⟩ := twoLevel_outDeg_stats hm0 d h2
    set p : ℝ := (k : ℝ) / (m : ℝ)
    have hp_lo : (19 / 25 : ℝ) ≤ p := by
      dsimp [p]; rw [div_le_div_iff₀ (by norm_num) hm_pos]
      have : 19 * (m : ℝ) ≤ 25 * (k : ℝ) := by exact_mod_cast (by omega : 19 * m ≤ 25 * k)
      linarith
    have hp_hi : p ≤ 4 / 5 := by
      dsimp [p]; rw [div_le_div_iff₀ hm_pos (by norm_num)]
      have : 5 * (k : ℝ) ≤ 4 * (m : ℝ) := by exact_mod_cast (by omega : 5 * k ≤ 4 * m)
      linarith
    set rbar : ℝ := (∑ u : Fin m, (d u : ℝ)) / (m : ℝ)
    set Vp : ℝ := (∑ u : Fin m, ((d u : ℝ) - rbar) ^ 2) / (m : ℝ)
    have hrbar_eq : rbar = (r : ℝ) + p := by dsimp [rbar, p]; rw [hsum]; dsimp only [k]; field_simp [hm_pos.ne']
    have hVp_eq : Vp = p * (1 - p) := by
      change Vp = (k : ℝ) * ((m : ℝ) - (k : ℝ)) / (m : ℝ) ^ 2 at hVp_raw
      rw [hVp_raw]; dsimp [p]; field_simp [hm_pos.ne']
    have hVp_le : Vp ≤ 114 / 625 := by
      rw [hVp_eq]
      have : (114 / 625 : ℝ) - p * (1 - p) = (p - 19 / 25) * (p - 6 / 25) := by ring
      have h1 : 0 ≤ p - 19 / 25 := by linarith
      have h2' : 0 ≤ p - 6 / 25 := by linarith
      nlinarith only [this, h1, h2']
    set t : ℝ := Real.sqrt (r : ℝ)
    have ht2 : t ^ 2 = (r : ℝ) := Real.sq_sqrt hr_pos.le
    have ht_ge : (6 : ℝ) ≤ t := by
      have h36 : (6 : ℝ) ^ 2 ≤ (r : ℝ) := by norm_num; linarith
      have := Real.sqrt_le_sqrt h36
      rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 6)] at this
    have hy_ge : 0 ≤ t - 6 := by linarith
    generalize hy_eq : t - 6 = y at hy_ge
    have ht_sub : t = 6 + y := by linarith
    have hr_sub : (r : ℝ) = (6 + y) ^ 2 := by rw [← ht2, ht_sub]
    set U : ℝ := (3 / 4 : ℝ) * (r : ℝ) + 2
    set s : ℝ := (11 / 20 : ℝ) * t
    set K : ℝ := 5625 / 574
    set M : ℝ := (5 / 2 : ℝ) * (r : ℝ) + 2
    have hU_pos : 0 < U := by dsimp [U]; linarith
    have hs_pos : 0 < s := by dsimp [s]; linarith
    have hK_pos : 0 < K := by dsimp [K]; norm_num
    have hE_lb : (1722 * (r : ℝ) + 1598) / 625 ≤
        9 * rbar ^ 2 - ((m : ℝ) - 1) ^ 2 - 9 * ((m : ℝ) - 1) * Vp := by
      have hdiff : (9 * rbar ^ 2 - ((m : ℝ) - 1) ^ 2 - 9 * ((m : ℝ) - 1) * Vp) -
            (1722 * (r : ℝ) + 1598) / 625 =
          (9 / 25 : ℝ) * (p - 19 / 25) * (75 * p * (r : ℝ) + 50 * p + 32 * (r : ℝ) + 13) := by
        rw [hm_eq, hrbar_eq, hVp_eq]; ring
      have h1 : 0 ≤ p - 19 / 25 := by linarith
      have h2' : 0 ≤ 75 * p * (r : ℝ) + 50 * p + 32 * (r : ℝ) + 13 := by nlinarith only [hp_lo, hr_ge]
      nlinarith only [hdiff, h1, h2']
    have hE_pos : 0 < 9 * rbar ^ 2 - ((m : ℝ) - 1) ^ 2 - 9 * ((m : ℝ) - 1) * Vp := by linarith
    have hK_ge : 9 * ((m : ℝ) - 1) / (9 * rbar ^ 2 - ((m : ℝ) - 1) ^ 2 - 9 * ((m : ℝ) - 1) * Vp) ≤ K := by
      rw [div_le_iff₀ hE_pos]; dsimp only [K]; rw [hm_eq] at hE_lb ⊢; linarith only [hE_lb, hr_ge]
    set S2max : ℝ := (m : ℝ) * rbar - rbar ^ 2 - Vp
    have hS2_lin : S2max = 2 * (r : ℝ) ^ 2 + 2 * (r : ℝ) + ((r : ℝ) + 1) * p := by
      dsimp only [S2max]; rw [hm_eq, hrbar_eq, hVp_eq]; ring
    have hS2_le_hi : S2max ≤ 2 * (r : ℝ) ^ 2 + (14 / 5 : ℝ) * (r : ℝ) + 4 / 5 := by
      rw [hS2_lin]; nlinarith only [hp_hi, hr_ge]
    have hU_conj : (S2max - ((m : ℝ) - 3) ^ 2 / K) / 2 ≤ U ^ 2 := by
      have hgap : U ^ 2 - ((2 * (r : ℝ) ^ 2 + (14 / 5 : ℝ) * (r : ℝ) + 4 / 5) - ((m : ℝ) - 3) ^ 2 / K) / 2 =
          (1953 * y ^ 4 + 46872 * y ^ 3 + 538296 * y ^ 2 + 3084768 * y + 7051808) / 90000 := by
        dsimp only [U, K]; rw [hm_eq, hr_sub]; ring
      have hpos : 0 < (1953 * y ^ 4 + 46872 * y ^ 3 + 538296 * y ^ 2 + 3084768 * y + 7051808) / 90000 := by
        positivity
      linarith only [hS2_le_hi, hgap, hpos]
    have hU_real : ((m : ℝ) * rbar - 2 * rbar ^ 2) / 2 ≤ U ^ 2 := by
      have hdec : (m : ℝ) * rbar - 2 * rbar ^ 2 ≤ (m : ℝ) * ((r : ℝ) + 19 / 25) - 2 * ((r : ℝ) + 19 / 25) ^ 2 := by
        have hid : ((m : ℝ) * ((r : ℝ) + 19 / 25) - 2 * ((r : ℝ) + 19 / 25) ^ 2) - ((m : ℝ) * rbar - 2 * rbar ^ 2) =
            (p - 19 / 25) * ((r : ℝ) + 2 * p - 12 / 25) := by rw [hm_eq, hrbar_eq]; ring
        have h1 : 0 ≤ p - 19 / 25 := by linarith
        have h2' : 0 ≤ (r : ℝ) + 2 * p - 12 / 25 := by linarith
        nlinarith only [hid, h1, h2']
      have hgap : U ^ 2 - ((m : ℝ) * ((r : ℝ) + 19 / 25) - 2 * ((r : ℝ) + 19 / 25) ^ 2) / 2 =
          (625 * y ^ 4 + 15000 * y ^ 3 + 158800 * y ^ 2 + 825600 * y + 1704976) / 10000 := by
        dsimp only [U]; rw [hm_eq, hr_sub]; ring
      have hpos : 0 < (625 * y ^ 4 + 15000 * y ^ 3 + 158800 * y ^ 2 + 825600 * y + 1704976) / 10000 := by
        positivity
      linarith only [hdec, hgap, hpos]
    have hM_ge : rbar + Real.sqrt S2max ≤ M := by
      have hMr : 0 ≤ M - rbar := by dsimp only [M]; rw [hrbar_eq]; linarith
      have hS2_le_sq : S2max ≤ (M - rbar) ^ 2 := by
        have hMr1 : (M - ((r : ℝ) + 4 / 5)) ^ 2 ≤ (M - rbar) ^ 2 := by
          have h1 : 0 ≤ M - ((r : ℝ) + 4 / 5) := by dsimp only [M]; linarith
          have h2' : M - ((r : ℝ) + 4 / 5) ≤ M - rbar := by rw [hrbar_eq]; linarith
          nlinarith only [h1, h2']
        have hgap : (M - ((r : ℝ) + 4 / 5)) ^ 2 - (2 * (r : ℝ) ^ 2 + (14 / 5 : ℝ) * (r : ℝ) + 4 / 5) =
            (1 / 4 : ℝ) * y ^ 4 + 6 * y ^ 3 + (274 / 5 : ℝ) * y ^ 2 + (1128 / 5 : ℝ) * y + 8836 / 25 := by
          dsimp only [M]; rw [hr_sub]; ring
        have hpos : 0 ≤ (1 / 4 : ℝ) * y ^ 4 + 6 * y ^ 3 + (274 / 5 : ℝ) * y ^ 2 +
            (1128 / 5 : ℝ) * y + 8836 / 25 := by positivity
        linarith only [hS2_le_hi, hMr1, hgap, hpos]
      have hsq := Real.sqrt_le_sqrt hS2_le_sq
      rw [Real.sqrt_sq hMr] at hsq
      linarith only [hsq]
    have hbound := P.irregular_cubic_schur_conj_tr2_bound U s K M hU_pos hs_pos hK_pos
      hE_pos hK_ge hU_conj hU_real hM_ge
    dsimp only at hbound
    set cR : ℝ := (2 * U ^ 3 + 4 * U ^ 2 * s + 6 * U * s ^ 2 + 3 * s ^ 3) / (2 * (U + s) ^ 2)
    set c1 : ℝ := -(s ^ 2 * (4 * U ^ 3 + 3 * U ^ 2 * s + 2 * U * s ^ 2 + s ^ 3)) / (2 * (U + s) ^ 2)
    set cinv : ℝ := U ^ 2 * s ^ 4 * (2 * U + s) / (2 * (U + s) ^ 2)
    have hmono_p : ((r : ℝ) + 19 / 25) ^ 3 - cR * (2 * (r : ℝ) ^ 2 + (69 / 25 : ℝ) * (r : ℝ) + 19 / 25) ≤
        rbar ^ 3 - cR * S2max := by
      have hderiv_eq : 3 * ((r : ℝ) + 19 / 25) ^ 2 - cR * ((r : ℝ) + 1) =
          (2531250 * y ^ 8 + 125212500 * y ^ 7 + 2723415000 * y ^ 6 + 34012677375 * y ^ 5 +
            266734048200 * y ^ 4 + 1344822125795 * y ^ 3 + 4256406078254 * y ^ 2 +
            7731103872308 * y + 6169142411624) /
          (5000 * (15 * y ^ 2 + 191 * y + 646) ^ 2) := by
        dsimp only [cR, U, s]; rw [hr_sub, ht_sub]
        have h1 : 15 * y ^ 2 + 191 * y + 646 ≠ 0 := by positivity
        have h2' : (3 / 4 : ℝ) * (6 + y) ^ 2 + 2 + 11 / 20 * (6 + y) ≠ 0 := by positivity
        field_simp [h1, h2']; ring
      have hderiv_pos : 0 ≤ 3 * ((r : ℝ) + 19 / 25) ^ 2 - cR * ((r : ℝ) + 1) := by rw [hderiv_eq]; positivity
      have hid : (rbar ^ 3 - cR * S2max) -
            (((r : ℝ) + 19 / 25) ^ 3 - cR * (2 * (r : ℝ) ^ 2 + (69 / 25 : ℝ) * (r : ℝ) + 19 / 25)) =
          (p - 19 / 25) * ((3 * ((r : ℝ) + 19 / 25) ^ 2 - cR * ((r : ℝ) + 1)) +
            3 * ((r : ℝ) + 19 / 25) * (p - 19 / 25) + (p - 19 / 25) ^ 2) := by
        rw [hrbar_eq, hS2_lin]; ring
      have hp_sub : 0 ≤ p - 19 / 25 := by linarith
      have hnn : 0 ≤ (p - 19 / 25) * ((3 * ((r : ℝ) + 19 / 25) ^ 2 - cR * ((r : ℝ) + 1)) +
          3 * ((r : ℝ) + 19 / 25) * (p - 19 / 25) + (p - 19 / 25) ^ 2) :=
        mul_nonneg hp_sub (add_nonneg (add_nonneg hderiv_pos
          (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hp_sub)) (sq_nonneg _))
      linarith only [hid, hnn]
    have hVp_term : 9 * M ^ 2 * Vp / (4 * U) ≤ 9 * M ^ 2 * (114 / 625 : ℝ) / (4 * U) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hVp_le (mul_nonneg (by norm_num) (sq_nonneg M)))
        (mul_nonneg (by norm_num) hU_pos.le)
    have hmain_pos : 0 < ((r : ℝ) + 19 / 25) ^ 3 - cR * (2 * (r : ℝ) ^ 2 + (69 / 25 : ℝ) * (r : ℝ) + 19 / 25) -
        ((m : ℝ) - 1) * c1 - cinv * K - 9 * M ^ 2 * (114 / 625 : ℝ) / (4 * U) := by
      have hgap : ((r : ℝ) + 19 / 25) ^ 3 - cR * (2 * (r : ℝ) ^ 2 + (69 / 25 : ℝ) * (r : ℝ) + 19 / 25) -
          ((m : ℝ) - 1) * c1 - cinv * K - 9 * M ^ 2 * (114 / 625 : ℝ) / (4 * U) =
          (2339614968750 * y ^ 12 + 165585192271875 * y ^ 11 + 5351022035553750 * y ^ 10 +
           104307291894319500 * y ^ 9 + 1364161530257743000 * y ^ 8 +
           12586797700974016000 * y ^ 7 + 83792332099073209600 * y ^ 6 +
           403957784981390321920 * y ^ 5 + 1391475556971457705984 * y ^ 4 +
           3308204203711596723456 * y ^ 3 + 5066546648276184447488 * y ^ 2 +
           4336222909043681813504 * y + 1434727700239659665408) /
          (18368000000 * (3 * y ^ 2 + 36 * y + 116) * (15 * y ^ 2 + 191 * y + 646) ^ 2) := by
        dsimp only [cR, c1, cinv, U, s, K, M]; rw [hm_eq, hr_sub, ht_sub]
        have h1 : 3 * y ^ 2 + 36 * y + 116 ≠ 0 := by positivity
        have h2' : 15 * y ^ 2 + 191 * y + 646 ≠ 0 := by positivity
        have h3 : (3 / 4 : ℝ) * (6 + y) ^ 2 + 2 ≠ 0 := by positivity
        have h4 : (3 / 4 : ℝ) * (6 + y) ^ 2 + 2 + 11 / 20 * (6 + y) ≠ 0 := by positivity
        field_simp [h1, h2', h3, h4]; ring
      rw [hgap]; positivity
    change rbar ^ 3 - cR * S2max - ((m : ℝ) - 1) * c1 - cinv * K - 9 * M ^ 2 * Vp / (4 * U) ≤ 0 at hbound
    linarith only [hbound, hmono_p, hVp_term, hmain_pos]

theorem PurePSDCriticalObstruction.no_twoLevel_outDeg_3r_add_two_of_nineteen_twentyfifths {m r : ℕ}
    (P : PurePSDCriticalObstruction 3 m) (hm : m = 3 * r + 2) (hr : 36 ≤ r)
    (h2 : let _ := P.decAdj; ∀ u : Fin m, (outN P.adj u).card = r ∨ (outN P.adj u).card = r + 1)
    (hs : let _ := P.decAdj; 25 * (Finset.univ.filter fun u : Fin m => (outN P.adj u).card = r).card ≤ 6 * m) :
    False :=
  P.toPurePSDCriticalCore.no_twoLevel_outDeg_3r_add_two_of_nineteen_twentyfifths hm hr h2 hs

/-- **Theorem E15e (`m = 3r + 2`, `r ≥ 100`, `4s ≤ m`, i.e. `p ≥ 3/4 = 0.75`!):** -/
theorem PurePSDCriticalCore.no_twoLevel_outDeg_3r_add_two_of_three_quarters {m r : ℕ}
    (P : PurePSDCriticalCore 3 m) (hm : m = 3 * r + 2) (hr : 100 ≤ r)
    (h2 : let _ := P.decAdj; ∀ u : Fin m, (outN P.adj u).card = r ∨ (outN P.adj u).card = r + 1)
    (hs : let _ := P.decAdj; 4 * (Finset.univ.filter fun u : Fin m => (outN P.adj u).card = r).card ≤ m) :
    False := by
  let _ := P.decAdj
  dsimp only at h2 hs
  let d : Fin m → ℕ := fun u => (outN P.adj u).card
  let k : ℕ := (Finset.univ.filter fun u : Fin m => d u = r + 1).card
  let sv : ℕ := (Finset.univ.filter fun u : Fin m => d u = r).card
  change 4 * sv ≤ m at hs
  by_cases hhi : 5 * sv ≤ m
  · exact P.no_twoLevel_outDeg_3r_add_two_of_four_fifths hm (by omega) h2 hhi
  · push Not at hhi
    have hm0 : 0 < m := by omega
    have hm_eq : (m : ℝ) = 3 * (r : ℝ) + 2 := by exact_mod_cast hm
    have hr_ge : (100 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
    have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
    have hks : k + sv = m := by
      have hdisj : Disjoint (Finset.univ.filter fun u : Fin m => d u = r + 1)
          (Finset.univ.filter fun u : Fin m => d u = r) :=
        Finset.disjoint_filter.mpr fun u _ h1 h2' => by omega
      have hunion : (Finset.univ.filter fun u : Fin m => d u = r + 1) ∪
          (Finset.univ.filter fun u : Fin m => d u = r) = Finset.univ := by
        ext u; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        rcases h2 u with h | h
        · exact Or.inr h
        · exact Or.inl h
      change (Finset.univ.filter fun u : Fin m => d u = r + 1).card +
          (Finset.univ.filter fun u : Fin m => d u = r).card = m
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    obtain ⟨hsum, hVp_raw⟩ := twoLevel_outDeg_stats hm0 d h2
    set p : ℝ := (k : ℝ) / (m : ℝ)
    have hp_lo : (3 / 4 : ℝ) ≤ p := by
      dsimp [p]; rw [div_le_div_iff₀ (by norm_num) hm_pos]
      have : 3 * (m : ℝ) ≤ 4 * (k : ℝ) := by exact_mod_cast (by omega : 3 * m ≤ 4 * k)
      linarith
    have hp_hi : p ≤ 4 / 5 := by
      dsimp [p]; rw [div_le_div_iff₀ hm_pos (by norm_num)]
      have : 5 * (k : ℝ) ≤ 4 * (m : ℝ) := by exact_mod_cast (by omega : 5 * k ≤ 4 * m)
      linarith
    set rbar : ℝ := (∑ u : Fin m, (d u : ℝ)) / (m : ℝ)
    set Vp : ℝ := (∑ u : Fin m, ((d u : ℝ) - rbar) ^ 2) / (m : ℝ)
    have hrbar_eq : rbar = (r : ℝ) + p := by dsimp [rbar, p]; rw [hsum]; dsimp only [k]; field_simp [hm_pos.ne']
    have hVp_eq : Vp = p * (1 - p) := by
      change Vp = (k : ℝ) * ((m : ℝ) - (k : ℝ)) / (m : ℝ) ^ 2 at hVp_raw
      rw [hVp_raw]; dsimp [p]; field_simp [hm_pos.ne']
    have hVp_le : Vp ≤ 3 / 16 := by
      rw [hVp_eq]
      have : (3 / 16 : ℝ) - p * (1 - p) = (p - 3 / 4) * (p - 1 / 4) := by ring
      have h1 : 0 ≤ p - 3 / 4 := by linarith
      have h2' : 0 ≤ p - 1 / 4 := by linarith
      nlinarith only [this, h1, h2']
    set t : ℝ := Real.sqrt (r : ℝ)
    have ht2 : t ^ 2 = (r : ℝ) := Real.sq_sqrt hr_pos.le
    have ht_ge : (10 : ℝ) ≤ t := by
      have h100 : (10 : ℝ) ^ 2 ≤ (r : ℝ) := by norm_num; linarith
      have := Real.sqrt_le_sqrt h100
      rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 10)] at this
    have hy_ge : 0 ≤ t - 10 := by linarith
    generalize hy_eq : t - 10 = y at hy_ge
    have ht_sub : t = 10 + y := by linarith
    have hr_sub : (r : ℝ) = (10 + y) ^ 2 := by rw [← ht2, ht_sub]
    set U : ℝ := (39 / 50 : ℝ) * (r : ℝ) + 2
    set s : ℝ := (1 / 2 : ℝ) * t
    set K : ℝ := 144 / 13
    set M : ℝ := (5 / 2 : ℝ) * (r : ℝ) + 2
    have hU_pos : 0 < U := by dsimp [U]; linarith
    have hs_pos : 0 < s := by dsimp [s]; linarith
    have hK_pos : 0 < K := by dsimp [K]; norm_num
    have hE_lb : (39 * (r : ℝ) + 38) / 16 ≤
        9 * rbar ^ 2 - ((m : ℝ) - 1) ^ 2 - 9 * ((m : ℝ) - 1) * Vp := by
      have hdiff : (9 * rbar ^ 2 - ((m : ℝ) - 1) ^ 2 - 9 * ((m : ℝ) - 1) * Vp) -
            (39 * (r : ℝ) + 38) / 16 =
          (9 / 4 : ℝ) * (p - 3 / 4) * (12 * p * (r : ℝ) + 8 * p + 5 * (r : ℝ) + 2) := by
        rw [hm_eq, hrbar_eq, hVp_eq]; ring
      have h1 : 0 ≤ p - 3 / 4 := by linarith
      have h2' : 0 ≤ 12 * p * (r : ℝ) + 8 * p + 5 * (r : ℝ) + 2 := by nlinarith only [hp_lo, hr_ge]
      nlinarith only [hdiff, h1, h2']
    have hE_pos : 0 < 9 * rbar ^ 2 - ((m : ℝ) - 1) ^ 2 - 9 * ((m : ℝ) - 1) * Vp := by linarith
    have hK_ge : 9 * ((m : ℝ) - 1) / (9 * rbar ^ 2 - ((m : ℝ) - 1) ^ 2 - 9 * ((m : ℝ) - 1) * Vp) ≤ K := by
      rw [div_le_iff₀ hE_pos]; dsimp only [K]; rw [hm_eq] at hE_lb ⊢; linarith only [hE_lb, hr_ge]
    set S2max : ℝ := (m : ℝ) * rbar - rbar ^ 2 - Vp
    have hS2_lin : S2max = 2 * (r : ℝ) ^ 2 + 2 * (r : ℝ) + ((r : ℝ) + 1) * p := by
      dsimp only [S2max]; rw [hm_eq, hrbar_eq, hVp_eq]; ring
    have hS2_le_hi : S2max ≤ 2 * (r : ℝ) ^ 2 + (14 / 5 : ℝ) * (r : ℝ) + 4 / 5 := by
      rw [hS2_lin]; nlinarith only [hp_hi, hr_ge]
    have hU_conj : (S2max - ((m : ℝ) - 3) ^ 2 / K) / 2 ≤ U ^ 2 := by
      have hgap : U ^ 2 - ((2 * (r : ℝ) ^ 2 + (14 / 5 : ℝ) * (r : ℝ) + 4 / 5) - ((m : ℝ) - 3) ^ 2 / K) / 2 =
          (2637 * y ^ 4 + 105480 * y ^ 3 + 1843050 * y ^ 2 + 15765000 * y + 53111125) / 180000 := by
        dsimp only [U, K]; rw [hm_eq, hr_sub]; ring
      have hpos : 0 < (2637 * y ^ 4 + 105480 * y ^ 3 + 1843050 * y ^ 2 + 15765000 * y + 53111125) / 180000 := by
        positivity
      linarith only [hS2_le_hi, hgap, hpos]
    have hU_real : ((m : ℝ) * rbar - 2 * rbar ^ 2) / 2 ≤ U ^ 2 := by
      have hdec : (m : ℝ) * rbar - 2 * rbar ^ 2 ≤ (m : ℝ) * ((r : ℝ) + 3 / 4) - 2 * ((r : ℝ) + 3 / 4) ^ 2 := by
        have hid : ((m : ℝ) * ((r : ℝ) + 3 / 4) - 2 * ((r : ℝ) + 3 / 4) ^ 2) - ((m : ℝ) * rbar - 2 * rbar ^ 2) =
            (p - 3 / 4) * ((r : ℝ) + 2 * p - 1 / 2) := by rw [hm_eq, hrbar_eq]; ring
        have h1 : 0 ≤ p - 3 / 4 := by linarith
        have h2' : 0 ≤ (r : ℝ) + 2 * p - 1 / 2 := by linarith
        nlinarith only [hid, h1, h2']
      have hgap : U ^ 2 - ((m : ℝ) * ((r : ℝ) + 3 / 4) - 2 * ((r : ℝ) + 3 / 4) ^ 2) / 2 =
          (1084 * y ^ 4 + 43360 * y ^ 3 + 675350 * y ^ 2 + 4835000 * y + 13373125) / 10000 := by
        dsimp only [U]; rw [hm_eq, hr_sub]; ring
      have hpos : 0 < (1084 * y ^ 4 + 43360 * y ^ 3 + 675350 * y ^ 2 + 4835000 * y + 13373125) / 10000 := by
        positivity
      linarith only [hdec, hgap, hpos]
    have hM_ge : rbar + Real.sqrt S2max ≤ M := by
      have hMr : 0 ≤ M - rbar := by dsimp only [M]; rw [hrbar_eq]; linarith
      have hS2_le_sq : S2max ≤ (M - rbar) ^ 2 := by
        have hMr1 : (M - ((r : ℝ) + 4 / 5)) ^ 2 ≤ (M - rbar) ^ 2 := by
          have h1 : 0 ≤ M - ((r : ℝ) + 4 / 5) := by dsimp only [M]; linarith
          have h2' : M - ((r : ℝ) + 4 / 5) ≤ M - rbar := by rw [hrbar_eq]; linarith
          nlinarith only [h1, h2']
        have hgap : (M - ((r : ℝ) + 4 / 5)) ^ 2 - (2 * (r : ℝ) ^ 2 + (14 / 5 : ℝ) * (r : ℝ) + 4 / 5) =
            (1 / 4 : ℝ) * y ^ 4 + 10 * y ^ 3 + (754 / 5 : ℝ) * y ^ 2 + 1016 * y + 64516 / 25 := by
          dsimp only [M]; rw [hr_sub]; ring
        have hpos : 0 ≤ (1 / 4 : ℝ) * y ^ 4 + 10 * y ^ 3 + (754 / 5 : ℝ) * y ^ 2 +
            1016 * y + 64516 / 25 := by positivity
        linarith only [hS2_le_hi, hMr1, hgap, hpos]
      have hsq := Real.sqrt_le_sqrt hS2_le_sq
      rw [Real.sqrt_sq hMr] at hsq
      linarith only [hsq]
    have hbound := P.irregular_cubic_schur_conj_tr2_bound U s K M hU_pos hs_pos hK_pos
      hE_pos hK_ge hU_conj hU_real hM_ge
    dsimp only at hbound
    set cR : ℝ := (2 * U ^ 3 + 4 * U ^ 2 * s + 6 * U * s ^ 2 + 3 * s ^ 3) / (2 * (U + s) ^ 2)
    set c1 : ℝ := -(s ^ 2 * (4 * U ^ 3 + 3 * U ^ 2 * s + 2 * U * s ^ 2 + s ^ 3)) / (2 * (U + s) ^ 2)
    set cinv : ℝ := U ^ 2 * s ^ 4 * (2 * U + s) / (2 * (U + s) ^ 2)
    have hmono_p : ((r : ℝ) + 3 / 4) ^ 3 - cR * (2 * (r : ℝ) ^ 2 + (11 / 4 : ℝ) * (r : ℝ) + 3 / 4) ≤
        rbar ^ 3 - cR * S2max := by
      have hderiv_eq : 3 * ((r : ℝ) + 3 / 4) ^ 2 - cR * ((r : ℝ) + 1) =
          (1350648 * y ^ 8 + 109783440 * y ^ 7 + 3911164248 * y ^ 6 + 79766512980 * y ^ 5 +
            1018559173275 * y ^ 4 + 8338566719750 * y ^ 3 + 42739075054375 * y ^ 2 +
            125388837437500 * y + 161212504687500) /
          (400 * (39 * y ^ 2 + 805 * y + 4250) ^ 2) := by
        dsimp only [cR, U, s]; rw [hr_sub, ht_sub]
        have h1 : 39 * y ^ 2 + 805 * y + 4250 ≠ 0 := by positivity
        have h2' : (39 / 50 : ℝ) * (10 + y) ^ 2 + 2 + 1 / 2 * (10 + y) ≠ 0 := by positivity
        field_simp [h1, h2']; ring
      have hderiv_pos : 0 ≤ 3 * ((r : ℝ) + 3 / 4) ^ 2 - cR * ((r : ℝ) + 1) := by rw [hderiv_eq]; positivity
      have hid : (rbar ^ 3 - cR * S2max) -
            (((r : ℝ) + 3 / 4) ^ 3 - cR * (2 * (r : ℝ) ^ 2 + (11 / 4 : ℝ) * (r : ℝ) + 3 / 4)) =
          (p - 3 / 4) * ((3 * ((r : ℝ) + 3 / 4) ^ 2 - cR * ((r : ℝ) + 1)) +
            3 * ((r : ℝ) + 3 / 4) * (p - 3 / 4) + (p - 3 / 4) ^ 2) := by
        rw [hrbar_eq, hS2_lin]; ring
      have hp_sub : 0 ≤ p - 3 / 4 := by linarith
      have hnn : 0 ≤ (p - 3 / 4) * ((3 * ((r : ℝ) + 3 / 4) ^ 2 - cR * ((r : ℝ) + 1)) +
          3 * ((r : ℝ) + 3 / 4) * (p - 3 / 4) + (p - 3 / 4) ^ 2) :=
        mul_nonneg hp_sub (add_nonneg (add_nonneg hderiv_pos
          (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hp_sub)) (sq_nonneg _))
      linarith only [hid, hnn]
    have hVp_term : 9 * M ^ 2 * Vp / (4 * U) ≤ 9 * M ^ 2 * (3 / 16 : ℝ) / (4 * U) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hVp_le (mul_nonneg (by norm_num) (sq_nonneg M)))
        (mul_nonneg (by norm_num) hU_pos.le)
    have hmain_pos : 0 < ((r : ℝ) + 3 / 4) ^ 3 - cR * (2 * (r : ℝ) ^ 2 + (11 / 4 : ℝ) * (r : ℝ) + 3 / 4) -
        ((m : ℝ) - 1) * c1 - cinv * K - 9 * M ^ 2 * (3 / 16 : ℝ) / (4 * U) := by
      have hgap : ((r : ℝ) + 3 / 4) ^ 3 - cR * (2 * (r : ℝ) ^ 2 + (11 / 4 : ℝ) * (r : ℝ) + 3 / 4) -
          ((m : ℝ) - 1) * c1 - cinv * K - 9 * M ^ 2 * (3 / 16 : ℝ) / (4 * U) =
          (172736928 * y ^ 12 + 19917738360 * y ^ 11 + 1044414962448 * y ^ 10 +
           32881175324400 * y ^ 9 + 690745556685041 * y ^ 8 + 10169354595669230 * y ^ 7 +
           107104890117017975 * y ^ 6 + 807457242114209000 * y ^ 5 +
           4274773279979108750 * y ^ 4 + 15171169131972450000 * y ^ 3 +
           32704096051601625000 * y ^ 2 + 33483557455762500000 * y +
           3749292010000000000) /
          (41600 * (39 * y ^ 2 + 780 * y + 4000) * (39 * y ^ 2 + 805 * y + 4250) ^ 2) := by
        dsimp only [cR, c1, cinv, U, s, K, M]; rw [hm_eq, hr_sub, ht_sub]
        have h1 : 39 * y ^ 2 + 780 * y + 4000 ≠ 0 := by positivity
        have h2' : 39 * y ^ 2 + 805 * y + 4250 ≠ 0 := by positivity
        have h3 : (39 / 50 : ℝ) * (10 + y) ^ 2 + 2 ≠ 0 := by positivity
        have h4 : (39 / 50 : ℝ) * (10 + y) ^ 2 + 2 + 1 / 2 * (10 + y) ≠ 0 := by positivity
        field_simp [h1, h2', h3, h4]; ring
      rw [hgap]; positivity
    change rbar ^ 3 - cR * S2max - ((m : ℝ) - 1) * c1 - cinv * K - 9 * M ^ 2 * Vp / (4 * U) ≤ 0 at hbound
    linarith only [hbound, hmono_p, hVp_term, hmain_pos]

theorem PurePSDCriticalObstruction.no_twoLevel_outDeg_3r_add_two_of_three_quarters {m r : ℕ}
    (P : PurePSDCriticalObstruction 3 m) (hm : m = 3 * r + 2) (hr : 100 ≤ r)
    (h2 : let _ := P.decAdj; ∀ u : Fin m, (outN P.adj u).card = r ∨ (outN P.adj u).card = r + 1)
    (hs : let _ := P.decAdj; 4 * (Finset.univ.filter fun u : Fin m => (outN P.adj u).card = r).card ≤ m) :
    False :=
  P.toPurePSDCriticalCore.no_twoLevel_outDeg_3r_add_two_of_three_quarters hm hr h2 hs

/-! ### Part 29F: Exact Weighted-Ellipsoid `D_w^{-1/2} A D_w^{1/2}` Similarity Engine (All `q ≥ 3`, Zero `E_reg > 0` Needed!) -/

private lemma spectral_basis_completeness {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (hM : M.IsHermitian)
    (x : Fin m → ℝ) (j : Fin m) :
    ∑ k : Fin m, (∑ i : Fin m, x i * (hM.eigenvectorBasis k).ofLp i) * (hM.eigenvectorBasis k).ofLp j = x j := by
  have hp := EllipsoidSpectral.basis_parseval M hM x (fun i => if i = j then (1 : ℝ) else 0)
  have hL : ∑ i : Fin m, x i * (if i = j then (1 : ℝ) else 0) = x j := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [hij]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hR : ∀ k : Fin m, ∑ i : Fin m, (if i = j then (1 : ℝ) else 0) * (hM.eigenvectorBasis k).ofLp i =
      (hM.eigenvectorBasis k).ofLp j := fun k => by
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [hij]
    · intro h; exact absurd (Finset.mem_univ j) h
  simp_rw [hR] at hp; linarith

/-- Orthonormal basis `Q` of `u₀⊥` for ANY unit vector `u₀ ∈ ℝ^m` (`m ≥ 2`, `∑ i, (u₀ i)² = 1`). -/
theorem exists_orthonormal_compl_unit {m : ℕ} (_hm : 2 ≤ m)
    (u0 : Fin m → ℝ) (hu0_norm : ∑ i : Fin m, (u0 i) ^ 2 = 1) :
    ∃ Q : Matrix (Fin m) (Fin (m - 1)) ℝ,
      Qᵀ * Q = 1 ∧
      Q * Qᵀ = 1 - Matrix.of (fun i j : Fin m => u0 i * u0 j) ∧
      (∀ p : Fin (m - 1), ∑ i : Fin m, u0 i * Q i p = 0) := by
  let U0 : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j => u0 i * u0 j
  have hU0 : U0.IsHermitian := by
    ext i j; simp only [Matrix.conjTranspose_apply, star_trivial, U0, Matrix.of_apply]; ring
  let u : Fin m → Fin m → ℝ := fun k i => (hU0.eigenvectorBasis k).ofLp i
  have heig_eq : ∀ k : Fin m, hU0.eigenvalues k = (∑ i : Fin m, u0 i * u k i) ^ 2 := fun k => by
    have hq := EllipsoidSpectral.basis_quad_eq U0 hU0 (u k)
    have hlhs : ∑ i : Fin m, ∑ j : Fin m, u k i * U0 i j * u k j = (∑ i : Fin m, u0 i * u k i) ^ 2 := by
      simp only [U0, Matrix.of_apply]
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    have hrhs : ∑ j : Fin m, hU0.eigenvalues j * (∑ i : Fin m, u k i * u j i) ^ 2 = hU0.eigenvalues k := by
      rw [Finset.sum_eq_single k]
      · rw [EllipsoidSpectral.basis_inner_eq_dot U0 hU0 k k]; simp
      · intro j _ hjk; rw [EllipsoidSpectral.basis_inner_eq_dot U0 hU0 k j]; simp [hjk.symm]
      · intro h; exact absurd (Finset.mem_univ k) h
    linarith
  let c : Fin m → ℝ := fun k => (∑ i : Fin m, u0 i * u k i) ^ 2
  have hc_sum : ∑ k : Fin m, c k = 1 := by
    have hp := EllipsoidSpectral.basis_parseval U0 hU0 u0 u0
    have h1 : ∑ i : Fin m, u0 i * u0 i = 1 := by
      have : ∀ i, u0 i * u0 i = (u0 i) ^ 2 := fun i => (sq _).symm
      simp_rw [this]; exact hu0_norm
    rw [h1] at hp
    have h2 : ∀ k : Fin m, c k = (∑ i : Fin m, u0 i * u k i) * (∑ i : Fin m, u0 i * u k i) := fun k => sq _
    simp_rw [h2]; exact hp
  have hc_sq_sum : ∑ k : Fin m, (c k) ^ 2 = 1 := by
    have hq := EllipsoidSpectral.basis_quad_eq U0 hU0 u0
    have hlhs : ∑ i : Fin m, ∑ j : Fin m, u0 i * U0 i j * u0 j = 1 := by
      have h1 : ∑ i : Fin m, ∑ j : Fin m, u0 i * U0 i j * u0 j = (∑ i : Fin m, (u0 i) ^ 2) ^ 2 := by
        simp only [U0, Matrix.of_apply]
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      rw [h1, hu0_norm]; ring
    simp_rw [heig_eq] at hq
    have hrew : ∑ k : Fin m, (c k) ^ 2 =
        ∑ k : Fin m, (∑ i : Fin m, u0 i * u k i) ^ 2 * (∑ i : Fin m, u0 i * u k i) ^ 2 :=
      Finset.sum_congr rfl fun k _ => by dsimp only [c]; ring
    rw [hrew]; linarith
  have hc_nn : ∀ k : Fin m, 0 ≤ c k := fun k => sq_nonneg _
  have hc_le1 : ∀ k : Fin m, c k ≤ 1 := fun k => by
    rw [← hc_sum]; exact Finset.single_le_sum (fun j _ => hc_nn j) (Finset.mem_univ k)
  have hc_01 : ∀ k : Fin m, c k = 0 ∨ c k = 1 := fun k => by
    have hdiff : ∑ j : Fin m, c j * (1 - c j) = 0 := by
      have ht : ∀ j : Fin m, c j * (1 - c j) = c j - (c j) ^ 2 := fun j => by ring
      simp_rw [ht, Finset.sum_sub_distrib, hc_sum, hc_sq_sum, sub_self]
    have hterm : c k * (1 - c k) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_nonneg (hc_nn j) (by linarith [hc_le1 j])).mp
        hdiff k (Finset.mem_univ k)
    rcases mul_eq_zero.mp hterm with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (by linarith)
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : Fin m, c k₀ = 1 := by
    by_contra hall; push Not at hall
    have h0 : ∀ k : Fin m, c k = 0 := fun k => (hc_01 k).resolve_right (hall k)
    have : ∑ k : Fin m, c k = 0 := Finset.sum_eq_zero fun k _ => h0 k
    linarith
  have hother0 : ∀ k : Fin m, k ≠ k₀ → ∑ i : Fin m, u0 i * u k i = 0 := by
    intro k hkk0
    have hsp := Finset.add_sum_erase Finset.univ c (Finset.mem_univ k₀)
    rw [hk₀, hc_sum] at hsp
    have hsum0 : ∑ j ∈ Finset.univ.erase k₀, c j = 0 := by linarith
    have hck0 : c k = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hc_nn j).mp hsum0 k
        (Finset.mem_erase.mpr ⟨hkk0, Finset.mem_univ k⟩)
    exact sq_eq_zero_iff.mp hck0
  have huk0_eq : ∀ i j : Fin m, u k₀ i * u k₀ j = u0 i * u0 j := by
    set s0 : ℝ := ∑ i : Fin m, u0 i * u k₀ i
    have hs0_sq : s0 ^ 2 = 1 := hk₀
    have huk0_norm : ∑ i : Fin m, (u k₀ i) ^ 2 = 1 := by
      have h2 := EllipsoidSpectral.basis_inner_eq_dot U0 hU0 k₀ k₀
      simp only [↓reduceIte] at h2
      have : ∀ i, (u k₀ i) ^ 2 = u k₀ i * u k₀ i := fun i => sq _
      simp_rw [this]; exact h2
    have hvar0 : ∑ i : Fin m, (u k₀ i - s0 * u0 i) ^ 2 = 0 := by
      have ht : ∀ i : Fin m, (u k₀ i - s0 * u0 i) ^ 2 =
          (u k₀ i) ^ 2 - (2 * s0) * (u0 i * u k₀ i) + s0 ^ 2 * (u0 i) ^ 2 := fun i => by ring
      simp_rw [ht, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, huk0_norm, hu0_norm]
      change 1 - 2 * s0 * s0 + s0 ^ 2 * 1 = 0
      nlinarith only [hs0_sq]
    have hall : ∀ i : Fin m, u k₀ i = s0 * u0 i := fun i => by
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun v _ => sq_nonneg _).mp hvar0 i (Finset.mem_univ i)
      linarith [sq_eq_zero_iff.mp h0]
    intro i j; rw [hall i, hall j]
    calc s0 * u0 i * (s0 * u0 j) = s0 ^ 2 * (u0 i * u0 j) := by ring
      _ = u0 i * u0 j := by rw [hs0_sq, one_mul]
  set E : Finset (Fin m) := Finset.univ.erase k₀
  have hE_card : E.card = m - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ k₀), Finset.card_univ, Fintype.card_fin]
  let e : Fin (m - 1) ≃ {k : Fin m // k ∈ E} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hE_card])).symm
  let Q : Matrix (Fin m) (Fin (m - 1)) ℝ := fun i p => u (e p).1 i
  refine ⟨Q, ?_, ?_, ?_⟩
  · ext p₁ p₂
    rw [Matrix.mul_apply, Matrix.one_apply]
    have h1 := EllipsoidSpectral.basis_inner_eq_dot U0 hU0 (e p₁).1 (e p₂).1
    have hinj : ((e p₁).1 = (e p₂).1) ↔ (p₁ = p₂) :=
      ⟨fun h => e.injective (Subtype.ext h), fun h => by rw [h]⟩
    have htr : ∀ i : Fin m, Qᵀ p₁ i * Q i p₂ = u (e p₁).1 i * u (e p₂).1 i := fun i => rfl
    simp_rw [htr]; simpa [hinj] using h1
  · ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply]
    have hcomp := spectral_basis_completeness U0 hU0 (fun v => if v = i then (1 : ℝ) else 0) j
    have h1 : ∀ k : Fin m, (∑ v : Fin m, (if v = i then (1 : ℝ) else 0) * (hU0.eigenvectorBasis k).ofLp v) = u k i :=
      fun k => by
        rw [Finset.sum_eq_single i]
        · simp [u]
        · intro v _ hvi; simp [hvi]
        · intro h; exact absurd (Finset.mem_univ i) h
    simp_rw [h1] at hcomp
    have hsplit := Finset.add_sum_erase Finset.univ (fun k : Fin m => u k i * u k j) (Finset.mem_univ k₀)
    have hbij : ∑ p : Fin (m - 1), Q i p * Qᵀ p j = ∑ k ∈ E, u k i * u k j := by
      have hsub : ∑ k ∈ E, u k i * u k j = ∑ x : {k : Fin m // k ∈ E}, u x.1 i * u x.1 j :=
        (Finset.sum_coe_sort E _).symm
      rw [hsub]
      exact Fintype.sum_equiv e (fun p => Q i p * Qᵀ p j) (fun x => u x.1 i * u x.1 j) fun p => rfl
    rw [hbij]
    have hdelta : (if j = i then (1 : ℝ) else 0) = if i = j then 1 else 0 := by
      by_cases hij : i = j <;> simp [hij, eq_comm]
    rw [huk0_eq i j] at hsplit
    rw [hdelta] at hcomp
    linarith
  · intro p
    exact hother0 (e p).1 (Finset.mem_erase.mp (e p).2).1

/-- **Universal Unit-Vector Weighted-Ellipsoid Trace Theorem (Zero `E_reg > 0` Needed!):**
    For ANY symmetric `Mhat` on `Fin m` (`m ≥ 3`), ANY strictly positive unit vector `u₀`
    (`∀ i, 0 < u₀ i`, `∑ i, (u₀ i)² = 1`) with `u₀ᵀ Mhat u₀ < 0` and all `(m - 1) × (m - 1)`
    principal submatrices PSD, and any orthonormal basis `Q` of `u₀⊥`:
    `Pperp := Qᵀ * Mhat * Q` is strictly positive definite and
    `tr(Pperp⁻¹) = ∑ k, 1 / λ_k ≤ 1 / (-u₀ᵀ Mhat u₀)`! -/
theorem unit_ellipsoid_trace_bound {m : ℕ} (hm : 3 ≤ m)
    (Mhat : Matrix (Fin m) (Fin m) ℝ) (hMhat : Mhat.IsHermitian)
    (u0 : Fin m → ℝ) (hu0_pos : ∀ i : Fin m, 0 < u0 i) (hu0_norm : ∑ i : Fin m, (u0 i) ^ 2 = 1)
    (hu0_neg : ∑ i : Fin m, ∑ j : Fin m, u0 i * Mhat i j * u0 j < 0)
    (hsub_psd : ∀ (v : Fin m) (y : Fin m → ℝ), y v = 0 → 0 ≤ ∑ i, ∑ j, y i * Mhat i j * y j)
    (Q : Matrix (Fin m) (Fin (m - 1)) ℝ)
    (hQTQ : Qᵀ * Q = 1)
    (hQQT : Q * Qᵀ = 1 - Matrix.of (fun i j : Fin m => u0 i * u0 j))
    (hQ_col : ∀ p : Fin (m - 1), ∑ i : Fin m, u0 i * Q i p = 0) :
    ∃ hP : (Qᵀ * Mhat * Q).IsHermitian,
      (∀ k : Fin (m - 1), 0 < hP.eigenvalues k) ∧
      (∑ k : Fin (m - 1), 1 / hP.eigenvalues k) ≤
        1 / (-(∑ i : Fin m, ∑ j : Fin m, u0 i * Mhat i j * u0 j)) := by
  have hMhat_symm : ∀ i j : Fin m, Mhat i j = Mhat j i := fun i j => by
    have h := congrFun (congrFun hMhat i) j
    simpa [Matrix.conjTranspose_apply] using h.symm
  let Pperp : Matrix (Fin (m - 1)) (Fin (m - 1)) ℝ := Qᵀ * Mhat * Q
  have hP : Pperp.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    dsimp only [Pperp]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
    have hMT : Mhatᵀ = Mhat := by ext i j; exact hMhat_symm j i
    rw [hMT, Matrix.mul_assoc]
  have hquad_P : ∀ y : Fin (m - 1) → ℝ,
      ∑ p₁, ∑ p₂, y p₁ * Pperp p₁ p₂ * y p₂ =
        ∑ i, ∑ j, ((Q *ᵥ y) i) * Mhat i j * ((Q *ᵥ y) j) := fun y => by
    have hl : ∑ p₁, ∑ p₂, y p₁ * Pperp p₁ p₂ * y p₂ = dotProduct y (Pperp *ᵥ y) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun p₂ _ => by ring
    have hr : ∑ i, ∑ j, ((Q *ᵥ y) i) * Mhat i j * ((Q *ᵥ y) j) = dotProduct (Q *ᵥ y) (Mhat *ᵥ (Q *ᵥ y)) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hl, hr]
    calc dotProduct y (Pperp *ᵥ y)
        = dotProduct y (Qᵀ *ᵥ (Mhat *ᵥ (Q *ᵥ y))) := by
            dsimp only [Pperp]; rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = dotProduct (Q *ᵥ y) (Mhat *ᵥ (Q *ᵥ y)) := by
            rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have hQz_orth : ∀ y : Fin (m - 1) → ℝ, ∑ i : Fin m, u0 i * (Q *ᵥ y) i = 0 := fun y => by
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun p _ => by
      have : ∀ i : Fin m, u0 i * (Q i p * y p) = (u0 i * Q i p) * y p := fun i => by ring
      simp_rw [this, ← Finset.sum_mul, hQ_col p, zero_mul]
  have hQz_sq : ∀ y : Fin (m - 1) → ℝ, ∑ i : Fin m, ((Q *ᵥ y) i) ^ 2 = ∑ p : Fin (m - 1), (y p) ^ 2 := fun y => by
    have h1 : ∑ i : Fin m, ((Q *ᵥ y) i) ^ 2 = dotProduct y ((Qᵀ * Q) *ᵥ y) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      simp only [dotProduct]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [h1, hQTQ, Matrix.one_mulVec]; simp only [dotProduct]
    refine Finset.sum_congr rfl fun p _ => by ring
  have hP_pos : ∀ k : Fin (m - 1), 0 < hP.eigenvalues k := by
    intro k
    let y : Fin (m - 1) → ℝ := fun p => (hP.eigenvectorBasis k).ofLp p
    have hy_norm : ∑ p : Fin (m - 1), (y p) ^ 2 = 1 := by
      have h1 := EllipsoidSpectral.basis_inner_eq_dot Pperp hP k k
      simp only [↓reduceIte] at h1
      simpa [y, sq] using h1
    let z : Fin m → ℝ := Q *ᵥ y
    have hz_norm : ∑ i : Fin m, (z i) ^ 2 = 1 := (hQz_sq y).trans hy_norm
    have hz_orth : ∑ i : Fin m, u0 i * z i = 0 := hQz_orth y
    have hquad_k : ∑ i, ∑ j, z i * Mhat i j * z j = hP.eigenvalues k := by
      rw [← hquad_P y, EllipsoidSpectral.basis_quad_eq Pperp hP y]
      rw [Finset.sum_eq_single k]
      · have h1 := EllipsoidSpectral.basis_inner_eq_dot Pperp hP k k
        simp only [↓reduceIte] at h1
        change hP.eigenvalues k * (∑ p, y p * (hP.eigenvectorBasis k).ofLp p) ^ 2 = hP.eigenvalues k
        rw [show ∑ p, y p * (hP.eigenvectorBasis k).ofLp p = 1 from h1]; ring
      · intro j _ hjk
        have h1 := EllipsoidSpectral.basis_inner_eq_dot Pperp hP k j
        simp only [hjk.symm, ↓reduceIte] at h1
        change hP.eigenvalues j * (∑ p, y p * (hP.eigenvectorBasis j).ofLp p) ^ 2 = 0
        rw [show ∑ p, y p * (hP.eigenvectorBasis j).ofLp p = 0 from h1]; ring
      · intro h; exact absurd (Finset.mem_univ k) h
    have hex_pos : ∃ u : Fin m, 0 < z u := by
      by_contra hall; push Not at hall
      have h0 : ∀ i : Fin m, z i = 0 := fun i =>
        le_antisymm (hall i) (by
          by_contra hlt; push Not at hlt
          have hsum_neg : ∑ j : Fin m, u0 j * z j < 0 := by
            simpa using Finset.sum_lt_sum (fun j _ => mul_nonpos_of_nonneg_of_nonpos (hu0_pos j).le (hall j))
              ⟨i, Finset.mem_univ i, mul_neg_of_pos_of_neg (hu0_pos i) hlt⟩
          linarith)
      have : ∑ i : Fin m, (z i) ^ 2 = 0 := Finset.sum_eq_zero fun i _ => by rw [h0 i]; ring
      linarith
    have hex_neg : ∃ v : Fin m, z v < 0 := by
      by_contra hall; push Not at hall
      have h0 : ∀ i : Fin m, z i = 0 := fun i =>
        le_antisymm (by
          by_contra hgt; push Not at hgt
          have hsum_pos : 0 < ∑ j : Fin m, u0 j * z j := by
            simpa using Finset.sum_lt_sum (fun j _ => mul_nonneg (hu0_pos j).le (hall j))
              ⟨i, Finset.mem_univ i, mul_pos (hu0_pos i) hgt⟩
          linarith) (hall i)
      have : ∑ i : Fin m, (z i) ^ 2 = 0 := Finset.sum_eq_zero fun i _ => by rw [h0 i]; ring
      linarith
    obtain ⟨u, hzu⟩ := hex_pos
    obtain ⟨v, hzv⟩ := hex_neg
    by_contra hle; push Not at hle
    set S : ℝ := ∑ i : Fin m, ∑ j : Fin m, u0 i * Mhat i j * u0 j
    set b0 : ℝ := ∑ i : Fin m, ∑ j : Fin m, u0 i * Mhat i j * z j
    have hexp : ∀ t : ℝ, ∑ i : Fin m, ∑ j : Fin m, (u0 i + t * z i) * Mhat i j * (u0 j + t * z j) =
        S + 2 * b0 * t + hP.eigenvalues k * t ^ 2 := fun t => by
      have hpt : ∀ i j : Fin m, (u0 i + t * z i) * Mhat i j * (u0 j + t * z j) =
          u0 i * Mhat i j * u0 j + t * (u0 i * Mhat i j * z j) +
          t * (z i * Mhat i j * u0 j) + t ^ 2 * (z i * Mhat i j * z j) := fun i j => by ring
      have hsp : ∑ i : Fin m, ∑ j : Fin m, (u0 i + t * z i) * Mhat i j * (u0 j + t * z j) =
          (∑ i, ∑ j, u0 i * Mhat i j * u0 j) + t * (∑ i, ∑ j, u0 i * Mhat i j * z j) +
          t * (∑ i, ∑ j, z i * Mhat i j * u0 j) + t ^ 2 * (∑ i, ∑ j, z i * Mhat i j * z j) := by
        simp_rw [hpt, Finset.sum_add_distrib]
        congr 1
        · congr 1
          · congr 1
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
          · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
        · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
      have hsym : ∑ i : Fin m, ∑ j : Fin m, z i * Mhat i j * u0 j = b0 := by
        dsimp only [b0]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by rw [hMhat_symm i j]; ring
      rw [hsp, hsym, hquad_k]; dsimp only [S, b0]; ring
    set t1 : ℝ := -u0 u / z u
    set t2 : ℝ := -u0 v / z v
    have ht1_neg : t1 < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos (hu0_pos u)) hzu
    have ht2_pos : 0 < t2 := div_pos_of_neg_of_neg (neg_neg_of_pos (hu0_pos v)) hzv
    have hz1 : u0 u + t1 * z u = 0 := by dsimp [t1]; rw [div_mul_cancel₀ _ hzu.ne']; ring
    have hz2 : u0 v + t2 * z v = 0 := by dsimp [t2]; rw [div_mul_cancel₀ _ hzv.ne]; ring
    have hf1 : 0 ≤ S + 2 * b0 * t1 + hP.eigenvalues k * t1 ^ 2 := by
      rw [← hexp t1]; exact hsub_psd u (fun i => u0 i + t1 * z i) hz1
    have hf2 : 0 ≤ S + 2 * b0 * t2 + hP.eigenvalues k * t2 ^ 2 := by
      rw [← hexp t2]; exact hsub_psd v (fun i => u0 i + t2 * z i) hz2
    have hcomb : 0 ≤ t2 * (S + 2 * b0 * t1 + hP.eigenvalues k * t1 ^ 2) +
        (-t1) * (S + 2 * b0 * t2 + hP.eigenvalues k * t2 ^ 2) := by
      nlinarith only [hf1, hf2, ht1_neg, ht2_pos]
    have hid : t2 * (S + 2 * b0 * t1 + hP.eigenvalues k * t1 ^ 2) +
        (-t1) * (S + 2 * b0 * t2 + hP.eigenvalues k * t2 ^ 2) =
        (t2 - t1) * (S + hP.eigenvalues k * (-t1 * t2)) := by ring
    have hneg_prod : 0 < -t1 * t2 := mul_pos (by linarith) ht2_pos
    have ha_le : hP.eigenvalues k * (-t1 * t2) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle hneg_prod.le
    nlinarith only [hcomb, hid, ht1_neg, ht2_pos, hu0_neg, ha_le]
  refine ⟨hP, hP_pos, ?_⟩
  let u : Fin (m - 1) → Fin (m - 1) → ℝ := fun k p => (hP.eigenvectorBasis k).ofLp p
  let lam : Fin (m - 1) → ℝ := fun k => hP.eigenvalues k
  set ρ₀ : ℝ := -(∑ i : Fin m, ∑ j : Fin m, u0 i * Mhat i j * u0 j)
  have hρ₀_pos : 0 < ρ₀ := by dsimp [ρ₀]; linarith
  let bvec : Fin (m - 1) → ℝ := fun p => ∑ i : Fin m, Q i p * ∑ j : Fin m, Mhat i j * u0 j
  let bk : Fin (m - 1) → ℝ := fun k => ∑ p : Fin (m - 1), bvec p * u k p
  let ystar : Fin (m - 1) → ℝ := fun p => -∑ k : Fin (m - 1), (bk k / lam k) * u k p
  have hystar_coord : ∀ k : Fin (m - 1), ∑ p : Fin (m - 1), ystar p * u k p = -(bk k / lam k) := fun k => by
    dsimp only [ystar]
    simp_rw [neg_mul, Finset.sum_neg_distrib, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single k]
    · rw [← Finset.mul_sum]
      have h1 := EllipsoidSpectral.basis_inner_eq_dot Pperp hP k k; simp only [↓reduceIte] at h1
      change -((bk k / lam k) * ∑ p, u k p * u k p) = -(bk k / lam k)
      rw [h1, mul_one]
    · intro j _ hjk
      rw [← Finset.mul_sum]
      have h1 := EllipsoidSpectral.basis_inner_eq_dot Pperp hP j k; simp only [hjk, ↓reduceIte] at h1
      change (bk j / lam j) * ∑ p, u j p * u k p = 0
      rw [h1, mul_zero]
    · intro h; exact absurd (Finset.mem_univ k) h
  set Qstar : ℝ := ∑ k : Fin (m - 1), (bk k) ^ 2 / lam k
  set Nstar : ℝ := ∑ k : Fin (m - 1), (bk k) ^ 2 / (lam k) ^ 2
  set R2 : ℝ := ρ₀ + Qstar
  have hystar_norm : ∑ p : Fin (m - 1), (ystar p) ^ 2 = Nstar := by
    have hp := EllipsoidSpectral.basis_parseval Pperp hP ystar ystar
    have hl : ∑ p : Fin (m - 1), ystar p * ystar p = ∑ p : Fin (m - 1), (ystar p) ^ 2 :=
      Finset.sum_congr rfl fun p _ => by ring
    rw [← hl, ← hp]
    refine Finset.sum_congr rfl fun k _ => ?_
    change (∑ p, ystar p * u k p) * (∑ p, ystar p * u k p) = (bk k) ^ 2 / (lam k) ^ 2
    rw [hystar_coord k]; ring
  have hcomplete : ∀ z : Fin (m - 1) → ℝ,
      ∑ i : Fin m, ∑ j : Fin m,
        (u0 i + (Q *ᵥ (ystar + z)) i) * Mhat i j * (u0 j + (Q *ᵥ (ystar + z)) j) =
      (∑ k : Fin (m - 1), lam k * (∑ p : Fin (m - 1), z p * u k p) ^ 2) - R2 := by
    intro z
    set y : Fin (m - 1) → ℝ := ystar + z
    have hpt : ∀ i j : Fin m, (u0 i + (Q *ᵥ y) i) * Mhat i j * (u0 j + (Q *ᵥ y) j) =
        u0 i * Mhat i j * u0 j + (Q *ᵥ y) i * Mhat i j * u0 j + u0 i * Mhat i j * (Q *ᵥ y) j +
        (Q *ᵥ y) i * Mhat i j * (Q *ᵥ y) j := fun i j => by ring
    have hsp : ∑ i : Fin m, ∑ j : Fin m, (u0 i + (Q *ᵥ y) i) * Mhat i j * (u0 j + (Q *ᵥ y) j) =
        (∑ i, ∑ j, u0 i * Mhat i j * u0 j) + (∑ i, ∑ j, (Q *ᵥ y) i * Mhat i j * u0 j) +
        (∑ i, ∑ j, u0 i * Mhat i j * (Q *ᵥ y) j) + (∑ i, ∑ j, (Q *ᵥ y) i * Mhat i j * (Q *ᵥ y) j) := by
      simp_rw [hpt, Finset.sum_add_distrib]
    rw [hsp]
    have h10 : ∑ i : Fin m, ∑ j : Fin m, (Q *ᵥ y) i * Mhat i j * u0 j = ∑ p : Fin (m - 1), bvec p * y p := by
      have h1 : ∀ i : Fin m, ∑ j : Fin m, (Q *ᵥ y) i * Mhat i j * u0 j =
          ∑ p : Fin (m - 1), (Q i p * y p) * (∑ j : Fin m, Mhat i j * u0 j) := fun i => by
        calc ∑ j : Fin m, (Q *ᵥ y) i * Mhat i j * u0 j
            = (Q *ᵥ y) i * ∑ j : Fin m, Mhat i j * u0 j := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
          _ = (∑ p : Fin (m - 1), Q i p * y p) * ∑ j : Fin m, Mhat i j * u0 j := rfl
          _ = ∑ p : Fin (m - 1), (Q i p * y p) * ∑ j : Fin m, Mhat i j * u0 j := Finset.sum_mul _ _ _
      have h2 : ∑ i : Fin m, ∑ j : Fin m, (Q *ᵥ y) i * Mhat i j * u0 j =
          ∑ i : Fin m, ∑ p : Fin (m - 1), (Q i p * y p) * (∑ j : Fin m, Mhat i j * u0 j) :=
        Finset.sum_congr rfl fun i _ => h1 i
      rw [h2, Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      dsimp only [bvec]; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by ring
    have h01 : ∑ i : Fin m, ∑ j : Fin m, u0 i * Mhat i j * (Q *ᵥ y) j = ∑ p : Fin (m - 1), bvec p * y p := by
      rw [← h10, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by rw [hMhat_symm i j]; ring
    have h11 : ∑ i : Fin m, ∑ j : Fin m, (Q *ᵥ y) i * Mhat i j * (Q *ᵥ y) j =
        ∑ k : Fin (m - 1), lam k * (∑ p : Fin (m - 1), y p * u k p) ^ 2 := by
      rw [← hquad_P y, EllipsoidSpectral.basis_quad_eq Pperp hP y]
    have hby : ∑ p : Fin (m - 1), bvec p * y p = ∑ k : Fin (m - 1), bk k * (∑ p : Fin (m - 1), y p * u k p) :=
      (EllipsoidSpectral.basis_parseval Pperp hP bvec y).symm
    rw [h10, h01, h11, hby]
    have hcoord : ∀ k : Fin (m - 1), ∑ p : Fin (m - 1), y p * u k p =
        -(bk k / lam k) + ∑ p : Fin (m - 1), z p * u k p := fun k => by
      dsimp only [y, Pi.add_apply]
      simp_rw [add_mul, Finset.sum_add_distrib, hystar_coord k]
    have hsum_eq : (∑ k : Fin (m - 1), bk k * (∑ p : Fin (m - 1), y p * u k p)) +
        (∑ k : Fin (m - 1), bk k * (∑ p : Fin (m - 1), y p * u k p)) +
        (∑ k : Fin (m - 1), lam k * (∑ p : Fin (m - 1), y p * u k p) ^ 2) =
        (∑ k : Fin (m - 1), lam k * (∑ p : Fin (m - 1), z p * u k p) ^ 2) - Qstar := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      dsimp only [Qstar]; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hcoord k]; have hlk : lam k ≠ 0 := (hP_pos k).ne'; field_simp [hlk]; ring
    dsimp only [R2, ρ₀]; linarith
  let av : Fin m → Fin (m - 1) → ℝ := fun v p => Q v p
  let qv : Fin m → ℝ := fun v => ∑ k : Fin (m - 1), (∑ p : Fin (m - 1), av v p * u k p) ^ 2 / lam k
  let cv : Fin m → ℝ := fun v => u0 v + (Q *ᵥ ystar) v
  have hper_v : ∀ v : Fin m, R2 * qv v ≤ (cv v) ^ 2 := by
    intro v
    have hsum_av2 : ∑ k : Fin (m - 1), (∑ p : Fin (m - 1), av v p * u k p) ^ 2 = 1 - (u0 v) ^ 2 := by
      have hp := EllipsoidSpectral.basis_parseval Pperp hP (av v) (av v)
      have h1 : ∑ k : Fin (m - 1), (∑ p : Fin (m - 1), av v p * u k p) ^ 2 =
          ∑ p : Fin (m - 1), av v p * av v p := by simpa [sq] using hp
      rw [h1]
      have h2 := congrFun (congrFun hQQT v) v
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.sub_apply, Matrix.one_apply, ↓reduceIte,
        Matrix.of_apply] at h2
      rw [sq]; exact h2
    have hqv_pos : 0 < qv v := by
      have hex : ∃ k : Fin (m - 1), 0 < (∑ p : Fin (m - 1), av v p * u k p) ^ 2 := by
        by_contra hall; push Not at hall
        have h0 : ∑ k : Fin (m - 1), (∑ p : Fin (m - 1), av v p * u k p) ^ 2 = 0 :=
          Finset.sum_eq_zero fun k _ => le_antisymm (hall k) (sq_nonneg _)
        have hex_other : ∃ v' : Fin m, v' ≠ v := by
          by_cases hv0 : v = ⟨0, by omega⟩
          · exact ⟨⟨1, by omega⟩, by rw [hv0]; simp [Fin.ext_iff]⟩
          · exact ⟨⟨0, by omega⟩, Ne.symm hv0⟩
        obtain ⟨v', hv'ne⟩ := hex_other
        have hsp := Finset.add_sum_erase Finset.univ (fun i : Fin m => (u0 i) ^ 2) (Finset.mem_univ v)
        have hv'_pos : 0 < (u0 v') ^ 2 := sq_pos_of_pos (hu0_pos v')
        have hv'_le : (u0 v') ^ 2 ≤ ∑ i ∈ Finset.univ.erase v, (u0 i) ^ 2 :=
          Finset.single_le_sum (fun i _ => sq_nonneg (u0 i)) (Finset.mem_erase.mpr ⟨hv'ne, Finset.mem_univ v'⟩)
        linarith
      obtain ⟨k₁, hk₁⟩ := hex
      exact lt_of_lt_of_le (div_pos hk₁ (hP_pos k₁))
        (Finset.single_le_sum (f := fun k => (∑ p : Fin (m - 1), av v p * u k p) ^ 2 / lam k)
          (fun k _ => div_nonneg (sq_nonneg _) (hP_pos k).le) (Finset.mem_univ k₁))
    let zv : Fin (m - 1) → ℝ := fun p =>
      -(cv v / qv v) * ∑ k : Fin (m - 1), ((∑ j : Fin (m - 1), av v j * u k j) / lam k) * u k p
    have hzv_coord : ∀ k : Fin (m - 1), ∑ p : Fin (m - 1), zv p * u k p =
        -(cv v / qv v) * ((∑ j : Fin (m - 1), av v j * u k j) / lam k) := fun k => by
      dsimp only [zv]
      have ht : ∀ p : Fin (m - 1),
          (-(cv v / qv v) * ∑ j : Fin (m - 1), ((∑ l, av v l * u j l) / lam j) * u j p) * u k p =
          -(cv v / qv v) * ∑ j : Fin (m - 1), ((∑ l, av v l * u j l) / lam j) * (u j p * u k p) := fun p => by
        rw [mul_assoc, Finset.sum_mul]; congr 1; refine Finset.sum_congr rfl fun j _ => by ring
      simp_rw [ht, ← Finset.mul_sum]; congr 1; rw [Finset.sum_comm]
      rw [Finset.sum_eq_single k]
      · rw [← Finset.mul_sum]
        have h1 := EllipsoidSpectral.basis_inner_eq_dot Pperp hP k k; simp only [↓reduceIte] at h1
        change ((∑ l, av v l * u k l) / lam k) * ∑ p, u k p * u k p = _
        rw [h1, mul_one]
      · intro j _ hjk
        rw [← Finset.mul_sum]
        have h1 := EllipsoidSpectral.basis_inner_eq_dot Pperp hP j k; simp only [hjk, ↓reduceIte] at h1
        change ((∑ l, av v l * u j l) / lam j) * ∑ p, u j p * u k p = 0
        rw [h1, mul_zero]
      · intro h; exact absurd (Finset.mem_univ k) h
    have hxv_zero : u0 v + (Q *ᵥ (ystar + zv)) v = 0 := by
      rw [Matrix.mulVec_add, Pi.add_apply, ← add_assoc]
      change cv v + ∑ p : Fin (m - 1), av v p * zv p = 0
      have hdot : ∑ p : Fin (m - 1), av v p * zv p =
          ∑ k : Fin (m - 1), (∑ p, av v p * u k p) * (∑ p, zv p * u k p) :=
        (EllipsoidSpectral.basis_parseval Pperp hP (av v) zv).symm
      rw [hdot]; simp_rw [hzv_coord]
      have hrew : ∑ k : Fin (m - 1), (∑ p, av v p * u k p) *
            (-(cv v / qv v) * ((∑ j, av v j * u k j) / lam k)) =
          -(cv v / qv v) * qv v := by
        dsimp only [qv]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      rw [hrew]; field_simp [hqv_pos.ne']; ring
    have hpsd_v := hsub_psd v (fun i => u0 i + (Q *ᵥ (ystar + zv)) i) hxv_zero
    rw [hcomplete zv] at hpsd_v
    have hquad_zv : ∑ k : Fin (m - 1), lam k * (∑ p : Fin (m - 1), zv p * u k p) ^ 2 = (cv v) ^ 2 / qv v := by
      simp_rw [hzv_coord]
      have hrew : ∑ k : Fin (m - 1), lam k * (-(cv v / qv v) * ((∑ j, av v j * u k j) / lam k)) ^ 2 =
          ((cv v) ^ 2 / (qv v) ^ 2) * qv v := by
        dsimp only [qv]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by have hlk := (hP_pos k).ne'; field_simp [hlk]
      rw [hrew]; field_simp [hqv_pos.ne']
    rw [hquad_zv] at hpsd_v
    have hle_div : R2 ≤ (cv v) ^ 2 / qv v := by linarith
    exact (le_div_iff₀ hqv_pos).mp hle_div
  set T : ℝ := ∑ k : Fin (m - 1), 1 / lam k
  have hsum_qv : ∑ v : Fin m, qv v = T := by
    dsimp only [qv, T]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_div]; congr 1
    have h1 : ∀ v : Fin m, (∑ p : Fin (m - 1), av v p * u k p) ^ 2 = ((Q *ᵥ u k) v) ^ 2 := fun v => rfl
    simp_rw [h1, hQz_sq (u k)]
    have h2 := EllipsoidSpectral.basis_inner_eq_dot Pperp hP k k; simp only [↓reduceIte] at h2
    simpa [u, sq] using h2
  have hsum_cv2 : ∑ v : Fin m, (cv v) ^ 2 = 1 + Nstar := by
    have ht : ∀ v : Fin m, (cv v) ^ 2 = (u0 v) ^ 2 + 2 * (u0 v * (Q *ᵥ ystar) v) + ((Q *ᵥ ystar) v) ^ 2 :=
      fun v => by dsimp only [cv]; ring
    simp_rw [ht, Finset.sum_add_distrib, ← Finset.mul_sum, hu0_norm, hQz_orth ystar, mul_zero, add_zero,
      hQz_sq ystar, hystar_norm]
  have hNstar_le : Nstar ≤ T * Qstar := by
    dsimp only [Nstar, Qstar]; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have hleT : 1 / lam k ≤ T :=
      Finset.single_le_sum (fun j _ => one_div_nonneg.mpr (hP_pos j).le) (Finset.mem_univ k)
    have hterm : (bk k) ^ 2 / (lam k) ^ 2 = (1 / lam k) * ((bk k) ^ 2 / lam k) := by ring
    rw [hterm]
    exact mul_le_mul_of_nonneg_right hleT (div_nonneg (sq_nonneg _) (hP_pos k).le)
  have hsum_bd := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hper_v v
  rw [← Finset.mul_sum, hsum_qv, hsum_cv2] at hsum_bd
  have hTρ : T * ρ₀ ≤ 1 := by dsimp only [R2] at hsum_bd; linarith
  exact (le_div_iff₀ hρ₀_pos).mpr hTρ

/-- **Exact 5-Line Cauchy–Schwarz Rank-1 Schur Domination Lemma (`D_w - (1/(m-1)) u₀ u₀ᵀ ≼ c (I - u₀ u₀ᵀ)`):**
    For any probability vector `w > 0` (`∑ w = 1`, `m ≥ 2`) and any `c > w_i` (`∀ i`) satisfying
    `∑ i, w_i (w_i - 1/(m-1)) / (c - w_i) ≤ 0`, every `v : Fin m → ℝ` obeys
    `∑ i, w_i v_i² - (∑ i, √w_i v_i)² / (m - 1) ≤ c (∑ i, v_i² - (∑ i, √w_i v_i)²)`. -/
theorem rank1_schur_diag_dom {m : ℕ} (hm : 2 ≤ m) (w : Fin m → ℝ)
    (hw_pos : ∀ i : Fin m, 0 < w i) (hw_sum : ∑ i : Fin m, w i = 1)
    (c : ℝ) (hc_gt : ∀ i : Fin m, w i < c)
    (hschur : ∑ i : Fin m, w i * (w i - 1 / ((m : ℝ) - 1)) / (c - w i) ≤ 0)
    (v : Fin m → ℝ) :
    (∑ i : Fin m, w i * (v i) ^ 2) - (∑ i : Fin m, Real.sqrt (w i) * v i) ^ 2 / ((m : ℝ) - 1) ≤
      c * ((∑ i : Fin m, (v i) ^ 2) - (∑ i : Fin m, Real.sqrt (w i) * v i) ^ 2) := by
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
    (fun i => Real.sqrt (w i) / Real.sqrt (c - w i))
    (fun i => Real.sqrt (c - w i) * v i)
  have hl : ∑ i : Fin m, (Real.sqrt (w i) / Real.sqrt (c - w i)) * (Real.sqrt (c - w i) * v i) =
      ∑ i : Fin m, Real.sqrt (w i) * v i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hc_pos : 0 < c - w i := sub_pos.mpr (hc_gt i)
    have hs : Real.sqrt (c - w i) ≠ 0 := (Real.sqrt_pos.mpr hc_pos).ne'
    field_simp [hs]
  have hr1 : ∑ i : Fin m, (Real.sqrt (w i) / Real.sqrt (c - w i)) ^ 2 = ∑ i : Fin m, w i / (c - w i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [div_pow, Real.sq_sqrt (hw_pos i).le, Real.sq_sqrt (sub_pos.mpr (hc_gt i)).le]
  have hr2 : ∑ i : Fin m, (Real.sqrt (c - w i) * v i) ^ 2 = ∑ i : Fin m, (c - w i) * (v i) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => by rw [mul_pow, Real.sq_sqrt (sub_pos.mpr (hc_gt i)).le]
  rw [hl, hr1, hr2] at hcs
  have hsum_id : (c - 1 / ((m : ℝ) - 1)) * (∑ i : Fin m, w i / (c - w i)) - 1 =
      ∑ i : Fin m, w i * (w i - 1 / ((m : ℝ) - 1)) / (c - w i) := by
    rw [Finset.mul_sum, ← hw_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hc_ne : c - w i ≠ 0 := (sub_pos.mpr (hc_gt i)).ne'
    field_simp [hc_ne]; ring
  have hcoeff_le : (c - 1 / ((m : ℝ) - 1)) * (∑ i : Fin m, w i / (c - w i)) ≤ 1 := by linarith only [hsum_id, hschur]
  have hr2_nn : 0 ≤ ∑ i : Fin m, (c - w i) * (v i) ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (sub_pos.mpr (hc_gt i)).le (sq_nonneg _)
  have hmain : (c - 1 / ((m : ℝ) - 1)) * (∑ i : Fin m, Real.sqrt (w i) * v i) ^ 2 ≤
      ∑ i : Fin m, (c - w i) * (v i) ^ 2 := by
    by_cases hc_ge : 0 ≤ c - 1 / ((m : ℝ) - 1)
    · have h1 := mul_le_mul_of_nonneg_left hcs hc_ge
      have h2 := mul_le_mul_of_nonneg_right hcoeff_le hr2_nn
      linarith only [h1, h2]
    · push Not at hc_ge
      have h1 : (c - 1 / ((m : ℝ) - 1)) * (∑ i : Fin m, Real.sqrt (w i) * v i) ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hc_ge.le (sq_nonneg _)
      linarith only [h1, hr2_nn]
  have hr2_eq : ∑ i : Fin m, (c - w i) * (v i) ^ 2 =
      c * (∑ i : Fin m, (v i) ^ 2) - ∑ i : Fin m, w i * (v i) ^ 2 := by
    simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hr2_eq] at hmain
  have hdiv_rew : (c - 1 / ((m : ℝ) - 1)) * (∑ i : Fin m, Real.sqrt (w i) * v i) ^ 2 =
      c * (∑ i : Fin m, Real.sqrt (w i) * v i) ^ 2 -
        (∑ i : Fin m, Real.sqrt (w i) * v i) ^ 2 / ((m : ℝ) - 1) := by ring
  linarith only [hmain, hdiv_rew]

/-- **Theorem 6.6(b) (Exact Weighted-Ellipsoid `D_w^{-1/2} A D_w^{1/2}` Similarity Bound — ALL `q ≥ 3`, ZERO `E_reg > 0`!):**
    For EVERY `PurePSDCriticalCore q m` (`q ≥ 3`, ANY weights `w > 0`, NO `E_reg > 0` assumption!)
    and ANY `c > w_i` (`∀ i`) satisfying `∑ i, w_i (w_i - 1/(m-1)) / (c - w_i) ≤ 0`:
    writing `u₀(i) := √w_i`, `B := D_w^{-1/2} A D_w^{1/2}` (similar to `A`, hence `tr(B^k) = 0` for
    all `1 ≤ k ≤ q`), and `Q` any orthonormal basis of `u₀⊥`, the reduced similarity matrix
    `B_perp := Qᵀ * B * Q` is invertible with inverse `N_perp` obeying
    `‖N_perp‖_F² < q² * c / (((q² - q₀²) / q₀²) * (1 - ∑ w_i²))`! -/
theorem PurePSDCriticalCore.weighted_ellipsoid_similarity_bound {q m : ℕ}
    (P : PurePSDCriticalCore q m)
    (c : ℝ) (hc_gt : ∀ i : Fin m, P.w i < c)
    (hschur : ∑ i : Fin m, P.w i * (P.w i - 1 / ((m : ℝ) - 1)) / (c - P.w i) ≤ 0) :
    let _ := P.decAdj
    let A : Matrix (Fin m) (Fin m) ℝ := Matrix.of (adjMat P.adj)
    let u0 : Fin m → ℝ := fun i => Real.sqrt (P.w i)
    let B : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j => (u0 i)⁻¹ * A i j * u0 j
    ∃ (Q : Matrix (Fin m) (Fin (m - 1)) ℝ) (N_perp : Matrix (Fin (m - 1)) (Fin (m - 1)) ℝ),
      Qᵀ * Q = 1 ∧
      Q * Qᵀ = 1 - Matrix.of (fun i j : Fin m => u0 i * u0 j) ∧
      (∀ p : Fin (m - 1), ∑ i : Fin m, u0 i * Q i p = 0) ∧
      (Qᵀ * B * Q) * N_perp = 1 ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ q → (B ^ k).trace = 0) ∧
      (∑ p₁ : Fin (m - 1), ∑ p₂ : Fin (m - 1), (N_perp p₁ p₂) ^ 2) <
        (q : ℝ) ^ 2 * c / ((((q : ℝ) ^ 2 - P.q₀ ^ 2) / P.q₀ ^ 2) * (1 - ∑ i : Fin m, P.w i ^ 2)) := by
  let _ := P.decAdj
  dsimp only
  have hm4 : 4 ≤ m := by have := P.hm; have := P.hq; omega
  have hm_ge4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm4
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hq_pos : (0 : ℝ) < (q : ℝ) := by have := P.hq; positivity
  have hq0_pos : 0 < P.q₀ := by linarith [P.hq₀_ge]
  let A : Matrix (Fin m) (Fin m) ℝ := Matrix.of (adjMat P.adj)
  let u0 : Fin m → ℝ := fun i => Real.sqrt (P.w i)
  have hu0_pos : ∀ i : Fin m, 0 < u0 i := fun i => Real.sqrt_pos.mpr (P.hw_pos i)
  have hu0_sq : ∀ i : Fin m, (u0 i) ^ 2 = P.w i := fun i => Real.sq_sqrt (P.hw_pos i).le
  have hu0_norm : ∑ i : Fin m, (u0 i) ^ 2 = 1 := by simp_rw [hu0_sq]; exact P.hw_sum
  let B : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j => (u0 i)⁻¹ * A i j * u0 j
  -- Similarity `B = S⁻¹ A S` implies `tr(B^k) = tr(A^k) = 0` for all `1 ≤ k ≤ q`!
  have htr_B : ∀ k : ℕ, 1 ≤ k → k ≤ q → (B ^ k).trace = 0 := by
    intro k hk1 hkq
    let S : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal u0
    let Sinv : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal (fun i => (u0 i)⁻¹)
    have hSSinv : S * Sinv = 1 := by
      ext i j; simp only [S, Sinv, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij; simp [mul_inv_cancel₀ (hu0_pos i).ne']
      · simp [hij]
    have hSinvS : Sinv * S = 1 := by
      ext i j; simp only [S, Sinv, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij; simp [inv_mul_cancel₀ (hu0_pos i).ne']
      · simp [hij]
    have hB_sim : B = Sinv * A * S := by
      ext i j; simp only [B, S, Sinv, Matrix.of_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
    have hpow : ∀ n : ℕ, B ^ n = Sinv * (A ^ n) * S := by
      intro n; induction n with
      | zero => rw [pow_zero, pow_zero, Matrix.mul_one, hSinvS]
      | succ n ih =>
        rw [pow_succ, pow_succ, ih, hB_sim]
        calc Sinv * A ^ n * S * (Sinv * A * S)
            = Sinv * A ^ n * (S * Sinv) * A * S := by simp only [Matrix.mul_assoc]
          _ = Sinv * (A ^ n * A) * S := by rw [hSSinv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [hpow k, Matrix.mul_assoc Sinv (A ^ k) S, Matrix.trace_mul_comm Sinv (A ^ k * S),
      Matrix.mul_assoc (A ^ k) S Sinv, hSSinv, Matrix.mul_one]
    exact isQFree_trace_pow_eq_zero P.hfree hk1 hkq
  -- Build `Mhat = D_w^{1/2} M̃_{Φ_q}(A) D_w^{1/2}`!
  let dIn : Fin m → ℝ := fun j => ∑ i : Fin m, A i j
  let Mq : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j =>
    (q : ℝ) ^ 2 * ((∑ k : Fin m, A k i * A k j) - dIn i * dIn j / ((m : ℝ) - 1)) +
      (1 - if i = j then (1 : ℝ) else 0)
  let Mhat : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j => u0 i * Mq i j * u0 j
  have hMq_symm : ∀ i j : Fin m, Mq i j = Mq j i := fun i j => by
    simp only [Mq, Matrix.of_apply]
    have h1 : ∑ k : Fin m, A k j * A k i = ∑ k : Fin m, A k i * A k j :=
      Finset.sum_congr rfl fun k _ => mul_comm _ _
    rw [h1, mul_comm (dIn j)]; by_cases hij : i = j <;> simp [hij, eq_comm]
  have hMhat : Mhat.IsHermitian := by
    ext i j; simp only [Matrix.conjTranspose_apply, star_trivial, Mhat, Matrix.of_apply]
    rw [hMq_symm j i]; ring
  have hMq_quad : ∀ x : Fin m → ℝ,
      ∑ i : Fin m, ∑ j : Fin m, x i * Mq i j * x j = mSubMatFormR (adjMat P.adj) (q : ℝ) x := fun x => by
    have hterm : ∀ i j : Fin m, x i * Mq i j * x j =
        (q : ℝ) ^ 2 * (∑ k : Fin m, (A k i * x i) * (A k j * x j)) -
        ((q : ℝ) ^ 2 / ((m : ℝ) - 1)) * ((dIn i * x i) * (dIn j * x j)) +
        x i * x j - (if i = j then (x i) ^ 2 else 0) := fun i j => by
      simp only [Mq, Matrix.of_apply]
      have hsum : x i * (∑ k, A k i * A k j) * x j = ∑ k, (A k i * x i) * (A k j * x j) := by
        rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte]
        have : x i * ((q : ℝ) ^ 2 * ((∑ k, A k i * A k i) - dIn i * dIn i / ((m : ℝ) - 1)) + (1 - 1)) * x i =
            (q : ℝ) ^ 2 * (x i * (∑ k, A k i * A k i) * x i) -
            ((q : ℝ) ^ 2 / ((m : ℝ) - 1)) * ((dIn i * x i) * (dIn i * x i)) := by ring
        rw [this, hsum]; ring
      · simp only [hij, ↓reduceIte]
        have : x i * ((q : ℝ) ^ 2 * ((∑ k, A k i * A k j) - dIn i * dIn j / ((m : ℝ) - 1)) + (1 - 0)) * x j =
            (q : ℝ) ^ 2 * (x i * (∑ k, A k i * A k j) * x j) -
            ((q : ℝ) ^ 2 / ((m : ℝ) - 1)) * ((dIn i * x i) * (dIn j * x j)) + x i * x j := by ring
        rw [this, hsum]; ring
    simp_rw [hterm]
    have hsplit : ∑ i : Fin m, ∑ j : Fin m,
        ((q : ℝ) ^ 2 * (∑ k : Fin m, (A k i * x i) * (A k j * x j)) -
          ((q : ℝ) ^ 2 / ((m : ℝ) - 1)) * ((dIn i * x i) * (dIn j * x j)) +
          x i * x j - (if i = j then (x i) ^ 2 else 0)) =
        (q : ℝ) ^ 2 * (∑ i, ∑ j, ∑ k, (A k i * x i) * (A k j * x j)) -
        ((q : ℝ) ^ 2 / ((m : ℝ) - 1)) * (∑ i, ∑ j, (dIn i * x i) * (dIn j * x j)) +
        (∑ i, ∑ j, x i * x j) - (∑ i, ∑ j, if i = j then (x i) ^ 2 else 0) := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsplit]
    have hS1 : ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, (A k i * x i) * (A k j * x j) =
        ∑ k : Fin m, (∑ j : Fin m, A k j * x j) ^ 2 := by
      calc ∑ i, ∑ j, ∑ k, (A k i * x i) * (A k j * x j)
          = ∑ i, ∑ k, ∑ j, (A k i * x i) * (A k j * x j) := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ k, ∑ i, ∑ j, (A k i * x i) * (A k j * x j) := Finset.sum_comm
        _ = ∑ k, (∑ j, A k j * x j) ^ 2 := Finset.sum_congr rfl fun k _ => by
              rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    have hS2 : ∑ i : Fin m, ∑ j : Fin m, (dIn i * x i) * (dIn j * x j) =
        (∑ k : Fin m, ∑ j : Fin m, A k j * x j) ^ 2 := by
      have hsum : ∑ i : Fin m, dIn i * x i = ∑ k : Fin m, ∑ j : Fin m, A k j * x j := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => by dsimp [dIn]; rw [Finset.sum_mul]
      rw [← hsum, sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    have hS3 : ∑ i : Fin m, ∑ j : Fin m, x i * x j = (∑ i : Fin m, x i) ^ 2 := by
      rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    have hS4 : ∑ i : Fin m, ∑ j : Fin m, (if i = j then (x i) ^ 2 else 0) = ∑ i : Fin m, (x i) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]; simp; intro j _ hji; simp [hji.symm]; intro h; exact absurd (Finset.mem_univ i) h
    rw [hS1, hS2, hS3, hS4]; unfold mSubMatFormR matVec; rw [Fintype.card_fin]
    dsimp only [A, Matrix.of_apply]; ring
  have hMhat_quad : ∀ z : Fin m → ℝ,
      ∑ i : Fin m, ∑ j : Fin m, z i * Mhat i j * z j =
        mSubMatFormR (adjMat P.adj) (q : ℝ) (fun i => u0 i * z i) := fun z => by
    rw [← hMq_quad (fun i => u0 i * z i)]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      simp only [Mhat, Matrix.of_apply]; ring
  -- Exact evaluation `u₀ᵀ Mhat u₀ = -((q² - q₀²) / q₀²) * (1 - ∑ w_i²) < 0`!
  have h1_sub_w2_pos : 0 < 1 - ∑ i : Fin m, P.w i ^ 2 :=
    EllipsoidSpectral.one_sub_sum_sq_pos (by omega : 2 ≤ m) P.w P.hw_pos P.hw_sum
  have hu0_val : ∑ i : Fin m, ∑ j : Fin m, u0 i * Mhat i j * u0 j =
      -((((q : ℝ) ^ 2 - P.q₀ ^ 2) / P.q₀ ^ 2) * (1 - ∑ i : Fin m, P.w i ^ 2)) := by
    rw [hMhat_quad u0]
    have huu : (fun i => u0 i * u0 i) = P.w := funext fun i => by rw [← sq, hu0_sq i]
    rw [huu]
    have hAw_sum : ∑ u : Fin m, matVec (adjMat P.adj) P.w u = ((m : ℝ) - 1) * P.t / P.q₀ := by
      have hr : ∑ u : Fin m, P.r u = ∑ u : Fin m, (P.t - P.q₀ * matVec (adjMat P.adj) P.w u) :=
        Finset.sum_congr rfl fun u _ => P.hr_def u
      rw [P.hr_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.mul_sum] at hr
      field_simp [hq0_pos.ne']; linarith
    have hzero_mSub : mSubMatFormR (adjMat P.adj) P.q₀ P.w = 0 := by
      have h0 := P.hzero
      unfold normUsqShiftR at h0
      simp_rw [← matVec_adjMat_eq_outN] at h0
      have hsum_sq : ∑ u : Fin m, (P.t - P.q₀ * matVec (adjMat P.adj) P.w u) ^ 2 =
          (m : ℝ) * P.t ^ 2 - 2 * P.t * P.q₀ * (∑ u : Fin m, matVec (adjMat P.adj) P.w u) +
          P.q₀ ^ 2 * ∑ u : Fin m, (matVec (adjMat P.adj) P.w u) ^ 2 := by
        have ht : ∀ u, (P.t - P.q₀ * matVec (adjMat P.adj) P.w u) ^ 2 =
            P.t ^ 2 - (2 * P.t * P.q₀) * matVec (adjMat P.adj) P.w u +
              P.q₀ ^ 2 * (matVec (adjMat P.adj) P.w u) ^ 2 := fun u => by ring
        simp_rw [ht, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
      unfold mSubMatFormR; rw [Fintype.card_fin, P.hw_sum]
      rw [hsum_sq, P.hw_sum, hAw_sum] at h0
      rw [hAw_sum]
      have hsimp1 : P.q₀ ^ 2 * (((m : ℝ) - 1) * P.t / P.q₀) ^ 2 / ((m : ℝ) - 1) = ((m : ℝ) - 1) * P.t ^ 2 := by
        field_simp [hq0_pos.ne', hm1_pos.ne']
      have hsimp2 : 2 * P.t * P.q₀ * (((m : ℝ) - 1) * P.t / P.q₀) = 2 * ((m : ℝ) - 1) * P.t ^ 2 := by
        field_simp [hq0_pos.ne']
      rw [mul_sub, ← mul_div_assoc, hsimp1]
      linarith only [h0, hsimp2]
    unfold mSubMatFormR at hzero_mSub ⊢
    rw [Fintype.card_fin, P.hw_sum] at hzero_mSub ⊢
    set Qv : ℝ := (∑ u, (matVec (adjMat P.adj) P.w u) ^ 2) - (∑ u, matVec (adjMat P.adj) P.w u) ^ 2 / ((m : ℝ) - 1)
    have hQv : P.q₀ ^ 2 * Qv = -(1 - ∑ u, P.w u ^ 2) := by linarith only [hzero_mSub]
    have hQv' : Qv = -(1 - ∑ u, P.w u ^ 2) / P.q₀ ^ 2 := by rw [eq_div_iff (sq_pos_of_pos hq0_pos).ne']; linarith
    rw [hQv']; field_simp [(sq_pos_of_pos hq0_pos).ne']; ring
  have hγ_pos : 0 < ((q : ℝ) ^ 2 - P.q₀ ^ 2) / P.q₀ ^ 2 := by
    have hlt : P.q₀ ^ 2 < (q : ℝ) ^ 2 := sq_lt_sq' (by linarith) P.hq₀_lt
    exact div_pos (by linarith) (sq_pos_of_pos hq0_pos)
  have hu0_neg : ∑ i : Fin m, ∑ j : Fin m, u0 i * Mhat i j * u0 j < 0 := by
    rw [hu0_val]; exact neg_neg_of_pos (mul_pos hγ_pos h1_sub_w2_pos)
  have hsub_psd : ∀ (v : Fin m) (y : Fin m → ℝ), y v = 0 →
      0 ≤ ∑ i : Fin m, ∑ j : Fin m, y i * Mhat i j * y j := fun v y hyv => by
    rw [hMhat_quad y]
    exact P.proper_submatrix_PSD v (fun i => u0 i * y i) (by simp [hyv])
  obtain ⟨Q, hQTQ, hQQT, hQ_col⟩ := exists_orthonormal_compl_unit (by omega : 2 ≤ m) u0 hu0_norm
  obtain ⟨hP, hP_pos, htr_le⟩ := unit_ellipsoid_trace_bound (by omega : 3 ≤ m)
    Mhat hMhat u0 hu0_pos hu0_norm hu0_neg hsub_psd Q hQTQ hQQT hQ_col
  -- Pick `wmin = min_i P.w i > 0` and apply `Bred_inv_frob_le_of_Pperp_dom` to `(1 / wmin) • (Qᵀ Mhat Q)`!
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image Finset.univ P.w ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  set wmin : ℝ := P.w i₀
  have hwmin_pos : 0 < wmin := P.hw_pos i₀
  have hwmin_le : ∀ i : Fin m, wmin ≤ P.w i := fun i => hi₀ i (Finset.mem_univ i)
  have hc_pos : 0 < c := lt_trans hwmin_pos (hc_gt i₀)
  let B_perp : Matrix (Fin (m - 1)) (Fin (m - 1)) ℝ := Qᵀ * B * Q
  let Pscal : Matrix (Fin (m - 1)) (Fin (m - 1)) ℝ := (1 / wmin) • (Qᵀ * Mhat * Q)
  have hPscal : Pscal.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    dsimp only [Pscal]
    rw [Matrix.transpose_smul]
    have hPT : (Qᵀ * Mhat * Q)ᵀ = Qᵀ * Mhat * Q := by
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hP
    rw [hPT]
  have hPscal_pos : ∀ k : Fin (m - 1), 0 < hPscal.eigenvalues k := by
    intro k
    let y : Fin (m - 1) → ℝ := fun p => (hPscal.eigenvectorBasis k).ofLp p
    have hy_norm : ∑ p, (y p) ^ 2 = 1 := by
      have h1 := EllipsoidSpectral.basis_inner_eq_dot Pscal hPscal k k; simp only [↓reduceIte] at h1
      simpa [y, sq] using h1
    have hq1 : ∑ p₁, ∑ p₂, y p₁ * Pscal p₁ p₂ * y p₂ = hPscal.eigenvalues k := by
      rw [EllipsoidSpectral.basis_quad_eq Pscal hPscal y, Finset.sum_eq_single k]
      · have h1 := EllipsoidSpectral.basis_inner_eq_dot Pscal hPscal k k; simp only [↓reduceIte] at h1
        change hPscal.eigenvalues k * (∑ p, y p * (hPscal.eigenvectorBasis k).ofLp p) ^ 2 = hPscal.eigenvalues k
        rw [show ∑ p, y p * (hPscal.eigenvectorBasis k).ofLp p = 1 from h1]; ring
      · intro j _ hjk
        have h1 := EllipsoidSpectral.basis_inner_eq_dot Pscal hPscal k j; simp only [hjk.symm, ↓reduceIte] at h1
        change hPscal.eigenvalues j * (∑ p, y p * (hPscal.eigenvectorBasis j).ofLp p) ^ 2 = 0
        rw [show ∑ p, y p * (hPscal.eigenvectorBasis j).ofLp p = 0 from h1]; ring
      · intro h; exact absurd (Finset.mem_univ k) h
    have hq2 : ∑ p₁, ∑ p₂, y p₁ * Pscal p₁ p₂ * y p₂ =
        (1 / wmin) * ∑ p₁, ∑ p₂, y p₁ * (Qᵀ * Mhat * Q) p₁ p₂ * y p₂ := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p₁ _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p₂ _ => by
        simp only [Pscal, Matrix.smul_apply, smul_eq_mul]; ring
    have hpos_P : 0 < ∑ p₁, ∑ p₂, y p₁ * (Qᵀ * Mhat * Q) p₁ p₂ * y p₂ := by
      rw [EllipsoidSpectral.basis_quad_eq (Qᵀ * Mhat * Q) hP y]
      have hsum_sq : ∑ j : Fin (m - 1), (∑ p, y p * (hP.eigenvectorBasis j).ofLp p) ^ 2 = 1 := by
        have hp := EllipsoidSpectral.basis_parseval (Qᵀ * Mhat * Q) hP y y
        have hsq : ∑ p, y p * y p = 1 := by
          have : ∀ p, y p * y p = (y p) ^ 2 := fun p => (sq _).symm
          simp_rw [this]; exact hy_norm
        simpa [sq, hsq] using hp
      have hex : ∃ j : Fin (m - 1), 0 < (∑ p, y p * (hP.eigenvectorBasis j).ofLp p) ^ 2 := by
        by_contra hall; push Not at hall
        have h0 : ∑ j : Fin (m - 1), (∑ p, y p * (hP.eigenvectorBasis j).ofLp p) ^ 2 = 0 :=
          Finset.sum_eq_zero fun j _ => le_antisymm (hall j) (sq_nonneg _)
        linarith
      obtain ⟨j₀, hj₀⟩ := hex
      exact lt_of_lt_of_le (mul_pos (hP_pos j₀) hj₀)
        (Finset.single_le_sum (f := fun j => hP.eigenvalues j * (∑ p, y p * (hP.eigenvectorBasis j).ofLp p) ^ 2)
          (fun j _ => mul_nonneg (hP_pos j).le (sq_nonneg _)) (Finset.mem_univ j₀))
    rw [← hq1, hq2]; exact mul_pos (one_div_pos.mpr hwmin_pos) hpos_P
  -- Trace identity: `∑ k, 1 / (hPscal.eigenvalues k + 1) < wmin * ∑ k, 1 / hP.eigenvalues k`!
  have htr_scal : ∑ k : Fin (m - 1), 1 / (hPscal.eigenvalues k + 1) < wmin * ∑ k : Fin (m - 1), 1 / hP.eigenvalues k := by
    have huniv_ne : (Finset.univ : Finset (Fin (m - 1))).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    have hlt1 : ∑ k : Fin (m - 1), 1 / (hPscal.eigenvalues k + 1) < ∑ k : Fin (m - 1), 1 / hPscal.eigenvalues k :=
      Finset.sum_lt_sum_of_nonempty huniv_ne fun k _ => one_div_lt_one_div_of_lt (hPscal_pos k) (by linarith)
    -- Show `∑ 1 / λ(Pscal) = wmin * ∑ 1 / λ(P)` by trace of inverse (`Pscal⁻¹ = wmin • P⁻¹`)!
    have heq_tr : ∑ k : Fin (m - 1), 1 / hPscal.eigenvalues k = wmin * ∑ k : Fin (m - 1), 1 / hP.eigenvalues k := by
      let Pinv : Matrix (Fin (m - 1)) (Fin (m - 1)) ℝ :=
        Matrix.of fun i j => ∑ k : Fin (m - 1), (1 / hP.eigenvalues k) *
          (hP.eigenvectorBasis k).ofLp i * (hP.eigenvectorBasis k).ofLp j
      let SinvM : Matrix (Fin (m - 1)) (Fin (m - 1)) ℝ :=
        Matrix.of fun i j => ∑ k : Fin (m - 1), (1 / hPscal.eigenvalues k) *
          (hPscal.eigenvectorBasis k).ofLp i * (hPscal.eigenvectorBasis k).ofLp j
      have hP_mul : (Qᵀ * Mhat * Q) * Pinv = 1 := by
        ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
        have hcomp := spectral_basis_completeness (Qᵀ * Mhat * Q) hP
          (fun a => if a = j then (1 : ℝ) else 0) i
        have h1 : ∀ k, (∑ a, (if a = j then (1 : ℝ) else 0) * (hP.eigenvectorBasis k).ofLp a) =
            (hP.eigenvectorBasis k).ofLp j := fun k => by
          rw [Finset.sum_eq_single j]; simp; intro a _ haj; simp [haj]; intro h; exact absurd (Finset.mem_univ j) h
        simp_rw [h1] at hcomp
        have hev : ∀ k, ∑ l, (Qᵀ * Mhat * Q) i l * (hP.eigenvectorBasis k).ofLp l =
            hP.eigenvalues k * (hP.eigenvectorBasis k).ofLp i := fun k => by
          have h := congrFun (hP.mulVec_eigenvectorBasis k) i
          simpa [Matrix.mulVec, dotProduct, mul_comm] using h
        have hrew : ∑ l, (Qᵀ * Mhat * Q) i l * Pinv l j =
            ∑ k, (1 / hP.eigenvalues k) * (∑ l, (Qᵀ * Mhat * Q) i l * (hP.eigenvectorBasis k).ofLp l) *
              (hP.eigenvectorBasis k).ofLp j := by
          simp only [Pinv, Matrix.of_apply, Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun l _ => by ring
        rw [hrew]; simp_rw [hev]
        have hcancel : ∀ k, (1 / hP.eigenvalues k) * (hP.eigenvalues k * (hP.eigenvectorBasis k).ofLp i) *
            (hP.eigenvectorBasis k).ofLp j = (hP.eigenvectorBasis k).ofLp j * (hP.eigenvectorBasis k).ofLp i := fun k => by
          have hk := (hP_pos k).ne'; field_simp [hk]
        simp_rw [hcancel]; exact hcomp
      have hS_mul : SinvM * Pscal = 1 := by
        ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
        have hcomp := spectral_basis_completeness Pscal hPscal
          (fun a => if a = j then (1 : ℝ) else 0) i
        have h1 : ∀ k, (∑ a, (if a = j then (1 : ℝ) else 0) * (hPscal.eigenvectorBasis k).ofLp a) =
            (hPscal.eigenvectorBasis k).ofLp j := fun k => by
          rw [Finset.sum_eq_single j]; simp; intro a _ haj; simp [haj]; intro h; exact absurd (Finset.mem_univ j) h
        simp_rw [h1] at hcomp
        have hev : ∀ k, ∑ l, (hPscal.eigenvectorBasis k).ofLp l * Pscal l j =
            hPscal.eigenvalues k * (hPscal.eigenvectorBasis k).ofLp j := fun k => by
          have h := congrFun (hPscal.mulVec_eigenvectorBasis k) j
          have hsym : ∀ l, Pscal j l = Pscal l j := fun l => by
            have := congrFun (congrFun hPscal j) l; simpa [Matrix.conjTranspose_apply] using this.symm
          have h2 : ∑ l, (hPscal.eigenvectorBasis k).ofLp l * Pscal l j =
              ∑ l, Pscal j l * (hPscal.eigenvectorBasis k).ofLp l :=
            Finset.sum_congr rfl fun l _ => by rw [hsym l, mul_comm]
          rw [h2]; simpa [Matrix.mulVec, dotProduct] using h
        have hrew : ∑ l, SinvM i l * Pscal l j =
            ∑ k, (1 / hPscal.eigenvalues k) * (hPscal.eigenvectorBasis k).ofLp i *
              (∑ l, (hPscal.eigenvectorBasis k).ofLp l * Pscal l j) := by
          simp only [SinvM, Matrix.of_apply, Finset.sum_mul]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by ring
        rw [hrew]; simp_rw [hev]
        have hcancel : ∀ k, (1 / hPscal.eigenvalues k) * (hPscal.eigenvectorBasis k).ofLp i *
            (hPscal.eigenvalues k * (hPscal.eigenvectorBasis k).ofLp j) =
            (hPscal.eigenvectorBasis k).ofLp j * (hPscal.eigenvectorBasis k).ofLp i := fun k => by
          have hk := (hPscal_pos k).ne'; field_simp [hk]
        simp_rw [hcancel]; exact hcomp
      have hSinv_eq : SinvM = wmin • Pinv := by
        have h1 : Pscal * (wmin • Pinv) = 1 := by
          dsimp only [Pscal]
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, one_div_mul_cancel hwmin_pos.ne', one_smul, hP_mul]
        calc SinvM = SinvM * 1 := (Matrix.mul_one _).symm
          _ = SinvM * (Pscal * (wmin • Pinv)) := by rw [h1]
          _ = (SinvM * Pscal) * (wmin • Pinv) := (Matrix.mul_assoc _ _ _).symm
          _ = wmin • Pinv := by rw [hS_mul, Matrix.one_mul]
      have htr_Pinv : Pinv.trace = ∑ k : Fin (m - 1), 1 / hP.eigenvalues k := by
        rw [Matrix.trace]; simp only [Matrix.diag_apply, Pinv, Matrix.of_apply]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        have h1 : ∑ i, (1 / hP.eigenvalues k) * (hP.eigenvectorBasis k).ofLp i * (hP.eigenvectorBasis k).ofLp i =
            (1 / hP.eigenvalues k) * ∑ i, (hP.eigenvectorBasis k).ofLp i * (hP.eigenvectorBasis k).ofLp i := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        rw [h1]
        have h2 := EllipsoidSpectral.basis_inner_eq_dot (Qᵀ * Mhat * Q) hP k k; simp only [↓reduceIte] at h2
        rw [h2, mul_one]
      have htr_Sinv : SinvM.trace = ∑ k : Fin (m - 1), 1 / hPscal.eigenvalues k := by
        rw [Matrix.trace]; simp only [Matrix.diag_apply, SinvM, Matrix.of_apply]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        have h1 : ∑ i, (1 / hPscal.eigenvalues k) * (hPscal.eigenvectorBasis k).ofLp i *
              (hPscal.eigenvectorBasis k).ofLp i =
            (1 / hPscal.eigenvalues k) * ∑ i, (hPscal.eigenvectorBasis k).ofLp i *
              (hPscal.eigenvectorBasis k).ofLp i := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        rw [h1]
        have h2 := EllipsoidSpectral.basis_inner_eq_dot Pscal hPscal k k; simp only [↓reduceIte] at h2
        rw [h2, mul_one]
      rw [← htr_Sinv, hSinv_eq, Matrix.trace_smul, smul_eq_mul, htr_Pinv]
    linarith
  -- Domination: `yᵀ Pscal y + ‖y‖² ≤ ((q * √(c / wmin))²) * ‖B_perp y‖²`!
  set κ : ℝ := (q : ℝ) * Real.sqrt (c / wmin)
  have hκ_pos : 0 < κ := mul_pos hq_pos (Real.sqrt_pos.mpr (div_pos hc_pos hwmin_pos))
  have hκ_sq : κ ^ 2 = (q : ℝ) ^ 2 * c / wmin := by
    dsimp only [κ]; rw [mul_pow, Real.sq_sqrt (div_pos hc_pos hwmin_pos).le]; ring
  have hdom : ∀ y : Fin (m - 1) → ℝ,
      (∑ i, ∑ j, y i * Pscal i j * y j) + (∑ i, (y i) ^ 2) ≤ κ ^ 2 * ∑ p, ((B_perp *ᵥ y) p) ^ 2 := by
    intro y
    let z : Fin m → ℝ := Q *ᵥ y
    have hz_orth : ∑ i : Fin m, u0 i * z i = 0 := by
      dsimp only [z, Matrix.mulVec, dotProduct]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun p _ => by
        have : ∀ i, u0 i * (Q i p * y p) = (u0 i * Q i p) * y p := fun i => by ring
        simp_rw [this, ← Finset.sum_mul, hQ_col p, zero_mul]
    have hz_sq : ∑ i : Fin m, (z i) ^ 2 = ∑ p : Fin (m - 1), (y p) ^ 2 := by
      have h1 : ∑ i : Fin m, (z i) ^ 2 = dotProduct y ((Qᵀ * Q) *ᵥ y) := by
        dsimp only [z]; rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
        simp only [dotProduct]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [h1, hQTQ, Matrix.one_mulVec]; simp only [dotProduct]
      refine Finset.sum_congr rfl fun p _ => by ring
    have hPquad : ∑ i, ∑ j, y i * (Qᵀ * Mhat * Q) i j * y j = ∑ i, ∑ j, z i * Mhat i j * z j := by
      have hl : ∑ p₁, ∑ p₂, y p₁ * (Qᵀ * Mhat * Q) p₁ p₂ * y p₂ = dotProduct y ((Qᵀ * Mhat * Q) *ᵥ y) := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun p₂ _ => by ring
      have hr : ∑ i, ∑ j, z i * Mhat i j * z j = dotProduct z (Mhat *ᵥ z) := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [hl, hr]
      calc dotProduct y ((Qᵀ * Mhat * Q) *ᵥ y)
          = dotProduct y (Qᵀ *ᵥ (Mhat *ᵥ z)) := by dsimp only [z]; rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = dotProduct z (Mhat *ᵥ z) := by dsimp only [z]; rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    have hPscal_q : ∑ i, ∑ j, y i * Pscal i j * y j = (1 / wmin) * ∑ i, ∑ j, z i * Mhat i j * z j := by
      rw [← hPquad, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by
        simp only [Pscal, Matrix.smul_apply, smul_eq_mul]; ring
    let v : Fin m → ℝ := B *ᵥ z
    have hv_eq : ∀ k : Fin m, u0 k * v k = matVec (adjMat P.adj) (fun j => u0 j * z j) k := fun k => by
      dsimp only [v, B, Matrix.mulVec, dotProduct, matVec, A, Matrix.of_apply]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hu : u0 k ≠ 0 := (hu0_pos k).ne'
      field_simp [hu]
    have hv_sq : ∀ k : Fin m, P.w k * (v k) ^ 2 = (matVec (adjMat P.adj) (fun j => u0 j * z j) k) ^ 2 := fun k => by
      rw [← hv_eq k, mul_pow, hu0_sq k]
    have hMhat_val : ∑ i, ∑ j, z i * Mhat i j * z j =
        (q : ℝ) ^ 2 * ((∑ k : Fin m, P.w k * (v k) ^ 2) - (∑ k : Fin m, u0 k * v k) ^ 2 / ((m : ℝ) - 1)) -
        ∑ i : Fin m, P.w i * (z i) ^ 2 := by
      rw [hMhat_quad z]; unfold mSubMatFormR; rw [Fintype.card_fin]
      simp_rw [← hv_sq, ← hv_eq, hz_orth]
      have hsq : ∑ i : Fin m, (u0 i * z i) ^ 2 = ∑ i : Fin m, P.w i * (z i) ^ 2 :=
        Finset.sum_congr rfl fun i _ => by rw [mul_pow, hu0_sq i]
      rw [hsq]; ring
    have hwmin_bd : wmin * ∑ p : Fin (m - 1), (y p) ^ 2 ≤ ∑ i : Fin m, P.w i * (z i) ^ 2 := by
      rw [← hz_sq, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hwmin_le i) (sq_nonneg _)
    have hrhs_eq : ∑ p : Fin (m - 1), ((B_perp *ᵥ y) p) ^ 2 =
        (∑ k : Fin m, (v k) ^ 2) - (∑ k : Fin m, u0 k * v k) ^ 2 := by
      have hBy : B_perp *ᵥ y = Qᵀ *ᵥ v := by
        dsimp only [B_perp, v, z]; rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      rw [hBy]
      have h1 : ∑ p : Fin (m - 1), ((Qᵀ *ᵥ v) p) ^ 2 = dotProduct v ((Q * Qᵀ) *ᵥ v) := by
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
        simp only [dotProduct, Matrix.vecMul, Matrix.mulVec]
        refine Finset.sum_congr rfl fun p _ => ?_
        have h1' : ∑ i, v i * Q i p = ∑ i, Qᵀ p i * v i := Finset.sum_congr rfl fun i _ => mul_comm _ _
        rw [h1', sq]
      rw [h1, hQQT, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
      have hvv : dotProduct v v = ∑ k, (v k) ^ 2 := by
        simp only [dotProduct]; refine Finset.sum_congr rfl fun k _ => by ring
      have hvUv : dotProduct v ((Matrix.of fun i j : Fin m => u0 i * u0 j) *ᵥ v) = (∑ k, u0 k * v k) ^ 2 := by
        simp only [dotProduct, Matrix.mulVec, Matrix.of_apply]
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      rw [hvv, hvUv]
    have hrank1 := rank1_schur_diag_dom (by omega : 2 ≤ m) P.w P.hw_pos P.hw_sum c hc_gt hschur v
    have hmul_q : (q : ℝ) ^ 2 * ((∑ k : Fin m, P.w k * (v k) ^ 2) - (∑ k : Fin m, u0 k * v k) ^ 2 / ((m : ℝ) - 1)) ≤
        (q : ℝ) ^ 2 * c * ((∑ k : Fin m, (v k) ^ 2) - (∑ k : Fin m, u0 k * v k) ^ 2) := by
      have h1 := mul_le_mul_of_nonneg_left hrank1 (sq_nonneg (q : ℝ))
      dsimp only [u0] at h1 ⊢; linarith only [h1]
    rw [hPscal_q, hMhat_val, hrhs_eq, hκ_sq]
    have hle1 : (∑ i, ∑ j, z i * Mhat i j * z j) + wmin * ∑ p, (y p) ^ 2 ≤
        (q : ℝ) ^ 2 * c * ((∑ k, (v k) ^ 2) - (∑ k, u0 k * v k) ^ 2) := by
      rw [hMhat_val]; linarith only [hwmin_bd, hmul_q]
    have hmul_inv := mul_le_mul_of_nonneg_left hle1 (one_div_nonneg.mpr hwmin_pos.le)
    have hrew1 : (1 / wmin) * ((∑ i, ∑ j, z i * Mhat i j * z j) + wmin * ∑ p, (y p) ^ 2) =
        (1 / wmin) * (∑ i, ∑ j, z i * Mhat i j * z j) + ∑ p, (y p) ^ 2 := by
      field_simp [hwmin_pos.ne']
    have hrew2 : (1 / wmin) * ((q : ℝ) ^ 2 * c * ((∑ k, (v k) ^ 2) - (∑ k, u0 k * v k) ^ 2)) =
        (q : ℝ) ^ 2 * c / wmin * ((∑ k, (v k) ^ 2) - (∑ k, u0 k * v k) ^ 2) := by ring
    rw [hMhat_val] at hrew1 hmul_inv
    linarith only [hmul_inv, hrew1, hrew2]
  obtain ⟨N_perp, hBN, hN_frob⟩ :=
    EllipsoidSpectral.Bred_inv_frob_le_of_Pperp_dom Pscal hPscal hPscal_pos κ hκ_pos B_perp hdom
  refine ⟨Q, N_perp, hQTQ, hQQT, hQ_col, hBN, htr_B, ?_⟩
  have htr_mul : wmin * ∑ k : Fin (m - 1), 1 / hP.eigenvalues k ≤
      wmin * (1 / ((((q : ℝ) ^ 2 - P.q₀ ^ 2) / P.q₀ ^ 2) * (1 - ∑ i : Fin m, P.w i ^ 2))) := by
    rw [hu0_val, neg_neg] at htr_le
    exact mul_le_mul_of_nonneg_left htr_le hwmin_pos.le
  have hlt_w : (1 / κ ^ 2) * ∑ p₁, ∑ p₂, (N_perp p₁ p₂) ^ 2 <
      wmin * (1 / ((((q : ℝ) ^ 2 - P.q₀ ^ 2) / P.q₀ ^ 2) * (1 - ∑ i : Fin m, P.w i ^ 2))) :=
    lt_of_le_of_lt hN_frob (lt_of_lt_of_le htr_scal htr_mul)
  have hmul_k := mul_lt_mul_of_pos_left hlt_w (sq_pos_of_pos hκ_pos)
  have hl_eq : κ ^ 2 * ((1 / κ ^ 2) * ∑ p₁, ∑ p₂, (N_perp p₁ p₂) ^ 2) =
      ∑ p₁, ∑ p₂, (N_perp p₁ p₂) ^ 2 := by field_simp [(sq_pos_of_pos hκ_pos).ne']
  have hr_eq : κ ^ 2 * (wmin * (1 / ((((q : ℝ) ^ 2 - P.q₀ ^ 2) / P.q₀ ^ 2) * (1 - ∑ i : Fin m, P.w i ^ 2)))) =
      (q : ℝ) ^ 2 * c / ((((q : ℝ) ^ 2 - P.q₀ ^ 2) / P.q₀ ^ 2) * (1 - ∑ i : Fin m, P.w i ^ 2)) := by
    rw [hκ_sq]; field_simp [hwmin_pos.ne']
  linarith only [hmul_k, hl_eq, hr_eq]


end

end LeanCH.DirectCapstone
