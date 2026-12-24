/-
  LeanCH/DATG/WalkCovarianceAndWitnessBridge.lean
  Stage `§5.24` Modular Leaf Module #1 (Module 28) — Walk Covariance Pair-Sum,
  Spectral Routing Load `L⁻¹`, Two-Slot Prefix Routing, Universal `1/16`
  Alternating-Cycle Bound, Invertible Finite-Time Orientation Recovery,
  Covariance-to-Witness Bridge (Disjoint Packing, Fractional Cover, Low-Trace,
  Independent-Energy Survival & Chord Inequality, Arc-Gap Survival), and Sharp
  Nonlinear Mask-Loss Bounds (Parabolic Sandwich & Huber-Tilt 4-Lipschitz).
  (`Astra DATG v12 Track A` §§1, 2.2, 4.1, 6.1–6.2, 6.5, 8.1–8.2.)

  Part of the modularized `DATG.Capstone` theorem catalog.
-/
import LeanCH.DATG.GirthPartitionCohomology
import LeanCH.DATG.AllQComplementaryPencil
import LeanCH.DATG.TournamentFlagAndHodge

open scoped BigOperators Classical
open Finset

namespace DATG.Capstone

/-! ==========================================================================
    §5.24A. Walk Covariance, Routing Load, `1/16` Alternating Bound,
            Orientation Recovery, Witness Bridge, & Nonlinear Mask-Loss Bounds
    ========================================================================== -/

/-! ### Part 1 — Walk Covariance Pair-Sum, Routing Load `L⁻¹`, & `1/16` Bound
    (`Track A` §§1.1, 1.2, 2.2) -/

/-- Within-fiber conditional variance on a subset `S` of walks. -/
noncomputable def walkCovQuadOn {W B : Type*} [DecidableEq B]
    (S : Finset W) (e : W → B) (m F : W → ℝ) [Fintype B] : ℝ :=
  ∑ b : B,
    let Fb := S.filter fun w => e w = b
    let z := ∑ w ∈ Fb, m w
    let μ := (∑ w ∈ Fb, m w * F w) / z
    ∑ w ∈ Fb, m w * (F w - μ) ^ 2

/-- Within-fiber conditional variance over all walks `W` (`Track A` Eq. 1). -/
noncomputable def walkCovQuad {W B : Type*} [Fintype W] [Fintype B] [DecidableEq B]
    (e : W → B) (m F : W → ℝ) : ℝ :=
  walkCovQuadOn Finset.univ e m F

/-- Direct link between `walkCovQuad` and `walk_observation_covariance_decomp`
    from Module 27 (`GirthPartitionCohomology`). -/
theorem walkCovQuad_eq_sub_between {W B : Type*} [Fintype W] [Fintype B] [DecidableEq B]
    (e : W → B) (m : W → ℝ) (hm : ∀ w : W, 0 < m w) (F : W → ℝ) :
    let z : B → ℝ := fun b => ∑ w ∈ Finset.univ.filter (fun w => e w = b), m w
    let J : B → ℝ := fun b => ∑ w ∈ Finset.univ.filter (fun w => e w = b), m w * F w
    walkCovQuad e m F = (∑ w : W, m w * (F w) ^ 2) - ∑ b : B, (J b) ^ 2 / z b := by
  intro z J
  have h := (walk_observation_covariance_decomp e m hm (fun w (_ : Fin 1) => F w) (fun _ => 1)).1
  simp only [Fin.sum_univ_one, one_mul] at h
  dsimp [walkCovQuad, walkCovQuadOn]
  linarith

private lemma fiber_var_eq_sub {W : Type*} (Fb : Finset W) (m F : W → ℝ)
    (hm : ∀ w ∈ Fb, 0 < m w) :
    let z := ∑ w ∈ Fb, m w
    let J := ∑ w ∈ Fb, m w * F w
    let μ := J / z
    ∑ w ∈ Fb, m w * (F w - μ) ^ 2 = (∑ w ∈ Fb, m w * (F w) ^ 2) - J ^ 2 / z := by
  intro z J μ
  by_cases hF : Fb = ∅
  · simp [z, J, μ, hF]
  · have hz_pos : 0 < z :=
      Finset.sum_pos (fun w hw => hm w hw) (Finset.nonempty_iff_ne_empty.mpr hF)
    have hexp : ∑ w ∈ Fb, m w * (F w - μ) ^ 2 =
        (∑ w ∈ Fb, m w * (F w) ^ 2) - 2 * μ * J + μ ^ 2 * z := by
      have hpt : ∀ w ∈ Fb, m w * (F w - μ) ^ 2 =
          m w * (F w) ^ 2 - 2 * μ * (m w * F w) + μ ^ 2 * m w := fun w _ => by ring
      rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum]
    rw [hexp]; dsimp [μ]; field_simp [hz_pos.ne']; ring

private lemma fiber_var_le_shift {W : Type*} (Fb : Finset W) (m F : W → ℝ)
    (hm : ∀ w ∈ Fb, 0 < m w) (c : ℝ) :
    let z := ∑ w ∈ Fb, m w
    let μ := (∑ w ∈ Fb, m w * F w) / z
    ∑ w ∈ Fb, m w * (F w - μ) ^ 2 ≤ ∑ w ∈ Fb, m w * (F w - c) ^ 2 := by
  intro z μ
  by_cases hF : Fb = ∅
  · simp [hF]
  · have hz_pos : 0 < z :=
      Finset.sum_pos (fun w hw => hm w hw) (Finset.nonempty_iff_ne_empty.mpr hF)
    let J := ∑ w ∈ Fb, m w * F w
    have hdiff : ∑ w ∈ Fb, m w * (F w - c) ^ 2 =
        (∑ w ∈ Fb, m w * (F w - μ) ^ 2) + z * (μ - c) ^ 2 := by
      have hpt : ∀ w ∈ Fb, m w * (F w - c) ^ 2 =
          m w * (F w - μ) ^ 2 + 2 * (μ - c) * (m w * F w - μ * m w) + (μ - c) ^ 2 * m w :=
        fun w _ => by ring
      rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hzero : J - μ * z = 0 := by dsimp [μ]; field_simp [hz_pos.ne']; ring
      change _ = _ + z * (μ - c) ^ 2
      change (∑ w ∈ Fb, m w * (F w - μ) ^ 2) + 2 * (μ - c) * (J - μ * z) + (μ - c) ^ 2 * z = _
      rw [hzero]; ring
    rw [hdiff]
    nlinarith [sq_nonneg (μ - c)]

/-- **Exact Pair-Sum Formula (`Track A` Eq. 1):**
    `walkCovQuad e m F = (1/2) * ∑ b, (1 / z b) * ∑_{v ∈ fiber b} ∑_{w ∈ fiber b} m v * m w * (F v - F w)^2`. -/
theorem walkCovQuad_eq_pairSum {W B : Type*} [Fintype W] [Fintype B] [DecidableEq B]
    (e : W → B) (m : W → ℝ) (hm : ∀ w : W, 0 < m w) (F : W → ℝ) :
    let z : B → ℝ := fun b => ∑ w ∈ Finset.univ.filter (fun w => e w = b), m w
    walkCovQuad e m F =
      (1 / 2 : ℝ) * ∑ b : B, (1 / z b) *
        ∑ v ∈ Finset.univ.filter (fun w => e w = b),
          ∑ w ∈ Finset.univ.filter (fun w => e w = b),
            m v * m w * (F v - F w) ^ 2 := by
  intro z
  rw [Finset.mul_sum]
  dsimp [walkCovQuad, walkCovQuadOn]
  refine Finset.sum_congr rfl fun b _ => ?_
  let Fb := Finset.univ.filter fun w => e w = b
  by_cases hF : Fb = ∅
  · simp [Fb, hF]
  · have hz_pos : 0 < z b :=
      Finset.sum_pos (fun w _ => hm w) (Finset.nonempty_iff_ne_empty.mpr hF)
    rw [fiber_var_eq_sub Fb m F (fun w _ => hm w)]
    let J := ∑ w ∈ Fb, m w * F w
    let Q := ∑ w ∈ Fb, m w * (F w) ^ 2
    have hpair : ∑ v ∈ Fb, ∑ w ∈ Fb, m v * m w * (F v - F w) ^ 2 =
        2 * z b * Q - 2 * J ^ 2 := by
      have hpt : ∀ v ∈ Fb, ∀ w ∈ Fb, m v * m w * (F v - F w) ^ 2 =
          (m v * (F v) ^ 2) * m w - 2 * (m v * F v) * (m w * F w) + m v * (m w * (F w) ^ 2) :=
        fun v _ w _ => by ring
      calc ∑ v ∈ Fb, ∑ w ∈ Fb, m v * m w * (F v - F w) ^ 2
          = ∑ v ∈ Fb, ∑ w ∈ Fb,
              ((m v * (F v) ^ 2) * m w - 2 * (m v * F v) * (m w * F w) +
                m v * (m w * (F w) ^ 2)) :=
              Finset.sum_congr rfl fun v hv => Finset.sum_congr rfl fun w hw => hpt v hv w hw
        _ = (∑ v ∈ Fb, (m v * (F v) ^ 2) * z b) -
            (∑ v ∈ Fb, 2 * (m v * F v) * J) +
            (∑ v ∈ Fb, m v * Q) := by
              simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]; rfl
        _ = Q * z b - 2 * J * J + z b * Q := by
              rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]
        _ = 2 * z b * Q - 2 * J ^ 2 := by ring
    change Q - J ^ 2 / z b = (1 / 2 : ℝ) * ((1 / z b) * ∑ v ∈ Fb, ∑ w ∈ Fb, m v * m w * (F v - F w) ^ 2)
    rw [hpair]; field_simp [hz_pos.ne']

/-- Variational upper bound: fiber means minimize the weighted squared error. -/
theorem walkCovQuadOn_le_shift {W B : Type*} [Fintype B] [DecidableEq B]
    (S : Finset W) (e : W → B) (m : W → ℝ) (hm : ∀ w ∈ S, 0 < m w) (F : W → ℝ) (h : B → ℝ) :
    walkCovQuadOn S e m F ≤ ∑ w ∈ S, m w * (F w - h (e w)) ^ 2 := by
  have hpart : ∑ w ∈ S, m w * (F w - h (e w)) ^ 2 =
      ∑ b : B, ∑ w ∈ S.filter (fun w => e w = b), m w * (F w - h b) ^ 2 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := e) (s := S) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun w hw => ?_
    rw [(Finset.mem_filter.mp hw).2]
  rw [hpart]; dsimp [walkCovQuadOn]
  exact Finset.sum_le_sum fun b _ =>
    fiber_var_le_shift (S.filter fun w => e w = b) m F
      (fun w hw => hm w (Finset.mem_filter.mp hw).1) (h b)

/-- **Subset Monotonicity (`Track A` §1.1):**
    Adding walks monotonically increases the walk-covariance quadratic form. -/
theorem walkCovQuad_mono_subset {W B : Type*} [Fintype B] [DecidableEq B]
    {S T : Finset W} (hST : S ⊆ T) (e : W → B) (m : W → ℝ)
    (hm : ∀ w ∈ T, 0 < m w) (F : W → ℝ) :
    walkCovQuadOn S e m F ≤ walkCovQuadOn T e m F := by
  let μT : B → ℝ := fun b =>
    let Fb := T.filter fun w => e w = b
    (∑ w ∈ Fb, m w * F w) / (∑ w ∈ Fb, m w)
  calc walkCovQuadOn S e m F
      ≤ ∑ w ∈ S, m w * (F w - μT (e w)) ^ 2 :=
          walkCovQuadOn_le_shift S e m (fun w hw => hm w (hST hw)) F μT
    _ ≤ ∑ w ∈ T, m w * (F w - μT (e w)) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hST fun w hw _ =>
            mul_nonneg (hm w hw).le (sq_nonneg _)
    _ = walkCovQuadOn T e m F := by
          dsimp [walkCovQuadOn]
          rw [← Finset.sum_fiberwise_of_maps_to (g := e) (s := T) (t := Finset.univ)
            (fun _ _ => Finset.mem_univ _)]
          refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun w hw => ?_
          rw [(Finset.mem_filter.mp hw).2]

/-- **Spectral Routing Load Lower Bound (`Track A` Eq. 3):**
    If every row of `K : I → W → ℝ` has zero total on every endpoint fiber and obeys
    the weighted load bound `≤ L * m w * d w`, then
    `∑ i, D i * (∑ w, K i w * F w)^2 ≤ L * walkCovQuad e m F`. -/
theorem walkCov_routing_load_lower_bound {W B I : Type*}
    [Fintype W] [Fintype B] [Fintype I] [DecidableEq B]
    (e : W → B) (m : W → ℝ) (_hm : ∀ w : W, 0 < m w)
    (D : I → ℝ) (hD : ∀ i : I, 0 ≤ D i)
    (d : W → ℝ) (hd : ∀ w : W, 0 < d w)
    (K : I → W → ℝ) (L : ℝ) (F : W → ℝ)
    (hzero : ∀ (i : I) (b : B), ∑ w ∈ Finset.univ.filter (fun w => e w = b), K i w = 0)
    (hload : ∀ w : W,
      ∑ i : I, D i * |K i w| * (∑ v : W, |K i v| * d v) ≤ L * m w * d w) :
    ∑ i : I, D i * (∑ w : W, K i w * F w) ^ 2 ≤ L * walkCovQuad e m F := by
  let μ : B → ℝ := fun b =>
    let Fb := Finset.univ.filter fun w => e w = b
    (∑ w ∈ Fb, m w * F w) / (∑ w ∈ Fb, m w)
  let u : W → ℝ := fun w => F w - μ (e w)
  have hcov_eq : walkCovQuad e m F = ∑ w : W, m w * (u w) ^ 2 := by
    dsimp [walkCovQuad, walkCovQuadOn]
    rw [← Finset.sum_fiberwise_of_maps_to (g := e) (s := Finset.univ) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun w hw => ?_
    dsimp [u, μ]; rw [(Finset.mem_filter.mp hw).2]
  have hshift : ∀ i : I, ∑ w : W, K i w * F w = ∑ w : W, K i w * u w := by
    intro i
    have hvan : ∑ w : W, K i w * μ (e w) = 0 := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := e) (s := Finset.univ) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_eq_zero fun b _ => ?_
      have hcon : ∑ w ∈ Finset.univ.filter (fun w => e w = b), K i w * μ (e w) =
          (∑ w ∈ Finset.univ.filter (fun w => e w = b), K i w) * μ b := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun w hw => by rw [(Finset.mem_filter.mp hw).2]
      rw [hcon, hzero i b, zero_mul]
    have : ∑ w : W, K i w * u w = (∑ w : W, K i w * F w) - ∑ w : W, K i w * μ (e w) := by
      simp only [u, mul_sub, Finset.sum_sub_distrib]
    linarith
  have hrow : ∀ i : I,
      (∑ w : W, K i w * u w) ^ 2 ≤
        (∑ v : W, |K i v| * d v) * (∑ w : W, |K i w| * (u w) ^ 2 / d w) := by
    intro i
    have habs : (∑ w : W, K i w * u w) ^ 2 ≤ (∑ w : W, |K i w| * |u w|) ^ 2 := by
      have h1 : |∑ w : W, K i w * u w| ≤ ∑ w : W, |K i w| * |u w| := by
        calc |∑ w : W, K i w * u w| ≤ ∑ w : W, |K i w * u w| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ w : W, |K i w| * |u w| := Finset.sum_congr rfl fun w _ => abs_mul _ _
      nlinarith [sq_abs (∑ w : W, K i w * u w), abs_nonneg (∑ w : W, K i w * u w),
        Finset.sum_nonneg (s := Finset.univ) fun w _ => mul_nonneg (abs_nonneg (K i w)) (abs_nonneg (u w))]
    let f : W → ℝ := fun w => Real.sqrt (|K i w| * d w)
    let g : W → ℝ := fun w => Real.sqrt (|K i w| / d w) * |u w|
    have hfg : ∀ w : W, f w * g w = |K i w| * |u w| := fun w => by
      dsimp [f, g]
      rw [← mul_assoc, ← Real.sqrt_mul (mul_nonneg (abs_nonneg _) (hd w).le)]
      have heq : (|K i w| * d w) * (|K i w| / d w) = |K i w| ^ 2 := by
        field_simp [(hd w).ne']
      rw [heq, Real.sqrt_sq (abs_nonneg _)]
    have hf2 : ∀ w : W, (f w) ^ 2 = |K i w| * d w := fun w =>
      Real.sq_sqrt (mul_nonneg (abs_nonneg _) (hd w).le)
    have hg2 : ∀ w : W, (g w) ^ 2 = |K i w| * (u w) ^ 2 / d w := fun w => by
      dsimp [g]
      rw [mul_pow, Real.sq_sqrt (div_nonneg (abs_nonneg _) (hd w).le), sq_abs]
      ring
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset W) f g
    simp_rw [hfg, hf2, hg2] at hcs
    exact habs.trans hcs
  calc ∑ i : I, D i * (∑ w : W, K i w * F w) ^ 2
      = ∑ i : I, D i * (∑ w : W, K i w * u w) ^ 2 :=
          Finset.sum_congr rfl fun i _ => by rw [hshift i]
    _ ≤ ∑ i : I, D i * ((∑ v : W, |K i v| * d v) * (∑ w : W, |K i w| * (u w) ^ 2 / d w)) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hrow i) (hD i)
    _ = ∑ w : W, (∑ i : I, D i * |K i w| * (∑ v : W, |K i v| * d v)) * ((u w) ^ 2 / d w) := by
          trans ∑ i : I, ∑ w : W, (D i * |K i w| * (∑ v : W, |K i v| * d v)) * ((u w) ^ 2 / d w)
          · refine Finset.sum_congr rfl fun i _ => ?_
            rw [← mul_assoc, Finset.mul_sum]
            exact Finset.sum_congr rfl fun w _ => by ring
          · rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun w _ => (Finset.sum_mul _ _ _).symm
    _ ≤ ∑ w : W, (L * m w * d w) * ((u w) ^ 2 / d w) :=
          Finset.sum_le_sum fun w _ =>
            mul_le_mul_of_nonneg_right (hload w) (div_nonneg (sq_nonneg _) (hd w).le)
    _ = L * ∑ w : W, m w * (u w) ^ 2 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun w _ => by field_simp [(hd w).ne']
    _ = L * walkCovQuad e m F := by rw [hcov_eq]

/-- **Two-Slot Prefix Routing Bound (`Track A` Eq. 4):**
    Weighted Euclidean triangle inequality for two-slot prefix routing:
    if `∑ i, c i * (u (slot0 i))^2 ≤ L0 * E` and `∑ i, c i * (u (slot1 i))^2 ≤ L1 * E`,
    then `∑ i, c i * (u (slot1 i) - u (slot0 i))^2 ≤ (√L0 + √L1)^2 * E`. -/
theorem walkCov_two_slot_prefix_bound {I : Type*} [Fintype I]
    (c : I → ℝ) (hc : ∀ i : I, 0 ≤ c i)
    (f0 f1 : I → ℝ) (L0 L1 E : ℝ)
    (hL0 : 0 ≤ L0) (hL1 : 0 ≤ L1) (hE : 0 ≤ E)
    (h0 : ∑ i : I, c i * (f0 i) ^ 2 ≤ L0 * E)
    (h1 : ∑ i : I, c i * (f1 i) ^ 2 ≤ L1 * E) :
    ∑ i : I, c i * (f1 i - f0 i) ^ 2 ≤ (Real.sqrt L0 + Real.sqrt L1) ^ 2 * E := by
  have hS0 : 0 ≤ ∑ i : I, c i * (f0 i) ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hc i) (sq_nonneg _)
  have hS1 : 0 ≤ ∑ i : I, c i * (f1 i) ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hc i) (sq_nonneg _)
  have hcs : (∑ i : I, c i * (f0 i * f1 i)) ^ 2 ≤
      (∑ i : I, c i * (f0 i) ^ 2) * (∑ i : I, c i * (f1 i) ^ 2) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset I)
      (fun i => Real.sqrt (c i) * f0 i) (fun i => Real.sqrt (c i) * f1 i)
    have hL : ∀ i : I, (Real.sqrt (c i) * f0 i) * (Real.sqrt (c i) * f1 i) = c i * (f0 i * f1 i) :=
      fun i => by
        calc (Real.sqrt (c i) * f0 i) * (Real.sqrt (c i) * f1 i)
            = (Real.sqrt (c i) * Real.sqrt (c i)) * (f0 i * f1 i) := by ring
          _ = c i * (f0 i * f1 i) := by rw [Real.mul_self_sqrt (hc i)]
    have hA : ∀ i : I, (Real.sqrt (c i) * f0 i) ^ 2 = c i * (f0 i) ^ 2 := fun i => by
      rw [mul_pow, Real.sq_sqrt (hc i)]
    have hB : ∀ i : I, (Real.sqrt (c i) * f1 i) ^ 2 = c i * (f1 i) ^ 2 := fun i => by
      rw [mul_pow, Real.sq_sqrt (hc i)]
    simpa only [hL, hA, hB] using h
  have hcross : -(∑ i : I, c i * (f0 i * f1 i)) ≤ Real.sqrt (L0 * L1) * E := by
    have hprod : (∑ i : I, c i * (f0 i * f1 i)) ^ 2 ≤ (Real.sqrt (L0 * L1) * E) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hL0 hL1)]
      calc (∑ i : I, c i * (f0 i * f1 i)) ^ 2
          ≤ (∑ i : I, c i * (f0 i) ^ 2) * (∑ i : I, c i * (f1 i) ^ 2) := hcs
        _ ≤ (L0 * E) * (L1 * E) :=
            mul_le_mul h0 h1 hS1 (mul_nonneg hL0 hE)
        _ = L0 * L1 * E ^ 2 := by ring
    have hrhs_nn : 0 ≤ Real.sqrt (L0 * L1) * E := mul_nonneg (Real.sqrt_nonneg _) hE
    nlinarith [sq_nonneg (∑ i : I, c i * (f0 i * f1 i) + Real.sqrt (L0 * L1) * E)]
  have hexp : ∑ i : I, c i * (f1 i - f0 i) ^ 2 =
      (∑ i : I, c i * (f1 i) ^ 2) + (∑ i : I, c i * (f0 i) ^ 2) -
        2 * (∑ i : I, c i * (f0 i * f1 i)) := by
    have hpt : ∀ i : I, c i * (f1 i - f0 i) ^ 2 =
        c i * (f1 i) ^ 2 + c i * (f0 i) ^ 2 - 2 * (c i * (f0 i * f1 i)) := fun i => by ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hsq : (Real.sqrt L0 + Real.sqrt L1) ^ 2 = L0 + L1 + 2 * Real.sqrt (L0 * L1) := by
    rw [Real.sqrt_mul hL0]
    nlinarith [Real.sq_sqrt hL0, Real.sq_sqrt hL1]
  rw [hexp, hsq]; linarith

/-- **Weighted `L²(π)` Markov Contraction (`Track A` §2.2):**
    Any row-stochastic matrix `P` with positive stationary distribution `π` is an
    `L²(π)` contraction. -/
theorem markov_weighted_l2_contraction {n : ℕ}
    (P : Matrix (Fin n) (Fin n) ℝ) (π : Fin n → ℝ)
    (hπ : ∀ i : Fin n, 0 < π i)
    (hP_nn : ∀ i j : Fin n, 0 ≤ P i j)
    (hP_row : ∀ i : Fin n, ∑ j : Fin n, P i j = 1)
    (hP_stat : ∀ j : Fin n, ∑ i : Fin n, π i * P i j = π j)
    (g : Fin n → ℝ) :
    ∑ i : Fin n, π i * (P.mulVec g i) ^ 2 ≤ ∑ i : Fin n, π i * (g i) ^ 2 := by
  have hjensen : ∀ i : Fin n, (P.mulVec g i) ^ 2 ≤ ∑ j : Fin n, P i j * (g j) ^ 2 := by
    intro i
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
      (fun j => Real.sqrt (P i j)) (fun j => Real.sqrt (P i j) * g j)
    have hL : ∀ j : Fin n, Real.sqrt (P i j) * (Real.sqrt (P i j) * g j) = P i j * g j := fun j => by
      rw [← mul_assoc, Real.mul_self_sqrt (hP_nn i j)]
    have hA : ∀ j : Fin n, (Real.sqrt (P i j)) ^ 2 = P i j := fun j => Real.sq_sqrt (hP_nn i j)
    have hB : ∀ j : Fin n, (Real.sqrt (P i j) * g j) ^ 2 = P i j * (g j) ^ 2 := fun j => by
      rw [mul_pow, Real.sq_sqrt (hP_nn i j)]
    simp_rw [hL, hA, hB, hP_row i, one_mul] at hcs
    simpa only [Matrix.mulVec, dotProduct] using hcs
  calc ∑ i : Fin n, π i * (P.mulVec g i) ^ 2
      ≤ ∑ i : Fin n, π i * (∑ j : Fin n, P i j * (g j) ^ 2) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hjensen i) (hπ i).le
    _ = ∑ j : Fin n, (∑ i : Fin n, π i * P i j) * (g j) ^ 2 := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
    _ = ∑ j : Fin n, π j * (g j) ^ 2 :=
          Finset.sum_congr rfl fun j _ => by rw [hP_stat j]

/-- The `π`-adjoint `M^*` defined by `(M^*)_{ji} = π_i M_{ij} / π_j`. -/
noncomputable def piAdjoint {n : ℕ} (π : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun j i => π i * M i j / π j

/-- The `π`-weighted Hilbert–Schmidt norm squared `‖M‖²_{HS(π)} = ∑_{i,j} π_i M_{ij}² / π_j`. -/
noncomputable def hsPiNormSq {n : ℕ} (π : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, π i * (M i j) ^ 2 / π j

lemma hsPiNormSq_piAdjoint {n : ℕ} (π : Fin n → ℝ) (hπ : ∀ i : Fin n, 0 < π i)
    (M : Matrix (Fin n) (Fin n) ℝ) :
    hsPiNormSq π (piAdjoint π M) = hsPiNormSq π M := by
  unfold hsPiNormSq piAdjoint
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.of_apply]
  field_simp [(hπ i).ne', (hπ j).ne']

lemma piAdjoint_one {n : ℕ} (π : Fin n → ℝ) (hπ : ∀ i : Fin n, 0 < π i) :
    piAdjoint π (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  ext j i
  simp only [piAdjoint, Matrix.of_apply, Matrix.one_apply]
  by_cases h : i = j
  · subst h; simp [(hπ i).ne']
  · simp [h, Ne.symm h]

lemma piAdjoint_add {n : ℕ} (π : Fin n → ℝ) (A B : Matrix (Fin n) (Fin n) ℝ) :
    piAdjoint π (A + B) = piAdjoint π A + piAdjoint π B := by
  ext j i; simp only [piAdjoint, Matrix.of_apply, Matrix.add_apply]; ring

lemma piAdjoint_sub {n : ℕ} (π : Fin n → ℝ) (A B : Matrix (Fin n) (Fin n) ℝ) :
    piAdjoint π (A - B) = piAdjoint π A - piAdjoint π B := by
  ext j i; simp only [piAdjoint, Matrix.of_apply, Matrix.sub_apply]; ring

lemma piAdjoint_smul {n : ℕ} (π : Fin n → ℝ) (c : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    piAdjoint π (c • A) = c • piAdjoint π A := by
  ext j i; simp only [piAdjoint, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]; ring

lemma piAdjoint_mul {n : ℕ} (π : Fin n → ℝ) (hπ : ∀ i : Fin n, 0 < π i)
    (A B : Matrix (Fin n) (Fin n) ℝ) :
    piAdjoint π (A * B) = piAdjoint π B * piAdjoint π A := by
  ext j i
  simp only [piAdjoint, Matrix.of_apply, Matrix.mul_apply]
  have h1 : π i * (∑ k : Fin n, A i k * B k j) / π j =
      ∑ k : Fin n, (π i * A i k * B k j) / π j := by
    rw [Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [h1]
  refine Finset.sum_congr rfl fun k _ => ?_
  field_simp [(hπ k).ne', (hπ j).ne']

private lemma hsPiNormSq_mul_left_le {n : ℕ} (π : Fin n → ℝ) (hπ : ∀ i : Fin n, 0 < π i)
    (A M : Matrix (Fin n) (Fin n) ℝ) (c : ℝ)
    (hA : ∀ g : Fin n → ℝ, ∑ i : Fin n, π i * (A.mulVec g i) ^ 2 ≤ c * ∑ i : Fin n, π i * (g i) ^ 2) :
    hsPiNormSq π (A * M) ≤ c * hsPiNormSq π M := by
  unfold hsPiNormSq
  have hL : ∑ i : Fin n, ∑ j : Fin n, π i * ((A * M) i j) ^ 2 / π j =
      ∑ j : Fin n, (∑ i : Fin n, π i * (A.mulVec (fun k => M k j) i) ^ 2) / π j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have hR : ∑ i : Fin n, ∑ j : Fin n, π i * (M i j) ^ 2 / π j =
      ∑ j : Fin n, (∑ i : Fin n, π i * (M i j) ^ 2) / π j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => (Finset.sum_div _ _ _).symm
  rw [hL, hR, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have h := hA (fun k => M k j)
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right h (hπ j).le

private lemma weighted_l2_one_sub_le_four {n : ℕ}
    (P : Matrix (Fin n) (Fin n) ℝ) (π : Fin n → ℝ)
    (hπ : ∀ i : Fin n, 0 < π i)
    (hP_nn : ∀ i j : Fin n, 0 ≤ P i j)
    (hP_row : ∀ i : Fin n, ∑ j : Fin n, P i j = 1)
    (hP_stat : ∀ j : Fin n, ∑ i : Fin n, π i * P i j = π j)
    (g : Fin n → ℝ) :
    ∑ i : Fin n, π i * (((1 - P).mulVec g) i) ^ 2 ≤ 4 * ∑ i : Fin n, π i * (g i) ^ 2 := by
  have hc := markov_weighted_l2_contraction P π hπ hP_nn hP_row hP_stat g
  have hpt : ∀ i : Fin n, ((1 - P).mulVec g i) ^ 2 ≤ 2 * (g i) ^ 2 + 2 * (P.mulVec g i) ^ 2 := by
    intro i
    simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
    nlinarith [sq_nonneg (g i + P.mulVec g i)]
  calc ∑ i : Fin n, π i * (((1 - P).mulVec g) i) ^ 2
      ≤ ∑ i : Fin n, π i * (2 * (g i) ^ 2 + 2 * (P.mulVec g i) ^ 2) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hpt i) (hπ i).le
    _ = 2 * (∑ i : Fin n, π i * (g i) ^ 2) + 2 * (∑ i : Fin n, π i * (P.mulVec g i) ^ 2) := by
          simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1 <;> exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ 4 * ∑ i : Fin n, π i * (g i) ^ 2 := by linarith

/-- **Universal `1/16` Alternating-Cycle Bound (`Track A` Eq. 8):**
    For any row-stochastic `P` with positive stationary law `π` and any matrix `T`,
    `‖(I - P) T (I - P)‖²_{HS(π)} ≤ 16 * ‖T‖²_{HS(π)}`. -/
theorem markov_alternating_sixteenth_bound {n : ℕ}
    (P : Matrix (Fin n) (Fin n) ℝ) (π : Fin n → ℝ)
    (hπ : ∀ i : Fin n, 0 < π i)
    (hP_nn : ∀ i j : Fin n, 0 ≤ P i j)
    (hP_row : ∀ i : Fin n, ∑ j : Fin n, P i j = 1)
    (hP_stat : ∀ j : Fin n, ∑ i : Fin n, π i * P i j = π j)
    (T : Matrix (Fin n) (Fin n) ℝ) :
    hsPiNormSq π ((1 - P) * T * (1 - P)) ≤ 16 * hsPiNormSq π T := by
  have h1 : hsPiNormSq π ((1 - P) * (T * (1 - P))) ≤ 4 * hsPiNormSq π (T * (1 - P)) :=
    hsPiNormSq_mul_left_le π hπ (1 - P) (T * (1 - P)) 4
      (weighted_l2_one_sub_le_four P π hπ hP_nn hP_row hP_stat)
  have hPs_nn : ∀ j i : Fin n, 0 ≤ piAdjoint π P j i := fun j i =>
    div_nonneg (mul_nonneg (hπ i).le (hP_nn i j)) (hπ j).le
  have hPs_row : ∀ j : Fin n, ∑ i : Fin n, piAdjoint π P j i = 1 := fun j => by
    simp only [piAdjoint, Matrix.of_apply, ← Finset.sum_div, hP_stat j, div_self (hπ j).ne']
  have hPs_stat : ∀ i : Fin n, ∑ j : Fin n, π j * piAdjoint π P j i = π i := fun i => by
    simp only [piAdjoint, Matrix.of_apply]
    have hpt : ∀ j : Fin n, π j * (π i * P i j / π j) = π i * P i j := fun j => by
      field_simp [(hπ j).ne']
    rw [Finset.sum_congr rfl fun j _ => hpt j, ← Finset.mul_sum, hP_row i, mul_one]
  have h2 : hsPiNormSq π (T * (1 - P)) ≤ 4 * hsPiNormSq π T := by
    calc hsPiNormSq π (T * (1 - P))
        = hsPiNormSq π (piAdjoint π (T * (1 - P))) := (hsPiNormSq_piAdjoint π hπ _).symm
      _ = hsPiNormSq π ((1 - piAdjoint π P) * piAdjoint π T) := by
            rw [piAdjoint_mul π hπ, piAdjoint_sub, piAdjoint_one π hπ]
      _ ≤ 4 * hsPiNormSq π (piAdjoint π T) :=
            hsPiNormSq_mul_left_le π hπ (1 - piAdjoint π P) (piAdjoint π T) 4
              (weighted_l2_one_sub_le_four (piAdjoint π P) π hπ hPs_nn hPs_row hPs_stat)
      _ = 4 * hsPiNormSq π T := by rw [hsPiNormSq_piAdjoint π hπ]
  rw [Matrix.mul_assoc]; linarith

/-! ### Part 2 — Invertible Finite-Time Orientation Recovery (`Track A` §4.1, Eq. 12) -/

/-- **Invertible Finite-Time Orientation Recovery (`Track A` Eq. 12):**
    For `Q = a • (P * R)` with `R = (I - (1 - a) • P)⁻¹`:
    (i) `Q - Q^* = a • (R * (P - P^*) * R^*)`;
    (ii) `a • 1 + (1 - a) • Q = a • R` and `Q * (1 - (1 - a) • P) = a • P`;
    (iii) `‖Q - (1/2) (Q + Q^*)‖²_{HS(π)} = (1/4) ‖Q - Q^*‖²_{HS(π)}`. -/
theorem resolvent_skew_factorization {n : ℕ}
    (P R : Matrix (Fin n) (Fin n) ℝ) (π : Fin n → ℝ) (hπ : ∀ i : Fin n, 0 < π i)
    (a : ℝ) :
    let u := 1 - a
    let Q := a • (P * R)
    R * (1 - u • P) = 1 → (1 - u • P) * R = 1 →
    (Q - piAdjoint π Q = a • (R * (P - piAdjoint π P) * piAdjoint π R)) ∧
    (a • (1 : Matrix (Fin n) (Fin n) ℝ) + u • Q = a • R ∧
      Q * (1 - u • P) = a • P) ∧
    (hsPiNormSq π (Q - (1 / 2 : ℝ) • (Q + piAdjoint π Q)) =
      (1 / 4 : ℝ) * hsPiNormSq π (Q - piAdjoint π Q)) := by
  intro u Q hL hR
  have hcomm : P * R = R * P := by
    have hPcomm : P * (1 - u • P) = (1 - u • P) * P := by
      simp [Matrix.mul_sub, Matrix.sub_mul]
    calc P * R = (R * (1 - u • P)) * (P * R) := by rw [hL, Matrix.one_mul]
      _ = R * ((1 - u • P) * P) * R := by simp only [Matrix.mul_assoc]
      _ = R * (P * (1 - u • P)) * R := by rw [← hPcomm]
      _ = R * P * ((1 - u • P) * R) := by simp only [Matrix.mul_assoc]
      _ = R * P := by rw [hR, Matrix.mul_one]
  have hLs : (1 - u • piAdjoint π P) * piAdjoint π R = 1 := by
    have h := congrArg (piAdjoint π) hL
    rwa [piAdjoint_mul π hπ, piAdjoint_sub, piAdjoint_one π hπ, piAdjoint_smul] at h
  have hRs : piAdjoint π R * (1 - u • piAdjoint π P) = 1 := by
    have h := congrArg (piAdjoint π) hR
    rwa [piAdjoint_mul π hπ, piAdjoint_sub, piAdjoint_one π hπ, piAdjoint_smul] at h
  have hcomms : piAdjoint π R * piAdjoint π P = piAdjoint π P * piAdjoint π R := by
    have h := congrArg (piAdjoint π) hcomm
    rwa [piAdjoint_mul π hπ, piAdjoint_mul π hπ] at h
  have hskew : Q - piAdjoint π Q = a • (R * (P - piAdjoint π P) * piAdjoint π R) := by
    have h1 : P * R = R * P * (1 - u • piAdjoint π P) * piAdjoint π R := by
      rw [hcomm, Matrix.mul_assoc (R * P), hLs, Matrix.mul_one]
    have h2 : piAdjoint π R * piAdjoint π P =
        R * (1 - u • P) * piAdjoint π P * piAdjoint π R := by
      rw [hcomms, hL, Matrix.one_mul]
    have hcore : P * R - piAdjoint π R * piAdjoint π P =
        R * (P - piAdjoint π P) * piAdjoint π R := by
      rw [h1, h2]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      abel
    dsimp [Q]
    rw [piAdjoint_smul, piAdjoint_mul π hπ, ← smul_sub, hcore]
  have hrec1 : a • (1 : Matrix (Fin n) (Fin n) ℝ) + u • Q = a • R := by
    have hRu : R - u • (P * R) = 1 := by
      have h := hR; simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul] at h
      exact h
    dsimp [Q]
    calc a • (1 : Matrix (Fin n) (Fin n) ℝ) + u • (a • (P * R))
        = a • (1 + u • (P * R)) := by rw [smul_add, smul_comm]
      _ = a • R := by rw [← hRu]; congr 1; abel
  have hrec2 : Q * (1 - u • P) = a • P := by
    dsimp [Q]; rw [Matrix.smul_mul, Matrix.mul_assoc, hL, Matrix.mul_one]
  have hproj : hsPiNormSq π (Q - (1 / 2 : ℝ) • (Q + piAdjoint π Q)) =
      (1 / 4 : ℝ) * hsPiNormSq π (Q - piAdjoint π Q) := by
    unfold hsPiNormSq
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    ring
  exact ⟨hskew, ⟨hrec1, hrec2⟩, hproj⟩

/-! ### Part 3 — Covariance-to-Witness Bridge (`Track A` §§6.1, 6.2, 6.5) -/

/-- Marginal vertex occupancy probability `p_v = ∑_{E ∈ ℋ, v ∈ E} γ(E)`. -/
def occupancyMean {n : ℕ} (ℋ : Finset (Finset (Fin n))) (γ : Finset (Fin n) → ℝ)
    (v : Fin n) : ℝ :=
  ∑ E ∈ ℋ, if v ∈ E then γ E else 0

/-- Expected interior size `l = ∑_{E ∈ ℋ} γ(E) |E|`. -/
def occupancyMeanLen {n : ℕ} (ℋ : Finset (Finset (Fin n))) (γ : Finset (Fin n) → ℝ) : ℝ :=
  ∑ E ∈ ℋ, γ E * (E.card : ℝ)

/-- Trace of the occupancy covariance matrix `tr K = ∑_v p_v (1 - p_v)`. -/
def occupancyTraceCov {n : ℕ} (ℋ : Finset (Finset (Fin n))) (γ : Finset (Fin n) → ℝ) : ℝ :=
  ∑ v : Fin n, occupancyMean ℋ γ v * (1 - occupancyMean ℋ γ v)

/-- Expected self-collision `D_* = ∑_v p_v²`. -/
def occupancySelfCollision {n : ℕ} (ℋ : Finset (Finset (Fin n))) (γ : Finset (Fin n) → ℝ) : ℝ :=
  ∑ v : Fin n, (occupancyMean ℋ γ v) ^ 2

private lemma sum_occupancyMean_eq_len {n : ℕ} (ℋ : Finset (Finset (Fin n)))
    (γ : Finset (Fin n) → ℝ) :
    ∑ v : Fin n, occupancyMean ℋ γ v = occupancyMeanLen ℋ γ := by
  unfold occupancyMean occupancyMeanLen
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun E _ => ?_
  rw [← Finset.sum_filter]
  have hf : (Finset.univ.filter fun v : Fin n => v ∈ E) = E := by ext v; simp
  rw [hf, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- **Exact Collision Identity (`Track A` Eq. 16):** `l - tr K = ∑_v p_v²`. -/
theorem occupancy_collision_eq_sum_sq {n : ℕ} (ℋ : Finset (Finset (Fin n)))
    (γ : Finset (Fin n) → ℝ) :
    occupancyMeanLen ℋ γ - occupancyTraceCov ℋ γ = occupancySelfCollision ℋ γ := by
  rw [← sum_occupancyMean_eq_len]
  unfold occupancyTraceCov occupancySelfCollision
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun v _ => by ring

private lemma selfCollision_eq_expected_inter {n : ℕ} (ℋ : Finset (Finset (Fin n)))
    (γ : Finset (Fin n) → ℝ) :
    occupancySelfCollision ℋ γ =
      ∑ E ∈ ℋ, ∑ F ∈ ℋ, γ E * γ F * ((E ∩ F).card : ℝ) := by
  unfold occupancySelfCollision occupancyMean
  have h1 : ∀ v : Fin n,
      (∑ E ∈ ℋ, if v ∈ E then γ E else 0) ^ 2 =
        ∑ E ∈ ℋ, ∑ F ∈ ℋ, if v ∈ E ∩ F then γ E * γ F else 0 := fun v => by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun E _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun F _ => ?_
    by_cases hE : v ∈ E <;> by_cases hF : v ∈ F <;> simp [hE, hF]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun E _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun F _ => ?_
  rw [← Finset.sum_filter]
  have hf : (Finset.univ.filter fun v : Fin n => v ∈ E ∩ F) = E ∩ F := by ext v; simp
  rw [hf, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- **Disjoint Packing & Fractional Cover Bridge (`Track A` Eq. 16):**
    (i) `1 ≤ ν_dis * ∑_v p_v²` via pairwise-merging descent to disjoint support;
    (ii) for any fractional cover `y ≥ 0`, `1 ≤ (∑_v y_v) * max_v p_v`. -/
theorem interior_occupancy_disjoint_packing_bound {n : ℕ}
    (ℋ : Finset (Finset (Fin n))) (hne : ∀ E ∈ ℋ, E.Nonempty)
    (γ : Finset (Fin n) → ℝ) (hγ_nn : ∀ E ∈ ℋ, 0 ≤ γ E) (hγ_sum : ∑ E ∈ ℋ, γ E = 1)
    (ν_dis : ℕ)
    (hpack : ∀ Pfam : Finset (Finset (Fin n)), Pfam ⊆ ℋ →
      (Pfam : Set (Finset (Fin n))).PairwiseDisjoint id → Pfam.card ≤ ν_dis) :
    (1 ≤ (ν_dis : ℝ) * occupancySelfCollision ℋ γ) ∧
    (∀ (y : Fin n → ℝ) (m_max : ℝ), (∀ v : Fin n, 0 ≤ y v) →
      (∀ E ∈ ℋ, 1 ≤ ∑ v ∈ E, y v) → (∀ v : Fin n, occupancyMean ℋ γ v ≤ m_max) →
      1 ≤ (∑ v : Fin n, y v) * m_max) := by
  let meetQuad : (Finset (Fin n) → ℝ) → ℝ := fun w =>
    ∑ E ∈ ℋ, ∑ F ∈ ℋ, if (E ∩ F).Nonempty then w E * w F else 0
  have hmerge : ∀ (k : ℕ) (w : Finset (Fin n) → ℝ),
      (ℋ.filter fun E => 0 < w E).card ≤ k →
      (∀ E ∈ ℋ, 0 ≤ w E) → ∑ E ∈ ℋ, w E = 1 →
      ∃ w' : Finset (Fin n) → ℝ,
        (∀ E ∈ ℋ, 0 ≤ w' E) ∧ (∑ E ∈ ℋ, w' E = 1) ∧
        (((ℋ.filter fun E => 0 < w' E) : Finset (Finset (Fin n))) : Set (Finset (Fin n))).PairwiseDisjoint id ∧
        meetQuad w' ≤ meetQuad w := by
    intro k
    induction k with
    | zero =>
        intro w hk hw_nn hw_sum
        have hemp : ℋ.filter (fun E => 0 < w E) = ∅ :=
          Finset.card_eq_zero.mp (Nat.le_zero.mp hk)
        have hzero : ∀ E ∈ ℋ, w E = 0 := fun E hE => by
          by_contra hnz
          have hpos : 0 < w E := lt_of_le_of_ne (hw_nn E hE) (Ne.symm hnz)
          have : E ∈ ℋ.filter (fun E => 0 < w E) := Finset.mem_filter.mpr ⟨hE, hpos⟩
          simp [hemp] at this
        have : ∑ E ∈ ℋ, w E = 0 := Finset.sum_eq_zero hzero
        linarith
    | succ k ih =>
        intro w hk hw_nn hw_sum
        let S := ℋ.filter fun E => 0 < w E
        by_cases hpd : (S : Set (Finset (Fin n))).PairwiseDisjoint id
        · exact ⟨w, hw_nn, hw_sum, hpd, le_rfl⟩
        · simp only [Set.PairwiseDisjoint, Set.Pairwise, Finset.mem_coe] at hpd
          push Not at hpd
          obtain ⟨E1, hE1S, E2, hE2S, hne12, hnd⟩ := hpd
          have hE1H : E1 ∈ ℋ := (Finset.mem_filter.mp hE1S).1
          have hE2H : E2 ∈ ℋ := (Finset.mem_filter.mp hE2S).1
          have h1pos : 0 < w E1 := (Finset.mem_filter.mp hE1S).2
          have h2pos : 0 < w E2 := (Finset.mem_filter.mp hE2S).2
          have hint : (E1 ∩ E2).Nonempty := by
            rw [Finset.not_disjoint_iff] at hnd
            obtain ⟨v, hv1, hv2⟩ := hnd
            exact ⟨v, Finset.mem_inter.mpr ⟨hv1, hv2⟩⟩
          let rest := (ℋ.erase E1).erase E2
          let a1 := ∑ F ∈ rest, if (E1 ∩ F).Nonempty then w F else 0
          let a2 := ∑ F ∈ rest, if (E2 ∩ F).Nonempty then w F else 0
          have hstep : ∀ (A B : Finset (Fin n)), A ∈ ℋ → B ∈ ℋ → A ≠ B →
              (A ∩ B).Nonempty → 0 < w A → 0 < w B →
              (∑ F ∈ (ℋ.erase A).erase B, if (A ∩ F).Nonempty then w F else 0) ≤
              (∑ F ∈ (ℋ.erase A).erase B, if (B ∩ F).Nonempty then w F else 0) →
              ∃ w1 : Finset (Fin n) → ℝ,
                (∀ E ∈ ℋ, 0 ≤ w1 E) ∧ (∑ E ∈ ℋ, w1 E = 1) ∧
                (ℋ.filter fun E => 0 < w1 E).card ≤ k ∧
                meetQuad w1 ≤ meetQuad w := by
            intro A B hAH hBH hAB hABint hApos hBpos ha_le
            let w1 : Finset (Fin n) → ℝ := fun E =>
              if E = A then w A + w B else if E = B then 0 else w E
            have hw1_nn : ∀ E ∈ ℋ, 0 ≤ w1 E := fun E hE => by
              dsimp [w1]; split_ifs
              · linarith
              · exact le_rfl
              · exact hw_nn E hE
            have hB_in : B ∈ ℋ.erase A := Finset.mem_erase.mpr ⟨hAB.symm, hBH⟩
            have hdecomp : ∀ (f : Finset (Fin n) → ℝ),
                ∑ E ∈ ℋ, f E = f A + f B + ∑ E ∈ (ℋ.erase A).erase B, f E := fun f => by
              rw [← Finset.add_sum_erase ℋ f hAH, ← Finset.add_sum_erase (ℋ.erase A) f hB_in]
              ring
            have hw1_sum : ∑ E ∈ ℋ, w1 E = 1 := by
              rw [hdecomp w1, ← hw_sum, hdecomp w]
              have hrest : ∑ E ∈ (ℋ.erase A).erase B, w1 E =
                  ∑ E ∈ (ℋ.erase A).erase B, w E :=
                Finset.sum_congr rfl fun E hE => by
                  have h1 : E ≠ B := (Finset.mem_erase.mp hE).1
                  have h2 : E ≠ A := (Finset.mem_erase.mp (Finset.mem_erase.mp hE).2).1
                  simp [w1, h1, h2]
              have hA1 : w1 A = w A + w B := by simp [w1]
              have hB1 : w1 B = 0 := by simp [w1, hAB.symm]
              rw [hA1, hB1, hrest]; ring
            have hsubS : ℋ.filter (fun E => 0 < w1 E) ⊆ S.erase B := fun E hE => by
              obtain ⟨hEH, hpos⟩ := Finset.mem_filter.mp hE
              refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨hEH, ?_⟩⟩
              · rintro rfl; simp [w1, hAB.symm] at hpos
              · dsimp [w1] at hpos; split_ifs at hpos with h1 h2
                · rwa [h1]
                · linarith
                · exact hpos
            have hcard_le : (ℋ.filter fun E => 0 < w1 E).card ≤ k := by
              have hlt : (S.erase B).card < S.card :=
                Finset.card_erase_lt_of_mem (Finset.mem_filter.mpr ⟨hBH, hBpos⟩)
              have h1 := Finset.card_le_card hsubS
              have hSk : S.card ≤ k + 1 := hk
              omega
            have hmq : ∀ (g : Finset (Fin n) → ℝ),
                meetQuad g =
                  (g A + g B) ^ 2 +
                  2 * g A * (∑ F ∈ (ℋ.erase A).erase B, if (A ∩ F).Nonempty then g F else 0) +
                  2 * g B * (∑ F ∈ (ℋ.erase A).erase B, if (B ∩ F).Nonempty then g F else 0) +
                  ∑ E ∈ (ℋ.erase A).erase B, ∑ F ∈ (ℋ.erase A).erase B,
                    if (E ∩ F).Nonempty then g E * g F else 0 := fun g => by
              dsimp [meetQuad]
              have hAA : (A ∩ A).Nonempty := by simpa using hne A hAH
              have hBB : (B ∩ B).Nonempty := by simpa using hne B hBH
              have hBA : (B ∩ A).Nonempty := by rwa [Finset.inter_comm]
              rw [hdecomp (fun E => ∑ F ∈ ℋ, if (E ∩ F).Nonempty then g E * g F else 0)]
              rw [hdecomp (fun F => if (A ∩ F).Nonempty then g A * g F else 0)]
              rw [hdecomp (fun F => if (B ∩ F).Nonempty then g B * g F else 0)]
              have hinner : ∑ E ∈ (ℋ.erase A).erase B,
                    ∑ F ∈ ℋ, (if (E ∩ F).Nonempty then g E * g F else 0) =
                  g A * (∑ E ∈ (ℋ.erase A).erase B, if (A ∩ E).Nonempty then g E else 0) +
                  g B * (∑ E ∈ (ℋ.erase A).erase B, if (B ∩ E).Nonempty then g E else 0) +
                  ∑ E ∈ (ℋ.erase A).erase B, ∑ F ∈ (ℋ.erase A).erase B,
                    if (E ∩ F).Nonempty then g E * g F else 0 := by
                have hpt : ∀ E ∈ (ℋ.erase A).erase B,
                    ∑ F ∈ ℋ, (if (E ∩ F).Nonempty then g E * g F else 0) =
                      (if (A ∩ E).Nonempty then g A * g E else 0) +
                      (if (B ∩ E).Nonempty then g B * g E else 0) +
                      ∑ F ∈ (ℋ.erase A).erase B, if (E ∩ F).Nonempty then g E * g F else 0 :=
                  fun E _ => by
                    rw [hdecomp (fun F => if (E ∩ F).Nonempty then g E * g F else 0)]
                    have c1 : (E ∩ A) = (A ∩ E) := Finset.inter_comm E A
                    have c2 : (E ∩ B) = (B ∩ E) := Finset.inter_comm E B
                    rw [c1, c2]; congr 1; congr 1 <;> (split_ifs <;> ring)
                rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_add_distrib,
                  Finset.mul_sum, Finset.mul_sum]
                congr 1; congr 1 <;>
                  exact Finset.sum_congr rfl fun E _ => by split_ifs <;> ring
              have hpull : ∀ X : Finset (Fin n),
                  ∑ F ∈ (ℋ.erase A).erase B, (if (X ∩ F).Nonempty then g X * g F else 0) =
                    g X * ∑ F ∈ (ℋ.erase A).erase B, if (X ∩ F).Nonempty then g F else 0 :=
                fun X => by
                  rw [Finset.mul_sum]
                  exact Finset.sum_congr rfl fun F _ => by split_ifs <;> ring
              rw [hinner, hpull A, hpull B]
              simp only [hAA, hBB, hABint, hBA, ↓reduceIte]; ring
            have hmq_le : meetQuad w1 ≤ meetQuad w := by
              rw [hmq w1, hmq w]
              have hrA : ∑ F ∈ (ℋ.erase A).erase B, (if (A ∩ F).Nonempty then w1 F else 0) =
                  ∑ F ∈ (ℋ.erase A).erase B, (if (A ∩ F).Nonempty then w F else 0) :=
                Finset.sum_congr rfl fun F hF => by
                  have h1 : F ≠ B := (Finset.mem_erase.mp hF).1
                  have h2 : F ≠ A := (Finset.mem_erase.mp (Finset.mem_erase.mp hF).2).1
                  simp [w1, h1, h2]
              have hrB : ∑ F ∈ (ℋ.erase A).erase B, (if (B ∩ F).Nonempty then w1 F else 0) =
                  ∑ F ∈ (ℋ.erase A).erase B, (if (B ∩ F).Nonempty then w F else 0) :=
                Finset.sum_congr rfl fun F hF => by
                  have h1 : F ≠ B := (Finset.mem_erase.mp hF).1
                  have h2 : F ≠ A := (Finset.mem_erase.mp (Finset.mem_erase.mp hF).2).1
                  simp [w1, h1, h2]
              have hrR : ∑ E ∈ (ℋ.erase A).erase B, ∑ F ∈ (ℋ.erase A).erase B,
                    (if (E ∩ F).Nonempty then w1 E * w1 F else 0) =
                  ∑ E ∈ (ℋ.erase A).erase B, ∑ F ∈ (ℋ.erase A).erase B,
                    (if (E ∩ F).Nonempty then w E * w F else 0) :=
                Finset.sum_congr rfl fun E hE => Finset.sum_congr rfl fun F hF => by
                  have h1E : E ≠ B := (Finset.mem_erase.mp hE).1
                  have h2E : E ≠ A := (Finset.mem_erase.mp (Finset.mem_erase.mp hE).2).1
                  have h1F : F ≠ B := (Finset.mem_erase.mp hF).1
                  have h2F : F ≠ A := (Finset.mem_erase.mp (Finset.mem_erase.mp hF).2).1
                  simp [w1, h1E, h2E, h1F, h2F]
              have hA1 : w1 A = w A + w B := by simp [w1]
              have hB1 : w1 B = 0 := by simp [w1, hAB.symm]
              rw [hA1, hB1, hrA, hrB, hrR]
              nlinarith [hBpos, ha_le]
            exact ⟨w1, hw1_nn, hw1_sum, hcard_le, hmq_le⟩
          rcases le_total a1 a2 with hle | hle
          · obtain ⟨w1, h1nn, h1s, h1c, h1m⟩ := hstep E1 E2 hE1H hE2H hne12 hint h1pos h2pos hle
            obtain ⟨w', h'nn, h's, h'pd, h'm⟩ := ih w1 h1c h1nn h1s
            exact ⟨w', h'nn, h's, h'pd, h'm.trans h1m⟩
          · have hswap : (ℋ.erase E2).erase E1 = rest := Finset.erase_right_comm
            have hle' : (∑ F ∈ (ℋ.erase E2).erase E1, if (E2 ∩ F).Nonempty then w F else 0) ≤
                (∑ F ∈ (ℋ.erase E2).erase E1, if (E1 ∩ F).Nonempty then w F else 0) := by
              rw [hswap]; exact hle
            have hint' : (E2 ∩ E1).Nonempty := by rwa [Finset.inter_comm]
            obtain ⟨w1, h1nn, h1s, h1c, h1m⟩ := hstep E2 E1 hE2H hE1H hne12.symm hint' h2pos h1pos hle'
            obtain ⟨w', h'nn, h's, h'pd, h'm⟩ := ih w1 h1c h1nn h1s
            exact ⟨w', h'nn, h's, h'pd, h'm.trans h1m⟩
  constructor
  · obtain ⟨w', hw'_nn, hw'_sum, hw'_pd, hw'_le⟩ :=
      hmerge (ℋ.filter fun E => 0 < γ E).card γ le_rfl hγ_nn hγ_sum
    let Pfam := ℋ.filter fun E => 0 < w' E
    have hP_sub : Pfam ⊆ ℋ := Finset.filter_subset _ _
    have hP_card : Pfam.card ≤ ν_dis := hpack Pfam hP_sub hw'_pd
    have hsumP : ∑ E ∈ Pfam, w' E = 1 := by
      rw [← hw'_sum]
      exact Finset.sum_subset hP_sub fun E hE hn => by
        simp only [Pfam, Finset.mem_filter, not_and, not_lt] at hn
        exact le_antisymm (hn hE) (hw'_nn E hE)
    have hmq_P : meetQuad w' = ∑ E ∈ Pfam, (w' E) ^ 2 := by
      dsimp [meetQuad]
      have hsub1 : ∑ E ∈ ℋ, ∑ F ∈ ℋ, (if (E ∩ F).Nonempty then w' E * w' F else 0) =
          ∑ E ∈ Pfam, ∑ F ∈ Pfam, (if (E ∩ F).Nonempty then w' E * w' F else 0) := by
        calc ∑ E ∈ ℋ, ∑ F ∈ ℋ, _
            = ∑ E ∈ Pfam, ∑ F ∈ ℋ, _ :=
                (Finset.sum_subset hP_sub fun E hE hn => by
                  have hw0 : w' E = 0 := by
                    simp only [Pfam, Finset.mem_filter, not_and, not_lt] at hn
                    exact le_antisymm (hn hE) (hw'_nn E hE)
                  exact Finset.sum_eq_zero fun F _ => by simp [hw0]).symm
          _ = ∑ E ∈ Pfam, ∑ F ∈ Pfam, _ :=
                Finset.sum_congr rfl fun E _ =>
                  (Finset.sum_subset hP_sub fun F hF hn => by
                    have hw0 : w' F = 0 := by
                      simp only [Pfam, Finset.mem_filter, not_and, not_lt] at hn
                      exact le_antisymm (hn hF) (hw'_nn F hF)
                    simp [hw0]).symm
      rw [hsub1]
      refine Finset.sum_congr rfl fun E hE => ?_
      rw [Finset.sum_eq_single E]
      · have hEE : (E ∩ E).Nonempty := by simpa using hne E (hP_sub hE)
        rw [ite_eq_left hEE, sq]
      · intro F hF hFE
        have hd : Disjoint E F := hw'_pd hE hF hFE.symm
        simp [Finset.disjoint_iff_inter_eq_empty.mp hd]
      · intro h; exact absurd hE h
    have hcs : (1 : ℝ) ≤ (Pfam.card : ℝ) * ∑ E ∈ Pfam, (w' E) ^ 2 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq Pfam (fun _ => (1 : ℝ)) w'
      simpa only [one_mul, hsumP, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] using h
    have hmq_le_D : meetQuad γ ≤ occupancySelfCollision ℋ γ := by
      rw [selfCollision_eq_expected_inter]
      refine Finset.sum_le_sum fun E hE => Finset.sum_le_sum fun F hF => ?_
      split_ifs with h
      · have h1 : (1 : ℝ) ≤ ((E ∩ F).card : ℝ) := by exact_mod_cast h.card_pos
        nlinarith [mul_nonneg (hγ_nn E hE) (hγ_nn F hF)]
      · exact mul_nonneg (mul_nonneg (hγ_nn E hE) (hγ_nn F hF)) (Nat.cast_nonneg _)
    have hsq_nn : 0 ≤ ∑ E ∈ Pfam, (w' E) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hcardR : (Pfam.card : ℝ) ≤ (ν_dis : ℝ) := by exact_mod_cast hP_card
    nlinarith [hcs, hcardR, hmq_P, hw'_le, hmq_le_D]
  · intro y m_max hy_nn hcov hm
    have h1 : 1 ≤ ∑ E ∈ ℋ, γ E * ∑ v ∈ E, y v := by
      calc (1 : ℝ) = ∑ E ∈ ℋ, γ E := hγ_sum.symm
        _ ≤ ∑ E ∈ ℋ, γ E * ∑ v ∈ E, y v :=
            Finset.sum_le_sum fun E hE => by nlinarith [hγ_nn E hE, hcov E hE]
    have h2 : ∑ E ∈ ℋ, γ E * ∑ v ∈ E, y v = ∑ v : Fin n, y v * occupancyMean ℋ γ v := by
      have hpt : ∀ E : Finset (Fin n), ∑ v ∈ E, y v = ∑ v : Fin n, if v ∈ E then y v else 0 :=
        fun E => by
          rw [← Finset.sum_filter]
          congr 1; ext v; simp
      simp_rw [hpt, Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      unfold occupancyMean; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun E _ => by split_ifs <;> ring
    calc (1 : ℝ) ≤ ∑ v : Fin n, y v * occupancyMean ℋ γ v := by linarith
      _ ≤ ∑ v : Fin n, y v * m_max :=
          Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hm v) (hy_nn v)
      _ = (∑ v : Fin n, y v) * m_max := (Finset.sum_mul _ _ _).symm

/-- **Low-Trace Witness Concentration (`Track A` Eq. 16a):**
    Whenever `l = occupancyMeanLen ℋ γ > 0`, some vertex `v` obeys
    `1 - p_v ≤ tr K / l`. -/
theorem interior_occupancy_low_trace_bound {n : ℕ}
    (ℋ : Finset (Finset (Fin n))) (γ : Finset (Fin n) → ℝ)
    (hγ_nn : ∀ E ∈ ℋ, 0 ≤ γ E)
    (hl : 0 < occupancyMeanLen ℋ γ) :
    ∃ v : Fin n, 1 - occupancyMean ℋ γ v ≤ occupancyTraceCov ℋ γ / occupancyMeanLen ℋ γ := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := by
    by_contra hemp
    have : ∑ v : Fin n, occupancyMean ℋ γ v = 0 := by
      rw [Finset.not_nonempty_iff_eq_empty.mp hemp]; simp
    rw [sum_occupancyMean_eq_len] at this; linarith
  obtain ⟨v0, _, hv0_max⟩ := Finset.univ.exists_max_image (occupancyMean ℋ γ) hne
  have hp_nn : ∀ v : Fin n, 0 ≤ occupancyMean ℋ γ v := fun v =>
    Finset.sum_nonneg fun E hE => by split_ifs; exact hγ_nn E hE; exact le_rfl
  have hsq_le : occupancySelfCollision ℋ γ ≤ occupancyMeanLen ℋ γ * occupancyMean ℋ γ v0 := by
    calc occupancySelfCollision ℋ γ
        = ∑ v : Fin n, occupancyMean ℋ γ v * occupancyMean ℋ γ v := by
            unfold occupancySelfCollision; exact Finset.sum_congr rfl fun v _ => sq _
      _ ≤ ∑ v : Fin n, occupancyMean ℋ γ v * occupancyMean ℋ γ v0 :=
            Finset.sum_le_sum fun v _ =>
              mul_le_mul_of_nonneg_left (hv0_max v (Finset.mem_univ v)) (hp_nn v)
      _ = (∑ v : Fin n, occupancyMean ℋ γ v) * occupancyMean ℋ γ v0 := (Finset.sum_mul _ _ _).symm
      _ = occupancyMeanLen ℋ γ * occupancyMean ℋ γ v0 := by rw [sum_occupancyMean_eq_len]
  have hid := occupancy_collision_eq_sum_sq ℋ γ
  refine ⟨v0, ?_⟩
  rw [le_div_iff₀ hl]
  linarith

/-- Product inclusion probability of a subset `S ⊆ Fin n` under independent `s : Fin n → ℝ`. -/
def subsetProb {n : ℕ} (s : Fin n → ℝ) (S : Finset (Fin n)) : ℝ :=
  (∏ v ∈ S, s v) * (∏ v ∈ Sᶜ, (1 - s v))

/-- Survival probability that a random subset contains at least one member of `ℋ`. -/
def survProb {n : ℕ} (s : Fin n → ℝ) (ℋ : Finset (Finset (Fin n))) : ℝ :=
  ∑ S : Finset (Fin n), if ∃ E ∈ ℋ, E ⊆ S then subsetProb s S else 0

/-- Joint occupancy probability `p_J = ∑_{E ∈ ℋ, J ⊆ E} γ(E)`. -/
def jointOccupancyMean {n : ℕ} (ℋ : Finset (Finset (Fin n)))
    (γ : Finset (Fin n) → ℝ) (J : Finset (Fin n)) : ℝ :=
  ∑ E ∈ ℋ, if J ⊆ E then γ E else 0

/-- Independent-inclusion second-moment energy `ℰ_ind(γ) = 1 + ∑_{J ≠ ∅} p_J² ∏_{v ∈ J} (s_v⁻¹ - 1)`. -/
noncomputable def indEnergy {n : ℕ} (ℋ : Finset (Finset (Fin n)))
    (γ : Finset (Fin n) → ℝ) (s : Fin n → ℝ) : ℝ :=
  1 + ∑ J ∈ Finset.univ.filter (fun J : Finset (Fin n) => J.Nonempty),
    (jointOccupancyMean ℋ γ J) ^ 2 * ∏ v ∈ J, ((s v)⁻¹ - 1)

private lemma sum_subsetProb_containing {n : ℕ} (s : Fin n → ℝ) (A : Finset (Fin n)) :
    ∑ S : Finset (Fin n), (if A ⊆ S then subsetProb s S else 0) = ∏ v ∈ A, s v := by
  have hbij : ∑ S : Finset (Fin n), (if A ⊆ S then subsetProb s S else 0) =
      ∑ T ∈ Aᶜ.powerset, (∏ v ∈ A ∪ T, s v) * (∏ v ∈ (A ∪ T)ᶜ, (1 - s v)) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun S _ => S \ A)
      (fun S hS => Finset.mem_powerset.mpr fun v hv => by
        simp only [Finset.mem_compl]; exact (Finset.mem_sdiff.mp hv).2)
      (fun S1 hS1 S2 hS2 heq => by
        have h1 : A ⊆ S1 := (Finset.mem_filter.mp hS1).2
        have h2 : A ⊆ S2 := (Finset.mem_filter.mp hS2).2
        rw [← Finset.union_sdiff_of_subset h1, heq, Finset.union_sdiff_of_subset h2])
      (fun T hT => ⟨A ∪ T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_union_left⟩, by
        have hdisj : Disjoint A T :=
          Finset.disjoint_left.mpr fun v hvA hvT =>
            (Finset.mem_compl.mp (Finset.mem_powerset.mp hT hvT)) hvA
        exact Finset.union_sdiff_cancel_left hdisj⟩)
      (fun S hS => by
        simp only [subsetProb, Finset.union_sdiff_of_subset (Finset.mem_filter.mp hS).2])
  rw [hbij]
  have hpt : ∀ T ∈ Aᶜ.powerset,
      (∏ v ∈ A ∪ T, s v) * (∏ v ∈ (A ∪ T)ᶜ, (1 - s v)) =
        (∏ v ∈ A, s v) * ((∏ v ∈ T, s v) * (∏ v ∈ Aᶜ \ T, (1 - s v))) := by
    intro T hT
    have hdisj : Disjoint A T :=
      Finset.disjoint_left.mpr fun v hvA hvT =>
        (Finset.mem_compl.mp (Finset.mem_powerset.mp hT hvT)) hvA
    have hcompl : (A ∪ T)ᶜ = Aᶜ \ T := by
      ext v; simp only [Finset.mem_compl, Finset.mem_union, Finset.mem_sdiff, not_or]
    rw [Finset.prod_union hdisj, hcompl, mul_assoc]
  rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum]
  have hprod : ∑ T ∈ Aᶜ.powerset, (∏ v ∈ T, s v) * (∏ v ∈ Aᶜ \ T, (1 - s v)) =
      ∏ v ∈ Aᶜ, (s v + (1 - s v)) := by
    rw [Finset.prod_add]
  rw [hprod]
  simp

/-- **Independent-Energy Survival & Exact Chord Inequality (`Track A` Eq. 18):**
    (i) `1 ≤ P_surv * ℰ_ind(γ)` for any independent inclusion probabilities `0 < s_v ≤ 1`;
    (ii) for any `1 ≤ j ≤ d` and family with `|E| ≤ d`,
         `∑_{|J| = j} p_J² ≤ (C(d, j) / d) * D_*`. -/
theorem occupancy_independent_energy_survival_bound {n : ℕ}
    (ℋ : Finset (Finset (Fin n)))
    (γ : Finset (Fin n) → ℝ) (hγ_nn : ∀ E ∈ ℋ, 0 ≤ γ E) (hγ_sum : ∑ E ∈ ℋ, γ E = 1)
    (s : Fin n → ℝ) (hs : ∀ v : Fin n, 0 < s v ∧ s v ≤ 1) :
    (1 ≤ survProb s ℋ * indEnergy ℋ γ s) ∧
    (∀ (d j : ℕ), 1 ≤ j → j ≤ d → (∀ E ∈ ℋ, E.card ≤ d) →
      ∑ J ∈ Finset.univ.filter (fun J : Finset (Fin n) => J.card = j),
        (jointOccupancyMean ℋ γ J) ^ 2 ≤
        ((d.choose j : ℝ) / (d : ℝ)) * occupancySelfCollision ℋ γ) := by
  constructor
  · have hP_nn : ∀ S : Finset (Fin n), 0 ≤ subsetProb s S := fun S =>
      mul_nonneg (Finset.prod_nonneg fun v _ => (hs v).1.le)
        (Finset.prod_nonneg fun v _ => sub_nonneg.mpr (hs v).2)
    have hprod_pos : ∀ E : Finset (Fin n), 0 < ∏ v ∈ E, s v := fun E =>
      Finset.prod_pos fun v _ => (hs v).1
    let Y : Finset (Fin n) → ℝ := fun S =>
      ∑ E ∈ ℋ, if E ⊆ S then γ E / ∏ v ∈ E, s v else 0
    have hEY : ∑ S : Finset (Fin n), subsetProb s S * Y S = 1 := by
      simp_rw [Y, Finset.mul_sum]; rw [Finset.sum_comm]
      have hterm : ∀ E ∈ ℋ,
          ∑ S : Finset (Fin n), subsetProb s S * (if E ⊆ S then γ E / ∏ v ∈ E, s v else 0) =
            γ E := fun E _ => by
        have hpull : ∀ S : Finset (Fin n),
            subsetProb s S * (if E ⊆ S then γ E / ∏ v ∈ E, s v else 0) =
              (γ E / ∏ v ∈ E, s v) * (if E ⊆ S then subsetProb s S else 0) :=
          fun S => by split_ifs <;> ring
        rw [Finset.sum_congr rfl fun S _ => hpull S, ← Finset.mul_sum,
          sum_subsetProb_containing s E, div_mul_cancel₀ _ (hprod_pos E).ne']
      rw [Finset.sum_congr rfl hterm, hγ_sum]
    have hEY2 : ∑ S : Finset (Fin n), subsetProb s S * (Y S) ^ 2 = indEnergy ℋ γ s := by
      have hexp : ∀ S : Finset (Fin n),
          subsetProb s S * (Y S) ^ 2 =
            ∑ E ∈ ℋ, ∑ F ∈ ℋ,
              (γ E * γ F / ((∏ v ∈ E, s v) * (∏ v ∈ F, s v))) *
                (if E ∪ F ⊆ S then subsetProb s S else 0) := fun S => by
        dsimp [Y]; rw [sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun E _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun F _ => ?_
        by_cases hE : E ⊆ S <;> by_cases hF : F ⊆ S <;>
          simp [hE, hF, Finset.union_subset_iff]; ring
      simp_rw [hexp]; rw [Finset.sum_comm]
      have hswap : ∑ E ∈ ℋ, ∑ S : Finset (Fin n), ∑ F ∈ ℋ,
            (γ E * γ F / ((∏ v ∈ E, s v) * (∏ v ∈ F, s v))) *
              (if E ∪ F ⊆ S then subsetProb s S else 0) =
          ∑ E ∈ ℋ, ∑ F ∈ ℋ, γ E * γ F * ∏ v ∈ E ∩ F, (s v)⁻¹ := by
        refine Finset.sum_congr rfl fun E _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun F _ => ?_
        rw [← Finset.mul_sum, sum_subsetProb_containing s (E ∪ F)]
        have hun : (∏ v ∈ E ∪ F, s v) * (∏ v ∈ E ∩ F, s v) =
            (∏ v ∈ E, s v) * (∏ v ∈ F, s v) := Finset.prod_union_inter
        have hinv : ∏ v ∈ E ∩ F, (s v)⁻¹ = (∏ v ∈ E ∩ F, s v)⁻¹ := Finset.prod_inv_distrib s
        rw [hinv]
        have h1 := (hprod_pos E).ne'
        have h2 := (hprod_pos F).ne'
        have h3 := (hprod_pos (E ∩ F)).ne'
        field_simp [h1, h2, h3]
        linear_combination (γ E * γ F) * hun
      rw [hswap]
      have hprod_exp : ∀ E F : Finset (Fin n),
          ∏ v ∈ E ∩ F, (s v)⁻¹ =
            ∑ J ∈ (E ∩ F).powerset, ∏ v ∈ J, ((s v)⁻¹ - 1) := fun E F => by
        have h1 : ∀ v : Fin n, (s v)⁻¹ = ((s v)⁻¹ - 1) + 1 := fun v => by ring
        conv_lhs => arg 2; ext v; rw [h1 v]
        rw [Finset.prod_add]
        exact Finset.sum_congr rfl fun J _ => by simp
      -- Swap order carefully using explicit calculation.
      calc ∑ E ∈ ℋ, ∑ F ∈ ℋ, γ E * γ F * ∏ v ∈ E ∩ F, (s v)⁻¹
          = ∑ E ∈ ℋ, ∑ F ∈ ℋ, ∑ J : Finset (Fin n),
              if J ⊆ E ∧ J ⊆ F then γ E * γ F * ∏ v ∈ J, ((s v)⁻¹ - 1) else 0 := by
                refine Finset.sum_congr rfl fun E _ => Finset.sum_congr rfl fun F _ => ?_
                rw [hprod_exp, Finset.mul_sum, ← Finset.sum_filter]
                congr 1; ext J; simp [Finset.mem_powerset]
        _ = ∑ E ∈ ℋ, ∑ J : Finset (Fin n), ∑ F ∈ ℋ,
              if J ⊆ E ∧ J ⊆ F then γ E * γ F * ∏ v ∈ J, ((s v)⁻¹ - 1) else 0 :=
                Finset.sum_congr rfl fun E _ => Finset.sum_comm
        _ = ∑ J : Finset (Fin n), (jointOccupancyMean ℋ γ J) ^ 2 * ∏ v ∈ J, ((s v)⁻¹ - 1) := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun J _ => ?_
                unfold jointOccupancyMean
                rw [sq, Finset.sum_mul, Finset.sum_mul]
                refine Finset.sum_congr rfl fun E _ => ?_
                rw [Finset.mul_sum, Finset.sum_mul]
                refine Finset.sum_congr rfl fun F _ => ?_
                by_cases hE : J ⊆ E <;> by_cases hF : J ⊆ F <;> simp [hE, hF]
        _ = indEnergy ℋ γ s := by
                unfold indEnergy
                have hsplit := Finset.add_sum_erase Finset.univ
                  (fun J : Finset (Fin n) => (jointOccupancyMean ℋ γ J) ^ 2 * ∏ v ∈ J, ((s v)⁻¹ - 1))
                  (Finset.mem_univ (∅ : Finset (Fin n)))
                rw [← hsplit]
                have hemp : (jointOccupancyMean ℋ γ ∅) ^ 2 * ∏ v ∈ (∅ : Finset (Fin n)), ((s v)⁻¹ - 1) = 1 := by
                  simp [jointOccupancyMean, hγ_sum]
                have her : (Finset.univ : Finset (Finset (Fin n))).erase ∅ =
                    Finset.univ.filter (fun J : Finset (Fin n) => J.Nonempty) := by
                  ext J; simp [Finset.nonempty_iff_ne_empty]
                rw [hemp, her]
    let Surv := Finset.univ.filter fun S : Finset (Fin n) => ∃ E ∈ ℋ, E ⊆ S
    have hsum1 : ∑ S ∈ Surv, subsetProb s S * Y S = 1 := by
      rw [← hEY]
      exact Finset.sum_subset (Finset.subset_univ _) fun S _ hn => by
        simp only [Surv, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and] at hn
        have hY0 : Y S = 0 := Finset.sum_eq_zero fun E hE => ite_eq_right (hn E hE)
        simp [hY0]
    have hsum2 : ∑ S ∈ Surv, subsetProb s S * (Y S) ^ 2 = indEnergy ℋ γ s := by
      rw [← hEY2]
      exact Finset.sum_subset (Finset.subset_univ _) fun S _ hn => by
        simp only [Surv, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and] at hn
        have hY0 : Y S = 0 := Finset.sum_eq_zero fun E hE => ite_eq_right (hn E hE)
        simp [hY0]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Surv
      (fun S => Real.sqrt (subsetProb s S))
      (fun S => Real.sqrt (subsetProb s S) * Y S)
    have hL : ∀ S : Finset (Fin n),
        Real.sqrt (subsetProb s S) * (Real.sqrt (subsetProb s S) * Y S) =
          subsetProb s S * Y S := fun S => by rw [← mul_assoc, Real.mul_self_sqrt (hP_nn S)]
    have hA : ∀ S : Finset (Fin n), (Real.sqrt (subsetProb s S)) ^ 2 = subsetProb s S :=
      fun S => Real.sq_sqrt (hP_nn S)
    have hB : ∀ S : Finset (Fin n), (Real.sqrt (subsetProb s S) * Y S) ^ 2 =
        subsetProb s S * (Y S) ^ 2 := fun S => by rw [mul_pow, Real.sq_sqrt (hP_nn S)]
    simp_rw [hL, hA, hB] at hcs
    rw [hsum1, hsum2, one_pow] at hcs
    have hsurv_eq : ∑ S ∈ Surv, subsetProb s S = survProb s ℋ := by
      unfold survProb; rw [← Finset.sum_filter]
    rwa [hsurv_eq] at hcs
  · intro d j hj1 hjd hcard
    have hd_pos : 0 < d := by omega
    have hchord_nat : ∀ i : ℕ, i ≤ d → d * i.choose j ≤ i * d.choose j := by
      intro i hid
      cases i with
      | zero => simp [Nat.choose_eq_zero_of_lt (by omega : 0 < j)]
      | succ i' =>
          cases j with
          | zero => omega
          | succ j' =>
              have h1 : (i' + 1).choose (j' + 1) * (j' + 1) = (i' + 1) * i'.choose j' := by
                have := Nat.add_one_mul_choose_eq i' j'
                linarith
              have hd1 : d = (d - 1) + 1 := by omega
              have h2 : d.choose (j' + 1) * (j' + 1) = d * (d - 1).choose j' := by
                have := Nat.add_one_mul_choose_eq (d - 1) j'
                rw [← hd1] at this; linarith
              have hmono : i'.choose j' ≤ (d - 1).choose j' := Nat.choose_le_choose j' (by omega)
              have hmul : (d * (i' + 1).choose (j' + 1)) * (j' + 1) ≤
                  ((i' + 1) * d.choose (j' + 1)) * (j' + 1) := by
                calc (d * (i' + 1).choose (j' + 1)) * (j' + 1)
                    = d * ((i' + 1).choose (j' + 1) * (j' + 1)) := by ring
                  _ = d * ((i' + 1) * i'.choose j') := by rw [h1]
                  _ ≤ d * ((i' + 1) * (d - 1).choose j') :=
                      Nat.mul_le_mul_left d (Nat.mul_le_mul_left (i' + 1) hmono)
                  _ = (i' + 1) * (d * (d - 1).choose j') := by ring
                  _ = (i' + 1) * (d.choose (j' + 1) * (j' + 1)) := by rw [h2]
                  _ = ((i' + 1) * d.choose (j' + 1)) * (j' + 1) := by ring
              exact Nat.le_of_mul_le_mul_right hmul (Nat.succ_pos j')
    have hLHS : ∑ J ∈ Finset.univ.filter (fun J : Finset (Fin n) => J.card = j),
          (jointOccupancyMean ℋ γ J) ^ 2 =
        ∑ E ∈ ℋ, ∑ F ∈ ℋ, γ E * γ F * (((E ∩ F).card.choose j : ℕ) : ℝ) := by
      have hexp : ∀ J : Finset (Fin n),
          (jointOccupancyMean ℋ γ J) ^ 2 =
            ∑ E ∈ ℋ, ∑ F ∈ ℋ, if J ⊆ E ∩ F then γ E * γ F else 0 := fun J => by
        unfold jointOccupancyMean; rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun E _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun F _ => ?_
        by_cases hE : J ⊆ E <;> by_cases hF : J ⊆ F <;>
          simp [hE, hF, Finset.subset_inter_iff]
      simp_rw [hexp]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun E _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun F _ => ?_
      rw [← Finset.sum_filter]
      have hf : ((Finset.univ.filter fun J : Finset (Fin n) => J.card = j).filter fun J => J ⊆ E ∩ F) =
          (E ∩ F).powersetCard j := by
        ext J; simp [Finset.mem_powersetCard, and_comm]
      rw [hf, Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, mul_comm]
    rw [hLHS, selfCollision_eq_expected_inter, Finset.mul_sum]
    refine Finset.sum_le_sum fun E hE => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun F hF => ?_
    have hi : (E ∩ F).card ≤ d :=
      (Finset.card_le_card Finset.inter_subset_left).trans (hcard E hE)
    have hc : (((E ∩ F).card.choose j : ℕ) : ℝ) ≤
        ((d.choose j : ℝ) / (d : ℝ)) * ((E ∩ F).card : ℝ) := by
      have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
      rw [div_mul_eq_mul_div, le_div_iff₀ hdR]
      have hcast : (d : ℝ) * (((E ∩ F).card.choose j : ℕ) : ℝ) ≤
          ((E ∩ F).card : ℝ) * (d.choose j : ℝ) := by exact_mod_cast hchord_nat _ hi
      linarith
    have hnn : 0 ≤ γ E * γ F := mul_nonneg (hγ_nn E hE) (hγ_nn F hF)
    calc γ E * γ F * (((E ∩ F).card.choose j : ℕ) : ℝ)
        ≤ γ E * γ F * (((d.choose j : ℝ) / (d : ℝ)) * ((E ∩ F).card : ℝ)) :=
            mul_le_mul_of_nonneg_left hc hnn
      _ = ((d.choose j : ℝ) / (d : ℝ)) * (γ E * γ F * ((E ∩ F).card : ℝ)) := by ring

/-- **Arc Spectral Gap to Witness Survival (`Track A` Eq. 18b):**
    (i) Convexity/monotonicity lower bound `1 / (1 + T_b (l̄ - λ B_D)) ≤ ∑_a z_a / (1 + T_b D_a)`;
    (ii) Head-reward identity `∑_a z_a D_{*,a} = l̄ - ∑_v ∑_a z_a Var_a(1_{v ∈ E})`. -/
theorem arc_spectral_gap_to_witness_survival {A : Type*} [Fintype A]
    (z D : A → ℝ) (hz_nn : ∀ a : A, 0 ≤ z a) (hz_sum : ∑ a : A, z a = 1)
    (hD_nn : ∀ a : A, 0 ≤ D a)
    (Tb lbar lam BD : ℝ) (hTb : 0 ≤ Tb)
    (hsum : ∑ a : A, z a * D a ≤ lbar - lam * BD)
    (_hnn : 0 ≤ lbar - lam * BD) :
    1 / (1 + Tb * (lbar - lam * BD)) ≤ ∑ a : A, z a / (1 + Tb * D a) := by
  let μ := ∑ a : A, z a * D a
  have hμ_nn : 0 ≤ μ := Finset.sum_nonneg fun a _ => mul_nonneg (hz_nn a) (hD_nn a)
  have hden_μ : 0 < 1 + Tb * μ := by positivity
  have htan : ∀ a : A,
      1 / (1 + Tb * μ) - Tb * (D a - μ) / (1 + Tb * μ) ^ 2 ≤ 1 / (1 + Tb * D a) := by
    intro a
    have hden_a : 0 < 1 + Tb * D a := by nlinarith [hD_nn a]
    have hdiff : 1 / (1 + Tb * D a) - (1 / (1 + Tb * μ) - Tb * (D a - μ) / (1 + Tb * μ) ^ 2) =
        Tb ^ 2 * (D a - μ) ^ 2 / ((1 + Tb * D a) * (1 + Tb * μ) ^ 2) := by
      field_simp [hden_a.ne', hden_μ.ne']; ring
    have hpos : 0 ≤ Tb ^ 2 * (D a - μ) ^ 2 / ((1 + Tb * D a) * (1 + Tb * μ) ^ 2) :=
      div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
        (mul_pos hden_a (sq_pos_of_pos hden_μ)).le
    linarith
  have hjensen : 1 / (1 + Tb * μ) ≤ ∑ a : A, z a / (1 + Tb * D a) := by
    have h1 : ∑ a : A, z a * (1 / (1 + Tb * μ) - Tb * (D a - μ) / (1 + Tb * μ) ^ 2) ≤
        ∑ a : A, z a * (1 / (1 + Tb * D a)) :=
      Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (htan a) (hz_nn a)
    have hzero : ∑ a : A, z a * (D a - μ) = 0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hz_sum, one_mul]
      exact sub_self μ
    have hL : ∑ a : A, z a * (1 / (1 + Tb * μ) - Tb * (D a - μ) / (1 + Tb * μ) ^ 2) =
        1 / (1 + Tb * μ) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      have hA : ∑ a : A, z a * (1 / (1 + Tb * μ)) = 1 / (1 + Tb * μ) := by
        rw [← Finset.sum_mul, hz_sum, one_mul]
      have hB : ∑ a : A, z a * ((Tb * D a - Tb * μ) / (1 + Tb * μ) ^ 2) = 0 := by
        have hrew : ∀ a : A, z a * ((Tb * D a - Tb * μ) / (1 + Tb * μ) ^ 2) =
            (Tb / (1 + Tb * μ) ^ 2) * (z a * (D a - μ)) := fun a => by ring
        rw [Finset.sum_congr rfl fun a _ => hrew a, ← Finset.mul_sum, hzero, mul_zero]
      rw [hA, hB, sub_zero]
    rw [hL] at h1
    simpa only [mul_one_div] using h1
  have hmono : 1 / (1 + Tb * (lbar - lam * BD)) ≤ 1 / (1 + Tb * μ) :=
    one_div_le_one_div_of_le hden_μ (by nlinarith)
  exact hmono.trans hjensen

/-- **Head-Reward Identity (`Track A` §6.5):**
    `∑_a z_a D_{*,a} = (∑_a z_a l_a) - ∑_v ∑_a z_a Var_a(1_{v ∈ E})`. -/
theorem arc_head_reward_collision_identity {A : Type*} [Fintype A] {n : ℕ}
    (z : A → ℝ) (ℋ : A → Finset (Finset (Fin n))) (γ : A → Finset (Fin n) → ℝ) :
    ∑ a : A, z a * occupancySelfCollision (ℋ a) (γ a) =
      (∑ a : A, z a * occupancyMeanLen (ℋ a) (γ a)) -
        ∑ v : Fin n, ∑ a : A,
          z a * (occupancyMean (ℋ a) (γ a) v * (1 - occupancyMean (ℋ a) (γ a) v)) := by
  have hpt : ∀ a : A,
      z a * occupancySelfCollision (ℋ a) (γ a) =
        z a * occupancyMeanLen (ℋ a) (γ a) - z a * occupancyTraceCov (ℋ a) (γ a) :=
    fun a => by rw [← occupancy_collision_eq_sum_sq (ℋ a) (γ a)]; ring
  rw [Finset.sum_congr rfl fun a _ => hpt a, Finset.sum_sub_distrib]
  congr 1
  calc ∑ a : A, z a * occupancyTraceCov (ℋ a) (γ a)
      = ∑ a : A, ∑ v : Fin n, z a * (occupancyMean (ℋ a) (γ a) v * (1 - occupancyMean (ℋ a) (γ a) v)) :=
          Finset.sum_congr rfl fun a _ => Finset.mul_sum _ _ _
    _ = ∑ v : Fin n, ∑ a : A, z a * (occupancyMean (ℋ a) (γ a) v * (1 - occupancyMean (ℋ a) (γ a) v)) :=
          Finset.sum_comm

/-! ### Part 4 — Sharp Nonlinear Mask-Loss Bounds (`Track A` §§8.1–8.2, Eqs. 23–25) -/

/-- Parabolic test deficit `D_φ = (1 + φ²/4) ∑ b_i - ∑ |a_i + φ b_i|` (`Track A` §8). -/
noncomputable def parabolicD {n : ℕ} (D : OrientedDigraph n) (q r : ℕ)
    (w : Fin n → ℝ) (phi : ℝ) : ℝ :=
  (1 + phi ^ 2 / 4) * (∑ i : Fin n, w i * ((compNormCoreMat D q r).mulVec w) i) -
    ∑ i : Fin n, |w i * ((D.adjMat - D.adjMat.transpose).mulVec w) i +
      phi * (w i * ((compNormCoreMat D q r).mulVec w) i)|

/-- **Parabolic Mask-Loss Sandwich (`Track A` Eq. 23):**
    Replacing balls `H_r, H_{q-r}` of `D` by smaller masks of `D'` with the same adjacency
    increases `D_φ` by between `(1 - |φ|/2)² d` and `(1 + |φ|/2)² d`, where
    `d = (m_r + m_{q-r}) / (q - 2)`. -/
theorem allQ_parabolic_mask_loss_sandwich {n q r : ℕ} (hq : 3 ≤ q) (_hr1 : 1 ≤ r) (_hrq : r < q)
    (D D' : OrientedDigraph n) (hadj : D'.adj = D.adj)
    (hsub_r : ∀ i j : Fin n, kBallMat r D' i j ≤ kBallMat r D i j)
    (hsub_s : ∀ i j : Fin n, kBallMat (q - r) D' i j ≤ kBallMat (q - r) D i j)
    (w : Fin n → ℝ) (hw : ∀ i : Fin n, 0 ≤ w i) (phi : ℝ) (_hphi : |phi| ≤ 2) :
    let m_r := ∑ i : Fin n, ∑ j : Fin n, w i * w j * (kBallMat r D i j - kBallMat r D' i j)
    let m_s := ∑ i : Fin n, ∑ j : Fin n, w i * w j * (kBallMat (q - r) D i j - kBallMat (q - r) D' i j)
    let d := (m_r + m_s) / ((q : ℝ) - 2)
    (1 - |phi| / 2) ^ 2 * d ≤ parabolicD D' q r w phi - parabolicD D q r w phi ∧
    parabolicD D' q r w phi - parabolicD D q r w phi ≤ (1 + |phi| / 2) ^ 2 * d := by
  intro m_r m_s d
  have hq2_pos : (0 : ℝ) < (q : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  have hadjMat : D'.adjMat = D.adjMat := by ext i j; simp [OrientedDigraph.adjMat, hadj]
  let a : Fin n → ℝ := fun i => w i * ((D.adjMat - D.adjMat.transpose).mulVec w) i
  let b : Fin n → ℝ := fun i => w i * ((compNormCoreMat D q r).mulVec w) i
  let b' : Fin n → ℝ := fun i => w i * ((compNormCoreMat D' q r).mulVec w) i
  let δ : Fin n → ℝ := fun i => b' i - b i
  have hentry : ∀ i j : Fin n,
      compNormCoreMat D' q r i j - compNormCoreMat D q r i j =
        (1 / (2 * ((q : ℝ) - 2))) *
          ((kBallMat r D i j - kBallMat r D' i j) +
           (kBallMat r D j i - kBallMat r D' j i) +
           (kBallMat (q - r) D i j - kBallMat (q - r) D' i j) +
           (kBallMat (q - r) D j i - kBallMat (q - r) D' j i)) := fun i j => by
    simp only [compNormCoreMat, compSymCoreMat_apply, compBallSymMat_apply, hadjMat,
      Matrix.smul_apply, smul_eq_mul]
    field_simp [hq2_pos.ne']; ring
  have hδ_nn : ∀ i : Fin n, 0 ≤ δ i := fun i => by
    have : δ i = ∑ j : Fin n, w i * w j * (compNormCoreMat D' q r i j - compNormCoreMat D q r i j) := by
      dsimp [δ, b', b]; simp only [Matrix.mulVec, dotProduct, ← mul_sub, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [this]
    refine Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (hw i) (hw j)) ?_
    rw [hentry i j]
    exact mul_nonneg (by positivity) (by
      linarith [hsub_r i j, hsub_r j i, hsub_s i j, hsub_s j i])
  have hsym_sum : ∀ M : Matrix (Fin n) (Fin n) ℝ,
      ∑ i : Fin n, ∑ j : Fin n, w i * w j * M j i =
        ∑ i : Fin n, ∑ j : Fin n, w i * w j * M i j := fun M => by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hδ_sum : ∑ i : Fin n, δ i = d := by
    have h1 : ∑ i : Fin n, δ i =
        ∑ i : Fin n, ∑ j : Fin n, w i * w j * (compNormCoreMat D' q r i j - compNormCoreMat D q r i j) :=
      Finset.sum_congr rfl fun i _ => by
        dsimp [δ, b', b]; simp only [Matrix.mulVec, dotProduct, ← mul_sub, Finset.mul_sum,
          ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
    rw [h1]
    simp_rw [hentry]
    have hrew : ∀ i j : Fin n,
        w i * w j * ((1 / (2 * ((q : ℝ) - 2))) *
          ((kBallMat r D i j - kBallMat r D' i j) +
           (kBallMat r D j i - kBallMat r D' j i) +
           (kBallMat (q - r) D i j - kBallMat (q - r) D' i j) +
           (kBallMat (q - r) D j i - kBallMat (q - r) D' j i))) =
        (1 / (2 * ((q : ℝ) - 2))) *
          (w i * w j * (kBallMat r D i j - kBallMat r D' i j) +
           w i * w j * (kBallMat r D j i - kBallMat r D' j i) +
           w i * w j * (kBallMat (q - r) D i j - kBallMat (q - r) D' i j) +
           w i * w j * (kBallMat (q - r) D j i - kBallMat (q - r) D' j i)) := fun i j => by ring
    simp_rw [hrew, ← Finset.mul_sum, Finset.sum_add_distrib]
    rw [hsym_sum (fun i j => kBallMat r D i j - kBallMat r D' i j),
      hsym_sum (fun i j => kBallMat (q - r) D i j - kBallMat (q - r) D' i j)]
    dsimp [d, m_r, m_s]
    field_simp [hq2_pos.ne']; ring
  have hdiff : parabolicD D' q r w phi - parabolicD D q r w phi =
      (1 + phi ^ 2 / 4) * d - ∑ i : Fin n, (|a i + phi * b' i| - |a i + phi * b i|) := by
    unfold parabolicD
    simp only [hadjMat]
    change (1 + phi ^ 2 / 4) * (∑ i, b' i) - (∑ i, |a i + phi * b' i|) -
        ((1 + phi ^ 2 / 4) * (∑ i, b i) - (∑ i, |a i + phi * b i|)) = _
    have hb : (∑ i, b' i) - (∑ i, b i) = d := by rw [← Finset.sum_sub_distrib, hδ_sum]
    have hab : ∑ i : Fin n, (|a i + phi * b' i| - |a i + phi * b i|) =
        (∑ i : Fin n, |a i + phi * b' i|) - (∑ i : Fin n, |a i + phi * b i|) :=
      Finset.sum_sub_distrib _ _
    linear_combination (1 + phi ^ 2 / 4) * hb + hab
  have habs_pt : ∀ i : Fin n,
      |(|a i + phi * b' i| - |a i + phi * b i|)| ≤ |phi| * δ i := fun i => by
    calc |(|a i + phi * b' i| - |a i + phi * b i|)|
        ≤ |(a i + phi * b' i) - (a i + phi * b i)| := abs_abs_sub_abs_le_abs_sub _ _
      _ = |phi * δ i| := by congr 1; dsimp [δ]; ring
      _ = |phi| * |δ i| := abs_mul _ _
      _ = |phi| * δ i := by rw [abs_of_nonneg (hδ_nn i)]
  have hsum_abs : |∑ i : Fin n, (|a i + phi * b' i| - |a i + phi * b i|)| ≤ |phi| * d := by
    calc |∑ i : Fin n, (|a i + phi * b' i| - |a i + phi * b i|)|
        ≤ ∑ i : Fin n, |(|a i + phi * b' i| - |a i + phi * b i|)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin n, |phi| * δ i := Finset.sum_le_sum fun i _ => habs_pt i
      _ = |phi| * d := by rw [← Finset.mul_sum, hδ_sum]
  have hbounds := abs_le.mp hsum_abs
  have hlo : (1 - |phi| / 2) ^ 2 = 1 + phi ^ 2 / 4 - |phi| := by
    nlinarith [sq_abs phi]
  have hhi : (1 + |phi| / 2) ^ 2 = 1 + phi ^ 2 / 4 + |phi| := by
    nlinarith [sq_abs phi]
  rw [hdiff, hlo, hhi]
  constructor <;> linarith [hbounds.1, hbounds.2]

/-- Cellwise minimax Huber-Tilt function
    `F(p, q, c) = min_{|v| ≤ 1} [(1 - v) p + (1 + v) q + (1 + v²) c / 2]` (`Track A` Eq. 24). -/
noncomputable def huberCellF (p q c : ℝ) : ℝ :=
  if c = 0 then 2 * min p q else (p + q) + c / 2 - huberPenalty c (p - q) / c

private lemma huberCellF_isLeast (p q c : ℝ) (hc : 0 ≤ c) :
    IsLeast ((fun v : ℝ => (1 - v) * p + (1 + v) * q + (1 + v ^ 2) * c / 2) '' Set.Icc (-1) 1)
      (huberCellF p q c) := by
  by_cases hc0 : c = 0
  · subst hc0
    have hf : huberCellF p q 0 = 2 * min p q := by simp [huberCellF]
    rw [hf]
    constructor
    · rcases le_total p q with h | h
      · exact ⟨-1, ⟨by norm_num, by norm_num⟩, by rw [min_eq_left h]; ring⟩
      · exact ⟨1, ⟨by norm_num, by norm_num⟩, by rw [min_eq_right h]; ring⟩
    · rintro _ ⟨v, ⟨hv1, hv2⟩, rfl⟩
      nlinarith [min_le_left p q, min_le_right p q]
  · have hc_pos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
    have hf : huberCellF p q c = (p + q) + c / 2 - huberPenalty c (p - q) / c := by
      simp [huberCellF, hc0]
    rw [hf]
    by_cases habs : |p - q| ≤ c
    · let v0 := (p - q) / c
      have hv0 : v0 ∈ Set.Icc (-1) 1 := by
        have h := abs_le.mp habs
        exact ⟨by dsimp [v0]; rw [le_div_iff₀ hc_pos]; linarith,
               by dsimp [v0]; rw [div_le_iff₀ hc_pos]; linarith⟩
      constructor
      · refine ⟨v0, hv0, ?_⟩
        simp only [huberPenalty, ite_eq_left habs, v0]
        field_simp [hc_pos.ne']; ring
      · rintro _ ⟨v, _, rfl⟩
        simp only [huberPenalty, ite_eq_left habs]
        have hsq : 0 ≤ (c * v - (p - q)) ^ 2 / (2 * c) := by positivity
        have hdiff : ((1 - v) * p + (1 + v) * q + (1 + v ^ 2) * c / 2) -
            ((p + q) + c / 2 - (p - q) ^ 2 / 2 / c) =
            (c * v - (p - q)) ^ 2 / (2 * c) := by field_simp [hc_pos.ne']; ring
        linarith
    · have hgt : c < |p - q| := not_le.mp habs
      rcases le_or_gt 0 (p - q) with hpos | hneg
      · have hge : c < p - q := by rwa [abs_of_nonneg hpos] at hgt
        have hnot : ¬p - q ≤ c := not_le.mpr hge
        constructor
        · refine ⟨1, ⟨by norm_num, by norm_num⟩, ?_⟩
          simp only [huberPenalty, abs_of_nonneg hpos, ite_eq_right hnot]
          field_simp [hc_pos.ne']; ring
        · rintro _ ⟨v, ⟨_, hv2⟩, rfl⟩
          simp only [huberPenalty, abs_of_nonneg hpos, ite_eq_right hnot]
          have hdiff : ((1 - v) * p + (1 + v) * q + (1 + v ^ 2) * c / 2) -
              ((p + q) + c / 2 - (c * (p - q) - c ^ 2 / 2) / c) =
              (1 - v) * ((p - q) - c + c * (1 - v) / 2) := by
            field_simp [hc_pos.ne']; ring
          have hnn : 0 ≤ (1 - v) * ((p - q) - c + c * (1 - v) / 2) :=
            mul_nonneg (by linarith) (by nlinarith)
          linarith
      · have hge : c < -(p - q) := by rwa [abs_of_neg hneg] at hgt
        have hnot : ¬-(p - q) ≤ c := not_le.mpr hge
        constructor
        · refine ⟨-1, ⟨by norm_num, by norm_num⟩, ?_⟩
          simp only [huberPenalty, abs_of_neg hneg, ite_eq_right hnot]
          field_simp [hc_pos.ne']; ring
        · rintro _ ⟨v, ⟨hv1, _⟩, rfl⟩
          simp only [huberPenalty, abs_of_neg hneg, ite_eq_right hnot]
          have hdiff : ((1 - v) * p + (1 + v) * q + (1 + v ^ 2) * c / 2) -
              ((p + q) + c / 2 - (c * -(p - q) - c ^ 2 / 2) / c) =
              (1 + v) * (-(p - q) - c + c * (1 + v) / 2) := by
            field_simp [hc_pos.ne']; ring
          have hnn : 0 ≤ (1 + v) * (-(p - q) - c + c * (1 + v) / 2) :=
            mul_nonneg (by linarith) (by nlinarith)
          linarith

/-- **Huber-Tilt Minimax Cell Form (`Track A` Eq. 24):**
    For all `w ≥ 0`, `Ψ(T, X, w) = ∑_i w_i * F((X w)_i, (Xᵀ w)_i, w_i)`, where
    `F(p, q, c) = min_{|v| ≤ 1} [(1 - v) p + (1 + v) q + (1 + v²) c / 2]`. -/
theorem huberTilt_minimax_cell_form {n : ℕ} (T : OrientedDigraph n)
    (X : Fin n → Fin n → ℝ) (w : Fin n → ℝ) (_hw : ∀ i : Fin n, 0 ≤ w i) :
    huberTiltFunctional T X w =
      ∑ i : Fin n, w i * huberCellF (∑ j : Fin n, X i j * w j) (∑ j : Fin n, X j i * w j) (w i) ∧
    ∀ (p q c : ℝ), 0 ≤ c →
      IsLeast ((fun v : ℝ => (1 - v) * p + (1 + v) * q + (1 + v ^ 2) * c / 2) '' Set.Icc (-1) 1)
        (huberCellF p q c) := by
  refine ⟨?_, huberCellF_isLeast⟩
  unfold huberTiltFunctional
  have h1 : ∑ u : Fin n, ∑ v : Fin n, w u * X u v * w v =
      ∑ i : Fin n, w i * ∑ j : Fin n, X i j * w j :=
    Finset.sum_congr rfl fun i _ => by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  have h2 : ∑ u : Fin n, ∑ v : Fin n, w u * X u v * w v =
      ∑ i : Fin n, w i * ∑ j : Fin n, X j i * w j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  have hskew : ∀ i : Fin n,
      ∑ j : Fin n, (X i j - X j i) * w j =
        (∑ j : Fin n, X i j * w j) - (∑ j : Fin n, X j i * w j) := fun i => by
    simp_rw [sub_mul, Finset.sum_sub_distrib]
  have hterm : ∀ i : Fin n,
      w i * huberCellF (∑ j : Fin n, X i j * w j) (∑ j : Fin n, X j i * w j) (w i) =
        w i * (∑ j : Fin n, X i j * w j) + w i * (∑ j : Fin n, X j i * w j) +
        (1 / 2 : ℝ) * (w i) ^ 2 - huberPenalty (w i) (∑ j : Fin n, (X i j - X j i) * w j) := by
    intro i
    by_cases h0 : w i = 0
    · simp [h0, huberPenalty]
    · simp only [huberCellF, ite_eq_right h0, hskew i]
      field_simp [h0]
  rw [Finset.sum_congr rfl fun i _ => hterm i]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← h1, ← h2]
  ring

/-- **Huber-Tilt Monotonicity & Sharp 4-Lipschitz Mask-Loss Bound (`Track A` Eq. 25):**
    For any `X' ≤ X` entrywise and any `w ≥ 0`,
    `0 ≤ Ψ(T, X, w) - Ψ(T, X', w) ≤ 4 * ∑_{i,j} w_i w_j (X_{ij} - X'_{ij})`. -/
theorem huberTilt_monotone_and_four_lipschitz {n : ℕ} (T : OrientedDigraph n)
    (X X' : Fin n → Fin n → ℝ) (hX : ∀ i j : Fin n, X' i j ≤ X i j)
    (w : Fin n → ℝ) (hw : ∀ i : Fin n, 0 ≤ w i) :
    0 ≤ huberTiltFunctional T X w - huberTiltFunctional T X' w ∧
    huberTiltFunctional T X w - huberTiltFunctional T X' w ≤
      4 * ∑ i : Fin n, ∑ j : Fin n, w i * w j * (X i j - X' i j) := by
  rw [(huberTilt_minimax_cell_form T X w hw).1, (huberTilt_minimax_cell_form T X' w hw).1,
    ← Finset.sum_sub_distrib]
  have hcell : ∀ (p p' q q' c : ℝ), p' ≤ p → q' ≤ q → 0 ≤ c →
      0 ≤ huberCellF p q c - huberCellF p' q' c ∧
      huberCellF p q c - huberCellF p' q' c ≤ 2 * (p - p') + 2 * (q - q') := by
    intro p p' q q' c hp hq hc
    have hL := huberCellF_isLeast p q c hc
    have hL' := huberCellF_isLeast p' q' c hc
    constructor
    · obtain ⟨v, ⟨hv1, hv2⟩, hv_eq⟩ := hL.1
      have hle : huberCellF p' q' c ≤ (1 - v) * p' + (1 + v) * q' + (1 + v ^ 2) * c / 2 :=
        hL'.2 ⟨v, ⟨hv1, hv2⟩, rfl⟩
      nlinarith
    · obtain ⟨v', ⟨hv1, hv2⟩, hv'_eq⟩ := hL'.1
      have hle : huberCellF p q c ≤ (1 - v') * p + (1 + v') * q + (1 + v' ^ 2) * c / 2 :=
        hL.2 ⟨v', ⟨hv1, hv2⟩, rfl⟩
      nlinarith
  have hp_le : ∀ i : Fin n, ∑ j : Fin n, X' i j * w j ≤ ∑ j : Fin n, X i j * w j := fun i =>
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hX i j) (hw j)
  have hq_le : ∀ i : Fin n, ∑ j : Fin n, X' j i * w j ≤ ∑ j : Fin n, X j i * w j := fun i =>
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hX j i) (hw j)
  constructor
  · refine Finset.sum_nonneg fun i _ => ?_
    rw [← mul_sub]
    exact mul_nonneg (hw i) (hcell _ _ _ _ _ (hp_le i) (hq_le i) (hw i)).1
  · calc ∑ i : Fin n,
          (w i * huberCellF (∑ j, X i j * w j) (∑ j, X j i * w j) (w i) -
           w i * huberCellF (∑ j, X' i j * w j) (∑ j, X' j i * w j) (w i))
        ≤ ∑ i : Fin n, w i * (2 * ((∑ j, X i j * w j) - ∑ j, X' i j * w j) +
            2 * ((∑ j, X j i * w j) - ∑ j, X' j i * w j)) :=
            Finset.sum_le_sum fun i _ => by
              rw [← mul_sub]
              exact mul_le_mul_of_nonneg_left (hcell _ _ _ _ _ (hp_le i) (hq_le i) (hw i)).2 (hw i)
      _ = 2 * (∑ i : Fin n, ∑ j : Fin n, w i * w j * (X i j - X' i j)) +
          2 * (∑ i : Fin n, ∑ j : Fin n, w i * w j * (X j i - X' j i)) := by
            simp_rw [← Finset.sum_sub_distrib, mul_add, Finset.sum_add_distrib]
            congr 1 <;> (
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
              simp_rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ => by ring)
      _ = 4 * ∑ i : Fin n, ∑ j : Fin n, w i * w j * (X i j - X' i j) := by
            have hsw : ∑ i : Fin n, ∑ j : Fin n, w i * w j * (X j i - X' j i) =
                ∑ i : Fin n, ∑ j : Fin n, w i * w j * (X i j - X' i j) := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
            rw [hsw]; ring

end DATG.Capstone
