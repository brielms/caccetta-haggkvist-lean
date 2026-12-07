import checkpoints.subdiagonal.Subdiag3Struct

/-!
# Two-Weight Exponentially Tilted Ball-Walk Discharging (`r = q + 3`, ALL Odd `q ≥ 77`)
(`checkpoints/subdiagonal/TiltedBallWalkQ3Odd.lean`)

Closes the unconditional (non-bi-regular, zero-table!) **third-subdiagonal Caccetta–Häggkvist
theorem `CHdegAt q (q + 3)` for ALL odd `q ≥ 77`** via the two-weight exponentially tilted
ball-walk kernel `ψ` (`ψ(w) = 1 + ε` on `F_full`, `1 + α * ε` on `F_weak`, `1` elsewhere), with:
`ε = (40 * b - 11) / (20 * b * (2 * b + 3))` and `α = (2 * b - 9) / (2 * b)` (`q = 2 * b + 1`).

1. **Universal Log-Ratio Lower Bound (`log_tilted_pos_of_scaled`) & Global Average (`tilted_global_avg_le_q3`):**
   Combines `log_one_add_ge_pade_q3` (`x ≥ 1`) and `TiltedBallWalkQ2.log_ge_half_sub_inv` (`0 < x ≤ 1`)
   into a single denominator-cleared criterion (`ZN = D * Z_lb`, `PN = D * M₁ * ψ`), plus the
   2-line reduction of the Wide-Fan Bypass (`1 ≤ (q - 3) * α * ε`) to the Excess-at-`b`-Only Bypass!
2. **Exact Bernstein-Positive Polynomial Certificates (ALL 36 Pieces, ZERO `nlinarith`):**
   For every vertex class (`nonfan`, `F_full`, `F_weak`) across Excess/WideFan Bypass and Strict `E = 0`
   (intervals `I1`, `I2`, `I3` + endpoint `(b - 1, b)`), proves strictly `-1 < L_ψ(v)` for EVERY `v ∈ V`
   and ALL odd `q ≥ 77` (`b ≥ 38`) using pure `ring + positivity` via `bernstein_quad_pos`!
3. **Headline Unconditional Third-Subdiagonal Odd-`q` Theorem (`chdegAt_subdiag3_odd_ge_77`):**
   `∀ {q : ℕ}, 77 ≤ q → Odd q → CHdegAt q (q + 3)`, with `#print axioms` strictly within
   `[propext, Classical.choice, Quot.sound]`!
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace LeanCH.Subdiagonal

open Finset LeanCH.BR.BRq2 LeanCH.BR.BRq3 LeanCH.AboveDiagonal LeanCH.Results

/-! ### 1. Elementary Log Bounds, Global Average, & Universal Scaled-Ratio Criterion -/

private theorem log_one_add_ge_pade_q3 {y : ℝ} (hy : 0 ≤ y) :
    2 * y / (2 + y) ≤ Real.log (1 + y) := by
  let f : ℝ → ℝ := fun t => Real.log (1 + t) - 2 * t / (2 + t)
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivAt f (t ^ 2 / ((1 + t) * (2 + t) ^ 2)) t := by
    intro t ht
    have ht0 : (0 : ℝ) ≤ t := ht
    have h1 : (1 + t) ≠ 0 := by linarith
    have h2 : (2 + t) ≠ 0 := by linarith
    have hd1 : HasDerivAt (fun s => Real.log (1 + s)) ((1 : ℝ) / (1 + t)) t := by
      have h0 : HasDerivAt (fun s : ℝ => 1 + s) 1 t := (hasDerivAt_id t).const_add (1 : ℝ)
      simpa using h0.log h1
    have hd2 : HasDerivAt (fun s => 2 * s / (2 + s))
        (((2 * 1) * (2 + t) - (2 * t) * 1) / (2 + t) ^ 2) t := by
      have ha : HasDerivAt (fun s : ℝ => 2 * s) (2 * 1) t := (hasDerivAt_id t).const_mul 2
      have hb : HasDerivAt (fun s : ℝ => 2 + s) 1 t := (hasDerivAt_id t).const_add (2 : ℝ)
      exact ha.div hb h2
    have hsub : HasDerivAt f (1 / (1 + t) - (2 * 1 * (2 + t) - 2 * t * 1) / (2 + t) ^ 2) t :=
      hd1.sub hd2
    have heq : 1 / (1 + t) - (2 * 1 * (2 + t) - 2 * t * 1) / (2 + t) ^ 2 =
        t ^ 2 / ((1 + t) * (2 + t) ^ 2) := by
      field_simp [h1, h2]; ring
    exact heq ▸ hsub
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        have ht0 : (0 : ℝ) ≤ t := interior_subset ht
        rw [(hderiv t ht0).deriv]
        exact div_nonneg (sq_nonneg t) (mul_nonneg (by linarith) (sq_nonneg _)))
  have h0y : f 0 ≤ f y := hmono (le_refl (0 : ℝ)) hy hy
  dsimp only [f] at h0y
  simp only [add_zero, Real.log_one, mul_zero, zero_div, sub_zero] at h0y
  linarith

/-- Universal scaled-numerator criterion for `-1 < (A - 1) + M1 * (log (Z / M1) - log ψ)`:
given `D > 0`, `ZN ≤ D * Z`, `PN = D * (M1 * ψ)`, `ZN > 0`, checking BOTH Padé and Half
polynomials strictly `> 0` immediately yields `0 < A + M1 * (log (Z / M1) - log ψ)`! -/
private theorem log_tilted_pos_of_scaled {M1 Z ψ A D ZN PN : ℝ}
    (hM1 : 0 < M1) (_hZ : 0 < Z) (hψ : 0 < ψ) (hD : 0 < D)
    (hZN_pos : 0 < ZN) (hZN_le : ZN ≤ D * Z) (hPN_eq : PN = D * (M1 * ψ))
    (hpade : 0 < A * (ZN + PN) + 2 * M1 * (ZN - PN))
    (hhalf : 0 < A * (2 * ZN * PN) + M1 * (ZN ^ 2 - PN ^ 2)) :
    0 < A + M1 * (Real.log (Z / M1) - Real.log ψ) := by
  have hZlb_pos : 0 < ZN / D := div_pos hZN_pos hD
  have hZlb_le : ZN / D ≤ Z := (div_le_iff₀ hD).mpr (by linarith)
  have hlog_mono : Real.log ((ZN / D) / M1) ≤ Real.log (Z / M1) :=
    Real.log_le_log (div_pos hZlb_pos hM1) (div_le_div_of_nonneg_right hZlb_le hM1.le)
  have hPN_pos : 0 < PN := by rw [hPN_eq]; positivity
  have hlog_eq : Real.log ((ZN / D) / M1) - Real.log ψ = Real.log (ZN / PN) := by
    rw [← Real.log_div (div_pos hZlb_pos hM1).ne' hψ.ne']
    congr 1; rw [hPN_eq]; field_simp [hD.ne', hM1.ne', hψ.ne']
  have hcore : 0 < A + M1 * Real.log (ZN / PN) := by
    by_cases hge : PN ≤ ZN
    · have hy : 0 ≤ ZN / PN - 1 := by
        have : 1 ≤ ZN / PN := (one_le_div hPN_pos).mpr hge
        linarith
      have h1 := log_one_add_ge_pade_q3 hy
      have h1p : 1 + (ZN / PN - 1) = ZN / PN := by ring
      have h2p : 2 * (ZN / PN - 1) / (2 + (ZN / PN - 1)) = 2 * (ZN - PN) / (ZN + PN) := by
        have hsum : ZN + PN ≠ 0 := by linarith
        field_simp [hPN_pos.ne', hsum]; ring
      rw [h1p, h2p] at h1
      have hmul := mul_le_mul_of_nonneg_left h1 hM1.le
      have hdiv : 0 < A + M1 * (2 * (ZN - PN) / (ZN + PN)) := by
        have hpos_d : 0 < ZN + PN := by linarith
        have heq : A + M1 * (2 * (ZN - PN) / (ZN + PN)) = (A * (ZN + PN) + 2 * M1 * (ZN - PN)) / (ZN + PN) := by
          field_simp [hpos_d.ne']
        rw [heq]; exact div_pos hpade hpos_d
      linarith
    · have hlt : ZN ≤ PN := by linarith
      have hx0 : 0 < ZN / PN := div_pos hZN_pos hPN_pos
      have hx1 : ZN / PN ≤ 1 := (div_le_one hPN_pos).mpr hlt
      have h1 := log_ge_half_sub_inv hx0 hx1
      have h2p : ((ZN / PN) ^ 2 - 1) / (2 * (ZN / PN)) = (ZN ^ 2 - PN ^ 2) / (2 * ZN * PN) := by
        field_simp [hZN_pos.ne', hPN_pos.ne']
      rw [h2p] at h1
      have hmul := mul_le_mul_of_nonneg_left h1 hM1.le
      have hdiv : 0 < A + M1 * ((ZN ^ 2 - PN ^ 2) / (2 * ZN * PN)) := by
        have hpos_d : 0 < 2 * ZN * PN := by positivity
        have heq : A + M1 * ((ZN ^ 2 - PN ^ 2) / (2 * ZN * PN)) =
            (A * (2 * ZN * PN) + M1 * (ZN ^ 2 - PN ^ 2)) / (2 * ZN * PN) := by
          field_simp [hpos_d.ne']
        rw [heq]; exact div_pos hhalf hpos_d
      linarith
  have hmul_sub : M1 * Real.log (ZN / PN) = M1 * Real.log ((ZN / D) / M1) - M1 * Real.log ψ := by
    rw [← hlog_eq, mul_sub]
  have hmul_m := mul_le_mul_of_nonneg_left hlog_mono hM1.le
  rw [mul_sub]
  linarith

/-- Global tilted average inequality at `r = q + 3` (`M₁R + M₂R = q * (q + 3)`). -/
private theorem tilted_global_avg_le_q3 {D : CH.Digraph} {V : Finset ℕ} {q b₁ b₂ : ℕ}
    {M₁R M₂R : ℝ} {ψ μ : ℕ → ℝ}
    (free : QFree D V q) (hbsum : b₁ + b₂ = q)
    (hppos : ∀ v ∈ V, 0 < (puncture D V v b₁).card)
    (hψpos : ∀ w ∈ V, 0 < ψ w)
    (hnn : ∀ v ∈ V, 0 ≤ μ v) (hsum : ∑ v ∈ V, μ v = 1)
    (hstat : ∀ w ∈ V, μ w = ∑ v ∈ V, μ v *
      (if w ∈ puncture D V v b₁ then ψ w / (∑ u ∈ puncture D V v b₁, ψ u) else 0))
    (hM1R_pos : 0 < M₁R) (hMsumR : M₁R + M₂R = ((q * (q + 3) : ℕ) : ℝ)) :
    let Z : ℕ → ℝ := fun v => ∑ u ∈ puncture D V v b₁, ψ u
    let L : ℕ → ℝ := fun v =>
      (((puncture D V v b₂).card : ℝ) - M₂R) + M₁R * (Real.log (Z v / M₁R) - Real.log (ψ v))
    ∑ v ∈ V, μ v * L v ≤ ((V.card : ℝ) - 1) - ((q * (q + 3) : ℕ) : ℝ) := by
  classical
  intro Z L
  have hZpos : ∀ v ∈ V, 0 < Z v := fun v hv => by
    obtain ⟨u0, hu0⟩ := card_pos.mp (hppos v hv)
    exact sum_pos' (fun u hu => (hψpos u (puncture_sub hv hu)).le)
      ⟨u0, hu0, hψpos u0 (puncture_sub hv hu0)⟩
  have hkl := tilted_ballWalk_log_rev_ge hppos hψpos hnn (fun w hw => (hstat w hw).symm)
  have hrev_le : ∀ w ∈ V, μ w * (M₁R * Real.log ((revPuncture D V w b₁).card : ℝ) -
        M₁R * Real.log M₁R) ≤
      μ w * (((V.card : ℝ) - 1 - ((puncture D V w b₂).card : ℝ)) - M₁R) := by
    intro w hw
    by_cases hμw : μ w = 0
    · rw [hμw, zero_mul, zero_mul]
    · have hμw_pos : 0 < μ w := lt_of_le_of_ne (hnn w hw) (Ne.symm hμw)
      have hrev_pos : 0 < (revPuncture D V w b₁).card := by
        by_contra h0
        have hemp : revPuncture D V w b₁ = ∅ := card_eq_zero.mp (by omega)
        have hst := hstat w hw
        have hst0 : ∑ v ∈ V, μ v * (if w ∈ puncture D V v b₁ then ψ w / Z v else 0) = 0 := by
          refine sum_eq_zero fun v hv => ?_
          split_ifs with hm
          · exfalso
            have : v ∈ revPuncture D V w b₁ := mem_filter.mpr ⟨hv, hm⟩
            rw [hemp] at this; exact notMem_empty v this
          · ring
        dsimp only [Z] at hst0; linarith
      have hrevR : (0 : ℝ) < ((revPuncture D V w b₁).card : ℝ) := Nat.cast_pos.mpr hrev_pos
      have hlog1 : Real.log (((revPuncture D V w b₁).card : ℝ) / M₁R) ≤
          ((revPuncture D V w b₁).card : ℝ) / M₁R - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hrevR hM1R_pos)
      rw [Real.log_div hrevR.ne' hM1R_pos.ne'] at hlog1
      have hmul1 : M₁R * (Real.log ((revPuncture D V w b₁).card : ℝ) - Real.log M₁R) ≤
          ((revPuncture D V w b₁).card : ℝ) - M₁R := by
        have := mul_le_mul_of_nonneg_left hlog1 hM1R_pos.le
        have hr : M₁R * (((revPuncture D V w b₁).card : ℝ) / M₁R - 1) =
            ((revPuncture D V w b₁).card : ℝ) - M₁R := by field_simp [hM1R_pos.ne']
        linarith only [this, hr]
      have hdisj_rp : Disjoint (revPuncture D V w b₁) (puncture D V w b₂) :=
        disjoint_left.mpr fun u h1 h2 => by
          obtain ⟨m1, hm1, hum1⟩ := mem_biUnion.mp (mem_filter.mp h1).2
          obtain ⟨m2, hm2, hum2⟩ := mem_biUnion.mp h2
          have hw1 := bfs_depth m1 w hum1
          have hw2 := bfs_depth m2 u hum2
          exact free u (m1 + m2) (by have := (mem_Icc.mp hm1).1; omega)
            (by have := (mem_Icc.mp hm1).2; have := (mem_Icc.mp hm2).2; omega)
            (hw1.append hw2)
      have hnot1 : w ∉ revPuncture D V w b₁ := fun hm => root_not_mem_puncture (mem_filter.mp hm).2
      have hnot2 : w ∉ puncture D V w b₂ := root_not_mem_puncture
      have hsubV : insert w (revPuncture D V w b₁ ∪ puncture D V w b₂) ⊆ V :=
        insert_subset hw (union_subset (filter_subset _ _) (fun _ hx => puncture_sub hw hx))
      have hcardV := card_le_card hsubV
      rw [card_insert_of_notMem (by simp [hnot1, hnot2]), card_union_of_disjoint hdisj_rp] at hcardV
      have hcardR : ((revPuncture D V w b₁).card : ℝ) + ((puncture D V w b₂).card : ℝ) + 1 ≤
          (V.card : ℝ) := by exact_mod_cast hcardV
      exact mul_le_mul_of_nonneg_left (by linarith only [hmul1, hcardR]) hμw_pos.le
  have hsum_rev := sum_le_sum hrev_le
  have hlhs_eq : ∑ v ∈ V, μ v * (M₁R * (Real.log (Z v / M₁R) - Real.log (ψ v))) =
      M₁R * (∑ v ∈ V, μ v * (Real.log (Z v) - Real.log (ψ v))) - M₁R * Real.log M₁R := by
    have h1 : ∀ v ∈ V, μ v * (M₁R * (Real.log (Z v / M₁R) - Real.log (ψ v))) =
        M₁R * (μ v * (Real.log (Z v) - Real.log (ψ v))) - μ v * (M₁R * Real.log M₁R) := by
      intro v hv; rw [Real.log_div (hZpos v hv).ne' hM1R_pos.ne']; ring
    rw [sum_congr rfl h1, sum_sub_distrib, ← mul_sum, ← sum_mul, hsum, one_mul]
  have hmid_eq : ∑ w ∈ V, μ w * (M₁R * Real.log ((revPuncture D V w b₁).card : ℝ) -
        M₁R * Real.log M₁R) =
      M₁R * (∑ w ∈ V, μ w * Real.log ((revPuncture D V w b₁).card : ℝ)) - M₁R * Real.log M₁R := by
    have h1 : ∀ w ∈ V, μ w * (M₁R * Real.log ((revPuncture D V w b₁).card : ℝ) -
          M₁R * Real.log M₁R) =
        M₁R * (μ w * Real.log ((revPuncture D V w b₁).card : ℝ)) -
          μ w * (M₁R * Real.log M₁R) := fun _ _ => by ring
    rw [sum_congr rfl h1, sum_sub_distrib, ← mul_sum, ← sum_mul, hsum, one_mul]
  have hkl_mul := mul_le_mul_of_nonneg_left hkl hM1R_pos.le
  have hsum_L : ∑ v ∈ V, μ v * L v =
      (∑ v ∈ V, μ v * ((puncture D V v b₂).card : ℝ)) - M₂R +
        ∑ v ∈ V, μ v * (M₁R * (Real.log (Z v / M₁R) - Real.log (ψ v))) := by
    have h1 : ∀ v ∈ V, μ v * L v =
        μ v * ((puncture D V v b₂).card : ℝ) - μ v * M₂R +
          μ v * (M₁R * (Real.log (Z v / M₁R) - Real.log (ψ v))) := fun _ _ => by
      dsimp only [L]; ring
    rw [sum_congr rfl h1, sum_add_distrib, sum_sub_distrib, ← sum_mul, hsum, one_mul]
  have hrhs_eq : ∑ w ∈ V, μ w * (((V.card : ℝ) - 1 - ((puncture D V w b₂).card : ℝ)) - M₁R) =
      ((V.card : ℝ) - 1 - M₁R) - ∑ w ∈ V, μ w * ((puncture D V w b₂).card : ℝ) := by
    have h1 : ∀ w ∈ V, μ w * (((V.card : ℝ) - 1 - ((puncture D V w b₂).card : ℝ)) - M₁R) =
        μ w * ((V.card : ℝ) - 1 - M₁R) - μ w * ((puncture D V w b₂).card : ℝ) := fun _ _ => by ring
    rw [sum_congr rfl h1, sum_sub_distrib, ← sum_mul, hsum, one_mul]
  linarith only [hsum_L, hlhs_eq, hmid_eq, hkl_mul, hsum_rev, hrhs_eq, hMsumR]

/-- Wide-Fan Bypass reduction: `D ≤ (2 * b - 2) * (2 * b - 9) * (40 * b - 11)` for ALL `38 ≤ b`
(i.e. `1 ≤ (q - 3) * α * ε`), reducing Bypass B directly to Bypass A (`ExcessBOnly`)! -/
private theorem wideFan_tilt_ge_one {b : ℝ} (hb : 38 ≤ b) :
    40 * b ^ 2 * (2 * b + 3) ≤ (2 * b - 2) * (2 * b - 9) * (40 * b - 11) := by
  set v : ℝ := b - 38
  have hv : 0 ≤ v := by dsimp only [v]; linarith
  have hb_eq : b = v + 38 := by dsimp only [v]; ring
  have hid : (2 * b - 2) * (2 * b - 9) * (40 * b - 11) - 40 * b ^ 2 * (2 * b + 3) =
      2 * (40 * v ^ 3 + 4038 * v ^ 2 + 134089 * v + 1459291) := by rw [hb_eq]; ring
  have hpos : 0 ≤ (2 * b - 2) * (2 * b - 9) * (40 * b - 11) - 40 * b ^ 2 * (2 * b + 3) := by
    rw [hid]; positivity
  linarith

/-- Quadratic Bernstein positivity helper (ZERO `nlinarith`!). -/
private theorem bernstein_quad_pos {c00 c01 c11 t0 t1 : ℝ}
    (h00 : 0 < c00) (h01 : 0 ≤ c01) (h11 : 0 < c11)
    (ht0 : 0 ≤ t0) (ht1 : 0 ≤ t1) (hsum : 0 < t0 + t1) :
    0 < c00 * t0 ^ 2 + c01 * t0 * t1 + c11 * t1 ^ 2 := by
  have hmid : 0 ≤ c01 * t0 * t1 := by positivity
  rcases lt_or_eq_of_le ht0 with ht0p | ht0z
  · have h1 : 0 < c00 * t0 ^ 2 := mul_pos h00 (sq_pos_of_pos ht0p)
    have h2 : 0 ≤ c11 * t1 ^ 2 := mul_nonneg h11.le (sq_nonneg t1)
    linarith
  · have ht1p : 0 < t1 := by linarith
    have h1 : 0 ≤ c00 * t0 ^ 2 := mul_nonneg h00.le (sq_nonneg t0)
    have h2 : 0 < c11 * t1 ^ 2 := mul_pos h11 (sq_pos_of_pos ht1p)
    linarith

/-- Universal strict positivity of scaled `Z_lb` across ALL 3 vertex classes (`38 ≤ b`, ZERO `nlinarith`!). -/
private theorem zlb_universal_pos {b c db own miss : ℝ}
    (hb : 38 ≤ b) (hc0 : 0 ≤ c) (hc1 : c ≤ b)
    (hdb : 0 ≤ db) (hown : 0 ≤ own) (hmiss : miss ≤ b + 5) :
    0 < (40 * b ^ 2 * (2 * b + 3)) * (2 * b * (b + 2) + db - c) +
      (2 * b * (40 * b - 11)) * (own + (2 * b + 2) * c - miss) -
      9 * (40 * b - 11) * (b + 1) := by
  set v : ℝ := b - 38
  have hv : 0 ≤ v := by dsimp only [v]; linarith
  have hb_eq : b = v + 38 := by dsimp only [v]; ring
  have hD_nn : 0 ≤ 40 * b ^ 2 * (2 * b + 3) := by positivity
  have h2b_nn : 0 ≤ 2 * b * (40 * b - 11) := mul_nonneg (by linarith) (by linarith)
  have h1 : (40 * b ^ 2 * (2 * b + 3)) * (2 * b * (b + 2) - b) ≤
      (40 * b ^ 2 * (2 * b + 3)) * (2 * b * (b + 2) + db - c) :=
    mul_le_mul_of_nonneg_left (by linarith) hD_nn
  have h2c : 0 ≤ (2 * b + 2) * c := mul_nonneg (by linarith) hc0
  have h2 : (2 * b * (40 * b - 11)) * (-(b + 5)) ≤
      (2 * b * (40 * b - 11)) * (own + (2 * b + 2) * c - miss) :=
    mul_le_mul_of_nonneg_left (by linarith) h2b_nn
  have hbase : 0 < (40 * b ^ 2 * (2 * b + 3)) * (2 * b * (b + 2) - b) +
      (2 * b * (40 * b - 11)) * (-(b + 5)) - 9 * (40 * b - 11) * (b + 1) := by
    have hid : (40 * b ^ 2 * (2 * b + 3)) * (2 * b * (b + 2) - b) +
        (2 * b * (40 * b - 11)) * (-(b + 5)) - 9 * (40 * b - 11) * (b + 1) =
        160 * v ^ 5 + 30880 * v ^ 4 + 2383640 * v ^ 3 + 91985102 * v ^ 2 +
          1774619761 * v + 13692785009 := by rw [hb_eq]; ring
    rw [hid]; positivity
  linarith

/-! ### 2. Exact Bernstein-Positive Polynomial Certificates (`38 ≤ b`, All 36 Pieces) -/

private theorem cert_nonfan_exc {b c : ℝ} (hb : 38 ≤ b) (hc0 : 0 ≤ c) (hc1 : c ≤ b - 1) :
    let M1 : ℝ := 2 * b * (b + 2)
    let D : ℝ := 40 * b ^ 2 * (2 * b + 3)
    let ZN : ℝ := D * (M1 + (0 + 1) - c) + (2 * b * (40 * b - 11)) * (0 + (2 * b + 2) * c - 0)
    let PN : ℝ := (2 * b * (b + 2)) * (40 * b ^ 2 * (2 * b + 3))
    let A : ℝ := 0 - c + 1
    0 < A * (ZN + PN) + 2 * M1 * (ZN - PN) ∧ 0 < A * (2 * ZN * PN) + M1 * (ZN ^ 2 - PN ^ 2) := by
  intro M1 D ZN PN A
  set v : ℝ := b - 38
  have hv : 0 ≤ v := by dsimp only [v]; linarith
  have hb_eq : b = v + 38 := by dsimp only [v]; ring
  set t0 : ℝ := (b - 1) - c
  set t1 : ℝ := c
  have ht0 : 0 ≤ t0 := by dsimp only [t0]; linarith
  have ht1 : 0 ≤ t1 := by dsimp only [t1]; linarith
  have hsum : 0 < t0 + t1 := by dsimp only [t0, t1]; linarith
  constructor
  · have hsc : (0 : ℝ) < (b - 1) ^ 2 := sq_pos_of_pos (by linarith)
    have hid : ((b - 1) ^ 2) * (A * (ZN + PN) + 2 * M1 * (ZN - PN)) =
        (640 * v ^ 5 + 123840 * v ^ 4 + 9584080 * v ^ 3 + 370816280 * v ^ 2 + 7172761440 * v + 55491129440) * t0 ^ 2 + (784 * v ^ 5 + 152768 * v ^ 4 + 11904468 * v ^ 3 + 463724552 * v ^ 2 + 9029920284 * v + 70319001064) * t0 * t1 + (64 * v ^ 5 + 13892 * v ^ 4 + 1190072 * v ^ 3 + 50426468 * v ^ 2 + 1058903528 * v + 8828486496) * t1 ^ 2 := by
      dsimp only [A, ZN, PN, D, M1, t0, t1]; rw [hb_eq]; ring
    exact pos_of_mul_pos_right (by
      rw [hid]; exact bernstein_quad_pos (by positivity) (by positivity) (by positivity) ht0 ht1 hsum) hsc.le
  · have hsc : (0 : ℝ) < (b - 1) ^ 2 := sq_pos_of_pos (by linarith)
    have hid : ((b - 1) ^ 2) * (A * (2 * ZN * PN) + M1 * (ZN ^ 2 - PN ^ 2)) =
        (102400 * v ^ 10 + 39628800 * v ^ 9 + 6901004800 * v ^ 8 + 712111398400 * v ^ 7 + 48220409737600 * v ^ 6 + 2238902292947200 * v ^ 5 + 72186342301926400 * v ^ 4 + 1595865650544486400 * v ^ 3 + 23151822658176563200 * v ^ 2 + 199025431802228428800 * v + 769879653281861632000) * t0 ^ 2 + (125440 * v ^ 10 + 48741120 * v ^ 9 + 8521725440 * v ^ 8 + 882828125440 * v ^ 7 + 60014304627200 * v ^ 6 + 2797290531452160 * v ^ 5 + 90535553620029440 * v ^ 4 + 2009118362860308480 * v ^ 3 + 29256547268094115840 * v ^ 2 + 252440480222740336640 * v + 980098858818988441600) * t0 * t1 + (10240 * v ^ 10 + 4209920 * v ^ 9 + 775884192 * v ^ 8 + 84449527872 * v ^ 7 + 6013715270464 * v ^ 6 + 292845914295680 * v ^ 5 + 9878544913504032 * v ^ 4 + 227985394066131264 * v ^ 3 + 3445813066358796160 * v ^ 2 + 30804036020937787136 * v + 123701744319884605440) * t1 ^ 2 := by
      dsimp only [A, ZN, PN, D, M1, t0, t1]; rw [hb_eq]; ring
    exact pos_of_mul_pos_right (by
      rw [hid]; exact bernstein_quad_pos (by positivity) (by positivity) (by positivity) ht0 ht1 hsum) hsc.le

private theorem cert_nonfan_exc_pt {b : ℝ} (hb : 38 ≤ b) :
    let M1 : ℝ := 2 * b * (b + 2)
    let D : ℝ := 40 * b ^ 2 * (2 * b + 3)
    let ZN : ℝ := D * (M1 + (0 + 1) - (b - 1)) + (2 * b * (40 * b - 11)) * (0 + (2 * b + 2) * b - 0)
    let PN : ℝ := (2 * b * (b + 2)) * (40 * b ^ 2 * (2 * b + 3))
    let A : ℝ := 0 - b + 1
    0 < A * (ZN + PN) + 2 * M1 * (ZN - PN) ∧ 0 < A * (2 * ZN * PN) + M1 * (ZN ^ 2 - PN ^ 2) := by
  intro M1 D ZN PN A
  set v : ℝ := b - 38
  have hv : 0 ≤ v := by dsimp only [v]; linarith
  have hb_eq : b = v + 38 := by dsimp only [v]; ring
  constructor
  · have hid : A * (ZN + PN) + 2 * M1 * (ZN - PN) = 384 * v ^ 5 + 75076 * v ^ 4 + 5869080 * v ^ 3 + 229325332 * v ^ 2 + 4478690640 * v + 34975256848 := by
      dsimp only [A, ZN, PN, D, M1]; rw [hb_eq]; ring
    rw [hid]; positivity
  · have hid : A * (2 * ZN * PN) + M1 * (ZN ^ 2 - PN ^ 2) = 61440 * v ^ 10 + 23919360 * v ^ 9 + 4189941152 * v ^ 8 + 434881139456 * v ^ 7 + 29617687668512 * v ^ 6 + 1383006016052160 * v ^ 5 + 44841917137501440 * v ^ 4 + 996868020618886656 * v ^ 3 + 14541565848772131328 * v ^ 2 + 125687504800616467456 * v + 488806803274180157440 := by
      dsimp only [A, ZN, PN, D, M1]; rw [hb_eq]; ring
    rw [hid]; positivity

private theorem cert_nonfan_I1 {b c : ℝ} (hb : 38 ≤ b) (hc0 : 0 ≤ c) (hc1 : 2 * c ≤ b + 1) :
    let M1 : ℝ := 2 * b * (b + 2)
    let D : ℝ := 40 * b ^ 2 * (2 * b + 3)
    let ZN : ℝ := D * (M1 + 0 - c) + (2 * b * (40 * b - 11)) * (0 + (2 * b + 2) * c - 0)
    let PN : ℝ := (2 * b * (b + 2)) * (40 * b ^ 2 * (2 * b + 3))
    let A : ℝ := 0 - c + 1
    0 < A * (ZN + PN) + 2 * M1 * (ZN - PN) ∧ 0 < A * (2 * ZN * PN) + M1 * (ZN ^ 2 - PN ^ 2) := by
  intro M1 D ZN PN A
  set v : ℝ := b - 38
  have hv : 0 ≤ v := by dsimp only [v]; linarith
  have hb_eq : b = v + 38 := by dsimp only [v]; ring
  set t0 : ℝ := (b + 1) - 2 * c
  set t1 : ℝ := 2 * c
  have ht0 : 0 ≤ t0 := by dsimp only [t0]; linarith
  have ht1 : 0 ≤ t1 := by dsimp only [t1]; linarith
  have hsum : 0 < t0 + t1 := by dsimp only [t0, t1]; linarith
  constructor
  · have hsc : (0 : ℝ) < 4 * (b + 1) ^ 2 := by positivity
    have hid : (4 * (b + 1) ^ 2) * (A * (ZN + PN) + 2 * M1 * (ZN - PN)) =
        (1280 * v ^ 5 + 247680 * v ^ 4 + 19168000 * v ^ 3 + 741614080 * v ^ 2 + 14344811520 * v + 110973132800) * t0 ^ 2 + (1568 * v ^ 5 + 303712 * v ^ 4 + 23527096 * v ^ 3 + 911120336 * v ^ 2 + 17639438792 * v + 136579639216) * t0 * t1 + (208 * v ^ 5 + 40676 * v ^ 4 + 3180156 * v ^ 3 + 124253972 * v ^ 2 + 2426218484 * v + 18941009864) * t1 ^ 2 := by
      dsimp only [A, ZN, PN, D, M1, t0, t1]; rw [hb_eq]; ring
    exact pos_of_mul_pos_right (by
      rw [hid]; exact bernstein_quad_pos (by positivity) (by positivity) (by positivity) ht0 ht1 hsum) hsc.le
  · have hsc : (0 : ℝ) < 4 * (b + 1) ^ 2 := by positivity
    have hid : (4 * (b + 1) ^ 2) * (A * (2 * ZN * PN) + M1 * (ZN ^ 2 - PN ^ 2)) =
        (204800 * v ^ 10 + 79257600 * v ^ 9 + 13801932800 * v ^ 8 + 1424199065600 * v ^ 7 + 96437611520000 * v ^ 6 + 4477556803174400 * v ^ 5 + 144360723643596800 * v ^ 4 + 3191361801922150400 * v ^ 3 + 46296511639588044800 * v ^ 2 + 397972168449982464000 * v + 1539379525430804480000) * t0 ^ 2 + (250880 * v ^ 10 + 97164800 * v ^ 9 + 16933056000 * v ^ 8 + 1748594026240 * v ^ 7 + 118490379568640 * v ^ 6 + 5505434774854400 * v ^ 5 + 177627003655557120 * v ^ 4 + 3929533367176099840 * v ^ 3 + 57044504329313075200 * v ^ 2 + 490698216205206958080 * v + 1899325414254240563200) * t0 * t1 + (33280 * v ^ 10 + 12953600 * v ^ 9 + 2268520352 * v ^ 8 + 235388057280 * v ^ 7 + 16026164804544 * v ^ 6 + 748088318006528 * v ^ 5 + 24246513331335968 * v ^ 4 + 538797162568406336 * v ^ 3 + 7856113105800226688 * v ^ 2 + 67870990387231620864 * v + 263822398311072757760) * t1 ^ 2 := by
      dsimp only [A, ZN, PN, D, M1, t0, t1]; rw [hb_eq]; ring
    exact pos_of_mul_pos_right (by
      rw [hid]; exact bernstein_quad_pos (by positivity) (by positivity) (by positivity) ht0 ht1 hsum) hsc.le

private theorem cert_nonfan_I2 {b c : ℝ} (hb : 38 ≤ b) (hc0 : b + 1 ≤ 2 * c) (hc1 : 3 * c ≤ 2 * b + 2) :
    let M1 : ℝ := 2 * b * (b + 2)
    let D : ℝ := 40 * b ^ 2 * (2 * b + 3)
    let ZN : ℝ := D * (M1 + 0 - c) + (2 * b * (40 * b - 11)) * (0 + (2 * b + 3) * c - (b + 1 - c) - 0) - 9 * (40 * b - 11) * (2 * c - b - 1)
    let PN : ℝ := (2 * b * (b + 2)) * (40 * b ^ 2 * (2 * b + 3))
    let A : ℝ := 0 - c + 1
    0 < A * (ZN + PN) + 2 * M1 * (ZN - PN) ∧ 0 < A * (2 * ZN * PN) + M1 * (ZN ^ 2 - PN ^ 2) := by
  intro M1 D ZN PN A
  set v : ℝ := b - 38
  have hv : 0 ≤ v := by dsimp only [v]; linarith
  have hb_eq : b = v + 38 := by dsimp only [v]; ring
  set t0 : ℝ := 4 * (b + 1) - 6 * c
  set t1 : ℝ := 6 * c - 3 * (b + 1)
  have ht0 : 0 ≤ t0 := by dsimp only [t0]; linarith
  have ht1 : 0 ≤ t1 := by dsimp only [t1]; linarith
  have hsum : 0 < t0 + t1 := by dsimp only [t0, t1]; linarith
  constructor
  · have hsc : (0 : ℝ) < 36 * (b + 1) ^ 2 := by positivity
    have hid : (36 * (b + 1) ^ 2) * (A * (ZN + PN) + 2 * M1 * (ZN - PN)) =
        (1872 * v ^ 5 + 366084 * v ^ 4 + 28621404 * v ^ 3 + 1118285748 * v ^ 2 + 21835966356 * v + 170469088776) * t0 ^ 2 + (4128 * v ^ 5 + 787392 * v ^ 4 + 60042780 * v ^ 3 + 2287991670 * v ^ 2 + 43567938636 * v + 331652489634) * t0 * t1 + (2176 * v ^ 5 + 405792 * v ^ 4 + 30218560 * v ^ 3 + 1123119184 * v ^ 2 + 20830458108 * v + 154210348980) * t1 ^ 2 := by
      dsimp only [A, ZN, PN, D, M1, t0, t1]; rw [hb_eq]; ring
    exact pos_of_mul_pos_right (by
      rw [hid]; exact bernstein_quad_pos (by positivity) (by positivity) (by positivity) ht0 ht1 hsum) hsc.le
  · have hsc : (0 : ℝ) < 36 * (b + 1) ^ 2 := by positivity
    have hid : (36 * (b + 1) ^ 2) * (A * (2 * ZN * PN) + M1 * (ZN ^ 2 - PN ^ 2)) =
        (299520 * v ^ 10 + 116582400 * v ^ 9 + 20416683168 * v ^ 8 + 2118492515520 * v ^ 7 + 144235483240896 * v ^ 6 + 6732794862058752 * v ^ 5 + 218218619982023712 * v ^ 4 + 4849174463115657024 * v ^ 3 + 70705017952202040192 * v ^ 2 + 610838913485084587776 * v + 2374401584799654819840) * t0 ^ 2 + (660480 * v ^ 10 + 253923840 * v ^ 9 + 43922780928 * v ^ 8 + 4501548242112 * v ^ 7 + 302713836768864 * v ^ 6 + 13956426821162976 * v ^ 5 + 446767478349213600 * v ^ 4 + 9805264020042176736 * v ^ 3 + 141199436921224590336 * v ^ 2 + 1204727525695067303808 * v + 4624688990426921118720) * t0 * t1 + (348160 * v ^ 10 + 132387840 * v ^ 9 + 22643466752 * v ^ 8 + 2294040011776 * v ^ 7 + 152450545638560 * v ^ 6 + 6943748317876576 * v ^ 5 + 219524514315230248 * v ^ 4 + 4756572655382488960 * v ^ 3 + 67599770091353863272 * v ^ 2 + 569002837606363503216 * v + 2154015021430479853440) * t1 ^ 2 := by
      dsimp only [A, ZN, PN, D, M1, t0, t1]; rw [hb_eq]; ring
    exact pos_of_mul_pos_right (by
      rw [hid]; exact bernstein_quad_pos (by positivity) (by positivity) (by positivity) ht0 ht1 hsum) hsc.le

private theorem cert_nonfan_I3 {b c : ℝ} (hb : 38 ≤ b) (hc0 : 2 * b + 2 ≤ 3 * c) (hc1 : c ≤ b - 1) :
    let M1 : ℝ := 2 * b * (b + 2)
    let D : ℝ := 40 * b ^ 2 * (2 * b + 3)
    let ZN : ℝ := D * (M1 + 0 - c) + (2 * b * (40 * b - 11)) * (0 + (2 * b + 3) * c - (b + 1 - c) - 0) - 9 * (40 * b - 11) * (b + 1 - c)
    let PN : ℝ := (2 * b * (b + 2)) * (40 * b ^ 2 * (2 * b + 3))
    let A : ℝ := 0 - c + 1
    0 < A * (ZN + PN) + 2 * M1 * (ZN - PN) ∧ 0 < A * (2 * ZN * PN) + M1 * (ZN ^ 2 - PN ^ 2) := by
  intro M1 D ZN PN A
  set v : ℝ := b - 38
  have hv : 0 ≤ v := by dsimp only [v]; linarith
  have hb_eq : b = v + 38 := by dsimp only [v]; ring
  set t0 : ℝ := 3 * (b - 1) - 3 * c
  set t1 : ℝ := 3 * c - (2 * b + 2)
  have ht0 : 0 ≤ t0 := by dsimp only [t0]; linarith
  have ht1 : 0 ≤ t1 := by dsimp only [t1]; linarith
  have hsum : 0 < t0 + t1 := by dsimp only [t0, t1]; linarith
  constructor
  · have hsc : (0 : ℝ) < 9 * (b - 5) ^ 2 := mul_pos (by norm_num) (sq_pos_of_pos (by linarith))
    have hid : (9 * (b - 5) ^ 2) * (A * (ZN + PN) + 2 * M1 * (ZN - PN)) =
        (544 * v ^ 5 + 101448 * v ^ 4 + 7554640 * v ^ 3 + 280779796 * v ^ 2 + 5207614527 * v + 38552587245) * t0 ^ 2 + (1200 * v ^ 5 + 227280 * v ^ 4 + 17185398 * v ^ 3 + 648402423 * v ^ 2 + 12205867743 * v + 91699527186) * t0 * t1 + (576 * v ^ 5 + 111276 * v ^ 4 + 8572734 * v ^ 3 + 329222394 * v ^ 2 + 6302374758 * v + 48110030712) * t1 ^ 2 := by
      dsimp only [A, ZN, PN, D, M1, t0, t1]; rw [hb_eq]; ring
    exact pos_of_mul_pos_right (by
      rw [hid]; exact bernstein_quad_pos (by positivity) (by positivity) (by positivity) ht0 ht1 hsum) hsc.le
  · have hsc : (0 : ℝ) < 9 * (b - 5) ^ 2 := mul_pos (by norm_num) (sq_pos_of_pos (by linarith))
    have hid : (9 * (b - 5) ^ 2) * (A * (2 * ZN * PN) + M1 * (ZN ^ 2 - PN ^ 2)) =
        (87040 * v ^ 10 + 33096960 * v ^ 9 + 5660866688 * v ^ 8 + 573510002944 * v ^ 7 + 38112636409640 * v ^ 6 + 1735937079469144 * v ^ 5 + 54881128578807562 * v ^ 4 + 1189143163845622240 * v ^ 3 + 16899942522838465818 * v ^ 2 + 142250709401590875804 * v + 538503755357619963360) * t0 ^ 2 + (192000 * v ^ 10 + 73585920 * v ^ 9 + 12685085184 * v ^ 8 + 1295199160800 * v ^ 7 + 86742643028064 * v ^ 6 + 3981535280230104 * v ^ 5 + 126846732389806944 * v ^ 4 + 2769611067540474336 * v ^ 3 + 39663322814690209752 * v ^ 2 + 336411308375618248656 * v + 1283253824907080807040) * t0 * t1 + (92160 * v ^ 10 + 35688960 * v ^ 9 + 6214579488 * v ^ 8 + 640798124256 * v ^ 7 + 43328768989608 * v ^ 6 + 2007480364653888 * v ^ 5 + 64541662519594680 * v ^ 4 + 1421830153051972992 * v ^ 3 + 20539917946293046632 * v ^ 2 + 175702509654914989296 * v + 675832610601618848640) * t1 ^ 2 := by
      dsimp only [A, ZN, PN, D, M1, t0, t1]; rw [hb_eq]; ring
    exact pos_of_mul_pos_right (by
      rw [hid]; exact bernstein_quad_pos (by positivity) (by positivity) (by positivity) ht0 ht1 hsum) hsc.le

private theorem cert_nonfan_pt {b : ℝ} (hb : 38 ≤ b) :
    let M1 : ℝ := 2 * b * (b + 2)
    let D : ℝ := 40 * b ^ 2 * (2 * b + 3)
    let ZN : ℝ := D * (M1 + 0 - (b - 1)) + (2 * b * (40 * b - 11)) * (0 + (2 * b + 3) * b - 1 - 0) - 9 * (40 * b - 11)
    let PN : ℝ := (2 * b * (b + 2)) * (40 * b ^ 2 * (2 * b + 3))
    let A : ℝ := 0 - b + 1
    0 < A * (ZN + PN) + 2 * M1 * (ZN - PN) ∧ 0 < A * (2 * ZN * PN) + M1 * (ZN ^ 2 - PN ^ 2) := by
  intro M1 D ZN PN A
  set v : ℝ := b - 38
  have hv : 0 ≤ v := by dsimp only [v]; linarith
  have hb_eq : b = v + 38 := by dsimp only [v]; ring
  constructor
  · have hid : A * (ZN + PN) + 2 * M1 * (ZN - PN) = 384 * v ^ 5 + 74188 * v ^ 4 + 5731198 * v ^ 3 + 221298224 * v ^ 2 + 4271030267 * v + 32961046389 := by
      dsimp only [A, ZN, PN, D, M1]; rw [hb_eq]; ring
    rw [hid]; positivity
  · have hid : A * (2 * ZN * PN) + M1 * (ZN ^ 2 - PN ^ 2) = 61440 * v ^ 10 + 23777280 * v ^ 9 + 4140352032 * v ^ 8 + 427189283488 * v ^ 7 + 28921756112936 * v ^ 6 + 1342530697026288 * v ^ 5 + 43272650629255088 * v ^ 4 + 956309150694524168 * v ^ 3 + 13867715476346318706 * v ^ 2 + 119157222657788740764 * v + 460681838298716372960 := by
      dsimp only [A, ZN, PN, D, M1]; rw [hb_eq]; ring
    rw [hid]; positivity

private theorem cert_full_exc {b c : ℝ} (hb : 38 ≤ b) (hc0 : 0 ≤ c) (hc1 : c ≤ b - 1) :
    let M1 : ℝ := 2 * b * (b + 2)
    let D : ℝ := 40 * b ^ 2 * (2 * b + 3)
    let ZN : ℝ := D * (M1 + ((b - 1) + 1) - c) + (2 * b * (40 * b - 11)) * (b + (2 * b + 2) * c - 0)
    let PN : ℝ := (2 * b * (b + 2)) * (40 * b ^ 2 * (2 * b + 3) + 2 * b * (40 * b - 11))
    let A : ℝ := b - c + 1
    0 < A * (ZN + PN) + 2 * M1 * (ZN - PN) ∧ 0 < A * (2 * ZN * PN) + M1 * (ZN ^ 2 - PN ^ 2) := by
  intro M1 D ZN PN A
  set v : ℝ := b - 38
  have hv : 0 ≤ v := by dsimp only [v]; linarith
  have hb_eq : b = v + 38 := by dsimp only [v]; ring
  set t0 : ℝ := (b - 1) - c
  set t1 : ℝ := c
  have ht0 : 0 ≤ t0 := by dsimp only [t0]; linarith
  have ht1 : 0 ≤ t1 := by dsimp only [t1]; linarith
  have hsum : 0 < t0 + t1 := by dsimp only [t0, t1]; linarith
  constructor
  · have hsc : (0 : ℝ) < (b - 1) ^ 2 := sq_pos_of_pos (by linarith)
    have hid : ((b - 1) ^ 2) * (A * (ZN + PN) + 2 * M1 * (ZN - PN)) =
        (736 * v ^ 5 + 142292 * v ^ 4 + 11002398 * v ^ 3 + 425313294 * v ^ 2 + 8219508224 * v + 63531410968) * t0 ^ 2 + (816 * v ^ 5 + 159032 * v ^ 4 + 12394810 * v ^ 3 + 482910638 * v ^ 2 + 9405152348 * v + 73253391008) * t0 * t1 + (1704 * v ^ 4 + 262096 * v ^ 3 + 15115540 * v ^ 2 + 387388808 * v + 3722594912) * t1 ^ 2 := by
      dsimp only [A, ZN, PN, D, M1, t0, t1]; rw [hb_eq]; ring
    exact pos_of_mul_pos_right (by
      rw [hid]; exact bernstein_quad_pos (by positivity) (by positivity) (by positivity) ht0 ht1 hsum) hsc.le
  · have hsc : (0 : ℝ) < (b - 1) ^ 2 := sq_pos_of_pos (by linarith)
    have hid : ((b - 1) ^ 2) * (A * (2 * ZN * PN) + M1 * (ZN ^ 2 - PN ^ 2)) =
        (117760 * v ^ 10 + 45638400 * v ^ 9 + 7958771168 * v ^ 8 + 822410015360 * v ^ 7 + 55766154047704 * v ^ 6 + 2592787231694496 * v ^ 5 + 83708840872642112 * v ^ 4 + 1853061373488511488 * v ^ 3 + 26918353904464605568 * v ^ 2 + 231704459387521443328 * v + 897436765756823736320) * t0 ^ 2 + (130560 * v ^ 10 + 50839040 * v ^ 9 + 8907318336 * v ^ 8 + 924704858304 * v ^ 7 + 62991119269376 * v ^ 6 + 2942048281474224 * v ^ 5 + 95413370658967776 * v ^ 4 + 2121601018056383296 * v ^ 3 + 30955634587468851840 * v ^ 2 + 267623650830805859328 * v + 1041057471407297413120) * t0 * t1 + (272640 * v ^ 9 + 94963840 * v ^ 8 + 14699473184 * v ^ 7 + 1327149248392 * v ^ 6 + 77021203750320 * v ^ 5 + 2979668929749408 * v ^ 4 + 76841044500412992 * v ^ 3 + 1273773283001570048 * v ^ 2 + 12315932959081541632 * v + 52920000850392596480) * t1 ^ 2 := by
      dsimp only [A, ZN, PN, D, M1, t0, t1]; rw [hb_eq]; ring
    exact pos_of_mul_pos_right (by
      rw [hid]; exact bernstein_quad_pos (by positivity) (by positivity) (by positivity) ht0 ht1 hsum) hsc.le

private theorem cert_full_exc_pt {b : ℝ} (hb : 38 ≤ b) :
    let M1 : ℝ := 2 * b * (b + 2)
    let D : ℝ := 40 * b ^ 2 * (2 * b + 3)
    let ZN : ℝ := D * (M1 + ((b - 1) + 1) - (b - 1)) + (2 * b * (40 * b - 11)) * (b + (2 * b + 2) * b - 0)
    let PN : ℝ := (2 * b * (b + 2)) * (40 * b ^ 2 * (2 * b + 3) + 2 * b * (40 * b - 11))
    let A : ℝ := b - b + 1
    0 < A * (ZN + PN) + 2 * M1 * (ZN - PN) ∧ 0 < A * (2 * ZN * PN) + M1 * (ZN ^ 2 - PN ^ 2) := by
  intro M1 D ZN PN A
  set v : ℝ := b - 38
  have hv : 0 ≤ v := by dsimp only [v]; linarith
  have hb_eq : b = v + 38 := by dsimp only [v]; ring
  constructor
  · have hid : A * (ZN + PN) + 2 * M1 * (ZN - PN) = 320 * v ^ 5 + 62808 * v ^ 4 + 4928664 * v ^ 3 + 193289550 * v ^ 2 + 3788418056 * v + 29687458808 := by
      dsimp only [A, ZN, PN, D, M1]; rw [hb_eq]; ring
    rw [hid]; positivity
  · have hid : A * (2 * ZN * PN) + M1 * (ZN ^ 2 - PN ^ 2) = 51200 * v ^ 10 + 20007680 * v ^ 9 + 3517761920 * v ^ 8 + 366457368288 * v ^ 7 + 25048488711080 * v ^ 6 + 1173856953446368 * v ^ 5 + 38196128946401216 * v ^ 4 + 852119230381760512 * v ^ 3 + 12473403229327337088 * v ^ 2 + 108183406163351187968 * v + 422167048894191185920 := by
      dsimp only [A, ZN, PN, D, M1]; rw [hb_eq]; ring
    rw [hid]; positivity

private theorem cert_full_I1 {b c : ℝ} (hb : 38 ≤ b) (hc0 : 0 ≤ c) (hc1 : 2 * c ≤ b + 1) :
    let M1 : ℝ := 2 * b * (b + 2)
    let D : ℝ := 40 * b ^ 2 * (2 * b + 3)
    let ZN : ℝ := D * (M1 + (b - 1) - c) + (2 * b * (40 * b - 11)) * (b + (2 * b + 2) * c - 0)
    let PN : ℝ := (2 * b * (b + 2)) * (40 * b ^ 2 * (2 * b + 3) + 2 * b * (40 * b - 11))
    let A : ℝ := b - c + 1
    0 < A * (ZN + PN) + 2 * M1 * (ZN - PN) ∧ 0 < A * (2 * ZN * PN) + M1 * (ZN ^ 2 - PN ^ 2) := by
  intro M1 D ZN PN A
  set v : ℝ := b - 38
  have hv : 0 ≤ v := by dsimp only [v]; linarith
  have hb_eq : b = v + 38 := by dsimp only [v]; ring
  set t0 : ℝ := (b + 1) - 2 * c
  set t1 : ℝ := 2 * c
  have ht0 : 0 ≤ t0 := by dsimp only [t0]; linarith
  have ht1 : 0 ≤ t1 := by dsimp only [t1]; linarith
  have hsum : 0 < t0 + t1 := by dsimp only [t0, t1]; linarith
  constructor
  · have hsc : (0 : ℝ) < 4 * (b + 1) ^ 2 := by positivity
    have hid : (4 * (b + 1) ^ 2) * (A * (ZN + PN) + 2 * M1 * (ZN - PN)) =
        (1664 * v ^ 5 + 321168 * v ^ 4 + 24792152 * v ^ 3 + 956774936 * v ^ 2 + 18459483136 * v + 142440676832) * t0 ^ 2 + (2016 * v ^ 5 + 388768 * v ^ 4 + 29983932 * v ^ 3 + 1156099548 * v ^ 2 + 22284912040 * v + 171801173152) * t0 * t1 + (272 * v ^ 5 + 52244 * v ^ 4 + 4012840 * v ^ 3 + 154072328 * v ^ 2 + 2957020116 * v + 22694999768) * t1 ^ 2 := by
      dsimp only [A, ZN, PN, D, M1, t0, t1]; rw [hb_eq]; ring
    exact pos_of_mul_pos_right (by
      rw [hid]; exact bernstein_quad_pos (by positivity) (by positivity) (by positivity) ht0 ht1 hsum) hsc.le
  · have hsc : (0 : ℝ) < 4 * (b + 1) ^ 2 := by positivity
    have hid : (4 * (b + 1) ^ 2) * (A * (2 * ZN * PN) + M1 * (ZN ^ 2 - PN ^ 2)) =
        (266240 * v ^ 10 + 103091200 * v ^ 9 + 17961830272 * v ^ 8 + 1854402844160 * v ^ 7 + 125630555173216 * v ^ 6 + 5835769772106624 * v ^ 5 + 188237916954601728 * v ^ 4 + 4163206410963238912 * v ^ 3 + 60420856502688138752 * v ^ 2 + 519602120508987287552 * v + 2010649895146097786880) * t0 ^ 2 + (322560 * v ^ 10 + 124887040 * v ^ 9 + 21757126144 * v ^ 8 + 2245984766848 * v ^ 7 + 152141053877984 * v ^ 6 + 7066337451931552 * v ^ 5 + 227900405357665088 * v ^ 4 + 5039696758174805376 * v ^ 3 + 73130499385457621248 * v ^ 2 + 628802883771134134272 * v + 2432813306464470958080) * t0 * t1 + (43520 * v ^ 10 + 16816640 * v ^ 9 + 2923843744 * v ^ 8 + 301215547616 * v ^ 7 + 20362073366880 * v ^ 6 + 943760672952000 * v ^ 5 + 30373254256999744 * v ^ 4 + 670217913738176128 * v ^ 3 + 9704252937644508416 * v ^ 2 + 83256174239449819648 * v + 321392211902066872320) * t1 ^ 2 := by
      dsimp only [A, ZN, PN, D, M1, t0, t1]; rw [hb_eq]; ring
    exact pos_of_mul_pos_right (by
      rw [hid]; exact bernstein_quad_pos (by positivity) (by positivity) (by positivity) ht0 ht1 hsum) hsc.le

private theorem cert_full_I2 {b c : ℝ} (hb : 38 ≤ b) (hc0 : b + 1 ≤ 2 * c) (hc1 : 3 * c ≤ 2 * b + 2) :
    let M1 : ℝ := 2 * b * (b + 2)
    let D : ℝ := 40 * b ^ 2 * (2 * b + 3)
    let ZN : ℝ := D * (M1 + (b - 1) - c) + (2 * b * (40 * b - 11)) * (b + (2 * b + 3) * c - (b + 1 - c) - 0) - 9 * (40 * b - 11) * (2 * c - b - 1)
    let PN : ℝ := (2 * b * (b + 2)) * (40 * b ^ 2 * (2 * b + 3) + 2 * b * (40 * b - 11))
    let A : ℝ := b - c + 1
    0 < A * (ZN + PN) + 2 * M1 * (ZN - PN) ∧ 0 < A * (2 * ZN * PN) + M1 * (ZN ^ 2 - PN ^ 2) := by
  intro M1 D ZN PN A
  set v : ℝ := b - 38
  have hv : 0 ≤ v := by dsimp only [v]; linarith
  have hb_eq : b = v + 38 := by dsimp only [v]; ring
  set t0 : ℝ := 4 * (b + 1) - 6 * c
  set t1 : ℝ := 6 * c - 3 * (b + 1)
  have ht0 : 0 ≤ t0 := by dsimp only [t0]; linarith
  have ht1 : 0 ≤ t1 := by dsimp only [t1]; linarith
  have hsum : 0 < t0 + t1 := by dsimp only [t0, t1]; linarith
  constructor
  · have hsc : (0 : ℝ) < 36 * (b + 1) ^ 2 := by positivity
    have hid : (36 * (b + 1) ^ 2) * (A * (ZN + PN) + 2 * M1 * (ZN - PN)) =
        (2448 * v ^ 5 + 470196 * v ^ 4 + 36115560 * v ^ 3 + 1386650952 * v ^ 2 + 26613181044 * v + 204254997912) * t0 ^ 2 + (4320 * v ^ 5 + 810816 * v ^ 4 + 60798984 * v ^ 3 + 2276595486 * v ^ 2 + 42565510464 * v + 317881661274) * t0 * t1 + (1792 * v ^ 5 + 325104 * v ^ 4 + 23480608 * v ^ 3 + 843357796 * v ^ 2 + 15050815248 * v + 106653611484) * t1 ^ 2 := by
      dsimp only [A, ZN, PN, D, M1, t0, t1]; rw [hb_eq]; ring
    exact pos_of_mul_pos_right (by
      rw [hid]; exact bernstein_quad_pos (by positivity) (by positivity) (by positivity) ht0 ht1 hsum) hsc.le
  · have hsc : (0 : ℝ) < 36 * (b + 1) ^ 2 := by positivity
    have hid : (36 * (b + 1) ^ 2) * (A * (2 * ZN * PN) + M1 * (ZN ^ 2 - PN ^ 2)) =
        (391680 * v ^ 10 + 151349760 * v ^ 9 + 26314593696 * v ^ 8 + 2710939928544 * v ^ 7 + 183258660301920 * v ^ 6 + 8493846056568000 * v ^ 5 + 273359288312997696 * v ^ 4 + 6031961223643585152 * v ^ 3 + 87338276438800575744 * v ^ 2 + 749305568155048376832 * v + 2892529907118601850880) * t0 ^ 2 + (691200 * v ^ 10 + 264084480 * v ^ 9 + 45388441344 * v ^ 8 + 4621160933952 * v ^ 7 + 308652470379744 * v ^ 6 + 14130946689723696 * v ^ 5 + 449102854893018624 * v ^ 4 + 9783512627727983088 * v ^ 3 + 139810507620219625152 * v ^ 2 + 1183485456971355427008 * v + 4506250927018383429120) * t0 * t1 + (286720 * v ^ 10 + 107755520 * v ^ 9 + 18202316160 * v ^ 8 + 1819830307840 * v ^ 7 + 119242124924032 * v ^ 6 + 5350044088297632 * v ^ 5 + 166442399340579400 * v ^ 4 + 3544913932713305760 * v ^ 3 + 49459865549528293224 * v ^ 2 + 408159166040998235376 * v + 1512586475015009696640) * t1 ^ 2 := by
      dsimp only [A, ZN, PN, D, M1, t0, t1]; rw [hb_eq]; ring
    exact pos_of_mul_pos_right (by
      rw [hid]; exact bernstein_quad_pos (by positivity) (by positivity) (by positivity) ht0 ht1 hsum) hsc.le

private theorem cert_full_I3 {b c : ℝ} (hb : 38 ≤ b) (hc0 : 2 * b + 2 ≤ 3 * c) (hc1 : c ≤ b - 1) :
    let M1 : ℝ := 2 * b * (b + 2)
    let D : ℝ := 40 * b ^ 2 * (2 * b + 3)
    let ZN : ℝ := D * (M1 + (b - 1) - c) + (2 * b * (40 * b - 11)) * (b + (2 * b + 3) * c - (b + 1 - c) - 0) - 9 * (40 * b - 11) * (b + 1 - c)
    let PN : ℝ := (2 * b * (b + 2)) * (40 * b ^ 2 * (2 * b + 3) + 2 * b * (40 * b - 11))
    let A : ℝ := b - c + 1
    0 < A * (ZN + PN) + 2 * M1 * (ZN - PN) ∧ 0 < A * (2 * ZN * PN) + M1 * (ZN ^ 2 - PN ^ 2) := by
  intro M1 D ZN PN A
  set v : ℝ := b - 38
  have hv : 0 ≤ v := by dsimp only [v]; linarith
  have hb_eq : b = v + 38 := by dsimp only [v]; ring
  set t0 : ℝ := 3 * (b - 1) - 3 * c
  set t1 : ℝ := 3 * c - (2 * b + 2)
  have ht0 : 0 ≤ t0 := by dsimp only [t0]; linarith
  have ht1 : 0 ≤ t1 := by dsimp only [t1]; linarith
  have hsum : 0 < t0 + t1 := by dsimp only [t0, t1]; linarith
  constructor
  · have hsc : (0 : ℝ) < 9 * (b - 5) ^ 2 := mul_pos (by norm_num) (sq_pos_of_pos (by linarith))
    have hid : (9 * (b - 5) ^ 2) * (A * (ZN + PN) + 2 * M1 * (ZN - PN)) =
        (448 * v ^ 5 + 81276 * v ^ 4 + 5870152 * v ^ 3 + 210839449 * v ^ 2 + 3762703812 * v + 26663402871) * t0 ^ 2 + (528 * v ^ 5 + 97416 * v ^ 4 + 7145688 * v ^ 3 + 260265906 * v ^ 2 + 4701985578 * v + 33660236952) * t0 * t1 + (1584 * v ^ 4 + 217512 * v ^ 3 + 11026224 * v ^ 2 + 243403308 * v + 1959924852) * t1 ^ 2 := by
      dsimp only [A, ZN, PN, D, M1, t0, t1]; rw [hb_eq]; ring
    exact pos_of_mul_pos_right (by
      rw [hid]; exact bernstein_quad_pos (by positivity) (by positivity) (by positivity) ht0 ht1 hsum) hsc.le
  · have hsc : (0 : ℝ) < 9 * (b - 5) ^ 2 := mul_pos (by norm_num) (sq_pos_of_pos (by linarith))
    have hid : (9 * (b - 5) ^ 2) * (A * (2 * ZN * PN) + M1 * (ZN ^ 2 - PN ^ 2)) =
        (71680 * v ^ 10 + 26938880 * v ^ 9 + 4550579040 * v ^ 8 + 454957576960 * v ^ 7 + 29810531231008 * v ^ 6 + 1337511022074408 * v ^ 5 + 41610599835144850 * v ^ 4 + 886228483178326440 * v ^ 3 + 12364966387382073306 * v ^ 2 + 102039791510249558844 * v + 378146618753752424160) * t0 ^ 2 + (84480 * v ^ 10 + 32017920 * v ^ 9 + 5452907328 * v ^ 8 + 549497302176 * v ^ 7 + 36280824041328 * v ^ 6 + 1639797699838416 * v ^ 5 + 51374420680309032 * v ^ 4 + 1101523148237722128 * v ^ 3 + 15466397633529981240 * v ^ 2 + 128393657918569045392 * v + 478436978307236503680) * t0 * t1 + (253440 * v ^ 9 + 84096000 * v ^ 8 + 12367266624 * v ^ 7 + 1057642029504 * v ^ 6 + 57944680406784 * v ^ 5 + 2108185525721736 * v ^ 4 + 50910027922768896 * v ^ 3 + 786381877296734760 * v ^ 2 + 7044805480211040240 * v + 27860770985688777600) * t1 ^ 2 := by
      dsimp only [A, ZN, PN, D, M1, t0, t1]; rw [hb_eq]; ring
    exact pos_of_mul_pos_right (by
      rw [hid]; exact bernstein_quad_pos (by positivity) (by positivity) (by positivity) ht0 ht1 hsum) hsc.le

private theorem cert_full_pt {b : ℝ} (hb : 38 ≤ b) :
    let M1 : ℝ := 2 * b * (b + 2)
    let D : ℝ := 40 * b ^ 2 * (2 * b + 3)
    let ZN : ℝ := D * (M1 + (b - 1) - (b - 1)) + (2 * b * (40 * b - 11)) * (b + (2 * b + 3) * b - 1 - 0) - 9 * (40 * b - 11)
    let PN : ℝ := (2 * b * (b + 2)) * (40 * b ^ 2 * (2 * b + 3) + 2 * b * (40 * b - 11))
    let A : ℝ := b - b + 1
    0 < A * (ZN + PN) + 2 * M1 * (ZN - PN) ∧ 0 < A * (2 * ZN * PN) + M1 * (ZN ^ 2 - PN ^ 2) := by
  intro M1 D ZN PN A
  set v : ℝ := b - 38
  have hv : 0 ≤ v := by dsimp only [v]; linarith
  have hb_eq : b = v + 38 := by dsimp only [v]; ring
  constructor
  · have hid : A * (ZN + PN) + 2 * M1 * (ZN - PN) = 320 * v ^ 5 + 61920 * v ^ 4 + 4790560 * v ^ 3 + 185236796 * v ^ 2 + 3579770390 * v + 27660582455 := by
      dsimp only [A, ZN, PN, D, M1]; rw [hb_eq]; ring
    rw [hid]; positivity
  · have hid : A * (2 * ZN * PN) + M1 * (ZN ^ 2 - PN ^ 2) = 51200 * v ^ 10 + 19865600 * v ^ 9 + 3468030720 * v ^ 8 + 358721606400 * v ^ 7 + 24346621694400 * v ^ 6 + 1132923164222576 * v ^ 5 + 36604730919587896 * v ^ 4 + 810876677333902160 * v ^ 3 + 11786353820717777458 * v ^ 2 + 101507526037178833980 * v + 393339480076816306400 := by
      dsimp only [A, ZN, PN, D, M1]; rw [hb_eq]; ring
    rw [hid]; positivity

private theorem cert_weak_exc {b c : ℝ} (hb : 38 ≤ b) (hc0 : 0 ≤ c) (hc1 : c ≤ b - 1) :
    let M1 : ℝ := 2 * b * (b + 2)
    let D : ℝ := 40 * b ^ 2 * (2 * b + 3)
    let ZN : ℝ := D * (M1 + ((b - 4) + 1) - c) + (2 * b * (40 * b - 11)) * (0 + (2 * b + 2) * c - (b + 5))
    let PN : ℝ := (2 * b * (b + 2)) * (40 * b ^ 2 * (2 * b + 3) + (2 * b - 9) * (40 * b - 11))
    let A : ℝ := (b - 3) - c + 1
    0 < A * (ZN + PN) + 2 * M1 * (ZN - PN) ∧ 0 < A * (2 * ZN * PN) + M1 * (ZN ^ 2 - PN ^ 2) := by
  intro M1 D ZN PN A
  set v : ℝ := b - 38
  have hv : 0 ≤ v := by dsimp only [v]; linarith
  have hb_eq : b = v + 38 := by dsimp only [v]; ring
  set t0 : ℝ := (b - 1) - c
  set t1 : ℝ := c
  have ht0 : 0 ≤ t0 := by dsimp only [t0]; linarith
  have ht1 : 0 ≤ t1 := by dsimp only [t1]; linarith
  have hsum : 0 < t0 + t1 := by dsimp only [t0, t1]; linarith
  constructor
  · have hsc : (0 : ℝ) < (b - 1) ^ 2 := sq_pos_of_pos (by linarith)
    have hid : ((b - 1) ^ 2) * (A * (ZN + PN) + 2 * M1 * (ZN - PN)) =
        (1056 * v ^ 5 + 202556 * v ^ 4 + 15540764 * v ^ 3 + 596152586 * v ^ 2 + 11434099124 * v + 87719764528) * t0 ^ 2 + (1456 * v ^ 5 + 280440 * v ^ 4 + 21606392 * v ^ 3 + 832335458 * v ^ 2 + 16032027698 * v + 123521457764) * t0 * t1 + (320 * v ^ 5 + 62848 * v ^ 4 + 4935312 * v ^ 3 + 193701068 * v ^ 2 + 3799673258 * v + 29802308108) * t1 ^ 2 := by
      dsimp only [A, ZN, PN, D, M1, t0, t1]; rw [hb_eq]; ring
    exact pos_of_mul_pos_right (by
      rw [hid]; exact bernstein_quad_pos (by positivity) (by positivity) (by positivity) ht0 ht1 hsum) hsc.le
  · have hsc : (0 : ℝ) < (b - 1) ^ 2 := sq_pos_of_pos (by linarith)
    have hid : ((b - 1) ^ 2) * (A * (2 * ZN * PN) + M1 * (ZN ^ 2 - PN ^ 2)) =
        (168960 * v ^ 10 + 65226240 * v ^ 9 + 11329991648 * v ^ 8 + 1166137547808 * v ^ 7 + 78758319838160 * v ^ 6 + 3647068235595144 * v ^ 5 + 117269980069588832 * v ^ 4 + 2585421985897895216 * v ^ 3 + 37402805613307292224 * v ^ 2 + 320621313856662233152 * v + 1236666977622011271680) * t0 ^ 2 + (232960 * v ^ 10 + 90168320 * v ^ 9 + 15703325376 * v ^ 8 + 1620460953216 * v ^ 7 + 109725719819328 * v ^ 6 + 5094195853619848 * v ^ 5 + 164223381000026144 * v ^ 4 + 3629883414655878504 * v ^ 3 + 52647202722557536160 * v ^ 2 + 452449625177762869536 * v + 1749581678868539741440) * t0 * t1 + (51200 * v ^ 10 + 20014080 * v ^ 9 + 3519865600 * v ^ 8 + 366763019008 * v ^ 7 + 25074231407872 * v ^ 6 + 1175240534389552 * v ^ 5 + 38245273951069904 * v ^ 4 + 853270816390485864 * v ^ 3 + 12490526944828990816 * v ^ 2 + 108329519238801322912 * v + 422709380554941466880) * t1 ^ 2 := by
      dsimp only [A, ZN, PN, D, M1, t0, t1]; rw [hb_eq]; ring
    exact pos_of_mul_pos_right (by
      rw [hid]; exact bernstein_quad_pos (by positivity) (by positivity) (by positivity) ht0 ht1 hsum) hsc.le

private theorem cert_weak_exc_pt {b : ℝ} (hb : 38 ≤ b) :
    let M1 : ℝ := 2 * b * (b + 2)
    let D : ℝ := 40 * b ^ 2 * (2 * b + 3)
    let ZN : ℝ := D * (M1 + ((b - 4) + 1) - (b - 1)) + (2 * b * (40 * b - 11)) * (0 + (2 * b + 2) * b - (b + 5))
    let PN : ℝ := (2 * b * (b + 2)) * (40 * b ^ 2 * (2 * b + 3) + (2 * b - 9) * (40 * b - 11))
    let A : ℝ := (b - 3) - b + 1
    0 < A * (ZN + PN) + 2 * M1 * (ZN - PN) ∧ 0 < A * (2 * ZN * PN) + M1 * (ZN ^ 2 - PN ^ 2) := by
  intro M1 D ZN PN A
  set v : ℝ := b - 38
  have hv : 0 ≤ v := by dsimp only [v]; linarith
  have hb_eq : b = v + 38 := by dsimp only [v]; ring
  constructor
  · have hid : A * (ZN + PN) + 2 * M1 * (ZN - PN) = 640 * v ^ 5 + 123952 * v ^ 4 + 9602520 * v ^ 3 + 371949648 * v ^ 2 + 7203596972 * v + 55804600712 := by
      dsimp only [A, ZN, PN, D, M1]; rw [hb_eq]; ring
    rw [hid]; positivity
  · have hid : A * (2 * ZN * PN) + M1 * (ZN ^ 2 - PN ^ 2) = 102400 * v ^ 10 + 39749120 * v ^ 9 + 6942612480 * v ^ 8 + 718505630272 * v ^ 7 + 48793576829216 * v ^ 6 + 2271927781146576 * v ^ 5 + 73454829550478744 * v ^ 4 + 1628343800459792032 * v ^ 3 + 23686350041920073568 * v ^ 2 + 204156690402125520128 * v + 791770030271134904320 := by
      dsimp only [A, ZN, PN, D, M1]; rw [hb_eq]; ring
    rw [hid]; positivity

private theorem cert_weak_I1 {b c : ℝ} (hb : 38 ≤ b) (hc0 : 0 ≤ c) (hc1 : 2 * c ≤ b + 1) :
    let M1 : ℝ := 2 * b * (b + 2)
    let D : ℝ := 40 * b ^ 2 * (2 * b + 3)
    let ZN : ℝ := D * (M1 + (b - 4) - c) + (2 * b * (40 * b - 11)) * (0 + (2 * b + 2) * c - (b + 5))
    let PN : ℝ := (2 * b * (b + 2)) * (40 * b ^ 2 * (2 * b + 3) + (2 * b - 9) * (40 * b - 11))
    let A : ℝ := (b - 3) - c + 1
    0 < A * (ZN + PN) + 2 * M1 * (ZN - PN) ∧ 0 < A * (2 * ZN * PN) + M1 * (ZN ^ 2 - PN ^ 2) := by
  intro M1 D ZN PN A
  set v : ℝ := b - 38
  have hv : 0 ≤ v := by dsimp only [v]; linarith
  have hb_eq : b = v + 38 := by dsimp only [v]; ring
  set t0 : ℝ := (b + 1) - 2 * c
  set t1 : ℝ := 2 * c
  have ht0 : 0 ≤ t0 := by dsimp only [t0]; linarith
  have ht1 : 0 ≤ t1 := by dsimp only [t1]; linarith
  have hsum : 0 < t0 + t1 := by dsimp only [t0, t1]; linarith
  constructor
  · have hsc : (0 : ℝ) < 4 * (b + 1) ^ 2 := by positivity
    have hid : (4 * (b + 1) ^ 2) * (A * (ZN + PN) + 2 * M1 * (ZN - PN)) =
        (2944 * v ^ 5 + 562224 * v ^ 4 + 42946576 * v ^ 3 + 1640242984 * v ^ 2 + 31322114896 * v + 239248847552) * t0 ^ 2 + (4576 * v ^ 5 + 872640 * v ^ 4 + 66566000 * v ^ 3 + 2538937276 * v ^ 2 + 48421408684 * v + 369404705176) * t0 * t1 + (1552 * v ^ 5 + 295060 * v ^ 4 + 22440484 * v ^ 3 + 853442008 * v ^ 2 + 16230885000 * v + 123490361072) * t1 ^ 2 := by
      dsimp only [A, ZN, PN, D, M1, t0, t1]; rw [hb_eq]; ring
    exact pos_of_mul_pos_right (by
      rw [hid]; exact bernstein_quad_pos (by positivity) (by positivity) (by positivity) ht0 ht1 hsum) hsc.le
  · have hsc : (0 : ℝ) < 4 * (b + 1) ^ 2 := by positivity
    have hid : (4 * (b + 1) ^ 2) * (A * (2 * ZN * PN) + M1 * (ZN ^ 2 - PN ^ 2)) =
        (471040 * v ^ 10 + 181442560 * v ^ 9 + 31447531392 * v ^ 8 + 3229567023232 * v ^ 7 + 217633682241600 * v ^ 6 + 10055565034244256 * v ^ 5 + 322611859049464448 * v ^ 4 + 7096659170622751424 * v ^ 3 + 102436340525334041856 * v ^ 2 + 876129173283296837888 * v + 3371732303002405201920) * t0 ^ 2 + (732160 * v ^ 10 + 281896960 * v ^ 9 + 48836274944 * v ^ 8 + 5013106486144 * v ^ 7 + 337673901146816 * v ^ 6 + 15595126625173744 * v ^ 5 + 500122346882795872 * v ^ 4 + 10996792530427719600 * v ^ 3 + 158666452106399800128 * v ^ 2 + 1356504267609417783744 * v + 5218326439461262824960) * t0 * t1 + (248320 * v ^ 10 + 95475200 * v ^ 9 + 16517406624 * v ^ 8 + 1693208532000 * v ^ 7 + 113896564311952 * v ^ 6 + 5253121495182912 * v ^ 5 + 168238889153863984 * v ^ 4 + 3694403382195399840 * v ^ 3 + 53235149451660860736 * v ^ 2 + 454545044931461776768 * v + 1746373323623281413120) * t1 ^ 2 := by
      dsimp only [A, ZN, PN, D, M1, t0, t1]; rw [hb_eq]; ring
    exact pos_of_mul_pos_right (by
      rw [hid]; exact bernstein_quad_pos (by positivity) (by positivity) (by positivity) ht0 ht1 hsum) hsc.le

private theorem cert_weak_I2 {b c : ℝ} (hb : 38 ≤ b) (hc0 : b + 1 ≤ 2 * c) (hc1 : 3 * c ≤ 2 * b + 2) :
    let M1 : ℝ := 2 * b * (b + 2)
    let D : ℝ := 40 * b ^ 2 * (2 * b + 3)
    let ZN : ℝ := D * (M1 + (b - 4) - c) + (2 * b * (40 * b - 11)) * (0 + (2 * b + 3) * c - (b + 1 - c) - (b + 5)) - 9 * (40 * b - 11) * (2 * c - b - 1)
    let PN : ℝ := (2 * b * (b + 2)) * (40 * b ^ 2 * (2 * b + 3) + (2 * b - 9) * (40 * b - 11))
    let A : ℝ := (b - 3) - c + 1
    0 < A * (ZN + PN) + 2 * M1 * (ZN - PN) ∧ 0 < A * (2 * ZN * PN) + M1 * (ZN ^ 2 - PN ^ 2) := by
  intro M1 D ZN PN A
  set v : ℝ := b - 38
  have hv : 0 ≤ v := by dsimp only [v]; linarith
  have hb_eq : b = v + 38 := by dsimp only [v]; ring
  set t0 : ℝ := 4 * (b + 1) - 6 * c
  set t1 : ℝ := 6 * c - 3 * (b + 1)
  have ht0 : 0 ≤ t0 := by dsimp only [t0]; linarith
  have ht1 : 0 ≤ t1 := by dsimp only [t1]; linarith
  have hsum : 0 < t0 + t1 := by dsimp only [t0, t1]; linarith
  constructor
  · have hsc : (0 : ℝ) < 36 * (b + 1) ^ 2 := by positivity
    have hid : (36 * (b + 1) ^ 2) * (A * (ZN + PN) + 2 * M1 * (ZN - PN)) =
        (13968 * v ^ 5 + 2655540 * v ^ 4 + 201964356 * v ^ 3 + 7680978072 * v ^ 2 + 146077965000 * v + 1111413249648) * t0 ^ 2 + (27360 * v ^ 5 + 5186784 * v ^ 4 + 393313356 * v ^ 3 + 14912637174 * v ^ 2 + 282717138048 * v + 2144017787886) * t0 * t1 + (13312 * v ^ 5 + 2515728 * v ^ 4 + 190146184 * v ^ 3 + 7185072364 * v ^ 2 + 135737658876 * v + 1025631486360) * t1 ^ 2 := by
      dsimp only [A, ZN, PN, D, M1, t0, t1]; rw [hb_eq]; ring
    exact pos_of_mul_pos_right (by
      rw [hid]; exact bernstein_quad_pos (by positivity) (by positivity) (by positivity) ht0 ht1 hsum) hsc.le
  · have hsc : (0 : ℝ) < 36 * (b + 1) ^ 2 := by positivity
    have hid : (36 * (b + 1) ^ 2) * (A * (2 * ZN * PN) + M1 * (ZN ^ 2 - PN ^ 2)) =
        (2234880 * v ^ 10 + 859276800 * v ^ 9 + 148656659616 * v ^ 8 + 15238876788000 * v ^ 7 + 1025069078807568 * v ^ 6 + 47278093456646208 * v ^ 5 + 1514150002384775856 * v ^ 4 + 33249630439758598560 * v ^ 3 + 479116345064947746624 * v ^ 2 + 4090905404383155990912 * v + 15717359912609532718080) * t0 ^ 2 + (4377600 * v ^ 10 + 1680860160 * v ^ 9 + 290394046464 * v ^ 8 + 29726878908480 * v ^ 7 + 1996782019620672 * v ^ 6 + 91961654784079824 * v ^ 5 + 2940851820649463160 * v ^ 4 + 64481717715800821728 * v ^ 3 + 927736018884468245928 * v ^ 2 + 7909056140066737408752 * v + 30338546125581469457280) * t0 * t1 + (2129920 * v ^ 10 + 816604160 * v ^ 9 + 140865970560 * v ^ 8 + 14397647097472 * v ^ 7 + 965566087448416 * v ^ 6 + 44396878622279328 * v ^ 5 + 1417418723182839160 * v ^ 4 + 31026008767026250896 * v ^ 3 + 445618110182356963176 * v ^ 2 + 3792249262502637552816 * v + 14520627450273899975040) * t1 ^ 2 := by
      dsimp only [A, ZN, PN, D, M1, t0, t1]; rw [hb_eq]; ring
    exact pos_of_mul_pos_right (by
      rw [hid]; exact bernstein_quad_pos (by positivity) (by positivity) (by positivity) ht0 ht1 hsum) hsc.le

private theorem cert_weak_I3 {b c : ℝ} (hb : 38 ≤ b) (hc0 : 2 * b + 2 ≤ 3 * c) (hc1 : c ≤ b - 1) :
    let M1 : ℝ := 2 * b * (b + 2)
    let D : ℝ := 40 * b ^ 2 * (2 * b + 3)
    let ZN : ℝ := D * (M1 + (b - 4) - c) + (2 * b * (40 * b - 11)) * (0 + (2 * b + 3) * c - (b + 1 - c) - (b + 5)) - 9 * (40 * b - 11) * (b + 1 - c)
    let PN : ℝ := (2 * b * (b + 2)) * (40 * b ^ 2 * (2 * b + 3) + (2 * b - 9) * (40 * b - 11))
    let A : ℝ := (b - 3) - c + 1
    0 < A * (ZN + PN) + 2 * M1 * (ZN - PN) ∧ 0 < A * (2 * ZN * PN) + M1 * (ZN ^ 2 - PN ^ 2) := by
  intro M1 D ZN PN A
  set v : ℝ := b - 38
  have hv : 0 ≤ v := by dsimp only [v]; linarith
  have hb_eq : b = v + 38 := by dsimp only [v]; ring
  set t0 : ℝ := 3 * (b - 1) - 3 * c
  set t1 : ℝ := 3 * c - (2 * b + 2)
  have ht0 : 0 ≤ t0 := by dsimp only [t0]; linarith
  have ht1 : 0 ≤ t1 := by dsimp only [t1]; linarith
  have hsum : 0 < t0 + t1 := by dsimp only [t0, t1]; linarith
  constructor
  · have hsc : (0 : ℝ) < 9 * (b - 5) ^ 2 := mul_pos (by norm_num) (sq_pos_of_pos (by linarith))
    have hid : (9 * (b - 5) ^ 2) * (A * (ZN + PN) + 2 * M1 * (ZN - PN)) =
        (3328 * v ^ 5 + 628932 * v ^ 4 + 47536546 * v ^ 3 + 1796268091 * v ^ 2 + 33934414719 * v + 256407871590) * t0 ^ 2 + (6288 * v ^ 5 + 1195368 * v ^ 4 + 90871026 * v ^ 3 + 3452974614 * v ^ 2 + 65585058057 * v + 498137683509) * t0 * t1 + (2880 * v ^ 5 + 551880 * v ^ 4 + 42276456 * v ^ 3 + 1618306290 * v ^ 2 + 30954764880 * v + 236692902690) * t1 ^ 2 := by
      dsimp only [A, ZN, PN, D, M1, t0, t1]; rw [hb_eq]; ring
    exact pos_of_mul_pos_right (by
      rw [hid]; exact bernstein_quad_pos (by positivity) (by positivity) (by positivity) ht0 ht1 hsum) hsc.le
  · have hsc : (0 : ℝ) < 9 * (b - 5) ^ 2 := mul_pos (by norm_num) (sq_pos_of_pos (by linarith))
    have hid : (9 * (b - 5) ^ 2) * (A * (2 * ZN * PN) + M1 * (ZN ^ 2 - PN ^ 2)) =
        (532480 * v ^ 10 + 204151040 * v ^ 9 + 35216492640 * v ^ 8 + 3599411774368 * v ^ 7 + 241391521862104 * v ^ 6 + 11099219655569832 * v ^ 5 + 354354680795709790 * v ^ 4 + 7756502191756562724 * v ^ 3 + 111404527545589240794 * v ^ 2 + 948062315625659388204 * v + 3630156862568474993760) * t0 ^ 2 + (1006080 * v ^ 10 + 386903040 * v ^ 9 + 66942821568 * v ^ 8 + 6862497921120 * v ^ 7 + 461583482706192 * v ^ 6 + 21285427106278992 * v ^ 5 + 681511563652837656 * v ^ 4 + 14959906726444755948 * v ^ 3 + 215464539480992570748 * v ^ 2 + 1838659160944949420184 * v + 7059302393032193722560) * t0 * t1 + (460800 * v ^ 10 + 177926400 * v ^ 9 + 30908211840 * v ^ 8 + 3180947980320 * v ^ 7 + 214783773373656 * v ^ 6 + 9942197206741344 * v ^ 5 + 319516649634513600 * v ^ 4 + 7039477240998265440 * v ^ 3 + 101753444504799459072 * v ^ 2 + 871377612342600240000 * v + 3357131851982496844800) * t1 ^ 2 := by
      dsimp only [A, ZN, PN, D, M1, t0, t1]; rw [hb_eq]; ring
    exact pos_of_mul_pos_right (by
      rw [hid]; exact bernstein_quad_pos (by positivity) (by positivity) (by positivity) ht0 ht1 hsum) hsc.le

private theorem cert_weak_pt {b : ℝ} (hb : 38 ≤ b) :
    let M1 : ℝ := 2 * b * (b + 2)
    let D : ℝ := 40 * b ^ 2 * (2 * b + 3)
    let ZN : ℝ := D * (M1 + (b - 4) - (b - 1)) + (2 * b * (40 * b - 11)) * (0 + (2 * b + 3) * b - 1 - (b + 5)) - 9 * (40 * b - 11)
    let PN : ℝ := (2 * b * (b + 2)) * (40 * b ^ 2 * (2 * b + 3) + (2 * b - 9) * (40 * b - 11))
    let A : ℝ := (b - 3) - b + 1
    0 < A * (ZN + PN) + 2 * M1 * (ZN - PN) ∧ 0 < A * (2 * ZN * PN) + M1 * (ZN ^ 2 - PN ^ 2) := by
  intro M1 D ZN PN A
  set v : ℝ := b - 38
  have hv : 0 ≤ v := by dsimp only [v]; linarith
  have hb_eq : b = v + 38 := by dsimp only [v]; ring
  constructor
  · have hid : A * (ZN + PN) + 2 * M1 * (ZN - PN) = 640 * v ^ 5 + 123064 * v ^ 4 + 9464416 * v ^ 3 + 363897560 * v ^ 2 + 6995000936 * v + 53778724298 := by
      dsimp only [A, ZN, PN, D, M1]; rw [hb_eq]; ring
    rw [hid]; positivity
  · have hid : A * (2 * ZN * PN) + M1 * (ZN ^ 2 - PN ^ 2) = 102400 * v ^ 10 + 39607040 * v ^ 9 + 6892881280 * v ^ 8 + 710770436704 * v ^ 7 + 48091864156184 * v ^ 6 + 2231011953336768 * v ^ 5 + 71864592578736688 * v ^ 4 + 1587146271998203872 * v ^ 3 + 23000348079182342666 * v ^ 2 + 197494345797140197644 * v + 763017412203725368160 := by
      dsimp only [A, ZN, PN, D, M1]; rw [hb_eq]; ring
    rw [hid]; positivity

/-! ### 3. Two-Weight `ballWalk_tilted_q3_odd` & Grand Unconditional Theorem (`77 ≤ q` Odd) -/

/-- Pure `ℕ`-to-`ℝ` subtraction helper: `(A : ℝ) - (B : ℝ) ≤ ((A - B : ℕ) : ℝ)`. -/
private theorem nat_sub_cast_ge (A B : ℕ) : (A : ℝ) - (B : ℝ) ≤ ((A - B : ℕ) : ℝ) := by
  by_cases h : B ≤ A
  · rw [Nat.cast_sub h]
  · have h0 : A - B = 0 := Nat.sub_eq_zero_of_le (by omega)
    rw [h0, Nat.cast_zero]
    have : (A : ℝ) ≤ (B : ℝ) := by exact_mod_cast (by omega : A ≤ B)
    linarith

set_option maxHeartbeats 800000 in
/-- **Two-Weight Exponentially Tilted Ball-Walk Discharging for ALL Odd `q ≥ 77` (`r = q + 3`):**
With `ε = (40 * b - 11) / (20 * b * (2 * b + 3))` and `α = (2 * b - 9) / (2 * b)`, proves
strictly `-1 < L_ψ(v)` at EVERY vertex `v ∈ V` (covering Bypass A, Bypass B, and Strict `E = 0`
for all three classes `nonfan`, `F_full`, and `F_weak`), yielding `q * (q + 3) < V.card`! -/
theorem ballWalk_tilted_q3_odd {D : CH.Digraph} {V Ff Fw : Finset ℕ} {q : ℕ}
    (hq77 : 77 ≤ q) (hodd : q % 2 = 1)
    (ne : V.Nonempty) (free : QFree D V q)
    (reg : ∀ v ∈ V, (outN D V v).card = q + 3)
    (hdisj : Disjoint Ff Fw)
    (hnonfan : ∀ v ∈ V, HasQ3Profile D V Ff Fw q 0 0 0 0 v)
    (hfull : ∀ w ∈ Ff, HasQ3Profile D V Ff Fw q (q / 2 - 1) (q / 2) (q / 2) 0 w)
    (hweak : ∀ z ∈ Fw, HasQ3Profile D V Ff Fw q (q / 2 - 4) (q / 2 - 3) 0 (q / 2 + 5) z) :
    q * (q + 3) < V.card := by
  classical
  set b := q / 2
  set b₂ := b + 1
  set r := q + 3
  set M₁ : ℕ := r * b
  set M₂ : ℕ := r * b₂
  have hb38 : 38 ≤ b := by dsimp only [b]; omega
  have hq_eq : q = 2 * b + 1 := by dsimp only [b]; omega
  have hr_eq : r = 2 * b + 4 := by dsimp only [r, b]; omega
  have hMsum : M₁ + M₂ = q * (q + 3) := by
    dsimp only [M₁, M₂, r, b₂]; rw [← Nat.mul_add, show b + (b + 1) = q by omega, Nat.mul_comm]
  have hppos : ∀ v ∈ V, 0 < (puncture D V v b).card := by
    intro v hv
    have h1 : q + 3 ≤ (puncture D V v 1).card := by
      rw [puncture_card, Icc_self, sum_singleton, bfs_one_eq_outN free (by omega) hv, reg v hv]
    have h2 : (puncture D V v 1).card ≤ (puncture D V v b).card := card_le_card (puncture_mono (by omega))
    omega
  set bR : ℝ := (b : ℝ)
  set M₁R : ℝ := (M₁ : ℝ)
  set M₂R : ℝ := (M₂ : ℝ)
  have hbR38 : (38 : ℝ) ≤ bR := by dsimp only [bR]; exact_mod_cast hb38
  have hM1R_eq : M₁R = 2 * bR * (bR + 2) := by
    dsimp only [M₁R, M₁, bR]; rw [hr_eq]; push_cast; ring
  have hM2R_eq : M₂R = 2 * (bR + 1) * (bR + 2) := by
    dsimp only [M₂R, M₂, b₂, bR]; rw [hr_eq]; push_cast; ring
  have hM1R_pos : (0 : ℝ) < M₁R := by rw [hM1R_eq]; positivity
  set D_tot : ℝ := 40 * bR ^ 2 * (2 * bR + 3)
  have hD_pos : 0 < D_tot := by dsimp only [D_tot]; positivity
  set eps : ℝ := (40 * bR - 11) / (20 * bR * (2 * bR + 3))
  set alpha : ℝ := (2 * bR - 9) / (2 * bR)
  have heps_pos : 0 < eps := div_pos (by linarith) (by positivity)
  have halpha_pos : 0 < alpha := div_pos (by linarith) (by positivity)
  have h1ma_pos : 0 < 1 - alpha := by
    have : 1 - alpha = 9 / (2 * bR) := by dsimp only [alpha]; field_simp [show bR ≠ 0 by linarith]; ring
    rw [this]; positivity
  have hD_eps : D_tot * eps = 2 * bR * (40 * bR - 11) := by
    dsimp only [D_tot, eps]; field_simp [show bR ≠ 0 by linarith, show 2 * bR + 3 ≠ 0 by linarith]; ring
  have hD_aeps : D_tot * (alpha * eps) = (2 * bR - 9) * (40 * bR - 11) := by
    dsimp only [D_tot, alpha, eps]; field_simp [show bR ≠ 0 by linarith, show 2 * bR + 3 ≠ 0 by linarith]; ring
  have hD_1ma_eps : D_tot * ((1 - alpha) * eps) = 9 * (40 * bR - 11) := by
    dsimp only [D_tot, alpha, eps]; field_simp [show bR ≠ 0 by linarith, show 2 * bR + 3 ≠ 0 by linarith]; ring
  have h9_nn : 0 ≤ 9 * (40 * bR - 11) := by linarith
  have h2b_nn : 0 ≤ 2 * bR * (40 * bR - 11) := mul_nonneg (by linarith) (by linarith)
  have h2b9_nn : 0 ≤ (2 * bR - 9) * (40 * bR - 11) := mul_nonneg (by linarith) (by linarith)
  let ψ : ℕ → ℝ := fun w => if w ∈ Ff then 1 + eps else if w ∈ Fw then 1 + alpha * eps else 1
  have hψpos : ∀ w ∈ V, 0 < ψ w := fun w _ => by
    dsimp only [ψ]; split_ifs
    · linarith
    · have : 0 < alpha * eps := mul_pos halpha_pos heps_pos; linarith
    · exact zero_lt_one
  let Z : ℕ → ℝ := fun v => ∑ u ∈ puncture D V v b, ψ u
  -- Exact two-weight expansion `Z v = |P(v, b)| + (1 - α) * ε * |P ∩ Ff| + α * ε * |P ∩ (Ff ∪ Fw)|`!
  have hZeq : ∀ v ∈ V, Z v = ((puncture D V v b).card : ℝ) +
      (1 - alpha) * eps * ((puncture D V v b ∩ Ff).card : ℝ) +
      alpha * eps * ((puncture D V v b ∩ (Ff ∪ Fw)).card : ℝ) := by
    intro v _
    dsimp only [Z, ψ]
    have hsplit : ∀ u ∈ puncture D V v b,
        (if u ∈ Ff then 1 + eps else if u ∈ Fw then 1 + alpha * eps else 1) =
          (1 : ℝ) + (if u ∈ Ff then (1 - alpha) * eps else 0) +
            (if u ∈ Ff ∪ Fw then alpha * eps else 0) := by
      intro u _
      by_cases hf : u ∈ Ff
      · have hnotw : u ∉ Fw := disjoint_left.mp hdisj hf
        rw [ite_eq_left hf, ite_eq_left hf, ite_eq_left (mem_union_left Fw hf)]; ring
      · rw [ite_eq_right hf, ite_eq_right hf]
        by_cases hw : u ∈ Fw
        · rw [ite_eq_left hw, ite_eq_left (mem_union_right Ff hw)]; ring
        · have hnotu : u ∉ Ff ∪ Fw := by simp [hf, hw]
          rw [ite_eq_right hw, ite_eq_right hnotu]; ring
    rw [sum_congr rfl hsplit, sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one,
        ← sum_filter, sum_const, nsmul_eq_mul, ← sum_filter, sum_const, nsmul_eq_mul]
    have hf1 : (puncture D V v b).filter (fun u => u ∈ Ff) = puncture D V v b ∩ Ff := by
      ext u; simp [mem_filter, mem_inter]
    have hf2 : (puncture D V v b).filter (fun u => u ∈ Ff ∪ Fw) = puncture D V v b ∩ (Ff ∪ Fw) := by
      ext u; simp [mem_filter, mem_inter]
    rw [hf1, hf2]; ring
  have hZpos : ∀ v ∈ V, 0 < Z v := fun v hv => by
    rw [hZeq v hv]
    have h1 : (0 : ℝ) < ((puncture D V v b).card : ℝ) := Nat.cast_pos.mpr (hppos v hv)
    have h2 : (0 : ℝ) ≤ (1 - alpha) * eps * ((puncture D V v b ∩ Ff).card : ℝ) :=
      mul_nonneg (mul_nonneg h1ma_pos.le heps_pos.le) (Nat.cast_nonneg _)
    have h3 : (0 : ℝ) ≤ alpha * eps * ((puncture D V v b ∩ (Ff ∪ Fw)).card : ℝ) :=
      mul_nonneg (mul_nonneg halpha_pos.le heps_pos.le) (Nat.cast_nonneg _)
    linarith
  let K : ℕ → ℕ → ℝ := fun v w => if w ∈ puncture D V v b then ψ w / Z v else 0
  have hKnn : ∀ v ∈ V, ∀ w ∈ V, 0 ≤ K v w := fun v hv w hw => by
    dsimp only [K]; split_ifs
    · exact div_nonneg (hψpos w hw).le (hZpos v hv).le
    · exact le_rfl
  have hKsum : ∀ v ∈ V, ∑ w ∈ V, K v w = 1 := by
    intro v hv
    dsimp only [K]; rw [← sum_filter]
    have hflt : V.filter (fun w => w ∈ puncture D V v b) = puncture D V v b := by
      ext w; simp only [mem_filter, and_iff_right_iff_imp]; exact fun hm => puncture_sub hv hm
    rw [hflt, ← sum_div]; exact div_self (hZpos v hv).ne'
  obtain ⟨μ, hnn, hsum, hstat⟩ := exists_markov_stationary ne hKnn hKsum
  let L : ℕ → ℝ := fun v =>
    (((puncture D V v b₂).card : ℝ) - M₂R) + M₁R * (Real.log (Z v / M₁R) - Real.log (ψ v))
  have hglobal : ∑ v ∈ V, μ v * L v ≤ ((V.card : ℝ) - 1) - ((q * (q + 3) : ℕ) : ℝ) :=
    tilted_global_avg_le_q3 free (by dsimp only [b₂, b]; omega)
      hppos hψpos hnn hsum hstat hM1R_pos (by dsimp only [M₁R, M₂R]; exact_mod_cast hMsum)
  -- Shared local discharge helper: given `(db, db1, own, miss)` and the 6 polynomial certs for a vertex class,
  -- proves `-1 < L v` directly from `HasQ3Profile` (ZERO `nlinarith`!)!
  have hdischarge : ∀ (v : ℕ) (hv : v ∈ V) (db db1 own miss : ℕ) (dbR db1R ownR missR : ℝ)
      (hdb : dbR = (db : ℝ)) (hdb1 : db1R = (db1 : ℝ)) (hown : ownR = (own : ℝ)) (hmiss : missR = (miss : ℝ))
      (hdb_nn : 0 ≤ dbR) (hown_nn : 0 ≤ ownR) (hmiss_ub : missR ≤ bR + 5)
      (PN : ℝ) (hPN : PN = D_tot * (M₁R * ψ v))
      (hprof : HasQ3Profile D V Ff Fw q db db1 own miss v)
      (hexc : ∀ c : ℝ, 0 ≤ c → c ≤ bR - 1 →
        let ZN := D_tot * (M₁R + (dbR + 1) - c) + (2 * bR * (40 * bR - 11)) * (ownR + (2 * bR + 2) * c - missR)
        let A := db1R - c + 1
        0 < A * (ZN + PN) + 2 * M₁R * (ZN - PN) ∧ 0 < A * (2 * ZN * PN) + M₁R * (ZN ^ 2 - PN ^ 2))
      (hexc_pt :
        let ZN := D_tot * (M₁R + (dbR + 1) - (bR - 1)) + (2 * bR * (40 * bR - 11)) * (ownR + (2 * bR + 2) * bR - missR)
        let A := db1R - bR + 1
        0 < A * (ZN + PN) + 2 * M₁R * (ZN - PN) ∧ 0 < A * (2 * ZN * PN) + M₁R * (ZN ^ 2 - PN ^ 2))
      (hI1 : ∀ c : ℝ, 0 ≤ c → 2 * c ≤ bR + 1 →
        let ZN := D_tot * (M₁R + dbR - c) + (2 * bR * (40 * bR - 11)) * (ownR + (2 * bR + 2) * c - missR)
        let A := db1R - c + 1
        0 < A * (ZN + PN) + 2 * M₁R * (ZN - PN) ∧ 0 < A * (2 * ZN * PN) + M₁R * (ZN ^ 2 - PN ^ 2))
      (hI2 : ∀ c : ℝ, bR + 1 ≤ 2 * c → 3 * c ≤ 2 * bR + 2 →
        let ZN := D_tot * (M₁R + dbR - c) +
          (2 * bR * (40 * bR - 11)) * (ownR + (2 * bR + 3) * c - (bR + 1 - c) - missR) -
          9 * (40 * bR - 11) * (2 * c - bR - 1)
        let A := db1R - c + 1
        0 < A * (ZN + PN) + 2 * M₁R * (ZN - PN) ∧ 0 < A * (2 * ZN * PN) + M₁R * (ZN ^ 2 - PN ^ 2))
      (hI3 : ∀ c : ℝ, 2 * bR + 2 ≤ 3 * c → c ≤ bR - 1 →
        let ZN := D_tot * (M₁R + dbR - c) +
          (2 * bR * (40 * bR - 11)) * (ownR + (2 * bR + 3) * c - (bR + 1 - c) - missR) -
          9 * (40 * bR - 11) * (bR + 1 - c)
        let A := db1R - c + 1
        0 < A * (ZN + PN) + 2 * M₁R * (ZN - PN) ∧ 0 < A * (2 * ZN * PN) + M₁R * (ZN ^ 2 - PN ^ 2))
      (hpt :
        let ZN := D_tot * (M₁R + dbR - (bR - 1)) +
          (2 * bR * (40 * bR - 11)) * (ownR + (2 * bR + 3) * bR - 1 - missR) - 9 * (40 * bR - 11)
        let A := db1R - bR + 1
        0 < A * (ZN + PN) + 2 * M₁R * (ZN - PN) ∧ 0 < A * (2 * ZN * PN) + M₁R * (ZN ^ 2 - PN ^ 2)),
      -1 < L v := by
    intro v hv db db1 own miss dbR db1R ownR missR hdb hdb1 hown hmiss hdb_nn hown_nn hmiss_ub
      PN hPN hprof hexc hexc_pt hI1 hI2 hI3 hpt
    have hZlb_pos_main : ∀ c : ℝ, 0 ≤ c → c ≤ bR →
        0 < D_tot * (M₁R + dbR - c) + (2 * bR * (40 * bR - 11)) * (ownR + (2 * bR + 2) * c - missR) -
          9 * (40 * bR - 11) * (bR + 1) := by
      intro c hc0 hc1
      rw [hM1R_eq]; dsimp only [D_tot]
      exact zlb_universal_pos hbR38 hc0 hc1 hdb_nn hown_nn hmiss_ub
    have hZlb_pos_exc : ∀ c : ℝ, 0 ≤ c → c ≤ bR →
        0 < D_tot * (M₁R + (dbR + 1) - c) +
          (2 * bR * (40 * bR - 11)) * (ownR + (2 * bR + 2) * c - missR) := by
      intro c hc0 hc1
      have hbase := hZlb_pos_main c hc0 hc1
      have hid : D_tot * (M₁R + (dbR + 1) - c) = D_tot * (M₁R + dbR - c) + D_tot := by ring
      have h9b : 0 ≤ 9 * (40 * bR - 11) * (bR + 1) := mul_nonneg h9_nn (by linarith)
      linarith
    have hD_Z : D_tot * Z v = D_tot * ((puncture D V v b).card : ℝ) +
        9 * (40 * bR - 11) * ((puncture D V v b ∩ Ff).card : ℝ) +
        (2 * bR - 9) * (40 * bR - 11) * ((puncture D V v b ∩ (Ff ∪ Fw)).card : ℝ) := by
      rw [hZeq v hv]; linear_combination
        ((puncture D V v b ∩ Ff).card : ℝ) * hD_1ma_eps +
        ((puncture D V v b ∩ (Ff ∪ Fw)).card : ℝ) * hD_aeps
    have hFf_le_FW : ((puncture D V v b ∩ Ff).card : ℝ) ≤ ((puncture D V v b ∩ (Ff ∪ Fw)).card : ℝ) := by
      exact_mod_cast card_le_card (inter_subset_inter Subset.rfl subset_union_left)
    have hDZ_naive : ∀ (pb_lb f_lb : ℝ),
        pb_lb ≤ ((puncture D V v b).card : ℝ) → f_lb ≤ ((puncture D V v b ∩ Ff).card : ℝ) →
        D_tot * pb_lb + (2 * bR * (40 * bR - 11)) * f_lb ≤ D_tot * Z v := by
      intro pb_lb f_lb h1 h2
      rw [hD_Z]
      have h3 : f_lb ≤ ((puncture D V v b ∩ (Ff ∪ Fw)).card : ℝ) := h2.trans hFf_le_FW
      have hlin1 := mul_le_mul_of_nonneg_left h1 hD_pos.le
      have hlin2 := mul_le_mul_of_nonneg_left h2 h9_nn
      have hlin3 := mul_le_mul_of_nonneg_left h3 h2b9_nn
      have hid : (2 * bR * (40 * bR - 11)) * f_lb =
          9 * (40 * bR - 11) * f_lb + (2 * bR - 9) * (40 * bR - 11) * f_lb := by ring
      linarith
    have hq1R : (q : ℝ) + 1 = 2 * bR + 2 := by dsimp only [bR]; rw [hq_eq]; push_cast; ring
    have hq2R : (q : ℝ) + 2 = 2 * bR + 3 := by dsimp only [bR]; rw [hq_eq]; push_cast; ring
    have hq3R : ((q - 3 : ℕ) : ℝ) = 2 * bR - 2 := by
      dsimp only [bR]; rw [Nat.cast_sub (by omega)]; rw [hq_eq]; push_cast; ring
    have hM1_cast : (r : ℝ) * (b : ℝ) = M₁R := by dsimp only [M₁R, M₁]; push_cast; ring
    have hM2_cast : (r : ℝ) * ((b : ℝ) + 1) = M₂R := by dsimp only [M₂R, M₂, b₂]; push_cast; ring
    unfold HasQ3Profile at hprof; dsimp only at hprof
    rcases hprof with ⟨c1, c2, hc1_le, hc12, hc2_le, hFf, hpb, hpb1⟩ |
      ⟨c1, c2, hc1_le, hc12, hc2_le, hFf, hFW, hpb, hpb1⟩ |
      ⟨c1, c2, m, hc1_le, hc12, hc2_le, hm0, hmpos, hFf, hFW, hpb, hpb1⟩
    · -- Bypass A (`ExcessBOnly`)
      set c1R : ℝ := (c1 : ℝ); set c2R : ℝ := (c2 : ℝ)
      have hc1_lb : M₁R + (dbR + 1) - c1R ≤ ((puncture D V v b).card : ℝ) := by
        have h1 := nat_sub_cast_ge (r * b + db + 1) c1
        have h2 : ((r * b + db + 1 - c1 : ℕ) : ℝ) ≤ ((puncture D V v b).card : ℝ) := by exact_mod_cast hpb
        push_cast at h1; rw [hM1_cast] at h1; dsimp only [c1R]; rw [hdb]; linarith
      have hc2_lb : db1R - c2R ≤ ((puncture D V v b₂).card : ℝ) - M₂R := by
        have h1 := nat_sub_cast_ge (r * (b + 1) + db1) c2
        have h2 : ((r * (b + 1) + db1 - c2 : ℕ) : ℝ) ≤ ((puncture D V v b₂).card : ℝ) := by exact_mod_cast hpb1
        push_cast at h1; rw [hM2_cast] at h1; dsimp only [c2R]; rw [hdb1]; linarith
      have hf_lb : ownR + (2 * bR + 2) * c2R - missR ≤ ((puncture D V v b ∩ Ff).card : ℝ) := by
        have h1 := nat_sub_cast_ge (own + (q + 1) * c2) miss
        have h2 : ((own + (q + 1) * c2 - miss : ℕ) : ℝ) ≤ ((puncture D V v b ∩ Ff).card : ℝ) := by exact_mod_cast hFf
        push_cast at h1; rw [hq1R] at h1; dsimp only [c2R]; rw [hown, hmiss]; linarith
      by_cases hc2_eq_b : c2 = b
      · have hc1_eq : c1 = b - 1 := by omega
        have hc1R_eq : c1R = bR - 1 := by dsimp only [c1R, bR]; rw [hc1_eq, Nat.cast_sub (by omega)]; push_cast; ring
        have hc2R_eq : c2R = bR := by dsimp only [c2R, bR]; rw [hc2_eq_b]
        rw [hc1R_eq] at hc1_lb; rw [hc2R_eq] at hc2_lb hf_lb
        have hZN_le := hDZ_naive _ _ hc1_lb hf_lb
        have hZN_pos : 0 < D_tot * (M₁R + (dbR + 1) - (bR - 1)) +
            (2 * bR * (40 * bR - 11)) * (ownR + (2 * bR + 2) * bR - missR) := by
          have hbase := hZlb_pos_exc bR (by linarith) le_rfl
          have hid : D_tot * (M₁R + (dbR + 1) - (bR - 1)) = D_tot * (M₁R + (dbR + 1) - bR) + D_tot := by ring
          linarith
        have hstep := log_tilted_pos_of_scaled hM1R_pos (hZpos v hv) (hψpos v hv) hD_pos
          hZN_pos hZN_le hPN hexc_pt.1 hexc_pt.2
        dsimp only [L]; linarith
      · have hc2_le' : c2 ≤ b - 1 := by omega
        have hc2R0 : 0 ≤ c2R := Nat.cast_nonneg c2
        have hc2R_le : c2R ≤ bR - 1 := by
          have : (c2 : ℝ) ≤ ((b - 1 : ℕ) : ℝ) := by exact_mod_cast hc2_le'
          rw [Nat.cast_sub (by omega)] at this; push_cast at this; exact this
        have hc1_le_c2 : c1R ≤ c2R := Nat.cast_le.mpr hc12
        have hc1_lb' : M₁R + (dbR + 1) - c2R ≤ ((puncture D V v b).card : ℝ) := by linarith
        have hZN_le := hDZ_naive _ _ hc1_lb' hf_lb
        have hZN_pos := hZlb_pos_exc c2R hc2R0 (by linarith)
        have hc_cert := hexc c2R hc2R0 hc2R_le
        have hstep := log_tilted_pos_of_scaled hM1R_pos (hZpos v hv) (hψpos v hv) hD_pos
          hZN_pos hZN_le hPN hc_cert.1 hc_cert.2
        dsimp only [L]; linarith
    · -- Bypass B (`WideFan4`): reduces in 5 lines to Bypass A via `wideFan_tilt_ge_one`!
      set c1R : ℝ := (c1 : ℝ); set c2R : ℝ := (c2 : ℝ)
      have hc1_lb : M₁R + dbR - c1R ≤ ((puncture D V v b).card : ℝ) := by
        have h1 := nat_sub_cast_ge (r * b + db) c1
        have h2 : ((r * b + db - c1 : ℕ) : ℝ) ≤ ((puncture D V v b).card : ℝ) := by exact_mod_cast hpb
        push_cast at h1; rw [hM1_cast] at h1; dsimp only [c1R]; rw [hdb]; linarith
      have hc2_lb : db1R - c2R ≤ ((puncture D V v b₂).card : ℝ) - M₂R := by
        have h1 := nat_sub_cast_ge (r * (b + 1) + db1) c2
        have h2 : ((r * (b + 1) + db1 - c2 : ℕ) : ℝ) ≤ ((puncture D V v b₂).card : ℝ) := by exact_mod_cast hpb1
        push_cast at h1; rw [hM2_cast] at h1; dsimp only [c2R]; rw [hdb1]; linarith
      have hf_lb : ownR + (2 * bR + 2) * c2R - missR ≤ ((puncture D V v b ∩ Ff).card : ℝ) := by
        have h1 := nat_sub_cast_ge (own + (q + 1) * c2) miss
        have h2 : ((own + (q + 1) * c2 - miss : ℕ) : ℝ) ≤ ((puncture D V v b ∩ Ff).card : ℝ) := by exact_mod_cast hFf
        push_cast at h1; rw [hq1R] at h1; dsimp only [c2R]; rw [hown, hmiss]; linarith
      have hfw_lb : ownR + (2 * bR + 2) * c2R + (2 * bR - 2) - missR ≤ ((puncture D V v b ∩ (Ff ∪ Fw)).card : ℝ) := by
        have h1 := nat_sub_cast_ge (own + (q + 1) * c2 + (q - 3)) miss
        have h2 : ((own + (q + 1) * c2 + (q - 3) - miss : ℕ) : ℝ) ≤ ((puncture D V v b ∩ (Ff ∪ Fw)).card : ℝ) := by
          exact_mod_cast hFW
        rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, hq3R] at h1
        push_cast at h1; rw [hq1R] at h1; dsimp only [c2R]; rw [hown, hmiss]; linarith
      have hDZ_wide : D_tot * (M₁R + (dbR + 1) - c1R) +
          (2 * bR * (40 * bR - 11)) * (ownR + (2 * bR + 2) * c2R - missR) ≤ D_tot * Z v := by
        rw [hD_Z]
        have h1 := mul_le_mul_of_nonneg_left hc1_lb hD_pos.le
        have h2 := mul_le_mul_of_nonneg_left hf_lb h9_nn
        have h3 := mul_le_mul_of_nonneg_left hfw_lb h2b9_nn
        have hw1 := wideFan_tilt_ge_one hbR38
        have hid : D_tot * (M₁R + (dbR + 1) - c1R) + (2 * bR * (40 * bR - 11)) * (ownR + (2 * bR + 2) * c2R - missR) =
            D_tot * (M₁R + dbR - c1R) + 9 * (40 * bR - 11) * (ownR + (2 * bR + 2) * c2R - missR) +
            (2 * bR - 9) * (40 * bR - 11) * (ownR + (2 * bR + 2) * c2R - missR) + D_tot := by ring
        have hid2 : (2 * bR - 9) * (40 * bR - 11) * (ownR + (2 * bR + 2) * c2R + (2 * bR - 2) - missR) =
            (2 * bR - 9) * (40 * bR - 11) * (ownR + (2 * bR + 2) * c2R - missR) +
            (2 * bR - 2) * (2 * bR - 9) * (40 * bR - 11) := by ring
        dsimp only [D_tot] at hid hw1 ⊢; linarith
      by_cases hc2_eq_b : c2 = b
      · have hc1_eq : c1 = b - 1 := by omega
        have hc1R_eq : c1R = bR - 1 := by dsimp only [c1R, bR]; rw [hc1_eq, Nat.cast_sub (by omega)]; push_cast; ring
        have hc2R_eq : c2R = bR := by dsimp only [c2R, bR]; rw [hc2_eq_b]
        rw [hc1R_eq, hc2R_eq] at hDZ_wide; rw [hc2R_eq] at hc2_lb
        have hZN_pos : 0 < D_tot * (M₁R + (dbR + 1) - (bR - 1)) +
            (2 * bR * (40 * bR - 11)) * (ownR + (2 * bR + 2) * bR - missR) := by
          have hbase := hZlb_pos_exc bR (by linarith) le_rfl
          have hid : D_tot * (M₁R + (dbR + 1) - (bR - 1)) = D_tot * (M₁R + (dbR + 1) - bR) + D_tot := by ring
          linarith
        have hstep := log_tilted_pos_of_scaled hM1R_pos (hZpos v hv) (hψpos v hv) hD_pos
          hZN_pos hDZ_wide hPN hexc_pt.1 hexc_pt.2
        dsimp only [L]; linarith
      · have hc2_le' : c2 ≤ b - 1 := by omega
        have hc2R0 : 0 ≤ c2R := Nat.cast_nonneg c2
        have hc2R_le : c2R ≤ bR - 1 := by
          have : (c2 : ℝ) ≤ ((b - 1 : ℕ) : ℝ) := by exact_mod_cast hc2_le'
          rw [Nat.cast_sub (by omega)] at this; push_cast at this; exact this
        have hc1_le_c2 : c1R ≤ c2R := Nat.cast_le.mpr hc12
        have hZN_le : D_tot * (M₁R + (dbR + 1) - c2R) +
            (2 * bR * (40 * bR - 11)) * (ownR + (2 * bR + 2) * c2R - missR) ≤ D_tot * Z v := by
          have : D_tot * (M₁R + (dbR + 1) - c2R) ≤ D_tot * (M₁R + (dbR + 1) - c1R) :=
            mul_le_mul_of_nonneg_left (by linarith) hD_pos.le
          linarith
        have hZN_pos := hZlb_pos_exc c2R hc2R0 (by linarith)
        have hc_cert := hexc c2R hc2R0 hc2R_le
        have hstep := log_tilted_pos_of_scaled hM1R_pos (hZpos v hv) (hψpos v hv) hD_pos
          hZN_pos hZN_le hPN hc_cert.1 hc_cert.2
        dsimp only [L]; linarith
    · -- Main Strict `E = 0`: split cleanly into `I1`, `I2`, `I3`, and point `(b - 1, b)`!
      set c1R : ℝ := (c1 : ℝ); set c2R : ℝ := (c2 : ℝ); set mR : ℝ := (m : ℝ)
      set m2 := min m (c2 - m); set m2R : ℝ := (m2 : ℝ)
      have hc1_lb : M₁R + dbR - c1R ≤ ((puncture D V v b).card : ℝ) := by
        have h1 := nat_sub_cast_ge (r * b + db) c1
        have h2 : ((r * b + db - c1 : ℕ) : ℝ) ≤ ((puncture D V v b).card : ℝ) := by exact_mod_cast hpb
        push_cast at h1; rw [hM1_cast] at h1; dsimp only [c1R]; rw [hdb]; linarith
      have hc2_lb : db1R - c2R ≤ ((puncture D V v b₂).card : ℝ) - M₂R := by
        have h1 := nat_sub_cast_ge (r * (b + 1) + db1) c2
        have h2 : ((r * (b + 1) + db1 - c2 : ℕ) : ℝ) ≤ ((puncture D V v b₂).card : ℝ) := by exact_mod_cast hpb1
        push_cast at h1; rw [hM2_cast] at h1; dsimp only [c2R]; rw [hdb1]; linarith
      have hm_le_c2 : m ≤ c2 := by
        by_cases h0 : c2 = 0
        · rw [hm0 h0]; omega
        · exact (hmpos (by omega)).2.1
      have hm2_le_m : m2R ≤ mR := Nat.cast_le.mpr (Nat.min_le_left m (c2 - m))
      have hm2_le_cm : m2R ≤ c2R - mR := by
        have h : m2 ≤ c2 - m := Nat.min_le_right m (c2 - m)
        have hR : m2R ≤ ((c2 - m : ℕ) : ℝ) := Nat.cast_le.mpr h
        rw [Nat.cast_sub hm_le_c2] at hR; exact hR
      have hm_sum_le : mR ≤ bR + 1 - c2R := by
        by_cases h0 : c2 = 0
        · have : m = 0 := hm0 h0
          dsimp only [mR, c2R]; rw [this, h0]; push_cast; linarith
        · have h : m + c2 ≤ b + 1 := (hmpos (by omega)).2.2
          have hR : mR + c2R ≤ bR + 1 := by dsimp only [mR, c2R, bR]; exact_mod_cast h
          linarith
      have hFf_lb : ownR + (2 * bR + 3) * c2R - mR - m2R - missR ≤ ((puncture D V v b ∩ Ff).card : ℝ) := by
        have h1 := nat_sub_cast_ge (own + (q + 2) * c2 - m - m2) miss
        have h2 := nat_sub_cast_ge (own + (q + 2) * c2 - m) m2
        have h3 := nat_sub_cast_ge (own + (q + 2) * c2) m
        have h4 : ((own + (q + 2) * c2 - m - m2 - miss : ℕ) : ℝ) ≤ ((puncture D V v b ∩ Ff).card : ℝ) := by
          exact_mod_cast hFf
        push_cast at h3; rw [hq2R] at h3; dsimp only [c2R, mR, m2R]; rw [hown, hmiss]; linarith
      have hFW_lb : ownR + (2 * bR + 3) * c2R - mR - missR ≤ ((puncture D V v b ∩ (Ff ∪ Fw)).card : ℝ) := by
        have h1 := nat_sub_cast_ge (own + (q + 2) * c2 - m) miss
        have h2 := nat_sub_cast_ge (own + (q + 2) * c2) m
        have h3 : ((own + (q + 2) * c2 - m - miss : ℕ) : ℝ) ≤ ((puncture D V v b ∩ (Ff ∪ Fw)).card : ℝ) := by
          exact_mod_cast hFW
        push_cast at h2; rw [hq2R] at h2; dsimp only [c2R, mR]; rw [hown, hmiss]; linarith
      have hDZ_main : D_tot * (M₁R + dbR - c1R) +
          (2 * bR * (40 * bR - 11)) * (ownR + (2 * bR + 3) * c2R - mR - missR) -
          9 * (40 * bR - 11) * m2R ≤ D_tot * Z v := by
        rw [hD_Z]
        have h1 := mul_le_mul_of_nonneg_left hc1_lb hD_pos.le
        have h2 := mul_le_mul_of_nonneg_left hFf_lb h9_nn
        have h3 := mul_le_mul_of_nonneg_left hFW_lb h2b9_nn
        have hid : (2 * bR * (40 * bR - 11)) * (ownR + (2 * bR + 3) * c2R - mR - missR) -
            9 * (40 * bR - 11) * m2R =
            9 * (40 * bR - 11) * (ownR + (2 * bR + 3) * c2R - mR - m2R - missR) +
            (2 * bR - 9) * (40 * bR - 11) * (ownR + (2 * bR + 3) * c2R - mR - missR) := by ring
        linarith
      -- Split on `c2 = b` (point) vs `c2 ≤ b - 1` (`I1`, `I2`, `I3`):
      by_cases hc2_eq_b : c2 = b
      · have hc1_eq : c1 = b - 1 := by omega
        have hc1R_eq : c1R = bR - 1 := by dsimp only [c1R, bR]; rw [hc1_eq, Nat.cast_sub (by omega)]; push_cast; ring
        have hc2R_eq : c2R = bR := by dsimp only [c2R, bR]; rw [hc2_eq_b]
        rw [hc1R_eq, hc2R_eq] at hDZ_main; rw [hc2R_eq] at hm_sum_le hc2_lb
        have hm1_le : mR ≤ 1 := by linarith
        have hm2_le1 : m2R ≤ 1 := by linarith
        have hZN_le : D_tot * (M₁R + dbR - (bR - 1)) +
            (2 * bR * (40 * bR - 11)) * (ownR + (2 * bR + 3) * bR - 1 - missR) -
            9 * (40 * bR - 11) ≤ D_tot * Z v := by
          have h1 : (2 * bR * (40 * bR - 11)) * (ownR + (2 * bR + 3) * bR - 1 - missR) ≤
              (2 * bR * (40 * bR - 11)) * (ownR + (2 * bR + 3) * bR - mR - missR) :=
            mul_le_mul_of_nonneg_left (by linarith) h2b_nn
          have h2 : 9 * (40 * bR - 11) * m2R ≤ 9 * (40 * bR - 11) := by
            simpa only [mul_one] using mul_le_mul_of_nonneg_left hm2_le1 h9_nn
          linarith
        have hZN_pos : 0 < D_tot * (M₁R + dbR - (bR - 1)) +
            (2 * bR * (40 * bR - 11)) * (ownR + (2 * bR + 3) * bR - 1 - missR) - 9 * (40 * bR - 11) := by
          have hbase := hZlb_pos_main bR (by linarith) le_rfl
          have h1 : D_tot * (M₁R + dbR - bR) ≤ D_tot * (M₁R + dbR - (bR - 1)) :=
            mul_le_mul_of_nonneg_left (by linarith) hD_pos.le
          have h2 : (2 * bR * (40 * bR - 11)) * (ownR + (2 * bR + 2) * bR - missR) ≤
              (2 * bR * (40 * bR - 11)) * (ownR + (2 * bR + 3) * bR - 1 - missR) :=
            mul_le_mul_of_nonneg_left (by linarith) h2b_nn
          have h3 : 9 * (40 * bR - 11) ≤ 9 * (40 * bR - 11) * (bR + 1) := by
            simpa only [mul_one] using mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) ≤ bR + 1) h9_nn
          linarith
        have hstep := log_tilted_pos_of_scaled hM1R_pos (hZpos v hv) (hψpos v hv) hD_pos
          hZN_pos hZN_le hPN hpt.1 hpt.2
        dsimp only [L]; linarith
      · have hc2_le' : c2 ≤ b - 1 := by omega
        have hc2R0 : 0 ≤ c2R := Nat.cast_nonneg c2
        have hc2R_le : c2R ≤ bR - 1 := by
          have : (c2 : ℝ) ≤ ((b - 1 : ℕ) : ℝ) := by exact_mod_cast hc2_le'
          rw [Nat.cast_sub (by omega)] at this; push_cast at this; exact this
        have hc1_le_c2 : c1R ≤ c2R := Nat.cast_le.mpr hc12
        have hDZ_c2 : D_tot * (M₁R + dbR - c2R) +
            (2 * bR * (40 * bR - 11)) * (ownR + (2 * bR + 3) * c2R - mR - missR) -
            9 * (40 * bR - 11) * m2R ≤ D_tot * Z v := by
          have : D_tot * (M₁R + dbR - c2R) ≤ D_tot * (M₁R + dbR - c1R) :=
            mul_le_mul_of_nonneg_left (by linarith) hD_pos.le
          linarith
        -- Split into I1 (`2 * c2 ≤ b + 1`), I2 (`b + 1 ≤ 2 * c2 ∧ 3 * c2 ≤ 2 * b + 2`), I3 (`2 * b + 2 ≤ 3 * c2`)!
        by_cases hI1_c : 2 * c2R ≤ bR + 1
        · -- Interval I1: `2 * b * m + 9 * m2 ≤ 2 * b * c2` (since `9 ≤ 2 * b` and `m2 ≤ c2 - m`)!
          have hfm_le : (2 * bR * (40 * bR - 11)) * mR + 9 * (40 * bR - 11) * m2R ≤
              (2 * bR * (40 * bR - 11)) * c2R := by
            have h2m : 0 ≤ c2R - mR := by
              have : mR ≤ c2R := Nat.cast_le.mpr hm_le_c2
              linarith
            have hle1 : 9 * (40 * bR - 11) * m2R ≤ 9 * (40 * bR - 11) * (c2R - mR) :=
              mul_le_mul_of_nonneg_left hm2_le_cm h9_nn
            have hcoef : 9 * (40 * bR - 11) ≤ 2 * bR * (40 * bR - 11) :=
              mul_le_mul_of_nonneg_right (by linarith) (by linarith)
            have hle2 : 9 * (40 * bR - 11) * (c2R - mR) ≤ 2 * bR * (40 * bR - 11) * (c2R - mR) :=
              mul_le_mul_of_nonneg_right hcoef h2m
            have hid : 2 * bR * (40 * bR - 11) * (c2R - mR) + (2 * bR * (40 * bR - 11)) * mR =
                (2 * bR * (40 * bR - 11)) * c2R := by ring
            linarith
          have hZN_le : D_tot * (M₁R + dbR - c2R) +
              (2 * bR * (40 * bR - 11)) * (ownR + (2 * bR + 2) * c2R - missR) ≤ D_tot * Z v := by
            have hid : (2 * bR * (40 * bR - 11)) * (ownR + (2 * bR + 3) * c2R - mR - missR) -
                (2 * bR * (40 * bR - 11)) * (ownR + (2 * bR + 2) * c2R - missR) =
                (2 * bR * (40 * bR - 11)) * c2R - (2 * bR * (40 * bR - 11)) * mR := by ring
            linarith
          have hZN_pos : 0 < D_tot * (M₁R + dbR - c2R) +
              (2 * bR * (40 * bR - 11)) * (ownR + (2 * bR + 2) * c2R - missR) := by
            have hbase := hZlb_pos_main c2R hc2R0 (by linarith)
            have h9b : 0 ≤ 9 * (40 * bR - 11) * (bR + 1) := mul_nonneg h9_nn (by linarith)
            linarith
          have hc_cert := hI1 c2R hc2R0 hI1_c
          have hstep := log_tilted_pos_of_scaled hM1R_pos (hZpos v hv) (hψpos v hv) hD_pos
            hZN_pos hZN_le hPN hc_cert.1 hc_cert.2
          dsimp only [L]; linarith
        · by_cases hI2_c : 3 * c2R ≤ 2 * bR + 2
          · -- Interval I2: `2 * b * m + 9 * m2 ≤ 2 * b * (b + 1 - c2) + 9 * (2 * c2 - b - 1)`!
            have hfm_le : (2 * bR * (40 * bR - 11)) * mR + 9 * (40 * bR - 11) * m2R ≤
                (2 * bR * (40 * bR - 11)) * (bR + 1 - c2R) + 9 * (40 * bR - 11) * (2 * c2R - bR - 1) := by
              have h1 : 9 * (40 * bR - 11) * m2R ≤ 9 * (40 * bR - 11) * (c2R - mR) :=
                mul_le_mul_of_nonneg_left hm2_le_cm h9_nn
              have h2 : (2 * bR - 9) * (40 * bR - 11) * mR ≤ (2 * bR - 9) * (40 * bR - 11) * (bR + 1 - c2R) :=
                mul_le_mul_of_nonneg_left hm_sum_le h2b9_nn
              have hidL : (2 * bR * (40 * bR - 11)) * mR =
                  (2 * bR - 9) * (40 * bR - 11) * mR + 9 * (40 * bR - 11) * mR := by ring
              have hidR : 9 * (40 * bR - 11) * (c2R - mR) + 9 * (40 * bR - 11) * mR +
                  (2 * bR - 9) * (40 * bR - 11) * (bR + 1 - c2R) =
                  (2 * bR * (40 * bR - 11)) * (bR + 1 - c2R) + 9 * (40 * bR - 11) * (2 * c2R - bR - 1) := by ring
              linarith
            have hZN_le : D_tot * (M₁R + dbR - c2R) +
                (2 * bR * (40 * bR - 11)) * (ownR + (2 * bR + 3) * c2R - (bR + 1 - c2R) - missR) -
                9 * (40 * bR - 11) * (2 * c2R - bR - 1) ≤ D_tot * Z v := by
              have hid : (2 * bR * (40 * bR - 11)) * (ownR + (2 * bR + 3) * c2R - mR - missR) -
                  (2 * bR * (40 * bR - 11)) * (ownR + (2 * bR + 3) * c2R - (bR + 1 - c2R) - missR) =
                  (2 * bR * (40 * bR - 11)) * (bR + 1 - c2R) - (2 * bR * (40 * bR - 11)) * mR := by ring
              linarith
            have hZN_pos : 0 < D_tot * (M₁R + dbR - c2R) +
                (2 * bR * (40 * bR - 11)) * (ownR + (2 * bR + 3) * c2R - (bR + 1 - c2R) - missR) -
                9 * (40 * bR - 11) * (2 * c2R - bR - 1) := by
              have hbase := hZlb_pos_main c2R hc2R0 (by linarith)
              have hcmp1 : (2 * bR * (40 * bR - 11)) * (ownR + (2 * bR + 2) * c2R - missR) ≤
                  (2 * bR * (40 * bR - 11)) * (ownR + (2 * bR + 3) * c2R - (bR + 1 - c2R) - missR) :=
                mul_le_mul_of_nonneg_left (by linarith) h2b_nn
              have hcmp2 : 9 * (40 * bR - 11) * (2 * c2R - bR - 1) ≤ 9 * (40 * bR - 11) * (bR + 1) :=
                mul_le_mul_of_nonneg_left (by linarith) h9_nn
              linarith
            have hc_cert := hI2 c2R (by linarith) hI2_c
            have hstep := log_tilted_pos_of_scaled hM1R_pos (hZpos v hv) (hψpos v hv) hD_pos
              hZN_pos hZN_le hPN hc_cert.1 hc_cert.2
            dsimp only [L]; linarith
          · -- Interval I3: `2 * b * m + 9 * m2 ≤ (2 * b + 9) * (b + 1 - c2)`!
            have hfm_le : (2 * bR * (40 * bR - 11)) * mR + 9 * (40 * bR - 11) * m2R ≤
                (2 * bR * (40 * bR - 11)) * (bR + 1 - c2R) + 9 * (40 * bR - 11) * (bR + 1 - c2R) := by
              have h1 : (2 * bR * (40 * bR - 11)) * mR ≤ (2 * bR * (40 * bR - 11)) * (bR + 1 - c2R) :=
                mul_le_mul_of_nonneg_left hm_sum_le h2b_nn
              have h2 : 9 * (40 * bR - 11) * m2R ≤ 9 * (40 * bR - 11) * (bR + 1 - c2R) :=
                mul_le_mul_of_nonneg_left (hm2_le_m.trans hm_sum_le) h9_nn
              linarith
            have hZN_le : D_tot * (M₁R + dbR - c2R) +
                (2 * bR * (40 * bR - 11)) * (ownR + (2 * bR + 3) * c2R - (bR + 1 - c2R) - missR) -
                9 * (40 * bR - 11) * (bR + 1 - c2R) ≤ D_tot * Z v := by
              have hid : (2 * bR * (40 * bR - 11)) * (ownR + (2 * bR + 3) * c2R - mR - missR) -
                  (2 * bR * (40 * bR - 11)) * (ownR + (2 * bR + 3) * c2R - (bR + 1 - c2R) - missR) =
                  (2 * bR * (40 * bR - 11)) * (bR + 1 - c2R) - (2 * bR * (40 * bR - 11)) * mR := by ring
              linarith
            have hZN_pos : 0 < D_tot * (M₁R + dbR - c2R) +
                (2 * bR * (40 * bR - 11)) * (ownR + (2 * bR + 3) * c2R - (bR + 1 - c2R) - missR) -
                9 * (40 * bR - 11) * (bR + 1 - c2R) := by
              have hbase := hZlb_pos_main c2R hc2R0 (by linarith)
              have hcmp1 : (2 * bR * (40 * bR - 11)) * (ownR + (2 * bR + 2) * c2R - missR) ≤
                  (2 * bR * (40 * bR - 11)) * (ownR + (2 * bR + 3) * c2R - (bR + 1 - c2R) - missR) :=
                mul_le_mul_of_nonneg_left (by linarith) h2b_nn
              have hcmp2 : 9 * (40 * bR - 11) * (bR + 1 - c2R) ≤ 9 * (40 * bR - 11) * (bR + 1) :=
                mul_le_mul_of_nonneg_left (by linarith) h9_nn
              linarith
            have hc_cert := hI3 c2R (by linarith) hc2R_le
            have hstep := log_tilted_pos_of_scaled hM1R_pos (hZpos v hv) (hψpos v hv) hD_pos
              hZN_pos hZN_le hPN hc_cert.1 hc_cert.2
            dsimp only [L]; linarith
  -- Apply `hdischarge` to ALL three vertex classes (`F_full`, `F_weak`, `nonfan`)!
  have hlocal : ∀ v ∈ V, -1 < L v := by
    intro v hv
    by_cases hvf : v ∈ Ff
    · have hψ_eq : ψ v = 1 + eps := by dsimp only [ψ]; exact ite_eq_left hvf
      have hPN_eq : M₁R * (D_tot + 2 * bR * (40 * bR - 11)) = D_tot * (M₁R * ψ v) := by
        rw [hψ_eq]; linear_combination -M₁R * hD_eps
      refine hdischarge v hv (b - 1) b b 0 (bR - 1) bR bR 0
        (by dsimp only [bR]; rw [Nat.cast_sub (by omega)]; push_cast; ring) rfl rfl (by simp)
        (by linarith) (by linarith) (by linarith)
        (M₁R * (D_tot + 2 * bR * (40 * bR - 11))) hPN_eq (hfull v hvf)
        (fun c hc0 hc1 => by rw [hM1R_eq]; dsimp only [D_tot]; exact cert_full_exc hbR38 hc0 hc1)
        (by rw [hM1R_eq]; dsimp only [D_tot]; exact cert_full_exc_pt hbR38)
        (fun c hc0 hc1 => by rw [hM1R_eq]; dsimp only [D_tot]; exact cert_full_I1 hbR38 hc0 hc1)
        (fun c hc0 hc1 => by rw [hM1R_eq]; dsimp only [D_tot]; exact cert_full_I2 hbR38 hc0 hc1)
        (fun c hc0 hc1 => by rw [hM1R_eq]; dsimp only [D_tot]; exact cert_full_I3 hbR38 hc0 hc1)
        (by rw [hM1R_eq]; dsimp only [D_tot]; exact cert_full_pt hbR38)
    · by_cases hvw : v ∈ Fw
      · have hψ_eq : ψ v = 1 + alpha * eps := by
          dsimp only [ψ]; rw [ite_eq_right hvf, ite_eq_left hvw]
        have hPN_eq : M₁R * (D_tot + (2 * bR - 9) * (40 * bR - 11)) = D_tot * (M₁R * ψ v) := by
          rw [hψ_eq]; linear_combination -M₁R * hD_aeps
        refine hdischarge v hv (b - 4) (b - 3) 0 (b + 5) (bR - 4) (bR - 3) 0 (bR + 5)
          (by dsimp only [bR]; rw [Nat.cast_sub (by omega)]; push_cast; ring)
          (by dsimp only [bR]; rw [Nat.cast_sub (by omega)]; push_cast; ring)
          (by simp) (by dsimp only [bR]; push_cast; ring)
          (by linarith) le_rfl le_rfl
          (M₁R * (D_tot + (2 * bR - 9) * (40 * bR - 11))) hPN_eq (hweak v hvw)
          (fun c hc0 hc1 => by rw [hM1R_eq]; dsimp only [D_tot]; exact cert_weak_exc hbR38 hc0 hc1)
          (by rw [hM1R_eq]; dsimp only [D_tot]; exact cert_weak_exc_pt hbR38)
          (fun c hc0 hc1 => by rw [hM1R_eq]; dsimp only [D_tot]; exact cert_weak_I1 hbR38 hc0 hc1)
          (fun c hc0 hc1 => by rw [hM1R_eq]; dsimp only [D_tot]; exact cert_weak_I2 hbR38 hc0 hc1)
          (fun c hc0 hc1 => by rw [hM1R_eq]; dsimp only [D_tot]; exact cert_weak_I3 hbR38 hc0 hc1)
          (by rw [hM1R_eq]; dsimp only [D_tot]; exact cert_weak_pt hbR38)
      · have hψ_eq : ψ v = 1 := by dsimp only [ψ]; rw [ite_eq_right hvf, ite_eq_right hvw]
        have hPN_eq : M₁R * D_tot = D_tot * (M₁R * ψ v) := by rw [hψ_eq]; ring
        refine hdischarge v hv 0 0 0 0 0 0 0 0 (by simp) (by simp) (by simp) (by simp)
          le_rfl le_rfl (by linarith)
          (M₁R * D_tot) hPN_eq (hnonfan v hv)
          (fun c hc0 hc1 => by rw [hM1R_eq]; dsimp only [D_tot]; exact cert_nonfan_exc hbR38 hc0 hc1)
          (by rw [hM1R_eq]; dsimp only [D_tot]; exact cert_nonfan_exc_pt hbR38)
          (fun c hc0 hc1 => by rw [hM1R_eq]; dsimp only [D_tot]; exact cert_nonfan_I1 hbR38 hc0 hc1)
          (fun c hc0 hc1 => by rw [hM1R_eq]; dsimp only [D_tot]; exact cert_nonfan_I2 hbR38 hc0 hc1)
          (fun c hc0 hc1 => by rw [hM1R_eq]; dsimp only [D_tot]; exact cert_nonfan_I3 hbR38 hc0 hc1)
          (by rw [hM1R_eq]; dsimp only [D_tot]; exact cert_nonfan_pt hbR38)
  -- Sum `-1 < L v` against stationary distribution `μ` (at least one `μ v₀ > 0` since `∑ μ = 1`)!
  have hex_pos : ∃ v0 ∈ V, 0 < μ v0 := by
    by_contra! hall0
    have h0 : ∑ v ∈ V, μ v = 0 := sum_eq_zero fun v hv => le_antisymm (hall0 v hv) (hnn v hv)
    linarith
  obtain ⟨v0, hv0, hμ0⟩ := hex_pos
  have hstrict_sum : -1 < ∑ v ∈ V, μ v * L v := by
    have h1 : ∑ v ∈ V, μ v * (-1 : ℝ) = -1 := by rw [← sum_mul, hsum, one_mul]
    rw [← h1]
    exact sum_lt_sum (fun v hv => mul_le_mul_of_nonneg_left (hlocal v hv).le (hnn v hv))
      ⟨v0, hv0, mul_lt_mul_of_pos_left (hlocal v0 hv0) hμ0⟩
  have hcardR : ((q * (q + 3) : ℕ) : ℝ) < (V.card : ℝ) := by linarith
  exact_mod_cast hcardR

/-- **HEADLINE UNCONDITIONAL ZERO-TABLE THIRD-SUBDIAGONAL ODD-`q` THEOREM (`77 ≤ q` ODD!):**
Every nonempty `q`-free `(q + 3)`-min-out-degree digraph for ANY odd `q ≥ 77` (NO bi-regularity
hypothesis, ZERO `q`-by-`q` lookup tables!) has strictly more than `q * (q + 3)` vertices! -/
theorem chdegAt_subdiag3_odd_ge_77 {q : ℕ} (hq77 : 77 ≤ q) (hodd : Odd q) :
    CHdegAt q (q + 3) := by
  intro D V ne deg free
  classical
  have hodd_mod : q % 2 = 1 := Nat.odd_iff.mp hodd
  obtain ⟨D', hsub, reg'⟩ := exists_outEq deg
  have free' : QFree D' V q := qfree_sub hsub free
  exact ballWalk_tilted_q3_odd hq77 hodd_mod ne free' reg'
    (F_full_disjoint_F_weak D' V q)
    (fun v hv => nonfan_profile_q3_ge_77 hq77 hodd_mod free' reg' hv)
    (fun w hw => F_full_profile_q3_ge_77 hq77 hodd_mod free' reg' hw)
    (fun z hz => F_weak_profile_q3_ge_77 hq77 hodd_mod free' reg' hz)

/-- info: 'LeanCH.Subdiagonal.chdegAt_subdiag3_odd_ge_77' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms chdegAt_subdiag3_odd_ge_77

end LeanCH.Subdiagonal
