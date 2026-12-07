import checkpoints.subdiagonal.RootStratifiedQ2
import checkpoints.subdiagonal.TiltedBallWalk
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Exponentially Tilted Ball-Walk Discharging (`r = q + 2`) & Grand Closure (`395 ≤ q`)
(`checkpoints/subdiagonal/TiltedBallWalkQ2.lean`)

Closes unconditional (non-bi-regular, zero-`TightPair`!) **second-subdiagonal Caccetta–Häggkvist
`CHdegAt q (q + 2)` for ALL `q ≥ 395`** (BOTH odd AND even `q`!) using the exponentially tilted
ball-walk kernel `K_ψ` (`ψ(w) = 1 + ε · 1_{fanN₂}(w)`):

1. **Elementary Log Lower Bounds (`log_ge_half_sub_inv`, `log_one_sub_ge_quad`):**
   Pure MVT proofs of `(x ^ 2 - 1) / (2 * x) ≤ Real.log x` (`0 < x ≤ 1`) and
   `-u - u ^ 2 / (2 * (1 - u)) ≤ Real.log (1 - u)` (`0 ≤ u < 1`), alongside the Padé lower bound
   `2 * y / (2 + y) ≤ Real.log (1 + y)` (`0 ≤ y`).
2. **ALL Odd `q = 2b + 1 ≥ 5` (`ballWalk_tilted_q2_odd`):**
   Standard radii `(b, b + 1)` with exact rational tilt **`ε = 2 / (q + 1) = 1 / (b + 1)`**:
   proves strictly **`-1 < L_ψ(v)` for EVERY vertex `v ∈ V`**, even under consecutive fan drops
   `c₁ ≤ b - 1`, `c₂ ∈ {c₁, c₁ + 1}`, yielding `q * (q + 2) < V.card` with ZERO equality case!
3. **ALL Even `q = 2b ≥ 6` (`ballWalk_tilted_q2_even`):**
   Shifted radii **`(b - 1, b + 1)`** with exact rational tilt **`ε = (4b + 1) / (2b (q + 1))`**:
   proves **`-1 ≤ L_ψ(v)` everywhere**, strictly `> -1` except at the single boundary state
   `(v ∉ fanN₂, c₁ = 0, c₁₊ = 0, c₂ = 1)` where `P(v, b - 1) ∩ fanN₂ = ∅` and
   `(bfs D V v b ∩ fanN₂).Nonempty` — killed in 3 lines by out-closedness of `W = supp(μ)`
   (ZERO `TightPair` needed!).
4. **Grand Unconditional Theorem (`chdegAt_subdiag2_ge_395`):**
   `∀ {q : ℕ}, 395 ≤ q → CHdegAt q (q + 2)`.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace LeanCH.Subdiagonal

open Finset LeanCH.BR.BRq2 LeanCH.BR.BRq3 LeanCH.AboveDiagonal LeanCH.Results

/-! ### 1. Elementary Log Lower Bounds -/

private theorem log_one_add_ge_pade_q2 {y : ℝ} (hy : 0 ≤ y) :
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

/-- Elementary MVT bound `(x ^ 2 - 1) / (2 * x) ≤ Real.log x` for all `0 < x ≤ 1`. -/
theorem log_ge_half_sub_inv {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    (x ^ 2 - 1) / (2 * x) ≤ Real.log x := by
  let g : ℝ → ℝ := fun t => (t * t - 1) / (2 * t) - Real.log t
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivAt g ((t - 1) ^ 2 / (2 * t ^ 2)) t := by
    intro t ht
    have ht0 : (0 : ℝ) < t := ht
    have h2t : 2 * t ≠ 0 := by linarith
    have ha : HasDerivAt (fun s : ℝ => s * s - 1) (1 * t + t * 1) t :=
      ((hasDerivAt_id t).mul (hasDerivAt_id t)).sub_const (1 : ℝ)
    have hb : HasDerivAt (fun s : ℝ => 2 * s) (2 * 1) t := (hasDerivAt_id t).const_mul 2
    have hq := ha.div hb h2t
    have hlog := Real.hasDerivAt_log ht0.ne'
    have hsub := hq.sub hlog
    have heq : ((1 * t + t * 1) * (2 * t) - (t * t - 1) * (2 * 1)) / (2 * t) ^ 2 - t⁻¹ =
        (t - 1) ^ 2 / (2 * t ^ 2) := by
      field_simp [ht0.ne']; ring
    exact heq ▸ hsub
  have hmono : MonotoneOn g (Set.Ioi 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ioi 0)
      (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        have ht0 : (0 : ℝ) < t := interior_subset ht
        rw [(hderiv t ht0).deriv]
        exact div_nonneg (sq_nonneg _) (by positivity))
  have hgx1 : g x ≤ g 1 := hmono hx0 (by norm_num : (0 : ℝ) < 1) hx1
  dsimp only [g] at hgx1
  simp only [mul_one, sub_self, zero_div, Real.log_one] at hgx1
  have hsq : (x ^ 2 - 1) / (2 * x) = (x * x - 1) / (2 * x) := by ring
  linarith

/-- Elementary quadratic-reciprocal lower bound `-u - u ^ 2 / (2 * (1 - u)) ≤ Real.log (1 - u)`
for all `0 ≤ u < 1`. -/
theorem log_one_sub_ge_quad {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    -u - u ^ 2 / (2 * (1 - u)) ≤ Real.log (1 - u) := by
  have h1 : 0 < 1 - u := by linarith
  have hle := log_ge_half_sub_inv h1 (by linarith : 1 - u ≤ 1)
  have heq : -u - u ^ 2 / (2 * (1 - u)) = ((1 - u) ^ 2 - 1) / (2 * (1 - u)) := by
    field_simp [h1.ne']; ring
  linarith

/-! ### 2. Shared Tilted Global Average Inequality (`r = q + 2`) -/

private theorem tilted_global_avg_le {D : CH.Digraph} {V : Finset ℕ} {q b₁ b₂ : ℕ}
    {M₁R M₂R : ℝ} {ψ μ : ℕ → ℝ}
    (free : QFree D V q) (hbsum : b₁ + b₂ = q)
    (hppos : ∀ v ∈ V, 0 < (puncture D V v b₁).card)
    (hψpos : ∀ w ∈ V, 0 < ψ w)
    (hnn : ∀ v ∈ V, 0 ≤ μ v) (hsum : ∑ v ∈ V, μ v = 1)
    (hstat : ∀ w ∈ V, μ w = ∑ v ∈ V, μ v *
      (if w ∈ puncture D V v b₁ then ψ w / (∑ u ∈ puncture D V v b₁, ψ u) else 0))
    (hM1R_pos : 0 < M₁R) (hMsumR : M₁R + M₂R = ((q * (q + 2) : ℕ) : ℝ)) :
    let Z : ℕ → ℝ := fun v => ∑ u ∈ puncture D V v b₁, ψ u
    let L : ℕ → ℝ := fun v =>
      (((puncture D V v b₂).card : ℝ) - M₂R) + M₁R * (Real.log (Z v / M₁R) - Real.log (ψ v))
    ∑ v ∈ V, μ v * L v ≤ ((V.card : ℝ) - 1) - ((q * (q + 2) : ℕ) : ℝ) := by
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
          μ w * (M₁R * Real.log M₁R) := fun w _ => by ring
    rw [sum_congr rfl h1, sum_sub_distrib, ← mul_sum, ← sum_mul, hsum, one_mul]
  have hkl_mul := mul_le_mul_of_nonneg_left hkl hM1R_pos.le
  have hsum_L : ∑ v ∈ V, μ v * L v =
      (∑ v ∈ V, μ v * ((puncture D V v b₂).card : ℝ)) - M₂R +
        ∑ v ∈ V, μ v * (M₁R * (Real.log (Z v / M₁R) - Real.log (ψ v))) := by
    have h1 : ∀ v ∈ V, μ v * L v =
        μ v * ((puncture D V v b₂).card : ℝ) - μ v * M₂R +
          μ v * (M₁R * (Real.log (Z v / M₁R) - Real.log (ψ v))) := fun v _ => by
      dsimp only [L]; ring
    rw [sum_congr rfl h1, sum_add_distrib, sum_sub_distrib, ← sum_mul, hsum, one_mul]
  have hrhs_eq : ∑ w ∈ V, μ w * (((V.card : ℝ) - 1 - ((puncture D V w b₂).card : ℝ)) - M₁R) =
      ((V.card : ℝ) - 1 - M₁R) - ∑ w ∈ V, μ w * ((puncture D V w b₂).card : ℝ) := by
    have h1 : ∀ w ∈ V, μ w * (((V.card : ℝ) - 1 - ((puncture D V w b₂).card : ℝ)) - M₁R) =
        μ w * ((V.card : ℝ) - 1 - M₁R) - μ w * ((puncture D V w b₂).card : ℝ) := fun w _ => by ring
    rw [sum_congr rfl h1, sum_sub_distrib, ← sum_mul, hsum, one_mul]
  linarith only [hsum_L, hlhs_eq, hmid_eq, hkl_mul, hsum_rev, hrhs_eq, hMsumR]

/-! ### 3. Exponentially Tilted Ball-Walk for ALL Odd `q ≥ 5` (`r = q + 2`, ZERO Equality Case!) -/

set_option maxHeartbeats 600000 in
/-- **Exponentially Tilted Ball-Walk Discharging for ALL Odd `q ≥ 5` (`r = q + 2`):**
At standard radii `(b, b + 1)` with exact rational tilt `ε = 2 / (q + 1) = 1 / (b + 1)`, proves
`-1 < L_ψ(v)` STRICTLY at EVERY vertex `v ∈ V` (zero `TightPair` needed!), giving
`q * (q + 2) < V.card`. -/
theorem ballWalk_tilted_q2_odd {D : CH.Digraph} {V fanN : Finset ℕ} {q : ℕ}
    (hq5 : 5 ≤ q) (hodd : q % 2 = 1)
    (ne : V.Nonempty) (free : QFree D V q)
    (reg : ∀ v ∈ V, (outN D V v).card = q + 2)
    (hnonfan : ∀ v ∈ V, v ∉ fanN → ∃ c1 c2 : ℕ,
      c1 ≤ q / 2 - 1 ∧ c1 ≤ c2 ∧ c2 ≤ c1 + 1 ∧
      (q + 1) * c2 ≤ (puncture D V v (q / 2) ∩ fanN).card ∧
      (q + 2) * (q / 2) - c1 ≤ (puncture D V v (q / 2)).card ∧
      (q + 2) * (q / 2 + 1) - c2 ≤ (puncture D V v (q / 2 + 1)).card)
    (hfan : ∀ w ∈ V, w ∈ fanN → ∃ c1 c2 : ℕ,
      c1 ≤ q / 2 - 1 ∧ c1 ≤ c2 ∧ c2 ≤ c1 + 1 ∧
      q / 2 + (q + 1) * c2 ≤ (puncture D V w (q / 2) ∩ fanN).card ∧
      (q + 2) * (q / 2) + (q / 2 - 1) - c1 ≤ (puncture D V w (q / 2)).card ∧
      (q + 2) * (q / 2 + 1) + (q / 2) - c2 ≤ (puncture D V w (q / 2 + 1)).card) :
    q * (q + 2) < V.card := by
  classical
  set b := q / 2
  set b₂ := b + 1
  set r := q + 2
  set M₁ : ℕ := r * b
  set M₂ : ℕ := r * b₂
  have hb2 : 2 ≤ b := by dsimp only [b]; omega
  have hq_eq : q = 2 * b + 1 := by dsimp only [b]; omega
  have hr_eq : r = 2 * b + 3 := by dsimp only [r, b]; omega
  have hMsum : M₁ + M₂ = q * (q + 2) := by
    dsimp only [M₁, M₂, r, b₂]; rw [← Nat.mul_add, show b + (b + 1) = q by omega, Nat.mul_comm]
  have hppos : ∀ v ∈ V, 0 < (puncture D V v b).card := by
    intro v hv
    have h1 : q + 2 ≤ (puncture D V v 1).card := by
      rw [puncture_card, Icc_self, sum_singleton, bfs_one_eq_outN free (by omega) hv, reg v hv]
    have h2 : (puncture D V v 1).card ≤ (puncture D V v b).card := card_le_card (puncture_mono (by omega))
    omega
  set bR : ℝ := (b : ℝ)
  set M₁R : ℝ := (M₁ : ℝ)
  set M₂R : ℝ := (M₂ : ℝ)
  have hbR2 : (2 : ℝ) ≤ bR := by dsimp only [bR]; exact_mod_cast hb2
  have hM1R_eq : M₁R = (2 * bR + 3) * bR := by
    dsimp only [M₁R, M₁, bR]; rw [hr_eq]; push_cast; ring
  have hM1R_pos : (0 : ℝ) < M₁R := by nlinarith only [hbR2, hM1R_eq]
  have hM1_ge_b : b ≤ M₁ := by dsimp only [M₁, r]; nlinarith only [hb2, hq5]
  have hM2_ge_b : b + 1 ≤ M₂ := by dsimp only [M₂, r, b₂]; nlinarith only [hb2, hq5]
  -- Exact rational tilt `ε = 1 / (b + 1) = 2 / (q + 1)`:
  set eps : ℝ := 1 / (bR + 1)
  have heps_pos : 0 < eps := div_pos zero_lt_one (by linarith)
  have heps_qp1 : eps * ((q + 1 : ℕ) : ℝ) = 2 := by
    have hqp1 : ((q + 1 : ℕ) : ℝ) = 2 * (bR + 1) := by dsimp only [bR]; rw [hq_eq]; push_cast; ring
    dsimp only [eps]; rw [hqp1]; field_simp [show bR + 1 ≠ 0 by linarith]
  let ψ : ℕ → ℝ := fun w => if w ∈ fanN then 1 + eps else 1
  have hψpos : ∀ w ∈ V, 0 < ψ w := fun w _ => by dsimp only [ψ]; split_ifs <;> linarith
  let Z : ℕ → ℝ := fun v => ∑ u ∈ puncture D V v b, ψ u
  have hZeq : ∀ v ∈ V, Z v = ((puncture D V v b).card : ℝ) +
      eps * ((puncture D V v b ∩ fanN).card : ℝ) := by
    intro v _
    dsimp only [Z, ψ]
    have hsplit : ∀ u ∈ puncture D V v b,
        (if u ∈ fanN then 1 + eps else 1) = (1 : ℝ) + (if u ∈ fanN then eps else 0) :=
      fun u _ => by split_ifs <;> ring
    rw [sum_congr rfl hsplit, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one,
        ← sum_filter, sum_const, nsmul_eq_mul]
    have hflt : (puncture D V v b).filter (fun u => u ∈ fanN) = puncture D V v b ∩ fanN := by
      ext u; simp [mem_filter, mem_inter]
    rw [hflt]; ring
  have hZpos : ∀ v ∈ V, 0 < Z v := fun v hv => by
    rw [hZeq v hv]
    have h1 : (0 : ℝ) < ((puncture D V v b).card : ℝ) := Nat.cast_pos.mpr (hppos v hv)
    have h2 : (0 : ℝ) ≤ eps * ((puncture D V v b ∩ fanN).card : ℝ) :=
      mul_nonneg heps_pos.le (Nat.cast_nonneg _)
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
  have hglobal : ∑ v ∈ V, μ v * L v ≤ ((V.card : ℝ) - 1) - ((q * (q + 2) : ℕ) : ℝ) :=
    tilted_global_avg_le free (by dsimp only [b₂]; omega)
      hppos hψpos hnn hsum hstat hM1R_pos (by dsimp only [M₁R, M₂R]; exact_mod_cast hMsum)
  -- Strict local lower bound `-1 < L v` at EVERY vertex `v ∈ V`!
  have hlocal : ∀ v ∈ V, -1 < L v := by
    intro v hv
    by_cases hvf : v ∈ fanN
    · -- **Case 1: `v ∈ fanN`** (pure `1 - 1/x` bound suffices for ALL `b ≥ 2`, `c1 ≤ b - 1`, `d1 ∈ {0, 1}`!)
      obtain ⟨c1, c2, hc1_le, hc12, hc2_le, hcf, hpb, hpb2⟩ := hfan v hv hvf
      set d1 := c2 - c1
      have hd1_cases : d1 = 0 ∨ d1 = 1 := by dsimp only [d1]; omega
      have hc2_eq : c2 = c1 + d1 := by dsimp only [d1]; omega
      set c1R : ℝ := (c1 : ℝ)
      set c2R : ℝ := (c2 : ℝ)
      set d1R : ℝ := (d1 : ℝ)
      have hc1R0 : (0 : ℝ) ≤ c1R := Nat.cast_nonneg c1
      have hc2R_eq : c2R = c1R + d1R := by dsimp only [c1R, c2R, d1R]; exact_mod_cast hc2_eq
      set s : ℝ := bR - 1 - c1R
      have hs0 : (0 : ℝ) ≤ s := by
        have h1 : (c1 : ℝ) ≤ ((b - 1 : ℕ) : ℝ) := by exact_mod_cast hc1_le
        rw [Nat.cast_sub (by omega : 1 ≤ b)] at h1
        dsimp only [s, bR, c1R]; push_cast at h1 ⊢; linarith
      have hb_sub : bR = c1R + 1 + s := by dsimp only [s]; ring
      have hψv : ψ v = 1 + eps := by simp [ψ, hvf]
      set Zw : ℝ := M₁R + (bR - 1 - c1R) + eps * (bR + ((q + 1 : ℕ) : ℝ) * c2R)
      have hZlow : Zw ≤ Z v := by
        rw [hZeq v hv]; dsimp only [Zw]
        have h1 : M₁R + (bR - 1 - c1R) ≤ ((puncture D V v b).card : ℝ) := by
          have hcm : c1 ≤ M₁ + (b - 1) := by omega
          have h1R : ((M₁ + (b - 1) - c1 : ℕ) : ℝ) ≤ ((puncture D V v b).card : ℝ) := by exact_mod_cast hpb
          rw [Nat.cast_sub hcm, Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ b)] at h1R
          dsimp only [M₁R, bR, c1R]; push_cast at h1R ⊢; linarith
        have h2 : bR + ((q + 1 : ℕ) : ℝ) * c2R ≤ ((puncture D V v b ∩ fanN).card : ℝ) := by
          dsimp only [bR, c2R]; exact_mod_cast hcf
        nlinarith only [h1, h2, heps_pos]
      have hP2low : bR - c2R ≤ ((puncture D V v b₂).card : ℝ) - M₂R := by
        have hcm : c2 ≤ M₂ + b := by omega
        have h1R : ((M₂ + b - c2 : ℕ) : ℝ) ≤ ((puncture D V v b₂).card : ℝ) := by exact_mod_cast hpb2
        rw [Nat.cast_sub hcm, Nat.cast_add] at h1R
        dsimp only [M₂R, bR, c2R]; linarith
      have hZw_eq : Zw = M₁R + (bR - 1 - c1R) + bR / (bR + 1) + 2 * c2R := by
        dsimp only [Zw]
        have hmul : eps * (bR + ((q + 1 : ℕ) : ℝ) * c2R) = bR / (bR + 1) + 2 * c2R := by
          rw [mul_add, ← mul_assoc, heps_qp1]; dsimp only [eps]; ring
        rw [hmul]; ring
      have hZw_pos : 0 < Zw := by
        rw [hZw_eq]
        have hdiv0 : 0 ≤ bR / (bR + 1) := div_nonneg (by linarith) (by linarith)
        have hc20 : (0 : ℝ) ≤ c2R := Nat.cast_nonneg c2
        linarith only [hM1R_pos, hs0, hdiv0, hc20]
      have h1eps_pos : 0 < 1 + eps := by linarith
      have hlog_ge : 1 - (M₁R * (1 + eps)) / Zw ≤ Real.log (Z v / M₁R) - Real.log (ψ v) := by
        rw [hψv, ← Real.log_div (div_pos (hZpos v hv) hM1R_pos).ne' h1eps_pos.ne']
        have hdiv_eq : (Z v / M₁R) / (1 + eps) = Z v / (M₁R * (1 + eps)) := by
          field_simp [hM1R_pos.ne', h1eps_pos.ne']
        rw [hdiv_eq]
        have hmono : Real.log (Zw / (M₁R * (1 + eps))) ≤ Real.log (Z v / (M₁R * (1 + eps))) :=
          Real.log_le_log (div_pos hZw_pos (mul_pos hM1R_pos h1eps_pos))
            (div_le_div_of_nonneg_right hZlow (mul_pos hM1R_pos h1eps_pos).le)
        have hinv := Real.log_le_sub_one_of_pos (div_pos (mul_pos hM1R_pos h1eps_pos) hZw_pos)
        rw [Real.log_div (mul_pos hM1R_pos h1eps_pos).ne' hZw_pos.ne'] at hinv
        rw [Real.log_div hZw_pos.ne' (mul_pos hM1R_pos h1eps_pos).ne'] at hmono
        linarith only [hinv, hmono]
      have hW_pos : 0 < (bR + 1 - c2R) * Zw + M₁R * (Zw - M₁R * (1 + eps)) := by
        have hb1_pos : (0 : ℝ) < bR + 1 := by linarith
        suffices hpoly : 0 < (bR + 1) * ((bR + 1 - c2R) * Zw + M₁R * (Zw - M₁R * (1 + eps))) by
          nlinarith only [hpoly, hb1_pos]
        rcases hd1_cases with hd0 | hd1
        · have hdR : d1R = 0 := by dsimp only [d1R]; exact_mod_cast hd0
          have hid : (bR + 1) * ((bR + 1 - c2R) * Zw + M₁R * (Zw - M₁R * (1 + eps))) =
              2 * c1R ^ 2 * s + 4 * c1R ^ 2 + 3 * c1R * s ^ 2 + 11 * c1R * s + 10 * c1R +
                s ^ 3 + 5 * s ^ 2 + 7 * s + 2 := by
            rw [hZw_eq, hc2R_eq, hdR, hM1R_eq]; dsimp only [eps]
            rw [hb_sub]; field_simp [show c1R + 1 + s + 1 ≠ 0 by linarith]; ring
          rw [hid]; positivity
        · have hdR : d1R = 1 := by dsimp only [d1R]; exact_mod_cast hd1
          have hid : (bR + 1) * ((bR + 1 - c2R) * Zw + M₁R * (Zw - M₁R * (1 + eps))) =
              2 * c1R ^ 3 + 8 * c1R ^ 2 * s + 13 * c1R ^ 2 + 9 * c1R * s ^ 2 + 32 * c1R * s +
                26 * c1R + 3 * s ^ 3 + 17 * s ^ 2 + 29 * s + 15 := by
            rw [hZw_eq, hc2R_eq, hdR, hM1R_eq]; dsimp only [eps]
            rw [hb_sub]; field_simp [show c1R + 1 + s + 1 ≠ 0 by linarith]; ring
          rw [hid]; positivity
      have hdiv_pos : 0 < (bR + 1 - c2R) + M₁R * (1 - (M₁R * (1 + eps)) / Zw) := by
        have heq : (bR + 1 - c2R) + M₁R * (1 - (M₁R * (1 + eps)) / Zw) =
            ((bR + 1 - c2R) * Zw + M₁R * (Zw - M₁R * (1 + eps))) / Zw := by
          field_simp [hZw_pos.ne']
        rw [heq]; exact div_pos hW_pos hZw_pos
      have hmul_log := mul_le_mul_of_nonneg_left hlog_ge hM1R_pos.le
      dsimp only [L]; linarith only [hP2low, hmul_log, hdiv_pos]
    · -- **Case 2: `v ∉ fanN`** (`Z v ≥ M₁R` ALWAYS; Padé gives `-1 < L v` strictly!)
      obtain ⟨c1, c2, hc1_le, hc12, hc2_le, hcf, hpb, hpb2⟩ := hnonfan v hv hvf
      set d1 := c2 - c1
      have hd1_cases : d1 = 0 ∨ d1 = 1 := by dsimp only [d1]; omega
      have hc2_eq : c2 = c1 + d1 := by dsimp only [d1]; omega
      set c1R : ℝ := (c1 : ℝ)
      set c2R : ℝ := (c2 : ℝ)
      set d1R : ℝ := (d1 : ℝ)
      have hc1R0 : (0 : ℝ) ≤ c1R := Nat.cast_nonneg c1
      have hd1R0 : (0 : ℝ) ≤ d1R := Nat.cast_nonneg d1
      have hc2R_eq : c2R = c1R + d1R := by dsimp only [c1R, c2R, d1R]; exact_mod_cast hc2_eq
      set s : ℝ := bR - 1 - c1R
      have hs0 : (0 : ℝ) ≤ s := by
        have h1 : (c1 : ℝ) ≤ ((b - 1 : ℕ) : ℝ) := by exact_mod_cast hc1_le
        rw [Nat.cast_sub (by omega : 1 ≤ b)] at h1
        dsimp only [s, bR, c1R]; push_cast at h1 ⊢; linarith
      have hb_sub : bR = c1R + 1 + s := by dsimp only [s]; ring
      have hψv : ψ v = 1 := by simp [ψ, hvf]
      have hZlow : M₁R + (c1R + 2 * d1R) ≤ Z v := by
        rw [hZeq v hv]
        have h1 : M₁R - c1R ≤ ((puncture D V v b).card : ℝ) := by
          have hcm : c1 ≤ M₁ := by omega
          have h1R : ((M₁ - c1 : ℕ) : ℝ) ≤ ((puncture D V v b).card : ℝ) := by exact_mod_cast hpb
          rw [Nat.cast_sub hcm] at h1R; dsimp only [M₁R, c1R]; linarith
        have h2 : ((q + 1 : ℕ) : ℝ) * c2R ≤ ((puncture D V v b ∩ fanN).card : ℝ) := by
          dsimp only [c2R]; exact_mod_cast hcf
        have h3 : eps * (((q + 1 : ℕ) : ℝ) * c2R) = 2 * c2R := by rw [← mul_assoc, heps_qp1]
        have h4 : eps * (((q + 1 : ℕ) : ℝ) * c2R) ≤ eps * ((puncture D V v b ∩ fanN).card : ℝ) :=
          mul_le_mul_of_nonneg_left h2 heps_pos.le
        linarith only [h1, h3, h4, hc2R_eq]
      have hP2low : -c2R ≤ ((puncture D V v b₂).card : ℝ) - M₂R := by
        have hcm : c2 ≤ M₂ := by omega
        have h1R : ((M₂ - c2 : ℕ) : ℝ) ≤ ((puncture D V v b₂).card : ℝ) := by exact_mod_cast hpb2
        rw [Nat.cast_sub hcm] at h1R; dsimp only [M₂R, c2R]; linarith
      set y : ℝ := (c1R + 2 * d1R) / M₁R
      have hy0 : 0 ≤ y := div_nonneg (by linarith) hM1R_pos.le
      have hpade : 2 * y / (2 + y) ≤ Real.log (Z v / M₁R) := by
        have h1y : 1 + y ≤ Z v / M₁R := by
          have : 1 + y = (M₁R + (c1R + 2 * d1R)) / M₁R := by dsimp only [y]; field_simp [hM1R_pos.ne']
          rw [this]; exact div_le_div_of_nonneg_right hZlow hM1R_pos.le
        exact (log_one_add_ge_pade_q2 hy0).trans (Real.log_le_log (by linarith) h1y)
      have hden_pos : 0 < 2 * M₁R + c1R + 2 * d1R := by linarith
      have hpade_eq : M₁R * (2 * y / (2 + y)) = 2 * M₁R * (c1R + 2 * d1R) / (2 * M₁R + c1R + 2 * d1R) := by
        dsimp only [y]; field_simp [hM1R_pos.ne', hden_pos.ne']; ring
      have hnum_pos : 0 < 2 * M₁R * (d1R + 1) - (c1R + d1R - 1) * (c1R + 2 * d1R) := by
        rcases hd1_cases with hd0 | hd1
        · have hdR : d1R = 0 := by dsimp only [d1R]; exact_mod_cast hd0
          have hid : 2 * M₁R * (d1R + 1) - (c1R + d1R - 1) * (c1R + 2 * d1R) =
              3 * c1R ^ 2 + 8 * c1R * s + 15 * c1R + 4 * s ^ 2 + 14 * s + 10 := by
            rw [hdR, hM1R_eq, hb_sub]; ring
          rw [hid]; positivity
        · have hdR : d1R = 1 := by dsimp only [d1R]; exact_mod_cast hd1
          have hid : 2 * M₁R * (d1R + 1) - (c1R + d1R - 1) * (c1R + 2 * d1R) =
              7 * c1R ^ 2 + 16 * c1R * s + 26 * c1R + 8 * s ^ 2 + 28 * s + 20 := by
            rw [hdR, hM1R_eq, hb_sub]; ring
          rw [hid]; positivity
      have hstrict : -1 < -c2R + M₁R * (2 * y / (2 + y)) := by
        rw [hpade_eq, hc2R_eq]
        have heq : 1 - (c1R + d1R) + 2 * M₁R * (c1R + 2 * d1R) / (2 * M₁R + c1R + 2 * d1R) =
            (2 * M₁R * (d1R + 1) - (c1R + d1R - 1) * (c1R + 2 * d1R)) / (2 * M₁R + c1R + 2 * d1R) := by
          field_simp [hden_pos.ne']; ring
        have hpos : 0 < 1 - (c1R + d1R) + 2 * M₁R * (c1R + 2 * d1R) / (2 * M₁R + c1R + 2 * d1R) := by
          rw [heq]; exact div_pos hnum_pos hden_pos
        linarith
      have hmul_log := mul_le_mul_of_nonneg_left hpade hM1R_pos.le
      dsimp only [L]; rw [hψv, Real.log_one, sub_zero]
      linarith only [hP2low, hmul_log, hstrict]
  -- Since `∑ μ v = 1`, some `v₀ ∈ V` has `0 < μ v₀`, so `-1 < ∑ μ v * L v ≤ (|V| - 1) - q*(q + 2)`!
  have hex_pos : ∃ v0 ∈ V, 0 < μ v0 := by
    by_contra! hall0
    have h0 : ∀ v ∈ V, μ v = 0 := fun v hv => le_antisymm (hall0 v hv) (hnn v hv)
    have := sum_eq_zero h0; linarith
  obtain ⟨v0, hv0V, hμ0⟩ := hex_pos
  have havg_gt : -1 < ∑ v ∈ V, μ v * L v := by
    calc (-1 : ℝ) = ∑ v ∈ V, μ v * (-1) := by rw [← sum_mul, hsum, one_mul]
      _ < ∑ v ∈ V, μ v * L v :=
          sum_lt_sum (fun v hv => mul_le_mul_of_nonneg_left (hlocal v hv).le (hnn v hv))
            ⟨v0, hv0V, mul_lt_mul_of_pos_left (hlocal v0 hv0V) hμ0⟩
  have hVR : ((q * (q + 2) : ℕ) : ℝ) < (V.card : ℝ) := by linarith only [havg_gt, hglobal]
  exact_mod_cast hVR

/-! ### 4. Exponentially Tilted Ball-Walk for ALL Even `q ≥ 6` (`r = q + 2`, 3-Line Out-Closed Kill!) -/

set_option maxHeartbeats 800000 in
/-- **Exponentially Tilted Ball-Walk Discharging for ALL Even `q ≥ 6` (`r = q + 2`):**
At shifted radii `(b - 1, b + 1)` with exact rational tilt `ε = (4b + 1) / (2b (q + 1))`, proves
`-1 ≤ L_ψ(v)` everywhere, strictly `> -1` except at the single boundary state
`(v ∉ fanN, c₁ = 0, c₁₊ = 0, c₂ = 1)` — which is killed in 3 lines by out-closedness of
`W = supp(μ)` (ZERO `TightPair` needed!), yielding `q * (q + 2) < V.card`. -/
theorem ballWalk_tilted_q2_even {D : CH.Digraph} {V fanN : Finset ℕ} {q : ℕ}
    (hq6 : 6 ≤ q) (heven : q % 2 = 0)
    (ne : V.Nonempty) (free : QFree D V q)
    (reg : ∀ v ∈ V, (outN D V v).card = q + 2)
    (hnonfan : ∀ v ∈ V, v ∉ fanN → ∃ c1 c1p c2 : ℕ,
      c1 ≤ q / 2 - 2 ∧ c1 ≤ c1p ∧ c1p ≤ c1 + 1 ∧ c1p ≤ c2 ∧ c2 ≤ c1p + 1 ∧
      (c1 = 0 ∧ c1p = 0 ∧ c2 = 1 → (bfs D V v (q / 2) ∩ fanN).Nonempty) ∧
      (q + 1) * c1p ≤ (puncture D V v (q / 2 - 1) ∩ fanN).card ∧
      (q + 2) * (q / 2 - 1) - c1 ≤ (puncture D V v (q / 2 - 1)).card ∧
      (q + 2) * (q / 2 + 1) - c2 ≤ (puncture D V v (q / 2 + 1)).card)
    (hfan : ∀ w ∈ V, w ∈ fanN → ∃ c1 c1p c2 : ℕ,
      c1 ≤ q / 2 - 2 ∧ c1 ≤ c1p ∧ c1p ≤ c1 + 1 ∧ c1p ≤ c2 ∧ c2 ≤ c1p + 1 ∧
      (q / 2 - 1) + (q + 1) * c1p ≤ (puncture D V w (q / 2 - 1) ∩ fanN).card ∧
      (q + 2) * (q / 2 - 1) + (q / 2 - 2) - c1 ≤ (puncture D V w (q / 2 - 1)).card ∧
      (q + 2) * (q / 2 + 1) + (q / 2) - c2 ≤ (puncture D V w (q / 2 + 1)).card) :
    q * (q + 2) < V.card := by
  classical
  set b := q / 2
  set b₁ := b - 1
  set b₂ := b + 1
  set r := q + 2
  set M₁ : ℕ := r * b₁
  set M₂ : ℕ := r * b₂
  have hb3 : 3 ≤ b := by dsimp only [b]; omega
  have hq_eq : q = 2 * b := by dsimp only [b]; omega
  have hr_eq : r = 2 * b + 2 := by dsimp only [r, b]; omega
  have hMsum : M₁ + M₂ = q * (q + 2) := by
    dsimp only [M₁, M₂, r, b₁, b₂]; rw [← Nat.mul_add, show (b - 1) + (b + 1) = q by omega, Nat.mul_comm]
  have hppos : ∀ v ∈ V, 0 < (puncture D V v b₁).card := by
    intro v hv
    have h1 : q + 2 ≤ (puncture D V v 1).card := by
      rw [puncture_card, Icc_self, sum_singleton, bfs_one_eq_outN free (by omega) hv, reg v hv]
    have h2 : (puncture D V v 1).card ≤ (puncture D V v b₁).card := card_le_card (puncture_mono (by omega))
    omega
  set bR : ℝ := (b : ℝ)
  set M₁R : ℝ := (M₁ : ℝ)
  set M₂R : ℝ := (M₂ : ℝ)
  have hbR3 : (3 : ℝ) ≤ bR := by dsimp only [bR]; exact_mod_cast hb3
  have hM1R_eq : M₁R = (2 * bR + 2) * (bR - 1) := by
    dsimp only [M₁R, M₁, b₁, bR]; rw [hr_eq, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ b)]
    push_cast; ring
  have hM1R_pos : (0 : ℝ) < M₁R := by nlinarith only [hbR3, hM1R_eq]
  have hM1_ge_b : b ≤ M₁ := by
    dsimp only [M₁, r, b₁]
    have h1 : 1 ≤ b - 1 := by omega
    have h2 : b ≤ q + 2 := by omega
    nlinarith only [h1, h2]
  have hM2_ge_b : b + 1 ≤ M₂ := by
    dsimp only [M₂, r, b₂]
    have h2 : b + 1 ≤ q + 2 := by omega
    nlinarith only [hb3, h2]
  -- Exact rational tilt `ε = (4 * b + 1) / (2 * b * (2 * b + 1))`:
  set eps : ℝ := (4 * bR + 1) / (2 * bR * (2 * bR + 1))
  have heps_pos : 0 < eps := div_pos (by linarith) (by positivity)
  have hqp1R : ((q + 1 : ℕ) : ℝ) = 2 * bR + 1 := by dsimp only [bR]; rw [hq_eq]; push_cast; ring
  have heps_qp1 : eps * ((q + 1 : ℕ) : ℝ) = (4 * bR + 1) / (2 * bR) := by
    dsimp only [eps]; rw [hqp1R]
    field_simp [show bR ≠ 0 by linarith, show 2 * bR + 1 ≠ 0 by linarith]
  let ψ : ℕ → ℝ := fun w => if w ∈ fanN then 1 + eps else 1
  have hψpos : ∀ w ∈ V, 0 < ψ w := fun w _ => by dsimp only [ψ]; split_ifs <;> linarith
  let Z : ℕ → ℝ := fun v => ∑ u ∈ puncture D V v b₁, ψ u
  have hZeq : ∀ v ∈ V, Z v = ((puncture D V v b₁).card : ℝ) +
      eps * ((puncture D V v b₁ ∩ fanN).card : ℝ) := by
    intro v _
    dsimp only [Z, ψ]
    have hsplit : ∀ u ∈ puncture D V v b₁,
        (if u ∈ fanN then 1 + eps else 1) = (1 : ℝ) + (if u ∈ fanN then eps else 0) :=
      fun u _ => by split_ifs <;> ring
    rw [sum_congr rfl hsplit, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one,
        ← sum_filter, sum_const, nsmul_eq_mul]
    have hflt : (puncture D V v b₁).filter (fun u => u ∈ fanN) = puncture D V v b₁ ∩ fanN := by
      ext u; simp [mem_filter, mem_inter]
    rw [hflt]; ring
  have hZpos : ∀ v ∈ V, 0 < Z v := fun v hv => by
    rw [hZeq v hv]
    have h1 : (0 : ℝ) < ((puncture D V v b₁).card : ℝ) := Nat.cast_pos.mpr (hppos v hv)
    have h2 : (0 : ℝ) ≤ eps * ((puncture D V v b₁ ∩ fanN).card : ℝ) :=
      mul_nonneg heps_pos.le (Nat.cast_nonneg _)
    linarith
  let K : ℕ → ℕ → ℝ := fun v w => if w ∈ puncture D V v b₁ then ψ w / Z v else 0
  have hKnn : ∀ v ∈ V, ∀ w ∈ V, 0 ≤ K v w := fun v hv w hw => by
    dsimp only [K]; split_ifs
    · exact div_nonneg (hψpos w hw).le (hZpos v hv).le
    · exact le_rfl
  have hKsum : ∀ v ∈ V, ∑ w ∈ V, K v w = 1 := by
    intro v hv
    dsimp only [K]; rw [← sum_filter]
    have hflt : V.filter (fun w => w ∈ puncture D V v b₁) = puncture D V v b₁ := by
      ext w; simp only [mem_filter, and_iff_right_iff_imp]; exact fun hm => puncture_sub hv hm
    rw [hflt, ← sum_div]; exact div_self (hZpos v hv).ne'
  obtain ⟨μ, hnn, hsum, hstat⟩ := exists_markov_stationary ne hKnn hKsum
  let L : ℕ → ℝ := fun v =>
    (((puncture D V v b₂).card : ℝ) - M₂R) + M₁R * (Real.log (Z v / M₁R) - Real.log (ψ v))
  have hglobal : ∑ v ∈ V, μ v * L v ≤ ((V.card : ℝ) - 1) - ((q * (q + 2) : ℕ) : ℝ) :=
    tilted_global_avg_le free (by dsimp only [b₁, b₂]; omega)
      hppos hψpos hnn hsum hstat hM1R_pos (by dsimp only [M₁R, M₂R]; exact_mod_cast hMsum)
  -- Local bound: `-1 ≤ L v` everywhere, and `L v = -1` forces `P(v, b-1) ∩ fanN = ∅` AND `(bfs D V v b ∩ fanN).Nonempty`!
  have hlocal : ∀ v ∈ V, -1 ≤ L v ∧
      (L v = -1 → puncture D V v b₁ ∩ fanN = ∅ ∧ (bfs D V v b ∩ fanN).Nonempty) := by
    intro v hv
    by_cases hvf : v ∈ fanN
    · -- **Case 1: `v ∈ fanN`** (strictly `-1 < L v` for ALL `b ≥ 3`, `c1 ≤ b - 2`, `d1, d2 ∈ {0, 1}`!)
      obtain ⟨c1, c1p, c2, hc1_le, hc1_1p, hc1p_le, _, hc2_le, hcf, hpb1, hpb2⟩ := hfan v hv hvf
      set d1 := c1p - c1
      have hd1_cases : d1 = 0 ∨ d1 = 1 := by dsimp only [d1]; omega
      have hc1p_eq : c1p = c1 + d1 := by dsimp only [d1]; omega
      set c1R : ℝ := (c1 : ℝ)
      set c1pR : ℝ := (c1p : ℝ)
      set c2R : ℝ := (c2 : ℝ)
      set d1R : ℝ := (d1 : ℝ)
      have hc1R0 : (0 : ℝ) ≤ c1R := Nat.cast_nonneg c1
      have hc1pR_eq : c1pR = c1R + d1R := by dsimp only [c1R, c1pR, d1R]; exact_mod_cast hc1p_eq
      have hc2R_le_b : c2R ≤ bR := by dsimp only [c2R, bR]; exact_mod_cast (by omega : c2 ≤ b)
      have hc2R_le_d1 : c2R ≤ c1R + d1R + 1 := by
        dsimp only [c1R, c2R, d1R]; exact_mod_cast (by omega : c2 ≤ c1 + d1 + 1)
      set s : ℝ := bR - 2 - c1R
      have hs0 : (0 : ℝ) ≤ s := by
        have h1 : (c1 : ℝ) ≤ ((b - 2 : ℕ) : ℝ) := by exact_mod_cast hc1_le
        rw [Nat.cast_sub (by omega : 2 ≤ b)] at h1
        dsimp only [s, bR, c1R]; push_cast at h1 ⊢; linarith
      have hb_sub : bR = c1R + 2 + s := by dsimp only [s]; ring
      have hψv : ψ v = 1 + eps := by simp [ψ, hvf]
      set Zw : ℝ := M₁R + (bR - 2 - c1R) + eps * ((bR - 1) + (2 * bR + 1) * c1pR)
      have hZlow : Zw ≤ Z v := by
        rw [hZeq v hv]; dsimp only [Zw]
        have h1 : M₁R + (bR - 2 - c1R) ≤ ((puncture D V v b₁).card : ℝ) := by
          have hcm : c1 ≤ M₁ + (b - 2) := by omega
          have h1R : ((M₁ + (b - 2) - c1 : ℕ) : ℝ) ≤ ((puncture D V v b₁).card : ℝ) := by exact_mod_cast hpb1
          rw [Nat.cast_sub hcm, Nat.cast_add, Nat.cast_sub (by omega : 2 ≤ b)] at h1R
          dsimp only [M₁R, bR, c1R]; push_cast at h1R ⊢; linarith
        have h2 : (bR - 1) + (2 * bR + 1) * c1pR ≤ ((puncture D V v b₁ ∩ fanN).card : ℝ) := by
          have h2R : (((b - 1) + (q + 1) * c1p : ℕ) : ℝ) ≤ ((puncture D V v b₁ ∩ fanN).card : ℝ) := by
            exact_mod_cast hcf
          rw [Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_mul, hqp1R] at h2R
          dsimp only [bR, c1pR]; push_cast at h2R ⊢; linarith
        nlinarith only [h1, h2, heps_pos]
      have hP2low : bR - c2R ≤ ((puncture D V v b₂).card : ℝ) - M₂R := by
        have hcm : c2 ≤ M₂ + b := by omega
        have h1R : ((M₂ + b - c2 : ℕ) : ℝ) ≤ ((puncture D V v b₂).card : ℝ) := by exact_mod_cast hpb2
        rw [Nat.cast_sub hcm, Nat.cast_add] at h1R
        dsimp only [M₂R, bR, c2R]; linarith
      set denom : ℝ := M₁R * (1 + eps)
      have h1eps_pos : 0 < 1 + eps := by linarith
      have hdenom_pos : 0 < denom := mul_pos hM1R_pos h1eps_pos
      have hZw_pos : 0 < Zw := by
        dsimp only [Zw]
        have hc1p0 : (0 : ℝ) ≤ c1pR := Nat.cast_nonneg c1p
        have hterm : 0 ≤ eps * ((bR - 1) + (2 * bR + 1) * c1pR) :=
          mul_nonneg heps_pos.le (by nlinarith only [hbR3, hc1p0])
        linarith only [hM1R_pos, hs0, hterm]
      have hlog_eq : Real.log (Z v / M₁R) - Real.log (ψ v) = Real.log (Z v / denom) := by
        rw [hψv, ← Real.log_div (div_pos (hZpos v hv) hM1R_pos).ne' h1eps_pos.ne']
        dsimp only [denom]; congr 1; field_simp [hM1R_pos.ne', h1eps_pos.ne']
      have hLv_gt : -1 < L v := by
        by_cases hge : denom ≤ Zw
        · -- `denom ≤ Zw ≤ Z v`: `0 ≤ log (Z v / denom)` and `0 ≤ bR - c2R`, so `0 ≤ L v`!
          have h1le : 1 ≤ Z v / denom := (one_le_div hdenom_pos).mpr (hge.trans hZlow)
          have hlog0 : 0 ≤ Real.log (Z v / denom) := Real.log_nonneg h1le
          have hmul0 : 0 ≤ M₁R * Real.log (Z v / denom) := mul_nonneg hM1R_pos.le hlog0
          dsimp only [L]; rw [hlog_eq]; linarith only [hP2low, hc2R_le_b, hmul0]
        · -- `Zw < denom`: apply `log_ge_half_sub_inv` to `x = Zw / denom ∈ (0, 1)`!
          set xR : ℝ := Zw / denom
          have hx_pos : 0 < xR := div_pos hZw_pos hdenom_pos
          have hx_le1 : xR ≤ 1 := (div_le_one hdenom_pos).mpr (by linarith)
          have hlog_ge : (Zw ^ 2 - denom ^ 2) / (2 * Zw * denom) ≤ Real.log (Z v / denom) := by
            have h1 := log_ge_half_sub_inv hx_pos hx_le1
            have h2 : Real.log xR ≤ Real.log (Z v / denom) :=
              Real.log_le_log hx_pos (div_le_div_of_nonneg_right hZlow hdenom_pos.le)
            have h3 : (xR ^ 2 - 1) / (2 * xR) = (Zw ^ 2 - denom ^ 2) / (2 * Zw * denom) := by
              dsimp only [xR]; field_simp [hZw_pos.ne', hdenom_pos.ne']
            linarith only [h1, h2, h3]
          have hW_pos : 0 < 2 * Zw * denom * (bR - c1R - d1R) + M₁R * (Zw ^ 2 - denom ^ 2) := by
            have hclr_pos : (0 : ℝ) < (2 * bR * (2 * bR + 1)) ^ 2 := by positivity
            suffices hpoly : 0 < (2 * bR * (2 * bR + 1)) ^ 2 *
                (2 * Zw * denom * (bR - c1R - d1R) + M₁R * (Zw ^ 2 - denom ^ 2)) by
              nlinarith only [hpoly, hclr_pos]
            rcases hd1_cases with hd0 | hd1
            · have hdR : d1R = 0 := by dsimp only [d1R]; exact_mod_cast hd0
              have hid : (2 * bR * (2 * bR + 1)) ^ 2 *
                  (2 * Zw * denom * (bR - c1R - d1R) + M₁R * (Zw ^ 2 - denom ^ 2)) =
                  c1R ^ 7 * (64 * s + 192) +
                  c1R ^ 6 * (416 * s ^ 2 + 2208 * s + 2880) +
                  c1R ^ 5 * (1152 * s ^ 3 + 8736 * s ^ 2 + 21776 * s + 17760) +
                  c1R ^ 4 * (1760 * s ^ 4 + 17280 * s ^ 3 + 62752 * s ^ 2 + 99472 * s + 57776) +
                  c1R ^ 3 * (1600 * s ^ 5 + 19200 * s ^ 4 + 90848 * s ^ 3 + 211016 * s ^ 2 + 239368 * s + 105400) +
                  c1R ^ 2 * (864 * s ^ 6 + 12192 * s ^ 5 + 70592 * s ^ 4 + 213816 * s ^ 3 + 355446 * s ^ 2 + 305376 * s + 104978) +
                  c1R * (256 * s ^ 7 + 4128 * s ^ 6 + 28048 * s ^ 5 + 103672 * s ^ 4 + 223892 * s ^ 3 + 280392 * s ^ 2 + 186636 * s + 50256) +
                  (32 * s ^ 8 + 576 * s ^ 7 + 4448 * s ^ 6 + 19160 * s ^ 5 + 50038 * s ^ 4 + 80416 * s ^ 3 + 76708 * s ^ 2 + 39048 * s + 7974) := by
                dsimp only [Zw, denom, eps]
                rw [hc1pR_eq, hdR, hM1R_eq, hb_sub]
                field_simp [show c1R + 2 + s ≠ 0 by linarith, show 2 * (c1R + 2 + s) + 1 ≠ 0 by linarith]
                ring
              rw [hid]; positivity
            · have hdR : d1R = 1 := by dsimp only [d1R]; exact_mod_cast hd1
              have hid : (2 * bR * (2 * bR + 1)) ^ 2 *
                  (2 * Zw * denom * (bR - c1R - d1R) + M₁R * (Zw ^ 2 - denom ^ 2)) =
                  c1R ^ 8 * 128 +
                  c1R ^ 7 * (1088 * s + 2432) +
                  c1R ^ 6 * (4000 * s ^ 2 + 17952 * s + 19808) +
                  c1R ^ 5 * (8320 * s ^ 3 + 56160 * s ^ 2 + 124336 * s + 90080) +
                  c1R ^ 4 * (10720 * s ^ 4 + 96640 * s ^ 3 + 321632 * s ^ 2 + 467264 * s + 249352) +
                  c1R ^ 3 * (8768 * s ^ 5 + 98880 * s ^ 4 + 439328 * s ^ 3 + 958984 * s ^ 2 + 1025592 * s + 428544) +
                  c1R ^ 2 * (4448 * s ^ 6 + 60192 * s ^ 5 + 334432 * s ^ 4 + 974168 * s ^ 3 + 1564662 * s ^ 2 + 1309548 * s + 444560) +
                  c1R * (1280 * s ^ 7 + 20192 * s ^ 6 + 134576 * s ^ 5 + 490040 * s ^ 4 + 1049956 * s ^ 3 + 1319304 * s ^ 2 + 896744 * s + 253344) +
                  (160 * s ^ 8 + 2880 * s ^ 7 + 22368 * s ^ 6 + 97672 * s ^ 5 + 261534 * s ^ 4 + 438300 * s ^ 3 + 447234 * s ^ 2 + 252996 * s + 60552) := by
                dsimp only [Zw, denom, eps]
                rw [hc1pR_eq, hdR, hM1R_eq, hb_sub]
                field_simp [show c1R + 2 + s ≠ 0 by linarith, show 2 * (c1R + 2 + s) + 1 ≠ 0 by linarith]
                ring
              rw [hid]; positivity
          have hdiv_pos : 0 < (bR - c1R - d1R) + M₁R * ((Zw ^ 2 - denom ^ 2) / (2 * Zw * denom)) := by
            have heq : (bR - c1R - d1R) + M₁R * ((Zw ^ 2 - denom ^ 2) / (2 * Zw * denom)) =
                (2 * Zw * denom * (bR - c1R - d1R) + M₁R * (Zw ^ 2 - denom ^ 2)) / (2 * Zw * denom) := by
              field_simp [hZw_pos.ne', hdenom_pos.ne']
            rw [heq]; exact div_pos hW_pos (by positivity)
          have hmul_log := mul_le_mul_of_nonneg_left hlog_ge hM1R_pos.le
          dsimp only [L]; rw [hlog_eq]
          linarith only [hP2low, hc2R_le_d1, hmul_log, hdiv_pos]
      exact ⟨hLv_gt.le, fun heq => (ne_of_gt hLv_gt heq).elim⟩
    · -- **Case 2: `v ∉ fanN`** (`Z v ≥ M₁R` ALWAYS; strictly `> -1` except at `(0, 0, 1)`!)
      obtain ⟨c1, c1p, c2, hc1_le, hc1_1p, hc1p_le, hc1p_2, hc2_le, hbfswit, hcf, hpb1, hpb2⟩ :=
        hnonfan v hv hvf
      set d1 := c1p - c1
      set d2 := c2 - c1p
      have hd1_cases : d1 = 0 ∨ d1 = 1 := by dsimp only [d1]; omega
      have hd2_cases : d2 = 0 ∨ d2 = 1 := by dsimp only [d2]; omega
      have hc1p_eq : c1p = c1 + d1 := by dsimp only [d1]; omega
      have hc2_eq : c2 = c1 + d1 + d2 := by dsimp only [d1, d2]; omega
      set c1R : ℝ := (c1 : ℝ)
      set c1pR : ℝ := (c1p : ℝ)
      set c2R : ℝ := (c2 : ℝ)
      set d1R : ℝ := (d1 : ℝ)
      set d2R : ℝ := (d2 : ℝ)
      have hc1R0 : (0 : ℝ) ≤ c1R := Nat.cast_nonneg c1
      have hd1R0 : (0 : ℝ) ≤ d1R := Nat.cast_nonneg d1
      have hc1pR_eq : c1pR = c1R + d1R := by dsimp only [c1R, c1pR, d1R]; exact_mod_cast hc1p_eq
      have hc2R_eq : c2R = c1R + d1R + d2R := by dsimp only [c1R, c2R, d1R, d2R]; exact_mod_cast hc2_eq
      set s : ℝ := bR - 2 - c1R
      have hs0 : (0 : ℝ) ≤ s := by
        have h1 : (c1 : ℝ) ≤ ((b - 2 : ℕ) : ℝ) := by exact_mod_cast hc1_le
        rw [Nat.cast_sub (by omega : 2 ≤ b)] at h1
        dsimp only [s, bR, c1R]; push_cast at h1 ⊢; linarith
      have hb_sub : bR = c1R + 2 + s := by dsimp only [s]; ring
      have hψv : ψ v = 1 := by simp [ψ, hvf]
      have hP1low : M₁R - c1R ≤ ((puncture D V v b₁).card : ℝ) := by
        have hcm : c1 ≤ M₁ := by omega
        have h1R : ((M₁ - c1 : ℕ) : ℝ) ≤ ((puncture D V v b₁).card : ℝ) := by exact_mod_cast hpb1
        rw [Nat.cast_sub hcm] at h1R; dsimp only [M₁R, c1R]; linarith
      have hP2low : -c2R ≤ ((puncture D V v b₂).card : ℝ) - M₂R := by
        have hcm : c2 ≤ M₂ := by omega
        have h1R : ((M₂ - c2 : ℕ) : ℝ) ≤ ((puncture D V v b₂).card : ℝ) := by exact_mod_cast hpb2
        rw [Nat.cast_sub hcm] at h1R; dsimp only [M₂R, c2R]; linarith
      by_cases heq_case : c1 = 0 ∧ d1 = 0 ∧ d2 = 1
      · -- Boundary equality state `(c1 = 0, c1p = 0, c2 = 1)`:
        obtain ⟨hc10, hd10, hd21⟩ := heq_case
        have hc1p0 : c1p = 0 := by omega
        have hc21 : c2 = 1 := by omega
        have hM1_le_P1 : M₁R ≤ ((puncture D V v b₁).card : ℝ) := by
          have : c1R = 0 := by dsimp only [c1R]; exact_mod_cast hc10
          linarith only [hP1low, this]
        have hM1_le_Z : M₁R ≤ Z v := by
          rw [hZeq v hv]
          have : 0 ≤ eps * ((puncture D V v b₁ ∩ fanN).card : ℝ) :=
            mul_nonneg heps_pos.le (Nat.cast_nonneg _)
          linarith only [hM1_le_P1, this]
        have hlog0 : 0 ≤ Real.log (Z v / M₁R) := Real.log_nonneg ((one_le_div hM1R_pos).mpr hM1_le_Z)
        have hP2_m1 : -1 ≤ ((puncture D V v b₂).card : ℝ) - M₂R := by
          have : c2R = 1 := by dsimp only [c2R]; exact_mod_cast hc21
          linarith only [hP2low, this]
        have hLv_ge : -1 ≤ L v := by
          dsimp only [L]; rw [hψv, Real.log_one, sub_zero]
          have := mul_nonneg hM1R_pos.le hlog0
          linarith only [hP2_m1, this]
        refine ⟨hLv_ge, fun hLeq => ⟨?_, hbfswit ⟨hc10, hc1p0, hc21⟩⟩⟩
        have hlog_eq0 : Real.log (Z v / M₁R) = 0 := by
          dsimp only [L] at hLeq; rw [hψv, Real.log_one, sub_zero] at hLeq
          nlinarith only [hLeq, hP2_m1, hlog0, hM1R_pos]
        have hZ_eq_M1 : Z v = M₁R := by
          by_contra hneZ
          have hlt : M₁R < Z v := lt_of_le_of_ne hM1_le_Z (Ne.symm hneZ)
          have hpos_log : 0 < Real.log (Z v / M₁R) := Real.log_pos ((one_lt_div hM1R_pos).mpr hlt)
          linarith only [hlog_eq0, hpos_log]
        have hcard0 : ((puncture D V v b₁ ∩ fanN).card : ℝ) = 0 := by
          rw [hZeq v hv] at hZ_eq_M1
          nlinarith only [hZ_eq_M1, hM1_le_P1, heps_pos,
            show (0 : ℝ) ≤ ((puncture D V v b₁ ∩ fanN).card : ℝ) from Nat.cast_nonneg _]
        exact card_eq_zero.mp (by exact_mod_cast hcard0)
      · -- All other `(c1, d1, d2) ≠ (0, 0, 1)`: strictly `-1 < L v` via Padé!
        set Zlo : ℝ := M₁R - c1R + ((4 * bR + 1) / (2 * bR)) * c1pR
        have hZlo_le : Zlo ≤ Z v := by
          rw [hZeq v hv]; dsimp only [Zlo]
          have h2 : ((q + 1 : ℕ) : ℝ) * c1pR ≤ ((puncture D V v b₁ ∩ fanN).card : ℝ) := by
            dsimp only [c1pR]; exact_mod_cast hcf
          have h3 : eps * (((q + 1 : ℕ) : ℝ) * c1pR) = ((4 * bR + 1) / (2 * bR)) * c1pR := by
            rw [← mul_assoc, heps_qp1]
          have h4 := mul_le_mul_of_nonneg_left h2 heps_pos.le
          linarith only [hP1low, h3, h4]
        have hZlo_ge : M₁R ≤ Zlo := by
          have heq : Zlo - M₁R = c1R + 2 * d1R + (c1R + d1R) / (2 * bR) := by
            dsimp only [Zlo]; rw [hc1pR_eq]; field_simp [show bR ≠ 0 by linarith]; ring
          have hpos : 0 ≤ c1R + 2 * d1R + (c1R + d1R) / (2 * bR) := by positivity
          linarith
        set y : ℝ := (Zlo - M₁R) / M₁R
        have hy0 : 0 ≤ y := div_nonneg (by linarith) hM1R_pos.le
        have hpade : 2 * y / (2 + y) ≤ Real.log (Z v / M₁R) := by
          have h1y : 1 + y ≤ Z v / M₁R := by
            have : 1 + y = Zlo / M₁R := by dsimp only [y]; field_simp [hM1R_pos.ne']; ring
            rw [this]; exact div_le_div_of_nonneg_right hZlo_le hM1R_pos.le
          exact (log_one_add_ge_pade_q2 hy0).trans (Real.log_le_log (by linarith) h1y)
        have hZlo_pos : 0 < Zlo + M₁R := by linarith
        have hpade_eq : M₁R * (2 * y / (2 + y)) = 2 * M₁R * (Zlo - M₁R) / (Zlo + M₁R) := by
          dsimp only [y]; field_simp [hM1R_pos.ne', hZlo_pos.ne']; ring
        have hnum_pos : 0 < 2 * M₁R * (Zlo - M₁R) - (c2R - 1) * (Zlo + M₁R) := by
          have h4b2 : (0 : ℝ) < 4 * bR ^ 2 := by positivity
          suffices hpoly : 0 < 4 * bR ^ 2 * (2 * M₁R * (Zlo - M₁R) - (c2R - 1) * (Zlo + M₁R)) by
            nlinarith only [hpoly, h4b2]
          rcases Nat.eq_zero_or_pos c1 with hc10 | hc1pos
          · have hc1R_0 : c1R = 0 := by dsimp only [c1R]; exact_mod_cast hc10
            rcases hd1_cases with hd10 | hd11 <;> rcases hd2_cases with hd20 | hd21
            · have hd1R_0 : d1R = 0 := by dsimp only [d1R]; exact_mod_cast hd10
              have hd2R_0 : d2R = 0 := by dsimp only [d2R]; exact_mod_cast hd20
              have hid : 4 * bR ^ 2 * (2 * M₁R * (Zlo - M₁R) - (c2R - 1) * (Zlo + M₁R)) =
                  16 * s ^ 4 + 128 * s ^ 3 + 368 * s ^ 2 + 448 * s + 192 := by
                dsimp only [Zlo]; rw [hc2R_eq, hc1pR_eq, hc1R_0, hd1R_0, hd2R_0, hM1R_eq, hb_sub, hc1R_0]
                field_simp [show 0 + 2 + s ≠ 0 by linarith]; ring
              rw [hid]; positivity
            · exact (heq_case ⟨hc10, hd10, hd21⟩).elim
            · have hd1R_1 : d1R = 1 := by dsimp only [d1R]; exact_mod_cast hd11
              have hd2R_0 : d2R = 0 := by dsimp only [d2R]; exact_mod_cast hd20
              have hid : 4 * bR ^ 2 * (2 * M₁R * (Zlo - M₁R) - (c2R - 1) * (Zlo + M₁R)) =
                  32 * s ^ 4 + 264 * s ^ 3 + 784 * s ^ 2 + 984 * s + 432 := by
                dsimp only [Zlo]; rw [hc2R_eq, hc1pR_eq, hc1R_0, hd1R_1, hd2R_0, hM1R_eq, hb_sub, hc1R_0]
                field_simp [show 0 + 2 + s ≠ 0 by linarith]; ring
              rw [hid]; positivity
            · have hd1R_1 : d1R = 1 := by dsimp only [d1R]; exact_mod_cast hd11
              have hd2R_1 : d2R = 1 := by dsimp only [d2R]; exact_mod_cast hd21
              have hid : 4 * bR ^ 2 * (2 * M₁R * (Zlo - M₁R) - (c2R - 1) * (Zlo + M₁R)) =
                  16 * s ^ 4 + 136 * s ^ 3 + 408 * s ^ 2 + 502 * s + 204 := by
                dsimp only [Zlo]; rw [hc2R_eq, hc1pR_eq, hc1R_0, hd1R_1, hd2R_1, hM1R_eq, hb_sub, hc1R_0]
                field_simp [show 0 + 2 + s ≠ 0 by linarith]; ring
              rw [hid]; positivity
          · set tR : ℝ := c1R - 1
            have htR0 : (0 : ℝ) ≤ tR := by
              have : (1 : ℝ) ≤ c1R := by dsimp only [c1R]; exact_mod_cast hc1pos
              dsimp only [tR]; linarith
            have hc1_sub : c1R = tR + 1 := by dsimp only [tR]; ring
            rcases hd1_cases with hd10 | hd11 <;> rcases hd2_cases with hd20 | hd21
            · have hd1R_0 : d1R = 0 := by dsimp only [d1R]; exact_mod_cast hd10
              have hd2R_0 : d2R = 0 := by dsimp only [d2R]; exact_mod_cast hd20
              have hid : 4 * bR ^ 2 * (2 * M₁R * (Zlo - M₁R) - (c2R - 1) * (Zlo + M₁R)) =
                  16 * s ^ 4 + 72 * s ^ 3 * tR + 200 * s ^ 3 + 116 * s ^ 2 * tR ^ 2 + 668 * s ^ 2 * tR +
                  920 * s ^ 2 + 80 * s * tR ^ 3 + 710 * s * tR ^ 2 + 2022 * s * tR + 1840 * s +
                  20 * tR ^ 4 + 242 * tR ^ 3 + 1060 * tR ^ 2 + 1990 * tR + 1344 := by
                dsimp only [Zlo]; rw [hc2R_eq, hc1pR_eq, hd1R_0, hd2R_0, hM1R_eq, hb_sub, hc1_sub]
                field_simp [show tR + 1 + 2 + s ≠ 0 by linarith]; ring
              rw [hid]; positivity
            · have hd1R_0 : d1R = 0 := by dsimp only [d1R]; exact_mod_cast hd10
              have hd2R_1 : d2R = 1 := by dsimp only [d2R]; exact_mod_cast hd21
              have hid : 4 * bR ^ 2 * (2 * M₁R * (Zlo - M₁R) - (c2R - 1) * (Zlo + M₁R)) =
                  8 * s ^ 3 * tR + 8 * s ^ 3 + 20 * s ^ 2 * tR ^ 2 + 88 * s ^ 2 * tR + 68 * s ^ 2 +
                  16 * s * tR ^ 3 + 126 * s * tR ^ 2 + 292 * s * tR + 182 * s +
                  4 * tR ^ 4 + 46 * tR ^ 3 + 182 * tR ^ 2 + 290 * tR + 150 := by
                dsimp only [Zlo]; rw [hc2R_eq, hc1pR_eq, hd1R_0, hd2R_1, hM1R_eq, hb_sub, hc1_sub]
                field_simp [show tR + 1 + 2 + s ≠ 0 by linarith]; ring
              rw [hid]; positivity
            · have hd1R_1 : d1R = 1 := by dsimp only [d1R]; exact_mod_cast hd11
              have hd2R_0 : d2R = 0 := by dsimp only [d2R]; exact_mod_cast hd20
              have hid : 4 * bR ^ 2 * (2 * M₁R * (Zlo - M₁R) - (c2R - 1) * (Zlo + M₁R)) =
                  32 * s ^ 4 + 136 * s ^ 3 * tR + 400 * s ^ 3 + 212 * s ^ 2 * tR ^ 2 + 1256 * s ^ 2 * tR +
                  1828 * s ^ 2 + 144 * s * tR ^ 3 + 1286 * s * tR ^ 2 + 3762 * s * tR + 3604 * s +
                  36 * tR ^ 4 + 430 * tR ^ 3 + 1892 * tR ^ 2 + 3634 * tR + 2568 := by
                dsimp only [Zlo]; rw [hc2R_eq, hc1pR_eq, hd1R_1, hd2R_0, hM1R_eq, hb_sub, hc1_sub]
                field_simp [show tR + 1 + 2 + s ≠ 0 by linarith]; ring
              rw [hid]; positivity
            · have hd1R_1 : d1R = 1 := by dsimp only [d1R]; exact_mod_cast hd11
              have hd2R_1 : d2R = 1 := by dsimp only [d2R]; exact_mod_cast hd21
              have hid : 4 * bR ^ 2 * (2 * M₁R * (Zlo - M₁R) - (c2R - 1) * (Zlo + M₁R)) =
                  16 * s ^ 4 + 72 * s ^ 3 * tR + 208 * s ^ 3 + 116 * s ^ 2 * tR ^ 2 + 676 * s ^ 2 * tR +
                  968 * s ^ 2 + 80 * s * tR ^ 3 + 702 * s * tR ^ 2 + 2016 * s * tR + 1896 * s +
                  20 * tR ^ 4 + 234 * tR ^ 3 + 1006 * tR ^ 2 + 1884 * tR + 1296 := by
                dsimp only [Zlo]; rw [hc2R_eq, hc1pR_eq, hd1R_1, hd2R_1, hM1R_eq, hb_sub, hc1_sub]
                field_simp [show tR + 1 + 2 + s ≠ 0 by linarith]; ring
              rw [hid]; positivity
        have hstrict : -1 < -c2R + M₁R * (2 * y / (2 + y)) := by
          rw [hpade_eq]
          have heq : 1 - c2R + 2 * M₁R * (Zlo - M₁R) / (Zlo + M₁R) =
              (2 * M₁R * (Zlo - M₁R) - (c2R - 1) * (Zlo + M₁R)) / (Zlo + M₁R) := by
            field_simp [hZlo_pos.ne']; ring
          have hpos : 0 < 1 - c2R + 2 * M₁R * (Zlo - M₁R) / (Zlo + M₁R) := by
            rw [heq]; exact div_pos hnum_pos hZlo_pos
          linarith
        have hmul_log := mul_le_mul_of_nonneg_left hpade hM1R_pos.le
        have hLv_gt : -1 < L v := by
          dsimp only [L]; rw [hψv, Real.log_one, sub_zero]
          linarith only [hP2low, hmul_log, hstrict]
        exact ⟨hLv_gt.le, fun heq => (ne_of_gt hLv_gt heq).elim⟩
  -- **3-Line Out-Closed `supp(μ)` Equality Kill (ZERO `TightPair`!):**
  by_contra hle
  have hleNat : V.card ≤ q * (q + 2) := by dsimp only [r] at hle; omega
  have hleR : ((V.card : ℝ) - 1) - ((q * (q + 2) : ℕ) : ℝ) ≤ -1 := by
    have : (V.card : ℝ) ≤ ((q * (q + 2) : ℕ) : ℝ) := by exact_mod_cast hleNat
    linarith
  have hsum_ge : -1 ≤ ∑ v ∈ V, μ v * L v := by
    calc (-1 : ℝ) = ∑ v ∈ V, μ v * (-1) := by rw [← sum_mul, hsum, one_mul]
      _ ≤ ∑ v ∈ V, μ v * L v := sum_le_sum fun v hv => mul_le_mul_of_nonneg_left (hlocal v hv).1 (hnn v hv)
  have hsum_eq : ∑ v ∈ V, μ v * (L v + 1) = 0 := by
    have h1 : ∑ v ∈ V, μ v * (L v + 1) = (∑ v ∈ V, μ v * L v) + 1 := by
      have : ∀ v ∈ V, μ v * (L v + 1) = μ v * L v + μ v := fun v _ => by ring
      rw [sum_congr rfl this, sum_add_distrib, hsum]
    linarith only [h1, hglobal, hleR, hsum_ge]
  let W := V.filter (fun v => 0 < μ v)
  have hWne : W.Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    have hall0 : ∀ v ∈ V, μ v = 0 := fun v hv => by
      by_contra hne0
      have : v ∈ W := mem_filter.mpr ⟨hv, lt_of_le_of_ne (hnn v hv) (Ne.symm hne0)⟩
      rw [hemp] at this; exact notMem_empty v this
    have := sum_eq_zero hall0; linarith
  have hW_eq : ∀ v ∈ W, L v = -1 := by
    intro v hv
    have hvV := (mem_filter.mp hv).1
    have hμpos := (mem_filter.mp hv).2
    have hterm := (sum_eq_zero_iff_of_nonneg fun u hu =>
      mul_nonneg (hnn u hu) (by have := (hlocal u hu).1; linarith)).mp hsum_eq v hvV
    have := (mul_eq_zero.mp hterm).resolve_left hμpos.ne'
    linarith
  have hW_closed : ∀ v ∈ W, outN D V v ⊆ W := by
    intro v hv u hu
    have hvV := (mem_filter.mp hv).1
    have hμv := (mem_filter.mp hv).2
    have huV := (mem_outN.mp hu).1
    have huP : u ∈ puncture D V v b₁ := by
      have hu1 : u ∈ puncture D V v 1 := by
        rw [puncture, Icc_self, singleton_biUnion, bfs_one_eq_outN free (by omega) hvV]; exact hu
      exact puncture_mono (by dsimp only [b₁]; omega : 1 ≤ b₁) hu1
    have hKpos : 0 < K v u := by
      simp [K, huP]; exact div_pos (hψpos u huV) (hZpos v hvV)
    have hμu : μ v * K v u ≤ μ u := by
      rw [hstat u huV]
      exact single_le_sum (fun x hx => mul_nonneg (hnn x hx) (hKnn x hx u huV)) hvV
    exact mem_filter.mpr ⟨huV, lt_of_lt_of_le (mul_pos hμv hKpos) hμu⟩
  obtain ⟨v, hvW⟩ := hWne
  have hvV := (mem_filter.mp hvW).1
  obtain ⟨x, hx⟩ := ((hlocal v hvV).2 (hW_eq v hvW)).2
  obtain ⟨hxb, hxf⟩ := mem_inter.mp hx
  have hwk : Walk D V v x b := bfs_depth b x hxb
  have hstep_walk : ∃ u ∈ outN D V v, Walk D V u x b₁ := by
    have hb_eq : b = b₁ + 1 := by dsimp only [b₁]; omega
    rw [hb_eq] at hwk
    cases hwk with
    | @step _ u _ _ huV hvu wk' =>
      exact ⟨u, mem_outN.mpr ⟨huV, hvu⟩, wk'⟩
  obtain ⟨u, huOut, wk_ux⟩ := hstep_walk
  have huW : u ∈ W := hW_closed v hvW huOut
  have huV : u ∈ V := (mem_outN.mp huOut).1
  have hxu : x ≠ u := by
    intro heq
    have hu1 : u ∈ bfs D V v 1 := by rw [bfs_one_eq_outN free (by omega) hvV]; exact huOut
    exact disjoint_left.mp (bfs_disj 1 b (by omega)) hu1 (heq ▸ hxb)
  have hxP : x ∈ puncture D V u b₁ := by
    have hxB : x ∈ ball D V u b₁ := mem_ball.mpr ⟨bfs_sub hvV b hxb, b₁, le_rfl, wk_ux⟩
    rw [ball_eq_insert_puncture huV b₁, mem_insert] at hxB
    exact hxB.resolve_left hxu
  have hemp := ((hlocal u huV).2 (hW_eq u huW)).1
  have hxIn : x ∈ puncture D V u b₁ ∩ fanN := mem_inter.mpr ⟨hxP, hxf⟩
  rw [hemp] at hxIn
  exact notMem_empty x hxIn

/-! ### 5. Grand Unconditional Second-Subdiagonal Theorem (`395 ≤ q`) -/

set_option maxHeartbeats 800000 in
/-- **THE GRAND UNCONDITIONAL ALL-LARGE-`q` SECOND-SUBDIAGONAL THEOREM (`395 ≤ q`, BOTH ODD AND EVEN!):**
Every nonempty `q`-free `(q + 2)`-min-out-degree digraph (`395 ≤ q`, NO bi-regularity hypothesis,
ZERO `TightPair`!) has strictly more than `q * (q + 2)` vertices (`CHdegAt q (q + 2)`). -/
theorem chdegAt_subdiag2_ge_395 {q : ℕ} (hq : 395 ≤ q) : CHdegAt q (q + 2) := by
  intro D V ne deg free
  classical
  -- Step 1: Thin excess out-arcs to exact `(q + 2)`-out-regularity via `exists_outEq`.
  obtain ⟨D', hsub, reg'⟩ := exists_outEq deg
  have free' : QFree D' V q := qfree_sub hsub free
  let fanN₂ : Finset ℕ := V.filter (fun w => ∃ N' T, IsMinFan2 D' V q N' T ∧ w ∈ N')
  have hmem_fanN₂ : ∀ {w N' T}, IsMinFan2 D' V q N' T → w ∈ N' → w ∈ fanN₂ := fun {_ N' T} hfan hw =>
    mem_filter.mpr ⟨hfan.1 hw, N', T, hfan, hw⟩
  -- Step 2: Shared non-fan BFS floor & fan-counting lemma (`L = bfs D' V v`, `shift = 0`).
  have hnonfan_floors : ∀ v ∈ V,
      let L := bfs D' V v
      (∀ s, 1 ≤ s → s ≤ q / 2 + 1 →
        (q + 2) * s - layerFan2Count D' V q L s ≤ (puncture D' V v s).card) ∧
      (∀ b₁, 1 ≤ b₁ → b₁ ≤ q / 2 →
        (q + 1) * layerFan2Count D' V q L (b₁ + 1) ≤ (puncture D' V v b₁ ∩ fanN₂).card) := by
    intro v hv
    set L := bfs D' V v
    have hL1 : q + 2 - 0 ≤ (L 1).card := by
      dsimp only [L]; rw [bfs_one_eq_outN free' (by omega) hv, reg' v hv]; omega
    have hL12 : 2 * (q + 2) - 0 - layerFan2Count D' V q L 2 ≤ ((Icc 1 2).biUnion L).card := by
      have h1 : (L 1).card = q + 2 := by dsimp only [L]; rw [bfs_one_eq_outN free' (by omega) hv, reg' v hv]
      have h2 : (Icc 1 2).biUnion L = puncture D' V v 2 := rfl
      have hcard2 : (puncture D' V v 2).card = (L 1).card + (L 2).card := by
        rw [puncture_card, show Icc 1 2 = {1, 2} by decide, sum_pair (by decide : (1 : ℕ) ≠ 2)]
      rw [h2, hcard2]
      have hL2ge : q + 1 ≤ (L 2).card := by
        have := bfs_layer2_ge_subdiag free' (by omega) (by omega) (by omega) hv reg'
        dsimp only [L]; omega
      by_cases hL2big : q + 2 ≤ (L 2).card
      · omega
      · have hL2eq : (L 2).card = q + 1 := by omega
        have hcl1 : ∀ z ∈ L 1, outN D' V z ⊆ L 1 ∪ L 2 := by
          intro z hz y hy
          have hy2 := puncture_step (k := 1) free' hv (by omega)
            (mem_biUnion.mpr ⟨1, mem_Icc.mpr ⟨le_rfl, le_rfl⟩, hz⟩) hy
          obtain ⟨i, hi, hyi⟩ := mem_biUnion.mp hy2
          have hi_eq : i = 1 ∨ i = 2 := by have := mem_Icc.mp hi; omega
          rcases hi_eq with rfl | rfl
          · exact mem_union_left _ hyi
          · exact mem_union_right _ hyi
        have hnosink : ∀ z ∈ L 1, 1 ≤ (outN D' (L 1) z).card := by
          intro z hz
          by_contra h0
          have hsub2 : outN D' V z ⊆ L 2 := by
            intro y hy
            rcases mem_union.mp (hcl1 z hz hy) with hy1 | hy2
            · have : y ∈ outN D' (L 1) z := mem_outN.mpr ⟨hy1, (mem_outN.mp hy).2⟩
              have := card_pos.mpr ⟨y, this⟩; omega
            · exact hy2
          have := (reg' z (bfs_sub hv 1 hz)).ge.trans (card_le_card hsub2); omega
        have hmf : HasMinFan2 D' V q (L 1) (L 2) :=
          exists_minFan2_of_closed_sinkFree (by omega) free' (bfs_sub hv 1) (bfs_sub hv 2)
            (bfs_disj 1 2 (by decide)) (card_pos.mp (by omega)) (by omega) (by omega)
            hnosink hcl1 (fun z hz => (reg' z (bfs_sub hv 1 hz)).ge)
        have hfc2 := layerFan2Count_succ_of_fan D' V q L (s := 1) le_rfl hmf
        rw [layerFan2Count_one, Nat.zero_add] at hfc2
        rw [hfc2]; omega
    have hfloor := rootStratQ2_floor_ge_395 (L := L) (shift := 0) hq free' reg' (by omega)
      (fun i _ _ => bfs_sub hv i) (fun i j _ _ _ _ hne => bfs_disj i j hne)
      (fun i hi1 hik x hx y hy => puncture_step (k := i) free' hv (by omega)
        (mem_biUnion.mpr ⟨i, mem_Icc.mpr ⟨hi1, le_rfl⟩, hx⟩) hy)
      hL1 hL12
    refine ⟨fun s hs1 hsq => by
      have h := hfloor s hs1 hsq
      rw [Nat.sub_zero] at h
      exact h, ?_⟩
    intro b₁ hb₁1 hb₁q
    let F := (Icc 1 b₁).filter (fun i => HasMinFan2 D' V q (L i) (L (i + 1)))
    have hFsub : F.biUnion (fun i => L i ∩ fanN₂) ⊆ puncture D' V v b₁ ∩ fanN₂ := by
      intro x hx
      obtain ⟨i, hiF, hxi⟩ := mem_biUnion.mp hx
      obtain ⟨hiI, _⟩ := mem_filter.mp hiF
      obtain ⟨hxiL, hxf⟩ := mem_inter.mp hxi
      exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨i, hiI, hxiL⟩, hxf⟩
    have hFdisj : Set.PairwiseDisjoint (F : Set ℕ) (fun i => L i ∩ fanN₂) := fun i _ j _ hne =>
      (bfs_disj i j hne).mono inter_subset_left inter_subset_left
    have hFcard_ge : (q + 1) * F.card ≤ (F.biUnion (fun i => L i ∩ fanN₂)).card := by
      rw [card_biUnion hFdisj]
      calc (q + 1) * F.card = ∑ _i ∈ F, (q + 1) := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
        _ ≤ ∑ i ∈ F, (L i ∩ fanN₂).card := sum_le_sum fun i hi => by
            obtain ⟨N', hN'L, hN'fan⟩ := (mem_filter.mp hi).2
            have hsubN' : N' ⊆ L i ∩ fanN₂ := fun x hx =>
              mem_inter.mpr ⟨hN'L hx, hmem_fanN₂ hN'fan hx⟩
            exact hN'fan.2.2.2.1.trans (card_le_card hsubN')
    have hFcard_eq : F.card = layerFan2Count D' V q L (b₁ + 1) := by
      dsimp only [F]; unfold layerFan2Count; rw [Nat.add_sub_cancel]
    rw [← hFcard_eq]
    exact hFcard_ge.trans (card_le_card hFsub)
  -- Step 3: Shared fan-vertex floor & fan-counting lemma (`L = setLayer2 D' V T_w`, `shift = k_w ∈ {1, 2}`).
  have hfan_floors : ∀ w ∈ V, w ∈ fanN₂ →
      ∃ L : ℕ → Finset ℕ,
        (∀ s, 1 ≤ s → s ≤ q / 2 + 1 →
          (q + 2) * s + (s - 1) - layerFan2Count D' V q L s ≤ (puncture D' V w s).card) ∧
        (∀ b₁, 1 ≤ b₁ → b₁ ≤ q / 2 →
          b₁ + (q + 1) * layerFan2Count D' V q L (b₁ + 1) ≤ (puncture D' V w b₁ ∩ fanN₂).card) := by
    intro w _ hwf
    obtain ⟨hwV, N₀, T₀, hfan, hwN⟩ := mem_filter.mp hwf
    set kw := (outN D' N₀ w).card
    have hkw_ge1 : 1 ≤ kw := minFan2_sinkFree (by omega) hfan w hwN
    have hkw_le2 : kw ≤ 2 := sc_qfree_outdeg_le_two (by omega) free' hfan hwN
    let Tw := outN D' T₀ w
    have hTw_sub_T : Tw ⊆ T₀ := outN_subset
    have hTw_sub_V : Tw ⊆ V := hTw_sub_T.trans hfan.2.1
    have hTw_card : Tw.card = q + 2 - kw := by
      have hout_eq : outN D' V w = outN D' N₀ w ∪ Tw := by
        ext y; simp only [mem_union, Tw, mem_outN]
        constructor
        · intro ⟨hyV, hwy⟩
          rcases mem_union.mp (hfan.2.2.2.2.2.2.2 w hwN (mem_outN.mpr ⟨hyV, hwy⟩)) with hyN | hyT
          · exact Or.inl ⟨hyN, hwy⟩
          · exact Or.inr ⟨hyT, hwy⟩
        · rintro (⟨hyN, hwy⟩ | ⟨hyT, hwy⟩)
          · exact ⟨hfan.1 hyN, hwy⟩
          · exact ⟨hfan.2.1 hyT, hwy⟩
      have hdisj_NT : Disjoint (outN D' N₀ w) Tw := hfan.2.2.1.mono outN_subset outN_subset
      have hc := reg' w hwV
      rw [hout_eq, card_union_of_disjoint hdisj_NT] at hc
      dsimp only [kw]; omega
    set L := setLayer2 D' V Tw
    have hL1 : q + 2 - kw ≤ (L 1).card := by simp only [L, setLayer2]; omega
    have hL12 : 2 * (q + 2) - kw - layerFan2Count D' V q L 2 ≤ ((Icc 1 2).biUnion L).card := by
      have hIcc2 : Icc 1 2 = {1, 2} := by decide
      have hdisj12 : Disjoint (L 1) (L 2) := setLayer2_disj D' V Tw 1 2 le_rfl (by decide) (by decide)
      have hcard12 : ((Icc 1 2).biUnion L).card = (L 1).card + (L 2).card := by
        rw [hIcc2, biUnion_insert, singleton_biUnion, card_union_of_disjoint hdisj12]
      have hL1V : L 1 ⊆ V := by simp only [L, setLayer2]; exact hTw_sub_V
      have hL2V : L 2 ⊆ V := by
        simp only [L, setLayer2]; exact sdiff_subset.trans (setBall2_sub hTw_sub_V 1)
      have hcl1 : ∀ z ∈ L 1, outN D' V z ⊆ L 1 ∪ L 2 := by
        intro z hz y hy
        have hstep := setLayer2_step D' V Tw 1 le_rfl z hz hy
        rw [hIcc2, biUnion_insert, singleton_biUnion] at hstep; exact hstep
      rw [hcard12]
      by_cases hsink : ∃ t0 ∈ L 1, (outN D' (L 1) t0).card = 0
      · obtain ⟨t0, ht0, ht0_sink⟩ := hsink
        have hsub2 : outN D' V t0 ⊆ L 2 := fun y hy => by
          rcases mem_union.mp (hcl1 t0 ht0 hy) with hy1 | hy2
          · have : y ∈ outN D' (L 1) t0 := mem_outN.mpr ⟨hy1, (mem_outN.mp hy).2⟩
            have := card_pos.mpr ⟨y, this⟩; omega
          · exact hy2
        have hL2ge : q + 2 ≤ (L 2).card := (reg' t0 (hL1V ht0)).ge.trans (card_le_card hsub2)
        have hL1eq : (L 1).card = q + 2 - kw := by simp only [L, setLayer2]; exact hTw_card
        omega
      · have hnosink : ∀ t ∈ L 1, 1 ≤ (outN D' (L 1) t).card := fun t ht => by
          by_contra h0; exact hsink ⟨t, ht, by omega⟩
        have hL1gtq : q < (L 1).card := by
          by_contra hle
          obtain ⟨t0, ht0, hsk⟩ := exists_sink (free'.mono_set hL1V)
            (card_pos.mp (by simp only [L, setLayer2]; omega)) (by omega : (L 1).card ≤ q)
          obtain ⟨y, hy⟩ := card_pos.mp (hnosink t0 ht0)
          exact hsk y (mem_outN.mp hy).1 (mem_outN.mp hy).2
        have hL1eq : (L 1).card = q + 1 := by simp only [L, setLayer2] at hL1gtq ⊢; omega
        have hkw1 : kw = 1 := by simp only [L, setLayer2] at hL1eq; omega
        have hdeg1 := qfree_card_succ_outdeg_one (by omega) (free'.mono_set hL1V) hL1eq hnosink
        have hL2ge : q + 1 ≤ (L 2).card := by
          obtain ⟨t0, ht0⟩ := card_pos.mp (by omega : 0 < (L 1).card)
          have hsplit : outN D' V t0 ⊆ outN D' (L 1) t0 ∪ L 2 := fun y hy => by
            rcases mem_union.mp (hcl1 t0 ht0 hy) with hy1 | hy2
            · exact mem_union_left _ (mem_outN.mpr ⟨hy1, (mem_outN.mp hy).2⟩)
            · exact mem_union_right _ hy2
          have hc := (reg' t0 (hL1V ht0)).ge.trans ((card_le_card hsplit).trans (card_union_le _ _))
          rw [hdeg1 t0 ht0] at hc; omega
        by_cases hL2big : q + 2 ≤ (L 2).card
        · omega
        · have hmf : HasMinFan2 D' V q (L 1) (L 2) :=
            exists_minFan2_of_closed_sinkFree (by omega) free' hL1V hL2V hdisj12
              (card_pos.mp (by omega)) (by omega) (by omega) hnosink hcl1
              (fun z hz => (reg' z (hL1V hz)).ge)
          have hfc2 := layerFan2Count_succ_of_fan D' V q L (s := 1) le_rfl hmf
          rw [layerFan2Count_one, Nat.zero_add] at hfc2
          rw [hfc2]; omega
    have hfloor := rootStratQ2_floor_ge_395 (L := L) (shift := kw) hq free' reg' hkw_le2
      (fun i hi1 _ => by
        have h1 : L i ⊆ (Icc 1 i).biUnion L := subset_biUnion_of_mem L (mem_Icc.mpr ⟨hi1, le_rfl⟩)
        rw [biUnion_setLayer2 D' V Tw i hi1] at h1
        exact h1.trans (setBall2_sub hTw_sub_V (i - 1)))
      (fun i j hi1 _ hj1 _ hne => setLayer2_disj D' V Tw i j hi1 hj1 hne)
      (fun i hi1 _ => setLayer2_step D' V Tw i hi1) hL1 hL12
    have hball_disj : ∀ s, 1 ≤ s → s ≤ q / 2 + 1 → Disjoint (setBall2 D' V Tw (s - 1)) N₀ :=
      fun s hs1 hsq => minFan2_ball_disj (by omega) free' reg' hfan hTw_sub_T hs1 hsq
    have hball_sub_punc : ∀ s, 1 ≤ s → s ≤ q / 2 + 1 → setBall2 D' V Tw (s - 1) ⊆ puncture D' V w s := by
      intro s hs1 hsq x hxb
      have hx_notN : x ∉ N₀ := disjoint_left.mp (hball_disj s hs1 hsq) hxb
      have hx_ne_w : x ≠ w := fun he => hx_notN (he ▸ hwN)
      obtain ⟨t, ht, l, hl, wk⟩ := setBall2_walk hTw_sub_V (s - 1) x hxb
      have hwt : D' w t = true := (mem_outN.mp ht).2
      have hball : x ∈ ball D' V w s :=
        mem_ball.mpr ⟨setBall2_sub hTw_sub_V (s - 1) hxb, l + 1, by omega, .step (hTw_sub_V ht) hwt wk⟩
      rw [ball_eq_insert_puncture hwV s, mem_insert] at hball
      exact hball.resolve_left hx_ne_w
    refine ⟨L, ?_, ?_⟩
    · intro s hs1 hsq
      have hfl := hfloor s hs1 hsq
      rw [biUnion_setLayer2 D' V Tw s hs1] at hfl
      have hint := minFan2_internal_puncture_ge (by omega) free' hfan hwN s hs1
        (by have : (outN D' N₀ w).card ≤ 2 := hkw_le2; omega)
      have hdisj_IB : Disjoint (puncture D' N₀ w s) (setBall2 D' V Tw (s - 1)) :=
        (hball_disj s hs1 hsq).symm.mono_left (fun x hx => puncture_sub hwN hx)
      have hsub_u : puncture D' N₀ w s ∪ setBall2 D' V Tw (s - 1) ⊆ puncture D' V w s :=
        union_subset (fun x hx => (mem_inter.mp (minFan2_internal_puncture_sub hfan.1 hwN hx)).1)
          (hball_sub_punc s hs1 hsq)
      have hc := card_le_card hsub_u
      rw [card_union_of_disjoint hdisj_IB] at hc
      have hfc_s : layerFan2Count D' V q L s ≤ s := by
        have := layerFan2Count_le_pred D' V q L s; omega
      have hsub_ok : kw + layerFan2Count D' V q L s ≤ (q + 2) * s := by
        nlinarith only [hq, hkw_le2, hs1, hfc_s]
      dsimp only [kw] at hfl hsub_ok
      omega
    · intro b₁ hb₁1 hb₁q
      let F := (Icc 1 b₁).filter (fun i => HasMinFan2 D' V q (L i) (L (i + 1)))
      have hF_sub_ball : F.biUnion (fun i => L i ∩ fanN₂) ⊆ setBall2 D' V Tw (b₁ - 1) := by
        intro x hx
        obtain ⟨i, hiF, hxi⟩ := mem_biUnion.mp hx
        obtain ⟨hiI, _⟩ := mem_filter.mp hiF
        rw [← biUnion_setLayer2 D' V Tw b₁ hb₁1]
        exact mem_biUnion.mpr ⟨i, hiI, (mem_inter.mp hxi).1⟩
      have hF_sub : F.biUnion (fun i => L i ∩ fanN₂) ⊆ puncture D' V w b₁ ∩ fanN₂ := by
        intro x hx
        obtain ⟨i, hiF, hxi⟩ := mem_biUnion.mp hx
        exact mem_inter.mpr ⟨hball_sub_punc b₁ hb₁1 (by omega) (hF_sub_ball hx), (mem_inter.mp hxi).2⟩
      have hI_sub : puncture D' N₀ w b₁ ⊆ puncture D' V w b₁ ∩ fanN₂ := fun x hx =>
        mem_inter.mpr ⟨(mem_inter.mp (minFan2_internal_puncture_sub hfan.1 hwN hx)).1,
          hmem_fanN₂ hfan (puncture_sub hwN hx)⟩
      have hdisj_IF : Disjoint (puncture D' N₀ w b₁) (F.biUnion (fun i => L i ∩ fanN₂)) :=
        (hball_disj b₁ hb₁1 (by omega)).symm.mono (fun x hx => puncture_sub hwN hx) hF_sub_ball
      have hFdisj : Set.PairwiseDisjoint (F : Set ℕ) (fun i => L i ∩ fanN₂) := fun i hi j hj hne =>
        (setLayer2_disj D' V Tw i j (mem_Icc.mp (mem_filter.mp hi).1).1
          (mem_Icc.mp (mem_filter.mp hj).1).1 hne).mono inter_subset_left inter_subset_left
      have hFcard_ge : (q + 1) * F.card ≤ (F.biUnion (fun i => L i ∩ fanN₂)).card := by
        rw [card_biUnion hFdisj]
        calc (q + 1) * F.card = ∑ _i ∈ F, (q + 1) := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
          _ ≤ ∑ i ∈ F, (L i ∩ fanN₂).card := sum_le_sum fun i hi => by
              obtain ⟨N', hN'L, hN'fan⟩ := (mem_filter.mp hi).2
              have hsubN' : N' ⊆ L i ∩ fanN₂ := fun x hx =>
                mem_inter.mpr ⟨hN'L hx, hmem_fanN₂ hN'fan hx⟩
              exact hN'fan.2.2.2.1.trans (card_le_card hsubN')
      have hint := minFan2_internal_puncture_ge (by omega) free' hfan hwN b₁ hb₁1
        (by have : (outN D' N₀ w).card ≤ 2 := hkw_le2; omega)
      have hc := card_le_card (union_subset hI_sub hF_sub)
      rw [card_union_of_disjoint hdisj_IF] at hc
      have hFcard_eq : F.card = layerFan2Count D' V q L (b₁ + 1) := by
        dsimp only [F]; unfold layerFan2Count; rw [Nat.add_sub_cancel]
      rw [← hFcard_eq]; dsimp only [kw] at hkw_ge1; omega
  -- Step 4: Dispatch by parity of `q` into `ballWalk_tilted_q2_even` or `ballWalk_tilted_q2_odd`!
  rcases Nat.mod_two_eq_zero_or_one q with heven | hodd
  · refine ballWalk_tilted_q2_even (D := D') (V := V) (fanN := fanN₂) (q := q)
      (by omega) heven ne free' reg' ?_ ?_
    · intro v hv _
      obtain ⟨hfl, hfc⟩ := hnonfan_floors v hv
      set L := bfs D' V v
      refine ⟨layerFan2Count D' V q L (q / 2 - 1), layerFan2Count D' V q L (q / 2),
        layerFan2Count D' V q L (q / 2 + 1),
        by have := layerFan2Count_le_pred D' V q L (q / 2 - 1); omega,
        layerFan2Count_mono D' V q L (by omega),
        by have := layerFan2Count_succ_le D' V q L (q / 2 - 1); rwa [show q / 2 - 1 + 1 = q / 2 by omega] at this,
        layerFan2Count_mono D' V q L (by omega),
        layerFan2Count_succ_le D' V q L (q / 2),
        ?_,
        by have := hfc (q / 2 - 1) (by omega) (by omega); rwa [show q / 2 - 1 + 1 = q / 2 by omega] at this,
        hfl (q / 2 - 1) (by omega) (by omega),
        hfl (q / 2 + 1) (by omega) le_rfl⟩
      rintro ⟨_, h1p0, h21⟩
      have hmf : HasMinFan2 D' V q (L (q / 2)) (L (q / 2 + 1)) := by
        by_contra hno
        have := layerFan2Count_succ_of_not_fan D' V q L (s := q / 2) (by omega) hno
        omega
      obtain ⟨N', hN'L, hN'fan⟩ := hmf
      obtain ⟨x, hxN'⟩ := card_pos.mp (by have := hN'fan.2.2.2.1; omega : 0 < N'.card)
      exact ⟨x, mem_inter.mpr ⟨hN'L hxN', hmem_fanN₂ hN'fan hxN'⟩⟩
    · intro w hw hwf
      obtain ⟨L, hfl, hfc⟩ := hfan_floors w hw hwf
      refine ⟨layerFan2Count D' V q L (q / 2 - 1), layerFan2Count D' V q L (q / 2),
        layerFan2Count D' V q L (q / 2 + 1),
        by have := layerFan2Count_le_pred D' V q L (q / 2 - 1); omega,
        layerFan2Count_mono D' V q L (by omega),
        by have := layerFan2Count_succ_le D' V q L (q / 2 - 1); rwa [show q / 2 - 1 + 1 = q / 2 by omega] at this,
        layerFan2Count_mono D' V q L (by omega),
        layerFan2Count_succ_le D' V q L (q / 2),
        by have := hfc (q / 2 - 1) (by omega) (by omega); rwa [show q / 2 - 1 + 1 = q / 2 by omega] at this,
        by have := hfl (q / 2 - 1) (by omega) (by omega); rwa [show q / 2 - 1 - 1 = q / 2 - 2 by omega] at this,
        by have := hfl (q / 2 + 1) (by omega) le_rfl; rwa [Nat.add_sub_cancel] at this⟩
  · refine ballWalk_tilted_q2_odd (D := D') (V := V) (fanN := fanN₂) (q := q)
      (by omega) hodd ne free' reg' ?_ ?_
    · intro v hv _
      obtain ⟨hfl, hfc⟩ := hnonfan_floors v hv
      set L := bfs D' V v
      exact ⟨layerFan2Count D' V q L (q / 2), layerFan2Count D' V q L (q / 2 + 1),
        layerFan2Count_le_pred D' V q L (q / 2),
        layerFan2Count_mono D' V q L (by omega),
        layerFan2Count_succ_le D' V q L (q / 2),
        hfc (q / 2) (by omega) le_rfl,
        hfl (q / 2) (by omega) (by omega),
        hfl (q / 2 + 1) (by omega) le_rfl⟩
    · intro w hw hwf
      obtain ⟨L, hfl, hfc⟩ := hfan_floors w hw hwf
      exact ⟨layerFan2Count D' V q L (q / 2), layerFan2Count D' V q L (q / 2 + 1),
        layerFan2Count_le_pred D' V q L (q / 2),
        layerFan2Count_mono D' V q L (by omega),
        layerFan2Count_succ_le D' V q L (q / 2),
        hfc (q / 2) (by omega) le_rfl,
        hfl (q / 2) (by omega) (by omega),
        by have := hfl (q / 2 + 1) (by omega) le_rfl; rwa [Nat.add_sub_cancel] at this⟩

end LeanCH.Subdiagonal

/-- info: 'LeanCH.Subdiagonal.ballWalk_tilted_q2_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.ballWalk_tilted_q2_odd
/-- info: 'LeanCH.Subdiagonal.ballWalk_tilted_q2_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.ballWalk_tilted_q2_even
/-- info: 'LeanCH.Subdiagonal.chdegAt_subdiag2_ge_395' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.chdegAt_subdiag2_ge_395
