import checkpoints.subdiagonal.BallWalkAllow1
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Exponentially Tilted Ball-Walk Discharging (`K_ψ`) for All Odd `q ≥ 9`
(`checkpoints/subdiagonal/TiltedBallWalk.lean`)

Replaces the uniform ball-walk + additive linear potential with the **exponentially tilted Markov kernel**:
  `ψ(w) = 1 + ε · 1_{fanN}(w)`,
  `Z(v) = ∑_{u ∈ P(v, b)} ψ(u) = |P(v, b)| + ε · |P(v, b) ∩ fanN|`,
  `K_ψ(v, w) = (ψ(w) / Z(v)) · 1_{w ∈ P(v, b)}`.

Because `log(1 + ε) = ε - ε²/2 + O(ε³)` saves `≈ +2b / r ≈ +1` at `w ∈ fanN` over the linear
potential `α = M₁ · ε`, choosing the smooth rational tilt
  `ε = (8 M₁ + b + 3) / (4 M₁ r)`  (`r = q + 1 = 2b + 2`, `M₁ = r b`)
simultaneously grants **BOTH**:
- **`allow = 1` on `v ∉ fanN`** for ALL `0 ≤ c ≤ ⌊(b + 1)/2⌋` (`c = 0` equality set killed
  identically via out-closed `W = supp(μ)` + `TightPair.tight_pair_host` at `k = b, q - 2k = 1`), AND
- **`allow = 1` on `w ∈ fanN`** for ALL `0 ≤ c ≤ ⌊(b + 1)/2⌋`!

This single theorem closes **100% of ALL odd `q ≥ 9`** (`q = 9, 11, 13, 15, 17, 19, 21, ...`)
at standard radii `(b, b + 1)` with ZERO need for shifted `(b - 1, b + 2)`!
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace LeanCH.Subdiagonal

open Finset LeanCH.BR.BRq2 LeanCH.BR.BRq3 LeanCH.AboveDiagonal LeanCH.Results

/-! ### 1. Elementary Padé Lower Bound `log(1 + y) ≥ 2y / (2 + y)` for `y ≥ 0` -/

private theorem log_one_add_ge_pade {y : ℝ} (hy : 0 ≤ y) :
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

/-! ### 2. Out-Closed Support Walk Invariance Helpers -/

private theorem walk_in_outClosed_tilt {D : CH.Digraph} {V W : Finset ℕ}
    (hclosed : ∀ u ∈ W, outN D V u ⊆ W) :
    ∀ {u x m}, u ∈ W → Walk D V u x m → Walk D W u x m ∧ x ∈ W
  | u, _, 0, hu, .refl _ => ⟨.refl u, hu⟩
  | u, _x, _ + 1, hu, .step hv huv wk =>
      have hvW : _ ∈ W := hclosed u hu (mem_outN.mpr ⟨hv, huv⟩)
      have ⟨wkW, hxW⟩ := walk_in_outClosed_tilt hclosed hvW wk
      ⟨.step hvW huv wkW, hxW⟩

private theorem walk_mono_set_tilt {D : CH.Digraph} {W V : Finset ℕ} (hWV : W ⊆ V) :
    ∀ {u x m}, Walk D W u x m → Walk D V u x m
  | _, _, _, .refl u => .refl u
  | _, _, _, .step hv huv wk => .step (hWV hv) huv (walk_mono_set_tilt hWV wk)

private theorem ball_eq_of_outClosed_tilt {D : CH.Digraph} {V W : Finset ℕ}
    (hWV : W ⊆ V) (hclosed : ∀ u ∈ W, outN D V u ⊆ W)
    {v : ℕ} (hv : v ∈ W) (s : ℕ) :
    ball D W v s = ball D V v s := by
  ext x; simp only [mem_ball]
  constructor
  · rintro ⟨hxW, m, hm, wk⟩; exact ⟨hWV hxW, m, hm, walk_mono_set_tilt hWV wk⟩
  · rintro ⟨_, m, hm, wk⟩; obtain ⟨wkW, hxW⟩ := walk_in_outClosed_tilt hclosed hv wk
    exact ⟨hxW, m, hm, wkW⟩

/-! ### 3. Exact Tilted Log-Reversibility Inequality -/

set_option maxHeartbeats 600000 in
/-- **Exponentially Tilted Log-Reversibility Theorem:**
For ANY positive weight function `ψ : ℕ → ℝ` (`∀ w ∈ V, 0 < ψ w`), the stationary distribution `μ`
of the tilted ball-walk kernel `K_ψ(v, w) = (ψ w / Z v) · 1_{w ∈ P(v, b)}` satisfies:
  `∑ v ∈ V, μ v * (Real.log (Z v) - Real.log (ψ v)) ≤ ∑ w ∈ V, μ w * Real.log |revPuncture w b|`. -/
theorem tilted_ballWalk_log_rev_ge {D : CH.Digraph} {V : Finset ℕ} {b : ℕ}
    {ψ μ : ℕ → ℝ}
    (hppos : ∀ v ∈ V, 0 < (puncture D V v b).card)
    (hψpos : ∀ w ∈ V, 0 < ψ w)
    (hnn : ∀ v ∈ V, 0 ≤ μ v)
    (hstat : ∀ w ∈ V,
      ∑ v ∈ V, μ v * (if w ∈ puncture D V v b then
          ψ w / (∑ u ∈ puncture D V v b, ψ u) else 0) = μ w) :
    ∑ v ∈ V, μ v * (Real.log (∑ u ∈ puncture D V v b, ψ u) - Real.log (ψ v)) ≤
      ∑ w ∈ V, μ w * Real.log ((revPuncture D V w b).card : ℝ) := by
  classical
  let Z : ℕ → ℝ := fun v => ∑ u ∈ puncture D V v b, ψ u
  have hZpos : ∀ v ∈ V, 0 < Z v := fun v hv => by
    obtain ⟨u0, hu0⟩ := card_pos.mp (hppos v hv)
    exact sum_pos' (fun u hu => (hψpos u (puncture_sub hv hu)).le)
      ⟨u0, hu0, hψpos u0 (puncture_sub hv hu0)⟩
  have hstat_rev : ∀ w ∈ V,
      ∑ v ∈ revPuncture D V w b, μ v * (ψ w / Z v) = μ w := by
    intro w hw
    have h1 := hstat w hw
    have hflt : V.filter (fun v => w ∈ puncture D V v b) = revPuncture D V w b := by
      ext v; simp [revPuncture, mem_filter]
    have heq : ∑ v ∈ V, μ v * (if w ∈ puncture D V v b then ψ w / Z v else 0) =
        ∑ v ∈ V.filter (fun v => w ∈ puncture D V v b), μ v * (ψ w / Z v) := by
      rw [sum_filter]; refine sum_congr rfl fun v _ => ?_; split_ifs <;> ring
    rw [heq, hflt] at h1; exact h1
  have hrow : ∀ w ∈ V,
      μ w * Real.log (μ w) - μ w * Real.log ((revPuncture D V w b).card : ℝ) -
        μ w * Real.log (ψ w) +
        ∑ v ∈ revPuncture D V w b, (μ v * (ψ w / Z v)) * (Real.log (Z v) - Real.log (μ v)) ≤ 0 := by
    intro w hw
    by_cases hμw : μ w = 0
    · have hzero : ∑ v ∈ revPuncture D V w b, μ v * (ψ w / Z v) = 0 := by
        rw [hstat_rev w hw, hμw]
      have hv0 : ∀ v ∈ revPuncture D V w b, μ v = 0 := by
        intro v hv
        have hvV := (mem_filter.mp hv).1
        have hterm0 := (sum_eq_zero_iff_of_nonneg fun u hu =>
          mul_nonneg (hnn u (mem_filter.mp hu).1)
            (div_nonneg (hψpos w hw).le (hZpos u (mem_filter.mp hu).1).le)).mp hzero v hv
        have hpR : ψ w / Z v ≠ 0 := (div_pos (hψpos w hw) (hZpos v hvV)).ne'
        exact (mul_eq_zero.mp hterm0).resolve_right hpR
      have hsum0 : ∑ v ∈ revPuncture D V w b,
          (μ v * (ψ w / Z v)) * (Real.log (Z v) - Real.log (μ v)) = 0 :=
        sum_eq_zero fun v hv => by rw [hv0 v hv, zero_mul, zero_mul]
      rw [hμw, hsum0]; simp
    · have hμw_pos : 0 < μ w := lt_of_le_of_ne (hnn w hw) (Ne.symm hμw)
      have hψw_pos : 0 < ψ w := hψpos w hw
      have hrev_pos : 0 < (revPuncture D V w b).card := by
        by_contra h0
        have hemp : revPuncture D V w b = ∅ := card_eq_zero.mp (by omega)
        have hst := hstat_rev w hw
        rw [hemp, sum_empty] at hst; linarith
      have hrevR : (0 : ℝ) < ((revPuncture D V w b).card : ℝ) := Nat.cast_pos.mpr hrev_pos
      have hpt : ∀ v ∈ revPuncture D V w b,
          (μ v * (ψ w / Z v)) *
            (Real.log (μ w) - Real.log ((revPuncture D V w b).card : ℝ) - Real.log (ψ w) +
              Real.log (Z v) - Real.log (μ v)) ≤
            μ w / ((revPuncture D V w b).card : ℝ) - μ v * (ψ w / Z v) := by
        intro v hv
        have hvV := (mem_filter.mp hv).1
        have hZv_pos : 0 < Z v := hZpos v hvV
        by_cases hμv : μ v = 0
        · rw [hμv, zero_mul, zero_mul, sub_zero]
          exact div_nonneg hμw_pos.le hrevR.le
        · have hμv_pos : 0 < μ v := lt_of_le_of_ne (hnn v hvV) (Ne.symm hμv)
          have harg_pos : 0 < (μ w * Z v) / (((revPuncture D V w b).card : ℝ) * μ v * ψ w) :=
            div_pos (mul_pos hμw_pos hZv_pos) (mul_pos (mul_pos hrevR hμv_pos) hψw_pos)
          have hlog := Real.log_le_sub_one_of_pos harg_pos
          have hlog_eq : Real.log ((μ w * Z v) / (((revPuncture D V w b).card : ℝ) * μ v * ψ w)) =
              Real.log (μ w) - Real.log ((revPuncture D V w b).card : ℝ) - Real.log (ψ w) +
                Real.log (Z v) - Real.log (μ v) := by
            rw [Real.log_div (mul_pos hμw_pos hZv_pos).ne'
                  (mul_pos (mul_pos hrevR hμv_pos) hψw_pos).ne',
                Real.log_mul hμw_pos.ne' hZv_pos.ne',
                Real.log_mul (mul_pos hrevR hμv_pos).ne' hψw_pos.ne',
                Real.log_mul hrevR.ne' hμv_pos.ne']
            ring
          rw [hlog_eq] at hlog
          have hwt : 0 ≤ μ v * (ψ w / Z v) := mul_nonneg hμv_pos.le (div_pos hψw_pos hZv_pos).le
          have hmul := mul_le_mul_of_nonneg_left hlog hwt
          have hrhs : (μ v * (ψ w / Z v)) *
              ((μ w * Z v) / (((revPuncture D V w b).card : ℝ) * μ v * ψ w) - 1) =
              μ w / ((revPuncture D V w b).card : ℝ) - μ v * (ψ w / Z v) := by
            field_simp [hμv_pos.ne', hZv_pos.ne', hrevR.ne', hψw_pos.ne']
          linarith only [hmul, hrhs]
      have hsum_pt := sum_le_sum hpt
      have hlhs : ∑ v ∈ revPuncture D V w b, (μ v * (ψ w / Z v)) *
            (Real.log (μ w) - Real.log ((revPuncture D V w b).card : ℝ) - Real.log (ψ w) +
              Real.log (Z v) - Real.log (μ v)) =
          μ w * Real.log (μ w) - μ w * Real.log ((revPuncture D V w b).card : ℝ) -
            μ w * Real.log (ψ w) +
            ∑ v ∈ revPuncture D V w b, (μ v * (ψ w / Z v)) * (Real.log (Z v) - Real.log (μ v)) := by
        have hsplit : ∀ v ∈ revPuncture D V w b,
            (μ v * (ψ w / Z v)) *
              (Real.log (μ w) - Real.log ((revPuncture D V w b).card : ℝ) - Real.log (ψ w) +
                Real.log (Z v) - Real.log (μ v)) =
            (μ v * (ψ w / Z v)) *
              (Real.log (μ w) - Real.log ((revPuncture D V w b).card : ℝ) - Real.log (ψ w)) +
            (μ v * (ψ w / Z v)) * (Real.log (Z v) - Real.log (μ v)) := fun v _ => by ring
        rw [sum_congr rfl hsplit, sum_add_distrib, ← sum_mul, hstat_rev w hw]; ring
      have hrhs : ∑ v ∈ revPuncture D V w b,
            (μ w / ((revPuncture D V w b).card : ℝ) - μ v * (ψ w / Z v)) = 0 := by
        rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hrevR.ne', hstat_rev w hw, sub_self]
      linarith only [hsum_pt, hlhs, hrhs]
  have htot := sum_le_sum hrow
  simp only [sum_const_zero] at htot
  rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib] at htot
  have hswap : ∑ w ∈ V, ∑ v ∈ revPuncture D V w b,
        (μ v * (ψ w / Z v)) * (Real.log (Z v) - Real.log (μ v)) =
      ∑ v ∈ V, μ v * (Real.log (Z v) - Real.log (μ v)) := by
    have hstep1 : ∀ w ∈ V, ∑ v ∈ revPuncture D V w b,
          (μ v * (ψ w / Z v)) * (Real.log (Z v) - Real.log (μ v)) =
        ∑ v ∈ V, if w ∈ puncture D V v b then
          (μ v * (ψ w / Z v)) * (Real.log (Z v) - Real.log (μ v)) else 0 := by
      intro w _; rw [← sum_filter]; congr 1
    rw [sum_congr rfl hstep1, sum_comm]
    refine sum_congr rfl fun v hv => ?_
    have hflt : V.filter (fun w => w ∈ puncture D V v b) = puncture D V v b := by
      ext w; simp only [mem_filter, and_iff_right_iff_imp]; exact fun hm => puncture_sub hv hm
    rw [← sum_filter, hflt]
    have hfac : ∀ w ∈ puncture D V v b,
        (μ v * (ψ w / Z v)) * (Real.log (Z v) - Real.log (μ v)) =
        ψ w * ((μ v / Z v) * (Real.log (Z v) - Real.log (μ v))) := fun w _ => by ring
    rw [sum_congr rfl hfac, ← sum_mul]
    change Z v * ((μ v / Z v) * (Real.log (Z v) - Real.log (μ v))) = _
    have hZv_ne : Z v ≠ 0 := (hZpos v hv).ne'
    field_simp [hZv_ne]
  rw [hswap] at htot
  have hsplit_v : ∑ v ∈ V, μ v * (Real.log (Z v) - Real.log (μ v)) =
      (∑ v ∈ V, μ v * Real.log (Z v)) - ∑ v ∈ V, μ v * Real.log (μ v) := by
    rw [← sum_sub_distrib]; refine sum_congr rfl fun v _ => by ring
  rw [hsplit_v] at htot
  have hgoal_eq : ∑ v ∈ V, μ v * (Real.log (Z v) - Real.log (ψ v)) =
      (∑ v ∈ V, μ v * Real.log (Z v)) - ∑ v ∈ V, μ v * Real.log (ψ v) := by
    rw [← sum_sub_distrib]; refine sum_congr rfl fun v _ => by ring
  rw [hgoal_eq]; linarith only [htot]

/-! ### 4. Master Odd-`q` Exponentially Tilted Discharging Theorem (`q ≥ 9`) -/

set_option maxHeartbeats 800000 in
/-- **Exponentially Tilted Ball-Walk Discharging Theorem for ALL Odd `q ≥ 9` (`O_std_TILTED`):**
At standard radii `(b, b + 1)` (`q = 2b + 1`, `b ≥ 4`), simultaneously grants:
- **`allow = 1` on `v ∉ fanN`** for ALL `0 ≤ c ≤ (b + 1) / 2`, AND
- **`allow = 1` on `w ∈ fanN`** for ALL `0 ≤ c ≤ (b + 1) / 2`! -/
theorem ballWalk_tilted_odd_allow1 {D : CH.Digraph} {V fanN : Finset ℕ} {q : ℕ}
    (hq9 : 9 ≤ q) (hodd : q % 2 = 1)
    (ne : V.Nonempty) (free : QFree D V q)
    (reg : ∀ v ∈ V, (outN D V v).card = q + 1)
    (hnonfan : ∀ v ∈ V, v ∉ fanN → ∃ c : ℕ, 2 * c ≤ q / 2 + 1 ∧
      (q + 1) * c ≤ (puncture D V v (q / 2) ∩ fanN).card ∧
      (q + 1) * (q / 2) - c ≤ (puncture D V v (q / 2)).card ∧
      (q + 1) * (q - q / 2) - c - 1 ≤ (puncture D V v (q - q / 2)).card)
    (hfan : ∀ w ∈ V, w ∈ fanN → ∃ c : ℕ, 2 * c ≤ q / 2 + 1 ∧
      q / 2 + (q + 1) * c ≤ (puncture D V w (q / 2) ∩ fanN).card ∧
      (q + 1) * (q / 2) + (q / 2 - 1) - c ≤ (puncture D V w (q / 2)).card ∧
      (q + 1) * (q - q / 2) + (q / 2 - 1) - c ≤ (puncture D V w (q - q / 2)).card) :
    q * (q + 1) < V.card := by
  classical
  set b := q / 2
  set b_hi := q - b
  set r := q + 1
  set M₁ : ℕ := r * b
  set M₂ : ℕ := r * b_hi
  have hb4 : 4 ≤ b := by dsimp only [b]; omega
  have hq_eq : q = 2 * b + 1 := by dsimp only [b]; omega
  have hbhi_eq : b_hi = b + 1 := by dsimp only [b, b_hi]; omega
  have hr_eq : r = 2 * b + 2 := by dsimp only [r, b]; omega
  have hMsum : M₁ + M₂ = q * r := by
    dsimp only [M₁, M₂]; rw [← Nat.mul_add, show b + b_hi = q by omega, Nat.mul_comm]
  have hppos : ∀ v ∈ V, 0 < (puncture D V v b).card := by
    intro v hv
    have h1 : q + 1 ≤ (puncture D V v 1).card := by
      rw [puncture_card, Icc_self, sum_singleton, bfs_one_eq_outN free (by omega) hv, reg v hv]
    have h2 : (puncture D V v 1).card ≤ (puncture D V v b).card :=
      card_le_card (puncture_mono (by omega))
    omega
  set bR : ℝ := (b : ℝ)
  set rR : ℝ := (r : ℝ)
  set M₁R : ℝ := (M₁ : ℝ)
  set M₂R : ℝ := (M₂ : ℝ)
  have hbR4 : (4 : ℝ) ≤ bR := by dsimp only [bR]; exact_mod_cast hb4
  have hrR_eq : rR = 2 * bR + 2 := by dsimp only [rR, bR]; exact_mod_cast hr_eq
  have hM1R_eq : M₁R = rR * bR := by dsimp only [M₁R, M₁, rR, bR]; push_cast; rfl
  have hrR_pos : (0 : ℝ) < rR := by linarith
  have hM1R_pos : (0 : ℝ) < M₁R := by nlinarith only [hbR4, hrR_pos, hM1R_eq]
  -- Smooth rational tilt `ε = (8 M₁ + b + 3) / (4 M₁ r)`:
  set eps : ℝ := (8 * M₁R + bR + 3) / (4 * M₁R * rR)
  have heps_pos : 0 < eps := by
    dsimp only [eps]; apply div_pos <;> nlinarith only [hbR4, hrR_pos, hM1R_pos]
  have heps_r : eps * rR = 2 + (bR + 3) / (4 * M₁R) := by
    dsimp only [eps]; field_simp [hM1R_pos.ne', hrR_pos.ne']; ring
  let ψ : ℕ → ℝ := fun w => if w ∈ fanN then 1 + eps else 1
  have hψpos : ∀ w ∈ V, 0 < ψ w := fun w _ => by
    dsimp only [ψ]; split_ifs <;> linarith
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
    dsimp only [K]
    rw [← sum_filter]
    have hflt : V.filter (fun w => w ∈ puncture D V v b) = puncture D V v b := by
      ext w; simp only [mem_filter, and_iff_right_iff_imp]; exact fun hm => puncture_sub hv hm
    rw [hflt, ← sum_div]
    exact div_self (hZpos v hv).ne'
  obtain ⟨μ, hnn, hsum, hstat⟩ := exists_markov_stationary ne hKnn hKsum
  let L : ℕ → ℝ := fun v =>
    (((puncture D V v b_hi).card : ℝ) - M₂R) + M₁R * (Real.log (Z v / M₁R) - Real.log (ψ v))
  -- Exact global average bound `∑ μ(v) L(v) ≤ |V| - 1 - q * r`!
  have hglobal : ∑ v ∈ V, μ v * L v ≤ ((V.card : ℝ) - 1) - ((q * r : ℕ) : ℝ) := by
    have hkl := tilted_ballWalk_log_rev_ge hppos hψpos hnn (fun w hw => (hstat w hw).symm)
    have hrev_le : ∀ w ∈ V, μ w * (M₁R * Real.log ((revPuncture D V w b).card : ℝ) -
          M₁R * Real.log M₁R) ≤
        μ w * (((V.card : ℝ) - 1 - ((puncture D V w b_hi).card : ℝ)) - M₁R) := by
      intro w hw
      by_cases hμw : μ w = 0
      · rw [hμw, zero_mul, zero_mul]
      · have hμw_pos : 0 < μ w := lt_of_le_of_ne (hnn w hw) (Ne.symm hμw)
        have hrev_pos : 0 < (revPuncture D V w b).card := by
          by_contra h0
          have hemp : revPuncture D V w b = ∅ := card_eq_zero.mp (by omega)
          have hst := hstat w hw
          have hst0 : ∑ v ∈ V, μ v * K v w = 0 := by
            refine sum_eq_zero fun v hv => ?_
            dsimp only [K]; split_ifs with hm
            · exfalso
              have : v ∈ revPuncture D V w b := mem_filter.mpr ⟨hv, hm⟩
              rw [hemp] at this; exact notMem_empty v this
            · ring
          dsimp only [K] at hst0; linarith
        have hrevR : (0 : ℝ) < ((revPuncture D V w b).card : ℝ) := Nat.cast_pos.mpr hrev_pos
        have hlog1 : Real.log (((revPuncture D V w b).card : ℝ) / M₁R) ≤
            ((revPuncture D V w b).card : ℝ) / M₁R - 1 :=
          Real.log_le_sub_one_of_pos (div_pos hrevR hM1R_pos)
        rw [Real.log_div hrevR.ne' hM1R_pos.ne'] at hlog1
        have hmul1 : M₁R * (Real.log ((revPuncture D V w b).card : ℝ) - Real.log M₁R) ≤
            ((revPuncture D V w b).card : ℝ) - M₁R := by
          have := mul_le_mul_of_nonneg_left hlog1 hM1R_pos.le
          have hr : M₁R * (((revPuncture D V w b).card : ℝ) / M₁R - 1) =
              ((revPuncture D V w b).card : ℝ) - M₁R := by field_simp [hM1R_pos.ne']
          linarith only [this, hr]
        -- Disjointness of `revPuncture w b`, `puncture w b_hi`, and `{w}`:
        have hdisj_rp : Disjoint (revPuncture D V w b) (puncture D V w b_hi) :=
          disjoint_left.mpr fun u h1 h2 => by
            have huV := (mem_filter.mp h1).1
            obtain ⟨m1, hm1, hum1⟩ := mem_biUnion.mp (mem_filter.mp h1).2
            obtain ⟨m2, hm2, hum2⟩ := mem_biUnion.mp h2
            have hw1 := bfs_depth m1 w hum1
            have hw2 := bfs_depth m2 u hum2
            exact free u (m1 + m2) (by have := (mem_Icc.mp hm1).1; omega)
              (by have := (mem_Icc.mp hm1).2; have := (mem_Icc.mp hm2).2; omega)
              (hw1.append hw2)
        have hnot1 : w ∉ revPuncture D V w b := fun hm => root_not_mem_puncture (mem_filter.mp hm).2
        have hnot2 : w ∉ puncture D V w b_hi := root_not_mem_puncture
        have hsubV : insert w (revPuncture D V w b ∪ puncture D V w b_hi) ⊆ V :=
          insert_subset hw (union_subset (filter_subset _ _) (fun _ hx => puncture_sub hw hx))
        have hcardV := card_le_card hsubV
        rw [card_insert_of_notMem (by simp [hnot1, hnot2]), card_union_of_disjoint hdisj_rp] at hcardV
        have hcardR : ((revPuncture D V w b).card : ℝ) + ((puncture D V w b_hi).card : ℝ) + 1 ≤
            (V.card : ℝ) := by exact_mod_cast hcardV
        exact mul_le_mul_of_nonneg_left (by linarith only [hmul1, hcardR]) hμw_pos.le
    have hsum_rev := sum_le_sum hrev_le
    have hlhs_eq : ∑ v ∈ V, μ v * (M₁R * (Real.log (Z v / M₁R) - Real.log (ψ v))) =
        M₁R * (∑ v ∈ V, μ v * (Real.log (Z v) - Real.log (ψ v))) - M₁R * Real.log M₁R := by
      have h1 : ∀ v ∈ V, μ v * (M₁R * (Real.log (Z v / M₁R) - Real.log (ψ v))) =
          M₁R * (μ v * (Real.log (Z v) - Real.log (ψ v))) - μ v * (M₁R * Real.log M₁R) := by
        intro v hv; rw [Real.log_div (hZpos v hv).ne' hM1R_pos.ne']; ring
      rw [sum_congr rfl h1, sum_sub_distrib, ← mul_sum, ← sum_mul, hsum, one_mul]
    have hmid_eq : ∑ w ∈ V, μ w * (M₁R * Real.log ((revPuncture D V w b).card : ℝ) -
          M₁R * Real.log M₁R) =
        M₁R * (∑ w ∈ V, μ w * Real.log ((revPuncture D V w b).card : ℝ)) - M₁R * Real.log M₁R := by
      have h1 : ∀ w ∈ V, μ w * (M₁R * Real.log ((revPuncture D V w b).card : ℝ) -
            M₁R * Real.log M₁R) =
          M₁R * (μ w * Real.log ((revPuncture D V w b).card : ℝ)) -
            μ w * (M₁R * Real.log M₁R) := fun w _ => by ring
      rw [sum_congr rfl h1, sum_sub_distrib, ← mul_sum, ← sum_mul, hsum, one_mul]
    have hkl_mul := mul_le_mul_of_nonneg_left hkl hM1R_pos.le
    have hsum_L : ∑ v ∈ V, μ v * L v =
        (∑ v ∈ V, μ v * ((puncture D V v b_hi).card : ℝ)) - M₂R +
          ∑ v ∈ V, μ v * (M₁R * (Real.log (Z v / M₁R) - Real.log (ψ v))) := by
      have h1 : ∀ v ∈ V, μ v * L v =
          μ v * ((puncture D V v b_hi).card : ℝ) - μ v * M₂R +
            μ v * (M₁R * (Real.log (Z v / M₁R) - Real.log (ψ v))) := fun v _ => by
        dsimp only [L]; ring
      rw [sum_congr rfl h1, sum_add_distrib, sum_sub_distrib, ← sum_mul, hsum, one_mul]
    have hrhs_eq : ∑ w ∈ V, μ w * (((V.card : ℝ) - 1 - ((puncture D V w b_hi).card : ℝ)) - M₁R) =
        ((V.card : ℝ) - 1 - M₁R) - ∑ w ∈ V, μ w * ((puncture D V w b_hi).card : ℝ) := by
      have h1 : ∀ w ∈ V, μ w * (((V.card : ℝ) - 1 - ((puncture D V w b_hi).card : ℝ)) - M₁R) =
          μ w * ((V.card : ℝ) - 1 - M₁R) - μ w * ((puncture D V w b_hi).card : ℝ) := fun w _ => by ring
      rw [sum_congr rfl h1, sum_sub_distrib, ← sum_mul, hsum, one_mul]
    have hMsumR : M₁R + M₂R = ((q * r : ℕ) : ℝ) := by
      dsimp only [M₁R, M₂R]; exact_mod_cast hMsum
    linarith only [hsum_L, hlhs_eq, hmid_eq, hkl_mul, hsum_rev, hrhs_eq, hMsumR]
  -- Local lower bound on `L v`: `≥ -1` everywhere, strictly `> -1` except at `v ∉ fanN, c = 0` equality!
  have hlocal : ∀ v ∈ V, -1 ≤ L v ∧
      (L v = -1 → (puncture D V v b).card = M₁ ∧
        (puncture D V v b_hi).card = M₂ - 1 ∧
        puncture D V v b ∩ fanN = ∅) := by
    intro v hv
    by_cases hvf : v ∈ fanN
    · -- **Case 1: `v ∈ fanN` (`L v > -1` STRICTLY for ALL `0 ≤ c ≤ (b + 1) / 2`!)**
      obtain ⟨c, hc2, hcf, hpb, hpbhi⟩ := hfan v hv hvf
      set cR : ℝ := (c : ℝ)
      have hcR0 : (0 : ℝ) ≤ cR := Nat.cast_nonneg c
      have hcR_le : 2 * cR ≤ bR + 1 := by dsimp only [cR, bR]; exact_mod_cast hc2
      have hψv : ψ v = 1 + eps := by simp [ψ, hvf]
      have hZlow : M₁R + (bR - 1 - cR) + eps * (bR + rR * cR) ≤ Z v := by
        rw [hZeq v hv]
        have h1 : M₁R + (bR - 1 - cR) ≤ ((puncture D V v b).card : ℝ) := by
          have hle : M₁ + (b - 1) - c ≤ (puncture D V v b).card := hpb
          have hcm : c ≤ M₁ + (b - 1) := by dsimp only [M₁, r]; nlinarith only [hb4, hc2]
          have h1R : ((M₁ + (b - 1) - c : ℕ) : ℝ) ≤ ((puncture D V v b).card : ℝ) := by exact_mod_cast hle
          rw [Nat.cast_sub hcm, Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ b)] at h1R
          dsimp only [M₁R, bR, cR]; push_cast at h1R ⊢; linarith
        have h2 : bR + rR * cR ≤ ((puncture D V v b ∩ fanN).card : ℝ) := by
          have : b + r * c ≤ (puncture D V v b ∩ fanN).card := hcf
          dsimp only [bR, rR, cR]; exact_mod_cast this
        nlinarith only [h1, h2, heps_pos]
      have hP2low : bR - 1 - cR ≤ ((puncture D V v b_hi).card : ℝ) - M₂R := by
        have hle : M₂ + (b - 1) - c ≤ (puncture D V v b_hi).card := hpbhi
        have hcm : c ≤ M₂ + (b - 1) := by dsimp only [M₂, r, b_hi]; nlinarith only [hb4, hc2, hbhi_eq]
        have h1R : ((M₂ + (b - 1) - c : ℕ) : ℝ) ≤ ((puncture D V v b_hi).card : ℝ) := by exact_mod_cast hle
        rw [Nat.cast_sub hcm, Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ b)] at h1R
        dsimp only [M₂R, bR, cR]; push_cast at h1R ⊢; linarith
      set Zw : ℝ := M₁R + (bR - 1 - cR) + eps * (bR + rR * cR)
      have hZw_pos : 0 < Zw := by
        dsimp only [Zw]
        have : (0 : ℝ) ≤ eps * (bR + rR * cR) := mul_nonneg heps_pos.le (by nlinarith only [hbR4, hrR_pos, hcR0])
        nlinarith only [hbR4, hcR_le, hM1R_pos, hM1R_eq, hrR_eq, this]
      have h1eps_pos : 0 < 1 + eps := by linarith
      have hlog_ge : 1 - (M₁R * (1 + eps)) / Zw ≤ Real.log (Z v / M₁R) - Real.log (ψ v) := by
        rw [hψv, ← Real.log_div (div_pos (hZpos v hv) hM1R_pos).ne' h1eps_pos.ne']
        have hdiv_eq : (Z v / M₁R) / (1 + eps) = Z v / (M₁R * (1 + eps)) := by field_simp [hM1R_pos.ne', h1eps_pos.ne']
        rw [hdiv_eq]
        have hmono : Real.log (Zw / (M₁R * (1 + eps))) ≤ Real.log (Z v / (M₁R * (1 + eps))) :=
          Real.log_le_log (div_pos hZw_pos (mul_pos hM1R_pos h1eps_pos))
            (div_le_div_of_nonneg_right hZlow (mul_pos hM1R_pos h1eps_pos).le)
        have hinv := Real.log_le_sub_one_of_pos (div_pos (mul_pos hM1R_pos h1eps_pos) hZw_pos)
        rw [Real.log_div (mul_pos hM1R_pos h1eps_pos).ne' hZw_pos.ne'] at hinv
        rw [Real.log_div hZw_pos.ne' (mul_pos hM1R_pos h1eps_pos).ne'] at hmono
        linarith only [hinv, hmono]
      -- Show `(bR - cR) * Zw + M₁R * (Zw - M₁R * (1 + eps)) > 0`, which gives `L v > -1`!
      have hW_pos : 0 < (bR - cR) * Zw + M₁R * (Zw - M₁R * (1 + eps)) := by
        -- Clear `4 * M₁R * rR > 0`: exact polynomial `W(b, c)`!
        have hden : 0 < 4 * M₁R * rR := by nlinarith only [hM1R_pos, hrR_pos]
        suffices hpoly : 0 < (4 * M₁R * rR) * ((bR - cR) * Zw + M₁R * (Zw - M₁R * (1 + eps))) by
          nlinarith only [hpoly, hden]
        have hid : (4 * M₁R * rR) * ((bR - cR) * Zw + M₁R * (Zw - M₁R * (1 + eps))) =
            (12 * bR ^ 5 - 18 * bR ^ 4 - 83 * bR ^ 3 - 51 * bR ^ 2) +
            cR * (4 * bR ^ 4 + 22 * bR ^ 3 + 51 * bR ^ 2 + 31 * bR) -
            cR ^ 2 * (16 * bR ^ 3 + 34 * bR ^ 2 + 24 * bR + 6) := by
          dsimp only [Zw, eps]
          rw [hM1R_eq, hrR_eq]
          field_simp [show (2 * bR + 2) ≠ 0 by linarith, show bR ≠ 0 by linarith]
          ring
        rw [hid]
        by_cases hb_eq4 : b = 4
        · have hbR4eq : bR = 4 := by dsimp only [bR]; exact_mod_cast hb_eq4
          have hc_le2 : c = 0 ∨ c = 1 ∨ c = 2 := by omega
          rcases hc_le2 with rfl | rfl | rfl <;>
            · have hcReq : cR = _ := rfl; dsimp only [cR] at *; rw [hbR4eq]; norm_num
        · have hb5 : (5 : ℝ) ≤ bR := by dsimp only [bR]; exact_mod_cast (show 5 ≤ b by omega)
          set u : ℝ := bR - 5
          have hu : 0 ≤ u := by dsimp only [u]; linarith
          have hb_u : bR = u + 5 := by dsimp only [u]; ring
          -- Concavity in `cR` on `[0, (bR + 1)/2]`:
          have hW0 : 0 < 12 * bR ^ 5 - 18 * bR ^ 4 - 83 * bR ^ 3 - 51 * bR ^ 2 := by
            rw [hb_u]
            have : 12 * (u + 5) ^ 5 - 18 * (u + 5) ^ 4 - 83 * (u + 5) ^ 3 - 51 * (u + 5) ^ 2 =
                12 * u ^ 5 + 282 * u ^ 4 + 2557 * u ^ 3 + 11004 * u ^ 2 + 21765 * u + 14600 := by ring
            rw [this]; positivity
          have hW1 : 0 < 4 * ((12 * bR ^ 5 - 18 * bR ^ 4 - 83 * bR ^ 3 - 51 * bR ^ 2) +
              ((bR + 1) / 2) * (4 * bR ^ 4 + 22 * bR ^ 3 + 51 * bR ^ 2 + 31 * bR) -
              ((bR + 1) / 2) ^ 2 * (16 * bR ^ 3 + 34 * bR ^ 2 + 24 * bR + 6)) := by
            rw [hb_u]
            have : 4 * ((12 * (u + 5) ^ 5 - 18 * (u + 5) ^ 4 - 83 * (u + 5) ^ 3 - 51 * (u + 5) ^ 2) +
                ((u + 5 + 1) / 2) * (4 * (u + 5) ^ 4 + 22 * (u + 5) ^ 3 + 51 * (u + 5) ^ 2 + 31 * (u + 5)) -
                ((u + 5 + 1) / 2) ^ 2 * (16 * (u + 5) ^ 3 + 34 * (u + 5) ^ 2 + 24 * (u + 5) + 6)) =
                40 * u ^ 5 + 914 * u ^ 4 + 7986 * u ^ 3 + 32562 * u ^ 2 + 58696 * u + 31424 := by ring
            rw [this]; positivity
          have hconc : (bR + 1) * ((12 * bR ^ 5 - 18 * bR ^ 4 - 83 * bR ^ 3 - 51 * bR ^ 2) +
                cR * (4 * bR ^ 4 + 22 * bR ^ 3 + 51 * bR ^ 2 + 31 * bR) -
                cR ^ 2 * (16 * bR ^ 3 + 34 * bR ^ 2 + 24 * bR + 6)) =
              (bR + 1 - 2 * cR) * (12 * bR ^ 5 - 18 * bR ^ 4 - 83 * bR ^ 3 - 51 * bR ^ 2) +
              2 * cR * ((12 * bR ^ 5 - 18 * bR ^ 4 - 83 * bR ^ 3 - 51 * bR ^ 2) +
                ((bR + 1) / 2) * (4 * bR ^ 4 + 22 * bR ^ 3 + 51 * bR ^ 2 + 31 * bR) -
                ((bR + 1) / 2) ^ 2 * (16 * bR ^ 3 + 34 * bR ^ 2 + 24 * bR + 6)) +
              cR * (bR + 1 - 2 * cR) * ((bR + 1) / 2) * (16 * bR ^ 3 + 34 * bR ^ 2 + 24 * bR + 6) := by ring
          have ht1 : 0 ≤ (bR + 1 - 2 * cR) * (12 * bR ^ 5 - 18 * bR ^ 4 - 83 * bR ^ 3 - 51 * bR ^ 2) :=
            mul_nonneg (by linarith) hW0.le
          have ht2 : 0 ≤ 2 * cR * ((12 * bR ^ 5 - 18 * bR ^ 4 - 83 * bR ^ 3 - 51 * bR ^ 2) +
              ((bR + 1) / 2) * (4 * bR ^ 4 + 22 * bR ^ 3 + 51 * bR ^ 2 + 31 * bR) -
              ((bR + 1) / 2) ^ 2 * (16 * bR ^ 3 + 34 * bR ^ 2 + 24 * bR + 6)) :=
            mul_nonneg (by linarith) (by linarith)
          have ht3 : 0 ≤ cR * (bR + 1 - 2 * cR) * ((bR + 1) / 2) * (16 * bR ^ 3 + 34 * bR ^ 2 + 24 * bR + 6) :=
            mul_nonneg (mul_nonneg (mul_nonneg hcR0 (by linarith)) (by linarith)) (by positivity)
          have hpos_sum : 0 < (bR + 1 - 2 * cR) * (12 * bR ^ 5 - 18 * bR ^ 4 - 83 * bR ^ 3 - 51 * bR ^ 2) +
              2 * cR * ((12 * bR ^ 5 - 18 * bR ^ 4 - 83 * bR ^ 3 - 51 * bR ^ 2) +
                ((bR + 1) / 2) * (4 * bR ^ 4 + 22 * bR ^ 3 + 51 * bR ^ 2 + 31 * bR) -
                ((bR + 1) / 2) ^ 2 * (16 * bR ^ 3 + 34 * bR ^ 2 + 24 * bR + 6)) := by
            by_cases hc0 : cR = 0
            · rw [hc0]; nlinarith only [hb5, hW0]
            · have hcpos : 0 < cR := lt_of_le_of_ne hcR0 (Ne.symm hc0)
              nlinarith only [ht1, hW1, hcpos]
          nlinarith only [hconc, hpos_sum, ht3, hb5]
      have hLv_gt : -1 < L v := by
        dsimp only [L]
        have hmul := mul_le_mul_of_nonneg_left hlog_ge hM1R_pos.le
        have hdiv_pos : 0 < ((bR - cR) * Zw + M₁R * (Zw - M₁R * (1 + eps))) / Zw :=
          div_pos hW_pos hZw_pos
        have hrew : ((bR - cR) * Zw + M₁R * (Zw - M₁R * (1 + eps))) / Zw =
            (bR - cR) + M₁R * (1 - (M₁R * (1 + eps)) / Zw) := by field_simp [hZw_pos.ne']
        linarith only [hP2low, hmul, hdiv_pos, hrew]
      exact ⟨hLv_gt.le, fun heq => (ne_of_gt hLv_gt heq).elim⟩
    · -- **Case 2: `v ∉ fanN` (`L v ≥ -1`, strictly `> -1` for `c ≥ 1`, equality at `c = 0` exact!)**
      obtain ⟨c, hc2, hcf, hpb, hpbhi⟩ := hnonfan v hv hvf
      have hψv : ψ v = 1 := by simp [ψ, hvf]
      have hLsim : L v = (((puncture D V v b_hi).card : ℝ) - M₂R) + M₁R * Real.log (Z v / M₁R) := by
        dsimp only [L]; rw [hψv, Real.log_one, sub_zero]
      rcases Nat.eq_zero_or_pos c with rfl | hcpos
      · -- Subcase `c = 0`:
        have h1 : M₁ ≤ (puncture D V v b).card := by simpa using hpb
        have h2 : M₂ - 1 ≤ (puncture D V v b_hi).card := by simpa using hpbhi
        have h1R : M₁R ≤ ((puncture D V v b).card : ℝ) := by dsimp only [M₁R]; exact_mod_cast h1
        have h2R : M₂R - 1 ≤ ((puncture D V v b_hi).card : ℝ) := by
          have hM2pos : 1 ≤ M₂ := by dsimp only [M₂, r, b_hi]; nlinarith only [hb4, hbhi_eq]
          have : ((M₂ - 1 : ℕ) : ℝ) ≤ ((puncture D V v b_hi).card : ℝ) := by exact_mod_cast h2
          rw [Nat.cast_sub hM2pos] at this; dsimp only [M₂R]; push_cast at this ⊢; exact this
        have hZge : M₁R ≤ Z v := by
          rw [hZeq v hv]; have : 0 ≤ eps * ((puncture D V v b ∩ fanN).card : ℝ) :=
            mul_nonneg heps_pos.le (Nat.cast_nonneg _)
          linarith
        have hlog0 : 0 ≤ Real.log (Z v / M₁R) :=
          Real.log_nonneg ((one_le_div hM1R_pos).mpr hZge)
        have hLv_ge : -1 ≤ L v := by
          rw [hLsim]; nlinarith only [h2R, hlog0, hM1R_pos]
        refine ⟨hLv_ge, fun heq => ?_⟩
        rw [hLsim] at heq
        have hP2eqR : ((puncture D V v b_hi).card : ℝ) = M₂R - 1 := by
          nlinarith only [heq, h2R, hlog0, hM1R_pos]
        have hlog_eq0 : Real.log (Z v / M₁R) = 0 := by
          nlinarith only [heq, hP2eqR, hM1R_pos]
        have hZ_eq : Z v = M₁R := by
          have hdiv1 : Z v / M₁R = 1 :=
            (Real.log_eq_zero.mp hlog_eq0).resolve_left (div_pos (hZpos v hv) hM1R_pos).ne'
              |>.resolve_right (by have := div_pos (hZpos v hv) hM1R_pos; linarith)
          exact (div_eq_one_iff_eq hM1R_pos.ne').mp hdiv1
        rw [hZeq v hv] at hZ_eq
        have hcf0 : (puncture D V v b ∩ fanN).card = 0 := by
          by_contra hne0
          have hpos : (1 : ℝ) ≤ ((puncture D V v b ∩ fanN).card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hne0
          nlinarith only [hZ_eq, h1R, hpos, heps_pos]
        have hP1eqR : ((puncture D V v b).card : ℝ) = M₁R := by
          rw [hcf0, Nat.cast_zero, mul_zero, add_zero] at hZ_eq; exact hZ_eq
        have hP1eq : (puncture D V v b).card = M₁ := by dsimp only [M₁R] at hP1eqR; exact_mod_cast hP1eqR
        have hP2eq : (puncture D V v b_hi).card = M₂ - 1 := by
          have hM2pos : 1 ≤ M₂ := by dsimp only [M₂, r, b_hi]; nlinarith only [hb4, hbhi_eq]
          have : ((puncture D V v b_hi).card : ℝ) = ((M₂ - 1 : ℕ) : ℝ) := by
            rw [Nat.cast_sub hM2pos]; dsimp only [M₂R] at hP2eqR; push_cast; exact hP2eqR
          exact_mod_cast this
        exact ⟨hP1eq, hP2eq, card_eq_zero.mp hcf0⟩
      · -- Subcase `1 ≤ c`: Padé bound `log(1 + y) ≥ 2y / (2 + y)` gives `L v > -1` STRICTLY!
        set cR : ℝ := (c : ℝ)
        have hcR1 : (1 : ℝ) ≤ cR := by dsimp only [cR]; exact_mod_cast hcpos
        have hcR_le : 2 * cR ≤ bR + 1 := by dsimp only [cR, bR]; exact_mod_cast hc2
        have h1R : M₁R - cR ≤ ((puncture D V v b).card : ℝ) := by
          have hcm : c ≤ M₁ := by dsimp only [M₁, r]; nlinarith only [hb4, hc2]
          have : ((M₁ - c : ℕ) : ℝ) ≤ ((puncture D V v b).card : ℝ) := by exact_mod_cast hpb
          rw [Nat.cast_sub hcm] at this; dsimp only [M₁R, cR]; exact this
        have h2R : -cR - 1 ≤ ((puncture D V v b_hi).card : ℝ) - M₂R := by
          have hcm : c + 1 ≤ M₂ := by dsimp only [M₂, r, b_hi]; nlinarith only [hb4, hc2, hbhi_eq]
          have : ((M₂ - c - 1 : ℕ) : ℝ) ≤ ((puncture D V v b_hi).card : ℝ) := by exact_mod_cast hpbhi
          rw [Nat.sub_sub, Nat.cast_sub hcm, Nat.cast_add, Nat.cast_one] at this
          dsimp only [M₂R, cR]; linarith
        have hcfR : rR * cR ≤ ((puncture D V v b ∩ fanN).card : ℝ) := by
          dsimp only [rR, cR]; exact_mod_cast hcf
        set y : ℝ := cR * (eps * rR - 1) / M₁R
        have hy_pos : 0 < y := by
          dsimp only [y]; rw [heps_r]
          apply div_pos
          · have : 0 < (bR + 3) / (4 * M₁R) := div_pos (by linarith) (by linarith)
            nlinarith only [hcR1, this]
          · exact hM1R_pos
        have hZlow : 1 + y ≤ Z v / M₁R := by
          rw [hZeq v hv, le_div_iff₀ hM1R_pos]
          have hmul : (1 + y) * M₁R = M₁R - cR + eps * (rR * cR) := by
            dsimp only [y]; field_simp [hM1R_pos.ne']; ring
          rw [hmul]; nlinarith only [h1R, hcfR, heps_pos]
        have hpade : 2 * y / (2 + y) ≤ Real.log (Z v / M₁R) :=
          (log_one_add_ge_pade hy_pos.le).trans (Real.log_le_log (by linarith) hZlow)
        -- Show `cR < M₁R * (2 * y / (2 + y))`!
        have hstrict : cR < M₁R * (2 * y / (2 + y)) := by
          have hden_pos : 0 < 2 * M₁R + cR * (eps * rR - 1) := by
            rw [heps_r]; have : 0 < (bR + 3) / (4 * M₁R) := div_pos (by linarith) (by linarith)
            nlinarith only [hM1R_pos, hcR1, this]
          have hy_eq : 2 * y / (2 + y) =
              2 * cR * (eps * rR - 1) / (2 * M₁R + cR * (eps * rR - 1)) := by
            have h2y : (2 : ℝ) + y ≠ 0 := by linarith
            rw [div_eq_div_iff h2y hden_pos.ne']
            dsimp only [y]; field_simp [hM1R_pos.ne']
          have hrew : M₁R * (2 * y / (2 + y)) - cR =
              cR * ((2 * M₁R - cR) * (eps * rR - 1) - 2 * M₁R) / (2 * M₁R + cR * (eps * rR - 1)) := by
            rw [hy_eq, eq_div_iff hden_pos.ne', sub_mul, mul_assoc, div_mul_cancel₀ _ hden_pos.ne']
            ring
          have hnum : 0 < (2 * M₁R - cR) * (eps * rR - 1) - 2 * M₁R := by
            rw [heps_r]
            have h4 : 4 * M₁R * ((2 * M₁R - cR) * (2 + (bR + 3) / (4 * M₁R) - 1) - 2 * M₁R) =
                2 * M₁R * (bR + 3 - 2 * cR) - cR * (bR + 3) := by
              field_simp [hM1R_pos.ne']; ring
            have h4pos : 0 < 2 * M₁R * (bR + 3 - 2 * cR) - cR * (bR + 3) := by
              have h1 : 4 * M₁R ≤ 2 * M₁R * (bR + 3 - 2 * cR) := by nlinarith only [hM1R_pos, hcR_le]
              have h2 : cR * (bR + 3) ≤ (bR + 1) * (bR + 3) / 2 := by nlinarith only [hbR4, hcR_le]
              rw [hM1R_eq, hrR_eq] at h1 ⊢
              nlinarith only [h1, h2, hbR4]
            nlinarith only [h4, h4pos, hM1R_pos]
          have hpos_diff : 0 < M₁R * (2 * y / (2 + y)) - cR := by
            rw [hrew]; exact div_pos (mul_pos (by linarith) hnum) hden_pos
          linarith
        have hLv_gt : -1 < L v := by
          rw [hLsim]; have := mul_le_mul_of_nonneg_left hpade hM1R_pos.le; linarith
        exact ⟨hLv_gt.le, fun heq => (ne_of_gt hLv_gt heq).elim⟩
  -- Suppose `V.card ≤ q * (q + 1)` → every `v ∈ supp(μ)` satisfies equality `L v = -1` → killed by `TightPair`!
  by_contra hle
  push Not at hle
  have hleR : ((V.card : ℝ) - 1) - ((q * r : ℕ) : ℝ) ≤ -1 := by
    have : (V.card : ℝ) ≤ ((q * r : ℕ) : ℝ) := by exact_mod_cast hle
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
  have hWV : W ⊆ V := filter_subset _ _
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
    have huP : u ∈ puncture D V v b := by
      have hu1 : u ∈ puncture D V v 1 := by
        rw [puncture, Icc_self, singleton_biUnion, bfs_one_eq_outN free (by omega) hvV]; exact hu
      exact puncture_mono (by omega : 1 ≤ b) hu1
    have hKpos : 0 < K v u := by
      simp [K, huP]; exact div_pos (hψpos u huV) (hZpos v hvV)
    have hμu : μ v * K v u ≤ μ u := by
      rw [hstat u huV]
      exact single_le_sum (fun x hx => mul_nonneg (hnn x hx) (hKnn x hx u huV)) hvV
    exact mem_filter.mpr ⟨huV, lt_of_lt_of_le (mul_pos hμv hKpos) hμu⟩
  have hWsize : W.card ≤ q * (q + 1) := (card_le_card hWV).trans hle
  have hinner : ∀ v ∈ W, (q + 1) * b + 1 ≤ (ball D W v b).card := by
    intro v hv
    rw [ball_eq_of_outClosed_tilt hWV hW_closed hv b, ball_card_puncture (hWV hv) b]
    have := ((hlocal v (hWV hv)).2 (hW_eq v hv)).1
    dsimp only [M₁, r] at this; omega
  have houter : ∀ v ∈ W, (q + 1) * b_hi ≤ (ball D W v (q - b)).card := by
    intro v hv
    change (q + 1) * b_hi ≤ (ball D W v b_hi).card
    rw [ball_eq_of_outClosed_tilt hWV hW_closed hv b_hi, ball_card_puncture (hWV hv) b_hi]
    have := ((hlocal v (hWV hv)).2 (hW_eq v hv)).2.1
    have hM2_pos : 1 ≤ M₂ := by dsimp only [M₂, r, b_hi]; nlinarith only [hb4, hbhi_eq]
    dsimp only [M₂, r] at this hM2_pos; omega
  have hsmall : ∀ v ∈ W, (q + 1) * (q - 2 * b) + 1 ≤ (ball D W v (q - 2 * b)).card := by
    intro v hv
    have h1eq : q - 2 * b = 1 := by omega
    rw [h1eq, Nat.mul_one, ball_eq_of_outClosed_tilt hWV hW_closed hv 1,
        ball_card_puncture (hWV hv) 1, puncture_card, Icc_self, sum_singleton,
        bfs_one_eq_outN free (by omega) (hWV hv), reg v (hWV hv)]
  apply LeanCH.BR.TightPair.tight_pair_host (free.mono_set hWV) (by omega : 2 * b ≤ q)
    hWne hWsize hinner houter hsmall
  have hmul : q * (q + 1) = (q + 1) * b + (q + 1) * b_hi := by
    rw [← Nat.mul_add, show b + b_hi = q by omega, Nat.mul_comm]
  omega

end LeanCH.Subdiagonal
