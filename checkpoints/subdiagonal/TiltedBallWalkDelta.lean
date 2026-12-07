import checkpoints.subdiagonal.TiltedBallWalk
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# General-Δ 1-Bit Exponentially Tilted Ball-Walk Engine (`3 ≤ Δ ≤ q / 4`)
(`checkpoints/subdiagonal/TiltedBallWalkDelta.lean`)

Analytic discharging half of the Wave 5 linear-cone closure (`r = q + Δ`, `3 ≤ Δ ≤ q / 4`, i.e.,
`r ≤ 1.25 q`) using the **single-weight (1-bit)** exponentially tilted Markov kernel `K_ψ`:

  `ψ(w) := 1 + (2 / r) · 1_{F_full}(w)`,
  `Z(v) := ∑ u ∈ P(v, b₁), ψ(u)`,
  `K_ψ(v, w) := (ψ(w) / Z(v)) · 1_{w ∈ P(v, b₁)}`.

Key components:
1. **Generalized Tilted Global Average (`tilted_global_avg_le_general`):**
   Arbitrary-`r` log-reversibility average bound `∑ μ v * L_ψ(v) ≤ (|V| - 1) - q * r`.
2. **1-Line `log`-Concavity `R_sup` Decoupling (`log_div_sub_decouple`,
   `log_div_sub_decouple_of_min`, `tilted_Rsup_decouple_expect`):**
   Pointwise `M₁ * log (Z₀ / M₁) ≤ M₁ * log (Z / M₁) + (2 * b₁) * (s_R / Z)` (plus the
   `Z_min`-bounded form with `α_R = (r / (r - 1)) * 2 * b₁`). Under stationarity `μ = μ K_ψ`,
   this decouples `R_sup` completely with exact cost `2 * b₁ * μ(R_sup)` (`≤ q * μ(R_sup)`) and
   zero excess leakage.
3. **Uniform Odd-`q` Rational Closure (`15 ≤ q`, `3 ≤ Δ ≤ q / 4`):**
   Proves `-1 / 4 < L₀(v)` on non-fans (`Padé`), `-1 / 4 < L₀(w)` on `F_full` (pure `1 - 1 / x`),
   `-1 + 2 * η * q < L₀(u)` on `J_fast`, `-1 + η * q < L₀(u)` on `J_slow`, and `(3 / 2) * E` excess
   gain — closing `ballWalk_tilted_delta_odd` and `tiltedBallWalkDelta_odd_contradiction` with
   zero `supp(μ)` kill and zero `q`-by-`q` tables.
4. **Uniform Even-`q` Rational Closure (`50 ≤ q`, `3 ≤ Δ ≤ q / 4`):**
   At symmetric radii `(b, b)`, proves `2 * δ_b(v) - 3 / 10 < L₀(v)` on non-fans,
   `2 * δ_b(w) - 5 / 4 < L₀(w)` on `F_full` (pure `1 - 1 / x`), `(4 / 5) * δ_b(u) - 1 + 2 * η * q < L₀(u)`
   on `J_fast`, and `(8 / 5) * E` excess gain. Combined with an abstract Route 1B
   `GeomSeriesPotential` hypothesis (`γ ≥ 436 / 1000`, `C_E ≤ 1`), proves both the standalone
   `R_sup = ∅` bound `even_sR0_expect_gt_neg_one` (`-1 < E_μ[L_ψ]`) and the full linear-cone
   master theorems `ballWalk_tilted_delta_even` and `tiltedBallWalkDelta_even_contradiction`.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace LeanCH.Subdiagonal

open Finset LeanCH.BR.BRq2 LeanCH.BR.BRq3 LeanCH.AboveDiagonal LeanCH.Results

/-! ### 1. Elementary Log Bounds, 1-Bit Weight, and Stationary Predicate -/

/-- Elementary Padé lower bound `2 * y / (2 + y) ≤ Real.log (1 + y)` for all `0 ≤ y`. -/
theorem log_one_add_ge_pade_delta {y : ℝ} (hy : 0 ≤ y) :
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

/-- Elementary reciprocal lower bound `1 - 1 / x ≤ Real.log x` for all `0 < x`. -/
theorem log_ge_one_sub_inv_delta {x : ℝ} (hx : 0 < x) :
    1 - 1 / x ≤ Real.log x := by
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
  rw [Real.log_inv] at h
  rw [one_div]
  linarith

/-- Canonical 1-bit linear-cone tilt weight `ψ(w) = 1 + (2 / r) · 1_{F_full}(w)`. -/
noncomputable def coneTiltWeight (r : ℕ) (F_full : Finset ℕ) (w : ℕ) : ℝ :=
  if w ∈ F_full then 1 + 2 / (r : ℝ) else 1

/-- `IsTiltedStationary D V b₁ ψ μ` asserts that `μ` is a stationary probability measure on `V`
for the `ψ`-tilted `b₁`-ball Markov kernel `K_ψ`. -/
def IsTiltedStationary (D : CH.Digraph) (V : Finset ℕ) (b₁ : ℕ) (ψ μ : ℕ → ℝ) : Prop :=
  (∀ v ∈ V, 0 ≤ μ v) ∧
  (∑ v ∈ V, μ v = 1) ∧
  (∀ w ∈ V, μ w = ∑ v ∈ V, μ v *
    (if w ∈ puncture D V v b₁ then ψ w / (∑ u ∈ puncture D V v b₁, ψ u) else 0))

private theorem coneTiltWeight_ge_one {r : ℕ} {F_full : Finset ℕ} (w : ℕ) :
    1 ≤ coneTiltWeight r F_full w := by
  dsimp only [coneTiltWeight]
  split_ifs
  · have h0 : (0 : ℝ) ≤ 2 / (r : ℝ) := div_nonneg (by norm_num) (Nat.cast_nonneg r)
    linarith
  · exact le_rfl

private theorem coneTiltWeight_pos {r : ℕ} {F_full : Finset ℕ} (w : ℕ) :
    0 < coneTiltWeight r F_full w := by
  have := coneTiltWeight_ge_one (r := r) (F_full := F_full) w
  linarith

private theorem coneTilt_Z_eq {D : CH.Digraph} {V F_full : Finset ℕ} {r b₁ v : ℕ} :
    ∑ u ∈ puncture D V v b₁, coneTiltWeight r F_full u =
      ((puncture D V v b₁).card : ℝ) +
        (2 / (r : ℝ)) * ((puncture D V v b₁ ∩ F_full).card : ℝ) := by
  classical
  dsimp only [coneTiltWeight]
  have hsplit : ∀ u ∈ puncture D V v b₁,
      (if u ∈ F_full then (1 : ℝ) + 2 / (r : ℝ) else 1) =
        (1 : ℝ) + (if u ∈ F_full then 2 / (r : ℝ) else 0) := fun u _ => by
    split_ifs <;> ring
  rw [sum_congr rfl hsplit, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one,
      ← sum_filter, sum_const, nsmul_eq_mul]
  have hflt : (puncture D V v b₁).filter (fun u => u ∈ F_full) = puncture D V v b₁ ∩ F_full := by
    ext u; simp [mem_filter, mem_inter]
  rw [hflt]; ring

private theorem sum_mul_ite_mem_delta {V S : Finset ℕ} {μ : ℕ → ℝ} {c : ℝ} (hSV : S ⊆ V) :
    ∑ v ∈ V, μ v * (if v ∈ S then c else 0) = c * ∑ w ∈ S, μ w := by
  classical
  have h1 : ∀ v ∈ V, μ v * (if v ∈ S then c else 0) = if v ∈ S then c * μ v else 0 :=
    fun v _ => by split_ifs <;> ring
  have hflt : V.filter (fun v => v ∈ S) = S := by
    ext v; simp only [mem_filter, and_iff_right_iff_imp]; exact fun hv => hSV hv
  rw [sum_congr rfl h1, ← sum_filter, hflt, ← mul_sum]

private theorem exists_tilted_stationary {D : CH.Digraph} {V : Finset ℕ} {b₁ : ℕ} {ψ : ℕ → ℝ}
    (ne : V.Nonempty)
    (hppos : ∀ v ∈ V, 0 < (puncture D V v b₁).card)
    (hψpos : ∀ w ∈ V, 0 < ψ w) :
    ∃ μ : ℕ → ℝ, IsTiltedStationary D V b₁ ψ μ := by
  classical
  let Z : ℕ → ℝ := fun v => ∑ u ∈ puncture D V v b₁, ψ u
  have hZpos : ∀ v ∈ V, 0 < Z v := fun v hv => by
    obtain ⟨u0, hu0⟩ := card_pos.mp (hppos v hv)
    exact sum_pos' (fun u hu => (hψpos u (puncture_sub hv hu)).le)
      ⟨u0, hu0, hψpos u0 (puncture_sub hv hu0)⟩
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
  exact ⟨μ, hnn, hsum, hstat⟩

/-! ### 2. Generalized Tilted Global Average Inequality (Arbitrary `r`) -/

/-- **Generalized Exponentially Tilted Global Average Inequality:**
For ANY `q`-free digraph `D` on `V`, arbitrary `r : ℕ`, radii `b₁ + b₂ = q`, target scales
`M₁R + M₂R = (q * r : ℕ)`, positive weight `ψ`, and stationary measure `μ = μ K_ψ`, the
expected tilted discrepancy satisfies
  `∑ v ∈ V, μ v * L_ψ(v) ≤ (|V| - 1) - q * r`. -/
theorem tilted_global_avg_le_general {D : CH.Digraph} {V : Finset ℕ} {q r b₁ b₂ : ℕ}
    {M₁R M₂R : ℝ} {ψ μ : ℕ → ℝ}
    (free : QFree D V q) (hbsum : b₁ + b₂ = q)
    (hppos : ∀ v ∈ V, 0 < (puncture D V v b₁).card)
    (hψpos : ∀ w ∈ V, 0 < ψ w)
    (hstat_all : IsTiltedStationary D V b₁ ψ μ)
    (hM1R_pos : 0 < M₁R) (hMsumR : M₁R + M₂R = ((q * r : ℕ) : ℝ)) :
    let Z : ℕ → ℝ := fun v => ∑ u ∈ puncture D V v b₁, ψ u
    let L : ℕ → ℝ := fun v =>
      (((puncture D V v b₂).card : ℝ) - M₂R) + M₁R * (Real.log (Z v / M₁R) - Real.log (ψ v))
    ∑ v ∈ V, μ v * L v ≤ ((V.card : ℝ) - 1) - ((q * r : ℕ) : ℝ) := by
  classical
  obtain ⟨hnn, hsum, hstat⟩ := hstat_all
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
      have hmul1 : M₁R * Real.log ((revPuncture D V w b₁).card : ℝ) - M₁R * Real.log M₁R ≤
          ((revPuncture D V w b₁).card : ℝ) - M₁R := by
        have := mul_le_mul_of_nonneg_left hlog1 hM1R_pos.le
        rw [mul_sub] at this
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

/-! ### 3. The 1-Line `log`-Concavity `R_sup` Decoupling Lemmas -/

/-- **1-Line `log`-Concavity Decoupling Lemma (Exact Denominator Form):**
For any `0 < M₁R`, `0 < Zv`, `0 ≤ δ`, and `Z₀ = Zv + δ`:
  `M₁R * Real.log (Z₀ / M₁R) ≤ M₁R * Real.log (Zv / M₁R) + M₁R * (δ / Zv)`. -/
theorem log_div_sub_decouple {M₁R Zv δ : ℝ}
    (hM : 0 < M₁R) (hZ : 0 < Zv) (hδ : 0 ≤ δ) :
    M₁R * Real.log ((Zv + δ) / M₁R) ≤ M₁R * Real.log (Zv / M₁R) + M₁R * (δ / Zv) := by
  have hZ0 : 0 < Zv + δ := by linarith
  have hlog := Real.log_le_sub_one_of_pos (div_pos hZ0 hZ)
  have hsub : (Zv + δ) / Zv - 1 = δ / Zv := by field_simp [hZ.ne']; ring
  have hdiv : Real.log ((Zv + δ) / M₁R) - Real.log (Zv / M₁R) = Real.log ((Zv + δ) / Zv) := by
    rw [Real.log_div hZ0.ne' hM.ne', Real.log_div hZ.ne' hM.ne', Real.log_div hZ0.ne' hZ.ne']
    ring
  have hle : Real.log ((Zv + δ) / M₁R) - Real.log (Zv / M₁R) ≤ δ / Zv := by
    linarith only [hlog, hsub, hdiv]
  have hmul := mul_le_mul_of_nonneg_left hle hM.le
  rw [mul_sub] at hmul
  linarith only [hmul]

/-- **`Z_min`-Bounded `log`-Concavity Decoupling Corollary (`α_R = (r / (r - 1)) * 2 * b₁`):**
When `Zmin = M₁R - b₁R = b₁R * (rR - 1) ≤ Zv` and `δ = (2 / rR) * sR`, yields the explicit
decoupling inequality
  `M₁R * Real.log (Z₀ / M₁R) ≤ M₁R * Real.log (Zv / M₁R) + α_R * (sR / M₁R)`. -/
theorem log_div_sub_decouple_of_min {b₁R rR Zv sR : ℝ}
    (hb : 0 < b₁R) (hr1 : 1 < rR) (hsR : 0 ≤ sR)
    (hZmin : b₁R * (rR - 1) ≤ Zv) :
    let M₁R : ℝ := b₁R * rR
    let αR : ℝ := (rR / (rR - 1)) * (2 * b₁R)
    M₁R * Real.log ((Zv + (2 / rR) * sR) / M₁R) ≤
      M₁R * Real.log (Zv / M₁R) + αR * (sR / M₁R) := by
  intro M₁R αR
  have hr : 0 < rR := by linarith
  have hr1_pos : 0 < rR - 1 := by linarith
  have hM : 0 < M₁R := mul_pos hb hr
  have hZmin_pos : 0 < b₁R * (rR - 1) := mul_pos hb hr1_pos
  have hZ : 0 < Zv := lt_of_lt_of_le hZmin_pos hZmin
  have hδ : 0 ≤ (2 / rR) * sR := mul_nonneg (div_nonneg (by norm_num) hr.le) hsR
  have h1 := log_div_sub_decouple hM hZ hδ
  have h2 : (2 / rR) * sR / Zv ≤ (2 / rR) * sR / (b₁R * (rR - 1)) :=
    div_le_div_of_nonneg_left hδ hZmin_pos hZmin
  have hmul := mul_le_mul_of_nonneg_left h2 hM.le
  have heq : M₁R * ((2 / rR) * sR / (b₁R * (rR - 1))) = αR * (sR / M₁R) := by
    dsimp only [M₁R, αR]
    field_simp [hb.ne', hr.ne', hr1_pos.ne']
  linarith only [h1, hmul, heq]

/-- **Exact Stationary `R_sup` Expectation Decoupling Lemma:**
Under `ψ = coneTiltWeight r F_full` (`ψ(w) ≥ 1`, `M₁R = b₁ * r`, `ε = 2 / r`) and any stationary
measure `μ` for `K_ψ`, setting `Z₀(v) := Z(v) + (2 / r) * |P(v, b₁) ∩ R_sup|` yields
  `∑ v ∈ V, μ v * (M₁R * Real.log (Z₀ v / M₁R)) ≤`
  `∑ v ∈ V, μ v * (M₁R * Real.log (Z v / M₁R)) + (2 * b₁) * (∑ w ∈ R_sup, μ w)`
with **zero** excess leakage and **exact** coefficient `2 * b₁ ≤ q`. -/
theorem tilted_Rsup_decouple_expect {D : CH.Digraph} {V F_full R_sup : Finset ℕ} {r b₁ : ℕ}
    {μ : ℕ → ℝ}
    (hr : 0 < r) (hb₁ : 0 < b₁) (hRsub : R_sup ⊆ V)
    (hppos : ∀ v ∈ V, 0 < (puncture D V v b₁).card)
    (hstat_all : IsTiltedStationary D V b₁ (coneTiltWeight r F_full) μ) :
    let ψ := coneTiltWeight r F_full
    let Z : ℕ → ℝ := fun v => ∑ u ∈ puncture D V v b₁, ψ u
    let Z₀ : ℕ → ℝ := fun v => Z v + (2 / (r : ℝ)) * ((puncture D V v b₁ ∩ R_sup).card : ℝ)
    let M₁R : ℝ := ((r * b₁ : ℕ) : ℝ)
    ∑ v ∈ V, μ v * (M₁R * Real.log (Z₀ v / M₁R)) ≤
      ∑ v ∈ V, μ v * (M₁R * Real.log (Z v / M₁R)) +
        (2 * (b₁ : ℝ)) * (∑ w ∈ R_sup, μ w) := by
  classical
  obtain ⟨hnn, _, hstat⟩ := hstat_all
  intro ψ Z Z₀ M₁R
  have hrR : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hb₁R : (0 : ℝ) < (b₁ : ℝ) := Nat.cast_pos.mpr hb₁
  have hM1R_eq : M₁R = (r : ℝ) * (b₁ : ℝ) := by dsimp only [M₁R]; push_cast; ring
  have hM1R_pos : 0 < M₁R := by rw [hM1R_eq]; exact mul_pos hrR hb₁R
  have hZpos : ∀ v ∈ V, 0 < Z v := fun v hv => by
    obtain ⟨u0, hu0⟩ := card_pos.mp (hppos v hv)
    exact sum_pos' (fun u _ => (coneTiltWeight_pos (r := r) (F_full := F_full) u).le)
      ⟨u0, hu0, coneTiltWeight_pos u0⟩
  have hpt : ∀ v ∈ V,
      μ v * (M₁R * Real.log (Z₀ v / M₁R)) ≤
        μ v * (M₁R * Real.log (Z v / M₁R)) +
          (2 * (b₁ : ℝ)) * (μ v * (((puncture D V v b₁ ∩ R_sup).card : ℝ) / Z v)) := by
    intro v hv
    have hδ : 0 ≤ (2 / (r : ℝ)) * ((puncture D V v b₁ ∩ R_sup).card : ℝ) :=
      mul_nonneg (div_nonneg (by norm_num) hrR.le) (Nat.cast_nonneg _)
    have hdec := log_div_sub_decouple hM1R_pos (hZpos v hv) hδ
    have hsimp : M₁R * ((2 / (r : ℝ)) * ((puncture D V v b₁ ∩ R_sup).card : ℝ) / Z v) =
        (2 * (b₁ : ℝ)) * (((puncture D V v b₁ ∩ R_sup).card : ℝ) / Z v) := by
      rw [hM1R_eq]; field_simp [hrR.ne', (hZpos v hv).ne']
    have hdec' : M₁R * Real.log (Z₀ v / M₁R) ≤
        M₁R * Real.log (Z v / M₁R) +
          (2 * (b₁ : ℝ)) * (((puncture D V v b₁ ∩ R_sup).card : ℝ) / Z v) := by
      dsimp only [Z₀]; linarith only [hdec, hsimp]
    have hmul := mul_le_mul_of_nonneg_left hdec' (hnn v hv)
    have hring : μ v * (M₁R * Real.log (Z v / M₁R) +
        (2 * (b₁ : ℝ)) * (((puncture D V v b₁ ∩ R_sup).card : ℝ) / Z v)) =
        μ v * (M₁R * Real.log (Z v / M₁R)) +
          (2 * (b₁ : ℝ)) * (μ v * (((puncture D V v b₁ ∩ R_sup).card : ℝ) / Z v)) := by ring
    linarith only [hmul, hring]
  have hsum1 := sum_le_sum hpt
  rw [sum_add_distrib, ← mul_sum] at hsum1
  have hstep2 : ∑ v ∈ V, μ v * (((puncture D V v b₁ ∩ R_sup).card : ℝ) / Z v) ≤
      ∑ w ∈ R_sup, μ w := by
    have hrow : ∀ v ∈ V,
        μ v * (((puncture D V v b₁ ∩ R_sup).card : ℝ) / Z v) ≤
          ∑ w ∈ R_sup, μ v * (if w ∈ puncture D V v b₁ then ψ w / Z v else 0) := by
      intro v hv
      have hcard : (((puncture D V v b₁ ∩ R_sup).card : ℝ) / Z v) =
          ∑ w ∈ R_sup, (if w ∈ puncture D V v b₁ then (1 : ℝ) / Z v else 0) := by
        rw [← sum_filter, sum_const, nsmul_eq_mul]
        have hflt : R_sup.filter (fun w => w ∈ puncture D V v b₁) = puncture D V v b₁ ∩ R_sup := by
          ext w; simp [mem_filter, mem_inter, and_comm]
        rw [hflt]; ring
      rw [hcard, mul_sum]
      refine sum_le_sum fun w _ => ?_
      refine mul_le_mul_of_nonneg_left ?_ (hnn v hv)
      split_ifs
      · exact div_le_div_of_nonneg_right (coneTiltWeight_ge_one w) (hZpos v hv).le
      · exact le_rfl
    calc ∑ v ∈ V, μ v * (((puncture D V v b₁ ∩ R_sup).card : ℝ) / Z v)
        ≤ ∑ v ∈ V, ∑ w ∈ R_sup, μ v * (if w ∈ puncture D V v b₁ then ψ w / Z v else 0) :=
            sum_le_sum hrow
      _ = ∑ w ∈ R_sup, ∑ v ∈ V, μ v * (if w ∈ puncture D V v b₁ then ψ w / Z v else 0) :=
            sum_comm
      _ = ∑ w ∈ R_sup, μ w := sum_congr rfl fun w hw => (hstat w (hRsub hw)).symm
  have hmul2 := mul_le_mul_of_nonneg_left hstep2 (by positivity : (0 : ℝ) ≤ 2 * (b₁ : ℝ))
  linarith only [hsum1, hmul2]

/-! ### 4. Pointwise Rational Log Bounds Across the Linear Cone (`3 ≤ Δ ≤ q / 4`) -/

/-- **Excess Log-Gain Lower Bound (Odd `q ≥ 15`):**
For `b ≥ 7`, `2 * b + 4 ≤ r`, `M₁ = b * r`, `0 < Z_base ≤ M₁ + 2 * b + 2`, and
`0 ≤ E ≤ M₁ + r + b`, the combined `b₂`-ball + Padé `b₁`-ball excess gain satisfies
`(3 / 2) * E ≤ E + M₁ * Real.log ((Z_base + E) / Z_base)`. -/
theorem odd_excess_gain_ge {bR rR Zb E : ℝ}
    (hb : 7 ≤ bR) (hr_lo : 2 * bR + 4 ≤ rR)
    (hZb_pos : 0 < Zb) (hZb_hi : Zb ≤ bR * rR + 2 * bR + 2)
    (hE0 : 0 ≤ E) (hE_hi : E ≤ bR * rR + rR + bR) :
    (3 : ℝ) / 2 * E ≤ E + (bR * rR) * Real.log ((Zb + E) / Zb) := by
  set M₁R := bR * rR
  have hr_pos : 0 < rR := by linarith
  have hM1_pos : 0 < M₁R := by dsimp only [M₁R]; positivity
  set y : ℝ := E / Zb
  have hy0 : 0 ≤ y := div_nonneg hE0 hZb_pos.le
  have hpade := log_one_add_ge_pade_delta hy0
  have h1y : 1 + y = (Zb + E) / Zb := by dsimp only [y]; field_simp [hZb_pos.ne']
  rw [h1y] at hpade
  have hden_pos : 0 < 2 * Zb + E := by linarith
  have hpade_eq : M₁R * (2 * y / (2 + y)) = 2 * M₁R * E / (2 * Zb + E) := by
    dsimp only [y]; field_simp [hZb_pos.ne', hden_pos.ne']
  have hden_le : 2 * Zb + E ≤ 4 * M₁R := by
    have haux : 5 * bR + rR + 4 ≤ M₁R := by
      dsimp only [M₁R]; nlinarith only [hb, hr_lo]
    linarith only [hZb_hi, hE_hi, haux]
  have hfrac : (1 : ℝ) / 2 * E ≤ 2 * M₁R * E / (2 * Zb + E) := by
    rw [le_div_iff₀ hden_pos]
    have hmulE := mul_le_mul_of_nonneg_left hden_le hE0
    have hl : (1 : ℝ) / 2 * E * (2 * Zb + E) = (1 : ℝ) / 2 * (E * (2 * Zb + E)) := by ring
    have hr : 2 * M₁R * E = (1 : ℝ) / 2 * (E * (4 * M₁R)) := by ring
    linarith only [hmulE, hl, hr]
  have hmul := mul_le_mul_of_nonneg_left hpade hM1_pos.le
  linarith only [hmul, hpade_eq, hfrac]

/-- **Excess Log-Gain Lower Bound (Even `q ≥ 50`):**
For `b ≥ 25`, `2 * b + 3 ≤ r ≤ (5 / 2) * b`, `M = b * r`, `0 < Z_base ≤ M + 2 * b + 2`, and
`0 ≤ E ≤ M + r + b`, the combined `b`-ball excess gain satisfies
`(8 / 5) * E ≤ E + M * Real.log ((Z_base + E) / Z_base)`. -/
theorem even_excess_gain_ge {bR rR Zb E : ℝ}
    (hb : 25 ≤ bR) (hr_lo : 2 * bR + 3 ≤ rR) (_hr_hi : 2 * rR ≤ 5 * bR)
    (hZb_pos : 0 < Zb) (hZb_hi : Zb ≤ bR * rR + 2 * bR + 2)
    (hE0 : 0 ≤ E) (hE_hi : E ≤ bR * rR + rR + bR) :
    (8 : ℝ) / 5 * E ≤ E + (bR * rR) * Real.log ((Zb + E) / Zb) := by
  set M := bR * rR
  have hr_pos : 0 < rR := by linarith
  have hM_pos : 0 < M := by dsimp only [M]; positivity
  set y : ℝ := E / Zb
  have hy0 : 0 ≤ y := div_nonneg hE0 hZb_pos.le
  have hpade := log_one_add_ge_pade_delta hy0
  have h1y : 1 + y = (Zb + E) / Zb := by dsimp only [y]; field_simp [hZb_pos.ne']
  rw [h1y] at hpade
  have hden_pos : 0 < 2 * Zb + E := by linarith
  have hpade_eq : M * (2 * y / (2 + y)) = 2 * M * E / (2 * Zb + E) := by
    dsimp only [y]; field_simp [hZb_pos.ne', hden_pos.ne']
  have hden_le : 3 * (2 * Zb + E) ≤ 10 * M := by
    have haux : 3 * (5 * bR + rR + 4) ≤ M := by
      dsimp only [M]; nlinarith only [hb, hr_lo]
    linarith only [hZb_hi, hE_hi, haux]
  have hfrac : (3 : ℝ) / 5 * E ≤ 2 * M * E / (2 * Zb + E) := by
    rw [le_div_iff₀ hden_pos]
    have hmulE := mul_le_mul_of_nonneg_left hden_le hE0
    have hl : (3 : ℝ) / 5 * E * (2 * Zb + E) = (1 : ℝ) / 5 * (E * (3 * (2 * Zb + E))) := by ring
    have hr : 2 * M * E = (1 : ℝ) / 5 * (E * (10 * M)) := by ring
    linarith only [hmulE, hl, hr]
  have hmul := mul_le_mul_of_nonneg_left hpade hM_pos.le
  linarith only [hmul, hpade_eq, hfrac]

/-- **Odd-`q` Non-Fan Baseline Bound (`-1 / 4 < L₀(v)`):**
For all odd `q = 2 * b + 1 ≥ 15` (`b ≥ 7`), `r ≥ 2 * b + 4`, `0 ≤ c₁ ≤ b - 1`, `d₁ ∈ {0, 1}`:
  `-1 / 4 < -(c₁ + d₁) + (b * r) * Real.log ((b * r + c₁ + 2 * d₁) / (b * r))`. -/
theorem odd_nonfan_base_gt {bR rR c1R d1R : ℝ}
    (hb : 7 ≤ bR) (hr_lo : 2 * bR + 4 ≤ rR)
    (hc1_0 : 0 ≤ c1R) (hc1_le : c1R ≤ bR - 1) (hd1 : d1R = 0 ∨ d1R = 1) :
    (-1 : ℝ) / 4 < -(c1R + d1R) + (bR * rR) * Real.log ((bR * rR + c1R + 2 * d1R) / (bR * rR)) := by
  set M₁R := bR * rR
  have hM1_pos : 0 < M₁R := by dsimp only [M₁R]; nlinarith only [hb, hr_lo]
  have hd1_0 : 0 ≤ d1R := by rcases hd1 with rfl | rfl <;> norm_num
  set y : ℝ := (c1R + 2 * d1R) / M₁R
  have hy0 : 0 ≤ y := div_nonneg (by linarith) hM1_pos.le
  have hpade := log_one_add_ge_pade_delta hy0
  have h1y : 1 + y = (M₁R + c1R + 2 * d1R) / M₁R := by dsimp only [y]; field_simp [hM1_pos.ne']; ring
  rw [h1y] at hpade
  have hden_pos : 0 < 2 * M₁R + c1R + 2 * d1R := by linarith
  have hpade_eq : M₁R * (2 * y / (2 + y)) =
      2 * M₁R * (c1R + 2 * d1R) / (2 * M₁R + c1R + 2 * d1R) := by
    dsimp only [y]; field_simp [hM1_pos.ne', hden_pos.ne']; ring
  have hnum_pos : 0 < 2 * M₁R * (1 + 4 * d1R) -
      (4 * c1R + 4 * d1R - 1) * (c1R + 2 * d1R) := by
    have hM1_lo : 2 * bR ^ 2 + 4 * bR ≤ M₁R := by dsimp only [M₁R]; nlinarith only [hb, hr_lo]
    have hc2 : c1R ^ 2 ≤ (bR - 1) ^ 2 := by nlinarith only [hc1_0, hc1_le]
    rcases hd1 with rfl | rfl
    · nlinarith only [hb, hc1_0, hc1_le, hM1_lo, hc2]
    · nlinarith only [hb, hc1_0, hc1_le, hM1_lo, hc2]
  have hstrict : (-1 : ℝ) / 4 < -(c1R + d1R) +
      2 * M₁R * (c1R + 2 * d1R) / (2 * M₁R + c1R + 2 * d1R) := by
    have hdiff : -(c1R + d1R) + 2 * M₁R * (c1R + 2 * d1R) / (2 * M₁R + c1R + 2 * d1R) - (-1 / 4) =
        (2 * M₁R * (1 + 4 * d1R) - (4 * c1R + 4 * d1R - 1) * (c1R + 2 * d1R)) /
          (4 * (2 * M₁R + c1R + 2 * d1R)) := by
      field_simp [hden_pos.ne']; ring
    have hpos : 0 < (2 * M₁R * (1 + 4 * d1R) -
        (4 * c1R + 4 * d1R - 1) * (c1R + 2 * d1R)) / (4 * (2 * M₁R + c1R + 2 * d1R)) :=
      div_pos hnum_pos (by linarith)
    linarith only [hdiff, hpos]
  have hmul := mul_le_mul_of_nonneg_left hpade hM1_pos.le
  linarith only [hmul, hpade_eq, hstrict]

/-- **Odd-`q` `F_full` Baseline Bound (`-1 / 4 < L₀(w)`, Pure `1 - 1 / x`):**
For all odd `q = 2 * b + 1 ≥ 15` (`b ≥ 7`), `2 * b + 4 ≤ r`, `2 * r ≤ 5 * b + 2`,
`0 ≤ c₁ ≤ b - 1`, `d₁ ∈ {0, 1}`:
  `-1 / 4 < (b - (c₁ + d₁)) + (b * r) * (Real.log (Zw / (b * r)) - Real.log (1 + 2 / r))`. -/
theorem odd_fan_base_gt {bR rR c1R d1R : ℝ}
    (hb : 7 ≤ bR) (hr_lo : 2 * bR + 4 ≤ rR) (hr_hi : 2 * rR ≤ 5 * bR + 2)
    (hc1_0 : 0 ≤ c1R) (hc1_le : c1R ≤ bR - 1) (hd1 : d1R = 0 ∨ d1R = 1) :
    let M₁R : ℝ := bR * rR
    let eps : ℝ := 2 / rR
    let Zw : ℝ := M₁R + (bR - 1 - c1R) + eps * (bR + rR * (c1R + d1R))
    (-1 : ℝ) / 4 < (bR - (c1R + d1R)) + M₁R * (Real.log (Zw / M₁R) - Real.log (1 + eps)) := by
  intro M₁R eps Zw
  have hr_pos : 0 < rR := by linarith
  have hM1_pos : 0 < M₁R := by dsimp only [M₁R]; positivity
  have heps_pos : 0 < eps := div_pos (by norm_num) hr_pos
  have h1eps_pos : 0 < 1 + eps := by linarith
  have hd1_0 : 0 ≤ d1R := by rcases hd1 with rfl | rfl <;> norm_num
  have hZw_eq : Zw = M₁R + (bR - 1 + c1R + 2 * d1R) + 2 * bR / rR := by
    dsimp only [Zw, eps]; field_simp [hr_pos.ne']; ring
  have hZw_pos : 0 < Zw := by
    rw [hZw_eq]
    have hdiv0 : 0 ≤ 2 * bR / rR := div_nonneg (by linarith) hr_pos.le
    linarith
  have hM1eps_eq : M₁R * (1 + eps) = M₁R + 2 * bR := by
    dsimp only [M₁R, eps]; field_simp [hr_pos.ne']
  have hlog_ge : 1 - (M₁R * (1 + eps)) / Zw ≤ Real.log (Zw / M₁R) - Real.log (1 + eps) := by
    rw [← Real.log_div (div_pos hZw_pos hM1_pos).ne' h1eps_pos.ne']
    have hdiv : (Zw / M₁R) / (1 + eps) = Zw / (M₁R * (1 + eps)) := by
      field_simp [hM1_pos.ne', h1eps_pos.ne']
    rw [hdiv]
    have hinv := log_ge_one_sub_inv_delta (div_pos hZw_pos (mul_pos hM1_pos h1eps_pos))
    have hrec : 1 / (Zw / (M₁R * (1 + eps))) = (M₁R * (1 + eps)) / Zw := by
      field_simp [hZw_pos.ne', hM1_pos.ne', h1eps_pos.ne']
    linarith only [hinv, hrec]
  have hnum_pos : 0 < 4 * rR * ((bR - (c1R + d1R) + 1 / 4) * Zw +
      M₁R * (Zw - M₁R * (1 + eps))) := by
    have hpoly : 4 * rR * ((bR - (c1R + d1R) + 1 / 4) * Zw + M₁R * (Zw - M₁R * (1 + eps))) =
        rR * (12 * bR ^ 2 - 3 * bR * rR + 4 * d1R * bR * rR - 4 * c1R ^ 2 - 3 * bR +
          5 * c1R - 1 + 4 * d1R * (bR - 3 * c1R - 2 * d1R) + 6 * d1R) +
          bR * (8 * bR - 8 * c1R - 8 * d1R + 2) := by
      rw [hZw_eq, hM1eps_eq]; dsimp only [M₁R]; field_simp [hr_pos.ne']; ring
    rw [hpoly]
    have hc2 : c1R ^ 2 ≤ (bR - 1) ^ 2 := by nlinarith only [hc1_0, hc1_le]
    rcases hd1 with rfl | rfl
    · have hbr : 2 * bR * rR ≤ bR * (5 * bR + 2) := by nlinarith only [hb, hr_hi]
      have h1 : 0 < 12 * bR ^ 2 - 3 * bR * rR + 4 * 0 * bR * rR - 4 * c1R ^ 2 - 3 * bR +
          5 * c1R - 1 + 4 * 0 * (bR - 3 * c1R - 2 * 0) + 6 * 0 := by
        nlinarith only [hb, hbr, hc1_0, hc2]
      have h2 : 0 < 8 * bR - 8 * c1R - 8 * 0 + 2 := by linarith
      nlinarith only [hr_pos, hb, h1, h2]
    · have hbr0 : 0 ≤ bR * rR := by positivity
      have h1 : 0 < 12 * bR ^ 2 - 3 * bR * rR + 4 * 1 * bR * rR - 4 * c1R ^ 2 - 3 * bR +
          5 * c1R - 1 + 4 * 1 * (bR - 3 * c1R - 2 * 1) + 6 * 1 := by
        nlinarith only [hb, hbr0, hc1_0, hc1_le, hc2]
      have h2 : 0 < 8 * bR - 8 * c1R - 8 * 1 + 2 := by linarith
      nlinarith only [hr_pos, hb, h1, h2]
  have hstrict : (-1 : ℝ) / 4 < (bR - (c1R + d1R)) + M₁R * (1 - (M₁R * (1 + eps)) / Zw) := by
    have hdiff : (bR - (c1R + d1R)) + M₁R * (1 - (M₁R * (1 + eps)) / Zw) - (-1 / 4) =
        (4 * rR * ((bR - (c1R + d1R) + 1 / 4) * Zw + M₁R * (Zw - M₁R * (1 + eps)))) /
          (4 * rR * Zw) := by
      field_simp [hr_pos.ne', hZw_pos.ne']; ring
    have hpos := div_pos hnum_pos (show 0 < 4 * rR * Zw from mul_pos (by linarith) hZw_pos)
    linarith only [hdiff, hpos]
  have hmul := mul_le_mul_of_nonneg_left hlog_ge hM1_pos.le
  linarith only [hmul, hstrict]

/-- **Odd-`q` Fast-Jumper Baseline Bound (`-1 + 2 * η * q < L₀(u)`):**
For all odd `q = 2 * b + 1 ≥ 15`, `2 * b + 4 ≤ r`, `0 ≤ eq ≤ b + 1 / 2`, `0 ≤ c₁ ≤ b - 1`,
`d₁ ∈ {0, 1}`:
  `-1 + 2 * eq < (eq - (c₁ + d₁)) + (b * r) * Real.log ((b * r + c₁ + 2 * d₁ + eq) / (b * r))`. -/
theorem odd_jfast_base_gt {bR rR c1R d1R eqR : ℝ}
    (hb : 7 ≤ bR) (hr_lo : 2 * bR + 4 ≤ rR)
    (hc1_0 : 0 ≤ c1R) (hc1_le : c1R ≤ bR - 1) (hd1 : d1R = 0 ∨ d1R = 1)
    (heq0 : 0 ≤ eqR) (heq_le : eqR ≤ bR + 1 / 2) :
    -1 + 2 * eqR < (eqR - (c1R + d1R)) +
      (bR * rR) * Real.log ((bR * rR + c1R + 2 * d1R + eqR) / (bR * rR)) := by
  set M₁R := bR * rR
  have hM1_pos : 0 < M₁R := by dsimp only [M₁R]; nlinarith only [hb, hr_lo]
  have hd1_0 : 0 ≤ d1R := by rcases hd1 with rfl | rfl <;> norm_num
  set X : ℝ := c1R + 2 * d1R + eqR
  have hX0 : 0 ≤ X := by dsimp only [X]; linarith
  set y : ℝ := X / M₁R
  have hy0 : 0 ≤ y := div_nonneg hX0 hM1_pos.le
  have hpade := log_one_add_ge_pade_delta hy0
  have h1y : 1 + y = (M₁R + X) / M₁R := by dsimp only [y]; field_simp [hM1_pos.ne']
  rw [h1y] at hpade
  have hden_pos : 0 < 2 * M₁R + X := by linarith
  have hpade_eq : M₁R * (2 * y / (2 + y)) = 2 * M₁R * X / (2 * M₁R + X) := by
    dsimp only [y]; field_simp [hM1_pos.ne', hden_pos.ne']
  have hnum_pos : 0 < (1 - c1R - d1R - eqR) * (2 * M₁R + X) + 2 * M₁R * X := by
    have hM1_lo : 2 * bR ^ 2 + 4 * bR ≤ M₁R := by dsimp only [M₁R]; nlinarith only [hb, hr_lo]
    have hid : (1 - c1R - d1R - eqR) * (2 * M₁R + X) + 2 * M₁R * X =
        2 * M₁R * (1 + d1R) - (c1R + d1R + eqR - 1) * (c1R + 2 * d1R + eqR) := by
      dsimp only [X]; ring
    rw [hid]
    have hS0 : 0 ≤ c1R + eqR := by linarith
    have hS_le : c1R + eqR ≤ 2 * bR - 1 / 2 := by linarith
    have hSsq : (c1R + eqR) ^ 2 ≤ (2 * bR - 1 / 2) ^ 2 := by nlinarith only [hS0, hS_le]
    rcases hd1 with rfl | rfl
    · nlinarith only [hb, hS0, hSsq, hM1_lo]
    · nlinarith only [hb, hS0, hS_le, hSsq, hM1_lo]
  have hstrict : -1 + 2 * eqR < (eqR - (c1R + d1R)) + 2 * M₁R * X / (2 * M₁R + X) := by
    have hdiff : (eqR - (c1R + d1R)) + 2 * M₁R * X / (2 * M₁R + X) - (-1 + 2 * eqR) =
        ((1 - c1R - d1R - eqR) * (2 * M₁R + X) + 2 * M₁R * X) / (2 * M₁R + X) := by
      field_simp [hden_pos.ne']; ring
    have hpos := div_pos hnum_pos hden_pos
    linarith only [hdiff, hpos]
  have hmul := mul_le_mul_of_nonneg_left hpade hM1_pos.le
  dsimp only [X] at hmul hpade_eq hstrict
  have harg : M₁R + (c1R + 2 * d1R + eqR) = M₁R + c1R + 2 * d1R + eqR := by ring
  rw [harg] at hmul
  linarith only [hmul, hpade_eq, hstrict]

/-- **Odd-`q` Slow-Jumper Baseline Bound (`-1 + η * q < L₀(u)`):**
Immediate corollary of `odd_nonfan_base_gt` (since `-1 / 4 > -1`). -/
theorem odd_jslow_base_gt {bR rR c1R d1R eqR : ℝ}
    (hb : 7 ≤ bR) (hr_lo : 2 * bR + 4 ≤ rR)
    (hc1_0 : 0 ≤ c1R) (hc1_le : c1R ≤ bR - 1) (hd1 : d1R = 0 ∨ d1R = 1) :
    -1 + eqR < (eqR - (c1R + d1R)) +
      (bR * rR) * Real.log ((bR * rR + c1R + 2 * d1R) / (bR * rR)) := by
  have h := odd_nonfan_base_gt hb hr_lo hc1_0 hc1_le hd1
  linarith only [h]

/-- **Even-`q` Non-Fan Baseline Bound (`2 * δ_b - 3 / 10 < L₀(v)`):**
For all even `q = 2 * b ≥ 50` (`b ≥ 25`), `2 * b + 3 ≤ r`, `0 ≤ c ≤ b - 1`, `0 ≤ δ_b ≤ 1`:
  `2 * δ_b - 3 / 10 < -c + (b * r) * Real.log ((b * r + c + 2 * δ_b) / (b * r))`. -/
theorem even_nonfan_base_gt {bR rR cR dbR : ℝ}
    (hb : 25 ≤ bR) (hr_lo : 2 * bR + 3 ≤ rR)
    (hc0 : 0 ≤ cR) (hc_le : cR ≤ bR - 1) (hdb0 : 0 ≤ dbR) (hdb1 : dbR ≤ 1) :
    2 * dbR - 3 / 10 < -cR + (bR * rR) * Real.log ((bR * rR + cR + 2 * dbR) / (bR * rR)) := by
  set M := bR * rR
  have hM_pos : 0 < M := by dsimp only [M]; nlinarith only [hb, hr_lo]
  set X : ℝ := cR + 2 * dbR
  have hX0 : 0 ≤ X := by dsimp only [X]; linarith
  have hX_le : X ≤ bR + 1 := by dsimp only [X]; linarith
  set y : ℝ := X / M
  have hy0 : 0 ≤ y := div_nonneg hX0 hM_pos.le
  have hpade := log_one_add_ge_pade_delta hy0
  have h1y : 1 + y = (M + X) / M := by dsimp only [y]; field_simp [hM_pos.ne']
  rw [h1y] at hpade
  have hden_pos : 0 < 2 * M + X := by linarith
  have hpade_eq : M * (2 * y / (2 + y)) = 2 * M * X / (2 * M + X) := by
    dsimp only [y]; field_simp [hM_pos.ne', hden_pos.ne']
  have hnum_pos : 0 < 6 * M + 3 * X - 10 * X ^ 2 := by
    have hM_lo : 2 * bR ^ 2 + 3 * bR ≤ M := by dsimp only [M]; nlinarith only [hb, hr_lo]
    have hXsq : X ^ 2 ≤ (bR + 1) ^ 2 := by nlinarith only [hX0, hX_le]
    nlinarith only [hb, hX0, hXsq, hM_lo]
  have hstrict : 2 * dbR - 3 / 10 < -cR + 2 * M * X / (2 * M + X) := by
    have hdiff : -cR + 2 * M * X / (2 * M + X) - (2 * dbR - 3 / 10) =
        (6 * M + 3 * X - 10 * X ^ 2) / (10 * (2 * M + X)) := by
      dsimp only [X]; field_simp [hden_pos.ne']; ring
    have hpos := div_pos hnum_pos (show 0 < 10 * (2 * M + X) by linarith)
    linarith only [hdiff, hpos]
  have hmul := mul_le_mul_of_nonneg_left hpade hM_pos.le
  dsimp only [X] at hmul hpade_eq hstrict
  have harg : M + (cR + 2 * dbR) = M + cR + 2 * dbR := by ring
  rw [harg] at hmul
  linarith only [hmul, hpade_eq, hstrict]

/-- **Even-`q` `F_full` Baseline Bound (`2 * δ_b - 5 / 4 < L₀(w)`, Pure `1 - 1 / x`):**
For all even `q = 2 * b ≥ 50` (`b ≥ 25`), `2 * b + 3 ≤ r`, `2 * r ≤ 5 * b`, `0 ≤ c ≤ b - 1`,
`0 ≤ δ_b ≤ 1`:
  `2 * δ_b - 5 / 4 < (b - 1 - c) + (b * r) * (Real.log (Zw / (b * r)) - Real.log (1 + 2 / r))`. -/
theorem even_fan_base_gt {bR rR cR dbR : ℝ}
    (hb : 25 ≤ bR) (hr_lo : 2 * bR + 3 ≤ rR) (hr_hi : 2 * rR ≤ 5 * bR)
    (hc0 : 0 ≤ cR) (hc_le : cR ≤ bR - 1) (hdb0 : 0 ≤ dbR) (hdb1 : dbR ≤ 1) :
    let M : ℝ := bR * rR
    let eps : ℝ := 2 / rR
    let Zw : ℝ := M + (bR - 1 - cR) + eps * (bR + rR * (cR + dbR))
    2 * dbR - 5 / 4 < (bR - 1 - cR) + M * (Real.log (Zw / M) - Real.log (1 + eps)) := by
  intro M eps Zw
  have hr_pos : 0 < rR := by linarith
  have hM_pos : 0 < M := by dsimp only [M]; positivity
  have heps_pos : 0 < eps := div_pos (by norm_num) hr_pos
  have h1eps_pos : 0 < 1 + eps := by linarith
  have hZw_eq : Zw = M + (bR - 1 + cR + 2 * dbR) + 2 * bR / rR := by
    dsimp only [Zw, eps]; field_simp [hr_pos.ne']; ring
  have hZw_pos : 0 < Zw := by
    rw [hZw_eq]
    have hdiv0 : 0 ≤ 2 * bR / rR := div_nonneg (by linarith) hr_pos.le
    linarith
  have hMeps_eq : M * (1 + eps) = M + 2 * bR := by
    dsimp only [M, eps]; field_simp [hr_pos.ne']
  have hlog_ge : 1 - (M * (1 + eps)) / Zw ≤ Real.log (Zw / M) - Real.log (1 + eps) := by
    rw [← Real.log_div (div_pos hZw_pos hM_pos).ne' h1eps_pos.ne']
    have hdiv : (Zw / M) / (1 + eps) = Zw / (M * (1 + eps)) := by
      field_simp [hM_pos.ne', h1eps_pos.ne']
    rw [hdiv]
    have hinv := log_ge_one_sub_inv_delta (div_pos hZw_pos (mul_pos hM_pos h1eps_pos))
    have hrec : 1 / (Zw / (M * (1 + eps))) = (M * (1 + eps)) / Zw := by
      field_simp [hZw_pos.ne', hM_pos.ne', h1eps_pos.ne']
    linarith only [hinv, hrec]
  have hnum_pos : 0 < 4 * rR * ((bR - 1 - cR - 2 * dbR + 5 / 4) * Zw +
      M * (Zw - M * (1 + eps))) := by
    have hpoly : 4 * rR * ((bR - 1 - cR - 2 * dbR + 5 / 4) * Zw + M * (Zw - M * (1 + eps))) =
        rR * (12 * bR ^ 2 - 3 * bR * rR - 4 * (cR + 2 * dbR) ^ 2 - 3 * bR +
          5 * cR + 10 * dbR - 1) + bR * (8 * bR - 8 * cR - 16 * dbR + 2) := by
      rw [hZw_eq, hMeps_eq]; dsimp only [M]; field_simp [hr_pos.ne']; ring
    rw [hpoly]
    have hX_le : cR + 2 * dbR ≤ bR + 1 := by linarith
    have hX0 : 0 ≤ cR + 2 * dbR := by linarith
    have hXsq : (cR + 2 * dbR) ^ 2 ≤ (bR + 1) ^ 2 := by nlinarith only [hX0, hX_le]
    have hbr : 2 * bR * rR ≤ 5 * bR ^ 2 := by nlinarith only [hb, hr_hi]
    have hA : (1 : ℝ) / 2 * bR ^ 2 - 11 * bR - 5 ≤
        12 * bR ^ 2 - 3 * bR * rR - 4 * (cR + 2 * dbR) ^ 2 - 3 * bR +
          5 * cR + 10 * dbR - 1 := by
      nlinarith only [hb, hbr, hc0, hdb0, hXsq]
    have hA_pos : 0 < (1 : ℝ) / 2 * bR ^ 2 - 11 * bR - 5 := by nlinarith only [hb]
    have hB : -6 * bR ≤ bR * (8 * bR - 8 * cR - 16 * dbR + 2) := by
      have h1 : -6 ≤ 8 * bR - 8 * cR - 16 * dbR + 2 := by linarith
      nlinarith only [hb, h1]
    have hRmul1 : (2 * bR) * ((1 : ℝ) / 2 * bR ^ 2 - 11 * bR - 5) ≤
        rR * ((1 : ℝ) / 2 * bR ^ 2 - 11 * bR - 5) :=
      mul_le_mul_of_nonneg_right (by linarith only [hr_lo]) hA_pos.le
    have hRmul2 : rR * ((1 : ℝ) / 2 * bR ^ 2 - 11 * bR - 5) ≤
        rR * (12 * bR ^ 2 - 3 * bR * rR - 4 * (cR + 2 * dbR) ^ 2 - 3 * bR +
          5 * cR + 10 * dbR - 1) :=
      mul_le_mul_of_nonneg_left hA hr_pos.le
    have hcubic : 0 < bR * (bR ^ 2 - 22 * bR - 16) :=
      mul_pos (by linarith only [hb]) (by nlinarith only [hb])
    have hfac : (2 * bR) * ((1 : ℝ) / 2 * bR ^ 2 - 11 * bR - 5) - 6 * bR =
        bR * (bR ^ 2 - 22 * bR - 16) := by ring
    linarith only [hRmul1, hRmul2, hB, hcubic, hfac]
  have hstrict : 2 * dbR - 5 / 4 < (bR - 1 - cR) + M * (1 - (M * (1 + eps)) / Zw) := by
    have hdiff : (bR - 1 - cR) + M * (1 - (M * (1 + eps)) / Zw) - (2 * dbR - 5 / 4) =
        (4 * rR * ((bR - 1 - cR - 2 * dbR + 5 / 4) * Zw + M * (Zw - M * (1 + eps)))) /
          (4 * rR * Zw) := by
      field_simp [hr_pos.ne', hZw_pos.ne']; ring
    have hpos := div_pos hnum_pos (show 0 < 4 * rR * Zw from mul_pos (by linarith) hZw_pos)
    linarith only [hdiff, hpos]
  have hmul := mul_le_mul_of_nonneg_left hlog_ge hM_pos.le
  linarith only [hmul, hstrict]

/-- **Even-`q` Jumper Baseline Bound (`(4 / 5) * δ_b - 1 + 2 * eq < L₀(u)`):**
Applies identically to both `J_fast` (`eq = η * q`) and `J_slow` (`eq = (η / 2) * q`)
for all `0 ≤ eq ≤ b` (`0 < η ≤ 1 / 2`). -/
theorem even_jfast_base_gt {bR rR cR dbR eqR : ℝ}
    (hb : 25 ≤ bR) (hr_lo : 2 * bR + 3 ≤ rR)
    (hc0 : 0 ≤ cR) (hc_le : cR ≤ bR - 1)
    (hdb0 : 0 ≤ dbR) (hdb1 : dbR ≤ 1)
    (heq0 : 0 ≤ eqR) (heq_le : eqR ≤ bR) :
    (4 : ℝ) / 5 * dbR - 1 + 2 * eqR <
      (eqR - cR) + (bR * rR) * Real.log ((bR * rR + cR + 2 * dbR + eqR) / (bR * rR)) := by
  set M := bR * rR
  have hM_pos : 0 < M := by dsimp only [M]; nlinarith only [hb, hr_lo]
  set X : ℝ := cR + 2 * dbR + eqR
  have hX0 : 0 ≤ X := by dsimp only [X]; linarith
  set y : ℝ := X / M
  have hy0 : 0 ≤ y := div_nonneg hX0 hM_pos.le
  have hpade := log_one_add_ge_pade_delta hy0
  have h1y : 1 + y = (M + X) / M := by dsimp only [y]; field_simp [hM_pos.ne']
  rw [h1y] at hpade
  have hden_pos : 0 < 2 * M + X := by linarith
  have hpade_eq : M * (2 * y / (2 + y)) = 2 * M * X / (2 * M + X) := by
    dsimp only [y]; field_simp [hM_pos.ne', hden_pos.ne']
  have hnum_pos : 0 < (1 - cR - eqR - 4 / 5 * dbR) * (2 * M + X) + 2 * M * X := by
    have hM_lo : 2 * bR ^ 2 + 3 * bR ≤ M := by dsimp only [M]; nlinarith only [hb, hr_lo]
    have hid : (1 - cR - eqR - 4 / 5 * dbR) * (2 * M + X) + 2 * M * X =
        2 * M * (1 + 6 / 5 * dbR) - (cR + eqR + 4 / 5 * dbR - 1) * (cR + eqR + 2 * dbR) := by
      dsimp only [X]; ring
    rw [hid]
    have hS1 : cR + eqR + 4 / 5 * dbR - 1 ≤ 2 * bR - 1 := by linarith
    have hS2 : cR + eqR + 2 * dbR ≤ 2 * bR + 1 := by linarith
    have hS2_0 : 0 ≤ cR + eqR + 2 * dbR := by linarith
    have hprod : (cR + eqR + 4 / 5 * dbR - 1) * (cR + eqR + 2 * dbR) ≤
        (2 * bR - 1) * (2 * bR + 1) := by
      by_cases hA0 : 0 ≤ cR + eqR + 4 / 5 * dbR - 1
      · exact mul_le_mul hS1 hS2 hS2_0 (by linarith only [hb])
      · have hneg : (cR + eqR + 4 / 5 * dbR - 1) * (cR + eqR + 2 * dbR) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hA0) hS2_0
        have hpos : 0 ≤ (2 * bR - 1) * (2 * bR + 1) := by nlinarith only [hb]
        linarith only [hneg, hpos]
    have hMdb : 2 * M ≤ 2 * M * (1 + 6 / 5 * dbR) := by nlinarith only [hM_pos, hdb0]
    nlinarith only [hb, hM_lo, hMdb, hprod]
  have hstrict : (4 : ℝ) / 5 * dbR - 1 + 2 * eqR < (eqR - cR) + 2 * M * X / (2 * M + X) := by
    have hdiff : (eqR - cR) + 2 * M * X / (2 * M + X) - (4 / 5 * dbR - 1 + 2 * eqR) =
        ((1 - cR - eqR - 4 / 5 * dbR) * (2 * M + X) + 2 * M * X) / (2 * M + X) := by
      field_simp [hden_pos.ne']; ring
    have hpos := div_pos hnum_pos hden_pos
    linarith only [hdiff, hpos]
  have hmul := mul_le_mul_of_nonneg_left hpade hM_pos.le
  dsimp only [X] at hmul hpade_eq hstrict
  have harg : M + (cR + 2 * dbR + eqR) = M + cR + 2 * dbR + eqR := by ring
  rw [harg] at hmul
  linarith only [hmul, hpade_eq, hstrict]

/-! ### 5. Structural Cone Profile Contracts (`HasConeProfileOdd` & `HasConeProfileEven`) -/

/-- **Odd-`q` General-`Δ` Linear-Cone Structural Profile (`HasConeProfileOdd`):**
Bundles the exact structural outputs of `UniformSubdiagDelta` + `LCTriStruct` needed to close
`CHdegAt q (q + Δ)` for odd `q ≥ 15`, `3 ≤ Δ ≤ q / 4` via the 1-bit tilted ball-walk engine. -/
structure HasConeProfileOdd (D : CH.Digraph) (V : Finset ℕ) (q Δ : ℕ)
    (F_full R_sup J_fast J_slow : Finset ℕ) (E : ℕ → ℕ) (η : ℝ) : Prop where
  hF_sub : F_full ⊆ V
  hR_sub : R_sup ⊆ V
  hJf_sub : J_fast ⊆ V
  hJs_sub : J_slow ⊆ V
  hJf_disj_F : Disjoint J_fast F_full
  hJs_disj_F : Disjoint J_slow F_full
  hJf_disj_Js : Disjoint J_fast J_slow
  hη_pos : 0 < η
  hη_le : η ≤ 1 / 2
  hnonfan : ∀ v ∈ V, v ∉ F_full → v ∉ J_fast → v ∉ J_slow →
    ∃ c1 c2 : ℕ,
      c1 ≤ q / 2 - 1 ∧ c1 ≤ c2 ∧ c2 ≤ c1 + 1 ∧
      (q + Δ) * c2 ≤ (puncture D V v (q / 2) ∩ F_full).card +
        (puncture D V v (q / 2) ∩ R_sup).card ∧
      (q + Δ) * (q / 2) + E v - c1 ≤ (puncture D V v (q / 2)).card ∧
      (q + Δ) * (q / 2 + 1) + E v - c2 ≤ (puncture D V v (q / 2 + 1)).card
  hfan : ∀ w ∈ V, w ∈ F_full →
    ∃ c1 c2 : ℕ,
      c1 ≤ q / 2 - 1 ∧ c1 ≤ c2 ∧ c2 ≤ c1 + 1 ∧
      q / 2 + (q + Δ) * c2 ≤ (puncture D V w (q / 2) ∩ F_full).card +
        (puncture D V w (q / 2) ∩ R_sup).card ∧
      (q + Δ) * (q / 2) + (q / 2 - 1) + E w - c1 ≤ (puncture D V w (q / 2)).card ∧
      (q + Δ) * (q / 2 + 1) + q / 2 + E w - c2 ≤ (puncture D V w (q / 2 + 1)).card
  hJfast : ∀ u ∈ V, u ∈ J_fast →
    ∃ c1 c2 : ℕ,
      c1 ≤ q / 2 - 1 ∧ c1 ≤ c2 ∧ c2 ≤ c1 + 1 ∧
      (q + Δ) * c2 ≤ (puncture D V u (q / 2) ∩ F_full).card +
        (puncture D V u (q / 2) ∩ R_sup).card ∧
      (((q + Δ) * (q / 2) : ℕ) : ℝ) + η * (q : ℝ) + (E u : ℝ) - (c1 : ℝ) ≤
        ((puncture D V u (q / 2)).card : ℝ) ∧
      (((q + Δ) * (q / 2 + 1) : ℕ) : ℝ) + η * (q : ℝ) + (E u : ℝ) - (c2 : ℝ) ≤
        ((puncture D V u (q / 2 + 1)).card : ℝ)
  hJslow : ∀ u ∈ V, u ∈ J_slow →
    ∃ c1 c2 : ℕ,
      c1 ≤ q / 2 - 1 ∧ c1 ≤ c2 ∧ c2 ≤ c1 + 1 ∧
      (q + Δ) * c2 ≤ (puncture D V u (q / 2) ∩ F_full).card +
        (puncture D V u (q / 2) ∩ R_sup).card ∧
      (q + Δ) * (q / 2) + E u - c1 ≤ (puncture D V u (q / 2)).card ∧
      (((q + Δ) * (q / 2 + 1) : ℕ) : ℝ) + η * (q : ℝ) + (E u : ℝ) - (c2 : ℝ) ≤
        ((puncture D V u (q / 2 + 1)).card : ℝ)
  /-- Dimensionless global `LC-Tri` discharging inequality under the stationary measure `μ`.
  Note: any bound with RHS `(1 + 2 / r) * μ(R_sup)` immediately implies this stronger form
  with RHS `μ(R_sup)`. -/
  hLCTri : ∀ μ : ℕ → ℝ,
    IsTiltedStationary D V (q / 2) (coneTiltWeight (q + Δ) F_full) μ →
      ∑ w ∈ R_sup, μ w ≤
        2 * η * (∑ u ∈ J_fast, μ u) + η * (∑ u ∈ J_slow, μ u) +
          ((3 : ℝ) / 2 / (q : ℝ)) * (∑ v ∈ V, μ v * (E v : ℝ))

/-- **Abstract Route 1B Geometric-Series Potential Hypothesis (`GeomSeriesPotential`):**
Excess-augmented `b`-step fan conservation `γ * μ(F_full) ≤ E_μ[δ_b] + C_E * E_μ[1_{E ≥ 1}]`
with `γ ≥ 436 / 1000` and `0 ≤ C_E ≤ 1`. -/
structure GeomSeriesPotential (D : CH.Digraph) (V : Finset ℕ) (q Δ : ℕ)
    (F_full : Finset ℕ) (E : ℕ → ℕ) (δb : ℕ → ℝ) (γ C_E : ℝ) : Prop where
  hγ : (436 : ℝ) / 1000 ≤ γ
  hCE0 : 0 ≤ C_E
  hCE1 : C_E ≤ 1
  hδb0 : ∀ v ∈ V, 0 ≤ δb v
  hδb1 : ∀ v ∈ V, δb v ≤ 1
  hcons : ∀ μ : ℕ → ℝ,
    IsTiltedStationary D V (q / 2) (coneTiltWeight (q + Δ) F_full) μ →
      γ * (∑ w ∈ F_full, μ w) ≤
        (∑ v ∈ V, μ v * δb v) + C_E * (∑ v ∈ V, μ v * (if 1 ≤ E v then (1 : ℝ) else 0))

/-- **Even-`q` General-`Δ` Linear-Cone Structural Profile (`HasConeProfileEven`):**
Bundles the symmetric `(b, b)` collar/jumper bounds, Route 1B `GeomSeriesPotential`, and
global `LC-Tri` discharging needed to close `CHdegAt q (q + Δ)` for even `q ≥ 50`, `3 ≤ Δ ≤ q / 4`. -/
structure HasConeProfileEven (D : CH.Digraph) (V : Finset ℕ) (q Δ : ℕ)
    (F_full R_sup J_fast J_slow : Finset ℕ) (E : ℕ → ℕ) (δb : ℕ → ℝ)
    (η γ C_E : ℝ) : Prop where
  hF_sub : F_full ⊆ V
  hR_sub : R_sup ⊆ V
  hJf_sub : J_fast ⊆ V
  hJs_sub : J_slow ⊆ V
  hJf_disj_F : Disjoint J_fast F_full
  hJs_disj_F : Disjoint J_slow F_full
  hJf_disj_Js : Disjoint J_fast J_slow
  hη_pos : 0 < η
  hη_le : η ≤ 1 / 2
  hgeom : GeomSeriesPotential D V q Δ F_full E δb γ C_E
  hnonfan : ∀ v ∈ V, v ∉ F_full → v ∉ J_fast → v ∉ J_slow →
    ∃ c : ℕ,
      c ≤ q / 2 - 1 ∧
      ((q + Δ : ℕ) : ℝ) * ((c : ℝ) + δb v) ≤
        ((puncture D V v (q / 2) ∩ F_full).card : ℝ) +
          ((puncture D V v (q / 2) ∩ R_sup).card : ℝ) ∧
      (q + Δ) * (q / 2) + E v - c ≤ (puncture D V v (q / 2)).card
  hfan : ∀ w ∈ V, w ∈ F_full →
    ∃ c : ℕ,
      c ≤ q / 2 - 1 ∧
      ((q / 2 : ℕ) : ℝ) + ((q + Δ : ℕ) : ℝ) * ((c : ℝ) + δb w) ≤
        ((puncture D V w (q / 2) ∩ F_full).card : ℝ) +
          ((puncture D V w (q / 2) ∩ R_sup).card : ℝ) ∧
      (q + Δ) * (q / 2) + (q / 2 - 1) + E w - c ≤ (puncture D V w (q / 2)).card
  hJfast : ∀ u ∈ V, u ∈ J_fast →
    ∃ c : ℕ,
      c ≤ q / 2 - 1 ∧
      ((q + Δ : ℕ) : ℝ) * ((c : ℝ) + δb u) ≤
        ((puncture D V u (q / 2) ∩ F_full).card : ℝ) +
          ((puncture D V u (q / 2) ∩ R_sup).card : ℝ) ∧
      (((q + Δ) * (q / 2) : ℕ) : ℝ) + η * (q : ℝ) + (E u : ℝ) - (c : ℝ) ≤
        ((puncture D V u (q / 2)).card : ℝ)
  hJslow : ∀ u ∈ V, u ∈ J_slow →
    ∃ c : ℕ,
      c ≤ q / 2 - 1 ∧
      ((q + Δ : ℕ) : ℝ) * ((c : ℝ) + δb u) ≤
        ((puncture D V u (q / 2) ∩ F_full).card : ℝ) +
          ((puncture D V u (q / 2) ∩ R_sup).card : ℝ) ∧
      (((q + Δ) * (q / 2) : ℕ) : ℝ) + (η / 2) * (q : ℝ) + (E u : ℝ) - (c : ℝ) ≤
        ((puncture D V u (q / 2)).card : ℝ)
  /-- Dimensionless global `LC-Tri` discharging inequality under the stationary measure `μ`. -/
  hLCTri : ∀ μ : ℕ → ℝ,
    IsTiltedStationary D V (q / 2) (coneTiltWeight (q + Δ) F_full) μ →
      ∑ w ∈ R_sup, μ w ≤
        2 * η * (∑ u ∈ J_fast, μ u) + η * (∑ u ∈ J_slow, μ u) +
          ((4 : ℝ) / 5 / (q : ℝ)) * (∑ v ∈ V, μ v * (E v : ℝ))

/-! ### 6. Master Odd-`q` Linear-Cone Engine (`15 ≤ q`, `3 ≤ Δ ≤ q / 4`) -/

set_option maxHeartbeats 800000 in
/-- **General-`Δ` 1-Bit Tilted Ball-Walk Master Theorem (Odd `q ≥ 15`, `3 ≤ Δ ≤ q / 4`):**
Under `HasConeProfileOdd`, proves `q * (q + Δ) < V.card`. -/
theorem ballWalk_tilted_delta_odd {D : CH.Digraph}
    {V F_full R_sup J_fast J_slow : Finset ℕ} {q Δ : ℕ} {E : ℕ → ℕ} {η : ℝ}
    (hq15 : 15 ≤ q) (hodd : q % 2 = 1) (hΔ3 : 3 ≤ Δ) (hΔq : 4 * Δ ≤ q)
    (ne : V.Nonempty) (free : QFree D V q)
    (reg : ∀ v ∈ V, (outN D V v).card = q + Δ)
    (prof : HasConeProfileOdd D V q Δ F_full R_sup J_fast J_slow E η) :
    q * (q + Δ) < V.card := by
  classical
  by_contra hnot
  have hVcard : V.card ≤ q * (q + Δ) := by omega
  set b := q / 2
  set b₂ := b + 1
  set r := q + Δ
  set M₁ : ℕ := r * b
  set M₂ : ℕ := r * b₂
  have hb7 : 7 ≤ b := by dsimp only [b]; omega
  have hq_eq : q = 2 * b + 1 := by dsimp only [b]; omega
  have hr_pos : 0 < r := by dsimp only [r]; omega
  have hb_pos : 0 < b := by omega
  have hMsum : M₁ + M₂ = q * r := by
    dsimp only [M₁, M₂, b₂]; rw [← Nat.mul_add, show b + (b + 1) = q by omega, Nat.mul_comm]
  have hppos : ∀ v ∈ V, 0 < (puncture D V v b).card := by
    intro v hv
    have h1 : r ≤ (puncture D V v 1).card := by
      rw [puncture_card, Icc_self, sum_singleton, bfs_one_eq_outN free (by omega) hv, reg v hv]
    have h2 : (puncture D V v 1).card ≤ (puncture D V v b).card :=
      card_le_card (puncture_mono (by omega))
    omega
  have hp_lt_V : ∀ v ∈ V, (puncture D V v b).card < V.card := by
    intro v hv
    have hsub : insert v (puncture D V v b) ⊆ V :=
      insert_subset hv (fun _ hx => puncture_sub hv hx)
    have hc := card_le_card hsub
    rw [card_insert_of_notMem root_not_mem_puncture] at hc
    omega
  set bR : ℝ := (b : ℝ)
  set qR : ℝ := (q : ℝ)
  set rR : ℝ := (r : ℝ)
  set M₁R : ℝ := (M₁ : ℝ)
  set M₂R : ℝ := (M₂ : ℝ)
  have hbR7 : (7 : ℝ) ≤ bR := by dsimp only [bR]; exact_mod_cast hb7
  have hqR_eq : qR = 2 * bR + 1 := by dsimp only [qR, bR]; exact_mod_cast hq_eq
  have hqR_pos : (0 : ℝ) < qR := by linarith
  have hrR_lo : 2 * bR + 4 ≤ rR := by
    have h1 : 2 * b + 4 ≤ r := by dsimp only [r]; omega
    dsimp only [bR, rR]; exact_mod_cast h1
  have hrR_hi : 2 * rR ≤ 5 * bR + 2 := by
    have h1 : 2 * r ≤ 5 * b + 2 := by dsimp only [r]; omega
    dsimp only [bR, rR]; exact_mod_cast h1
  have hrR_pos : (0 : ℝ) < rR := by linarith
  have hM1R_eq : M₁R = bR * rR := by dsimp only [M₁R, M₁, bR, rR]; push_cast; ring
  have hM1R_pos : (0 : ℝ) < M₁R := by rw [hM1R_eq]; positivity
  set eps : ℝ := 2 / rR
  have heps_pos : 0 < eps := div_pos (by norm_num) hrR_pos
  have heps_r : eps * rR = 2 := by dsimp only [eps]; field_simp [hrR_pos.ne']
  set ψ := coneTiltWeight r F_full
  have hψpos : ∀ w ∈ V, 0 < ψ w := fun w _ => coneTiltWeight_pos w
  obtain ⟨μ, hstat_all⟩ := exists_tilted_stationary (D := D) (V := V) (b₁ := b) (ψ := ψ)
    ne hppos hψpos
  have ⟨hnn, hsum, _⟩ := hstat_all
  let Z : ℕ → ℝ := fun v => ∑ u ∈ puncture D V v b, ψ u
  let Z₀ : ℕ → ℝ := fun v => Z v + eps * ((puncture D V v b ∩ R_sup).card : ℝ)
  let L : ℕ → ℝ := fun v =>
    (((puncture D V v b₂).card : ℝ) - M₂R) + M₁R * (Real.log (Z v / M₁R) - Real.log (ψ v))
  let L₀ : ℕ → ℝ := fun v =>
    (((puncture D V v b₂).card : ℝ) - M₂R) + M₁R * (Real.log (Z₀ v / M₁R) - Real.log (ψ v))
  have hZ₀_eq : ∀ v ∈ V, Z₀ v = ((puncture D V v b).card : ℝ) +
      eps * (((puncture D V v b ∩ F_full).card : ℝ) +
        ((puncture D V v b ∩ R_sup).card : ℝ)) := by
    intro v _
    dsimp only [Z₀, Z, ψ, eps, rR]
    rw [coneTilt_Z_eq]; ring
  have hglobal : ∑ v ∈ V, μ v * L v ≤ ((V.card : ℝ) - 1) - ((q * r : ℕ) : ℝ) :=
    tilted_global_avg_le_general free (by dsimp only [b₂]; omega)
      hppos hψpos hstat_all hM1R_pos (by dsimp only [M₁R, M₂R]; exact_mod_cast hMsum)
  have hdecouple : ∑ v ∈ V, μ v * L₀ v ≤
      ∑ v ∈ V, μ v * L v + (2 * bR) * (∑ w ∈ R_sup, μ w) := by
    have hdec := tilted_Rsup_decouple_expect hr_pos hb_pos prof.hR_sub hppos hstat_all
    have hdiff_L : ∀ v ∈ V, μ v * L₀ v - μ v * L v =
        μ v * (M₁R * Real.log (Z₀ v / M₁R)) - μ v * (M₁R * Real.log (Z v / M₁R)) := by
      intro v _; dsimp only [L₀, L]; ring
    have hsum_diff : ∑ v ∈ V, μ v * L₀ v - ∑ v ∈ V, μ v * L v =
        ∑ v ∈ V, μ v * (M₁R * Real.log (Z₀ v / M₁R)) -
          ∑ v ∈ V, μ v * (M₁R * Real.log (Z v / M₁R)) := by
      rw [← sum_sub_distrib, ← sum_sub_distrib]
      exact sum_congr rfl hdiff_L
    dsimp only at hdec
    dsimp only [Z₀, Z, ψ, M₁R, M₁, eps, rR] at hsum_diff
    dsimp only [bR]
    linarith only [hdec, hsum_diff]
  have hlog_split : ∀ {Zb ER Zv : ℝ}, 0 < Zb → 0 ≤ ER → Zb + ER ≤ Zv →
      (bR * rR) * Real.log (Zb / (bR * rR)) + (bR * rR) * Real.log ((Zb + ER) / Zb) ≤
        M₁R * Real.log (Zv / M₁R) := by
    intro Zb ER Zv hZb hER hle
    rw [hM1R_eq]
    have hbr_pos : 0 < bR * rR := by positivity
    have hZbE : 0 < Zb + ER := by linarith
    have hprod : (Zb / (bR * rR)) * ((Zb + ER) / Zb) = (Zb + ER) / (bR * rR) := by
      field_simp [hZb.ne', hbr_pos.ne']
    rw [← mul_add, ← Real.log_mul (div_pos hZb hbr_pos).ne' (div_pos hZbE hZb).ne', hprod]
    exact mul_le_mul_of_nonneg_left
      (Real.log_le_log (div_pos hZbE hbr_pos) (div_le_div_of_nonneg_right hle hbr_pos.le))
      hbr_pos.le
  -- Pointwise strict lower bound `g v < L₀ v` at EVERY vertex `v ∈ V`
  let g : ℕ → ℝ := fun v =>
    -1 + (if v ∈ J_fast then 2 * η * qR else 0) +
      (if v ∈ J_slow then η * qR else 0) + (3 : ℝ) / 2 * (E v : ℝ)
  have hpt_gt : ∀ v ∈ V, g v < L₀ v := by
    intro v hv
    have hpV_R : ((puncture D V v b).card : ℝ) ≤ qR * rR := by
      have h1 : (puncture D V v b).card ≤ q * r := le_trans (hp_lt_V v hv).le hVcard
      dsimp only [qR, rR]; exact_mod_cast h1
    by_cases hvF : v ∈ F_full
    · -- Case 1: `v ∈ F_full`
      obtain ⟨c1, c2, hc1_le, hc12, hc2_le, hcf, hpb, hpb2⟩ := prof.hfan v hv hvF
      have hvJf : v ∉ J_fast := fun h => disjoint_left.mp prof.hJf_disj_F h hvF
      have hvJs : v ∉ J_slow := fun h => disjoint_left.mp prof.hJs_disj_F h hvF
      set d1 := c2 - c1
      have hd1_cases : d1 = 0 ∨ d1 = 1 := by dsimp only [d1]; omega
      have hc2_eq : c2 = c1 + d1 := by dsimp only [d1]; omega
      set c1R : ℝ := (c1 : ℝ)
      set c2R : ℝ := (c2 : ℝ)
      set d1R : ℝ := (d1 : ℝ)
      set ER : ℝ := (E v : ℝ)
      have hc1R_0 : 0 ≤ c1R := Nat.cast_nonneg c1
      have hc1R_le : c1R ≤ bR - 1 := by
        have h1 : (c1 : ℝ) ≤ ((b - 1 : ℕ) : ℝ) := by exact_mod_cast hc1_le
        rw [Nat.cast_sub (by omega : 1 ≤ b)] at h1
        dsimp only [bR, c1R]; push_cast at h1 ⊢; linarith
      have hd1R_cases : d1R = 0 ∨ d1R = 1 := by
        rcases hd1_cases with h | h
        · left; dsimp only [d1R]; exact_mod_cast h
        · right; dsimp only [d1R]; exact_mod_cast h
      have hc2R_eq : c2R = c1R + d1R := by dsimp only [c1R, c2R, d1R]; exact_mod_cast hc2_eq
      have hER0 : 0 ≤ ER := Nat.cast_nonneg (E v)
      have hM1_ge_c1 : c1 ≤ M₁ + (b - 1) + E v := by
        have : b ≤ M₁ := by dsimp only [M₁, r]; nlinarith only [hb7, hq15]
        omega
      have hpb_R : M₁R + (bR - 1 - c1R) + ER ≤ ((puncture D V v b).card : ℝ) := by
        have h1R : ((M₁ + (b - 1) + E v - c1 : ℕ) : ℝ) ≤ ((puncture D V v b).card : ℝ) := by
          exact_mod_cast hpb
        rw [Nat.cast_sub hM1_ge_c1, Nat.cast_add, Nat.cast_add,
            Nat.cast_sub (by omega : 1 ≤ b)] at h1R
        dsimp only [M₁R, bR, c1R, ER]; push_cast at h1R ⊢; linarith
      have hM2_ge_c2 : c2 ≤ M₂ + b + E v := by
        have : b + 1 ≤ M₂ := by dsimp only [M₂, b₂, r]; nlinarith only [hb7, hq15]
        omega
      have hpb2_R : bR - c2R + ER ≤ ((puncture D V v b₂).card : ℝ) - M₂R := by
        have h1R : ((M₂ + b + E v - c2 : ℕ) : ℝ) ≤ ((puncture D V v b₂).card : ℝ) := by
          exact_mod_cast hpb2
        rw [Nat.cast_sub hM2_ge_c2, Nat.cast_add, Nat.cast_add] at h1R
        dsimp only [M₂R, bR, c2R, ER]; linarith
      have hER_hi : ER ≤ bR * rR + rR + bR := by
        rw [hqR_eq] at hpV_R
        nlinarith only [hpb_R, hpV_R, hM1R_eq, hc1R_le, hbR7]
      set Zb : ℝ := bR * rR + (bR - 1 - c1R) + (2 / rR) * (bR + rR * (c1R + d1R))
      have hZb_eq : Zb = bR * rR + (bR - 1 + c1R + 2 * d1R) + 2 * bR / rR := by
        dsimp only [Zb]; field_simp [hrR_pos.ne']; ring
      have hZb_pos : 0 < Zb := by
        rw [hZb_eq]
        have hd0 : 0 ≤ d1R := by rcases hd1R_cases with h | h <;> linarith
        have hdiv0 : 0 ≤ 2 * bR / rR := div_nonneg (by linarith) hrR_pos.le
        nlinarith only [hbR7, hrR_lo, hc1R_0, hd0, hdiv0]
      have hZb_hi : Zb ≤ bR * rR + 2 * bR + 2 := by
        rw [hZb_eq]
        have hd1 : d1R ≤ 1 := by rcases hd1R_cases with h | h <;> linarith
        have hdiv1 : 2 * bR / rR ≤ 1 := by rw [div_le_one hrR_pos]; linarith
        linarith
      have hZ₀_ge : Zb + ER ≤ Z₀ v := by
        rw [hZ₀_eq v hv]
        have hcfR : bR + rR * (c1R + d1R) ≤
            ((puncture D V v b ∩ F_full).card : ℝ) + ((puncture D V v b ∩ R_sup).card : ℝ) := by
          have : ((b + r * c2 : ℕ) : ℝ) ≤
              (((puncture D V v b ∩ F_full).card + (puncture D V v b ∩ R_sup).card : ℕ) : ℝ) := by
            exact_mod_cast hcf
          push_cast at this
          rw [← hc2R_eq]; dsimp only [bR, rR, c2R]; linarith
        have hcf_eps := mul_le_mul_of_nonneg_left hcfR heps_pos.le
        dsimp only [Zb, eps] at hcf_eps ⊢
        rw [← hM1R_eq]; linarith only [hpb_R, hcf_eps]
      have hbase := odd_fan_base_gt hbR7 hrR_lo hrR_hi hc1R_0 hc1R_le hd1R_cases
      have hbase' : (-1 : ℝ) / 4 < (bR - (c1R + d1R)) +
          (bR * rR) * Real.log (Zb / (bR * rR)) - (bR * rR) * Real.log (1 + 2 / rR) := by
        dsimp only at hbase
        rw [mul_sub] at hbase
        dsimp only [Zb]
        linarith only [hbase]
      have hex := odd_excess_gain_ge hbR7 hrR_lo hZb_pos hZb_hi hER0 hER_hi
      have hls := hlog_split hZb_pos hER0 hZ₀_ge
      have hψv : ψ v = 1 + 2 / rR := by dsimp only [ψ, coneTiltWeight, rR]; rw [ite_eq_left hvF]
      have hsub_term : M₁R * Real.log (1 + 2 / rR) = (bR * rR) * Real.log (1 + 2 / rR) := by
        rw [hM1R_eq]
      have hL₀_exp : L₀ v = (((puncture D V v b₂).card : ℝ) - M₂R) +
          M₁R * Real.log (Z₀ v / M₁R) - (bR * rR) * Real.log (1 + 2 / rR) := by
        dsimp only [L₀]; rw [hψv, mul_sub, hsub_term]; ring
      dsimp only [g]; simp only [hvJf, hvJs, ↓reduceIte, add_zero]
      rw [hL₀_exp]
      change -1 + (3 : ℝ) / 2 * ER < _
      linarith only [hpb2_R, hc2R_eq, hbase', hex, hls]
    · by_cases hvJf : v ∈ J_fast
      · -- Case 2: `v ∈ J_fast`
        obtain ⟨c1, c2, hc1_le, hc12, hc2_le, hcf, hpb, hpb2⟩ := prof.hJfast v hv hvJf
        have hvJs : v ∉ J_slow := fun h => disjoint_left.mp prof.hJf_disj_Js hvJf h
        set d1 := c2 - c1
        have hd1_cases : d1 = 0 ∨ d1 = 1 := by dsimp only [d1]; omega
        have hc2_eq : c2 = c1 + d1 := by dsimp only [d1]; omega
        set c1R : ℝ := (c1 : ℝ)
        set c2R : ℝ := (c2 : ℝ)
        set d1R : ℝ := (d1 : ℝ)
        set ER : ℝ := (E v : ℝ)
        set eqR : ℝ := η * qR
        have hc1R_0 : 0 ≤ c1R := Nat.cast_nonneg c1
        have hc1R_le : c1R ≤ bR - 1 := by
          have h1 : (c1 : ℝ) ≤ ((b - 1 : ℕ) : ℝ) := by exact_mod_cast hc1_le
          rw [Nat.cast_sub (by omega : 1 ≤ b)] at h1
          dsimp only [bR, c1R]; push_cast at h1 ⊢; linarith
        have hd1R_cases : d1R = 0 ∨ d1R = 1 := by
          rcases hd1_cases with h | h
          · left; dsimp only [d1R]; exact_mod_cast h
          · right; dsimp only [d1R]; exact_mod_cast h
        have hc2R_eq : c2R = c1R + d1R := by dsimp only [c1R, c2R, d1R]; exact_mod_cast hc2_eq
        have hER0 : 0 ≤ ER := Nat.cast_nonneg (E v)
        have heq0 : 0 ≤ eqR := mul_nonneg prof.hη_pos.le hqR_pos.le
        have heq_le : eqR ≤ bR + 1 / 2 := by
          dsimp only [eqR]; rw [hqR_eq]; nlinarith only [prof.hη_le, hbR7]
        have hpb_R : M₁R + eqR + ER - c1R ≤ ((puncture D V v b).card : ℝ) := by
          dsimp only [M₁R, M₁, eqR, qR, ER, c1R, r, b]; exact hpb
        have hpb2_R : eqR + ER - c2R ≤ ((puncture D V v b₂).card : ℝ) - M₂R := by
          dsimp only [M₂R, M₂, b₂, eqR, qR, ER, c2R, r, b]; linarith only [hpb2]
        have hER_hi : ER ≤ bR * rR + rR + bR := by
          rw [hqR_eq] at hpV_R
          nlinarith only [hpb_R, hpV_R, hM1R_eq, hc1R_le, heq0]
        set Zb : ℝ := bR * rR + c1R + 2 * d1R + eqR
        have hZb_pos : 0 < Zb := by
          have hd0 : 0 ≤ d1R := by rcases hd1R_cases with h | h <;> linarith
          dsimp only [Zb]; nlinarith only [hbR7, hrR_lo, hc1R_0, hd0, heq0]
        have hZb_hi : Zb ≤ bR * rR + 2 * bR + 2 := by
          have hd1 : d1R ≤ 1 := by rcases hd1R_cases with h | h <;> linarith
          dsimp only [Zb]; linarith
        have hZ₀_ge : Zb + ER ≤ Z₀ v := by
          rw [hZ₀_eq v hv]
          have hcfR : rR * (c1R + d1R) ≤
              ((puncture D V v b ∩ F_full).card : ℝ) + ((puncture D V v b ∩ R_sup).card : ℝ) := by
            have : ((r * c2 : ℕ) : ℝ) ≤
                (((puncture D V v b ∩ F_full).card + (puncture D V v b ∩ R_sup).card : ℕ) : ℝ) := by
              exact_mod_cast hcf
            push_cast at this; rw [← hc2R_eq]; dsimp only [rR, c2R]; linarith
          have heps_mul : eps * (rR * (c1R + d1R)) = 2 * (c1R + d1R) := by
            rw [← mul_assoc, heps_r]
          have hcf_eps := mul_le_mul_of_nonneg_left hcfR heps_pos.le
          dsimp only [Zb]; rw [← hM1R_eq]; linarith only [hpb_R, heps_mul, hcf_eps]
        have hbase := odd_jfast_base_gt hbR7 hrR_lo hc1R_0 hc1R_le hd1R_cases heq0 heq_le
        have hex := odd_excess_gain_ge hbR7 hrR_lo hZb_pos hZb_hi hER0 hER_hi
        have hls := hlog_split hZb_pos hER0 hZ₀_ge
        have hψv : ψ v = 1 := by dsimp only [ψ, coneTiltWeight]; rw [ite_eq_right hvF]
        have heq2 : 2 * eqR = 2 * η * qR := by dsimp only [eqR]; ring
        dsimp only [g, L₀]; simp only [hvJf, hvJs, ↓reduceIte, add_zero]
        rw [hψv, Real.log_one, sub_zero]
        dsimp only [Zb] at hex hls
        change -1 + 2 * η * qR + (3 : ℝ) / 2 * ER < _
        linarith only [hpb2_R, hc2R_eq, hbase, hex, hls, heq2]
      · by_cases hvJs : v ∈ J_slow
        · -- Case 3: `v ∈ J_slow`
          obtain ⟨c1, c2, hc1_le, hc12, hc2_le, hcf, hpb, hpb2⟩ := prof.hJslow v hv hvJs
          set d1 := c2 - c1
          have hd1_cases : d1 = 0 ∨ d1 = 1 := by dsimp only [d1]; omega
          have hc2_eq : c2 = c1 + d1 := by dsimp only [d1]; omega
          set c1R : ℝ := (c1 : ℝ)
          set c2R : ℝ := (c2 : ℝ)
          set d1R : ℝ := (d1 : ℝ)
          set ER : ℝ := (E v : ℝ)
          set eqR : ℝ := η * qR
          have hc1R_0 : 0 ≤ c1R := Nat.cast_nonneg c1
          have hc1R_le : c1R ≤ bR - 1 := by
            have h1 : (c1 : ℝ) ≤ ((b - 1 : ℕ) : ℝ) := by exact_mod_cast hc1_le
            rw [Nat.cast_sub (by omega : 1 ≤ b)] at h1
            dsimp only [bR, c1R]; push_cast at h1 ⊢; linarith
          have hd1R_cases : d1R = 0 ∨ d1R = 1 := by
            rcases hd1_cases with h | h
            · left; dsimp only [d1R]; exact_mod_cast h
            · right; dsimp only [d1R]; exact_mod_cast h
          have hc2R_eq : c2R = c1R + d1R := by dsimp only [c1R, c2R, d1R]; exact_mod_cast hc2_eq
          have hER0 : 0 ≤ ER := Nat.cast_nonneg (E v)
          have hM1_ge_c1 : c1 ≤ M₁ + E v := by
            have : b ≤ M₁ := by dsimp only [M₁, r]; nlinarith only [hb7, hq15]
            omega
          have hpb_R : M₁R + ER - c1R ≤ ((puncture D V v b).card : ℝ) := by
            have h1R : ((M₁ + E v - c1 : ℕ) : ℝ) ≤ ((puncture D V v b).card : ℝ) := by
              exact_mod_cast hpb
            rw [Nat.cast_sub hM1_ge_c1, Nat.cast_add] at h1R
            dsimp only [M₁R, ER, c1R]; linarith
          have hpb2_R : eqR + ER - c2R ≤ ((puncture D V v b₂).card : ℝ) - M₂R := by
            dsimp only [M₂R, M₂, b₂, eqR, qR, ER, c2R, r, b]; linarith only [hpb2]
          have hER_hi : ER ≤ bR * rR + rR + bR := by
            rw [hqR_eq] at hpV_R
            nlinarith only [hpb_R, hpV_R, hM1R_eq, hc1R_le]
          set Zb : ℝ := bR * rR + c1R + 2 * d1R
          have hZb_pos : 0 < Zb := by
            have hd0 : 0 ≤ d1R := by rcases hd1R_cases with h | h <;> linarith
            dsimp only [Zb]; nlinarith only [hbR7, hrR_lo, hc1R_0, hd0]
          have hZb_hi : Zb ≤ bR * rR + 2 * bR + 2 := by
            have hd1 : d1R ≤ 1 := by rcases hd1R_cases with h | h <;> linarith
            dsimp only [Zb]; linarith
          have hZ₀_ge : Zb + ER ≤ Z₀ v := by
            rw [hZ₀_eq v hv]
            have hcfR : rR * (c1R + d1R) ≤
                ((puncture D V v b ∩ F_full).card : ℝ) + ((puncture D V v b ∩ R_sup).card : ℝ) := by
              have : ((r * c2 : ℕ) : ℝ) ≤
                  (((puncture D V v b ∩ F_full).card + (puncture D V v b ∩ R_sup).card : ℕ) : ℝ) := by
                exact_mod_cast hcf
              push_cast at this; rw [← hc2R_eq]; dsimp only [rR, c2R]; linarith
            have heps_mul : eps * (rR * (c1R + d1R)) = 2 * (c1R + d1R) := by
              rw [← mul_assoc, heps_r]
            have hcf_eps := mul_le_mul_of_nonneg_left hcfR heps_pos.le
            dsimp only [Zb]; rw [← hM1R_eq]; linarith only [hpb_R, heps_mul, hcf_eps]
          have hbase := odd_jslow_base_gt (eqR := eqR) hbR7 hrR_lo hc1R_0 hc1R_le hd1R_cases
          have hex := odd_excess_gain_ge hbR7 hrR_lo hZb_pos hZb_hi hER0 hER_hi
          have hls := hlog_split hZb_pos hER0 hZ₀_ge
          have hψv : ψ v = 1 := by dsimp only [ψ, coneTiltWeight]; rw [ite_eq_right hvF]
          have heq1 : eqR = η * qR := rfl
          dsimp only [g, L₀]; simp only [hvJf, hvJs, ↓reduceIte, add_zero]
          rw [hψv, Real.log_one, sub_zero]
          dsimp only [Zb] at hex hls
          change -1 + η * qR + (3 : ℝ) / 2 * ER < _
          linarith only [hpb2_R, hc2R_eq, hbase, hex, hls, heq1]
        · -- Case 4: `v ∉ F_full ∪ J_fast ∪ J_slow` (standard non-fan)
          obtain ⟨c1, c2, hc1_le, hc12, hc2_le, hcf, hpb, hpb2⟩ :=
            prof.hnonfan v hv hvF hvJf hvJs
          set d1 := c2 - c1
          have hd1_cases : d1 = 0 ∨ d1 = 1 := by dsimp only [d1]; omega
          have hc2_eq : c2 = c1 + d1 := by dsimp only [d1]; omega
          set c1R : ℝ := (c1 : ℝ)
          set c2R : ℝ := (c2 : ℝ)
          set d1R : ℝ := (d1 : ℝ)
          set ER : ℝ := (E v : ℝ)
          have hc1R_0 : 0 ≤ c1R := Nat.cast_nonneg c1
          have hc1R_le : c1R ≤ bR - 1 := by
            have h1 : (c1 : ℝ) ≤ ((b - 1 : ℕ) : ℝ) := by exact_mod_cast hc1_le
            rw [Nat.cast_sub (by omega : 1 ≤ b)] at h1
            dsimp only [bR, c1R]; push_cast at h1 ⊢; linarith
          have hd1R_cases : d1R = 0 ∨ d1R = 1 := by
            rcases hd1_cases with h | h
            · left; dsimp only [d1R]; exact_mod_cast h
            · right; dsimp only [d1R]; exact_mod_cast h
          have hc2R_eq : c2R = c1R + d1R := by dsimp only [c1R, c2R, d1R]; exact_mod_cast hc2_eq
          have hER0 : 0 ≤ ER := Nat.cast_nonneg (E v)
          have hM1_ge_c1 : c1 ≤ M₁ + E v := by
            have : b ≤ M₁ := by dsimp only [M₁, r]; nlinarith only [hb7, hq15]
            omega
          have hpb_R : M₁R + ER - c1R ≤ ((puncture D V v b).card : ℝ) := by
            have h1R : ((M₁ + E v - c1 : ℕ) : ℝ) ≤ ((puncture D V v b).card : ℝ) := by
              exact_mod_cast hpb
            rw [Nat.cast_sub hM1_ge_c1, Nat.cast_add] at h1R
            dsimp only [M₁R, ER, c1R]; linarith
          have hM2_ge_c2 : c2 ≤ M₂ + E v := by
            have : b + 1 ≤ M₂ := by dsimp only [M₂, b₂, r]; nlinarith only [hb7, hq15]
            omega
          have hpb2_R : ER - c2R ≤ ((puncture D V v b₂).card : ℝ) - M₂R := by
            have h1R : ((M₂ + E v - c2 : ℕ) : ℝ) ≤ ((puncture D V v b₂).card : ℝ) := by
              exact_mod_cast hpb2
            rw [Nat.cast_sub hM2_ge_c2, Nat.cast_add] at h1R
            dsimp only [M₂R, ER, c2R]; linarith
          have hER_hi : ER ≤ bR * rR + rR + bR := by
            rw [hqR_eq] at hpV_R
            nlinarith only [hpb_R, hpV_R, hM1R_eq, hc1R_le]
          set Zb : ℝ := bR * rR + c1R + 2 * d1R
          have hZb_pos : 0 < Zb := by
            have hd0 : 0 ≤ d1R := by rcases hd1R_cases with h | h <;> linarith
            dsimp only [Zb]; nlinarith only [hbR7, hrR_lo, hc1R_0, hd0]
          have hZb_hi : Zb ≤ bR * rR + 2 * bR + 2 := by
            have hd1 : d1R ≤ 1 := by rcases hd1R_cases with h | h <;> linarith
            dsimp only [Zb]; linarith
          have hZ₀_ge : Zb + ER ≤ Z₀ v := by
            rw [hZ₀_eq v hv]
            have hcfR : rR * (c1R + d1R) ≤
                ((puncture D V v b ∩ F_full).card : ℝ) + ((puncture D V v b ∩ R_sup).card : ℝ) := by
              have : ((r * c2 : ℕ) : ℝ) ≤
                  (((puncture D V v b ∩ F_full).card + (puncture D V v b ∩ R_sup).card : ℕ) : ℝ) := by
                exact_mod_cast hcf
              push_cast at this; rw [← hc2R_eq]; dsimp only [rR, c2R]; linarith
            have heps_mul : eps * (rR * (c1R + d1R)) = 2 * (c1R + d1R) := by
              rw [← mul_assoc, heps_r]
            have hcf_eps := mul_le_mul_of_nonneg_left hcfR heps_pos.le
            dsimp only [Zb]; rw [← hM1R_eq]; linarith only [hpb_R, heps_mul, hcf_eps]
          have hbase := odd_nonfan_base_gt hbR7 hrR_lo hc1R_0 hc1R_le hd1R_cases
          have hex := odd_excess_gain_ge hbR7 hrR_lo hZb_pos hZb_hi hER0 hER_hi
          have hls := hlog_split hZb_pos hER0 hZ₀_ge
          have hψv : ψ v = 1 := by dsimp only [ψ, coneTiltWeight]; rw [ite_eq_right hvF]
          dsimp only [g, L₀]; simp only [hvJf, hvJs, ↓reduceIte, add_zero]
          rw [hψv, Real.log_one, sub_zero]
          dsimp only [Zb] at hex hls
          change -1 + (3 : ℝ) / 2 * ER < _
          linarith only [hpb2_R, hc2R_eq, hbase, hex, hls]
  -- Integrate `g < L₀` against `μ` (`∃ v₀ ∈ V, 0 < μ v₀`) and discharge `R_sup` via `hLCTri`
  have hex_pos : ∃ v0 ∈ V, 0 < μ v0 := by
    by_contra! hall0
    have h0 : ∀ v ∈ V, μ v = 0 := fun v hv => le_antisymm (hall0 v hv) (hnn v hv)
    have := sum_eq_zero h0; linarith
  obtain ⟨v0, hv0V, hμ0⟩ := hex_pos
  have hsum_gt : ∑ v ∈ V, μ v * g v < ∑ v ∈ V, μ v * L₀ v :=
    sum_lt_sum (fun v hv => mul_le_mul_of_nonneg_left (hpt_gt v hv).le (hnn v hv))
      ⟨v0, hv0V, mul_lt_mul_of_pos_left (hpt_gt v0 hv0V) hμ0⟩
  have hsum_g : ∑ v ∈ V, μ v * g v =
      -1 + (2 * η * qR) * (∑ u ∈ J_fast, μ u) + (η * qR) * (∑ u ∈ J_slow, μ u) +
        (3 : ℝ) / 2 * (∑ v ∈ V, μ v * (E v : ℝ)) := by
    have h1 : ∀ v ∈ V, μ v * g v =
        μ v * (-1) + μ v * (if v ∈ J_fast then 2 * η * qR else 0) +
          μ v * (if v ∈ J_slow then η * qR else 0) +
          ((3 : ℝ) / 2) * (μ v * (E v : ℝ)) := fun v _ => by
      dsimp only [g]; ring
    rw [sum_congr rfl h1, sum_add_distrib, sum_add_distrib, sum_add_distrib,
        ← sum_mul, hsum, one_mul, sum_mul_ite_mem_delta prof.hJf_sub,
        sum_mul_ite_mem_delta prof.hJs_sub, ← mul_sum]
  have hlctri := prof.hLCTri μ hstat_all
  have hlctri_q : qR * (∑ w ∈ R_sup, μ w) ≤
      (2 * η * qR) * (∑ u ∈ J_fast, μ u) + (η * qR) * (∑ u ∈ J_slow, μ u) +
        (3 : ℝ) / 2 * (∑ v ∈ V, μ v * (E v : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_left hlctri hqR_pos.le
    have hrhs : qR * (2 * η * (∑ u ∈ J_fast, μ u) + η * (∑ u ∈ J_slow, μ u) +
        ((3 : ℝ) / 2 / qR) * (∑ v ∈ V, μ v * (E v : ℝ))) =
        (2 * η * qR) * (∑ u ∈ J_fast, μ u) + (η * qR) * (∑ u ∈ J_slow, μ u) +
          (3 : ℝ) / 2 * (∑ v ∈ V, μ v * (E v : ℝ)) := by
      field_simp [hqR_pos.ne']
    dsimp only [qR] at hmul hrhs ⊢
    linarith only [hmul, hrhs]
  have hR_nn : 0 ≤ ∑ w ∈ R_sup, μ w := sum_nonneg fun w hw => hnn w (prof.hR_sub hw)
  have h2b_le_q : (2 * bR) * (∑ w ∈ R_sup, μ w) ≤ qR * (∑ w ∈ R_sup, μ w) := by
    rw [hqR_eq]; nlinarith only [hR_nn]
  have hVcardR : (V.card : ℝ) ≤ ((q * r : ℕ) : ℝ) := by exact_mod_cast hVcard
  linarith only [hsum_gt, hsum_g, hlctri_q, h2b_le_q, hdecouple, hglobal, hVcardR]

/-- **Odd-`q` General-`Δ` Master Contradiction Theorem (`Odd q`, `15 ≤ q`, `3 ≤ Δ`, `4 * Δ ≤ q`):**
Derives `False` from `V.card ≤ q * (q + Δ)` and `HasConeProfileOdd`. -/
theorem tiltedBallWalkDelta_odd_contradiction {D : CH.Digraph}
    {V F_full R_sup J_fast J_slow : Finset ℕ} {q Δ : ℕ} {E : ℕ → ℕ} {η : ℝ}
    (hodd : Odd q) (hq15 : 15 ≤ q) (hΔ3 : 3 ≤ Δ) (hΔq : 4 * Δ ≤ q)
    (ne : V.Nonempty) (free : QFree D V q)
    (reg : ∀ v ∈ V, (outN D V v).card = q + Δ)
    (hcard : V.card ≤ q * (q + Δ))
    (prof : HasConeProfileOdd D V q Δ F_full R_sup J_fast J_slow E η) :
    False := by
  obtain ⟨k, hk⟩ := hodd
  have hmod : q % 2 = 1 := by omega
  have hlt := ballWalk_tilted_delta_odd hq15 hmod hΔ3 hΔq ne free reg prof
  omega

/-! ### 7. Master Even-`q` Linear-Cone Engine (`50 ≤ q`, `3 ≤ Δ ≤ q / 4`) -/

set_option maxHeartbeats 600000 in
/-- **Standalone Even-`q` (`s_R = 0`) Strict Expectation Theorem (`-1 < E_μ[L_ψ]`):**
When `R_sup = ∅`, combining the 1-bit tilt `ψ = 1 + (2 / r) · 1_{F_full}` with an abstract
Route 1B `GeomSeriesPotential` (`γ ≥ 436 / 1000`, `C_E ≤ 1`) proves `-1 < ∑ v ∈ V, μ v * L_ψ(v)`
for ALL even `q ≥ 50` and ALL `3 ≤ Δ ≤ q / 4`, with zero `V.card` upper bound needed! -/
theorem even_sR0_expect_gt_neg_one {D : CH.Digraph} {V F_full : Finset ℕ} {q Δ : ℕ}
    {E : ℕ → ℕ} {δb μ : ℕ → ℝ} {γ C_E : ℝ}
    (hq50 : 50 ≤ q) (heven : q % 2 = 0) (hΔ3 : 3 ≤ Δ) (hΔq : 4 * Δ ≤ q)
    (hF_sub : F_full ⊆ V)
    (hstat_all : IsTiltedStationary D V (q / 2) (coneTiltWeight (q + Δ) F_full) μ)
    (hgeom : GeomSeriesPotential D V q Δ F_full E δb γ C_E)
    (hnonfan : ∀ v ∈ V, v ∉ F_full →
      ∃ c : ℕ, c ≤ q / 2 - 1 ∧
        ((q + Δ : ℕ) : ℝ) * ((c : ℝ) + δb v) ≤ ((puncture D V v (q / 2) ∩ F_full).card : ℝ) ∧
        (q + Δ) * (q / 2) + E v - c ≤ (puncture D V v (q / 2)).card)
    (hfan : ∀ w ∈ V, w ∈ F_full →
      ∃ c : ℕ, c ≤ q / 2 - 1 ∧
        ((q / 2 : ℕ) : ℝ) + ((q + Δ : ℕ) : ℝ) * ((c : ℝ) + δb w) ≤
          ((puncture D V w (q / 2) ∩ F_full).card : ℝ) ∧
        (q + Δ) * (q / 2) + (q / 2 - 1) + E w - c ≤ (puncture D V w (q / 2)).card) :
    let ψ := coneTiltWeight (q + Δ) F_full
    let Z : ℕ → ℝ := fun v => ∑ u ∈ puncture D V v (q / 2), ψ u
    let M : ℝ := (((q + Δ) * (q / 2) : ℕ) : ℝ)
    let L : ℕ → ℝ := fun v =>
      (((puncture D V v (q / 2)).card : ℝ) - M) + M * (Real.log (Z v / M) - Real.log (ψ v))
    (-1 : ℝ) < ∑ v ∈ V, μ v * L v := by
  classical
  have ⟨hnn, hsum, _⟩ := hstat_all
  intro ψ Z M L
  set b := q / 2
  set r := q + Δ
  set Mℕ : ℕ := r * b
  have hM_cast : (Mℕ : ℝ) = M := rfl
  have hL_def : ∀ v, L v = (((puncture D V v b).card : ℝ) - M) +
      M * (Real.log (Z v / M) - Real.log (ψ v)) := fun _ => rfl
  have hb25 : 25 ≤ b := by dsimp only [b]; omega
  set bR : ℝ := (b : ℝ)
  set rR : ℝ := (r : ℝ)
  have hbR25 : (25 : ℝ) ≤ bR := by dsimp only [bR]; exact_mod_cast hb25
  have hrR_lo : 2 * bR + 3 ≤ rR := by
    have h1 : 2 * b + 3 ≤ r := by dsimp only [r]; omega
    dsimp only [bR, rR]; exact_mod_cast h1
  have hrR_hi : 2 * rR ≤ 5 * bR := by
    have h1 : 2 * r ≤ 5 * b := by dsimp only [r]; omega
    dsimp only [bR, rR]; exact_mod_cast h1
  have hrR_pos : (0 : ℝ) < rR := by linarith
  have hM_eq : M = bR * rR := by dsimp only [M, bR, rR, r, b]; push_cast; ring
  set eps : ℝ := 2 / rR
  have heps_pos : 0 < eps := div_pos (by norm_num) hrR_pos
  have heps_r : eps * rR = 2 := by dsimp only [eps]; field_simp [hrR_pos.ne']
  have hZ_eq : ∀ v ∈ V, Z v = ((puncture D V v b).card : ℝ) +
      eps * ((puncture D V v b ∩ F_full).card : ℝ) := fun v _ => by
    dsimp only [Z, ψ, eps, rR, r, b]; exact coneTilt_Z_eq
  let g : ℕ → ℝ := fun v =>
    (if v ∈ F_full then (-5 : ℝ) / 4 else (-1 : ℝ)) +
      (4 : ℝ) / 5 * δb v + (4 : ℝ) / 5 * (if 1 ≤ E v then (1 : ℝ) else 0)
  have hE_ind : ∀ v : ℕ, (4 : ℝ) / 5 * (if 1 ≤ E v then (1 : ℝ) else 0) ≤ (E v : ℝ) := by
    intro v; split_ifs with h1
    · have : (1 : ℝ) ≤ (E v : ℝ) := by exact_mod_cast h1
      linarith
    · rw [mul_zero]; exact Nat.cast_nonneg (E v)
  have hpt_core : ∀ v ∈ V, (v ∈ F_full → g v ≤ L v) ∧ (v ∉ F_full → g v < L v) := by
    intro v hv
    constructor
    · intro hvF
      obtain ⟨c, hc_le, hcf, hpb⟩ := hfan v hv hvF
      set cR : ℝ := (c : ℝ)
      set ER : ℝ := (E v : ℝ)
      have hcR_0 : 0 ≤ cR := Nat.cast_nonneg c
      have hcR_le : cR ≤ bR - 1 := by
        have h1 : (c : ℝ) ≤ ((b - 1 : ℕ) : ℝ) := by exact_mod_cast hc_le
        rw [Nat.cast_sub (by omega : 1 ≤ b)] at h1
        dsimp only [bR, cR]; push_cast at h1 ⊢; linarith
      have hER0 : 0 ≤ ER := Nat.cast_nonneg (E v)
      have hM_ge_c : c ≤ Mℕ + (b - 1) + E v := by
        have : b ≤ Mℕ := by dsimp only [Mℕ, r]; nlinarith only [hb25, hq50]
        omega
      have hpb_R : M + (bR - 1 - cR) + ER ≤ ((puncture D V v b).card : ℝ) := by
        have h1R : ((Mℕ + (b - 1) + E v - c : ℕ) : ℝ) ≤ ((puncture D V v b).card : ℝ) := by
          exact_mod_cast hpb
        rw [Nat.cast_sub hM_ge_c, Nat.cast_add, Nat.cast_add,
            Nat.cast_sub (by omega : 1 ≤ b), hM_cast] at h1R
        dsimp only [bR, cR, ER]; push_cast at h1R ⊢; linarith
      set Zw : ℝ := bR * rR + (bR - 1 - cR) + (2 / rR) * (bR + rR * (cR + δb v))
      have hZw_pos : 0 < Zw := by
        have h1 : 0 ≤ (2 / rR) * (bR + rR * (cR + δb v)) :=
          mul_nonneg (div_nonneg (by norm_num) hrR_pos.le)
            (add_nonneg (by linarith) (mul_nonneg hrR_pos.le (add_nonneg hcR_0 (hgeom.hδb0 v hv))))
        dsimp only [Zw]; nlinarith only [hbR25, hrR_lo, hcR_le, h1]
      have hZ_ge : Zw ≤ Z v := by
        rw [hZ_eq v hv]
        have hcfR : bR + rR * (cR + δb v) ≤ ((puncture D V v b ∩ F_full).card : ℝ) := hcf
        have hcf_eps := mul_le_mul_of_nonneg_left hcfR heps_pos.le
        dsimp only [Zw, eps] at hcf_eps ⊢
        rw [← hM_eq]; linarith only [hpb_R, hER0, hcf_eps]
      have hlog_mono : (bR * rR) * Real.log (Zw / (bR * rR)) ≤ M * Real.log (Z v / M) := by
        rw [hM_eq]
        exact mul_le_mul_of_nonneg_left
          (Real.log_le_log (div_pos hZw_pos (by positivity))
            (div_le_div_of_nonneg_right hZ_ge (by positivity)))
          (by positivity)
      have hbase := even_fan_base_gt hbR25 hrR_lo hrR_hi hcR_0 hcR_le
        (hgeom.hδb0 v hv) (hgeom.hδb1 v hv)
      have hbase' : 2 * δb v - 5 / 4 < (bR - 1 - cR) +
          (bR * rR) * Real.log (Zw / (bR * rR)) - (bR * rR) * Real.log (1 + 2 / rR) := by
        dsimp only at hbase
        rw [mul_sub] at hbase
        dsimp only [Zw]
        linarith only [hbase]
      have hψv : ψ v = 1 + 2 / rR := by dsimp only [ψ, coneTiltWeight, rR, r]; rw [ite_eq_left hvF]
      have hsub_term : M * Real.log (1 + 2 / rR) = (bR * rR) * Real.log (1 + 2 / rR) := by
        rw [hM_eq]
      have hL_exp : L v = (((puncture D V v b).card : ℝ) - M) +
          M * Real.log (Z v / M) - (bR * rR) * Real.log (1 + 2 / rR) := by
        rw [hL_def, hψv, mul_sub, hsub_term]; ring
      have hdb0 := hgeom.hδb0 v hv
      have hind : (4 : ℝ) / 5 * (if 1 ≤ E v then (1 : ℝ) else 0) ≤ ER := hE_ind v
      dsimp only [g]; simp only [hvF, ↓reduceIte]
      rw [hL_exp]
      linarith only [hpb_R, hbase', hlog_mono, hdb0, hind]
    · intro hvF
      obtain ⟨c, hc_le, hcf, hpb⟩ := hnonfan v hv hvF
      set cR : ℝ := (c : ℝ)
      set ER : ℝ := (E v : ℝ)
      have hcR_0 : 0 ≤ cR := Nat.cast_nonneg c
      have hcR_le : cR ≤ bR - 1 := by
        have h1 : (c : ℝ) ≤ ((b - 1 : ℕ) : ℝ) := by exact_mod_cast hc_le
        rw [Nat.cast_sub (by omega : 1 ≤ b)] at h1
        dsimp only [bR, cR]; push_cast at h1 ⊢; linarith
      have hER0 : 0 ≤ ER := Nat.cast_nonneg (E v)
      have hM_ge_c : c ≤ Mℕ + E v := by
        have : b ≤ Mℕ := by dsimp only [Mℕ, r]; nlinarith only [hb25, hq50]
        omega
      have hpb_R : M + ER - cR ≤ ((puncture D V v b).card : ℝ) := by
        have h1R : ((Mℕ + E v - c : ℕ) : ℝ) ≤ ((puncture D V v b).card : ℝ) := by
          exact_mod_cast hpb
        rw [Nat.cast_sub hM_ge_c, Nat.cast_add, hM_cast] at h1R
        dsimp only [ER, cR]; linarith
      set Zv : ℝ := bR * rR + cR + 2 * δb v
      have hZv_pos : 0 < Zv := by
        dsimp only [Zv]; nlinarith only [hbR25, hrR_lo, hcR_0, hgeom.hδb0 v hv]
      have hZ_ge : Zv ≤ Z v := by
        rw [hZ_eq v hv]
        have hcfR : rR * (cR + δb v) ≤ ((puncture D V v b ∩ F_full).card : ℝ) := hcf
        have heps_mul : eps * (rR * (cR + δb v)) = 2 * (cR + δb v) := by
          rw [← mul_assoc, heps_r]
        have hcf_eps := mul_le_mul_of_nonneg_left hcfR heps_pos.le
        dsimp only [Zv]; rw [← hM_eq]; linarith only [hpb_R, hER0, heps_mul, hcf_eps]
      have hlog_mono : (bR * rR) * Real.log (Zv / (bR * rR)) ≤ M * Real.log (Z v / M) := by
        rw [hM_eq]
        exact mul_le_mul_of_nonneg_left
          (Real.log_le_log (div_pos hZv_pos (by positivity))
            (div_le_div_of_nonneg_right hZ_ge (by positivity)))
          (by positivity)
      have hbase := even_nonfan_base_gt hbR25 hrR_lo hcR_0 hcR_le
        (hgeom.hδb0 v hv) (hgeom.hδb1 v hv)
      have hψv : ψ v = 1 := by dsimp only [ψ, coneTiltWeight]; rw [ite_eq_right hvF]
      have hdb0 := hgeom.hδb0 v hv
      have hind : (4 : ℝ) / 5 * (if 1 ≤ E v then (1 : ℝ) else 0) ≤ ER := hE_ind v
      dsimp only [g]; simp only [hvF, ↓reduceIte]
      rw [hL_def, hψv, Real.log_one, sub_zero]
      dsimp only [Zv] at hlog_mono
      linarith only [hpb_R, hbase, hlog_mono, hdb0, hind]
  have hpt_le : ∀ v ∈ V, g v ≤ L v := fun v hv => by
    by_cases hvf : v ∈ F_full
    · exact (hpt_core v hv).1 hvf
    · exact ((hpt_core v hv).2 hvf).le
  have hsum_g : ∑ v ∈ V, μ v * g v =
      -1 - (1 : ℝ) / 4 * (∑ w ∈ F_full, μ w) +
        (4 : ℝ) / 5 * (∑ v ∈ V, μ v * δb v) +
        (4 : ℝ) / 5 * (∑ v ∈ V, μ v * (if 1 ≤ E v then (1 : ℝ) else 0)) := by
    have h1 : ∀ v ∈ V, μ v * g v =
        μ v * (-1) + μ v * (if v ∈ F_full then (-1 : ℝ) / 4 else 0) +
          ((4 : ℝ) / 5) * (μ v * δb v) +
          ((4 : ℝ) / 5) * (μ v * (if 1 ≤ E v then (1 : ℝ) else 0)) := fun v _ => by
      dsimp only [g]; split_ifs <;> ring
    rw [sum_congr rfl h1, sum_add_distrib, sum_add_distrib, sum_add_distrib,
        ← sum_mul, hsum, one_mul, sum_mul_ite_mem_delta hF_sub, ← mul_sum, ← mul_sum]
    ring
  have hcons := hgeom.hcons μ hstat_all
  have hind_nn : 0 ≤ ∑ v ∈ V, μ v * (if 1 ≤ E v then (1 : ℝ) else 0) :=
    sum_nonneg fun v hv => mul_nonneg (hnn v hv) (by split_ifs <;> norm_num)
  have hcons_le : γ * (∑ w ∈ F_full, μ w) ≤
      (∑ v ∈ V, μ v * δb v) + (∑ v ∈ V, μ v * (if 1 ≤ E v then (1 : ℝ) else 0)) := by
    have hce := mul_le_mul_of_nonneg_right hgeom.hCE1 hind_nn
    linarith only [hcons, hce]
  have hsum_g_ge : -1 + ((4 : ℝ) / 5 * γ - 1 / 4) * (∑ w ∈ F_full, μ w) ≤
      ∑ v ∈ V, μ v * g v := by
    have hdist : ((4 : ℝ) / 5 * γ - 1 / 4) * (∑ w ∈ F_full, μ w) =
        (4 : ℝ) / 5 * (γ * (∑ w ∈ F_full, μ w)) - (1 : ℝ) / 4 * (∑ w ∈ F_full, μ w) := by ring
    linarith only [hsum_g, hcons_le, hdist]
  have hμF_nn : 0 ≤ ∑ w ∈ F_full, μ w := sum_nonneg fun w hw => hnn w (hF_sub hw)
  have hcoeff_pos : (0 : ℝ) < (4 : ℝ) / 5 * γ - 1 / 4 := by linarith only [hgeom.hγ]
  by_cases hμF0 : ∑ w ∈ F_full, μ w = 0
  · have hμ_zero_F : ∀ w ∈ F_full, μ w = 0 := fun w hw =>
      (sum_eq_zero_iff_of_nonneg (fun u hu => hnn u (hF_sub hu))).mp hμF0 w hw
    have hex_nf : ∃ v0 ∈ V, v0 ∉ F_full ∧ 0 < μ v0 := by
      by_contra! hall
      have h0 : ∀ v ∈ V, μ v = 0 := fun v hv => by
        by_cases hvf : v ∈ F_full
        · exact hμ_zero_F v hvf
        · exact le_antisymm (hall v hv hvf) (hnn v hv)
      have := sum_eq_zero h0; linarith
    obtain ⟨v0, hv0V, hv0_nf, hμ0⟩ := hex_nf
    have hlt : ∑ v ∈ V, μ v * g v < ∑ v ∈ V, μ v * L v :=
      sum_lt_sum (fun v hv => mul_le_mul_of_nonneg_left (hpt_le v hv) (hnn v hv))
        ⟨v0, hv0V, mul_lt_mul_of_pos_left ((hpt_core v0 hv0V).2 hv0_nf) hμ0⟩
    rw [hμF0, mul_zero, add_zero] at hsum_g_ge
    linarith only [hsum_g_ge, hlt]
  · have hμF_pos : 0 < ∑ w ∈ F_full, μ w := lt_of_le_of_ne hμF_nn (Ne.symm hμF0)
    have hle : ∑ v ∈ V, μ v * g v ≤ ∑ v ∈ V, μ v * L v :=
      sum_le_sum fun v hv => mul_le_mul_of_nonneg_left (hpt_le v hv) (hnn v hv)
    nlinarith only [hcoeff_pos, hμF_pos, hsum_g_ge, hle]

set_option maxHeartbeats 900000 in
/-- **General-`Δ` 1-Bit Tilted Ball-Walk Master Theorem (Even `q ≥ 50`, `3 ≤ Δ ≤ q / 4`):**
Under `HasConeProfileEven` (combining 1-bit `ψ = 1 + (2 / r) · 1_{F_full}`, Route 1B
`GeomSeriesPotential` with `γ ≥ 436 / 1000`, and global `LC-Tri`), proves `q * (q + Δ) < V.card`. -/
theorem ballWalk_tilted_delta_even {D : CH.Digraph}
    {V F_full R_sup J_fast J_slow : Finset ℕ} {q Δ : ℕ} {E : ℕ → ℕ}
    {δb : ℕ → ℝ} {η γ C_E : ℝ}
    (hq50 : 50 ≤ q) (heven : q % 2 = 0) (hΔ3 : 3 ≤ Δ) (hΔq : 4 * Δ ≤ q)
    (ne : V.Nonempty) (free : QFree D V q)
    (reg : ∀ v ∈ V, (outN D V v).card = q + Δ)
    (prof : HasConeProfileEven D V q Δ F_full R_sup J_fast J_slow E δb η γ C_E) :
    q * (q + Δ) < V.card := by
  classical
  by_contra hnot
  have hVcard : V.card ≤ q * (q + Δ) := by omega
  set b := q / 2
  set r := q + Δ
  set Mℕ : ℕ := r * b
  have hb25 : 25 ≤ b := by dsimp only [b]; omega
  have hq_eq : q = 2 * b := by dsimp only [b]; omega
  have hr_pos : 0 < r := by dsimp only [r]; omega
  have hb_pos : 0 < b := by omega
  have hMsum : Mℕ + Mℕ = q * r := by
    dsimp only [Mℕ]; rw [← Nat.mul_add, show b + b = q by omega, Nat.mul_comm]
  have hppos : ∀ v ∈ V, 0 < (puncture D V v b).card := by
    intro v hv
    have h1 : r ≤ (puncture D V v 1).card := by
      rw [puncture_card, Icc_self, sum_singleton, bfs_one_eq_outN free (by omega) hv, reg v hv]
    have h2 : (puncture D V v 1).card ≤ (puncture D V v b).card :=
      card_le_card (puncture_mono (by omega))
    omega
  have hp_lt_V : ∀ v ∈ V, (puncture D V v b).card < V.card := by
    intro v hv
    have hsub : insert v (puncture D V v b) ⊆ V :=
      insert_subset hv (fun _ hx => puncture_sub hv hx)
    have hc := card_le_card hsub
    rw [card_insert_of_notMem root_not_mem_puncture] at hc
    omega
  set bR : ℝ := (b : ℝ)
  set qR : ℝ := (q : ℝ)
  set rR : ℝ := (r : ℝ)
  set M : ℝ := (Mℕ : ℝ)
  have hbR25 : (25 : ℝ) ≤ bR := by dsimp only [bR]; exact_mod_cast hb25
  have hqR_eq : qR = 2 * bR := by dsimp only [qR, bR]; exact_mod_cast hq_eq
  have hqR_pos : (0 : ℝ) < qR := by linarith
  have hrR_lo : 2 * bR + 3 ≤ rR := by
    have h1 : 2 * b + 3 ≤ r := by dsimp only [r]; omega
    dsimp only [bR, rR]; exact_mod_cast h1
  have hrR_hi : 2 * rR ≤ 5 * bR := by
    have h1 : 2 * r ≤ 5 * b := by dsimp only [r]; omega
    dsimp only [bR, rR]; exact_mod_cast h1
  have hrR_pos : (0 : ℝ) < rR := by linarith
  have hM_eq : M = bR * rR := by dsimp only [M, Mℕ, bR, rR]; push_cast; ring
  have hM_pos : 0 < M := by rw [hM_eq]; positivity
  set eps : ℝ := 2 / rR
  have heps_pos : 0 < eps := div_pos (by norm_num) hrR_pos
  have heps_r : eps * rR = 2 := by dsimp only [eps]; field_simp [hrR_pos.ne']
  set ψ := coneTiltWeight r F_full
  have hψpos : ∀ w ∈ V, 0 < ψ w := fun w _ => coneTiltWeight_pos w
  obtain ⟨μ, hstat_all⟩ := exists_tilted_stationary (D := D) (V := V) (b₁ := b) (ψ := ψ)
    ne hppos hψpos
  have ⟨hnn, hsum, _⟩ := hstat_all
  let Z : ℕ → ℝ := fun v => ∑ u ∈ puncture D V v b, ψ u
  let Z₀ : ℕ → ℝ := fun v => Z v + eps * ((puncture D V v b ∩ R_sup).card : ℝ)
  let L : ℕ → ℝ := fun v =>
    (((puncture D V v b).card : ℝ) - M) + M * (Real.log (Z v / M) - Real.log (ψ v))
  let L₀ : ℕ → ℝ := fun v =>
    (((puncture D V v b).card : ℝ) - M) + M * (Real.log (Z₀ v / M) - Real.log (ψ v))
  have hZ₀_eq : ∀ v ∈ V, Z₀ v = ((puncture D V v b).card : ℝ) +
      eps * (((puncture D V v b ∩ F_full).card : ℝ) +
        ((puncture D V v b ∩ R_sup).card : ℝ)) := by
    intro v _; dsimp only [Z₀, Z, ψ, eps, rR]; rw [coneTilt_Z_eq]; ring
  have hglobal : ∑ v ∈ V, μ v * L v ≤ ((V.card : ℝ) - 1) - ((q * r : ℕ) : ℝ) :=
    tilted_global_avg_le_general free (by omega : b + b = q)
      hppos hψpos hstat_all hM_pos (by dsimp only [M]; exact_mod_cast hMsum)
  have hdecouple : ∑ v ∈ V, μ v * L₀ v ≤
      ∑ v ∈ V, μ v * L v + qR * (∑ w ∈ R_sup, μ w) := by
    have hdec := tilted_Rsup_decouple_expect hr_pos hb_pos prof.hR_sub hppos hstat_all
    have hdiff_L : ∀ v ∈ V, μ v * L₀ v - μ v * L v =
        μ v * (M * Real.log (Z₀ v / M)) - μ v * (M * Real.log (Z v / M)) := by
      intro v _; dsimp only [L₀, L]; ring
    have hsum_diff : ∑ v ∈ V, μ v * L₀ v - ∑ v ∈ V, μ v * L v =
        ∑ v ∈ V, μ v * (M * Real.log (Z₀ v / M)) -
          ∑ v ∈ V, μ v * (M * Real.log (Z v / M)) := by
      rw [← sum_sub_distrib, ← sum_sub_distrib]
      exact sum_congr rfl hdiff_L
    dsimp only at hdec
    dsimp only [Z₀, Z, ψ, M, Mℕ, eps, rR] at hsum_diff
    rw [hqR_eq]; dsimp only [bR]
    linarith only [hdec, hsum_diff]
  have hlog_split : ∀ {Zb ER Zv : ℝ}, 0 < Zb → 0 ≤ ER → Zb + ER ≤ Zv →
      (bR * rR) * Real.log (Zb / (bR * rR)) + (bR * rR) * Real.log ((Zb + ER) / Zb) ≤
        M * Real.log (Zv / M) := by
    intro Zb ER Zv hZb hER hle
    rw [hM_eq]
    have hbr_pos : 0 < bR * rR := by positivity
    have hZbE : 0 < Zb + ER := by linarith
    have hprod : (Zb / (bR * rR)) * ((Zb + ER) / Zb) = (Zb + ER) / (bR * rR) := by
      field_simp [hZb.ne', hbr_pos.ne']
    rw [← mul_add, ← Real.log_mul (div_pos hZb hbr_pos).ne' (div_pos hZbE hZb).ne', hprod]
    exact mul_le_mul_of_nonneg_left
      (Real.log_le_log (div_pos hZbE hbr_pos) (div_le_div_of_nonneg_right hle hbr_pos.le))
      hbr_pos.le
  -- Pointwise minorant `g v`: `g v ≤ L₀ v` everywhere, STRICT `g v < L₀ v` on `V \ F_full`!
  let g : ℕ → ℝ := fun v =>
    (if v ∈ F_full then (-5 : ℝ) / 4 else (-1 : ℝ)) + (4 : ℝ) / 5 * δb v +
      (if v ∈ J_fast then 2 * η * qR else 0) +
      (if v ∈ J_slow then η * qR else 0) + (8 : ℝ) / 5 * (E v : ℝ)
  have hpt_core : ∀ v ∈ V, (v ∈ F_full → g v ≤ L₀ v) ∧ (v ∉ F_full → g v < L₀ v) := by
    intro v hv
    have hpV_R : ((puncture D V v b).card : ℝ) ≤ qR * rR := by
      have h1 : (puncture D V v b).card ≤ q * r := le_trans (hp_lt_V v hv).le hVcard
      dsimp only [qR, rR]; exact_mod_cast h1
    constructor
    · intro hvF
      obtain ⟨c, hc_le, hcf, hpb⟩ := prof.hfan v hv hvF
      have hvJf : v ∉ J_fast := fun h => disjoint_left.mp prof.hJf_disj_F h hvF
      have hvJs : v ∉ J_slow := fun h => disjoint_left.mp prof.hJs_disj_F h hvF
      set cR : ℝ := (c : ℝ)
      set ER : ℝ := (E v : ℝ)
      have hcR_0 : 0 ≤ cR := Nat.cast_nonneg c
      have hcR_le : cR ≤ bR - 1 := by
        have h1 : (c : ℝ) ≤ ((b - 1 : ℕ) : ℝ) := by exact_mod_cast hc_le
        rw [Nat.cast_sub (by omega : 1 ≤ b)] at h1
        dsimp only [bR, cR]; push_cast at h1 ⊢; linarith
      have hER0 : 0 ≤ ER := Nat.cast_nonneg (E v)
      have hM_ge_c : c ≤ Mℕ + (b - 1) + E v := by
        have : b ≤ Mℕ := by dsimp only [Mℕ, r]; nlinarith only [hb25, hq50]
        omega
      have hpb_R : M + (bR - 1 - cR) + ER ≤ ((puncture D V v b).card : ℝ) := by
        have h1R : ((Mℕ + (b - 1) + E v - c : ℕ) : ℝ) ≤ ((puncture D V v b).card : ℝ) := by
          exact_mod_cast hpb
        rw [Nat.cast_sub hM_ge_c, Nat.cast_add, Nat.cast_add,
            Nat.cast_sub (by omega : 1 ≤ b)] at h1R
        dsimp only [M, bR, cR, ER]; push_cast at h1R ⊢; linarith
      have hER_hi : ER ≤ bR * rR + rR + bR := by
        rw [hqR_eq] at hpV_R
        nlinarith only [hpb_R, hpV_R, hM_eq, hcR_le, hrR_pos, hbR25]
      set Zb : ℝ := bR * rR + (bR - 1 - cR) + (2 / rR) * (bR + rR * (cR + δb v))
      have hZb_eq : Zb = bR * rR + (bR - 1 + cR + 2 * δb v) + 2 * bR / rR := by
        dsimp only [Zb]; field_simp [hrR_pos.ne']; ring
      have hZb_pos : 0 < Zb := by
        rw [hZb_eq]
        have hdiv0 : 0 ≤ 2 * bR / rR := div_nonneg (by linarith) hrR_pos.le
        have hdb0 := prof.hgeom.hδb0 v hv
        nlinarith only [hbR25, hrR_lo, hcR_0, hdb0, hdiv0]
      have hZb_hi : Zb ≤ bR * rR + 2 * bR + 2 := by
        rw [hZb_eq]
        have hdiv1 : 2 * bR / rR ≤ 1 := by rw [div_le_one hrR_pos]; linarith
        have hdb1 := prof.hgeom.hδb1 v hv
        linarith
      have hZ₀_ge : Zb + ER ≤ Z₀ v := by
        rw [hZ₀_eq v hv]
        have hcfR : bR + rR * (cR + δb v) ≤
            ((puncture D V v b ∩ F_full).card : ℝ) + ((puncture D V v b ∩ R_sup).card : ℝ) := hcf
        have hcf_eps := mul_le_mul_of_nonneg_left hcfR heps_pos.le
        dsimp only [Zb, eps] at hcf_eps ⊢
        rw [← hM_eq]; linarith only [hpb_R, hcf_eps]
      have hbase := even_fan_base_gt hbR25 hrR_lo hrR_hi hcR_0 hcR_le
        (prof.hgeom.hδb0 v hv) (prof.hgeom.hδb1 v hv)
      have hbase' : 2 * δb v - 5 / 4 < (bR - 1 - cR) +
          (bR * rR) * Real.log (Zb / (bR * rR)) - (bR * rR) * Real.log (1 + 2 / rR) := by
        dsimp only at hbase
        rw [mul_sub] at hbase
        dsimp only [Zb]
        linarith only [hbase]
      have hex := even_excess_gain_ge hbR25 hrR_lo hrR_hi hZb_pos hZb_hi hER0 hER_hi
      have hls := hlog_split hZb_pos hER0 hZ₀_ge
      have hψv : ψ v = 1 + 2 / rR := by dsimp only [ψ, coneTiltWeight, rR]; rw [ite_eq_left hvF]
      have hsub_term : M * Real.log (1 + 2 / rR) = (bR * rR) * Real.log (1 + 2 / rR) := by
        rw [hM_eq]
      have hL₀_exp : L₀ v = (((puncture D V v b).card : ℝ) - M) +
          M * Real.log (Z₀ v / M) - (bR * rR) * Real.log (1 + 2 / rR) := by
        dsimp only [L₀]; rw [hψv, mul_sub, hsub_term]; ring
      have hdb0 := prof.hgeom.hδb0 v hv
      dsimp only [g]; simp only [hvF, hvJf, hvJs, ↓reduceIte, add_zero]
      rw [hL₀_exp]
      change (-5 : ℝ) / 4 + (4 : ℝ) / 5 * δb v + (8 : ℝ) / 5 * ER ≤ _
      linarith only [hpb_R, hbase', hex, hls, hdb0]
    · intro hvF
      by_cases hvJf : v ∈ J_fast
      · obtain ⟨c, hc_le, hcf, hpb⟩ := prof.hJfast v hv hvJf
        have hvJs : v ∉ J_slow := fun h => disjoint_left.mp prof.hJf_disj_Js hvJf h
        set cR : ℝ := (c : ℝ)
        set ER : ℝ := (E v : ℝ)
        set eqR : ℝ := η * qR
        have hcR_0 : 0 ≤ cR := Nat.cast_nonneg c
        have hcR_le : cR ≤ bR - 1 := by
          have h1 : (c : ℝ) ≤ ((b - 1 : ℕ) : ℝ) := by exact_mod_cast hc_le
          rw [Nat.cast_sub (by omega : 1 ≤ b)] at h1
          dsimp only [bR, cR]; push_cast at h1 ⊢; linarith
        have hER0 : 0 ≤ ER := Nat.cast_nonneg (E v)
        have heq0 : 0 ≤ eqR := mul_nonneg prof.hη_pos.le hqR_pos.le
        have heq_le : eqR ≤ bR := by dsimp only [eqR]; rw [hqR_eq]; nlinarith only [prof.hη_le, hbR25]
        have hpb_R : M + eqR + ER - cR ≤ ((puncture D V v b).card : ℝ) := by
          dsimp only [M, Mℕ, eqR, qR, ER, cR, r, b]; exact hpb
        have hER_hi : ER ≤ bR * rR + rR + bR := by
          rw [hqR_eq] at hpV_R
          nlinarith only [hpb_R, hpV_R, hM_eq, hcR_le, heq0, hrR_pos]
        set Zb : ℝ := bR * rR + cR + 2 * δb v + eqR
        have hZb_pos : 0 < Zb := by
          have hdb0 := prof.hgeom.hδb0 v hv
          dsimp only [Zb]; nlinarith only [hbR25, hrR_lo, hcR_0, hdb0, heq0]
        have hZb_hi : Zb ≤ bR * rR + 2 * bR + 2 := by
          have hdb1 := prof.hgeom.hδb1 v hv
          dsimp only [Zb]; linarith
        have hZ₀_ge : Zb + ER ≤ Z₀ v := by
          rw [hZ₀_eq v hv]
          have hcfR : rR * (cR + δb v) ≤
              ((puncture D V v b ∩ F_full).card : ℝ) + ((puncture D V v b ∩ R_sup).card : ℝ) := hcf
          have heps_mul : eps * (rR * (cR + δb v)) = 2 * (cR + δb v) := by
            rw [← mul_assoc, heps_r]
          have hcf_eps := mul_le_mul_of_nonneg_left hcfR heps_pos.le
          dsimp only [Zb]; rw [← hM_eq]; linarith only [hpb_R, heps_mul, hcf_eps]
        have hbase := even_jfast_base_gt hbR25 hrR_lo hcR_0 hcR_le
          (prof.hgeom.hδb0 v hv) (prof.hgeom.hδb1 v hv) heq0 heq_le
        have hex := even_excess_gain_ge hbR25 hrR_lo hrR_hi hZb_pos hZb_hi hER0 hER_hi
        have hls := hlog_split hZb_pos hER0 hZ₀_ge
        have hψv : ψ v = 1 := by dsimp only [ψ, coneTiltWeight]; rw [ite_eq_right hvF]
        have heq2 : 2 * eqR = 2 * η * qR := by dsimp only [eqR]; ring
        dsimp only [g, L₀]; simp only [hvF, hvJf, hvJs, ↓reduceIte, add_zero]
        rw [hψv, Real.log_one, sub_zero]
        dsimp only [Zb] at hex hls
        change (-1 : ℝ) + (4 : ℝ) / 5 * δb v + 2 * η * qR + (8 : ℝ) / 5 * ER < _
        linarith only [hpb_R, hbase, hex, hls, heq2]
      · by_cases hvJs : v ∈ J_slow
        · obtain ⟨c, hc_le, hcf, hpb⟩ := prof.hJslow v hv hvJs
          set cR : ℝ := (c : ℝ)
          set ER : ℝ := (E v : ℝ)
          set eqR : ℝ := (η / 2) * qR
          have hcR_0 : 0 ≤ cR := Nat.cast_nonneg c
          have hcR_le : cR ≤ bR - 1 := by
            have h1 : (c : ℝ) ≤ ((b - 1 : ℕ) : ℝ) := by exact_mod_cast hc_le
            rw [Nat.cast_sub (by omega : 1 ≤ b)] at h1
            dsimp only [bR, cR]; push_cast at h1 ⊢; linarith
          have hER0 : 0 ≤ ER := Nat.cast_nonneg (E v)
          have heq0 : 0 ≤ eqR := by dsimp only [eqR]; nlinarith only [prof.hη_pos, hqR_pos]
          have heq_le : eqR ≤ bR := by dsimp only [eqR]; rw [hqR_eq]; nlinarith only [prof.hη_le, hbR25]
          have hpb_R : M + eqR + ER - cR ≤ ((puncture D V v b).card : ℝ) := by
            dsimp only [M, Mℕ, eqR, qR, ER, cR, r, b]; exact hpb
          have hER_hi : ER ≤ bR * rR + rR + bR := by
            rw [hqR_eq] at hpV_R
            nlinarith only [hpb_R, hpV_R, hM_eq, hcR_le, heq0, hrR_pos]
          set Zb : ℝ := bR * rR + cR + 2 * δb v + eqR
          have hZb_pos : 0 < Zb := by
            have hdb0 := prof.hgeom.hδb0 v hv
            dsimp only [Zb]; nlinarith only [hbR25, hrR_lo, hcR_0, hdb0, heq0]
          have hZb_hi : Zb ≤ bR * rR + 2 * bR + 2 := by
            have hdb1 := prof.hgeom.hδb1 v hv
            dsimp only [Zb]; linarith
          have hZ₀_ge : Zb + ER ≤ Z₀ v := by
            rw [hZ₀_eq v hv]
            have hcfR : rR * (cR + δb v) ≤
                ((puncture D V v b ∩ F_full).card : ℝ) + ((puncture D V v b ∩ R_sup).card : ℝ) := hcf
            have heps_mul : eps * (rR * (cR + δb v)) = 2 * (cR + δb v) := by
              rw [← mul_assoc, heps_r]
            have hcf_eps := mul_le_mul_of_nonneg_left hcfR heps_pos.le
            dsimp only [Zb]; rw [← hM_eq]; linarith only [hpb_R, heps_mul, hcf_eps]
          have hbase := even_jfast_base_gt hbR25 hrR_lo hcR_0 hcR_le
            (prof.hgeom.hδb0 v hv) (prof.hgeom.hδb1 v hv) heq0 heq_le
          have hex := even_excess_gain_ge hbR25 hrR_lo hrR_hi hZb_pos hZb_hi hER0 hER_hi
          have hls := hlog_split hZb_pos hER0 hZ₀_ge
          have hψv : ψ v = 1 := by dsimp only [ψ, coneTiltWeight]; rw [ite_eq_right hvF]
          have heq2 : 2 * eqR = η * qR := by dsimp only [eqR]; ring
          dsimp only [g, L₀]; simp only [hvF, hvJf, hvJs, ↓reduceIte, add_zero]
          rw [hψv, Real.log_one, sub_zero]
          dsimp only [Zb] at hex hls
          change (-1 : ℝ) + (4 : ℝ) / 5 * δb v + η * qR + (8 : ℝ) / 5 * ER < _
          linarith only [hpb_R, hbase, hex, hls, heq2]
        · obtain ⟨c, hc_le, hcf, hpb⟩ := prof.hnonfan v hv hvF hvJf hvJs
          set cR : ℝ := (c : ℝ)
          set ER : ℝ := (E v : ℝ)
          have hcR_0 : 0 ≤ cR := Nat.cast_nonneg c
          have hcR_le : cR ≤ bR - 1 := by
            have h1 : (c : ℝ) ≤ ((b - 1 : ℕ) : ℝ) := by exact_mod_cast hc_le
            rw [Nat.cast_sub (by omega : 1 ≤ b)] at h1
            dsimp only [bR, cR]; push_cast at h1 ⊢; linarith
          have hER0 : 0 ≤ ER := Nat.cast_nonneg (E v)
          have hM_ge_c : c ≤ Mℕ + E v := by
            have : b ≤ Mℕ := by dsimp only [Mℕ, r]; nlinarith only [hb25, hq50]
            omega
          have hpb_R : M + ER - cR ≤ ((puncture D V v b).card : ℝ) := by
            have h1R : ((Mℕ + E v - c : ℕ) : ℝ) ≤ ((puncture D V v b).card : ℝ) := by
              exact_mod_cast hpb
            rw [Nat.cast_sub hM_ge_c, Nat.cast_add] at h1R
            dsimp only [M, ER, cR]; linarith
          have hER_hi : ER ≤ bR * rR + rR + bR := by
            rw [hqR_eq] at hpV_R
            nlinarith only [hpb_R, hpV_R, hM_eq, hcR_le, hrR_pos]
          set Zb : ℝ := bR * rR + cR + 2 * δb v
          have hZb_pos : 0 < Zb := by
            have hdb0 := prof.hgeom.hδb0 v hv
            dsimp only [Zb]; nlinarith only [hbR25, hrR_lo, hcR_0, hdb0]
          have hZb_hi : Zb ≤ bR * rR + 2 * bR + 2 := by
            have hdb1 := prof.hgeom.hδb1 v hv
            dsimp only [Zb]; linarith
          have hZ₀_ge : Zb + ER ≤ Z₀ v := by
            rw [hZ₀_eq v hv]
            have hcfR : rR * (cR + δb v) ≤
                ((puncture D V v b ∩ F_full).card : ℝ) + ((puncture D V v b ∩ R_sup).card : ℝ) := hcf
            have heps_mul : eps * (rR * (cR + δb v)) = 2 * (cR + δb v) := by
              rw [← mul_assoc, heps_r]
            have hcf_eps := mul_le_mul_of_nonneg_left hcfR heps_pos.le
            dsimp only [Zb]; rw [← hM_eq]; linarith only [hpb_R, heps_mul, hcf_eps]
          have hbase := even_nonfan_base_gt hbR25 hrR_lo hcR_0 hcR_le
            (prof.hgeom.hδb0 v hv) (prof.hgeom.hδb1 v hv)
          have hex := even_excess_gain_ge hbR25 hrR_lo hrR_hi hZb_pos hZb_hi hER0 hER_hi
          have hls := hlog_split hZb_pos hER0 hZ₀_ge
          have hψv : ψ v = 1 := by dsimp only [ψ, coneTiltWeight]; rw [ite_eq_right hvF]
          have hdb0 := prof.hgeom.hδb0 v hv
          dsimp only [g, L₀]; simp only [hvF, hvJf, hvJs, ↓reduceIte, add_zero]
          rw [hψv, Real.log_one, sub_zero]
          dsimp only [Zb] at hex hls
          change (-1 : ℝ) + (4 : ℝ) / 5 * δb v + (8 : ℝ) / 5 * ER < _
          linarith only [hpb_R, hbase, hex, hls, hdb0]
  have hpt_le : ∀ v ∈ V, g v ≤ L₀ v := fun v hv => by
    by_cases hvf : v ∈ F_full
    · exact (hpt_core v hv).1 hvf
    · exact ((hpt_core v hv).2 hvf).le
  -- Split `(8 / 5) * E v` cleanly into `(4 / 5) * 1_{1 ≤ E v}` (Route 1B) + `(4 / 5) * E v` (`LC-Tri`)
  have hE_split : ∀ v : ℕ,
      (4 : ℝ) / 5 * (if 1 ≤ E v then (1 : ℝ) else 0) + (4 : ℝ) / 5 * (E v : ℝ) ≤
        (8 : ℝ) / 5 * (E v : ℝ) := by
    intro v; split_ifs with h1
    · have : (1 : ℝ) ≤ (E v : ℝ) := by exact_mod_cast h1
      linarith
    · have : (0 : ℝ) ≤ (E v : ℝ) := Nat.cast_nonneg (E v)
      linarith
  have hsum_g : ∑ v ∈ V, μ v * g v =
      -1 - (1 : ℝ) / 4 * (∑ w ∈ F_full, μ w) + (4 : ℝ) / 5 * (∑ v ∈ V, μ v * δb v) +
        (2 * η * qR) * (∑ u ∈ J_fast, μ u) + (η * qR) * (∑ u ∈ J_slow, μ u) +
        (8 : ℝ) / 5 * (∑ v ∈ V, μ v * (E v : ℝ)) := by
    have h1 : ∀ v ∈ V, μ v * g v =
        μ v * (-1) + μ v * (if v ∈ F_full then (-1 : ℝ) / 4 else 0) +
          ((4 : ℝ) / 5) * (μ v * δb v) +
          μ v * (if v ∈ J_fast then 2 * η * qR else 0) +
          μ v * (if v ∈ J_slow then η * qR else 0) +
          ((8 : ℝ) / 5) * (μ v * (E v : ℝ)) := fun v _ => by
      dsimp only [g]; split_ifs <;> ring
    rw [sum_congr rfl h1, sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_add_distrib,
        sum_add_distrib, ← sum_mul, hsum, one_mul, sum_mul_ite_mem_delta prof.hF_sub,
        ← mul_sum, sum_mul_ite_mem_delta prof.hJf_sub, sum_mul_ite_mem_delta prof.hJs_sub,
        ← mul_sum]
    ring
  have hE_sum_split :
      (4 : ℝ) / 5 * (∑ v ∈ V, μ v * (if 1 ≤ E v then (1 : ℝ) else 0)) +
        (4 : ℝ) / 5 * (∑ v ∈ V, μ v * (E v : ℝ)) ≤
      (8 : ℝ) / 5 * (∑ v ∈ V, μ v * (E v : ℝ)) := by
    rw [← mul_add, ← sum_add_distrib]
    have h1 : ∑ v ∈ V, μ v * ((4 : ℝ) / 5 * (if 1 ≤ E v then (1 : ℝ) else 0) +
        (4 : ℝ) / 5 * (E v : ℝ)) ≤
        ∑ v ∈ V, μ v * ((8 : ℝ) / 5 * (E v : ℝ)) :=
      sum_le_sum fun v hv => mul_le_mul_of_nonneg_left (hE_split v) (hnn v hv)
    have hlhs : ∑ v ∈ V, μ v * ((4 : ℝ) / 5 * (if 1 ≤ E v then (1 : ℝ) else 0) +
        (4 : ℝ) / 5 * (E v : ℝ)) =
        (4 : ℝ) / 5 * ∑ v ∈ V, (μ v * (if 1 ≤ E v then (1 : ℝ) else 0) + μ v * (E v : ℝ)) := by
      rw [mul_sum]; exact sum_congr rfl fun v _ => by ring
    have hrhs : ∑ v ∈ V, μ v * ((8 : ℝ) / 5 * (E v : ℝ)) =
        (8 : ℝ) / 5 * ∑ v ∈ V, μ v * (E v : ℝ) := by
      rw [mul_sum]; exact sum_congr rfl fun v _ => by ring
    linarith only [h1, hlhs, hrhs]
  -- Apply `GeomSeriesPotential` and `LC-Tri`
  have hcons := prof.hgeom.hcons μ hstat_all
  have hind_nn : 0 ≤ ∑ v ∈ V, μ v * (if 1 ≤ E v then (1 : ℝ) else 0) :=
    sum_nonneg fun v hv => mul_nonneg (hnn v hv) (by split_ifs <;> norm_num)
  have hcons_le : γ * (∑ w ∈ F_full, μ w) ≤
      (∑ v ∈ V, μ v * δb v) + (∑ v ∈ V, μ v * (if 1 ≤ E v then (1 : ℝ) else 0)) := by
    have hce := mul_le_mul_of_nonneg_right prof.hgeom.hCE1 hind_nn
    linarith only [hcons, hce]
  have hlctri := prof.hLCTri μ hstat_all
  have hlctri_q : qR * (∑ w ∈ R_sup, μ w) ≤
      (2 * η * qR) * (∑ u ∈ J_fast, μ u) + (η * qR) * (∑ u ∈ J_slow, μ u) +
        (4 : ℝ) / 5 * (∑ v ∈ V, μ v * (E v : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_left hlctri hqR_pos.le
    have hrhs : qR * (2 * η * (∑ u ∈ J_fast, μ u) + η * (∑ u ∈ J_slow, μ u) +
        ((4 : ℝ) / 5 / qR) * (∑ v ∈ V, μ v * (E v : ℝ))) =
        (2 * η * qR) * (∑ u ∈ J_fast, μ u) + (η * qR) * (∑ u ∈ J_slow, μ u) +
          (4 : ℝ) / 5 * (∑ v ∈ V, μ v * (E v : ℝ)) := by
      field_simp [hqR_pos.ne']
    dsimp only [qR] at hmul hrhs ⊢
    linarith only [hmul, hrhs]
  have hsum_g_ge :
      -1 + ((4 : ℝ) / 5 * γ - 1 / 4) * (∑ w ∈ F_full, μ w) + qR * (∑ w ∈ R_sup, μ w) ≤
        ∑ v ∈ V, μ v * g v := by
    have hdist : ((4 : ℝ) / 5 * γ - 1 / 4) * (∑ w ∈ F_full, μ w) =
        (4 : ℝ) / 5 * (γ * (∑ w ∈ F_full, μ w)) - (1 : ℝ) / 4 * (∑ w ∈ F_full, μ w) := by ring
    linarith only [hsum_g, hE_sum_split, hcons_le, hlctri_q, hdist]
  -- Conclude strict `-1 + qR * μ(R_sup) < ∑ μ v * L₀ v` by splitting on `μ(F_full) = 0` vs `> 0`
  have hμF_nn : 0 ≤ ∑ w ∈ F_full, μ w := sum_nonneg fun w hw => hnn w (prof.hF_sub hw)
  have hcoeff_pos : (0 : ℝ) < (4 : ℝ) / 5 * γ - 1 / 4 := by linarith only [prof.hgeom.hγ]
  have hstrict_L₀ : -1 + qR * (∑ w ∈ R_sup, μ w) < ∑ v ∈ V, μ v * L₀ v := by
    by_cases hμF0 : ∑ w ∈ F_full, μ w = 0
    · have hμ_zero_F : ∀ w ∈ F_full, μ w = 0 := fun w hw =>
        (sum_eq_zero_iff_of_nonneg (fun u hu => hnn u (prof.hF_sub hu))).mp hμF0 w hw
      have hex_nf : ∃ v0 ∈ V, v0 ∉ F_full ∧ 0 < μ v0 := by
        by_contra! hall
        have h0 : ∀ v ∈ V, μ v = 0 := fun v hv => by
          by_cases hvf : v ∈ F_full
          · exact hμ_zero_F v hvf
          · exact le_antisymm (hall v hv hvf) (hnn v hv)
        have := sum_eq_zero h0; linarith
      obtain ⟨v0, hv0V, hv0_nf, hμ0⟩ := hex_nf
      have hlt : ∑ v ∈ V, μ v * g v < ∑ v ∈ V, μ v * L₀ v :=
        sum_lt_sum (fun v hv => mul_le_mul_of_nonneg_left (hpt_le v hv) (hnn v hv))
          ⟨v0, hv0V, mul_lt_mul_of_pos_left ((hpt_core v0 hv0V).2 hv0_nf) hμ0⟩
      rw [hμF0, mul_zero, add_zero] at hsum_g_ge
      linarith only [hsum_g_ge, hlt]
    · have hμF_pos : 0 < ∑ w ∈ F_full, μ w := lt_of_le_of_ne hμF_nn (Ne.symm hμF0)
      have hle : ∑ v ∈ V, μ v * g v ≤ ∑ v ∈ V, μ v * L₀ v :=
        sum_le_sum fun v hv => mul_le_mul_of_nonneg_left (hpt_le v hv) (hnn v hv)
      nlinarith only [hcoeff_pos, hμF_pos, hsum_g_ge, hle]
  have hVcardR : (V.card : ℝ) ≤ ((q * r : ℕ) : ℝ) := by exact_mod_cast hVcard
  linarith only [hstrict_L₀, hdecouple, hglobal, hVcardR]

/-- **Even-`q` General-`Δ` Master Contradiction Theorem (`Even q`, `50 ≤ q`, `3 ≤ Δ`, `4 * Δ ≤ q`):**
Derives `False` from `V.card ≤ q * (q + Δ)` and `HasConeProfileEven`. -/
theorem tiltedBallWalkDelta_even_contradiction {D : CH.Digraph}
    {V F_full R_sup J_fast J_slow : Finset ℕ} {q Δ : ℕ} {E : ℕ → ℕ}
    {δb : ℕ → ℝ} {η γ C_E : ℝ}
    (heven : Even q) (hq50 : 50 ≤ q) (hΔ3 : 3 ≤ Δ) (hΔq : 4 * Δ ≤ q)
    (ne : V.Nonempty) (free : QFree D V q)
    (reg : ∀ v ∈ V, (outN D V v).card = q + Δ)
    (hcard : V.card ≤ q * (q + Δ))
    (prof : HasConeProfileEven D V q Δ F_full R_sup J_fast J_slow E δb η γ C_E) :
    False := by
  obtain ⟨k, hk⟩ := heven
  have hmod : q % 2 = 0 := by omega
  have hlt := ballWalk_tilted_delta_even hq50 hmod hΔ3 hΔq ne free reg prof
  omega

end LeanCH.Subdiagonal

/-- info: 'LeanCH.Subdiagonal.ballWalk_tilted_delta_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.ballWalk_tilted_delta_odd
/-- info: 'LeanCH.Subdiagonal.tiltedBallWalkDelta_odd_contradiction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.tiltedBallWalkDelta_odd_contradiction
/-- info: 'LeanCH.Subdiagonal.even_sR0_expect_gt_neg_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.even_sR0_expect_gt_neg_one
/-- info: 'LeanCH.Subdiagonal.ballWalk_tilted_delta_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.ballWalk_tilted_delta_even
/-- info: 'LeanCH.Subdiagonal.tiltedBallWalkDelta_even_contradiction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.tiltedBallWalkDelta_even_contradiction
