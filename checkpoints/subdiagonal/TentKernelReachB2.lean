import checkpoints.subdiagonal.TentKernelRedist

/-!
# Tent kernel at reach `b + 2`: bare layer floor, slack profiles, donor gap
(`checkpoints/subdiagonal/TentKernelReachB2.lean`)

Mathlib-only (through `TentKernelRedist`).

Ball and fan data are assumed clean out to radius `b + 1`; at radius `b + 2` only the bare layer
floor is used: `P (b + 2) ≥ P (b + 1) + (r - 1)` at a non-fan vertex and `P (b + 2) ≥ P (b + 1) + r`
at a fan vertex. No fan information about layer `b + 1` enters.

1. `tent_donor_budget`, `tent_donor_gap_le`: the largest donation `g = (SZ - SU - c₀) / SZ` that
   leaves the donor a scaled margin `c₀`, and the monotone-ratio bound on `ε - g`.
2. Odd `q = 2a + 3` (`b = a + 1`): uniform weights on walk radii `(a, a + 1)`, exclusion radii
   `(a + 3, a + 2)`. `tent_odd_b2_no_host_redist`, margins with slack
   `tent_odd_b2_margin_nonfan`, `tent_odd_b2_margin_fan` (scaled by `2`, clean value `≥ 1`),
   `tent_odd_b2_donor_gap`, `tent_odd_b2_slack_no_small_host`.
3. Even `q = 2a + 4` (`b = a + 2`): uniform weights on walk radii `(a, a + 1, a + 2)`, exclusion
   radii `(a + 4, a + 3, a + 2)`. `tent_even_b2_no_host_redist`, `tent_even_b2_margin_nonfan`,
   `tent_even_b2_margin_fan` (scaled by `3`, clean value `≥ 2`), `tent_even_b2_donor_gap`,
   `tent_even_b2_slack_no_small_host`.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace LeanCH.Subdiagonal

open Finset

/-! ### 1. Donor gap (purely algebraic) -/

/-- With `g = (SZ - SU - c₀) / SZ` the donor's own criterion holds with slack exactly `c₀`:
`SU + SZ * g = SZ - c₀`. -/
theorem tent_donor_budget {SZ SU c₀ : ℝ} (hSZ : 0 < SZ) :
    SU + SZ * ((SZ - SU - c₀) / SZ) = SZ - c₀ := by
  rw [mul_div_cancel₀ _ hSZ.ne']
  ring

/-- **Monotone-ratio donor gap.** `ε - g = ε - 1 + (SU + c₀) / SZ` decreases in `SZ` and
increases in `SU`, so lower and upper bounds `Zlo ≤ SZ`, `SU ≤ Uhi` give
`ε - g ≤ ε - (Zlo - Uhi - c₀) / Zlo`. -/
theorem tent_donor_gap_le {ε SZ SU c₀ Zlo Uhi : ℝ}
    (hZlo : 0 < Zlo) (hZ : Zlo ≤ SZ) (hU : SU ≤ Uhi) (hnn : 0 ≤ Uhi + c₀) :
    ε - (SZ - SU - c₀) / SZ ≤ ε - (Zlo - Uhi - c₀) / Zlo := by
  have hSZ : 0 < SZ := lt_of_lt_of_le hZlo hZ
  have h1 : (SU + c₀) / SZ ≤ (Uhi + c₀) / SZ :=
    div_le_div_of_nonneg_right (by linarith only [hU]) hSZ.le
  have h2 : (Uhi + c₀) / SZ ≤ (Uhi + c₀) / Zlo := div_le_div_of_nonneg_left hnn hZlo hZ
  have e1 : (SZ - SU - c₀) / SZ = 1 - (SU + c₀) / SZ := by
    rw [sub_sub, sub_div, div_self hSZ.ne']
  have e2 : (Zlo - Uhi - c₀) / Zlo = 1 - (Uhi + c₀) / Zlo := by
    rw [sub_sub, sub_div, div_self hZlo.ne']
  rw [e1, e2]
  linarith only [h1, h2]

theorem tent_half_sum (f : ℕ → ℝ) :
    ∑ i ∈ range 2, (1 / 2 : ℝ) * f i = 1 / 2 * f 0 + 1 / 2 * f 1 := by
  rw [sum_range_succ, sum_range_one]

theorem tent_third_sum (f : ℕ → ℝ) :
    ∑ i ∈ range 3, (1 / 3 : ℝ) * f i = 1 / 3 * f 0 + 1 / 3 * f 1 + 1 / 3 * f 2 := by
  rw [sum_range_succ, sum_range_succ, sum_range_one]

/-! ### 2. Odd `q = 2a + 3`: walk radii `(a, a + 1)`, exclusion radii `(a + 3, a + 2)` -/

/-- **Odd reach-`(b + 2)` kernel with redistribution** (`b = a + 1`). Scaled by `2`. -/
theorem tent_odd_b2_no_host_redist {V : Finset ℕ} {Pk : ℕ → ℕ → Finset ℕ} {q a : ℕ}
    {ψ g : ℕ → ℝ}
    (hq : q = 2 * a + 3)
    (hsub : ∀ k, ∀ v ∈ V, Pk k v ⊆ V)
    (hpack : ∀ j k, j + k ≤ q → ∀ w ∈ V,
      ((V.filter fun v => w ∈ Pk j v).card : ℝ) + ((Pk k w).card : ℝ) + 1 ≤ (V.card : ℝ))
    (hex : ∀ K : ℕ → ℕ → ℝ, (∀ v ∈ V, ∀ w ∈ V, 0 ≤ K v w) → (∀ v ∈ V, ∑ w ∈ V, K v w = 1) →
      ∃ μ : ℕ → ℝ, (∀ v ∈ V, 0 ≤ μ v) ∧ (∑ v ∈ V, μ v = 1) ∧
        (∀ w ∈ V, μ w = ∑ v ∈ V, μ v * K v w))
    (hψ : ∀ w ∈ V, 0 < ψ w)
    (hZ : ∀ v ∈ V, 0 < ∑ u ∈ Pk a v, ψ u + ∑ u ∈ Pk (a + 1) v, ψ u)
    (hmargin : ∀ v ∈ V,
      ψ v * (2 * ((V.card : ℝ) - 1) - ((Pk (a + 2) v).card : ℝ) -
          ((Pk (a + 3) v).card : ℝ)) +
        (∑ u ∈ Pk a v, ψ u + ∑ u ∈ Pk (a + 1) v, ψ u) * g v <
      ∑ u ∈ Pk a v, ψ u * (1 + g u) + ∑ u ∈ Pk (a + 1) v, ψ u * (1 + g u)) : False := by
  have hZeq : ∀ (φ : ℕ → ℝ) (v : ℕ),
      tentZ (range 2) (fun _ => (1 / 2 : ℝ)) (fun i v => Pk (a + i) v) φ v =
        1 / 2 * ∑ u ∈ Pk a v, φ u + 1 / 2 * ∑ u ∈ Pk (a + 1) v, φ u := fun φ v => by
    unfold tentZ
    exact tent_half_sum (fun i => ∑ u ∈ Pk (a + i) v, φ u)
  have hEeq : ∀ v : ℕ, ∑ i ∈ range 2, (1 / 2 : ℝ) *
        ((if i = 0 then Pk (a + 3) v else Pk (a + 2) v).card : ℝ) =
      1 / 2 * ((Pk (a + 3) v).card : ℝ) + 1 / 2 * ((Pk (a + 2) v).card : ℝ) := fun v => by
    rw [tent_half_sum]; simp
  refine tent_no_host_redist (V := V) (I := range 2) (lam := fun _ => (1 / 2 : ℝ))
    (B := fun i v => Pk (a + i) v) (E := fun i v => if i = 0 then Pk (a + 3) v else Pk (a + 2) v)
    (ψ := ψ) (g := g) (fun _ _ => by norm_num) ?_ (fun i _ v hv => hsub (a + i) v hv) ?_
    hex hψ ?_ ?_
  · simp only [sum_const, card_range, nsmul_eq_mul]; norm_num
  · intro i hi w hw
    have hi' := mem_range.mp hi
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · simpa using hpack a (a + 3) (by omega) w hw
    · simpa using hpack (a + 1) (a + 2) (by omega) w hw
  · intro v hv
    rw [hZeq]
    linarith only [hZ v hv]
  · intro v hv
    have hmar := hmargin v hv
    rw [tent_sum_one_add, tent_sum_one_add] at hmar
    rw [hEeq, hZeq ψ v, hZeq (fun u => ψ u * g u) v]
    linarith only [hmar]

/-- **Odd reach-`(b + 2)` margin with slack, non-fan vertex.** Clean value (`e = s = 0`): `≥ 1`.
`hfloor` is the bare layer floor at radius `a + 3 = b + 2`. -/
theorem tent_odd_b2_margin_nonfan {a : ℕ} {r ε : ℝ} {P F D e s : ℕ → ℝ}
    (hε0 : 0 ≤ ε) (hεr : ε * (r - 1) = 2)
    (hP : ∀ k, a ≤ k → k ≤ a + 2 → r * (k : ℝ) - D k + e k ≤ P k)
    (hfloor : P (a + 2) + (r - 1) + e (a + 3) ≤ P (a + 3))
    (hF : ∀ k, a ≤ k → k ≤ a + 1 → (r - 1) * D (k + 1) - s k ≤ F k)
    (hD : D a ≤ D (a + 1)) :
    1 + (e a + e (a + 1) + 2 * e (a + 2) + e (a + 3)) - ε * (s a + s (a + 1)) ≤
      (P a + ε * F a) + (P (a + 1) + ε * F (a + 1)) + P (a + 2) + P (a + 3)
        - 2 * ((2 * (a : ℝ) + 3) * r - 1) := by
  have hp0 := hP a le_rfl (by omega)
  have hp1 := hP (a + 1) (by omega) (by omega)
  have hp2 := hP (a + 2) (by omega) le_rfl
  have hf0 := mul_le_mul_of_nonneg_left (hF a le_rfl (by omega)) hε0
  have hf1 := mul_le_mul_of_nonneg_left (hF (a + 1) (by omega) le_rfl) hε0
  have he0 : ε * ((r - 1) * D (a + 1)) = 2 * D (a + 1) := by rw [← mul_assoc, hεr]
  have he1 : ε * ((r - 1) * D (a + 1 + 1)) = 2 * D (a + 1 + 1) := by rw [← mul_assoc, hεr]
  have e2 : a + 1 + 1 = a + 2 := rfl
  rw [e2] at hf1 he1
  push_cast at hp1 hp2
  linarith only [hp0, hp1, hp2, hfloor, hf0, hf1, he0, he1, hD]

/-- **Odd reach-`(b + 2)` margin with slack, fan vertex.** Clean value `≥ 1`. -/
theorem tent_odd_b2_margin_fan {a : ℕ} {r ε : ℝ} {P F D e s : ℕ → ℝ}
    (hε0 : 0 ≤ ε) (hεr : ε * (r - 1) = 2)
    (hP : ∀ k, a ≤ k → k ≤ a + 2 → r * (k : ℝ) + ((k : ℝ) - 1) - D k + e k ≤ P k)
    (hfloor : P (a + 2) + r + e (a + 3) ≤ P (a + 3))
    (hF : ∀ k, a ≤ k → k ≤ a + 1 → (k : ℝ) + (r - 1) * D (k + 1) - s k ≤ F k)
    (hD : D a ≤ D (a + 1)) (hD2 : D (a + 2) ≤ (a : ℝ) + 2) :
    1 + (e a + e (a + 1)) + (1 + ε) * (2 * e (a + 2) + e (a + 3)) - ε * (s a + s (a + 1)) ≤
      (P a + ε * F a) + (P (a + 1) + ε * F (a + 1))
        - (1 + ε) * (2 * ((2 * (a : ℝ) + 3) * r - 1) - P (a + 2) - P (a + 3)) := by
  have hp0 := hP a le_rfl (by omega)
  have hp1 := hP (a + 1) (by omega) (by omega)
  have hp2 := hP (a + 2) (by omega) le_rfl
  have hf0 := mul_le_mul_of_nonneg_left (hF a le_rfl (by omega)) hε0
  have hf1 := mul_le_mul_of_nonneg_left (hF (a + 1) (by omega) le_rfl) hε0
  have he0 : ε * ((r - 1) * D (a + 1)) = 2 * D (a + 1) := by rw [← mul_assoc, hεr]
  have he1 : ε * ((r - 1) * D (a + 1 + 1)) = 2 * D (a + 1 + 1) := by rw [← mul_assoc, hεr]
  have e2 : a + 1 + 1 = a + 2 := rfl
  rw [e2] at hf1 he1
  push_cast at hp1 hp2 hf1
  have hεr' : ε * r = 2 + ε := by linarith only [hεr]
  have h1ε : 0 ≤ 1 + ε := by linarith only [hε0]
  have key : (r * (a : ℝ) + ((a : ℝ) - 1) - D a + e a + ε * (a : ℝ) + 2 * D (a + 1)) +
        (r * ((a : ℝ) + 1) + (a : ℝ) - D (a + 1) + e (a + 1) + ε * ((a : ℝ) + 1) +
          2 * D (a + 2)) -
        (1 + ε) * (2 * ((2 * (a : ℝ) + 3) * r - 1) -
          (r * ((a : ℝ) + 2) + ((a : ℝ) + 1) - D (a + 2) + e (a + 2)) -
          (r * ((a : ℝ) + 2) + ((a : ℝ) + 1) - D (a + 2) + e (a + 2) + r + e (a + 3))) =
      1 + (D (a + 1) - D a) + 2 * ε * ((a : ℝ) + 2 - D (a + 2)) + (e a + e (a + 1)) +
        (1 + ε) * (2 * e (a + 2) + e (a + 3)) := by
    linear_combination (-2 * (a : ℝ) - 1) * hεr'
  have hmono := mul_le_mul_of_nonneg_left
    (show 2 * ((2 * (a : ℝ) + 3) * r - 1) - P (a + 2) - P (a + 3) ≤
      2 * ((2 * (a : ℝ) + 3) * r - 1) -
        (r * ((a : ℝ) + 2) + ((a : ℝ) + 1) - D (a + 2) + e (a + 2)) -
        (r * ((a : ℝ) + 2) + ((a : ℝ) + 1) - D (a + 2) + e (a + 2) + r + e (a + 3)) by
      linarith only [hp2, hfloor]) h1ε
  have hεnn : 0 ≤ 2 * ε * ((a : ℝ) + 2 - D (a + 2)) :=
    mul_nonneg (mul_nonneg zero_le_two hε0) (by linarith only [hD2])
  linarith only [hp0, hp1, hf0, hf1, he0, he1, key, hmono, hεnn, hD]

/-- **Donor gap for the odd reach-`(b + 2)` kernel.** Non-fan donor with `Z_a + Z_{a+1} ≥ Zlo`,
`P (a + 2) ≥ p₂`, and only the bare floor at radius `a + 3`. -/
theorem tent_odd_b2_donor_gap {a : ℕ} {ε r n Z0 Z1 P2 P3 p₂ Zlo c₀ : ℝ}
    (hn : n ≤ (2 * (a : ℝ) + 3) * r) (hZlo : 0 < Zlo) (hZ : Zlo ≤ Z0 + Z1)
    (hp2 : p₂ ≤ P2) (hfloor : P2 + (r - 1) ≤ P3)
    (hnn : 0 ≤ 2 * ((2 * (a : ℝ) + 3) * r - 1) - 2 * p₂ - (r - 1) + c₀) :
    ε - ((Z0 + Z1) - (2 * (n - 1) - P2 - P3) - c₀) / (Z0 + Z1) ≤
      ε - (Zlo - (2 * ((2 * (a : ℝ) + 3) * r - 1) - 2 * p₂ - (r - 1)) - c₀) / Zlo :=
  tent_donor_gap_le hZlo hZ (by linarith only [hn, hp2, hfloor]) hnn

/-- Odd reach-`(b + 2)` non-fan slack profile at `v` (`q = 2a + 3`). Clean data on radii
`a, a + 1, a + 2`, bare floor at `a + 3`, excess `e`, missing tilt `s`, redistribution `g`. -/
def TentOddB2NonfanSlack (Pk : ℕ → ℕ → Finset ℕ) (F : Finset ℕ) (a : ℕ) (r : ℝ) (g : ℕ → ℝ)
    (v : ℕ) : Prop :=
  ∃ D e s : ℕ → ℝ,
    (∀ k, a ≤ k → k ≤ a + 2 → r * (k : ℝ) - D k + e k ≤ ((Pk k v).card : ℝ)) ∧
    ((Pk (a + 2) v).card : ℝ) + (r - 1) + e (a + 3) ≤ ((Pk (a + 3) v).card : ℝ) ∧
    (∀ k, a ≤ k → k ≤ a + 1 → (r - 1) * D (k + 1) - s k ≤ ((Pk k v ∩ F).card : ℝ)) ∧
    D a ≤ D (a + 1) ∧
    2 / (r - 1) * (s a + s (a + 1)) +
        (∑ u ∈ Pk a v, tentTilt r F u + ∑ u ∈ Pk (a + 1) v, tentTilt r F u) * g v <
      1 + (e a + e (a + 1) + 2 * e (a + 2) + e (a + 3)) +
        (∑ u ∈ Pk a v, tentTilt r F u * g u + ∑ u ∈ Pk (a + 1) v, tentTilt r F u * g u)

/-- Odd reach-`(b + 2)` fan slack profile at `v`. -/
def TentOddB2FanSlack (Pk : ℕ → ℕ → Finset ℕ) (F : Finset ℕ) (a : ℕ) (r : ℝ) (g : ℕ → ℝ)
    (v : ℕ) : Prop :=
  ∃ D e s : ℕ → ℝ,
    (∀ k, a ≤ k → k ≤ a + 2 →
      r * (k : ℝ) + ((k : ℝ) - 1) - D k + e k ≤ ((Pk k v).card : ℝ)) ∧
    ((Pk (a + 2) v).card : ℝ) + r + e (a + 3) ≤ ((Pk (a + 3) v).card : ℝ) ∧
    (∀ k, a ≤ k → k ≤ a + 1 →
      (k : ℝ) + (r - 1) * D (k + 1) - s k ≤ ((Pk k v ∩ F).card : ℝ)) ∧
    D a ≤ D (a + 1) ∧ D (a + 2) ≤ (a : ℝ) + 2 ∧
    2 / (r - 1) * (s a + s (a + 1)) +
        (∑ u ∈ Pk a v, tentTilt r F u + ∑ u ∈ Pk (a + 1) v, tentTilt r F u) * g v <
      1 + (e a + e (a + 1)) + (1 + 2 / (r - 1)) * (2 * e (a + 2) + e (a + 3)) +
        (∑ u ∈ Pk a v, tentTilt r F u * g u + ∑ u ∈ Pk (a + 1) v, tentTilt r F u * g u)

/-- **Odd `q = 2a + 3` at reach `b + 2`: slack profiles exclude a small host.** -/
theorem tent_odd_b2_slack_no_small_host {V F : Finset ℕ} {Pk : ℕ → ℕ → Finset ℕ} {q a : ℕ}
    {r : ℝ} {g : ℕ → ℝ}
    (hq : q = 2 * a + 3) (hr : 1 < r) (hV : (V.card : ℝ) ≤ (q : ℝ) * r)
    (hsub : ∀ k, ∀ v ∈ V, Pk k v ⊆ V)
    (hpack : ∀ j k, j + k ≤ q → ∀ w ∈ V,
      ((V.filter fun v => w ∈ Pk j v).card : ℝ) + ((Pk k w).card : ℝ) + 1 ≤ (V.card : ℝ))
    (hex : ∀ K : ℕ → ℕ → ℝ, (∀ v ∈ V, ∀ w ∈ V, 0 ≤ K v w) → (∀ v ∈ V, ∑ w ∈ V, K v w = 1) →
      ∃ μ : ℕ → ℝ, (∀ v ∈ V, 0 ≤ μ v) ∧ (∑ v ∈ V, μ v = 1) ∧
        (∀ w ∈ V, μ w = ∑ v ∈ V, μ v * K v w))
    (hZ : ∀ v ∈ V, 0 < ∑ u ∈ Pk a v, tentTilt r F u + ∑ u ∈ Pk (a + 1) v, tentTilt r F u)
    (hprof : ∀ v ∈ V,
      (v ∉ F ∧ TentOddB2NonfanSlack Pk F a r g v) ∨ (v ∈ F ∧ TentOddB2FanSlack Pk F a r g v)) :
    False := by
  have hr1 : 0 < r - 1 := by linarith only [hr]
  have hε0 : (0 : ℝ) ≤ 2 / (r - 1) := by positivity
  have hεr : 2 / (r - 1) * (r - 1) = 2 := by field_simp
  have hqR : (q : ℝ) = 2 * (a : ℝ) + 3 := by rw [hq]; push_cast; ring
  have hVn : 2 * (V.card : ℝ) ≤ 2 * ((2 * (a : ℝ) + 3) * r) := by
    rw [← hqR]; linarith only [hV]
  refine tent_odd_b2_no_host_redist (g := g) hq hsub hpack hex (fun w _ => tentTilt_pos hr w) hZ
    (fun v hv => ?_)
  rw [tent_sum_one_add, tent_sum_one_add]
  rcases hprof v hv with ⟨hvF, D, e, s, hP, hfloor, hF, hD, hbud⟩ |
    ⟨hvF, D, e, s, hP, hfloor, hF, hD, hD2, hbud⟩
  · have hψ : tentTilt r F v = 1 := by unfold tentTilt; rw [ite_eq_right hvF]
    have h := tent_odd_b2_margin_nonfan (P := fun k => ((Pk k v).card : ℝ))
      (F := fun k => ((Pk k v ∩ F).card : ℝ)) (D := D) (e := e) (s := s) hε0 hεr hP hfloor hF hD
    rw [tentTilt_sum, tentTilt_sum] at hbud ⊢
    rw [hψ, one_mul]
    linarith only [h, hbud, hVn]
  · have hψ : tentTilt r F v = 1 + 2 / (r - 1) := by unfold tentTilt; rw [ite_eq_left hvF]
    have h := tent_odd_b2_margin_fan (P := fun k => ((Pk k v).card : ℝ))
      (F := fun k => ((Pk k v ∩ F).card : ℝ)) (D := D) (e := e) (s := s) hε0 hεr hP hfloor hF
      hD hD2
    have h1ε : (0 : ℝ) ≤ 1 + 2 / (r - 1) := by linarith only [hε0]
    have hmono := mul_le_mul_of_nonneg_left
      (show 2 * ((V.card : ℝ) - 1) - ((Pk (a + 2) v).card : ℝ) - ((Pk (a + 3) v).card : ℝ) ≤
        2 * ((2 * (a : ℝ) + 3) * r - 1) - ((Pk (a + 2) v).card : ℝ) -
          ((Pk (a + 3) v).card : ℝ) by linarith only [hVn]) h1ε
    rw [tentTilt_sum, tentTilt_sum] at hbud ⊢
    rw [hψ]
    linarith only [h, hbud, hmono]

/-! ### 3. Even `q = 2a + 4`: walk radii `(a, a + 1, a + 2)`, exclusion `(a + 4, a + 3, a + 2)` -/

/-- **Even reach-`(b + 2)` kernel with redistribution** (`b = a + 2`). Scaled by `3`. -/
theorem tent_even_b2_no_host_redist {V : Finset ℕ} {Pk : ℕ → ℕ → Finset ℕ} {q a : ℕ}
    {ψ g : ℕ → ℝ}
    (hq : q = 2 * a + 4)
    (hsub : ∀ k, ∀ v ∈ V, Pk k v ⊆ V)
    (hpack : ∀ j k, j + k ≤ q → ∀ w ∈ V,
      ((V.filter fun v => w ∈ Pk j v).card : ℝ) + ((Pk k w).card : ℝ) + 1 ≤ (V.card : ℝ))
    (hex : ∀ K : ℕ → ℕ → ℝ, (∀ v ∈ V, ∀ w ∈ V, 0 ≤ K v w) → (∀ v ∈ V, ∑ w ∈ V, K v w = 1) →
      ∃ μ : ℕ → ℝ, (∀ v ∈ V, 0 ≤ μ v) ∧ (∑ v ∈ V, μ v = 1) ∧
        (∀ w ∈ V, μ w = ∑ v ∈ V, μ v * K v w))
    (hψ : ∀ w ∈ V, 0 < ψ w)
    (hZ : ∀ v ∈ V, 0 < ∑ u ∈ Pk a v, ψ u + ∑ u ∈ Pk (a + 1) v, ψ u + ∑ u ∈ Pk (a + 2) v, ψ u)
    (hmargin : ∀ v ∈ V,
      ψ v * (3 * ((V.card : ℝ) - 1) - ((Pk (a + 2) v).card : ℝ) - ((Pk (a + 3) v).card : ℝ) -
          ((Pk (a + 4) v).card : ℝ)) +
        (∑ u ∈ Pk a v, ψ u + ∑ u ∈ Pk (a + 1) v, ψ u + ∑ u ∈ Pk (a + 2) v, ψ u) * g v <
      ∑ u ∈ Pk a v, ψ u * (1 + g u) + ∑ u ∈ Pk (a + 1) v, ψ u * (1 + g u) +
        ∑ u ∈ Pk (a + 2) v, ψ u * (1 + g u)) : False := by
  have hZeq : ∀ (φ : ℕ → ℝ) (v : ℕ),
      tentZ (range 3) (fun _ => (1 / 3 : ℝ)) (fun i v => Pk (a + i) v) φ v =
        1 / 3 * ∑ u ∈ Pk a v, φ u + 1 / 3 * ∑ u ∈ Pk (a + 1) v, φ u +
          1 / 3 * ∑ u ∈ Pk (a + 2) v, φ u := fun φ v => by
    unfold tentZ
    exact tent_third_sum (fun i => ∑ u ∈ Pk (a + i) v, φ u)
  have hEeq : ∀ v : ℕ, ∑ i ∈ range 3, (1 / 3 : ℝ) *
        ((if i = 0 then Pk (a + 4) v else if i = 1 then Pk (a + 3) v else Pk (a + 2) v).card : ℝ) =
      1 / 3 * ((Pk (a + 4) v).card : ℝ) + 1 / 3 * ((Pk (a + 3) v).card : ℝ) +
        1 / 3 * ((Pk (a + 2) v).card : ℝ) := fun v => by
    rw [tent_third_sum]; simp
  refine tent_no_host_redist (V := V) (I := range 3) (lam := fun _ => (1 / 3 : ℝ))
    (B := fun i v => Pk (a + i) v)
    (E := fun i v => if i = 0 then Pk (a + 4) v else if i = 1 then Pk (a + 3) v else Pk (a + 2) v)
    (ψ := ψ) (g := g) (fun _ _ => by norm_num) ?_ (fun i _ v hv => hsub (a + i) v hv) ?_
    hex hψ ?_ ?_
  · simp only [sum_const, card_range, nsmul_eq_mul]; norm_num
  · intro i hi w hw
    have hi' := mem_range.mp hi
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    · simpa using hpack a (a + 4) (by omega) w hw
    · simpa using hpack (a + 1) (a + 3) (by omega) w hw
    · simpa using hpack (a + 2) (a + 2) (by omega) w hw
  · intro v hv
    rw [hZeq]
    linarith only [hZ v hv]
  · intro v hv
    have hmar := hmargin v hv
    rw [tent_sum_one_add, tent_sum_one_add, tent_sum_one_add] at hmar
    rw [hEeq, hZeq ψ v, hZeq (fun u => ψ u * g u) v]
    linarith only [hmar]

/-- **Even reach-`(b + 2)` margin with slack, non-fan vertex.** Clean value `≥ 2`.
`hfloor` is the bare layer floor at radius `a + 4 = b + 2`. -/
theorem tent_even_b2_margin_nonfan {a : ℕ} {r ε : ℝ} {P F D e s : ℕ → ℝ}
    (hε0 : 0 ≤ ε) (hεr : ε * (r - 1) = 2)
    (hP : ∀ k, a ≤ k → k ≤ a + 3 → r * (k : ℝ) - D k + e k ≤ P k)
    (hfloor : P (a + 3) + (r - 1) + e (a + 4) ≤ P (a + 4))
    (hF : ∀ k, a ≤ k → k ≤ a + 2 → (r - 1) * D (k + 1) - s k ≤ F k)
    (hD : D a ≤ D (a + 1)) :
    2 + (e a + e (a + 1) + 2 * e (a + 2) + 2 * e (a + 3) + e (a + 4)) -
        ε * (s a + s (a + 1) + s (a + 2)) ≤
      (P a + ε * F a) + (P (a + 1) + ε * F (a + 1)) + (P (a + 2) + ε * F (a + 2)) +
        P (a + 2) + P (a + 3) + P (a + 4) - 3 * ((2 * (a : ℝ) + 4) * r - 1) := by
  have hp0 := hP a le_rfl (by omega)
  have hp1 := hP (a + 1) (by omega) (by omega)
  have hp2 := hP (a + 2) (by omega) (by omega)
  have hp3 := hP (a + 3) (by omega) le_rfl
  have hf0 := mul_le_mul_of_nonneg_left (hF a le_rfl (by omega)) hε0
  have hf1 := mul_le_mul_of_nonneg_left (hF (a + 1) (by omega) (by omega)) hε0
  have hf2 := mul_le_mul_of_nonneg_left (hF (a + 2) (by omega) le_rfl) hε0
  have he0 : ε * ((r - 1) * D (a + 1)) = 2 * D (a + 1) := by rw [← mul_assoc, hεr]
  have he1 : ε * ((r - 1) * D (a + 1 + 1)) = 2 * D (a + 1 + 1) := by rw [← mul_assoc, hεr]
  have he2 : ε * ((r - 1) * D (a + 2 + 1)) = 2 * D (a + 2 + 1) := by rw [← mul_assoc, hεr]
  have e2 : a + 1 + 1 = a + 2 := rfl
  have e3 : a + 2 + 1 = a + 3 := rfl
  rw [e2] at hf1 he1
  rw [e3] at hf2 he2
  push_cast at hp1 hp2 hp3
  linarith only [hp0, hp1, hp2, hp3, hfloor, hf0, hf1, hf2, he0, he1, he2, hD]

/-- **Even reach-`(b + 2)` margin with slack, fan vertex.** Clean value `≥ 2`. -/
theorem tent_even_b2_margin_fan {a : ℕ} {r ε : ℝ} {P F D e s : ℕ → ℝ}
    (hε0 : 0 ≤ ε) (hεr : ε * (r - 1) = 2)
    (hP : ∀ k, a ≤ k → k ≤ a + 3 → r * (k : ℝ) + ((k : ℝ) - 1) - D k + e k ≤ P k)
    (hfloor : P (a + 3) + r + e (a + 4) ≤ P (a + 4))
    (hF : ∀ k, a ≤ k → k ≤ a + 2 → (k : ℝ) + (r - 1) * D (k + 1) - s k ≤ F k)
    (hD : D a ≤ D (a + 1)) (hD2 : D (a + 2) ≤ (a : ℝ) + 2) (hD3 : D (a + 3) ≤ (a : ℝ) + 3) :
    2 + (e a + e (a + 1) + e (a + 2)) + (1 + ε) * (e (a + 2) + 2 * e (a + 3) + e (a + 4)) -
        ε * (s a + s (a + 1) + s (a + 2)) ≤
      (P a + ε * F a) + (P (a + 1) + ε * F (a + 1)) + (P (a + 2) + ε * F (a + 2))
        - (1 + ε) * (3 * ((2 * (a : ℝ) + 4) * r - 1) - P (a + 2) - P (a + 3) - P (a + 4)) := by
  have hp0 := hP a le_rfl (by omega)
  have hp1 := hP (a + 1) (by omega) (by omega)
  have hp2 := hP (a + 2) (by omega) (by omega)
  have hp3 := hP (a + 3) (by omega) le_rfl
  have hf0 := mul_le_mul_of_nonneg_left (hF a le_rfl (by omega)) hε0
  have hf1 := mul_le_mul_of_nonneg_left (hF (a + 1) (by omega) (by omega)) hε0
  have hf2 := mul_le_mul_of_nonneg_left (hF (a + 2) (by omega) le_rfl) hε0
  have he0 : ε * ((r - 1) * D (a + 1)) = 2 * D (a + 1) := by rw [← mul_assoc, hεr]
  have he1 : ε * ((r - 1) * D (a + 1 + 1)) = 2 * D (a + 1 + 1) := by rw [← mul_assoc, hεr]
  have he2 : ε * ((r - 1) * D (a + 2 + 1)) = 2 * D (a + 2 + 1) := by rw [← mul_assoc, hεr]
  have e2 : a + 1 + 1 = a + 2 := rfl
  have e3 : a + 2 + 1 = a + 3 := rfl
  rw [e2] at hf1 he1
  rw [e3] at hf2 he2
  push_cast at hp1 hp2 hp3 hf1 hf2
  have hεr' : ε * r = 2 + ε := by linarith only [hεr]
  have h1ε : 0 ≤ 1 + ε := by linarith only [hε0]
  have key : (r * (a : ℝ) + ((a : ℝ) - 1) - D a + e a + ε * (a : ℝ) + 2 * D (a + 1)) +
        (r * ((a : ℝ) + 1) + (a : ℝ) - D (a + 1) + e (a + 1) + ε * ((a : ℝ) + 1) +
          2 * D (a + 2)) +
        (r * ((a : ℝ) + 2) + ((a : ℝ) + 1) - D (a + 2) + e (a + 2) + ε * ((a : ℝ) + 2) +
          2 * D (a + 3)) -
        (1 + ε) * (3 * ((2 * (a : ℝ) + 4) * r - 1) -
          (r * ((a : ℝ) + 2) + ((a : ℝ) + 1) - D (a + 2) + e (a + 2)) -
          (r * ((a : ℝ) + 3) + ((a : ℝ) + 2) - D (a + 3) + e (a + 3)) -
          (r * ((a : ℝ) + 3) + ((a : ℝ) + 2) - D (a + 3) + e (a + 3) + r + e (a + 4))) =
      2 + (D (a + 1) - D a) + ε * (3 * (a : ℝ) + 8 - D (a + 2) - 2 * D (a + 3)) +
        (e a + e (a + 1) + e (a + 2)) + (1 + ε) * (e (a + 2) + 2 * e (a + 3) + e (a + 4)) := by
    linear_combination (-3 * (a : ℝ) - 3) * hεr'
  have hmono := mul_le_mul_of_nonneg_left
    (show 3 * ((2 * (a : ℝ) + 4) * r - 1) - P (a + 2) - P (a + 3) - P (a + 4) ≤
      3 * ((2 * (a : ℝ) + 4) * r - 1) -
        (r * ((a : ℝ) + 2) + ((a : ℝ) + 1) - D (a + 2) + e (a + 2)) -
        (r * ((a : ℝ) + 3) + ((a : ℝ) + 2) - D (a + 3) + e (a + 3)) -
        (r * ((a : ℝ) + 3) + ((a : ℝ) + 2) - D (a + 3) + e (a + 3) + r + e (a + 4)) by
      linarith only [hp2, hp3, hfloor]) h1ε
  have hεnn : 0 ≤ ε * (3 * (a : ℝ) + 8 - D (a + 2) - 2 * D (a + 3)) :=
    mul_nonneg hε0 (by linarith only [hD2, hD3])
  linarith only [hp0, hp1, hp2, hf0, hf1, hf2, he0, he1, he2, key, hmono, hεnn, hD]

/-- **Donor gap for the even reach-`(b + 2)` kernel.** Non-fan donor with
`Z_a + Z_{a+1} + Z_{a+2} ≥ Zlo`, `P (a + 2) ≥ p₂`, `P (a + 3) ≥ p₃`, bare floor at `a + 4`. -/
theorem tent_even_b2_donor_gap {a : ℕ} {ε r n Z0 Z1 Z2 P2 P3 P4 p₂ p₃ Zlo c₀ : ℝ}
    (hn : n ≤ (2 * (a : ℝ) + 4) * r) (hZlo : 0 < Zlo) (hZ : Zlo ≤ Z0 + Z1 + Z2)
    (hp2 : p₂ ≤ P2) (hp3 : p₃ ≤ P3) (hfloor : P3 + (r - 1) ≤ P4)
    (hnn : 0 ≤ 3 * ((2 * (a : ℝ) + 4) * r - 1) - p₂ - 2 * p₃ - (r - 1) + c₀) :
    ε - ((Z0 + Z1 + Z2) - (3 * (n - 1) - P2 - P3 - P4) - c₀) / (Z0 + Z1 + Z2) ≤
      ε - (Zlo - (3 * ((2 * (a : ℝ) + 4) * r - 1) - p₂ - 2 * p₃ - (r - 1)) - c₀) / Zlo :=
  tent_donor_gap_le hZlo hZ (by linarith only [hn, hp2, hp3, hfloor]) hnn

/-- Even reach-`(b + 2)` non-fan slack profile at `v` (`q = 2a + 4`). Clean data on radii
`a, …, a + 3`, bare floor at `a + 4`. -/
def TentEvenB2NonfanSlack (Pk : ℕ → ℕ → Finset ℕ) (F : Finset ℕ) (a : ℕ) (r : ℝ) (g : ℕ → ℝ)
    (v : ℕ) : Prop :=
  ∃ D e s : ℕ → ℝ,
    (∀ k, a ≤ k → k ≤ a + 3 → r * (k : ℝ) - D k + e k ≤ ((Pk k v).card : ℝ)) ∧
    ((Pk (a + 3) v).card : ℝ) + (r - 1) + e (a + 4) ≤ ((Pk (a + 4) v).card : ℝ) ∧
    (∀ k, a ≤ k → k ≤ a + 2 → (r - 1) * D (k + 1) - s k ≤ ((Pk k v ∩ F).card : ℝ)) ∧
    D a ≤ D (a + 1) ∧
    2 / (r - 1) * (s a + s (a + 1) + s (a + 2)) +
        (∑ u ∈ Pk a v, tentTilt r F u + ∑ u ∈ Pk (a + 1) v, tentTilt r F u +
          ∑ u ∈ Pk (a + 2) v, tentTilt r F u) * g v <
      2 + (e a + e (a + 1) + 2 * e (a + 2) + 2 * e (a + 3) + e (a + 4)) +
        (∑ u ∈ Pk a v, tentTilt r F u * g u + ∑ u ∈ Pk (a + 1) v, tentTilt r F u * g u +
          ∑ u ∈ Pk (a + 2) v, tentTilt r F u * g u)

/-- Even reach-`(b + 2)` fan slack profile at `v`. -/
def TentEvenB2FanSlack (Pk : ℕ → ℕ → Finset ℕ) (F : Finset ℕ) (a : ℕ) (r : ℝ) (g : ℕ → ℝ)
    (v : ℕ) : Prop :=
  ∃ D e s : ℕ → ℝ,
    (∀ k, a ≤ k → k ≤ a + 3 →
      r * (k : ℝ) + ((k : ℝ) - 1) - D k + e k ≤ ((Pk k v).card : ℝ)) ∧
    ((Pk (a + 3) v).card : ℝ) + r + e (a + 4) ≤ ((Pk (a + 4) v).card : ℝ) ∧
    (∀ k, a ≤ k → k ≤ a + 2 →
      (k : ℝ) + (r - 1) * D (k + 1) - s k ≤ ((Pk k v ∩ F).card : ℝ)) ∧
    D a ≤ D (a + 1) ∧ D (a + 2) ≤ (a : ℝ) + 2 ∧ D (a + 3) ≤ (a : ℝ) + 3 ∧
    2 / (r - 1) * (s a + s (a + 1) + s (a + 2)) +
        (∑ u ∈ Pk a v, tentTilt r F u + ∑ u ∈ Pk (a + 1) v, tentTilt r F u +
          ∑ u ∈ Pk (a + 2) v, tentTilt r F u) * g v <
      2 + (e a + e (a + 1) + e (a + 2)) +
        (1 + 2 / (r - 1)) * (e (a + 2) + 2 * e (a + 3) + e (a + 4)) +
        (∑ u ∈ Pk a v, tentTilt r F u * g u + ∑ u ∈ Pk (a + 1) v, tentTilt r F u * g u +
          ∑ u ∈ Pk (a + 2) v, tentTilt r F u * g u)

/-- **Even `q = 2a + 4` at reach `b + 2`: slack profiles exclude a small host.** -/
theorem tent_even_b2_slack_no_small_host {V F : Finset ℕ} {Pk : ℕ → ℕ → Finset ℕ} {q a : ℕ}
    {r : ℝ} {g : ℕ → ℝ}
    (hq : q = 2 * a + 4) (hr : 1 < r) (hV : (V.card : ℝ) ≤ (q : ℝ) * r)
    (hsub : ∀ k, ∀ v ∈ V, Pk k v ⊆ V)
    (hpack : ∀ j k, j + k ≤ q → ∀ w ∈ V,
      ((V.filter fun v => w ∈ Pk j v).card : ℝ) + ((Pk k w).card : ℝ) + 1 ≤ (V.card : ℝ))
    (hex : ∀ K : ℕ → ℕ → ℝ, (∀ v ∈ V, ∀ w ∈ V, 0 ≤ K v w) → (∀ v ∈ V, ∑ w ∈ V, K v w = 1) →
      ∃ μ : ℕ → ℝ, (∀ v ∈ V, 0 ≤ μ v) ∧ (∑ v ∈ V, μ v = 1) ∧
        (∀ w ∈ V, μ w = ∑ v ∈ V, μ v * K v w))
    (hZ : ∀ v ∈ V, 0 < ∑ u ∈ Pk a v, tentTilt r F u + ∑ u ∈ Pk (a + 1) v, tentTilt r F u +
      ∑ u ∈ Pk (a + 2) v, tentTilt r F u)
    (hprof : ∀ v ∈ V,
      (v ∉ F ∧ TentEvenB2NonfanSlack Pk F a r g v) ∨ (v ∈ F ∧ TentEvenB2FanSlack Pk F a r g v)) :
    False := by
  have hr1 : 0 < r - 1 := by linarith only [hr]
  have hε0 : (0 : ℝ) ≤ 2 / (r - 1) := by positivity
  have hεr : 2 / (r - 1) * (r - 1) = 2 := by field_simp
  have hqR : (q : ℝ) = 2 * (a : ℝ) + 4 := by rw [hq]; push_cast; ring
  have hVn : 3 * (V.card : ℝ) ≤ 3 * ((2 * (a : ℝ) + 4) * r) := by
    rw [← hqR]; linarith only [hV]
  refine tent_even_b2_no_host_redist (g := g) hq hsub hpack hex (fun w _ => tentTilt_pos hr w) hZ
    (fun v hv => ?_)
  rw [tent_sum_one_add, tent_sum_one_add, tent_sum_one_add]
  rcases hprof v hv with ⟨hvF, D, e, s, hP, hfloor, hF, hD, hbud⟩ |
    ⟨hvF, D, e, s, hP, hfloor, hF, hD, hD2, hD3, hbud⟩
  · have hψ : tentTilt r F v = 1 := by unfold tentTilt; rw [ite_eq_right hvF]
    have h := tent_even_b2_margin_nonfan (P := fun k => ((Pk k v).card : ℝ))
      (F := fun k => ((Pk k v ∩ F).card : ℝ)) (D := D) (e := e) (s := s) hε0 hεr hP hfloor hF hD
    rw [tentTilt_sum, tentTilt_sum, tentTilt_sum] at hbud ⊢
    rw [hψ, one_mul]
    linarith only [h, hbud, hVn]
  · have hψ : tentTilt r F v = 1 + 2 / (r - 1) := by unfold tentTilt; rw [ite_eq_left hvF]
    have h := tent_even_b2_margin_fan (P := fun k => ((Pk k v).card : ℝ))
      (F := fun k => ((Pk k v ∩ F).card : ℝ)) (D := D) (e := e) (s := s) hε0 hεr hP hfloor hF
      hD hD2 hD3
    have h1ε : (0 : ℝ) ≤ 1 + 2 / (r - 1) := by linarith only [hε0]
    have hmono := mul_le_mul_of_nonneg_left
      (show 3 * ((V.card : ℝ) - 1) - ((Pk (a + 2) v).card : ℝ) - ((Pk (a + 3) v).card : ℝ) -
          ((Pk (a + 4) v).card : ℝ) ≤
        3 * ((2 * (a : ℝ) + 4) * r - 1) - ((Pk (a + 2) v).card : ℝ) -
          ((Pk (a + 3) v).card : ℝ) - ((Pk (a + 4) v).card : ℝ) by linarith only [hVn]) h1ε
    rw [tentTilt_sum, tentTilt_sum, tentTilt_sum] at hbud ⊢
    rw [hψ]
    linarith only [h, hbud, hmono]

end LeanCH.Subdiagonal

/-- info: 'LeanCH.Subdiagonal.tent_donor_gap_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.tent_donor_gap_le
/-- info: 'LeanCH.Subdiagonal.tent_odd_b2_donor_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.tent_odd_b2_donor_gap
/-- info: 'LeanCH.Subdiagonal.tent_even_b2_donor_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.tent_even_b2_donor_gap
/-- info: 'LeanCH.Subdiagonal.tent_odd_b2_slack_no_small_host' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.tent_odd_b2_slack_no_small_host
/-- info: 'LeanCH.Subdiagonal.tent_even_b2_slack_no_small_host' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.tent_even_b2_slack_no_small_host
