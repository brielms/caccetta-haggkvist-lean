import checkpoints.subdiagonal.TentKernelCore

/-!
# Tent kernel: stationary redistribution, slack profiles, and the reach-`(b + 1)` kernels
(`checkpoints/subdiagonal/TentKernelRedist.lean`)

Mathlib-only (through `TentKernelCore`).

1. `tent_redist_identity`, `tent_master_redist`, `tent_no_margin_redist`, `tent_no_host_redist`:
   for ANY `g : ℕ → ℝ`, stationarity gives `E_μ[K g] = E_μ[g]`, so the master inequality becomes
   `1 ≤ E_μ[ψ U / Z - K g + g]`. Pointwise criterion (no logarithm, no sign condition on `g`):
   `ψ(v) U(v) + Z(v) g(v) < Z(v) + ∑ w, A(v, w) ψ(w) g(w)` at every vertex is contradictory.
   A donor `w` at depth `d` pays `κ(d) ψ(w) g(w)`, and a missing tilt at the same vertex costs
   `κ(d) · 2 / (r - 1)`: the depth weight is the same on both sides.
2. `tent_uniform_no_host_redist`: uniform window on radii `a, …, a + m - 1`, `q = 2a + m + 1`.
3. `tent_even_no_host_redist`: even `q = 2a + 2`, weights `(2/3, 1/3)` on walk radii `(a, a + 1)`,
   exclusion radii `(a + 2, a + 1)`. Needs ball data only out to radius `a + 2 = q / 2 + 1`.
   `tent_even_margin_nonfan` (scaled margin `≥ 3`), `tent_even_margin_fan` (scaled margin `≥ 1`).
4. `tent_odd_no_host_redist`: odd `q = 2b + 1`, the single pair `(b, b + 1)`.
   `tent_odd_margin_nonfan` (`≥ 1 + d`), `tent_odd_margin_fan` (`≥ d + ε (b + 1 - D (b + 1))`).
   With ball data only out to radius `b + 1` this pair is optimal for odd `q`.
5. `tent_even_slack_no_small_host`, `tent_odd_slack_no_small_host`: profiles with ball excess `e`,
   missing tilt `s`, a redistribution `g`, and one budget inequality per vertex.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace LeanCH.Subdiagonal

open Finset

/-! ### 1. Stationary redistribution -/

/-- `E_μ[K g] = E_μ[g]` for the tent kernel and any `g`. -/
theorem tent_redist_identity {V I : Finset ℕ} {lam : ℕ → ℝ} {B : ℕ → ℕ → Finset ℕ}
    {ψ μ g : ℕ → ℝ}
    (hstat : ∀ w ∈ V, μ w = ∑ v ∈ V, μ v * tentK I lam B ψ v w) :
    ∑ v ∈ V, μ v * ∑ w ∈ V, tentK I lam B ψ v w * g w = ∑ w ∈ V, μ w * g w := by
  have hinner : ∀ v ∈ V, μ v * ∑ w ∈ V, tentK I lam B ψ v w * g w =
      ∑ w ∈ V, μ v * (tentK I lam B ψ v w * g w) := fun v _ => mul_sum _ _ _
  rw [sum_congr rfl hinner, sum_comm]
  refine sum_congr rfl fun w hw => ?_
  have hfac : ∀ v ∈ V, μ v * (tentK I lam B ψ v w * g w) =
      μ v * tentK I lam B ψ v w * g w := fun v _ => by ring
  rw [sum_congr rfl hfac, ← sum_mul, ← hstat w hw]

/-- Tent master inequality with a redistribution term. -/
theorem tent_master_redist {V I : Finset ℕ} {lam : ℕ → ℝ} {B E : ℕ → ℕ → Finset ℕ}
    {ψ μ : ℕ → ℝ} (g : ℕ → ℝ)
    (hlam : ∀ i ∈ I, 0 ≤ lam i) (hsum : ∑ i ∈ I, lam i = 1)
    (hBsub : ∀ i ∈ I, ∀ v ∈ V, B i v ⊆ V)
    (hpack : ∀ i ∈ I, ∀ w ∈ V,
      ((V.filter fun v => w ∈ B i v).card : ℝ) + ((E i w).card : ℝ) + 1 ≤ (V.card : ℝ))
    (hψ : ∀ w ∈ V, 0 < ψ w)
    (hZ : ∀ v ∈ V, 0 < tentZ I lam B ψ v)
    (hnn : ∀ v ∈ V, 0 ≤ μ v) (hμ : ∑ v ∈ V, μ v = 1)
    (hstat : ∀ w ∈ V, μ w = ∑ v ∈ V, μ v * tentK I lam B ψ v w) :
    1 ≤ ∑ v ∈ V, μ v *
      (ψ v * ((V.card : ℝ) - 1 - ∑ i ∈ I, lam i * ((E i v).card : ℝ)) / tentZ I lam B ψ v
        - ∑ w ∈ V, tentK I lam B ψ v w * g w + g v) := by
  have h := tent_master hlam hsum hBsub hpack hψ hZ hnn hμ hstat
  have hid := tent_redist_identity (g := g) hstat
  have hsplit : ∑ v ∈ V, μ v *
      (ψ v * ((V.card : ℝ) - 1 - ∑ i ∈ I, lam i * ((E i v).card : ℝ)) / tentZ I lam B ψ v
        - ∑ w ∈ V, tentK I lam B ψ v w * g w + g v) =
      ∑ v ∈ V, μ v *
        (ψ v * ((V.card : ℝ) - 1 - ∑ i ∈ I, lam i * ((E i v).card : ℝ)) / tentZ I lam B ψ v)
      - ∑ v ∈ V, μ v * ∑ w ∈ V, tentK I lam B ψ v w * g w + ∑ v ∈ V, μ v * g v := by
    rw [← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun v _ => by ring
  rw [hsplit, hid]
  linarith only [h]

/-- **Pointwise criterion with redistribution.** If at every vertex
`ψ(v) U(v) + Z(v) g(v) < Z(v) + Z_{ψ g}(v)`, no stationary measure exists. Here
`Z_{ψ g}(v) = ∑ i, lam i * ∑ u ∈ B i v, ψ u * g u` is the weighted donation received by `v`. -/
theorem tent_no_margin_redist {V I : Finset ℕ} {lam : ℕ → ℝ} {B E : ℕ → ℕ → Finset ℕ}
    {ψ μ g : ℕ → ℝ}
    (hlam : ∀ i ∈ I, 0 ≤ lam i) (hsum : ∑ i ∈ I, lam i = 1)
    (hBsub : ∀ i ∈ I, ∀ v ∈ V, B i v ⊆ V)
    (hpack : ∀ i ∈ I, ∀ w ∈ V,
      ((V.filter fun v => w ∈ B i v).card : ℝ) + ((E i w).card : ℝ) + 1 ≤ (V.card : ℝ))
    (hψ : ∀ w ∈ V, 0 < ψ w)
    (hZ : ∀ v ∈ V, 0 < tentZ I lam B ψ v)
    (hmargin : ∀ v ∈ V,
      ψ v * ((V.card : ℝ) - 1 - ∑ i ∈ I, lam i * ((E i v).card : ℝ)) + tentZ I lam B ψ v * g v <
        tentZ I lam B ψ v + tentZ I lam B (fun u => ψ u * g u) v)
    (hnn : ∀ v ∈ V, 0 ≤ μ v) (hμ : ∑ v ∈ V, μ v = 1)
    (hstat : ∀ w ∈ V, μ w = ∑ v ∈ V, μ v * tentK I lam B ψ v w) : False := by
  have h := tent_master_redist g hlam hsum hBsub hpack hψ hZ hnn hμ hstat
  have hK : ∀ v ∈ V, ∑ w ∈ V, tentK I lam B ψ v w * g w =
      tentZ I lam B (fun u => ψ u * g u) v / tentZ I lam B ψ v := by
    intro v hv
    have hsum_eq : ∑ w ∈ V, tentA I lam B v w * (ψ w * g w) =
        tentZ I lam B (fun u => ψ u * g u) v :=
      tentA_sum_mul (ψ := fun u => ψ u * g u) (fun i hi => hBsub i hi v hv)
    rw [← hsum_eq, sum_div]
    exact sum_congr rfl fun w _ => by unfold tentK; ring
  have hpt : ∀ v ∈ V,
      ψ v * ((V.card : ℝ) - 1 - ∑ i ∈ I, lam i * ((E i v).card : ℝ)) / tentZ I lam B ψ v
        - ∑ w ∈ V, tentK I lam B ψ v w * g w + g v < 1 := by
    intro v hv
    have hZv := hZ v hv
    have hZne := hZv.ne'
    rw [hK v hv]
    have hre : ψ v * ((V.card : ℝ) - 1 - ∑ i ∈ I, lam i * ((E i v).card : ℝ)) /
          tentZ I lam B ψ v - tentZ I lam B (fun u => ψ u * g u) v / tentZ I lam B ψ v + g v =
        (ψ v * ((V.card : ℝ) - 1 - ∑ i ∈ I, lam i * ((E i v).card : ℝ)) -
          tentZ I lam B (fun u => ψ u * g u) v + tentZ I lam B ψ v * g v) /
          tentZ I lam B ψ v := by
      field_simp
    rw [hre, div_lt_one hZv]
    linarith only [hmargin v hv]
  have hlt : ∑ v ∈ V, μ v *
      (ψ v * ((V.card : ℝ) - 1 - ∑ i ∈ I, lam i * ((E i v).card : ℝ)) / tentZ I lam B ψ v
        - ∑ w ∈ V, tentK I lam B ψ v w * g w + g v) < ∑ v ∈ V, μ v := by
    obtain ⟨w, hw, hμw⟩ : ∃ w ∈ V, 0 < μ w := by
      by_contra hcon
      push Not at hcon
      have h0 : ∑ v ∈ V, μ v = 0 :=
        sum_eq_zero fun v hv => le_antisymm (hcon v hv) (hnn v hv)
      rw [hμ] at h0; exact one_ne_zero h0
    refine sum_lt_sum (fun v hv => ?_) ⟨w, hw, ?_⟩
    · exact mul_le_of_le_one_right (hnn v hv) (hpt v hv).le
    · exact mul_lt_of_lt_one_right hμw (hpt w hw)
  linarith only [h, hlt, hμ]

/-- `tent_no_margin_redist` with the stationary measure obtained from a Markov existence
statement `hex`. -/
theorem tent_no_host_redist {V I : Finset ℕ} {lam : ℕ → ℝ} {B E : ℕ → ℕ → Finset ℕ}
    {ψ g : ℕ → ℝ}
    (hlam : ∀ i ∈ I, 0 ≤ lam i) (hsum : ∑ i ∈ I, lam i = 1)
    (hBsub : ∀ i ∈ I, ∀ v ∈ V, B i v ⊆ V)
    (hpack : ∀ i ∈ I, ∀ w ∈ V,
      ((V.filter fun v => w ∈ B i v).card : ℝ) + ((E i w).card : ℝ) + 1 ≤ (V.card : ℝ))
    (hex : ∀ K : ℕ → ℕ → ℝ, (∀ v ∈ V, ∀ w ∈ V, 0 ≤ K v w) → (∀ v ∈ V, ∑ w ∈ V, K v w = 1) →
      ∃ μ : ℕ → ℝ, (∀ v ∈ V, 0 ≤ μ v) ∧ (∑ v ∈ V, μ v = 1) ∧
        (∀ w ∈ V, μ w = ∑ v ∈ V, μ v * K v w))
    (hψ : ∀ w ∈ V, 0 < ψ w)
    (hZ : ∀ v ∈ V, 0 < tentZ I lam B ψ v)
    (hmargin : ∀ v ∈ V,
      ψ v * ((V.card : ℝ) - 1 - ∑ i ∈ I, lam i * ((E i v).card : ℝ)) + tentZ I lam B ψ v * g v <
        tentZ I lam B ψ v + tentZ I lam B (fun u => ψ u * g u) v) : False := by
  obtain ⟨μ, hnn, hμ, hstat⟩ := hex (tentK I lam B ψ)
    (fun v hv w hw => by
      unfold tentK
      exact div_nonneg (mul_nonneg (tentA_nonneg hlam) (hψ w hw).le) (hZ v hv).le)
    (fun v hv => tentK_row_sum (fun i hi => hBsub i hi v hv) (hZ v hv).ne')
  exact tent_no_margin_redist hlam hsum hBsub hpack hψ hZ hmargin hnn hμ hstat

/-- Splitting `∑ ψ (1 + g)` into mass and donation. -/
theorem tent_sum_one_add (S : Finset ℕ) (ψ g : ℕ → ℝ) :
    ∑ u ∈ S, ψ u * (1 + g u) = ∑ u ∈ S, ψ u + ∑ u ∈ S, ψ u * g u := by
  rw [← sum_add_distrib]
  exact sum_congr rfl fun u _ => by ring

/-! ### 2. Uniform window with redistribution -/

/-- Uniform tent on walk radii `a, …, a + m - 1`, `q = 2a + m + 1`, with a redistribution `g`.
Scaled by `m`: `ψ(v) (m (|V| - 1) - ∑ |P_{a+2+i}(v)|) + (∑ ψ(P_{a+i}(v))) g(v)
  < ∑ i, ∑ u ∈ P_{a+i}(v), ψ(u) (1 + g(u))` at every vertex is contradictory. -/
theorem tent_uniform_no_host_redist {V : Finset ℕ} {Pk : ℕ → ℕ → Finset ℕ} {q a m : ℕ}
    {ψ g : ℕ → ℝ}
    (hm : 0 < m) (hq : q = 2 * a + m + 1)
    (hsub : ∀ k, ∀ v ∈ V, Pk k v ⊆ V)
    (hpack : ∀ j k, j + k ≤ q → ∀ w ∈ V,
      ((V.filter fun v => w ∈ Pk j v).card : ℝ) + ((Pk k w).card : ℝ) + 1 ≤ (V.card : ℝ))
    (hex : ∀ K : ℕ → ℕ → ℝ, (∀ v ∈ V, ∀ w ∈ V, 0 ≤ K v w) → (∀ v ∈ V, ∑ w ∈ V, K v w = 1) →
      ∃ μ : ℕ → ℝ, (∀ v ∈ V, 0 ≤ μ v) ∧ (∑ v ∈ V, μ v = 1) ∧
        (∀ w ∈ V, μ w = ∑ v ∈ V, μ v * K v w))
    (hψ : ∀ w ∈ V, 0 < ψ w)
    (hZ : ∀ v ∈ V, 0 < ∑ i ∈ range m, ∑ u ∈ Pk (a + i) v, ψ u)
    (hmargin : ∀ v ∈ V,
      ψ v * ((m : ℝ) * ((V.card : ℝ) - 1) - ∑ i ∈ range m, ((Pk (a + 2 + i) v).card : ℝ)) +
          (∑ i ∈ range m, ∑ u ∈ Pk (a + i) v, ψ u) * g v <
        ∑ i ∈ range m, ∑ u ∈ Pk (a + i) v, ψ u * (1 + g u)) : False := by
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm0 : (m : ℝ) ≠ 0 := hmR.ne'
  have hZeq : ∀ (φ : ℕ → ℝ) (v : ℕ),
      tentZ (range m) (fun _ => 1 / (m : ℝ)) (fun i v => Pk (a + i) v) φ v =
        1 / (m : ℝ) * ∑ i ∈ range m, ∑ u ∈ Pk (a + i) v, φ u := fun φ v => by
    unfold tentZ; rw [mul_sum]
  refine tent_no_host_redist (V := V) (I := range m) (lam := fun _ => 1 / (m : ℝ))
    (B := fun i v => Pk (a + i) v) (E := fun i v => Pk (a + 2 + (m - 1 - i)) v) (ψ := ψ) (g := g)
    (fun _ _ => (one_div_pos.mpr hmR).le) ?_ (fun i _ v hv => hsub (a + i) v hv) ?_ hex hψ ?_ ?_
  · simp only [sum_const, card_range, nsmul_eq_mul]
    field_simp
  · intro i hi w hw
    have hi' := mem_range.mp hi
    exact hpack (a + i) (a + 2 + (m - 1 - i)) (by omega) w hw
  · intro v hv
    rw [hZeq]
    exact mul_pos (one_div_pos.mpr hmR) (hZ v hv)
  · intro v hv
    have hrefl : ∑ i ∈ range m, 1 / (m : ℝ) * ((Pk (a + 2 + (m - 1 - i)) v).card : ℝ) =
        1 / (m : ℝ) * ∑ i ∈ range m, ((Pk (a + 2 + i) v).card : ℝ) := by
      rw [← mul_sum]
      congr 1
      exact sum_range_reflect (fun j => ((Pk (a + 2 + j) v).card : ℝ)) m
    have hsplit : ∑ i ∈ range m, ∑ u ∈ Pk (a + i) v, ψ u * (1 + g u) =
        ∑ i ∈ range m, ∑ u ∈ Pk (a + i) v, ψ u +
          ∑ i ∈ range m, ∑ u ∈ Pk (a + i) v, ψ u * g u := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun i _ => tent_sum_one_add _ ψ g
    have hmar := hmargin v hv
    rw [hsplit] at hmar
    have hscaled := mul_lt_mul_of_pos_left hmar (one_div_pos.mpr hmR)
    have hre : ψ v * ((V.card : ℝ) - 1 -
          1 / (m : ℝ) * ∑ i ∈ range m, ((Pk (a + 2 + i) v).card : ℝ)) +
        1 / (m : ℝ) * (∑ i ∈ range m, ∑ u ∈ Pk (a + i) v, ψ u) * g v =
        1 / (m : ℝ) * (ψ v * ((m : ℝ) * ((V.card : ℝ) - 1) -
          ∑ i ∈ range m, ((Pk (a + 2 + i) v).card : ℝ)) +
            (∑ i ∈ range m, ∑ u ∈ Pk (a + i) v, ψ u) * g v) := by
      field_simp
    rw [hrefl, hZeq ψ v, hZeq (fun u => ψ u * g u) v, hre]
    linarith only [hscaled]

/-! ### 3. Even `q = 2a + 2`: weights `(2/3, 1/3)` on walk radii `(a, a + 1)` -/

theorem tent_two_sum (f : ℕ → ℝ) :
    ∑ i ∈ range 2, (2 - (i : ℝ)) / 3 * f i = 2 / 3 * f 0 + 1 / 3 * f 1 := by
  rw [sum_range_succ, sum_range_one]; push_cast; ring

/-- **Even reach-`(a + 2)` kernel with redistribution.** `q = 2a + 2`; walk radius `a` (weight
`2/3`) is paired with exclusion radius `a + 2`, walk radius `a + 1` (weight `1/3`) with `a + 1`.
Scaled by `3`. -/
theorem tent_even_no_host_redist {V : Finset ℕ} {Pk : ℕ → ℕ → Finset ℕ} {q a : ℕ}
    {ψ g : ℕ → ℝ}
    (hq : q = 2 * a + 2)
    (hsub : ∀ k, ∀ v ∈ V, Pk k v ⊆ V)
    (hpack : ∀ j k, j + k ≤ q → ∀ w ∈ V,
      ((V.filter fun v => w ∈ Pk j v).card : ℝ) + ((Pk k w).card : ℝ) + 1 ≤ (V.card : ℝ))
    (hex : ∀ K : ℕ → ℕ → ℝ, (∀ v ∈ V, ∀ w ∈ V, 0 ≤ K v w) → (∀ v ∈ V, ∑ w ∈ V, K v w = 1) →
      ∃ μ : ℕ → ℝ, (∀ v ∈ V, 0 ≤ μ v) ∧ (∑ v ∈ V, μ v = 1) ∧
        (∀ w ∈ V, μ w = ∑ v ∈ V, μ v * K v w))
    (hψ : ∀ w ∈ V, 0 < ψ w)
    (hZ : ∀ v ∈ V, 0 < 2 * ∑ u ∈ Pk a v, ψ u + ∑ u ∈ Pk (a + 1) v, ψ u)
    (hmargin : ∀ v ∈ V,
      ψ v * (3 * ((V.card : ℝ) - 1) - 2 * ((Pk (a + 2) v).card : ℝ) -
          ((Pk (a + 1) v).card : ℝ)) +
        (2 * ∑ u ∈ Pk a v, ψ u + ∑ u ∈ Pk (a + 1) v, ψ u) * g v <
      2 * ∑ u ∈ Pk a v, ψ u * (1 + g u) + ∑ u ∈ Pk (a + 1) v, ψ u * (1 + g u)) : False := by
  have hZeq : ∀ (φ : ℕ → ℝ) (v : ℕ),
      tentZ (range 2) (fun i => (2 - (i : ℝ)) / 3) (fun i v => Pk (a + i) v) φ v =
        2 / 3 * ∑ u ∈ Pk a v, φ u + 1 / 3 * ∑ u ∈ Pk (a + 1) v, φ u := fun φ v => by
    unfold tentZ
    exact tent_two_sum (fun i => ∑ u ∈ Pk (a + i) v, φ u)
  have hEeq : ∀ v : ℕ, ∑ i ∈ range 2, (2 - (i : ℝ)) / 3 *
        ((if i = 0 then Pk (a + 2) v else Pk (a + 1) v).card : ℝ) =
      2 / 3 * ((Pk (a + 2) v).card : ℝ) + 1 / 3 * ((Pk (a + 1) v).card : ℝ) := fun v => by
    rw [tent_two_sum]; simp
  refine tent_no_host_redist (V := V) (I := range 2) (lam := fun i => (2 - (i : ℝ)) / 3)
    (B := fun i v => Pk (a + i) v) (E := fun i v => if i = 0 then Pk (a + 2) v else Pk (a + 1) v)
    (ψ := ψ) (g := g) ?_ ?_ (fun i _ v hv => hsub (a + i) v hv) ?_ hex hψ ?_ ?_
  · intro i hi
    have hi' : i ≤ 1 := by have := mem_range.mp hi; omega
    have hiR : (i : ℝ) ≤ 1 := by exact_mod_cast hi'
    exact div_nonneg (by linarith only [hiR]) (by norm_num)
  · rw [sum_range_succ, sum_range_one]; push_cast; norm_num
  · intro i hi w hw
    have hi' := mem_range.mp hi
    by_cases h0 : i = 0
    · subst h0
      simpa using hpack a (a + 2) (by omega) w hw
    · have h1 : i = 1 := by omega
      subst h1
      simpa using hpack (a + 1) (a + 1) (by omega) w hw
  · intro v hv
    rw [hZeq]
    linarith only [hZ v hv]
  · intro v hv
    have hmar := hmargin v hv
    rw [tent_sum_one_add, tent_sum_one_add] at hmar
    rw [hEeq, hZeq ψ v, hZeq (fun u => ψ u * g u) v]
    linarith only [hmar]

/-- **Even clean margin, non-fan vertex.** Scaled margin `≥ 3 + 2 (D (a + 1) - D a) ≥ 3`. -/
theorem tent_even_margin_nonfan {a : ℕ} {r ε : ℝ} {P F D : ℕ → ℝ}
    (hε0 : 0 ≤ ε) (hεr : ε * (r - 1) = 2)
    (hP : ∀ k, a ≤ k → k ≤ a + 2 → r * (k : ℝ) - D k ≤ P k)
    (hF : ∀ k, a ≤ k → k ≤ a + 1 → (r - 1) * D (k + 1) ≤ F k)
    (hD : D a ≤ D (a + 1)) :
    3 ≤ 2 * (P a + ε * F a) + (P (a + 1) + ε * F (a + 1)) + 2 * P (a + 2) + P (a + 1)
      - 3 * ((2 * (a : ℝ) + 2) * r - 1) := by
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
  linarith only [hp0, hp1, hp2, hf0, hf1, he0, he1, hD]

/-- **Even clean margin, fan vertex.** Scaled margin
`≥ 1 + 2 (D (a + 1) - D a) + ε (3a + 5 - 2 D (a + 2) - D (a + 1)) ≥ 1`. -/
theorem tent_even_margin_fan {a : ℕ} {r ε : ℝ} {P F D : ℕ → ℝ}
    (hε0 : 0 ≤ ε) (hεr : ε * (r - 1) = 2)
    (hP : ∀ k, a ≤ k → k ≤ a + 2 → r * (k : ℝ) + ((k : ℝ) - 1) - D k ≤ P k)
    (hF : ∀ k, a ≤ k → k ≤ a + 1 → (k : ℝ) + (r - 1) * D (k + 1) ≤ F k)
    (hD : D a ≤ D (a + 1)) (hD1 : D (a + 1) ≤ (a : ℝ) + 1) (hD2 : D (a + 2) ≤ (a : ℝ) + 2) :
    1 ≤ 2 * (P a + ε * F a) + (P (a + 1) + ε * F (a + 1))
      - (1 + ε) * (3 * ((2 * (a : ℝ) + 2) * r - 1) - 2 * P (a + 2) - P (a + 1)) := by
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
  have key : 2 * (r * (a : ℝ) + (a : ℝ) - 1 - D a + ε * (a : ℝ) + 2 * D (a + 1)) +
        (r * ((a : ℝ) + 1) + (a : ℝ) - D (a + 1) + ε * ((a : ℝ) + 1) + 2 * D (a + 2)) -
        (1 + ε) * (3 * ((2 * (a : ℝ) + 2) * r - 1) -
          2 * (r * ((a : ℝ) + 2) + (a : ℝ) + 1 - D (a + 2)) -
          (r * ((a : ℝ) + 1) + (a : ℝ) - D (a + 1))) =
      1 + 2 * (D (a + 1) - D a) + ε * (3 * (a : ℝ) + 5 - 2 * D (a + 2) - D (a + 1)) := by
    linear_combination (-3 * (a : ℝ) - 1) * hεr'
  have hmono := mul_le_mul_of_nonneg_left
    (show 3 * ((2 * (a : ℝ) + 2) * r - 1) - 2 * P (a + 2) - P (a + 1) ≤
      3 * ((2 * (a : ℝ) + 2) * r - 1) - 2 * (r * ((a : ℝ) + 2) + (a : ℝ) + 1 - D (a + 2)) -
        (r * ((a : ℝ) + 1) + (a : ℝ) - D (a + 1)) by linarith only [hp1, hp2]) h1ε
  have hεnn : 0 ≤ ε * (3 * (a : ℝ) + 5 - 2 * D (a + 2) - D (a + 1)) :=
    mul_nonneg hε0 (by linarith only [hD1, hD2])
  linarith only [hp0, hp1, hf0, hf1, he0, he1, key, hmono, hεnn, hD]

/-! ### 4. Odd `q = 2b + 1`: the single pair `(b, b + 1)` -/

/-- **Odd reach-`(b + 1)` kernel with redistribution.** `q = 2b + 1`, walk radius `b`,
exclusion radius `b + 1`. -/
theorem tent_odd_no_host_redist {V : Finset ℕ} {Pk : ℕ → ℕ → Finset ℕ} {q b : ℕ}
    {ψ g : ℕ → ℝ}
    (hq : q = 2 * b + 1)
    (hsub : ∀ k, ∀ v ∈ V, Pk k v ⊆ V)
    (hpack : ∀ j k, j + k ≤ q → ∀ w ∈ V,
      ((V.filter fun v => w ∈ Pk j v).card : ℝ) + ((Pk k w).card : ℝ) + 1 ≤ (V.card : ℝ))
    (hex : ∀ K : ℕ → ℕ → ℝ, (∀ v ∈ V, ∀ w ∈ V, 0 ≤ K v w) → (∀ v ∈ V, ∑ w ∈ V, K v w = 1) →
      ∃ μ : ℕ → ℝ, (∀ v ∈ V, 0 ≤ μ v) ∧ (∑ v ∈ V, μ v = 1) ∧
        (∀ w ∈ V, μ w = ∑ v ∈ V, μ v * K v w))
    (hψ : ∀ w ∈ V, 0 < ψ w)
    (hZ : ∀ v ∈ V, 0 < ∑ u ∈ Pk b v, ψ u)
    (hmargin : ∀ v ∈ V,
      ψ v * ((V.card : ℝ) - 1 - ((Pk (b + 1) v).card : ℝ)) + (∑ u ∈ Pk b v, ψ u) * g v <
        ∑ u ∈ Pk b v, ψ u * (1 + g u)) : False := by
  have hZeq : ∀ (φ : ℕ → ℝ) (v : ℕ),
      tentZ (range 1) (fun _ => (1 : ℝ)) (fun _ v => Pk b v) φ v = ∑ u ∈ Pk b v, φ u :=
    fun φ v => by unfold tentZ; rw [sum_range_one, one_mul]
  refine tent_no_host_redist (V := V) (I := range 1) (lam := fun _ => (1 : ℝ))
    (B := fun _ v => Pk b v) (E := fun _ v => Pk (b + 1) v) (ψ := ψ) (g := g)
    (fun _ _ => zero_le_one) ?_ (fun _ _ v hv => hsub b v hv) ?_ hex hψ ?_ ?_
  · rw [sum_range_one]
  · intro i _ w hw
    exact hpack b (b + 1) (by omega) w hw
  · intro v hv
    rw [hZeq]; exact hZ v hv
  · intro v hv
    have hmar := hmargin v hv
    rw [tent_sum_one_add] at hmar
    rw [sum_range_one, one_mul, hZeq ψ v, hZeq (fun u => ψ u * g u) v]
    linarith only [hmar]

/-- **Odd clean margin, non-fan vertex:** `≥ 1 + (D (b + 1) - D b)`. -/
theorem tent_odd_margin_nonfan {b : ℕ} {r ε : ℝ} {P F D : ℕ → ℝ}
    (hε0 : 0 ≤ ε) (hεr : ε * (r - 1) = 2)
    (hP : ∀ k, b ≤ k → k ≤ b + 1 → r * (k : ℝ) - D k ≤ P k)
    (hF : (r - 1) * D (b + 1) ≤ F b) :
    1 + (D (b + 1) - D b) ≤ (P b + ε * F b) + P (b + 1) - ((2 * (b : ℝ) + 1) * r - 1) := by
  have hp0 := hP b le_rfl (by omega)
  have hp1 := hP (b + 1) (by omega) le_rfl
  have hf0 := mul_le_mul_of_nonneg_left hF hε0
  have he0 : ε * ((r - 1) * D (b + 1)) = 2 * D (b + 1) := by rw [← mul_assoc, hεr]
  push_cast at hp1
  linarith only [hp0, hp1, hf0, he0]

/-- **Odd clean margin, fan vertex:** `≥ (D (b + 1) - D b) + ε (b + 1 - D (b + 1))`. -/
theorem tent_odd_margin_fan {b : ℕ} {r ε : ℝ} {P F D : ℕ → ℝ}
    (hε0 : 0 ≤ ε) (hεr : ε * (r - 1) = 2)
    (hP : ∀ k, b ≤ k → k ≤ b + 1 → r * (k : ℝ) + ((k : ℝ) - 1) - D k ≤ P k)
    (hF : (b : ℝ) + (r - 1) * D (b + 1) ≤ F b) :
    (D (b + 1) - D b) + ε * ((b : ℝ) + 1 - D (b + 1)) ≤
      (P b + ε * F b) - (1 + ε) * ((2 * (b : ℝ) + 1) * r - 1 - P (b + 1)) := by
  have hp0 := hP b le_rfl (by omega)
  have hp1 := hP (b + 1) (by omega) le_rfl
  have hf0 := mul_le_mul_of_nonneg_left hF hε0
  have he0 : ε * ((r - 1) * D (b + 1)) = 2 * D (b + 1) := by rw [← mul_assoc, hεr]
  push_cast at hp1
  have hεr' : ε * r = 2 + ε := by linarith only [hεr]
  have h1ε : 0 ≤ 1 + ε := by linarith only [hε0]
  have key : (r * (b : ℝ) + (b : ℝ) - 1 - D b + ε * (b : ℝ) + 2 * D (b + 1)) -
        (1 + ε) * ((2 * (b : ℝ) + 1) * r - 1 - (r * ((b : ℝ) + 1) + (b : ℝ) - D (b + 1))) =
      (D (b + 1) - D b) + ε * ((b : ℝ) + 1 - D (b + 1)) := by
    linear_combination (-(b : ℝ)) * hεr'
  have hmono := mul_le_mul_of_nonneg_left
    (show (2 * (b : ℝ) + 1) * r - 1 - P (b + 1) ≤
      (2 * (b : ℝ) + 1) * r - 1 - (r * ((b : ℝ) + 1) + (b : ℝ) - D (b + 1)) by
      linarith only [hp1]) h1ε
  linarith only [hp0, hf0, he0, key, hmono]

/-! ### 5. Slack profiles: ball excess, missing tilt, redistribution, one budget per vertex -/

/-- Even non-fan slack profile at `v`. `D` = drop counts, `e k` = excess of `|P_k(v)|` over
`r k - D k`, `s k` = tilted vertices missing from `P_k(v)` relative to `(r - 1) D (k + 1)`.
Budget: missing tilt plus what `v` donates is less than `3` plus excess plus what `v` receives. -/
def TentEvenNonfanSlack (Pk : ℕ → ℕ → Finset ℕ) (F : Finset ℕ) (a : ℕ) (r : ℝ) (g : ℕ → ℝ)
    (v : ℕ) : Prop :=
  ∃ D e s : ℕ → ℝ,
    (∀ k, a ≤ k → k ≤ a + 2 → r * (k : ℝ) - D k + e k ≤ ((Pk k v).card : ℝ)) ∧
    (∀ k, a ≤ k → k ≤ a + 1 → (r - 1) * D (k + 1) - s k ≤ ((Pk k v ∩ F).card : ℝ)) ∧
    D a ≤ D (a + 1) ∧
    2 / (r - 1) * (2 * s a + s (a + 1)) +
        (2 * ∑ u ∈ Pk a v, tentTilt r F u + ∑ u ∈ Pk (a + 1) v, tentTilt r F u) * g v <
      3 + 2 * (e a + e (a + 1) + e (a + 2)) +
        (2 * ∑ u ∈ Pk a v, tentTilt r F u * g u + ∑ u ∈ Pk (a + 1) v, tentTilt r F u * g u)

/-- Even fan slack profile at `v` (chain bonus `k - 1`, `k` extra tilted vertices in `P_k(v)`). -/
def TentEvenFanSlack (Pk : ℕ → ℕ → Finset ℕ) (F : Finset ℕ) (a : ℕ) (r : ℝ) (g : ℕ → ℝ)
    (v : ℕ) : Prop :=
  ∃ D e s : ℕ → ℝ,
    (∀ k, a ≤ k → k ≤ a + 2 →
      r * (k : ℝ) + ((k : ℝ) - 1) - D k + e k ≤ ((Pk k v).card : ℝ)) ∧
    (∀ k, a ≤ k → k ≤ a + 1 →
      (k : ℝ) + (r - 1) * D (k + 1) - s k ≤ ((Pk k v ∩ F).card : ℝ)) ∧
    D a ≤ D (a + 1) ∧ D (a + 1) ≤ (a : ℝ) + 1 ∧ D (a + 2) ≤ (a : ℝ) + 2 ∧
    2 / (r - 1) * (2 * s a + s (a + 1)) +
        (2 * ∑ u ∈ Pk a v, tentTilt r F u + ∑ u ∈ Pk (a + 1) v, tentTilt r F u) * g v <
      1 + (2 * e a + e (a + 1)) + (1 + 2 / (r - 1)) * (2 * e (a + 2) + e (a + 1)) +
        (2 * ∑ u ∈ Pk a v, tentTilt r F u * g u + ∑ u ∈ Pk (a + 1) v, tentTilt r F u * g u)

/-- **Even `q`: clean, bad and missing-tilt vertices in one statement.** `q = 2a + 2`, one-bit
tilt on `F`, any redistribution `g`. If every vertex has an even slack profile (ball data only out
to radius `a + 2 = q / 2 + 1`), then `|V| ≤ q r` is impossible. No conservation hypothesis. -/
theorem tent_even_slack_no_small_host {V F : Finset ℕ} {Pk : ℕ → ℕ → Finset ℕ} {q a : ℕ}
    {r : ℝ} {g : ℕ → ℝ}
    (hq : q = 2 * a + 2) (hr : 1 < r) (hV : (V.card : ℝ) ≤ (q : ℝ) * r)
    (hsub : ∀ k, ∀ v ∈ V, Pk k v ⊆ V)
    (hpack : ∀ j k, j + k ≤ q → ∀ w ∈ V,
      ((V.filter fun v => w ∈ Pk j v).card : ℝ) + ((Pk k w).card : ℝ) + 1 ≤ (V.card : ℝ))
    (hex : ∀ K : ℕ → ℕ → ℝ, (∀ v ∈ V, ∀ w ∈ V, 0 ≤ K v w) → (∀ v ∈ V, ∑ w ∈ V, K v w = 1) →
      ∃ μ : ℕ → ℝ, (∀ v ∈ V, 0 ≤ μ v) ∧ (∑ v ∈ V, μ v = 1) ∧
        (∀ w ∈ V, μ w = ∑ v ∈ V, μ v * K v w))
    (hZ : ∀ v ∈ V, 0 < 2 * ∑ u ∈ Pk a v, tentTilt r F u + ∑ u ∈ Pk (a + 1) v, tentTilt r F u)
    (hprof : ∀ v ∈ V,
      (v ∉ F ∧ TentEvenNonfanSlack Pk F a r g v) ∨ (v ∈ F ∧ TentEvenFanSlack Pk F a r g v)) :
    False := by
  have hr1 : 0 < r - 1 := by linarith only [hr]
  have hε0 : (0 : ℝ) ≤ 2 / (r - 1) := by positivity
  have hεr : 2 / (r - 1) * (r - 1) = 2 := by field_simp
  have hqR : (q : ℝ) = 2 * (a : ℝ) + 2 := by rw [hq]; push_cast; ring
  have hVn : 3 * (V.card : ℝ) ≤ 3 * ((2 * (a : ℝ) + 2) * r) := by
    rw [← hqR]; linarith only [hV]
  refine tent_even_no_host_redist (g := g) hq hsub hpack hex (fun w _ => tentTilt_pos hr w) hZ
    (fun v hv => ?_)
  rw [tent_sum_one_add, tent_sum_one_add]
  rcases hprof v hv with ⟨hvF, D, e, s, hP, hF, hD, hbud⟩ |
    ⟨hvF, D, e, s, hP, hF, hD, hD1, hD2, hbud⟩
  · have hψ : tentTilt r F v = 1 := by unfold tentTilt; rw [ite_eq_right hvF]
    have h := tent_even_margin_nonfan (P := fun k => ((Pk k v).card : ℝ) - e k)
      (F := fun k => ((Pk k v ∩ F).card : ℝ) + s k) hε0 hεr
      (fun k h1 h2 => by
        have h3 := hP k h1 h2
        show r * (k : ℝ) - D k ≤ ((Pk k v).card : ℝ) - e k
        linarith only [h3])
      (fun k h1 h2 => by
        have h3 := hF k h1 h2
        show (r - 1) * D (k + 1) ≤ ((Pk k v ∩ F).card : ℝ) + s k
        linarith only [h3]) hD
    rw [tentTilt_sum, tentTilt_sum] at hbud ⊢
    rw [hψ, one_mul]
    linarith only [h, hbud, hVn]
  · have hψ : tentTilt r F v = 1 + 2 / (r - 1) := by unfold tentTilt; rw [ite_eq_left hvF]
    have h := tent_even_margin_fan (P := fun k => ((Pk k v).card : ℝ) - e k)
      (F := fun k => ((Pk k v ∩ F).card : ℝ) + s k) hε0 hεr
      (fun k h1 h2 => by
        have h3 := hP k h1 h2
        show r * (k : ℝ) + ((k : ℝ) - 1) - D k ≤ ((Pk k v).card : ℝ) - e k
        linarith only [h3])
      (fun k h1 h2 => by
        have h3 := hF k h1 h2
        show (k : ℝ) + (r - 1) * D (k + 1) ≤ ((Pk k v ∩ F).card : ℝ) + s k
        linarith only [h3]) hD hD1 hD2
    have h1ε : (0 : ℝ) ≤ 1 + 2 / (r - 1) := by linarith only [hε0]
    have hmono := mul_le_mul_of_nonneg_left
      (show 3 * ((V.card : ℝ) - 1) - 2 * ((Pk (a + 2) v).card : ℝ) - ((Pk (a + 1) v).card : ℝ) ≤
        3 * ((2 * (a : ℝ) + 2) * r - 1) - 2 * ((Pk (a + 2) v).card : ℝ) -
          ((Pk (a + 1) v).card : ℝ) by linarith only [hVn]) h1ε
    rw [tentTilt_sum, tentTilt_sum] at hbud ⊢
    rw [hψ]
    linarith only [h, hbud, hmono]

/-- Odd non-fan slack profile at `v` (`q = 2b + 1`, radii `b`, `b + 1`). The drop credit
`D (b + 1) - D b` is part of the budget. -/
def TentOddNonfanSlack (Pk : ℕ → ℕ → Finset ℕ) (F : Finset ℕ) (b : ℕ) (r : ℝ) (g : ℕ → ℝ)
    (v : ℕ) : Prop :=
  ∃ D e : ℕ → ℝ, ∃ s : ℝ,
    (∀ k, b ≤ k → k ≤ b + 1 → r * (k : ℝ) - D k + e k ≤ ((Pk k v).card : ℝ)) ∧
    (r - 1) * D (b + 1) - s ≤ ((Pk b v ∩ F).card : ℝ) ∧
    2 / (r - 1) * s + (∑ u ∈ Pk b v, tentTilt r F u) * g v <
      1 + (D (b + 1) - D b) + e b + e (b + 1) + ∑ u ∈ Pk b v, tentTilt r F u * g u

/-- Odd fan slack profile at `v`. -/
def TentOddFanSlack (Pk : ℕ → ℕ → Finset ℕ) (F : Finset ℕ) (b : ℕ) (r : ℝ) (g : ℕ → ℝ)
    (v : ℕ) : Prop :=
  ∃ D e : ℕ → ℝ, ∃ s : ℝ,
    (∀ k, b ≤ k → k ≤ b + 1 →
      r * (k : ℝ) + ((k : ℝ) - 1) - D k + e k ≤ ((Pk k v).card : ℝ)) ∧
    (b : ℝ) + (r - 1) * D (b + 1) - s ≤ ((Pk b v ∩ F).card : ℝ) ∧
    2 / (r - 1) * s + (∑ u ∈ Pk b v, tentTilt r F u) * g v <
      (D (b + 1) - D b) + 2 / (r - 1) * ((b : ℝ) + 1 - D (b + 1)) + e b +
        (1 + 2 / (r - 1)) * e (b + 1) + ∑ u ∈ Pk b v, tentTilt r F u * g u

/-- **Odd `q`: the `(b, b + 1)` kernel in log-free form with slack and redistribution.** -/
theorem tent_odd_slack_no_small_host {V F : Finset ℕ} {Pk : ℕ → ℕ → Finset ℕ} {q b : ℕ}
    {r : ℝ} {g : ℕ → ℝ}
    (hq : q = 2 * b + 1) (hr : 1 < r) (hV : (V.card : ℝ) ≤ (q : ℝ) * r)
    (hsub : ∀ k, ∀ v ∈ V, Pk k v ⊆ V)
    (hpack : ∀ j k, j + k ≤ q → ∀ w ∈ V,
      ((V.filter fun v => w ∈ Pk j v).card : ℝ) + ((Pk k w).card : ℝ) + 1 ≤ (V.card : ℝ))
    (hex : ∀ K : ℕ → ℕ → ℝ, (∀ v ∈ V, ∀ w ∈ V, 0 ≤ K v w) → (∀ v ∈ V, ∑ w ∈ V, K v w = 1) →
      ∃ μ : ℕ → ℝ, (∀ v ∈ V, 0 ≤ μ v) ∧ (∑ v ∈ V, μ v = 1) ∧
        (∀ w ∈ V, μ w = ∑ v ∈ V, μ v * K v w))
    (hZ : ∀ v ∈ V, 0 < ∑ u ∈ Pk b v, tentTilt r F u)
    (hprof : ∀ v ∈ V,
      (v ∉ F ∧ TentOddNonfanSlack Pk F b r g v) ∨ (v ∈ F ∧ TentOddFanSlack Pk F b r g v)) :
    False := by
  have hr1 : 0 < r - 1 := by linarith only [hr]
  have hε0 : (0 : ℝ) ≤ 2 / (r - 1) := by positivity
  have hεr : 2 / (r - 1) * (r - 1) = 2 := by field_simp
  have hqR : (q : ℝ) = 2 * (b : ℝ) + 1 := by rw [hq]; push_cast; ring
  have hVn : (V.card : ℝ) ≤ (2 * (b : ℝ) + 1) * r := by rw [← hqR]; exact hV
  refine tent_odd_no_host_redist (g := g) hq hsub hpack hex (fun w _ => tentTilt_pos hr w) hZ
    (fun v hv => ?_)
  rw [tent_sum_one_add]
  rcases hprof v hv with ⟨hvF, D, e, s, hP, hF, hbud⟩ | ⟨hvF, D, e, s, hP, hF, hbud⟩
  · have hψ : tentTilt r F v = 1 := by unfold tentTilt; rw [ite_eq_right hvF]
    have h := tent_odd_margin_nonfan (b := b) (P := fun k => ((Pk k v).card : ℝ) - e k)
      (F := fun k => ((Pk k v ∩ F).card : ℝ) + s) (D := D) hε0 hεr
      (fun k h1 h2 => by
        have h3 := hP k h1 h2
        show r * (k : ℝ) - D k ≤ ((Pk k v).card : ℝ) - e k
        linarith only [h3])
      (by
        show (r - 1) * D (b + 1) ≤ ((Pk b v ∩ F).card : ℝ) + s
        linarith only [hF])
    rw [tentTilt_sum] at hbud ⊢
    rw [hψ, one_mul]
    linarith only [h, hbud, hVn]
  · have hψ : tentTilt r F v = 1 + 2 / (r - 1) := by unfold tentTilt; rw [ite_eq_left hvF]
    have h := tent_odd_margin_fan (b := b) (P := fun k => ((Pk k v).card : ℝ) - e k)
      (F := fun k => ((Pk k v ∩ F).card : ℝ) + s) (D := D) hε0 hεr
      (fun k h1 h2 => by
        have h3 := hP k h1 h2
        show r * (k : ℝ) + ((k : ℝ) - 1) - D k ≤ ((Pk k v).card : ℝ) - e k
        linarith only [h3])
      (by
        show (b : ℝ) + (r - 1) * D (b + 1) ≤ ((Pk b v ∩ F).card : ℝ) + s
        linarith only [hF])
    have h1ε : (0 : ℝ) ≤ 1 + 2 / (r - 1) := by linarith only [hε0]
    have hmono := mul_le_mul_of_nonneg_left
      (show (V.card : ℝ) - 1 - ((Pk (b + 1) v).card : ℝ) ≤
        (2 * (b : ℝ) + 1) * r - 1 - ((Pk (b + 1) v).card : ℝ) by linarith only [hVn]) h1ε
    rw [tentTilt_sum] at hbud ⊢
    rw [hψ]
    linarith only [h, hbud, hmono]

end LeanCH.Subdiagonal

/-- info: 'LeanCH.Subdiagonal.tent_master_redist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.tent_master_redist
/-- info: 'LeanCH.Subdiagonal.tent_uniform_no_host_redist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.tent_uniform_no_host_redist
/-- info: 'LeanCH.Subdiagonal.tent_even_slack_no_small_host' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.tent_even_slack_no_small_host
/-- info: 'LeanCH.Subdiagonal.tent_odd_slack_no_small_host' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.tent_odd_slack_no_small_host
